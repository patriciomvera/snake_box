import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148170899) (lf 12913288357382577635406) (lf 3260675)) (node (lf 44531361882121) (lf 2089151) (lf 131407143297191) (lf 1179664)) (node (lf 2214813717) (lf 6376005711) (lf 141303419363565) (lf 2214813717)) (node (lf 128105521160359) (lf 531476438915366982) (lf 2023655) (lf 128105521160359))) (node (node (lf 13221568645) (lf 9002857885867424759972) (lf 17114587343) (lf 3244331)) (node (lf 14161191059) (lf 125358017388676) (lf 68727060930637) (lf 1867876)) (node (lf 1318945) (lf 8781650092566125265038) (lf 1007699) (lf 1318945)) (node (lf 7315234853) (lf 6376104027) (lf 68727732019293) (lf 7315234853))) (node (node (lf 9597689991) (lf 12416614568) (lf 9445746397715736690848) (lf 3162439)) (node (lf 5704425477) (lf 5436399685) (lf 139104127393965) (lf 139652339056726)) (node (lf 95119098552453) (lf 123709085556881) (lf 2056403) (lf 95119098552453)) (node (lf 7449468967) (lf 6510321755) (lf 9445872513899808129212) (lf 7449468967))) (node (node (lf 2751602697) (lf 8389107771) (lf 9003074085041039229124) (lf 3309923)) (node (lf 1237127) (lf 7315529805) (lf 140203907735759) (lf 1237127)) (node (lf 127005338443943) (lf 981902380739747986) (lf 16980549861) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 139103053766869) (lf 9445881521099733975230) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 33538661834789) (lf 123710025162959) (lf 3227927)) (node (lf 7674638247921714299016) (lf 6778626117) (lf 9076870068535266164902) (lf 131952670539816)) (node (lf 4093911053) (lf 5302181903) (lf 9445818464107210014896) (lf 4093911053)) (node (lf 8560118005452542083208) (lf 531476438915268630) (lf 8389615707) (lf 8560118005452542083208))) (node (node (lf 11074183301) (lf 9002857885867424645268) (lf 53332689952801) (lf 3211569)) (node (lf 1220629) (lf 6912925767) (lf 13429734148748914294828) (lf 2080894)) (node (lf 15100813457) (lf 62128917192783) (lf 679987) (lf 15100813457)) (node (lf 12684992677) (lf 8255168603) (lf 563017031415988284) (lf 12684992677))) (node (node (lf 11208351879) (lf 4228341811) (lf 15504023779) (lf 3195211)) (node (lf 117110136283269) (lf 5369282628) (lf 69826572574823) (lf 139653010145376)) (node (lf 125905424130181) (lf 5839167571) (lf 1728691) (lf 125905424130181)) (node (lf 11879702671) (lf 53332555767885) (lf 572024230805094494) (lf 11879702671))) (node (node (lf 92368171745412) (lf 8389107757) (lf 9003074083391570215076) (lf 3309933)) (node (lf 1543675913) (lf 3984911095072614285324) (lf 140203773452463) (lf 1543675913)) (node (lf 15503581351) (lf 522468140014780436) (lf 16443547829) (lf 15503581351)) (node (lf 132503030849681) (lf 139103053717709) (lf 141304359002353) (lf 132503030849681)))) (node (node (node (lf 2483101701) (lf 522450545680990228) (lf 15101321423) (lf 3227941)) (node (lf 1204243) (lf 55531042086981) (lf 132506789404841) (lf 123157382692916)) (node (lf 12819112087) (lf 14027448519) (lf 1007733) (lf 12819112087)) (node (lf 1532077) (lf 9076798002144061571222) (lf 17114833147) (lf 1532077))) (node (node (lf 1105927) (lf 12819161239) (lf 53332488618016) (lf 3211583)) (node (lf 5704425491) (lf 56630687883271) (lf 132507057823949) (lf 131955623329876)) (node (lf 29139809902597) (lf 7584096337) (lf 2007267) (lf 29139809902597)) (node (lf 15906349229) (lf 14967070931) (lf 141304224768221) (lf 15906349229))) (node (node (lf 1122313) (lf 12819325083) (lf 55531981545509) (lf 3342667)) (node (lf 116560313360516) (lf 181425459019852) (lf 69826572574767) (lf 139653412798566)) (node (lf 810742502202318980) (lf 5839151123) (lf 958549) (lf 810742502202318980)) (node (lf 16040452263) (lf 6510321741) (lf 572022031244836926) (lf 16040452263))) (node (node (lf 112161729937549) (lf 138551150198956) (lf 61029808136231) (lf 3244399)) (node (lf 1476558856) (lf 14832738501) (lf 1144045712428351662) (lf 1476558856)) (node (lf 26940786647049) (lf 9003002018649834406084) (lf 974935) (lf 26940786647049)) (node (lf 132503030800529) (lf 69825498701915) (lf 141304291885296) (lf 132503030800529)))) (node (node (node (lf 4630814725) (lf 103916265447573) (lf 17114587355) (lf 3309863)) (node (lf 3025491222364862709779) (lf 125907840311429) (lf 131957033566376) (lf 139650057355316)) (node (lf 999903581619568790) (lf 16040714439) (lf 1007735) (lf 999903581619568790)) (node (lf 3288703013) (lf 123709622509781) (lf 17114816699) (lf 3288703013))) (node (node (lf 1543626759) (lf 1107986675349635222) (lf 141302345441441) (lf 3178821)) (node (lf 696341) (lf 127007486173319) (lf 132507057627309) (lf 125358687682646)) (node (lf 55528894275589) (lf 101553901350691461298487312) (lf 2023651) (lf 55528894275589)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 141304224653501) (lf 3288719399))) (node (node (lf 2751537157) (lf 9224227824150620029082) (lf 522473088689405988) (lf 3211615)) (node (lf 1252047976952643590) (lf 14631420108) (lf 13503584177088541343790) (lf 1252047976952643590)) (node (lf 56627600613383) (lf 14295916691) (lf 8389566517) (lf 56627600613383)) (node (lf 1450033) (lf 8389369941) (lf 140204578824383) (lf 1450033))) (node (node (lf 13892722831) (lf 17114325179) (lf 531485236082032678) (lf 3252619)) (node (lf 12550627475) (lf 15906480269) (lf 62129789829200) (lf 12550627475)) (node (lf 26391030824968) (lf 9003002017000365523092) (lf 17114783975) (lf 26391030824968)) (node (lf 3557187603) (lf 69825364451415) (lf 3187075) (lf 3557187603))))) (node (node (node (node (lf 141838207991812) (lf 1532083) (lf 123710025195735) (lf 3293443)) (node (lf 2951623176328392572936) (lf 17114325167) (lf 9076870068535266394310) (lf 123154966773776)) (node (lf 4093911067) (lf 7449747535) (lf 132507192107217) (lf 4093911067)) (node (lf 6789194545579406164104) (lf 423386199232135190) (lf 2023639) (lf 6789194545579406164104))) (node (node (lf 10000375941) (lf 9002857885867424759956) (lf 1843297) (lf 3309867)) (node (lf 14161207443) (lf 1630279) (lf 68727060930605) (lf 1884262)) (node (lf 270353) (lf 1712209) (lf 1007667) (lf 270353)) (node (lf 7315365933) (lf 6241869907) (lf 68726792364093) (lf 7315365933))) (node (node (lf 10134560903) (lf 1531963) (lf 1859683) (lf 3211591)) (node (lf 5704687637) (lf 4765294601) (lf 1080994217999302828) (lf 125359358771296)) (node (lf 125905692598437) (lf 132506252353681) (lf 2056371) (lf 125905692598437)) (node (lf 7449600047) (lf 68725718605909) (lf 9335178535360133824700) (lf 7449600047))) (node (node (lf 335881) (lf 4094074925) (lf 9003074085041039229092) (lf 3342691)) (node (lf 14429642887) (lf 6241755205) (lf 140203907735727) (lf 14429642887)) (node (lf 11342766215) (lf 1744981) (lf 16980549845) (lf 11342766215)) (node (lf 11216124826914795126800) (lf 123709890928845) (lf 9445881521099197104318) (lf 11216124826914795126800)))) (node (node (node (lf 9798992004) (lf 33538661720085) (lf 140202833862871) (lf 3277079)) (node (lf 7674638256168252850316) (lf 6778691653) (lf 9076870067985174806694) (lf 138549740404776)) (node (lf 6241624097) (lf 7449862223) (lf 9445818464107209818288) (lf 6241624097)) (node (lf 483373) (lf 118211661586583) (lf 8389615675) (lf 483373))) (node (node (lf 13221666949) (lf 12819308711) (lf 53332622934096) (lf 3326257)) (node (lf 172051) (lf 5839052807) (lf 13429788193594314162220) (lf 123159530176596)) (node (lf 15033704592) (lf 6510223437) (lf 4501537042519412064306) (lf 15033704592)) (node (lf 11611185293) (lf 4501428942933745877018) (lf 563017030879117372) (lf 11611185293))) (node (node (lf 13355835527) (lf 12819341499) (lf 15436906723) (lf 3244363)) (node (lf 98966046916740) (lf 4698177544) (lf 62129856897103) (lf 126459138850916)) (node (lf 125906229502117) (lf 6107603027) (lf 9224480056518695862450) (lf 125906229502117)) (node (lf 16040468655) (lf 68725987057749) (lf 572024230805094462) (lf 16040468655))) (node (node (lf 92368641532038) (lf 139100906021045) (lf 9003074085041038983332) (lf 3342701)) (node (lf 2214780937) (lf 14832771277) (lf 131407143362735) (lf 2214780937)) (node (lf 15503515783) (lf 522464291522641940) (lf 16443416757) (lf 15503515783)) (node (lf 97318390276241) (lf 1008927827197329612) (lf 141304359002337) (lf 97318390276241)))) (node (node (node (lf 4630585349) (lf 522446697188851732) (lf 17114603743) (lf 3309861)) (node (lf 1543675923) (lf 55531042021381) (lf 132506789388457) (lf 125356405981236)) (node (lf 10403111055) (lf 14966989007) (lf 958563) (lf 10403111055)) (node (lf 1532079) (lf 9076770979996205891734) (lf 16980599003) (lf 1532079))) (node (node (lf 1543577607) (lf 855785096216887446) (lf 141302345490649) (lf 3277119)) (node (lf 46732801122323) (lf 12027736550504854511622) (lf 132507057823917) (lf 138552693194836)) (node (lf 55528894308389) (lf 6510223377) (lf 2007251) (lf 55528894308389)) (node (lf 15906218125) (lf 16846151899) (lf 141304224768189) (lf 15906218125))) (node (node (lf 2751537159) (lf 16845889723) (lf 59930162274341) (lf 3178833)) (node (lf 1237015) (lf 1695949) (lf 69826438291535) (lf 138554572243056)) (node (lf 1026915284316102788) (lf 12470404365078758055954) (lf 958517) (lf 1026915284316102788)) (node (lf 16040583343) (lf 8389402717) (lf 141304358985967) (lf 16040583343))) (node (node (lf 112161729912964) (lf 1564735) (lf 531485236082262086) (lf 3285391)) (node (lf 2147663880) (lf 15906480325) (lf 1974385) (lf 2147663880)) (node (lf 26391030841380) (lf 8117540287063797563540) (lf 8523800679) (lf 26391030841380)) (node (lf 1080961229026328744) (lf 53332690001999) (lf 141304291786976) (lf 1080961229026328744)))) (node (node (node (lf 9463472261) (lf 101716973625493) (lf 140202699579599) (lf 3326247)) (node (lf 10134659219) (lf 125908377182341) (lf 1941613) (lf 1736788)) (node (lf 999903581619568782) (lf 13893165199) (lf 974931) (lf 999903581619568782)) (node (lf 4094042157) (lf 14564376788) (lf 16846119099) (lf 4094042157))) (node (node (lf 2617434119) (lf 1107989974287171734) (lf 9445746397716005191888) (lf 3227973)) (node (lf 3556941829) (lf 127008023044231) (lf 139104127590605) (lf 126458199326806)) (node (lf 10773348923201055662084) (lf 132506252353743) (lf 2023635) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 1810525) (lf 9445872513900345131228) (lf 4228259887))) (node (node (lf 73733) (lf 1548349) (lf 522476937181429796) (lf 3293535)) (node (lf 1237139) (lf 1679437) (lf 140203907735783) (lf 1237139)) (node (lf 1324083581899038726) (lf 14698602707) (lf 7852564565) (lf 1324083581899038726)) (node (lf 62125695688745) (lf 8389369933) (lf 140203773386943) (lf 62125695688745))) (node (node (lf 11745222791) (lf 17114325179) (lf 131407277777095) (lf 3187075)) (node (lf 14698111123) (lf 8707854109071898083468) (lf 62129789829168) (lf 14698111123)) (node (lf 101716168335525) (lf 9003002018649834291348) (lf 17114783959) (lf 101716168335525)) (node (lf 1378133375302656018) (lf 69825364418639) (lf 3195139) (lf 1378133375302656018))))) (node (node (node (node (lf 1106053) (lf 1466515) (lf 140202833862875) (lf 3326211)) (node (lf 6493974569610265067656) (lf 1613893) (lf 9076870068535266394278) (lf 1376296)) (node (lf 4093911061) (lf 6375989319) (lf 132507191877809) (lf 4093911061)) (node (lf 8560118009301034123428) (lf 531476438915366934) (lf 2056315) (lf 8560118009301034123428))) (node (node (lf 11074117765) (lf 9002839869819446395028) (lf 53332690051153) (lf 3326251)) (node (lf 14161240211) (lf 5839118407) (lf 68726792429645) (lf 1966192)) (node (lf 794657) (lf 6510223439) (lf 811091) (lf 794657)) (node (lf 12685025453) (lf 8255152219) (lf 563017031416119388) (lf 12685025453))) (node (node (lf 11208302727) (lf 4228358203) (lf 6913040483) (lf 3342663)) (node (lf 46732801122309) (lf 5436399625) (lf 1135039063399170220) (lf 126458870415456)) (node (lf 99517145063557) (lf 1080987069898670284) (lf 1859795) (lf 99517145063557)) (node (lf 11879702695) (lf 6241869909) (lf 9445872510601273245884) (lf 11879702695))) (node (node (lf 92918464454791) (lf 68723570810925) (lf 8707908163813707907236) (lf 3178861)) (node (lf 1761431) (lf 7315497029) (lf 132507191861423) (lf 1761431)) (node (lf 15503532199) (lf 51132995624981) (lf 16980549813) (lf 15503532199)) (node (lf 97318524493969) (lf 139103322218709) (lf 9445881518900173848766) (lf 97318524493969)))) (node (node (node (lf 1089541) (lf 270245118056103956) (lf 15101321431) (lf 3326231)) (node (lf 7674638256168252850312) (lf 5704818693) (lf 132506789404901) (lf 139649252048936)) (node (lf 6241296397) (lf 7449731087) (lf 9445818464106941382832) (lf 6241296397)) (node (lf 163831125229612) (lf 9076798002144061571270) (lf 8523833435) (lf 163831125229612))) (node (node (lf 13221798021) (lf 12819308695) (lf 53332622934048) (lf 3227955)) (node (lf 3556941843) (lf 6912794631) (lf 13429788191944442740780) (lf 125358553464916)) (node (lf 1351717) (lf 7583965261) (lf 2023669) (lf 1351717)) (node (lf 15906218149) (lf 14832853203) (lf 563013732344234044) (lf 15906218149))) (node (node (lf 13355901063) (lf 12685107355) (lf 1876069) (lf 3260747)) (node (lf 116558232961156) (lf 5369282568) (lf 62129856897071) (lf 138553766936676)) (node (lf 125905692565637) (lf 5704933395) (lf 1024117) (lf 125905692565637)) (node (lf 12819226791) (lf 6510321749) (lf 572024230804963390) (lf 12819226791))) (node (node (lf 92368641532036) (lf 139100905971885) (lf 1892455) (lf 3162479)) (node (lf 17593662603272) (lf 15906513101) (lf 1080995317645164718) (lf 17593662603272)) (node (lf 1035923583082487942) (lf 522468140014665748) (lf 1040503) (lf 1035923583082487942)) (node (lf 132503030833321) (lf 1826911) (lf 141304358904033) (lf 132503030833321)))) (node (node (node (lf 2483200005) (lf 522450545680875540) (lf 140202699612375) (lf 3211559)) (node (lf 5570207763) (lf 11953940565911115702276) (lf 128108541542568) (lf 126455917625396)) (node (lf 855771900466610318) (lf 16040730831) (lf 958547) (lf 855771900466610318)) (node (lf 12483674284) (lf 9076798002144061472918) (lf 16980598971) (lf 12483674284))) (node (node (lf 2617319431) (lf 1107989974287270054) (lf 141302345474265) (lf 3326271)) (node (lf 172037) (lf 127008023109831) (lf 139104396091597) (lf 139652204838996)) (node (lf 55528088969221) (lf 7583965201) (lf 2007219) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 14698569883) (lf 139105067180253) (lf 8707709976289488437388))) (node (node (lf 73735) (lf 12550824091) (lf 522476937181675588) (lf 3211601)) (node (lf 5838659603) (lf 1794253) (lf 69826438291503) (lf 139654083887216)) (node (lf 1368103) (lf 14430150867) (lf 8389566565) (lf 1368103)) (node (lf 16040452239) (lf 68725718556749) (lf 141304358953199) (lf 16040452239))) (node (node (lf 9731956871) (lf 174826577149998) (lf 531485236082262054) (lf 3309935)) (node (lf 2147647496) (lf 13758931085) (lf 62129856946257) (lf 2147647496)) (node (lf 22542538801160) (lf 9003002018649834406036) (lf 8523800663) (lf 22542538801160)) (node (lf 1466419) (lf 69825498701911) (lf 141304157569248) (lf 1466419)))) (node (node (node (lf 10000343173) (lf 103915996881045) (lf 14967038159) (lf 3162411)) (node (lf 10403094675) (lf 125358554316997) (lf 68727060930661) (lf 1753174)) (node (lf 999903581619536014) (lf 16040845519) (lf 974899) (lf 999903581619536014)) (node (lf 7315267629) (lf 15034163414) (lf 1144052860663316666) (lf 7315267629))) (node (node (lf 4764917767) (lf 1107989973884518550) (lf 9445746397716005191840) (lf 3293509)) (node (lf 5704425477) (lf 117661570228358) (lf 139104127590573) (lf 131955757547606)) (node (lf 10773348927599370608644) (lf 123709085573265) (lf 2023603) (lf 10773348927599370608644)) (node (lf 7449485359) (lf 53332555817045) (lf 9445872513900345131196) (lf 7449485359))) (node (node (lf 2751602697) (lf 4094124085) (lf 130307766132901) (lf 3318163)) (node (lf 14429642899) (lf 5436448837) (lf 132507192058063) (lf 14429642899)) (node (lf 1324114368627269638) (lf 14430134419) (lf 7852564533) (lf 1324114368627269638)) (node (lf 62125695672361) (lf 123709890978005) (lf 9445881521099734106334) (lf 62125695672361))) (node (node (lf 13892968591) (lf 1564847) (lf 131407277777063) (lf 3219847)) (node (lf 14698373275) (lf 1695823) (lf 62129789599792) (lf 14698373275)) (node (lf 101716705222823) (lf 1761367) (lf 2089207) (lf 101716705222823)) (node (lf 1482931) (lf 12913153249393756520526) (lf 3227907) (lf 1482931))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 15101321435) (lf 3350935)) (node (lf 7674566190327676371080) (lf 5704884293) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 6241394709) (lf 7449731143) (lf 9445818464107210014928) (lf 6241394709)) (node (lf 8560081976655523119240) (lf 531472590289027094) (lf 8523849851) (lf 8560081976655523119240))) (node (node (lf 13221601413) (lf 9002857884217955877012) (lf 53332690051105) (lf 3178801)) (node (lf 7748434236364146507923) (lf 6912860231) (lf 68726792429613) (lf 2064508)) (node (lf 6509830161) (lf 7583965263) (lf 811059) (lf 6509830161)) (node (lf 15906250925) (lf 6376087635) (lf 563017031416119356) (lf 15906250925))) (node (node (lf 13355786375) (lf 8254890043) (lf 194620404039779) (lf 3162443)) (node (lf 117110136283283) (lf 5436383241) (lf 1957999) (lf 138553498501216)) (node (lf 125906229469349) (lf 1728595) (lf 1859763) (lf 125906229469349)) (node (lf 12819243183) (lf 8389369947) (lf 2089087) (lf 12819243183))) (node (node (lf 92918464454789) (lf 8389107765) (lf 9003056068993060733092) (lf 3195245)) (node (lf 14429642887) (lf 7315628109) (lf 140203773452495) (lf 14429642887)) (node (lf 127004935774343) (lf 522468140014780484) (lf 16443547861) (lf 127004935774343)) (node (lf 132503030849705) (lf 139103322218701) (lf 9408965512754617893054) (lf 132503030849705)))) (node (node (node (lf 1409359877) (lf 522450545680990244) (lf 140202833862863) (lf 3178789)) (node (lf 7674638256168252833928) (lf 6778560517) (lf 128108608659625) (lf 1474612)) (node (lf 270233571573268492) (lf 4058707078566841466894) (lf 9445818463007429755056) (lf 270233571573268492)) (node (lf 1433773) (lf 8191327264458147414166) (lf 8523833403) (lf 1433773))) (node (node (lf 7231862348606289805445) (lf 12416508055) (lf 53332622835744) (lf 3309875)) (node (lf 5704425491) (lf 56630687948871) (lf 139104396091621) (lf 126458065109076)) (node (lf 29140078370853) (lf 62128917192781) (lf 2056437) (lf 29140078370853)) (node (lf 12684992653) (lf 16846135515) (lf 141304224768237) (lf 12684992653))) (node (node (lf 13356032135) (lf 16845873339) (lf 59930162520133) (lf 3293515)) (node (lf 116560313360530) (lf 5369266184) (lf 69826572574799) (lf 138553901154406)) (node (lf 125906229436549) (lf 6107619411) (lf 958565) (lf 125906229436549)) (node (lf 11745419407) (lf 68725987057741) (lf 572024230268092478) (lf 11745419407))) (node (node (lf 112711552868493) (lf 103916332548268) (lf 61029808365639) (lf 3211631)) (node (lf 2147663892) (lf 14027432077) (lf 1144046262788145326) (lf 2147663892)) (node (lf 1384489) (lf 117112149942421) (lf 974951) (lf 1384489)) (node (lf 132503030833297) (lf 53332690034775) (lf 141304224686305) (lf 132503030833297)))) (node (node (node (lf 4630683653) (lf 103916265447589) (lf 14967070935) (lf 3227943)) (node (lf 5570224147) (lf 125908377247941) (lf 131957033582760) (lf 138550545711156)) (node (lf 999887088542466190) (lf 14966972615) (lf 958515) (lf 999887088542466190)) (node (lf 1417261) (lf 9076798001593970114710) (lf 17114816731) (lf 1417261))) (node (node (lf 4764803079) (lf 1107989974287270038) (lf 141302345441489) (lf 3350935)) (node (lf 434197) (lf 118211393151111) (lf 139104396091565) (lf 123159664394326)) (node (lf 55528894341157) (lf 62128917192721) (lf 2056439) (lf 55528894341157)) (node (lf 1433647) (lf 16846119067) (lf 139105067180221) (lf 1433647))) (node (node (lf 2751537159) (lf 16845856923) (lf 522476937181675556) (lf 3162451)) (node (lf 5838659591) (lf 1794255) (lf 13503521126143398363182) (lf 139654889193596)) (node (lf 56628003282983) (lf 14698586323) (lf 8389566549) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 6241820749) (lf 140204578824415) (lf 8781505959783715618958))) (node (node (lf 11745239183) (lf 1564859) (lf 531481387455791142) (lf 3342703)) (node (lf 1269787) (lf 15906611405) (lf 62129722499121) (lf 1269787)) (node (lf 26391030841352) (lf 9002984002601856041108) (lf 7986798679) (lf 26391030841352)) (node (lf 3959857203) (lf 69825498701903) (lf 3162371) (lf 3959857203)))) (node (node (node (lf 11074084997) (lf 6936804533563976614036) (lf 17114587351) (lf 3195179)) (node (lf 12013707411) (lf 116561924366468) (lf 62129722662989) (lf 1835104)) (node (lf 999903581216882830) (lf 16040714383) (lf 1007715) (lf 999903581216882830)) (node (lf 4094009381) (lf 15034163412) (lf 2072701) (lf 4094009381))) (node (node (lf 4765048839) (lf 12416622761) (lf 9445746397716005126304) (lf 3342661)) (node (lf 5704687637) (lf 126457663250566) (lf 130307497500845) (lf 138552827412566)) (node (lf 99517413531813) (lf 132506252353741) (lf 2056419) (lf 99517413531813)) (node (lf 4228243495) (lf 68725987057755) (lf 9445872513900345000124) (lf 4228243495))) (node (node (lf 139273) (lf 68723570860085) (lf 130307497435301) (lf 3162467)) (node (lf 14429642899) (lf 6241787981) (lf 132507192058031) (lf 14429642899)) (node (lf 11745435815) (lf 14698569875) (lf 7852433461) (lf 11745435815)) (node (lf 62125695639569) (lf 139103322218715) (lf 9445881521099734106302) (lf 62125695639569))) (node (node (lf 927837190414786694) (lf 17114325167) (lf 128108608413863) (lf 92368640737296)) (node (lf 119859250946194) (lf 5436465223) (lf 62129655382064) (lf 119859250946194)) (node (lf 101716168335497) (lf 52232641372183) (lf 16577781975) (lf 101716168335497)) (node (lf 12550840499) (lf 12913288357932669026382) (lf 3252619) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ea36cc2a90701 0x8a2119c2330a7a 0x8da10fc21f0a6a 0x161c2e6422983fa) (w 0x1b6e1a483848477 0x1b762d2852106cd 0x1b7e28d85210b99 0xe0e1c4851b0705)) (q (w 0xe262e2852f0b81 0xe0a28dc0bf0421 0x14c423545c18552 0x151c242446588ca) (w 0x15042ee446b8a7a 0xac15045c58a76 0x16ec1b88375095e 0x1b861ab85630b26))) (q (q (w 0x1b8e28e85290709 0xdce1bd853306e5 0x158c2dd854106e9 0x158c2c885ba86f7) (w 0x1b9e1a483688dcb 0x16a2374c57b0721 0x14ec1ca46eb8b0e 0x80c07f438f871e)) (q (w 0x11142394395840a 0x1a8425786e48ddb 0x1a6c35386a90d4a 0x1bc633e86488ddf) (w 0x16fa379c5910b7d 0x1bd62f5859104da 0x116237bc2810465 0xa0411b46f98a4a)))) (q (q (q (w 0x1bf635486fb8afa 0x172237fc5870b91 0x1c0e1c087018a42 0x172a1b6c55106d9) (w 0x16442de47058b0e 0x1c262f586f28e0f 0x170a385c56d0b95 0x832386c3bb0936)) (q (w 0xe22106c2150a2e 0x15b42e64215895e 0x188c32e864e8a2f 0x652387c18d05a2) (w 0xc34381471189c6 0x9cc11b43098612 0x6343038624861b 0x1c0e2be82368c4b))) (q (q (w 0x1162389c34906d5 0x19e430447158a4e 0x1836303860c8c13 0x122238bc4b50711) (w 0x57c11947198b02 0x9e613c81948e37 0xe2238ec44508b1 0x1544389471f8936)) (q (w 0x1c862c685cc8e27 0x1c8e29d85490471 0xdaa392c5930771 0x188c0c647278a52) (w 0x1ca626485d08c47 0x11ca395c5350b75 0x143a396c4450992 0x8e2397c4b703da))))) (q (q (q (q (w 0x99c2d447318b06 0xebc2a5473387a6 0x166e2cd854a8e6b 0x177239bc5290421) (w 0x19e42fe47398b22 0x1cf600186210e77 0x118423381ad0989 0x1d0613681948e7f)) (q (w 0x1d023a1c3bb06f1 0x1cec325474184d6 0x179a39dc2d10006 0xfd41c047458a86) (w 0x181c30247478aea 0x181e10080a68c0b 0xd9c3a4c52508a9 0x9dc0d481948e97))) (q (q (w 0x7f411482250446 0x1d3e101854a8e9b 0x16923a8c2030329 0x14941b547538b0e) (w 0x1d5e2c9854a8eab 0x1a823acc13308b1 0xcc4218475b8516 0x14340d385068ebb)) (q (w 0x1d7e2cc81948a0f 0xa3b0c28b06cd 0xda22fec5ff0bfa 0x166a2ffc2130a52) (w 0x18c165459b86b6 0x1d9617285a48ec7 0x1d460b48751046d 0x8823b3c0a906d9)))) (q (q (q (w 0x5840ca476983fa 0x1dae13985ca82c3 0x1db603183310599 0xb2239ec73d0319) (w 0x18840c6476f8662 0xda429085a48c43 0x1dce28f84548ee3 0xb423bac12101e9)) (q (w 0x14842d4464b8c96 0xb223bcc3670eef 0x1c9c109477b8516 0x1a23bfc55f0efb) (w 0x6a4111401f803e 0x157c05f82128f03 0x18c02f867e8f07 0x1e1625e84628cff))) (q (q (w 0xa3c3c5230b99 0x10b22fbc5f90bee 0x49421645f9879a 0x1e2e06983828f13) (w 0x4b409984670d41 0x1e3e05480ee8f1b 0x119a3c8c5910bbd 0x93c13847938536)) (q (w 0x12742d247958362 0x1e6614085e68f2f 0x16a23cdc13302e9 0x1e6a3cec2110a46) (w 0x8142a5479f80c6 0x59434247a186b2 0x1e961aa83908f47 0x95612b82550a95)))))) (q (q (q (q (q (w 0x95e25182650b4d 0x1bc616886f10cb1 0x73c03f44018802 0x1e9e0d4827080ff) (w 0x115a3d4c35506ed 0x1eb610987ab8a4e 0x11ca3d7c06302ed 0x17223d8c3870a4a)) (q (w 0xf641b447b38992 0x1ede27481948f6b 0x160c06f835d0725 0x1d6c2ad836a8f73) (w 0x111423a47bb8d42 0x1bf606986fc8f7b 0x1efe026804f0471 0x13ba3e0c12d043d))) (q (q (w 0x135438747c38632 0x149423b44d589a6 0x1f1e22484848f8b 0x11023e4c4c90f79) (w 0x102422047cb881a 0x12742d344418676 0x1f3e24e845a8f9b 0x894111824b0f4d)) (q (w 0x1f4619a82ce8f4f 0x8d23e9c07703ad 0xaa423b47d582d2 0x153437547d7888a) (w 0x1f662b6823a8dd7 0x1f023d2c3990f49 0x1f141c047c18152 0x15341b447c58552)))) (q (q (q (w 0x16f23edc3d90692 0x15b439447dd895e 0x1f7e15483868e53 0x1ed2023c047090d) (w 0x15c436d47b58aa2 0x1f8624584968db7 0xb3a3f1c02108cd 0x151c11247e5850a)) (q (w 0x181400147e78a62 0x12342bf84868c0b 0x18416747e98892 0x1fb619a84fe8fd7) (w 0x89213cc27f04f1 0x8d23f7c569029e 0x9fc2ef87f183a2 0x8e23f9c57d0b22))) (q (q (w 0x7360fe8229039a 0x1fd629b8595032a 0x8923fbc5810451 0x132427d47818f02) (w 0x1fee127854a8ff3 0x1d323fec44508ed 0x15dc3eb474d839a 0x6b60d683888faf)) (q (w 0x1fce0fe87f30e81 0x118a3ffc3e506e9 0x77c3524801834e 0x138c3af48038d02) (w 0x11a2402c5e50bc2 0x1782403c5bb0a7e 0x20263af819504f6 0x178e2f185370bc9))))) (q (q (q (q (w 0x54e01281ab02a5 0x1e5203fc04900fd 0x159437a45e58b6e 0x1e162b087848deb) (w 0x1b623c9c5670f25 0x15743ac47958aee 0x201e2b088068eb3 0xc223a8c5810ea1)) (q (w 0x15dc23c430987f6 0x1f7e2bb87de9017 0xa301c6030005 0x180400145fb8bf6) (w 0x180630e818c8007 0x7ea0c6c61f0319 0x18bc0fd461d8c5a 0x187e32382d083f7))) (q (q (w 0xb42316c64905a1 0x193c168462f8c9a 0xb4632882d08c8f 0x111a1a9c65706a5) (w 0x198422346498cc6 0x111e32f84468c9b 0x19b2320c67b0c81 0x19ec300464f8cf6)) (q (w 0x187e33d861e8c03 0x111a1a9c67b06a5 0x19f433344478cf6 0x17ee33e85fa8ca3) (w 0x18b20c6c67d0319 0x19e4308462d8cfa 0x185e33c86168c23 0x187231dc6790c75)))) (q (q (q (w 0x19cc001461d8cf2 0x18be339862e8007 0x196a31ec65d0c79 0x197430146578cba) (w 0x191e32e86468c07 0x186a31ac6370c69 0x18dc315461b8c6e 0x18de3a882328c57)) (q (w 0x1b8232dc5730f91 0x15d4184465d85aa 0x197e29382128613 0x116a330c1330f59) (w 0x1c5410746638266 0x7dc39e46678266 0x844098866d83f2 0x15743334673841a))) (q (q (w 0x19e62ac87cc8ccf 0x121a33dc5550f99 0x1b860b2867d8b02 0x130c3a8c1b10b7d) (w 0xdcc17985410f5b 0xf941bd856306ea 0x1e04138822286f7 0x1c0a3e4c5430b32)) (q (w 0x153c356470384f2 0xaa434a47cd8aa2 0xd4415585fc901b 0x892407c3850706) (w 0x15940fe8811828a 0x1f2629787c89027 0x1b323d6c7ad0b75 0x1a4a40ac54d0a9e))))))) (q (q (q (q (q (q (w 0x1eb240bc54f0aa6 0x5e240cc37105e6 0x83a40dc1df00ba 0xde240ec1330aba) (w 0x148c40e481f850a 0x131c2e546798cf2 0x208629f85850916 0x1cea411c0290441)) (q (w 0xdb2412c34d0696 0xcc416748278172 0x20ae05c80f49053 0x2092416c32f0861) (w 0x1c9c108482f80a6 0x55c0ac873c8e4f 0x20c62c885e08e7b 0x20ce096815502e5))) (q (q (w 0x1c8241ac06301e9 0xcbc168472187e2 0x16341d548378652 0x20e624f84f88757) (w 0x3d241dc5410725 0x182c06c483d816a 0x1c3427f40038006 0x374053460b8862)) (q (w 0x37605c8368814f 0x20ba386c03b0005 0x2e407a836900b2 0xca4197882f879a) (w 0x191c33484ac907f 0x21061a58368895b 0xd9a227c44f0a55 0xfc421643bd877a)))) (q (q (q (w 0x15ec20f88309087 0x211e2bd8830908b 0x13f2424c2f70985 0x15bc239484b898e) (w 0x213e2ca85be909b 0x210a416c3c91059 0xbd403948438782 0x2ac05a870c90a3)) (q (w 0x18c07a80f302ee 0x214e03181788e1b 0x10c242ac2f70b7d 0x20b41e6882f0652) (w 0x5e422984fe8653 0x20b60318331059e 0xb3a417c55b0651 0xca242bc0630516))) (q (q (w 0xca6092869b0f9a 0x1d0a3e6c06301e5 0x3d421882850152 0x1d0e0318331059e) (w 0xca434e856506aa 0x127422a4329824a 0x216e2c3867a90b3 0x16241238625106d)) (q (w 0x91e2d685a50862 0x91a41fc83f0861 0x1a6c1e5849d024a 0x76c0ee86a70d42) (w 0x1b3242ec329102a 0xf2c41f482f905e 0xca440a8125105e 0x20bc41686ac905f))))) (q (q (q (q (w 0x4943a146ad90ba 0x10c23a1c3550ad6 0x4941e9824709ee 0x1ab63a186ac848f) (w 0x9843a1c58b0b51 0x20fe2bd85e6905f 0x20b40ed81dd048d 0x205435686b90d7e)) (q (w 0x6f42e542478652 0x6f42e843298376 0x7f411346ad8376 0x3cc01d8174905b) (w 0x1944314485d80a6 0x67417081e30956 0x187c33284aa8ca3 0x217e0ce82e10957))) (q (q (w 0xc0442f834b0ec1 0x1d2a3b0c431085a 0x4942a787610516 0x6742554761848e) (w 0x2186300862690bf 0x187c329486383c6 0x1f4e13e87d28ca7 0x20c2432c5e90e71)) (q (w 0x183416848678502 0x78a306c85d01b2 0x187c0ca8627036e 0x664416826d04d6) (w 0x2a4049860d025a 0x18c19580f501e6 0xfc42b28301048e 0x152c26d844a90d3)))) (q (q (q (w 0x15ec2f4873903fa 0x1a9435483550b22 0x1882435c5650d36 0x21aa30ec2490c3a) (w 0xccc43483ed048e 0x494218842d0ec2 0x39c06f800a8ec3 0x1d863b086a690d3)) (q (w 0x78c435c62b05a1 0x1694194819b094a 0x161c37583f107ee 0x14aa436c54f0ada) (w 0x21b2437c4d7088a 0x21b621882470666 0x129e253819b0b59 0x21c625282910e95))) (q (q (w 0x153c253882f10c5 0xc01e8762894f 0x5d4049813508a6 0x169403180f501e6) (w 0xc042a784010b12 0x1dcc2d248738862 0x21ca43ac4a505ba 0x10c443a84a70372)) (q (w 0x21b4199854f024a 0x1d8412381250862 0x1d8620f86a8894f 0x11da253c4a70f11) (w 0x2f407a486d807a 0x111422b487380b2 0xa4441248778a9e 0x11ca43cc36906da)))))) (q (q (q (q (q (w 0x21b243dc3050616 0x107c2f0486d8076 0x1aa42c882810af6 0x136c286487d8d4e) (w 0x2206222845490ff 0x220e0ae806302e9 0x1a9c2b28741044d 0x192a443c1fd110b)) (q (w 0x2a44434889864a 0xf44316488781ea 0x221c0db81e30c52 0x221e096819902e2) (w 0x116a445c2e70955 0x17f2446c2e305ce 0x172a447c64b0156 0x78c26b818b04ea))) (q (q (w 0x18cc31586750652 0x18bc16886470a3e 0x223442f887708ae 0x109c2b6854f110e) (w 0x20a315c3f70742 0x4d40018039021a 0x223430640398126 0x3cc07a80930072)) (q (w 0xe841fb862b00ba 0xe62a78427084a 0xd941d1809506a5 0x20e072823c80bb) (w 0xc0c43740958b06 0x1742e685c90c3a 0x189c2c780930c9e 0x78c43180f301ea)))) (q (q (q (w 0x1ab4103819902e2 0x19dc30d8882821b 0x147c2e4830309ae 0x43442e887708ae) (w 0x15b4356854f0ca2 0x4942178333085e 0xe612384a70072 0x43611385430b7d)) (q (w 0x1aa40b8c5e90d49 0x109643e81e38d4e 0x1092086c5650219 0x21b201cc2470072) (w 0xde2123c56f088a 0x15bc3fe442786aa 0x186e02c883c8c1b 0x172230ec0630599))) (q (q (w 0x18ae1fb842f0606 0x2a327c7730b4d 0xf4c01c4651805a 0xda201cc6a1094e) (w 0x17d204bc0af012e 0x129e2f085e709b6 0x1ef23fec285084d 0x9cc2e647bd8ade)) (q (w 0xb74170874a90bb 0x217e2c785ca8e97 0x1c1a01cc0390e19 0x1c362b2826d096e) (w 0xe2437c4c70ed5 0x17a43794039824a 0x55411e46f38aca 0x19a4254487d81a6))))) (q (q (q (q (w 0x19dc26b46698c8e 0x179c11883969107 0x223624d850e910f 0x1a72448c5890b51) (w 0x5a424240398072 0x17a4386489389be 0x225e29f85e6912b 0xd9a44cc355072d)) (q (w 0x14642e7489b8696 0xa3c16545cf8ba2 0xddc17882a08ba3 0xdde00380c706ea) (w 0x10b244ec5950b79 0x74c404489f8602 0x1c3638688470e72 0x6543a084b70b79))) (q (q (w 0x228e14282ca9143 0x191a452c2831009 0x192a453c3f707e2 0xef2454c3f707e2) (w 0x39437d43bd8696 0x22b618c85e69157 0xe5a457c333085d 0x22ce06988b18546)) (q (w 0x22d61cb8545090d 0x88a45bc0c70015 0x74c27648239046 0x1b92423c8470e72) (w 0x177a45cc4b507d2 0x1f5245dc4e30506 0xc5427747d584fa 0x22fe05c87b4917b)))) (q (q (q (w 0x155414484a508a9 0x230e17982a09183 0x21c243dc87b085d 0x227c21848718aaa) (w 0xc0c17f8472913f 0x2a43dc87b118b 0x1362032c06500ce 0x57c11a48c78cde)) (q (w 0x232e20a838c9193 0x233614980bd06d9 0x147c2f384c708e9 0x233e2b785a90b0a) (w 0x1ca457c127115d 0x6e045808d0036 0x1e42039c0d30465 0x17bc2dd48d18afa))) (q (q (w 0x23561f2837291a7 0x193a46bc4af0b75 0xa2c24e864f8aaa 0x236e14582ca91b3) (w 0x1152023c045008d 0xcc421748dd8936 0xe4418b82be91bf 0x238e153847291c3)) (q (w 0x12f42e148e58996 0x12cc0a5846291cf 0x23ae224846291d3 0x1fc2476c5750475) (w 0xd541c947f183a6 0x209e145882691df 0x12aa478c1250bf1 0x35c30248f38342)))))))) (q (q (q (q (q (q (q (w 0xb4440788f581aa 0xc2418748f78c96 0xc3e26782a50613 0x21623d9c5730f65) (w 0x184432548598aaa 0x23ee012808491f3 0xe2247ec05f0fa1 0xf6441348ff87ca)) (q (w 0x240e07388ee9203 0xdb23a4c74906d5 0x161c38549058516 0xe841d383688e17) (w 0xdc40158374920f 0x242e092882a9213 0x243605c812501dd 0x494487c0b701dd))) (q (q (w 0x244e27185e29223 0x1772389c0c30e25 0x178a48ac57909b6 0xde248bc4e1081e) (w 0x10842f1445f88be 0x99c108491989c2 0x158c3ff491b816e 0x1c6038802e923b)) (q (w 0xe4e1c883170725 0x247e1c6804d0721 0x3ca490c4af08c5 0xadc1cb492380be) (w 0x24961dd8788856f 0x1c2a46bc56111ad 0x12bc44e49278992 0x24a60e3850a913b)))) (q (q (q (w 0x119a495c1b30989 0x100c392492d8892 0x1f762b087dc8e4b 0x247a497c1b10989) (w 0x17a4386493186b6 0x24ce09684648e1b 0x125249ac4e50a11 0xafc1c6493782de)) (q (w 0x24ee1ad83909273 0x8f249ec1650311 0x15f42a4893f8502 0x250e191843e9283) (w 0x17bc10a494587da 0x25262c1823c928f 0x164425785e90b75 0x70426c494b8ac2))) (q (q (w 0x1e662be8798929b 0x253e1f2856306e1 0x25461f285eb0dc9 0x170a4a9c1650471) (w 0x15a411249558776 0x131c3c8495783fa 0x6ac0a849598afa 0x24fe2be893e8357)) (q (w 0x255a4adc23f0445 0x24fa4aec23f028e 0x11cc0aa84c70e8a 0x72c277474588ee) (w 0x25862c0823492bf 0x1d3a4b1c5790905 0x15e4244474f8b02 0xb40a8448989b6))))) (q (q (q (q (w 0x11dc0e0815a92cb 0x1124370496788e6 0x1de61e5877892d3 0x25ae0d381b30115) (w 0x25b61ac80c70c0d 0x1c961ef835b0e49 0x9dc3a088e70329 0x9e446848e784fa)) (q (w 0x6c4125819491a3 0x60a4b7c5bf0b76 0x842014c029003a 0xd6c465466d8cda) (w 0x161c39948cb8af6 0x5040f581868e67 0x12fc234497180ce 0xb640a6829912e7))) (q (q (w 0x53629785970ebe 0x13b24b4c48f12d1 0x20424bac1d5063e 0x1f52408c56b0192) (w 0x740c447d58b02 0x2e43ed4977828a 0x1f1e0b487c68fb7 0xe12373c5510dcd)) (q (w 0x52c3c247018e02 0x136c2bc879092f3 0x25ee12d85c28f23 0x10aa4bec2e50591) (w 0xbcc14f497f8776 0x179c2a083969303 0x161c1fa85c89307 0x261e09180f4930b)))) (q (q (q (w 0xaf24c4c2c10855 0x1b84242898b8632 0x263e12d871e931b 0x18ac17f85210e8d) (w 0x1f1e2c087c68c57 0x143a016c02d053d 0x1ffa287c4b5067e 0x1ffe1aa85630732)) (q (w 0x1e42495c2f91255 0x8fc40947918bd2 0x22762b0889c9027 0x1972481c5831205) (w 0x1574331465d87c2 0x1f262c887c88cc7 0x21c21bbc56b06ed 0x1564399487187aa))) (q (q (w 0x1bbe0f186ee8e67 0x1d2a393c55f0e4d 0x14543bb474b8ab6 0x211e2bd88468eef) (w 0x5323d8c5770f61 0x1574330414d8a7e 0x208629b88208cc3 0x21d2450c5651141)) (q (w 0x15ec44348758aaa 0xc3e1fd830e910f 0x129a380c5750e01 0x153446744a78af2) (w 0x1ac002806c919f 0x33c00380d080d7 0x33e2b9872c80db 0x2612068c35906ed)))))) (q (q (q (q (q (w 0xb7c3a543778aea 0x1d2e16f88748e5b 0x1c32187c327061d 0x150422f470d8af6) (w 0x4362df8389021a 0x84a22fc5530421 0x17ac39c48758272 0x26460f48680930b)) (q (w 0xe224c9c44b0a95 0x3541c3499585e6 0x265e2bb82a906a2 0x11ca433c57d10cd) (w 0x266e22289998552 0x152a45ec1cb1179 0xe224cec5910afa 0xda24cfc4b704da))) (q (q (w 0x56a4d0c5250a26 0x144c32f49a3806a 0x18b432c83fe8a27 0xa2424f845487ff) (w 0x22da28ac5250a2a 0xd6c1cb46598192 0x66409e48b78af6 0x17542e9854a934b)) (q (w 0x15e43db848a8ba7 0x15ec20583968bab 0xe8c1d3842a8f6f 0x6e40e084fc8747) (w 0x269e1cc894e874f 0x17224adc1fd12b5 0x1c3a4d4c58d07f2 0x146a4d5c3f907f6)))) (q (q (q (w 0xcf416c451b83ee 0x17ac43343418682 0x10bc16f842c935b 0x147628e8786935f) (w 0x11240b2848f0909 0x8e40af81948f0f 0x26c629b85430b2a 0x26ce09d86030c25)) (q (w 0x26d6310861702b5 0x84a4cac2f11329 0x150c39549b78266 0x15b42b786d08e57) (w 0x2941da80fe8da3 0x84400a89b29373 0xc0427c49b3841e 0x116a4ddc4cf0b92))) (q (q (w 0x154c145836b0416 0x26fe11f8768937b 0x15fc0b382bb090d 0xfcc1f7864a82cf) (w 0xf64061879c9383 0x270e13c85e68f3b 0x254a4e2c2870e75 0x8fc40849538b02)) (q (w 0x271e05f86e69023 0x12124e4c5810f0d 0x250c16449cb891a 0x273615e848a9287) (w 0x34c4e7c0bf01e1 0x274e162847893a3 0x1c3a4eac3490f29 0x2dc10644a38946))))) (q (q (q (q (w 0x1f9603187e493af 0x276602f812301e5 0x1e2e11e82a30f15 0x2596231896508c1) (w 0x17f41e283d70c95 0x269e1aa89a693b7 0xf942b183551211 0x277e0fe823493bb)) (q (w 0x27860fb81f90e79 0x1ca4f1c6110c41 0x2fc393407384e6 0x1336266870e93cb) (w 0x237a4f3c5870b4d 0x180c30c49e987ea 0x4b410649eb92ce 0xcc41fa842a93db))) (q (q (w 0x12e02582be93df 0x83a1dfc3bf0855 0x134c2e4442b83ee 0xa2c39349f187ee) (w 0x7e400149f3817e 0x194e329833893eb 0x27de09a829308b1 0x27e60ac82b10c19)) (q (w 0x10c2415c0631055 0x27ee19582cf05c6 0x3c204bc0970005 0x18c413a49fd80c6) (w 0xf642d2418d831a 0x27fe03182ce8c63 0x1c3a500c1bf02ed 0x1692501c58d0b1e)))) (q (q (q (w 0x169a2c4c5890742 0x8a2502c58b04be 0x66c3874229847e 0x282602682bc940f) (w 0x2166222828b10b1 0x282e27e819d09f1 0x10c2506c3d30f11 0xf4421843c98792)) (q (w 0x13e2508c32f141f 0x284e25085a505be 0x160c50ac0e50f49 0x4941e9875c942f) (w 0x1e762a9879c9433 0x1ecc50dc51f08e9 0x144c3ac4a1d8992 0xdb2289c1330516))) (q (q (w 0x68c27f4759851a 0x1be614586f8943f 0x288602980d701e1 0x288e185830109f9) (w 0x5e24d6c4131359 0x17ac4184a258032 0x18141588386944f 0xe8444d4a2991ea)) (q (w 0x28ae145836a9137 0x178a516c5510692 0x136c20982810bda 0x15441e18890945f) (w 0x28c61d0888e9123 0x28aa516c0b91459 0x26b43544a2b8aa2 0x6e40ae4a338d3e))))))) (q (q (q (q (q (q (w 0x26a20aec17502f2 0x62c0fd49a98ae2 0xe940ae852b027a 0xa9447b86150c26) (w 0x17ec301864900c6 0xe0406b80d511ea 0x7f449f41fb85c6 0x19262c585a6874b)) (q (w 0x81c4ea828d03f5 0xda41b585710db6 0x28b405c83490aa2 0x187418082d083f7) (w 0x1aa24eac37f11ea 0xa344ea43a5874a 0xdac17181fb120e 0x27f41a4855106d2))) (q (q (w 0x5d44d2817683f7 0x7ee05c81fa934b 0xdac1c382c301e1 0x7ec3424a2d8692) (w 0x28d62d1820c83f7 0x1a5c34889ad0d31 0xa941e288f68d2f 0xb8c2b883490702)) (q (w 0xd242a8836906d6 0x1a3c085820c8d33 0x21cc2a8834906d2 0x15441b586990032) (w 0x2fc34746998692 0xdaa0fdc1fb0d32 0x28b234cc0bd051a 0xdac171890713aa)))) (q (q (q (w 0x15442b8834906d2 0x1a620fdc0b903f6 0x7ee0fd85510692 0xf1447a82a505a1) (w 0x7ec342469985c6 0xb4431a827490e7 0xa9439d46358386 0x4c51249d5851a)) (q (w 0x28de0b58486944b 0x14dc2c2885d046d 0x30606089da90bb 0x3e007801502f1) (w 0x5e24edc61502b9 0x9142e64a39833a 0xcfc16c4a3b8b1e 0x28fe21f833b147b))) (q (q (w 0x1882520c57d0479 0x2902521c1dd03b6 0x97c2154a4584f2 0xd9c4c483808857) (w 0x26261a485710aa2 0x201a442c8850d1d 0x12bc10a825b13da 0xa1c15589d493db)) (q (w 0x291e2f7869e93ab 0x1b22524c2e509fd 0x940d54a4b90ce 0x2924168402588d2) (w 0xb9425641ab906e 0x293639e84749493 0x293e35485eb0d3d 0x294609782630419))))) (q (q (q (q (w 0x15e422484db1395 0x1b1c5278a4a9397 0x292e1f683f307f6 0x302529c53f08c1) (w 0x13a44c240c18162 0x118252ac7410af2 0x29543514a57891a 0x542384c5650e12)) (q (w 0x112452b4151897a 0x7ee0b781fa94ab 0x1c2a52bc0e10465 0x113a52cc1c1037e) (w 0x148c2d3444f8b42 0x2c605883688b43 0xb42060c0c106d5 0x2e43734a5b9452))) (q (q (w 0x123c3ef86a294bb 0x244a52fc6a10d0a 0x29863a089138506 0x298e2be82790bc1) (w 0x83a532c86d12cd 0x8fc4394a678a46 0x24b6247892c94d3 0x16a2348c0bf0d21)) (q (w 0x29843794a6794ce 0xf3452e46f38bd2 0x15a40a3892c94c3 0x59440586c4925b) (w 0xc14185823502aa 0xf5c2be83ff0502 0x29a40fe8a5d0742 0x1a1e53081fb0d0e)))) (q (q (q (w 0x1a9a405c2791191 0x1a1e34387db135a 0x1a5a464c0b91459 0x1a1c53086978fb6) (w 0x79c0f681948d0f 0xb8c52583fe945b 0xd24530869106d6 0x81c52e83a10aa2)) (q (w 0x1a9a1d0c7db0d0e 0xf641d084231466 0x25a435143a194ba 0x15a40a389be8d0f) (w 0x9f413b81948d23 0x259e222896684ef 0x1a3a1d0c3a10d51 0xf344c44a4b94d2))) (q (q (w 0x18544b349898742 0xcde19b868094bb 0x298620c842105b1 0x16fa535c4bb05b1) (w 0x1bea536c5650e82 0xe8436d80d303fa 0x1bdc0b2880c8df7 0x1bec36d80d30702)) (q (w 0x21cc1d085710692 0x1bec53486968df7 0x275406046979312 0xf142a88349054a) (w 0x1a5e05f86968183 0x1a5c1b480d50181 0x15c41c0803d0aa2 0x3061d086db0692)))))) (q (q (q (q (q (w 0x124426d81ed0a11 0x30606086a88743 0x254a327c9bd0c9d 0x126c22b469783fa) (w 0x203606d800a8df7 0x9f4119895381c2 0x204c4ad874102be 0xa4c52d495b8aca)) (q (w 0x1a8c22284590522 0x334048809b0d2e 0x26fc41186a1025a 0x15441a483630d22) (w 0x3041fd83f90ae2 0x268c3de429183fa 0x191c0768a5f0c32 0x1a9426486e707ae))) (q (q (w 0x334014897703ce 0x8cc35180d30136 0x6dc0af827d0faa 0xd8c09082910e82) (w 0xfec1fc81fb0692 0x3044ad81fd0aca 0xa460b18a5683f7 0x2c04d809d0231)) (q (w 0x208c09f82770522 0x13f2149c1fd137e 0x3dc076810f0102 0x1a0408d84c90246) (w 0x79c0f281c90d4a 0x26c066802903b2 0x1f5411986a301a6 0x9b43a0827702be)))) (q (q (q (w 0x256c0fd829304b6 0x2e4353856503fa 0x3041f6887306c6 0xa6525868f0fb6) (w 0x113c295846f0c99 0x172451d86490492 0xc1c31a40818b0e 0xd242b883810b92)) (q (w 0x172418386470102 0xf541e1836b0702 0xd242c387d90dce 0x20606085710aa2) (w 0x274076c2590329 0xa44119800b02be 0x208c09f82771362 0x256c2b281fd137e))) (q (q (w 0x1d0413b871a81ef 0x3de06980f704da 0x2e404086a70db6 0x1a3c01488731496) (w 0x20600686048053 0x2a087c28d1389 0x2f430241fb81c2 0x154446440af815e)) (q (w 0x43c1b542498ae2 0x92406a80d70172 0xfec1fc85510692 0x13442e540c18182) (w 0x1d040e381828493 0x25a43e187868527 0x1c4c014444f8b02 0x17bc19d843e88df))))) (q (q (q (q (w 0x18d62f786a68c33 0x294a326c4d109f5 0x235c24984af0ac2 0xe0414686988dcf) (w 0x30436d83490ae2 0xd2609186808183 0xa44e380c108dd 0x3060cf813a8053)) (q (w 0x24fa237c2df0591 0x121234cc0ef01a6 0x87414946db8f86 0x1c4e0a187848527) (w 0x10fa38dc4df0909 0x104c3d685bb05da 0x235a3c2c5910bd6 0x12f40ca47878bde))) (q (q (w 0xbc6178829e8f7b 0x118a3b9c7730f2d 0x12123cbc4671302 0x19323edc5cb098e) (w 0xac4c048738652 0x128a464c46708c6 0x229440444a38942 0x139c2bc89849013)) (q (w 0x33e15480ce914b 0x25de08e89750bcd 0x20060a18801030d 0x1c9a155c2ab0e75) (w 0x1efc00547278032 0xf541e1870e8f7f 0x2626228836a9303 0x113c4d1c27d0479)))) (q (q (q (w 0xfb437149b182ca 0x13c619d84f0937b 0x26c24dfc9e30275 0x1c6c0ca49b18b02) (w 0x9dc11e85470406 0xccc16649c58b02 0x1b662ba86d8938f 0xac606b82b10f61)) (q (w 0x16442ef831d1061 0x5e430b8a429063 0x74411949d582ba 0x8344c7866093c7) (w 0x263e2bb89988cc3 0x1584230815108cd 0x24862b0892082a3 0xe524ccc4e90909))) (q (q (w 0x45608e8115080e 0xe561ef83e705b1 0x26621d0c4b70741 0xf7e2bc819502c2) (w 0x6524ccca611229 0x16544498389096e 0x1422521c5bf0a7e 0x652525c4b7034a)) (q (w 0x294e29f85951126 0x7ca475c48d11d5 0x72604780870392 0x219a31bc2770c6d) (w 0x14c079486787da 0x268e0b489a294af 0x133252dc4e90f8d 0x16044d144cd8996))))))))) (q (q (q (q (q (q (q (q (w 0x2941da83609347 0x80c3a78259014b 0x15e02b8176876b 0x1f403d81d51399) (w 0x756013885080f7 0x2042428c415116d 0xe644ee481183fa 0x1a5e11f8696916f)) (q (w 0x1bfa287c5ef0a1d 0x15343a949cd8ada 0x224e2c088928ea7 0x21d2386c41f0e19) (w 0x15dc4cd48758aba 0x146e2af851a9337 0x22d24e1c57d1385 0x156c4fb48b58afe))) (q (q (w 0x95e2ac825693bb 0x1f3a4f8c57313e1 0x155c3bc47cf8aaa 0x17fe2af85fe8ef3) (w 0x28723e2c5770f89 0x73c03d49f78ae6 0x239e2b088e680f7 0x21722d4c54d0b51)) (q (w 0x864149485d8a86 0x21e62ad88788527 0x1e7250ec5771451 0x8fc4ad479d84ce) (w 0x28a6085836c92b7 0x8f252fc05f01e9 0x13ea534c5370a86 0x21543834a6f8346)))) (q (q (q (w 0x29c6098821290ab 0x112447581a912c9 0x1e441d082788353 0x9cc2e743a18bd2) (w 0x1c642a384c7047a 0xe1415180d3090e 0x25961fa85810e8e 0x15943a0884f0329)) (q (w 0x14fc29885be909f 0x151c10183de94e7 0x29de0e9844e94eb 0x19823e9c1e90fa5) (w 0x7e410946618266 0x12bc0d4894694f3 0x1d443724a7b891a 0x1d1a3a8c5630b22))) (q (q (w 0xc9416288f7069e 0x1aa23a3c57100b6 0x20d43424a7d8502 0x27540fb821294ff) (w 0x2a0e0928a7e9503 0xbea542c1690329 0x9cc1244a8780de 0x96c11b85850ce6)) (q (w 0x1a9447f872b0b76 0x65c3508a7b097a 0x28cc1f286370cc2 0x90434d85630d3e) (w 0xb2a53dc5530b02 0x170c142885d06fe 0x1a8422484bd08d2 0x158c069812d0266))))) (q (q (q (q (w 0xc341244a8987ca 0x84433981f50a46 0x65c5408a8904b6 0x28cc52386370d4a) (w 0x154c53d869b0d3e 0x11b42b88a211506 0x34c53f80eb0052 0x27f434785810482)) (q (w 0x1e408e40eb8d0a 0xc4c046430d8822 0x11a24fec079023a 0x28862b184bb052e) (w 0x29ee0d0819909fd 0x65253fc95f030d 0x16044c641c7838e 0xcb427c498d82ca))) (q (q (w 0x2a0e014869a9503 0x1aa452183f51249 0x2a261d085810d3e 0x1aa42a9873712c9) (w 0x2a2e2b8868f0d3e 0x5941d08a8904b6 0x20dc4bf8a728743 0x131c2688625090a)) (q (w 0xd3c10985c9033e 0x259451d85290a42 0x16043548a8b07ea 0x1a3c2b885530d3e) (w 0xb6453e8830906f 0x16fc17b83e112ff 0x20dc2e385910e0e 0x25fa41bca830b02)))) (q (q (q (w 0x25fe2e383e107d2 0x29142f080d31379 0x7d44bf875104f2 0x96c54582110b22) (w 0x1a3c3528553106e 0x5942c08a830742 0x11240a487928743 0x1c64235878a906f)) (q (w 0x1b7c2e48273098e 0x16041fa89650a42 0x7ac19b860a8f17 0xf7c096818703b2) (w 0x7d42a382030426 0x3d40698051127e 0x16442cf81e301de 0x5942a9878b0d52))) (q (q (w 0x1a620f5c1250ae2 0x96c10881f5024a 0x154c3c586a903d6 0x15c41d0868f0d3e) (w 0x1a6a0f5c0eb02ca 0xa40f583378ac6 0x4b418c8a7e83d7 0x151c23582130dc2)) (q (w 0x25ba1d0c16503ea 0x141445e43df8a7e 0xa8c0c3843f0e32 0x1b8c1c3805107da) (w 0x26aa282c52901e2 0x92422c845705ca 0x148c29382090a3a 0xe84023898c8413)))))) (q (q (q (q (q (w 0x21a1d0c5810a8e 0x44c261834105f2 0x165412c85c301fa 0x1dc47d81868227) (w 0x44e089819503ca 0x8b413b81411279 0x50607080db0016 0x292a0f2ca771391)) (q (w 0x16044e2823d10de 0x3bc090850484b3 0x148c096825901a6 0x96c108820d03ea) (w 0x5942c085ef1486 0x1b6c4104259935a 0x9cc4b783df08af 0x84c0fb820887bf))) (q (q (w 0x14fc22b4209841a 0x45c03c82d888af 0x253c04e84330772 0x1941ac82a106f2) (w 0x484091868112e2 0x13040c3805101ea 0xf940b285c3034e 0x19b204ec0290d36)) (q (w 0x14412480f101ae 0x69410881870a46 0x4e422b809d04b6 0x65c1ef8209025a) (w 0x268c350827304ee 0x5942c089b1047a 0xf9412c83a10d4a 0x15c44d680290d36)))) (q (q (q (w 0x1a0204ec37d0aa6 0x4841f281230226 0x44c4b883488227 0x76442587188227) (w 0xe1c0c382a3058a 0x8441068529025a 0x50441b811304b6 0x3bc078800b00a2)) (q (w 0x27406980e101b6 0x28cc12c86a50742 0x108c0b2837d135a 0x154c014869b07ca) (w 0x7ac075868f0ae2 0x1caa04ec029066e 0x44e2a185491032 0x127c144832d05d1))) (q (q (w 0xfe41a783aa822f 0xb4424f8a808283 0x98c31141eb9352 0x4dc336420984ba) (w 0x7ac2688209041a 0x35c06a88f50c06 0x21d4147871484b3 0x7e404c41398272)) (q (w 0x504168860506a2 0x42c0848103022e 0x19b426881ea8133 0x8340fc81370c0a) (w 0x3c402a80990422 0x28cc187825901de 0x4e424886a50846 0x1cea04cc48f0d42))))) (q (q (q (q (w 0x35c1f983ef07a2 0x40e46f875d01aa 0x26434f812501de 0x1a3c35286a10272) (w 0x274248848f102e 0x7dc108409981d6 0x122c2a38960813b 0x1b7c15184c704e6)) (q (w 0x16041c283830e02 0x4262ae89b681d7 0x14dc29f85850fb5 0x4de14b82d8822f) (w 0xaaa04cc0b70131 0x7ae16782cd0512 0x192c1bc832d0fc9 0xe144078347069e))) (q (q (w 0xaae2fd89da84b3 0x295a162c2dd0595 0x26434742e981ae 0x35c192888e866f) (w 0xd4627381368693 0x10841d0c3e905b1 0x245445d896f0832 0x15e42c885e90f22)) (q (w 0xf46126826e8757 0x21e0138021010d 0x222224fc545008d 0x130e4d7842f1086) (w 0x208424c82b9026d 0x652282c593022e 0x1eac40e460b9346 0x199c054881e8cdb)))) (q (q (q (w 0x220a333c5630cc2 0xa844a746998c4a 0x170c03d87bc8543 0x8f45348203022a) (w 0x45622485610b02 0x182a36dc56111d5 0x16fc25e85430b2a 0x3f4137460b8712)) (q (w 0xf841dc87510b7e 0x24642f082d90a76 0x164445c8a610ac6 0x12bc24681a884df) (w 0x9ee13d89188353 0x142a36fc3570a95 0xc4e18984b7034a 0xa0e2c8828312dd))) (q (q (w 0x1b8603180b701e9 0x235c3738593026d 0x1b8609286e08dc7 0x198a373c05f138d) (w 0x150424d8379050a 0x149c37d88d28cc7 0x158c333881d0a82 0x16fa333c13307ca)) (q (w 0x199c12d88ff0cc6 0xf942b186610152 0xde405489ec8cc7 0xc7428546678ac6) (w 0x234418987388df7 0x2452189c4e10afa 0xa143b14701880a 0x199e15486670e2b))))))) (q (q (q (q (q (q (w 0x47a3c7c1210f1d 0x234a3c8c07d0822 0x122c29f844311ba 0x1a8c0b484df0b02) (w 0xa143b182a90546 0x1eae1f2856306f2 0xfb4151807d0641 0x1e42190c385070e)) (q (w 0x139419080d304ee 0x234c25a82d90676 0x15041a383571372 0xc860c983e50ac6) (w 0xa3e09a828f08b1 0x6521c3c3e10741 0x16543898a2d126a 0xe8624984af0a7e))) (q (q (w 0x12dc20383d10771 0x164c1ab88d30b7e 0x1a8a1e8c3e50ac6 0x142c24884c71336) (w 0x165451684598a1e 0xb6425a833f11a6 0x1a841f2856307a2 0xa46148800a87a3)) (q (w 0x3ec408823f04ee 0x164c1ab84070772 0x116207dc3e5133e 0x3ec16c84b5067e) (w 0x267c42781e70d42 0xa8207dc3e507a2 0xa861f285631212 0x2dc1dcca5f0d01)))) (q (q (q (w 0x104430c81210252 0x1b8a208c3e50d1e 0x2dc33043a18742 0x1f7c1f6870888b3) (w 0xbcc1bc8347070a 0x158c2c883e50f5a 0x4843c242f392a2 0x158c17980a901de)) (q (w 0x28ca179c57107ca 0x26c06544e58b8e 0x230c2a0894e8c33 0x86406488ff0b7e) (w 0x29aa10cc3e50ac6 0x2292330c951081e 0x2ec09c46e3881e 0x1e464cf884e8f0b))) (q (q (w 0x131c3838a4b11a1 0x21dc4cd84950936 0x1a14350813308da 0x1eb44cc86a28f5b) (w 0x1eb645c85910ac6 0x1ef614089591335 0xf84450827b05b1 0x1a5453086f31226)) (q (w 0x1ef41d588b90b22 0xb6213dc7ad0ac6 0xe7413c865d1062 0x9ec349857d112a) (w 0x9ee1be88b90f5a 0xd221d5c3330d01 0x10bc4d78843016a 0x18c09280f501e6))))) (q (q (q (q (w 0x9ec35483f50d0a 0xcac507427b8d3e 0x3cc05a88f48693 0x19761688063106a) (w 0x1b9412d849b0cd9 0x164409985630b7e 0x18ae2b8862a8cdb 0x13cc014859f0ddd)) (q (w 0xc4c16c4693889a 0xf8425785630e0e 0xc4e34986a907d2 0x1a8c3e2887d0b81) (w 0x1cac2b182070352 0x9cc10a8537095e 0x15c446b85850b9a 0xeaa0d4c31307ea))) (q (q (w 0x10bc191850b03d2 0x6a43478791024a 0x235c2c285c9098e 0xc4c1fa84af0ae2) (w 0x22c0d7801a8353 0xfd449281a88037 0x1d8a0d4c27b0626 0x8741bc427b8552)) (q (w 0x65210ec563100e 0xa1413d41e983d2 0x6a60d4869e8627 0x27a21d5c33109f1) (w 0x1a92349c6a5024a 0x164453146e58352 0x237c354875107da 0x219c21646e58dca)))) (q (q (q (w 0x49437283bb0d52 0x1b940d486928dcb 0x1ecc29086d88353 0x1b6624d84608d27) (w 0x1a7a086c5630219 0x20f447b41a98352 0x10bc31585710e8e 0xfd40928843135e)) (q (w 0x16447a462b83c6 0x494508865c8dcb 0xfcc1f7859f03c6 0x70c26b465d87ea) (w 0xcc431544d78b92 0x6a432e859f085e 0x125a315c6850846 0x4b423484650892))) (q (q (w 0x13fc0bc82850936 0x19760ef80610fd6 0xe0a315c1250c55 0x1e54154852514ca) (w 0x185c4f8864a8707 0x1e541c18521069e 0x17a4141826e8707 0x704463426f8ac6)) (q (w 0xa0e4cd87d70c5a 0xb3416480130529 0x9b440587408ddf 0x1bce2be81fd047e) (w 0xeec46f826f0d49 0xe0c354426f885a 0x26bc2b8862b02de 0xcdc351426f84de)))))) (q (q (q (q (q (w 0x5c4433426f84de 0x4432f8a6482e3 0x3bc07a837f11ea 0x27041688617016e) (w 0x15c42a983ef07e6 0x18ac0b781711422 0x9bc1fa868f0d52 0x3da0b8c3370d46)) (q (w 0x18ac0b885c1047e 0xa04063829081ef 0x1aa411f881112b6 0x18ac07b826f87ea) (w 0x3ac35440f782e2 0x4fc13c896081d7 0x1bcc3b486a30f46 0xa460fe823f02de))) (q (q (w 0x3aa1c1c0f70d45 0xe0c34b816501a6 0x3dc2b885630522 0x9bc0b8862b047e) (w 0x3ae09281710c56 0x3de35086630d1d 0x5c60758a470351 0x1a1440b85ef01ed)) (q (w 0x199c34740f782e2 0x1a1407b87870a82 0x3de0b885ef07ca 0x20d428681231321) (w 0x266c0548323098e 0x1eac1548063059a 0x1a8434283210a9e 0x267c3c88571092a)))) (q (q (q (w 0x5c407b83e50bde 0x1504189821c8353 0x12bc4a387870d0a 0x17bc1f280f70352) (w 0x1a7a07bc6a302e2 0x19b4354417181d6 0x1a94350868f019e 0x1b2a0d4c81707ca)) (q (w 0x3dc0d4869508b2 0x6a6342817107ca 0x564168808102a1 0xc3c4c784790886) (w 0x265c30e828505ba 0x26a42b882a904f6 0x1a9451980818992 0x125c0d486a301d6))) (q (q (w 0x1a820a8c68501ee 0x1a8c35280cf0102 0x3ac3428151149e 0x2342040c0f7092e) (w 0x266c35484c70dea 0x10143304151819e 0xf942c886f514c6 0x876094843e8353)) (q (w 0x6a4354869307da 0x187419183350d02 0x1a9415481510d42 0xf9407b86850d46) (w 0xde20a8c08102e2 0x9ec14284670436 0x9cc119823d0a76 0x147c22181550b96))))) (q (q (q (q (w 0x263c23c80d30d42 0xaa40fe87b1019e 0x1a1435186a50992 0x158c0408151149e) (w 0x3dc24b80eb0ae2 0x18fa040c17107ca 0x38411e40f791ea 0x291c20883d082a3)) (q (w 0x33c35441a981d6 0x1f413e81d6819f 0x6a43c881e701f6 0x266c3eb84c702aa) (w 0xf940758a470102 0x139203ec6a102e2 0x1a8435280cf01d6 0x16c2e8407d80fa))) (q (q (w 0xaa44cb89ea819f 0xf941d0878681f7 0x3ac51941a98bde 0xcb402d82cc83af) (w 0x56c30a862d0bf6 0x11e428f85cb037e 0xc3c15889a9131e 0x265c0eb86a50992)) (q (w 0x5c40d4816f0552 0x1a8c040807d0ae2 0x1eaa040c33700fb 0x1a1435083210a9e) (w 0x17bc4cf85710f22 0x56e040817107ca 0x20d409187d30d01 0x1e4434284df02d2)))) (q (q (q (w 0xf9404085ef00fa 0x56c05481a982e2 0x9be17986a882b7 0x5040f5894504b1) (w 0x40405580b50242 0x18c07880f3020e 0x22140d6884e816b 0x2d406989a30e82)) (q (w 0x1f42b885630b3e 0xc3c0fe820707ca 0x46c4dc8378816b 0x2c3408077010e) (w 0x34c07080db13b2 0x9ac3a082771346 0x21e0fe856304da 0x23c0458041003d))) (q (q (w 0x206c0bc868103b2 0x21c416812d02a6 0x2d421b84330872 0x1a84352806303ae) (w 0xf9403e85630d0a 0x7e0ad81710102 0x115c21b896b0b85 0x1d04139827707be)) (q (w 0x171c4d1823d00ea 0x48c51980d30d02 0x7f40b580f10242 0x2c03188350b02) (w 0x2a406380c90d0a 0x3ac2b88563003e 0x5c404083e500fa 0x9ba00fc15b0932)))))))) (q (q (q (q (q (q (q (w 0xdec08982190dfa 0x3ac2b18a4f02b6 0x7c0b8808107ca 0x5ac32888848083) (w 0x1264151848702d2 0xa14342815b0ec6 0x235429d85490a8a 0x81c03e859f123a)) (q (w 0x20400f80d102e2 0x21424f82a0810f 0x170c0d381b30982 0x1d041398277022e) (w 0x1a044d1823d00ea 0x3c4090812301a6 0x20d40b5858103fa 0x158c342800b00c6))) (q (q (w 0x5c41f2807d0ae2 0x324020801f01a2 0x2a40d484990102 0x5ac0a8401f810e) (w 0x7c4ad80808083 0x2c0708696810f 0x1f404380c70192 0x277a00fc01f0102)) (q (w 0x21e0b2823f0b02 0x26e41c283ed0235 0x48414d8379068e 0x36c07080f30016) (w 0x1ec4d1827d01a6 0x1a14031858103fa 0xdf4086826b0e82 0xf9422485710ac6)))) (q (q (q (w 0x5c4040807d003e 0x22e14d846880f7 0x1f5407082170016 0x16cc3a087a11346) (w 0x7c22485630b72 0x2d60fe807d0b02 0x9dc09489530229 0x5d4340815506fa)) (q (w 0x4b40a5814f1036 0x18c0fe80b5044e 0x1ec2f786850d4a 0x5c404083e50ac6) (w 0x182a03dc07d003e 0x3c406989a30e82 0x2a4342806303fa 0x14142d78468816b))) (q (q (w 0x8f410d827311ce 0x7f40b580e10472 0x17bc527800b0b02 0x1ec06380c9016a) (w 0x112407585710ac6 0x7c0b8808107ca 0x53c045407b80fa 0x2d60e581868117)) (q (w 0x5840ca804708d6 0x3462c0854a808f 0x8040ff80470015 0x257404040478a7a) (w 0x342075c01f00f6 0x51c02384630b6e 0x1a44224848f0e26 0x24b441b80eb06de))))) (q (q (q (q (w 0x1ec040848f0ac6 0x13b200fc07d003e 0xe5c0e884810632 0x17842f1854114d2) (w 0x152445540478afa 0x1f606487ee80f7 0xe32040c3cb0b51 0xe5a068c3550732)) (q (w 0x1cdc1b440eb868e 0x43617284a88203 0x231418085250701 0x4562f588468227) (w 0x1a6c08bc01f0d39 0x3cc45982cc8237 0xcc02d89f48283 0x54607780f508be))) (q (q (w 0x24720a9c04f0479 0xd541cc88b70196 0x1e6c0dc817882b7 0x22020b8c13300c6) (w 0xc6428541a98516 0xa8c26387e0835b 0x1124542848a8367 0x75e2bd89848397)) (q (w 0x16b20ffc5371075 0x173a10cc5ab0a22 0x258a12cc3f7099e 0x8da137c4e7056a) (w 0x9dc072894902fa 0x102c513417d8b06 0xcc43c42918af6 0xa8646680ef01ea)))) (q (q (q (w 0x5242338021030d 0xac624d82188043 0xda401980131049 0xbce07780f506da) (w 0x3cc01a803708ed 0x8140534247848e 0xa434e40a786ba 0x1972190c11b0627)) (q (w 0xcbc41c4337866a 0xd3c1fc8794865f 0xa400f86aa86f7 0xe1625786da8707) (w 0xff21c6c2e308dd 0x102c0eb43a18de2 0x231415382c883af 0xf7e25d846887a3))) (q (q (w 0xf962c885e90fb9 0x15ec18d831f1305 0xd341b443ef823a 0x104618882be87e7) (w 0x132449380730f61 0x10b63bb836880e7 0x78222bc2670cf1 0x2fc289445990c2)) (q (w 0xa1c25086dc892b 0x10c418082f2893f 0x15343b842f38bf2 0x1e9226fc3cb0983) (w 0xbac21e44e58816 0x153405c842c89db 0x10f2216c3d904b6 0x1ddc3da43dd87ba)))))) (q (q (q (q (q (w 0x24fa282c3d9087b 0x1c7c22a450d81ca 0xf5424f45118776 0x127e05c80f087ab) (w 0x13ba289c40d072d 0x746243848303a2 0xe3a29bc063139d 0xa2c327453b873e)) (q (w 0x16ae29185a88a7b 0x16b613380b708be 0x1c3a2d7c4c9131d 0xf1c130826910e6) (w 0xe022d9c67b07b6 0xb621c0c34f0b12 0x112415a854b076e 0x119c246892e8b73))) (q (q (w 0xa6c0a7808b105a 0x179423445d18892 0xd6412a45e5842e 0x26ec2d945f992da) (w 0x16ce24e85870ea6 0xd9a305c0ad0bf5 0x3ea315c55b0df2 0x3ee02d80550aee)) (q (w 0xe3a31fc4b108c1 0xe5a327c319063a 0xec079465f8b06 0x18c0a0466180aa) (w 0x199e133820c8cc7 0x199a336c4490cf9 0x41c10c4667816e 0xb7414a4219820a)))) (q (q (q (w 0x1a4e201893a8cf3 0xdd234ac417026d 0xdd62b58359018e 0x1b2e0cd81990419) (w 0x242a36dc5ed10fd 0x1406546dd80c6 0x11e40aa80728197 0x12e18d804a80e7)) (q (w 0x27c1c883b30a95 0x24c415f409f8136 0x39432f46f19196 0x16c02a85fc8cbf) (w 0x1bbe31d86ee8de7 0x1bd62e185010b7d 0x28b40f6820302f9 0x1be6419846282fb))) (q (q (w 0x219208ac40b0229 0x1386270841b0af6 0xaca26bc4d70b99 0x1c1e16482cf006e) (w 0x59e224848f02cd 0xd9e05e882506cd 0x160c10280df0471 0x116e0cf845a8e3f)) (q (w 0x248a065c0090195 0x15344f34737824e 0x159c14d84268e8f 0x1dc62f488b88ea3) (w 0x17844b781d30e71 0x158c2f487398b22 0x1c4638889c28eef 0x192a071c0e3056d))))) (q (q (q (q (w 0x74c27742b78de6 0x112424787128f0f 0x9c17a829e8e27 0xa2c24e8748804f) (w 0x182e05d860a85eb 0x71a089c2ff0225 0xbea0e3c24b034a 0x19fc0784025804a)) (q (w 0xaf418b88ac8cff 0xd7e1af8734862f 0x7f4111822f0c0d 0x11240a587968c0f) (w 0x74c11e47358ad2 0x16040b487c703a7 0x11244c5867c8e93 0x88a3c8c35d0012))) (q (q (w 0x8ae0fe824b0456 0xed43fb82170f2d 0x150400385690892 0x28e051835d06b2) (w 0x28c11587910909 0x15a422485810142 0xc6406f82bc8147 0x2433e8485047a)) (q (w 0x7f4051854b04a6 0x8ae2b485810892 0x26c3fb821b1191 0x94c1158607018e) (w 0x28c2a58255049e 0x15a40fe84490b02 0x89c06387348147 0x6540a584630362)))) (q (q (q (w 0x15a40fe844902d2 0x1e1a115c0a3000e 0x86c2ec84630966 0x8f411c854b032a) (w 0x7f404d80a10e92 0x19f418c80a30ad2 0x1604224822b090a 0x118c0d882268137)) (q (w 0x1d22050c5690296 0x26c050819501b6 0x26e0fe84490146 0x89c0ca83610ff5) (w 0xaf446484b305ae 0x15a4002814f08c6 0x1bd417884608147 0x13bc3a084af14a6))) (q (q (w 0x121402682b90e92 0x7f42c0816b0cfa 0x2c22489790ad2 0xa4355422b8136) (w 0x1ad2125c69d06ee 0x92c15cc6c10052 0x13ac15e867c8497 0x89c3a081690f8e)) (q (w 0x8ac002814f1192 0x162b481fd0892 0x652115c24b0d4e 0x28411384c504d6) (w 0x119c23188c90532 0x5ac005814f0146 0x160424284830f8e 0x26c2b481fd0892))))))) (q (q (q (q (q (q (w 0x2943a080ec8147 0x26742c884e904f2 0x7f42248979000a 0xa7a002c0a30ad2) (w 0x131439f8463029e 0x1d7c2a5836105aa 0x15a40fe84490b02 0x28c26d80050136)) (q (w 0x52c46480a0814b 0x3b62b481fd0892 0x118428085030875 0xec41d682d5053e) (w 0x8ac129854b06c2 0x1343e1823d0736 0x11242c0816b0cfa 0x131c04d856903fa))) (q (q (w 0x65404d800b0146 0x10ea125c0ed014a 0x152c16c83b1075a 0x93c26e85010a06) (w 0x89c115839b098a 0x119c23188c90532 0x654052824b029e 0x15a40fe84490b02)) (q (w 0x3b400280a3098e 0x1d24504867c800b 0x1124002816909d6 0x23a2002c0a303fa) (w 0x18fc16c40a38ad2 0x94c2a58357026e 0x120415e804d047a 0x28c0ca856903fa)))) (q (q (q (w 0x160400284491126 0x53c00540a389ba 0x2a115c16b014b 0x5ac115824b8f26) (w 0x26c05184870457 0x28e2c080050892 0x92e005814f0495 0x26c224822b0909)) (q (w 0x119a115c581000a 0x152c0a580a106de 0x8f43e185d904f2 0x5ac33e804d0e92) (w 0x15a40fe84490496 0x8ac2c080050136 0x92a002c22b0146 0x28da050c4490136))) (q (q (w 0x1312051c5810576 0x118c16c826b09ba 0xac3288299044e 0x8ae2b484490016) (w 0x166c11580a508cd 0x120c0b480ed032a 0x15a40fe8581090e 0x1405180a10136)) (q (w 0x16dc262422b8892 0x6542a581690e36 0x89c16c859b06b6 0x119c23188c90532) (w 0x1604076800b029e 0x28404d856903fa 0x8ac15a84490146 0xf642604005800a))))) (q (q (q (q (w 0x164c054849b0da6 0xa7c16c80a708d2 0x152c35882b50b72 0x123415d800b06ba) (w 0x160422481fd000a 0x9e42ce409b8ad2 0xb5412984bf0976 0x11a40a582768143)) (q (w 0x164c16c80a101db 0x86c053422b8ad2 0xb541db809b0437 0xd742a5847f0e3e) (w 0x7f400282bb0016 0x26e2b485810892 0x9fc3af814b08d1 0x26c16c859d0142))) (q (q (w 0x94c3b182850456 0x37c1ae89490a96 0x7f422485810016 0xaec23f82a30ad2) (w 0x12342478689056a 0xd6c16c409b800a 0x9e40a684bf0a96 0xa14234808304fe)) (q (w 0x7f422485810ec6 0xad423f82a30ad2 0x123c2468689029e 0xf643a9414d800a) (w 0x1d8c14284690936 0x1124369814d0daa 0x1a240a782a30ad2 0x536002848f091a)))) (q (q (q (w 0xf7a115c35b0ead 0x8ac125c2d90532 0x1ac404d814f029a 0x15a40fe84490b02) (w 0x26e15a8005091a 0x5362b4814f0495 0x1bcc28b889b0c95 0xb2419387630d1a)) (q (w 0xa14125c5510596 0x9cc2c280ed0122 0x152c4ce82db0976 0x37c1ae82d91292) (w 0x1604115814d0016 0x123c2b481fd0892 0xaec002847f0546 0x19fa076c09b056a))) (q (q (w 0x2a400e878f0392 0x24ac25f82ed044e 0x53c14c84690bca 0x37c1c5800b0a96) (w 0x160411a823d01a6 0x123c2b481fd0892 0xaec002847f091a 0x12fc13b41c981da)) (q (w 0xa6423442bd8392 0x24fa176c569029e 0x167438f81fd045a 0x2c1ae854b04a6) (w 0x11242c082bd05da 0x1423f856903fa 0x72407682d50576 0xac49784688393)))))) (q (q (q (q (q (w 0x1efc0a787ef1046 0x7f422485810e3e 0x1423f848d0ad2 0xaf647e86808057) (w 0xe7c2f889430252 0xecc041822d0722 0xa142a58597075e 0x53c16c846906b6)) (q (w 0x15a40fe84490b02 0x1423f82a3091a 0x724015809b056a 0x86c234408381da) (w 0x2c14f835d0b72 0x7f422485810106 0x72401582bb0ad2 0x11bc1b6402b81da))) (q (q (w 0x1dd421f40838496 0x1a2a10dc323058e 0x86c30e422d8c62 0x15442f8822d0106) (w 0xe7c13985850b2e 0x25242a5835f082e 0x37c1ae82d9013e 0x20e05481fd0122)) (q (w 0xc8c10d808f0d05 0x18743b687630242 0x17c41168337106a 0x16142cb83af0766) (w 0x741ad854b0aa2 0x2a4041800b05b2 0x131449781a7044e 0xac24d845d1256)))) (q (q (q (w 0x7f422485810392 0xa8c246848f0ad2 0xad415d800508fe 0xc4c34d80ed0136) (w 0x134406402b8d36 0x53c0a58277047a 0x1234352408383fa 0x640ae409b800a)) (q (w 0x185431c82950002 0x11a204fc62d0c3e 0xe0424d80838106 0x18741968327013e) (w 0x15c42a68763050a 0x46c34e86a700c6 0x11b4226809b0d0a 0xa8c24785690892))) (q (q (w 0xd8c2c0800508fe 0xbdc16c409f8056 0x15a43a8808b075e 0xa5c050808281db) (w 0x37c4b689490b72 0x19642a580ed0016 0x27c15d82b506aa 0x11242c0847f0056)) (q (w 0xae002856903fa 0xde41f4841f0b39 0x20e1db8355052e 0xedc041841d05b1) (w 0x37c4b685f9072e 0x7f41aa854b0056 0x20e2b485810892 0x89c2da82f7125d))))) (q (q (q (q (w 0x15a43a8814f0116 0xc742eb8786813f 0x5ac1cb848b1292 0x27a050c58101ce) (w 0x31c041409f8192 0x152c050809f0016 0x7f4224858106aa 0xac002848d0ad2)) (q (w 0x52c13682268107 0x5a40e9409f8ad2 0x7f42c081950396 0x16a435340a18056) (w 0xaf435240ed8776 0xdd421b8439011e 0x10842f185f501da 0xa1409b828109ce))) (q (q (w 0x6940d7806908d2 0x89c2ce825b0362 0xedc050814b013e 0x12340fe896d0bf2) (w 0x240038005091e 0x15a43d08585018e 0x72a004c4490b02 0x23e12781950fe2)) (q (w 0x1752004c0db0011 0x38449f40db8b32 0x6c4045800b02d6 0x7f4224814b044e) (w 0x13ba076c0090ad2 0xd420aec59d05ae 0x5ac245815d0b2e 0x6c42f2808b0016)))) (q (q (q (w 0x63c0c8814b044e 0x15a40fe84490b02 0x240158005091a 0xb542e881fa82bb) (w 0x152c00480a10b3a 0x15a42c0844903fa 0x69e0a781fa834b 0x93c1298227047a)) (q (w 0x2401580db034a 0x160422481fd0a96 0x29411340db8ad2 0x11f40b581cb049e) (w 0xac002815d01b6 0x11240fe854b0012 0xde2052c5690b02 0x13ac09b82d907d2))) (q (q (w 0x165404f81cb032a 0x152c01580a50b26 0x15a42c0844903fa 0x1e040478222814b) (w 0x11242c0854b014a 0x23e015856903fa 0x85c1388a2105b1 0x69c11340a586ae)) (q (w 0x6543f884eb014a 0x11242c081cb0142 0x24015856903fa 0x160402040a5811e) (w 0x1a9c3a386a88083 0xb4c0a681190826 0x93412d849b06ae 0xbc0358129044e)))))))))) (q (q (w 0xe74247814f05f2 0x22c17b83730106 0x240fe80410016 0xa5c2b48449011e) (w 0x414158402f800a 0x3cc078808b020e 0x291402080d30016 0x6440c984ef04ee)) (w 0x24246856903fa 0x11242c0848b05a6 0x123c34280630056 0x6b800a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,387322213545590788),(2,127558852845749),(4,1040457422299635859),(7,26391030702085),(13,62871669742819887916654734),(15,16980287575),(16,604184865318429918686031954053),(18,40546241087151246336802813209816236200),(19,14228693133),(20,712789),(21,127008962568373),(22,116561924366501),(23,4685803659364392487433689000755348),(28,1026920227353051177),(32,127006345150599),(35,77380661375799829842083990),(37,15436669071),(43,26391030841351),(46,1751951388109856789),(50,92918531629193),(53,571997517012254940664012521597),(54,14228553877),(56,505138779740014902056903049349),(57,3732277841625171648121913723248710),(61,140202162675896),(62,8449568153646822473861),(63,113260906021007),(64,563017030140862524),(65,1040457422434115765),(67,127006345175209),(69,73753182891143744342892677),(74,118210252128422),(75,35062243357090107365572612),(76,1139537711398051893),(77,127008962420848),(78,522450546083667988),(79,9335083925129450070164),(80,8523427188635210186902),(81,1044962122311327879),(82,69823915650899581173334164),(83,118207835963539),(87,224855832305670),(88,522468140014780435),(90,72241877799447149084442760),(96,10773348932546904498180),(101,12080816263),(103,6778568709),(104,9076811516241478590662),(110,63777849122898),(113,9076798001593970188423),(117,9076798001593164415059),(118,77077544427636088504688788),(123,178676478173188),(125,463924643527720969),(128,4280059002999605207060),(129,4169401057653117083652),(132,454892702778335252),(134,13429734148748914237484),(135,3320796782121629925382),(137,531481386717683791),(138,77078356133924276428005582),(139,16980295893),(141,16980295764),(155,1031444175731146949),(156,522473085669113861),(160,74357129229057795259891720),(166,76473007717344430653874309),(168,387342556859727892),(169,9076694405056497369223),(173,9335065929424987127954),(176,1040433780048076967),(179,1040457422433755271),(184,55528894357545),(190,132505581002921),(198,34638508965932),(212,522476937315917909),(213,123314603001751481291939888),(214,77380144848943670346965168),(217,609139043474784617235405987911),(227,12819341489),(230,1107986675551035542),(232,628947897750361596845895565510),(234,13221855373),(235,1148557009174143191),(241,141295700902000),(242,9372026980363983642793),(244,1085469776657350801),(245,250091091976681944363867111428),(255,1130522268155822230),(260,222105442885678),(262,32988905898004),(266,9445872508951536042172),(268,68726724763669),(269,77379554490089505471111188),(270,9445746397716005126289),(271,846777897163456660),(276,1107989974085869718),(277,76473634987712128990503090),(281,104465954029718),(285,572025880072405054),(291,4353895527688987475975),(292,4686022498755535159343),(298,9076897086833086128283),(299,563017031214342189),(300,572019281593229374),(311,9408884439714182652111),(315,1564844),(316,17114325164),(317,56630687858729),(321,311994743623349231121865490508),(327,522473088689184773),(328,1148557008301646014),(329,626455393059973521956687487112),(336,3726656680789526446100),(341,30829121195326570865147908),(347,405366852517249033),(348,139652339761278),(354,44535388880904),(360,224306412503116),(372,47831507533831),(377,35062427851552445782294548),(378,4612208498113348542484),(388,38387453479846891496267846),(390,8301967182756507205777),(391,69826572378191),(393,1753173),(395,77078245480472634096861318),(400,2072790),(404,572024230804594735),(407,508967237811183693),(411,73753330465064441470066705),(416,123709689569425),(420,6510190624),(425,14351972260597132320786),(435,287229897544357175335179165702),(438,50583239688212),(445,69825901322327),(448,37783285817035493674246214),(449,139103254085719),(450,1139543212379906212),(451,139103053717710),(452,1153060608667254972),(454,6241755206),(455,999917878962077846),(457,9076770979996205965462),(458,139103322218702),(464,3542202753600629358668),(465,53332421533776),(466,99516943614078),(467,62127776063527),(469,62129789829217),(476,9663938580),(478,522470889196527684),(479,563003286044237904),(484,436895898468458528),(488,531481387455864900),(490,563013732679721037),(494,77379554490088964776173728),(498,1148557009375502524),(503,77077212323189069018562710),(505,522468140014272531),(511,4649011904371877331020),(512,4649007398023202455628),(520,126457864577158),(530,118205956718704),(531,9003002018100078477460),(533,563013729055580196),(534,12684599381),(542,563000536660934676),(544,77380144799408473029337248),(547,213861857525859),(551,9372026980363983503529),(555,563012082606710825),(556,2140043014223769698320),(557,4280131069390273093677),(559,32988906012692),(562,1062977070777794724),(565,1071984270166614182),(580,9408924972660920205478),(586,55531041890345),(591,5704433672),(593,37783101318059662709833774),(595,77078319285472674971369662),(597,37480832969667857997201452),(598,37480722248671019093557292),(609,1783495277937410080),(614,34156250045217882449068076),(618,38387490413869084560539692),(619,906210496653208166023113195598),(623,563009333559468052),(624,1148557009375387855),(626,9408947486809692741782),(630,77379554490087315038904480),(632,76775681952659250477670574),(642,68725181480980),(643,9445818464106941382829),(646,140202162405542),(647,9335137996365679403184),(648,633901771608703570847132786756),(649,9076811512392852226198),(650,62129185644621),(653,46733271195701),(654,69825297104947),(667,46732801286166),(669,8265141262350884061334),(670,4612172462718186045493),(708,563013732344258651),(720,563013732343971891),(724,68727664771132),(725,68725651243059),(726,8389361717),(727,572019281996038231),(729,572025880072560741),(736,56631157776406),(738,1153061708313116883),(743,69826371108926),(744,5111771404683307863318334874484869),(745,77682892848727232232439986),(753,1153061708313116862),(763,213856219611140),(765,216055242866692),(766,218254266122244),(767,414377898519330836),(768,213858904293420),(769,222652312633348),(770,224851335888900),(772,3252503),(773,216057591799814),(774,56631627399206),(776,3252517),(779,3252519),(780,98966181159044),(781,2751725573),(782,5369282601),(784,217707194990636),(785,222105241501740),(786,224854020571180),(789,454914145604108324),(790,216060075294796),(791,220458121805900),(794,141303419248764),(795,127005942448278),(797,3252549),(798,3318085),(800,3187015),(803,222657145061452),(804,563013732343971899),(805,217709342736460),(806,572019282331172911),(807,1076479072627450006),(809,33853465129440271045066768),(811,3318111),(812,117110136283270),(813,572019281996062758),(814,604187283169807904525403889681),(815,122060220809414),(816,2617507847),(817,74357129229057795259965472),(819,8389042212),(820,33853944789827131569438764),(822,1044962122512515238),(825,287220224957064504802296365062),(828,11953940565911451246596),(829,563017031214735420),(835,125907370319974),(840,125906699329705),(841,9076811514592278274198),(842,8449613206687674122437),(843,127005741097110),(844,33854018585804027250196524),(854,572022030170726447),(869,29140346839060),(872,17047535735),(876,9003056068993060733037),(877,77077913376038260135559344),(878,6510256169),(879,75566940623001157109457074),(880,6509994025),(881,1148557008704381135),(882,1842020079101992969),(883,6510133265),(884,9408839395470833500310),(885,69827377725500),(886,531485236082286662),(887,14647165200672978731078),(888,631423777459952433327488295118),(889,26642366473),(891,140200081932438),(892,604186074354943536044001591337),(893,77380144848951916751347888),(894,101167016165399),(895,572025880072536158),(896,77380661420846272550281435),(897,1148519071996018838),(898,572025880072536126),(899,12027736550504988786756),(900,77078356066365883635114086),(901,69827377872958),(902,1148557009375387829),(903,3320765255823988736044),(904,9408965510004764786860),(905,1139537714687090857),(906,13221019689),(907,9445872508950931939516),(908,1071984270166769830),(910,522474188402360356),(911,118209849376915),(912,572022030372397118),(913,116010826121366),(914,1139534415481462938),(915,3136216737647807332357),(916,572019281996005438),(917,1153060608667254963),(918,55531042119757),(919,77380587593332631719485609),(920,968375086901149846),(921,69827377766453),(923,6509740049),(924,77380661434359821083853020),(925,3320765255821304053764),(926,31131979875570177766735876),(928,139100905971886),(929,563013731270230075),(930,5172623582532897792166550477488198),(931,69827377856572),(932,8560329707621182726294),(933,68726255394893),(934,9076897063741395484820),(935,9224471042172615540923),(937,69827377856604),(938,522471988305362964),(940,50583239294981),(941,15301517381),(942,62128917282848),(943,140204578291884),(944,14967038078),(945,4698177577),(946,4612235521359776161861),(947,81919790981188),(948,1098981675520925860),(949,860257356004376686),(950,62128917102633),(951,62128917102660),(952,1148557009375371469),(953,37783212016548400625057860),(955,77078356160951921304895701),(956,563003285440069692),(957,55531042111558),(958,4280027468455894876180),(959,382843355278901268),(961,46732801359908),(962,63778452840453),(963,1144046262788145343),(964,6510329948),(965,70126220681077910997311575),(966,73753035303663852371386405),(969,8560320698775009263749),(970,56631157776466),(972,140204511707358),(974,8389304373),(975,55528894308390),(976,9224480056518695886995),(977,15503515688),(978,9076811516241478590614),(979,76171329507118304313360532),(980,9002984003701568995476),(983,3221561382),(984,495452589698629654),(985,572024230469492830),(986,68725181661204),(987,9408852905719624155286),(988,118761685827731),(989,125350030491668),(992,846777897162416149),(996,1148555906038276244),(997,9445746394417134698656),(998,2751725590),(999,563012082606833700),(1000,62126970511368),(1004,69827377741886),(1006,9445872513900143747260),(1007,56630687973398),(1009,73753035317191151377784965),(1011,1022418282630906004),(1012,8892371100950437871782),(1014,62129655119889),(1015,8449437547608159715461),(1017,9445881522745175900341),(1018,9335183005970720981142),(1020,572019282331623472),(1022,9003002018100078084165),(1023,1139534415213011092),(1024,604184865318429917036764512392),(1025,131951059410985),(1026,77380661402831873436532908),(1028,9445881518900375175340),(1033,1139510222869659781),(1034,16913301621),(1041,9002857885867424759941),(1042,3136320334185749331972),(1043,6778749013),(1044,62128917086216),(1045,5704589344),(1047,68727262117947),(1050,2751725588),(1055,9408965508355497582782),(1056,522468140417458196),(1057,69825498669088),(1058,1153061709319692478),(1060,1080994217999442092),(1062,60480052543558),(1064,1148538315932745878),(1065,3221561380),(1066,77380661434362020106969276),(1067,55531042111529),(1068,563012082741321813),(1069,572025879736918076),(1070,9261094269805526958174),(1071,572022031244574779),(1073,4132331908230449299472),(1076,14429642884),(1077,167681563672652),(1078,531481387455406087),(1080,68726255427661),(1085,4353895526039653310496),(1088,522476937315917892),(1090,6567824606745649446964),(1091,631424986680919950936589779111),(1093,37480832969669508069965868),(1094,9445818460806795624557),(1096,68725584339004),(1099,9408947493957323702462),(1100,9076798001594171441302),(1102,9445872508951535780027),(1103,53332488609824),(1105,13221019656),(1107,1824027674583752780),(1108,1783495277937418316),(1109,140202162454706),(1111,6510329873),(1112,9076798001593969721415),(1114,70126220933327874010955926),(1115,1139534415213011077),(1119,8389304402),(1120,68726255534157),(1127,5172623582532897679568312717508646),(1131,9445872513900143747292),(1132,563012082606972988),(1133,55531042029576),(1135,62128917299232),(1136,609136020532996765652402487430),(1137,531485236082262095),(1138,531486885349703759),(1141,9003096605238333579428),(1142,572025878461734974),(1143,9076770979996407218326),(1144,6510329941),(1145,37480832969667857997201445),(1146,224855966539780),(1147,35666780071889218503802884),(1148,161084493905996),(1150,7583858705),(1152,8389435477),(1153,972895731307823239),(1154,55531511914516),(1155,522469789684899860),(1158,6510256150),(1159,3557031958),(1160,6509994006),(1162,9445881521099398504670),(1163,9445881516150522241214),(1165,68727261798450),(1166,9335065929974743187604),(1167,9076798002144061571207),(1168,9335137996365948010660),(1171,572025879736934462),(1172,77380144857966262831538351),(1177,1062977070777794597),(1179,128108541542441),(1180,609136020754362200886062203014),(1183,140199679279254),(1184,140201893871766),(1187,9335137994716412084412),(1188,968378385436033174),(1189,1148557009375502556),(1190,13503584177088541343783),(1194,9335178535360133562461),(1195,1031425481885646996),(1199,1144046262788145329),(1200,1040435979876712614),(1203,88860401637202931449397254),(1204,127008962560169),(1209,73752924623204367514050724),(1210,131957436235919),(1211,5172633493308612027649046307143830),(1213,9335178535360133824573),(1214,59928753053766),(1216,37782363340203724858834988),(1219,1342316552),(1220,35062575457030233252995092),(1223,60480052543575),(1225,75566940623003356736667826),(1226,1153060606586691772),(1227,6912925715),(1232,54432000286740),(1233,127005539819670),(1234,88255274414892394825711620),(1235,1139534415213011140),(1241,2353007120167293719528285115924486),(1242,2140029502325107515398),(1245,4686022498755535536207),(1247,30225285519868054475153412),(1248,1783478785128718412),(1249,1148555359906676908),(1250,8892375605646690926742),(1252,130857387729065),(1253,1148550411634647206),(1254,69827377872990),(1256,83018832584712),(1257,4353927053984749895689),(1258,34155917801135631725821958),(1259,4026966052),(1260,180241),(1262,454917444138770437),(1264,31131795439656287464644612),(1265,1076464776895651990),(1266,46733808074805),(1270,633901773564567414845756317716),(1271,572019281593335895),(1272,572024229798355023),(1273,55531041947701),(1275,572019281996005414),(1276,463926292795170823),(1277,53331481591816),(1278,62568921720526574835605640),(1279,5369266217),(1280,283753167957860360),(1281,4686026980362446815276),(1282,563013732343963701),(1283,27203708975711765798461486),(1285,62129789599789),(1286,8389402718),(1288,62128917159968),(1289,4612235521361185718349),(1290,1108009218291196117),(1291,123709958054101),(1292,8389533793),(1293,554007632735428646),(1294,15089900570890291265540),(1295,508950742452011053),(1297,62128782958640),(1298,37936372719621),(1300,382843355815747604),(1301,55531042127892),(1303,140203907670241),(1304,28715419661567706661961732),(1306,4612176961917619044372),(1308,490917101146767368),(1309,572022030170824763),(1310,1085491219885859022),(1311,77380144799411771899855008),(1312,1148522370530853014),(1314,1148515773058433174),(1316,37480722248671019093499948),(1318,2393596711172995571834372174790660),(1320,29140078370836),(1322,9003096605238333579460),(1324,69827377356839),(1325,1148545463832322223),(1326,118479084217761346229698566),(1327,2147647505),(1331,4612208486565724725284),(1332,138001461330070),(1334,9445872513898734067886),(1335,508967235126427693),(1336,4279883343371408932869),(1338,9408884439711028183209),(1340,522446696249196563),(1341,62127776047141),(1347,71334740861516989100040337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2940c780ed09dd 0x123419086a700d6 0x122c1698083000a 0x1ae01584490b02) (w 0x23e2b4814b12e5 0x36e27782790081 0x7f42c0816b0916 0xb4c0158005091a)) (q (w 0xa5c04780a50326 0x8bc03540ed8892 0x2c3f78277005e 0x240fe80a501da) (w 0xbe2248297011e 0x1ae0fe819301b5 0x122c03580e10141 0xbc064800b02d6))) (q (q (w 0xac002848d0b02 0xa5c04782d30012 0x1b7c16c402f8892 0x1c2c35484e70bb2) (w 0x9cc26383210d4e 0x122c017856903fa 0xac224858102d6 0x1060fe80410106)) (q (w 0x89c25e826b0149 0x3240a7808b0ba2 0x112401780410016 0x26004856903fa) (w 0x9541db87b70b39 0x1ee4053854b073e 0x11242c080df06ba 0x24015856903fa)))) (q (q (q (w 0x10605c8504805f 0x1a6c01480e50d39 0x90c4ea406b8012 0x52c00580a10062) (w 0xc6236812d029e 0x20e004842d0d35 0x7f40178031044d 0x1a6c014869d0ad2)) (q (w 0x1a1404180630012 0x26c0358005091e 0xd1c289402f8d4e 0x20d409287b50d3e) (w 0xac2c0802f0152 0x1a74353848f0d0a 0x14004869b0052 0x2654047402f80d6))) (q (q (w 0x102405082d904da 0xe5c1cf85950866 0x8ac1ae87b90a96 0xac004806b0642) (w 0x11240fe8569005e 0x1e1c11e40318b02 0x534005816b0916 0xac03583210456)) (q (w 0x15a40178005091a 0xc42c0844903fa 0x16f421a85c28107 0x22c25e82768117) (w 0x11f4275823d0e82 0x16041cb854103fa 0xc840418409071e 0xac2b4802f00d6))))) (q (q (q (q (w 0x200c0bb408f800a 0xcf4044409b80c6 0x26c342407980f2 0x7cc011801d00f2) (w 0x22c0a784bd044e 0x5a40b587410016 0x1504047848b02aa 0xc842048397071e)) (q (w 0x1234247802b00d6 0x7f42b4802f000a 0x20c01885810892 0x5a41f58a6c8047) (w 0xe7c0ff864f0916 0x20c16980230be6 0x2403583210456 0xbc002848d0056))) (q (q (w 0x160422481fd0ad2 0x122c2ed823c800b 0x106c0a6800b02d6 0xac03583210456) (w 0x11240fe8569005e 0x8e00280310b02 0x9e40a680cd013d 0xe3c1cf82910dc6)) (q (w 0x8ac01880050046 0x24017806b0642 0x16040fe85690056 0x1e7435340058892) (w 0x8e05b89868013 0xae30d82e90bf9 0x15bc306894d0dd9 0xc62bd84e4805f)))) (q (q (q (w 0x18b4057834b06d5 0xdb2035c6430c8a 0xb844be407986ce 0x1bfa041c38d0ea6) (w 0x285a045c8ed0386 0x4a4186408f881a 0x2962ac8a048143 0xfba053c55b0351)) (q (w 0x15dc08940cd8842 0x3b62ac8a6681b7 0x29e2089c28b0c55 0x157409c414d815a) (w 0x53e2ae87848273 0x3ea0aec5750f15 0x5bc19b40fb80c6 0x3761dd80dc82d3))) (q (q (w 0x5ae2f685970e01 0x12120c8c57d1011 0x15e429f875f038a 0x69e19583c8834b) (w 0x246a0d4c3130d35 0x102c48f41af8ab2 0x13b43e541b18af6 0x7c35741c9881a)) (q (w 0x241c1d041cb8052 0x72e0e586ba83a7 0x7ce18283071399 0x41608281070dd5) (w 0x41e18183011399 0x7ee0df81c308f1 0x7fe16686790595 0x28aa10bc40707b9)))))) (q (q (q (q (q (w 0x1ac1594223817e 0x165c20c85e080d7 0x4d609a86028457 0xda41a5834d021d) (w 0x7f4398410f86da 0x90e2a78880845b 0xdb451582e71049 0x1b9407a424b8516)) (q (w 0xb14166425381de 0x19bc338862d0de6 0x15b42d9425589b2 0xa243a582ce84e3) (w 0x7a60f781e8852f 0x23aa0f7c325085d 0xbfc159429f8ace 0x2bc16582cf0c8a))) (q (q (w 0x1d7c3a740af81d2 0x39402342b1832a 0xe5c24085e6808f 0x9e01381b48567) (w 0x6d60dc81bd08f1 0x20aa15ec57d0e89 0xd3405842c58242 0xa8c07540b18c06)) (q (w 0xb3a075c77b1456 0x2e44c342d380b6 0x13f40ce845885ab 0x20941b5419d89f2) (w 0xbb6171876485d3 0xbc6202840f05b1 0xc2c38782490cd1 0x8f217bc23b0b96)))) (q (q (q (w 0x59c005820501be 0x1435041678b02 0x1f2434742f98d1e 0xc0e27885088603) (w 0x16aa150c89f0541 0xc1e0d7826707a6 0x197a186c3f51419 0x102c0c8431d883a)) (q (w 0xcde13387468657 0xcf62b8856f0d75 0x24ca1a8c0bf0bfd 0x8ca1abc49b050a) (w 0x832022c0450086 0x9943a382338342 0xd7e1c186b686b3 0x26ca150c3cd0541))) (q (q (w 0xd121b0c211015a 0xa6416c4345862a 0xbbe17783448533 0xd1635084950d35) (w 0x1c6201cc0390d1d 0x1dca1b3c4dd056a 0x12121b7c49d0aaa 0x2d60b08195016a)) (q (w 0xdbc17a83650a79 0x96c3bc4161893a 0xdbe2c683a086cb 0xbd43e7825b0f81) (w 0xdce145855b11b2 0xa821bac4cf0945 0xb7c26642a1824a 0x135216fc4fb09fe))))) (q (q (q (q (w 0x4dc1b8437784c2 0xde6411868e86e3 0x149c29289890f05 0x1ab427e438d817e) (w 0x24a42ef439b89a2 0x107c404439d89c6 0xb5c20a86f0875b 0x806100868e85af)) (q (w 0xebe268832909f9 0xb3a0d0c1a10ff1 0x1a3a1d8c2ed065a 0x884347413f827e) (w 0x896112868e8443 0x1a3a113c2270d1d 0x31c347421f843e 0x326064868e818f))) (q (q (w 0x1a3a1d9c5650d1d 0x15a434743b58ad6 0x5160a2868e876f 0x1a3a11fc23f0d1d) (w 0x9ac34741fd83fa 0x51e0a3868e84d7 0x9020a5c14b0d1d 0x9b43474241840e)) (q (w 0xf263b4868e84db 0x1a3a1eec74d0d1d 0x1d0434743df8f4e 0xfae3f9868e87d3) (w 0x1a3a0e6c1cd0d1d 0x204c34743ef8fce 0x101e386868e880b 0x1a3a207c9570d1d)))) (q (q (q (w 0x81c03644178cb2 0x8a6114868e80db 0x1a3a20cc7090d1d 0xe9434744218fea) (w 0x10b634b868e874b 0x1a3a149c2930d1d 0x81c04c44338d22 0x21e043868e8133)) (q (w 0x56a21ac2070c31 0x81c012415b840e 0x27e04f868e804b 0x1a3a065c2070195) (w 0x14347407d80fa 0x81e116868e800b 0x1df2116c3730d1d 0x5e2008c0130022))) (q (q (w 0x1494111401383be 0xdce12d843c82f3 0x172c11d830b0741 0x7cc16644378b0e) (w 0x1c9c10641f3820e 0x6cc2324439818a 0x13f4166853102aa 0x5dc142812d0936)) (q (w 0x4c3f6833502d2 0x13cc0ef80610fa2 0x17c011401382de 0x6ce292847480c3) (w 0x281a0efc0bb14e1 0x13ec2c482450652 0x1bfc38587471376 0x161c2a6856d1426))))))) (q (q (q (q (q (q (w 0x151444387188877 0x106c13784e70a7e 0x159c1b8441b856a 0x119a1b8c39906aa) (w 0x146450d43ef87de 0x11662bd8898887b 0x11762c382670b51 0x15ec2cb84150bb9)) (q (w 0x11a61be811a882b 0x1acc363808f0d7d 0x1a6c047811a88df 0x1a9a23cc46f0d3e) (w 0x11e623c846988d2 0x10fc34080a10729 0x1a9427e8323066a 0xa744fe807088fb))) (q (q (w 0x5fc1f383950016 0x8dc51f804902f6 0x3e403687dd1292 0x1654101824d01fa) (w 0x4742c18229032a 0x5f420680e50232 0xc0c397406d8352 0x252411b87a30302)) (q (w 0x1c625b816f0b06 0x1cac1cb831b0729 0x1b425b80710a92 0x160c2e3847d02fa) (w 0x6a4072840d023a 0x14d44bd845e80db 0x27da038c1f50a86 0x25243d186a303a6)))) (q (q (q (w 0x2841ca80bf00e2 0xc9c17083350d02 0x1a9427d84fd0936 0xa42a8806d0c6a) (w 0x160c114816f0d3e 0xd8c35381a901ca 0x4a405c83b880db 0x1b634f806d0242)) (q (w 0x11e403687af0d09 0x6dc0dd81bf0386 0x1a4c09b406d84e6 0xd541cc89a70726) (w 0x3e600280388143 0x3f6206857f1429 0x115401f84f70f5d 0x1cb4193844300d6))) (q (q (w 0x126442b88db03a2 0x154423686a10eb6 0x46634280630d4a 0x9421f84bb0be1) (w 0xdac16c82850682 0x14cc1a3835b01ba 0x3d40698121072e 0x4c05f85370d02)) (q (w 0xdf408c8449000a 0x171c20685510afe 0x18c35280fd0d36 0x117435340258d0a) (w 0x12fc17d83bb07ce 0x1c42a5406f80de 0x1a9c1ca8561097a 0x1bc16c835b0f3a))))) (q (q (q (q (w 0x34c0e9885d0c6e 0x1a0405f82410a6e 0xc9c19a8449000a 0x1a8414282870646) (w 0xa8c46d82cb0c3a 0xdf43428063004a 0x1a6c2a884230afe 0x962b686a501fa)) (q (w 0x2d43a4805113a1 0x64c01081490a6a 0x113c4af8167031e 0x123c00289c903ca) (w 0x860b2857f0892 0x3ac11e84f50ed5 0xeec24d807101ca 0xdb422a86a70a42))) (q (q (w 0x2fc1c681610f76 0x1a842b685510afe 0x71c1bc406f8eb6 0x51435381830766) (w 0x37c434822d00ca 0x7f4043842d047e 0x1d6c47e868100de 0x940b280210d42)) (q (w 0x3f434d85c7081a 0xa4c1bc40218d4a 0x21c11f8065080a 0x961d981fd02ca) (w 0x15b435285b30d4d 0x4b44d1888480cb 0x3c40ba80e50152 0x1cb4035803d007e)))) (q (q (q (w 0x1a1403188570ec6 0x11b41be8007004a 0x1d6c35081fd0aa2 0x167c07e869b000a) (w 0xd74051800a800f 0x10b41cb84990a8a 0x1a04032800710d2 0x14350875b11fa)) (q (w 0x3f434d840d0afe 0x8415a82fd0d4a 0x13440ee8a02800f 0x9cc2e787af0b9a) (w 0x1c8c11b81d302aa 0x25a417186850482 0xd1c3dd836906d6 0x15fc1be83970a92))) (q (q (w 0x9605f856d0aa2 0x1a143d1868700dd 0x1c01280d30a6e 0x11b401082fd056a) (w 0x103407e869b0846 0x127c34d40078d4a 0x1062010c06301fa 0x2bc17a4025872a)) (q (w 0x1a9c3b18021007a 0x1d6c24c841b004a 0x11b41be86a1068a 0x103407e869b0aa2) (w 0x5bc35280070d52 0x1c0c25f84608043 0x1e32012c2d90532 0x7d429a87830e2a)))))) (q (q (q (q (q (w 0x1a6c00386a91156 0x5bc002824101fa 0x2a032c0210892 0x14cc2a4835d004a) (w 0x19415187b710a2 0x39400386a90146 0x8400282410892 0x1ec3db402582de)) (q (w 0x90407280070d52 0x1960b78021000a 0x1aa4032847f0ded 0x1412080e5000e) (w 0x92010c16f0042 0x1c35480210836 0x50c3f188008043 0x14d41028a750016))) (q (q (w 0xc9c15b40258892 0x2914389800880cb 0x192004c42d004a 0x236c1a6834b0a2a) (w 0x2435087bb01d6 0x15fc45a82a30576 0x1a6c21680bf081a 0x11ec0eb400981fa)) (q (w 0xbd41a386a7072e 0x2424786a10f76 0x1a143d1842d017e 0x1c35480e50042) (w 0x3f434d85510afe 0x402003c6a5081a 0x4bc51c40098abe 0x4cc17384a88043)))) (q (q (q (w 0x960c5842b014a 0x54a032c8250445 0x52c232404d809a 0x14e444b406b8966) (w 0x1c613c85de80df 0x1ee01580ab04a5 0x245a043c8f90275 0x2dc07840a38bda)) (q (w 0x2be1a1821c814b 0xd4205ac32709f1 0x1c1a06ec0bf146a 0xe9c21e40eb8c86) (w 0x4062648573075e 0x10f2061c0c30011 0x4662b983290372 0x4ec1a5828711f1))) (q (q (w 0xd441b4836d0032 0x1d9c1134137817e 0x3ae31680ea82a7 0x236a0b0c1a308b5) (w 0xdb20b2c2cf05fe 0xf9c38b41678b46 0x173c1d483fc82f7 0x18c16a417d8b96)) (q (w 0xd401f88da82ff 0x16f442485be806b 0x19742968012807f 0x194c377401382de) (w 0xfec18441818c96 0x1a12083c10709a6 0xe2c520418b8866 0x6fe22984f88377))))) (q (q (q (q (w 0x1ca0a3c1470d09 0x142a039c4c90552 0x62434241c38966 0x746122885e8313) (w 0x9220f2c30b0d31 0xbb412141f580da 0x5ea10ec54d094a 0x164442a417b8bde)) (q (w 0x89e12580a68447 0xb5a114c5590855 0x15d4045422d8af6 0x8f62f6832a8117) (w 0x1c2122c57b0759 0xedc1f740718afa 0x4660de81188493 0xf520dec4d106e9))) (q (q (w 0x15e4159424b8aae 0x41e1578106849b 0x91a008c0bd0021 0x7b434240bd888a) (w 0x4fe09f868483db 0x1a12123c4930d09 0x12443424253891e 0x7c60f886848527)) (q (w 0x1a120f3c1e70d09 0x514342406780ce 0x8fe11f8684828b 0x1a120afc15f0d09) (w 0x52434241438286 0x58e0b186848293 0x1a120c2c1850d09 0x61c34241838306)))) (q (q (q (w 0x5b60b7816c830f 0x1a214cc16f092d 0x5bc120406982de 0x90605c82a082df) (w 0x4a0b4c4f302d1 0x843a3401389e6 0x51c233402184ca 0x82c482429d876e)) (q (w 0xa2c1e581130ef2 0x114c0b389e48227 0xdca06ec0bf01ba 0x287433b41678152) (w 0xaa4141802f069e 0x23d44ec402f932e 0x1cea141c65305a2 0xfca147c37b051e))) (q (q (w 0xa4c0c342a18aa2 0xace0f882af8f46 0x61e0f68143030d 0x652113c2a7044d) (w 0x5b20f3c1ed03ce 0x132c05a407580ea 0xdf404c81ca816b 0x3f607e86a28133)) (q (w 0x7e44f0803b0555 0x4cc084813901e2 0x3c2084c79f00c6 0x23ba01bc037007a) (w 0x5243c941cb91c2 0xaae14d87a88293 0x1b1a0e5c3550395 0x51c20742b58706)))))))) (q (q (q (q (q (q (q (w 0x27612f809c856f 0xe5a0d6c3110359 0xbac1ce42cf8df6 0x12d411185bb07d2) (w 0x1052111c3b30b22 0x88c1f482d909c6 0x1a6a111c4e10af6 0xeec1f080c38186)) (q (w 0xf94111894b04b6 0xb643b880c285af 0x252c12d83bb05ae 0x30e1f2822309c2) (w 0xafe15f84590a75 0x29c38e83d111e5 0x6b416742d7888a 0x2484287802c835b))) (q (q (w 0x93c29f81e708c2 0x1584257821511ae 0x1494436402d848e 0xda4087853703cf) (w 0xa144f2424f826e 0x2fc10a89ed04b6 0xf440b0888a842b 0x27cc053836d0696)) (q (w 0x1a843ad87bb088a 0x15442cf80bf042a 0x209c127416189e6 0x2e42a8800904c6) (w 0xda40f3810e8013 0x79e2a8806301e2 0x856123814708c9 0x15ec20581b11271)))) (q (q (q (w 0xd4156860c849f 0x111443883d100f2 0x15bc2ab875b0d42 0xb3406d802e806b) (w 0xaa407d88c1019e 0x141c0d24079888a 0x93a0d2c4db0db6 0xe6406885e30632)) (q (w 0x142a127c40b06aa 0xb62167c33f0972 0x7260e482170882 0x72203ac07700e9) (w 0x77c47b40778732 0x7263ca8529069e 0x77e0a184b3053d 0x76404682ef0109))) (q (q (w 0x216263897509fa 0x12f4046c14308c5 0x4fc1e442178ac2 0xb8e0a28224853f) (w 0x15f420f828112ed 0xc6402682be85cf 0xe443cc838f0a92 0x16442be841f0502)) (q (w 0xc842fa80e5073e 0x39c10342eb8bea 0xa7a073c23f02c6 0x9b61d9823f04da) (w 0xfac136818b007d 0x107c1408046807f 0xa7e0d482eb008f 0x8fc2c883b3007d))))) (q (q (q (q (w 0xbae0cd8a1e807f 0x25dc042806710d1 0x19e2bd86a50bce 0x92410f828506c9) (w 0x20fa042c247028e 0x14fc12282790a02 0x107c14e821500d6 0xe7c116406b848e)) (q (w 0xef416b82db05b2 0x1384061875b0d42 0xa7c279859f0bd2 0x1a8c0d4856f0aa2) (w 0xd5c1b640c38d36 0xf2c05f835109be 0x62c0b38084842b 0x91c10a83cb047e))) (q (q (w 0x30c35383cb006a 0x1a7c14f869b0d46 0xdac1a387b6810b 0x3d407782c301a6) (w 0x259a061c2a30aa2 0x185c35080c3017a 0x10fc32585610242 0xeec1eb83c50e72)) (q (w 0x75c17e83150012 0x15ec20585eb022a 0x2f605f86a30ade 0x149c12b88e5010d) (w 0x2244108820d0a46 0x2682043c24b0872 0x15bc47280b50b46 0xb043aa8474816b)))) (q (q (q (w 0xb7c27c81b9036a 0xf0c2d18981099a 0x21c13280b5026e 0x1a9c42c824b013a) (w 0x1a942b780bf017a 0x154404281a90d46 0xfe2f5803e810f 0xfc05ac0410d4d)) (q (w 0x21640c586a0817b 0x2f412d803f0d4e 0x21c04286a30d4a 0xe541c4403f8d36) (w 0x21e2f684e1096e 0xb640ca82510e49 0x13840bd808709c6 0xb62043c29103ae))) (q (q (w 0x28e2f680a30456 0x7b4259802700d5 0x7044da4027827e 0x101c1ca816080d7) (w 0x15bc0d485ed09c2 0x9c01a40bd8d36 0x91402083d904b6 0x1a8c05e86a70f3a)) (q (w 0xfc2f6869b0352 0x17d40234027810a 0x13cc2e38424806b 0x11e2708394807f) (w 0x8d41bc815f07d1 0x9b4381827910d2 0xecc2bd81fd047e 0xa142a38152810b)))))) (q (q (q (q (q (w 0x2f61db846508c6 0x30e11881c70305 0x44e35081130d4d 0x9e415885490375) (w 0x296c2248561042e 0x4563d182530cda 0x1d8407289410721 0x1e8c2bc85c7073e)) (q (w 0x9c00381a9004e 0x11ac28641538352 0x59e14984db0f46 0x9e0d4802702a6) (w 0x14fc0d2826f1479 0x5ac2f6840b122a 0xbc40f682ce82a7 0x121429f85dd00e2))) (q (q (w 0xa4c26d85790f46 0x278c4e140718bda 0x15a0b5c18f04fe 0x1d403f417b82b2) (w 0xb9c066811d14d2 0x2cc150407f81ca 0x179c32782be8167 0xe3c2a08549009a)) (q (w 0x1fa066c57b0dd2 0x73c0b6407f8502 0x97c2c580808307 0x1bdc2a4824c8103) (w 0x63e45580e50a86 0x49450880b905e5 0x69634f8551079a 0x694205807f004d)))) (q (q (q (w 0x9c16281a5000e 0x1d6203fc3130d4a 0xe7c066400f801e 0x1260248182819b) (w 0xaa03fc07f0d35 0x28943bf402b8156 0x1a72055c131018a 0xfe03f8029007e)) (q (w 0x16409e40c58f3a 0x5cc0bb88cf033e 0xe94351844d02aa 0x3943b080f90072) (w 0x15ec1be80270b8e 0x15ec2058804827b 0x1b7436341838bda 0x171c0f18845004e))) (q (q (w 0x11da0d2c07f09e6 0xda41b685250586 0x5cc0bb88cf0416 0x2cc05580810e7a) (w 0x2062a8856f0796 0x184c0aa80570161 0x3c072813d074a 0x154401385c70102)) (q (w 0x1be202bc3cb0af6 0x169424689cb0936 0x154403f80270226 0x161407c83cb0b3e) (w 0x136c253806f0a5e 0x9c34f80570d46 0x6942cf802900fe 0xa434e8281083e))))) (q (q (q (q (w 0xf2c13280ec80af 0x206013812f007e 0x5540b9819f119d 0x3943b086a3074a) (w 0x15ec01385c701f2 0x1a7c01f80810796 0xa0402b80290d3a 0x16a40d185a480af)) (q (w 0x252c1a282228103 0x1a9c2f68047010e 0x2932023c02700fe 0x2e400782a10a4a) (w 0x15bc1ec88bf105e 0x65c02385510d46 0x178c26d84c70306 0xa434e840b0bda))) (q (q (w 0xa0402b802700fe 0x11e12f8742801f 0x171c3b080e50199 0x15e014869d0502) (w 0x15c22680c505f1 0x15c062803880af 0x15e34f8029004e 0x113405389371119)) (q (w 0x29e0bf8026810f 0x2e40f389a111c5 0x1a840e184c707b2 0x8f4351856f010e) (w 0x76405386810686 0x9c01f85ed001e 0x1fc02b80290d3a 0x3944588762801f)))) (q (q (q (w 0x136c2e2857b004e 0x12343ad840b0bda 0x15c014869d02a6 0x3e34d800f00fe) (w 0x1dbc15f80cb0ff9 0x197c3cc82a30632 0xd543ae83bb01ca 0x9e007869f0d4a)) (q (w 0x49c340828100cd 0x158c04280270242 0x1a7c35283310b22 0x171c3b08035001e) (w 0x1ddc1f082d8804f 0xfe2bd877109c2 0x21a40fe823f05c5 0x9c047800e80af))) (q (q (w 0xaec102800a804f 0x15ec43483971482 0x19e1aa82810f46 0xc18581bf0299) (w 0xe5c15182c90802 0x3bc1e0805501a6 0x28443ae88df0282 0x19c0068125016e)) (q (w 0x15ec2e386a10662 0x4541be855306aa 0xb2a006c00f004e 0x3434f40678de6) (w 0x3c04786a5006a 0x2c0648056801b 0x8fc073871f040e 0x9c00683b50f46))))))) (q (q (q (q (q (q (w 0x524434400d801e 0x57c388806f14d2 0x9e123819309c6 0x131c2e9844308e5) (w 0x1d7c0ca85e70406 0x15ec13c8191004e 0x159c2b7800d06aa 0x12cc0464027801e)) (q (w 0x1b342b38247004e 0x15bc15e8443088a 0xa04006803f0d9e 0xd54072865f0546) (w 0x59c34f8307001e 0x105c1ee4027801a 0x3241714035876a 0x39c01a80df0016))) (q (q (w 0x9c1da81fd047e 0x93a013c57b001e 0xa4c0a940358222 0x17b40188077006a) (w 0x3c2bd800d004e 0x9e2b382aa801b 0xc619881250cc5 0x150c027816b02d9)) (q (w 0x39432f88ab0dee 0x3c006816f06aa 0xd4140818e806b 0x1a9201ac00d02de) (w 0x3c1aa857b0062 0xfc353404f801a 0x20ba01fc00f009e 0x6dc0cc886307a6)))) (q (q (q (w 0x5b4373817702ea 0xa04151804d02aa 0xc40728397127e 0x7f42a683550af6) (w 0x341be80f900c6 0xc601a803f001e 0x1a7a01fc6610005 0x18c05240318062)) (q (w 0xa8c38a87a8809f 0x6c401a8417076a 0xd541cc857b01a2 0x107c0068031001e) (w 0xc645388de801b 0x53201ac3cd0d69 0x19430886f30182 0x15400883f71152))) (q (q (w 0xc9416382e88023 0xf3404b4057885e 0xdf4008815080cb 0x2fc07a81a70aa6) (w 0x227c087401180ae 0x1540d38011006a 0x3405b80f500b6 0x146a008c69b0aa6)) (q (w 0x49400840359476 0x15e096814c8023 0x1be21a80cb0395 0x1a5203bc25308c5) (w 0x6414a4085883a 0x100c2048370810f 0x25e14682d2811b 0x197c2a480491291))))) (q (q (q (q (w 0x39408e80498096 0x55c08c8176814b 0x2341f182d8814f 0x21c033408d8812) (w 0x18ec0d7866703f2 0x472033c3db0c96 0x199a03ac22f00ea 0x13e02788f50262)) (q (w 0x2ae1e383db05a2 0x23dc05d809d04e9 0x18cc2ac808b11da 0xdfc07840c18c5e) (w 0x23b4045818c818b 0x159c03b40cb87f2 0x14fc18b40778892 0x1224242846b009a))) (q (q (w 0x2712066c7a30502 0x76c32640d18f46 0x70423b40ed895a 0xc61a4803081df) (w 0x36207cc19b14dd 0xfd407882cd006e 0x8440fc851d0de6 0x36630483310aa6)) (q (w 0x20a409381e10355 0x36405686f313f6 0x189c39082590c8e 0x188c3128601031a) (w 0x13fa06cc56d0c42 0xc229873703c2 0x190c31483310e0e 0x264353410f8bf6)))) (q (q (q (w 0x5408783608133 0x154c10880ad041e 0x14ac1d18352821f 0x154c09d860f088e) (w 0x7841d1886a8223 0x114c22884ff0a56 0xb3401e87370512 0x44408780551052)) (q (w 0x83c1088015015a 0x3642c781f70a36 0x43e2b685530662 0x44626783f70b91) (w 0x2641df83cf0181 0x44408783f513de 0xcc42b680d90b1e 0xd8419782d0821f))) (q (q (w 0x2b410780150c0a 0x292200ac5530422 0x5402a882908a6 0xfdc2918587041e) (w 0xe6c1d783ab07e2 0x154c2b6810f09a2 0x29ec4eb40ad8662 0xc2056c331015a)) (q (w 0x20a2018c623024a 0xb32087c05b0032 0xc201bc055006e 0xcc405682eb04ba) (w 0x1904383411189a2 0x12b409d82e50c1e 0xcbc22980ea8227 0x148c109810f0226)))))) (q (q (q (q (q (w 0xe6c1d783f107ee 0xcc417580990062 0x154c2b681d10756 0x1c141d7818c81d7) (w 0x4440e880eb0b0e 0xcc405682eb0ada 0x502056c6a5016e 0x1aa2075c8af07da)) (q (w 0x15416640ad815a 0xfc400a410f855a 0x163c0fb87b313e2 0x1324505810101b2) (w 0xc200ac331021e 0x404505801503a2 0x1a942b783310992 0x1b8434f80ad0d52))) (q (q (w 0xc08580b2802b 0xdc1cd80970ce6 0x3c4528856d0aa6 0x2792018c063016e) (w 0x1a7a01bc0b71452 0x76c5004015802a 0x2741e382f7031a 0x2dc22b85ad066e)) (q (w 0x161c1d882570ada 0x4a04bc55300c6 0x16c0814013866a 0x1a7405b891101ea) (w 0x2b60928015001a 0x2b435e801f0da5 0xc1c00a800d00fe 0x2b61a783fe802b)))) (q (q (q (w 0x187200ac0150d3d 0x16b2059c2a5064e 0xf1c03340ab8156 0x1c35140d98b5a) (w 0x40e34e8015000f 0x1d8c06982a311dd 0x269c054828501e2 0x15fc03183990ffe)) (q (w 0xc418281d2821f 0xdc14385530c3a 0x1c3a018c0bf106a 0xf1442040ed81da) (w 0xc9c0e9803501da 0x294401b82870062 0x2fc41a856d0aa6 0xca451183a08063))) (q (q (w 0x10dc0de818d139a 0x16b404e84a1078e 0x15b42a980b7066e 0xd62c382570b0e) (w 0x11bc001809102b5 0x243c07a805500b6 0x2461b18423016e 0xc9c196836f0e51)) (q (w 0x15bc080806d03ea 0x6744da89d280db 0x54452f84c904ba 0x3e407a80550ade) (w 0x24434d80bf02a2 0x246264842300da 0x3b636581a10419 0x1a72080c0f9016e))))) (q (q (q (q (w 0x24608180150122 0x247445b858300dd 0xd8c1cc835508de 0x26fc10641118846) (w 0xc9c0ce41138a36 0x44c08581d1026e 0x1a6c01b828d0516 0x11b42a980610222)) (q (w 0x108c03684c90ade 0x1a742648101016e 0xde0488103002a 0x1aa2036c0f901d9) (w 0xd43544037806e 0xd600a8423006e 0x44408480310d35 0xc634e842314a2))) (q (q (w 0xc201bc4c900d9 0x1ffc34d403188da 0x2fc237806d8d3a 0x1aa421180310152) (w 0xc601a8103002a 0x1aa2048c40d0149 0xc601a8031012e 0xc401ac00d0d39)) (q (w 0x1b5a04bc0990063 0x3b61be82b9003e 0x7d42e581d10319 0xdc293851f08be) (w 0x25c07684c90b5e 0xc42b880150846 0x19c37980c4802b 0x12840fc864b0182)))) (q (q (q (w 0x1bac3a3885b0422 0xc3c01485710aa6 0x2741ac80cb04ce 0x2aa01bc6a90aa6) (w 0xdc00a40678166 0x3dc0ff40158062 0x5605b8014806f 0x1fc04bc01f0d4d)) (q (w 0x1a82055c031002a 0x169c24d86a300ee 0x834291812d0cf6 0x1de2a982670422) (w 0x3062a985a10421 0x2ac00a807700fd 0x2ac0188067016e 0xde0748036802b))) (q (q (w 0x149c24e88e501b1 0x15c405b81af0182 0xc413382a90052 0x115200ac0150156) (w 0x1c2a018c17901ba 0x19e0c687d903ca 0x1c2a00ac0150d49 0xd6426a870f03f6)) (q (w 0x15bc083837b0106 0x2dc2a9809d0552 0x22dc43480a080ef 0xccc075407f8b06) (w 0x1a741aa857f024e 0x144202fc05f0d3e 0x1d6c350836d02f2 0xaca050c5530d36))))))))) (q (q (q (q (q (q (q (w 0xcc028800300ae 0x2dc488814f01ea 0x3440ef81250d42 0x1a7c02f80e50d02) (w 0x5435182930aa6 0xcc008869e8067 0x96c05040118d3a 0x1a6c3ad80bf13ca)) (q (w 0x17bc1ca802d0067 0x5414987a306ce 0x44351808f0d4e 0x332008c0990d3a) (w 0x1fa2016c57909b6 0x5d43b181550546 0xe1452a812d050a 0x15e0318561095e))) (q (q (w 0x1b0c05b8a510211 0x4400a80570dc2 0x1b841af405f8d46 0xca02fc01100be) (w 0x1a742f7810f00ae 0x4400a86a300be 0x1a7a008c0990d4e 0x19a019c0110e66)) (q (w 0x8409981710452 0x29640bb405f80c6 0x2662c3856d0652 0x12cc02888a308c9) (w 0xc2050c1870286 0x154c05086a10eb6 0x39406888b50546 0x103434d82930f46)))) (q (q (q (w 0x5434e86a301fa 0x14aa018c0330022 0x94332844700ba 0x19c0fb809d008e) (w 0x842c3856d00be 0x13cc03180990aa6 0x860188011002a 0x63438581e50475)) (q (w 0x154c2b68359013a 0x1e8c149815c804b 0x92018c6a30d3e 0xc40104033816e) (w 0x4e40f54031802a 0xabc334865300a2 0x7e409683db03e2 0x199c37587470d02))) (q (q (w 0x13cc1338061035e 0x154c1ac809d0196 0x108c012808b07f6 0xc405b84f30d46) (w 0x8600a80210022 0x8403180990065 0x8600a84f30022 0x84012c0350d51)) (q (w 0xce18386c48063 0x5401982930059 0x46018837d0022 0x1aa400880710d45) (w 0x1a7a008c021002a 0x1aa2008c0110dc2 0x5400886a3145e 0x12ac12140118042))))) (q (q (q (q (w 0x1114376887b0586 0x229c26140218ade 0x8409d86130c22 0x97400184d5029a) (w 0x54402a805b04c6 0x24441a4884301ea 0x13cc2a98125016e 0xe34f8011002a)) (q (w 0xeec1ca82fd0011 0x1ba004c56f02c2 0x1a6c0368399116e 0x18d435385830012) (w 0x11b400a80030d3a 0x1a6a001c0250022 0x1a7c34e808f0f3a 0x11a2001c003060e))) (q (q (w 0x7fa004c02900ee 0x184c2fb863d00aa 0xec03540218c1e 0x14a44c784770fbe) (w 0x154c09d82130a4e 0x11a2016c2a90ade 0x1ac23b40318052 0x84c1328527131e)) (q (w 0x16c1658019041a 0x274154856f0002 0x8cc06040018aa6 0x4010802d04ca) (w 0xaa42a9809d00f2 0x13cc01889970052 0x3bc12a40018012 0x1ec4292834f0616)))) (q (q (q (w 0xaa42b785c10fbe 0x182c52e4019932e 0x2ec00c80d7006e 0x15bc27980090002) (w 0x5400180290552 0x11c40be40018022 0x218c0c6865702ee 0x15bc030825d0412)) (q (w 0xab433982a70dc2 0x18c0538a510aa6 0x117c293886c8007 0x262b785530ce6) (w 0x5ec51280b1010d 0x42c431863d10a6 0x154c030825d0412 0x3c45288009106a))) (q (q (w 0x1d8c30e82dd00c6 0x18c52880a70212 0x5427980250006 0xe05b80010022) (w 0xdec1fa80230ca5 0xb740e4806309e6 0x15bc30e80db04f6 0x28a004c5530552)) (q (w 0x86c2be83e30502 0xad40f180ed0d36 0x13c335402189e6 0x154c0108381021a) (w 0xffc528802909e6 0x20d452884290212 0x9ec16e81c907da 0xaa42b7861d01b6)))))) (q (q (q (q (q (w 0xda010c0090aa6 0x6401080bb005e 0x187406d82dd0012 0xc154827b0052) (w 0x5427980110002 0x229c0f786468003 0x1b52001c3491086 0x252004c6bd001a)) (q (w 0x3c35a401184ee 0x3cc00b8036802b 0x18c13d88350552 0x1f4063800a802f) (w 0x7f411f80e7056e 0xd8c08d80198002 0x22409540218d4e 0x1a40b681c503aa))) (q (q (w 0x294024804d0822 0xd5414d80850cbe 0x4413b80e50b06 0x1e82011c00103fa) (w 0x110c07f81ad0b62 0x11dc08f8193038a 0xc8c151804b02da 0x10c418e841d01c6)) (q (w 0x109c1dd83e1070e 0x9dc00881550046 0x160c1aa83b7013e 0x407284af03fa) (w 0x1a8c09288350152 0x3402b86d10846 0x2692011c6a70042 0x1f343098093007e)))) (q (q (q (w 0x49430d8003106a 0x4031801f089a 0xf41828a308007 0x20d43e688df0eba) (w 0x1db4092861b0692 0x7c01180030012 0x1a7a001c0210d4e 0xe353800300fe)) (q (w 0xe00181170d4d 0x2272004c0c9004d 0x892010c00104d6 0x602011c201018e) (w 0x400440278106 0x8e00080228013 0xe643d286930119 0xb8417689fe805b))) (q (q (w 0x15343a980810cd2 0x7cc3c483f10b0e 0x48c013402f80c6 0x7cc00b82a906f6) (w 0x110c36c402780c6 0x16bc14c82850876 0xedc236827b0992 0xac41a40338002)) (q (w 0x20bc040818c8057 0x6240e38044806b 0x40b1823f030a 0xee00c869c806f) (w 0x1cc00080e10749 0x58c01d86a50d46 0xc0028019067a 0x8c0058037048e))))) (q (q (q (q (w 0x7f411f807d076e 0x6600081470316 0x11341e9802f0049 0xb40048868805f) (w 0x1a7434f85830732 0x2450c802e8013 0x2702004c0190006 0x2834092802b0692)) (q (w 0xc00c80090057 0x9e01386a2805b 0x20141f184b1150d 0xa0405186810646) (w 0xa142be85ed0826 0x9ec35481230c3a 0x1a8c01380170552 0xc2268363000a))) (q (q (w 0x5e35280010d3e 0x1a8a013c02d0d3d 0xb400b84f30066 0xc00c8009000a) (w 0x2b43ef40038002 0x1d41d2402f8b82 0xb7401780d30dfa 0x4a420982810c3a)) (q (w 0x1a0435482a904f6 0xc00081fd0d46 0x5c0b480b3004e 0x141db8009005a) (w 0x2f2001c0010032 0x2600083b712aa 0x89200bc0010441 0x406340198002)))) (q (q (q (w 0xb600080c8804f 0xed2017c0010765 0x40fe40338002 0xee000814a806f) (w 0xf7201ec0010791 0x41ef403f8002 0x11e00083e8808b 0xc02024c0010399)) (q (w 0x401c404b8002 0x13600083788073 0xe92027c0010841 0x400240518002) (w 0x1560008206800b 0x51202bc001028d 0x411f405b8002 0x17e000813e80bb))) (q (q (w 0xada030c0010315 0x413640678002 0x600080e680d3 0x188a035c1b3117d) (w 0x1a6a037c1dd03b6 0x7406140718006 0x57c024823510d2 0x762c1805d006e)) (q (w 0x1a6c00e80470169 0x17403380570006 0x6a200ec06104b6 0x7600e80498006) (w 0x243202bc12900e9 0x74029805900ca 0x150419d81ac80a7 0x160c4a387dd072a))))))) (q (q (q (q (q (q (w 0x15a02cc4af0bde 0x3d202bc01d000a 0x154409280b900a6 0x6a029c69f00e2) (w 0xe541f38059063e 0xd0c05781e90a16 0xb5407a86810242 0x12bc01080630172)) (q (w 0x7407286350d4e 0x213200dc6a5081a 0xbb432f84d50546 0xdb41a385250696) (w 0xf643da826104d2 0x6c2c380b90082 0x1435180710aa2 0x6e34e8053081a))) (q (q (w 0xec25e85850011 0x9f413b85cb008e 0x1a04094809104e6 0x171c36882990026) (w 0x1a8c26484f3003a 0x15c04d4009800a 0x9cc04a823702aa 0x13cc00486a7124e)) (q (w 0x160c029840d0036 0xdc351869d01ca 0x1aa400e8071000a 0x122001c003001e) (w 0x2a001c00306fa 0xfc002c027005a 0xcc01c805d0002 0x62004c0e50b06)))) (q (q (q (w 0x4e019802d00b6 0x1a6c34f80090d39 0xddc03540098006 0x10c4353872d0082) (w 0x9dc351819700d2 0x15411b81550f46 0xf3447883f101ca 0x1a7c01c805d024a)) (q (w 0xdc004856d0d42 0x1ada00cc0030b06 0x2400c86b90482 0x6618680098006) (w 0xa434d80970011 0x2634f80190012 0x27e42228997051d 0x6e00186a08033))) (q (q (w 0x1c7c02787a31325 0x134005835d01be 0x160c02e800100d2 0x6001802f006e) (w 0x4008815f008d 0x1a6a000c03700d2 0x1a9a008c009011e 0xf1432940018002)) (q (w 0x594396817f104e 0x4145806310ae 0x4400d80090846 0x1a74008801b1202) (w 0xb3406782828023 0x41c07d82a906f6 0x442118445043a 0x7600485870036))))) (q (q (q (q (w 0x8e402280e10009 0x1a8c3d1858112c2 0xcc2cf8037003a 0xa402e80310d36) (w 0xc4008401d8022 0x6c2a780188043 0xdfc30e40198022 0x48c082833901e2)) (q (w 0x19d403d865509ae 0xb44323864b0c5a 0x642c380090846 0x6c031829703e6) (w 0xd200cc0110aea 0xfe41e387d90116 0x161c00d854f0032 0x4600e80210022))) (q (q (w 0x434e40198cb6 0xe6448180048003 0x7634e869b00da 0x744ee80b9044d) (w 0x56415184450d4e 0x2134004801b0032 0x4400084c9088a 0x4427980070036)) (q (w 0x6a000c0090d3a 0x44000800784e2 0x1c00840018062 0x12c3d040018002) (w 0x15f401980050016 0x17c061803c800b 0x8e411a804304f2 0xcc009800502c6)))) (q (q (q (w 0x162be805d006e 0x5c00580430185 0x17401b80330046 0x2600086a8800f) (w 0x1922005c0310d39 0x17c003401184c2 0x1e8c4b0823904f2 0x17401b80130afa)) (q (w 0x1c2258004800f 0x40018009002a 0x141b1800e800b 0xac36b40058012) (w 0x140008039003e 0x1e00086c90006 0x3434e802b012d 0x54003869f000a))) (q (q (w 0x1e435140078002 0xc00086a1012e 0x54006869d145e 0x1a9400080070012) (w 0x360008024800f 0x1ebc0ba813500dd 0x35406b805102aa 0x1274008806301a6)) (q (w 0x1c00f88150d42 0x54006837d0016 0x60018001000a 0x4079821901e1) (w 0x1c03186a1093a 0xc006837d0016 0x22000c363000a 0x1001e)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h52 h60 h64 h79 h91 h96 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1271 121),(R Z2408 u15 15),Z3323⟩,⟨Z366,(R u91 (R u79 Z1598 79) 91),Z2639,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u14 Z672 14),(R u37 Z1960 37),Z2887,(R u14 Z672 14)⟩,⟨Z1024,(R (R Z2191 u44 44) u171 171),(R u121 (R u91 Z3040 91) 121),Z1024⟩⟩,⟨⟨(R u65 Z65 65),Z1336,(R u79 Z2428 79),Z3521⟩,⟨(R u65 Z441 65),(R (R Z1761 u97 97) u100 100),Z2767,(R (R Z4071 u32 32) u96 96)⟩,⟨Z777,Z2009,(R u57 Z2924 57),Z777⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3166,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2486,Z3642⟩,⟨(R u14 Z477 14),(R u36 Z1819 36),Z2799,Z4132⟩,⟨Z921,Z2052,(R u121 Z2940 121),Z921⟩,⟨(R u21 Z1142 21),(R u14 Z2333 14),Z3208,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u14 Z1510 14),Z2588,Z3773⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 Z1908 37),Z2840,(R u91 (R u79 Z555 79) 91)⟩,⟨Z969,(R Z2112 u97 97),(R u121 Z2977 121),Z969⟩,⟨(R Z1203 u32 32),Z2361,Z3260,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1293,Z2413,Z3425⟩,⟨Z402,(R u36 Z1724 36),Z2645,Z4030⟩,⟨(R u14 Z685 14),(R u37 Z1971 37),Z2907,(R u14 Z685 14)⟩,⟨Z1039,(R (R Z2195 u44 44) u171 171),(R u57 Z3111 57),Z1039⟩⟩,⟨⟨(R u65 Z69 65),Z1340,Z2444,Z3546⟩,⟨Z459,(R u36 Z1773 36),(R Z2776 u53 53),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u79 Z812 79),Z2019,(R u57 Z2928 57),(R u79 Z812 79)⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),(R (R Z3181 u64 64) u190 190),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1458 21),(R u121 Z2516 121),Z3663⟩,⟨Z505,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2811,Z4140⟩,⟨Z925,(R u57 Z2067 57),(R u121 Z2944 121),Z925⟩,⟨(R u85 Z1158 85),Z2340,(R (R Z3232 u64 64) u191 191),(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u14 Z1520 14),Z2592,Z3816⟩,⟨(R u12 Z567 12),(R Z1931 u166 166),Z2850,(R u12 Z567 12)⟩,⟨(R u91 Z980 91),(R (R Z2140 u44 44) u170 170),(R u121 Z2981 121),(R u91 Z980 91)⟩,⟨Z1218,Z2372,Z3292,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1311 u28 28) u154 154),(R u79 Z2417 79),Z3491⟩,⟨Z406,Z1729,Z2680,Z4041⟩,⟨(R u79 Z756 79),(R u101 Z1985 101),(R u57 Z2915 57),(R u79 Z756 79)⟩,⟨(R u85 Z1062 85),Z2219,(R u121 Z3132 121),(R u85 Z1062 85)⟩⟩,⟨⟨Z88,(R u91 Z1384 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u14 Z466 14),Z1785,Z2791,Z4120⟩,⟨Z897,(R u36 Z2028 36),(R u121 Z2932 121),Z897⟩,⟨(R u85 Z1111 85),(R u101 Z2313 101),Z3187,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),Z2551,Z3670⟩,⟨(R (R Z511 u76 76) u78 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815,Z4153⟩,⟨(R Z930 u81 81),(R u57 Z2080 57),(R u60 (R u57 Z2949 57) 60),(R Z930 u81 81)⟩,⟨(R u85 Z1168 85),(R u14 Z2344 14),(R (R Z3236 u64 64) u191 191),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z1550 u78 78) u96 96),Z2613,Z3821⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1936 101),(R Z2858 u117 117),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1001,Z2164,(R u60 (R u57 Z3002 57) 60),Z1001⟩,⟨Z1227,Z2385,(R (R Z3312 u96 96) u124 124),Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1326,(R u79 Z2424 79),Z3505⟩,⟨(R Z429 u137 137),Z1757,(R (R Z2699 u100 100) u124 124),Z4049⟩,⟨(R u79 Z773 79),(R u101 Z1996 101),(R u57 Z2919 57),(R u79 Z773 79)⟩,⟨(R u21 Z1077 21),Z2250,(R u121 Z3144 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1391 91),Z2480,Z3632⟩,⟨(R u14 (R u12 Z472 12) 14),Z1810,Z2795,Z4125⟩,⟨Z903,Z2035,(R u121 Z2936 121),Z903⟩,⟨(R u21 Z1130 21),Z2325,Z3199,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1496,(R (R Z2565 u52 52) u178 178),Z3752⟩,⟨(R (R Z538 u15 15) u27 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2830 u53 53),(R (R Z538 u15 15) u27 27)⟩,⟨Z946,(R u121 Z2100 121),(R u57 Z2953 57),Z946⟩,⟨Z1182,(R u14 Z2348 14),Z3252,Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R u91 Z1592 91),(R (R Z2619 u52 52) u179 179),Z3854⟩,⟨(R u79 Z656 79),(R u101 Z1941 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z656 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2168,(R u121 Z3036 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),Z2394,Z3318,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 (R u91 Z1274 91) 121),Z2409,Z3325⟩,⟨(R Z375 u136 136),(R u79 Z1599 79),Z2641,Z3909⟩,⟨(R u14 Z674 14),(R u37 Z1961 37),Z2888,(R u14 Z674 14)⟩,⟨Z1036,(R (R Z2192 u44 44) u171 171),(R u121 (R u91 Z3041 91) 121),Z1036⟩⟩,⟨⟨(R u65 Z66 65),Z1337,Z2435,Z3524⟩,⟨(R u65 Z447 65),Z1765,Z2768,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u14 (R u12 Z788 12) 14),Z2011,(R u57 Z2925 57),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3178,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1447,Z2488,Z3644⟩,⟨(R u14 Z478 14),(R u36 Z1822 36),(R Z2802 u117 117),Z4133⟩,⟨Z922,Z2057,(R u121 Z2941 121),Z922⟩,⟨(R u21 Z1144 21),Z2335,Z3209,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u14 Z1517 14),Z2589,Z3774⟩,⟨(R u79 Z556 79),(R u37 Z1910 37),Z2841,(R u79 Z556 79)⟩,⟨(R u91 Z970 91),Z2117,(R u121 Z2978 121),(R u91 Z970 91)⟩,⟨(R Z1206 u32 32),Z2366,Z3261,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1305,Z2414,Z3427⟩,⟨Z403,(R u36 Z1726 36),Z2646,Z4032⟩,⟨(R u14 Z687 14),(R u37 Z1972 37),Z2909,(R u14 Z687 14)⟩,⟨(R u21 Z1046 21),Z2211,(R u57 Z3112 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1372 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u14 (R u12 Z460 12) 14),(R u36 Z1774 36),(R Z2777 u53 53),Z4115⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u36 Z2022 36),(R (R u57 Z2929 57) u185 185),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u85 Z1108 85),(R Z2299 u173 173),(R (R Z3182 u64 64) u190 190),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1475 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3665⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2812,Z4141⟩,⟨Z927,(R u57 Z2070 57),(R u121 Z2945 121),Z927⟩,⟨(R u85 Z1159 85),Z2341,(R (R Z3233 u64 64) u191 191),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1533,Z2593,Z3817⟩,⟨(R u12 Z570 12),(R u101 Z1933 101),Z2851,(R u12 Z570 12)⟩,⟨(R u91 Z982 91),(R (R Z2141 u44 44) u170 170),(R u121 Z2982 121),(R u91 Z982 91)⟩,⟨Z1220,(R Z2377 u78 78),Z3293,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1312 u28 28) u154 154),(R u79 Z2418 79),Z3495⟩,⟨(R u1 Z408 1),Z1732,Z2686,Z4042⟩,⟨(R u79 Z761 79),(R u101 Z1986 101),(R u57 Z2916 57),(R u79 Z761 79)⟩,⟨(R u85 Z1066 85),Z2220,(R u121 Z3137 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1388 91),Z2467,Z3610⟩,⟨Z469,(R Z1791 u33 33),Z2792,Z4122⟩,⟨Z898,(R u36 Z2029 36),(R u121 Z2933 121),Z898⟩,⟨(R u85 Z1112 85),(R u101 Z2316 101),Z3188,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1488 85),Z2560,Z3689⟩,⟨Z512,(R u101 Z1889 101),Z2823,Z4163⟩,⟨(R Z932 u81 81),(R Z2086 u33 33),(R u60 (R u57 Z2950 57) 60),(R Z932 u81 81)⟩,⟨(R u85 Z1170 85),(R u14 Z2345 14),Z3239,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1553,(R (R Z2615 u52 52) u179 179),Z3823⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1937 101),Z2859,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2165,(R u57 Z3010 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R Z1230 u96 96),Z2387,(R (R Z3315 u96 96) u124 124),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1328,Z2425,Z3506⟩,⟨(R u65 Z434 65),Z1758,Z2753,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u79 Z774 79),(R u101 Z1997 101),(R u57 Z2921 57),(R u79 Z774 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2273 u76 76) u100 100) u124 124),(R u121 Z3150 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1392 91),Z2482,Z3635⟩,⟨(R u12 Z473 12),Z1811,Z2796,Z4126⟩,⟨(R Z906 u17 17),Z2045,(R u121 Z2937 121),(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),Z2329,Z3205,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1500,(R (R Z2567 u52 52) u178 178),Z3755⟩,⟨(R u91 (R u79 Z550 79) 91),Z1905,Z2837,(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R Z957 u17 17) u27 27),(R u121 Z2102 121),(R u57 Z2954 57),(R (R Z957 u17 17) u27 27)⟩,⟨Z1189,(R u14 Z2349 14),Z3257,Z1189⟩⟩,⟨⟨(R u79 Z343 79),(R u79 Z1595 79),Z2626,Z3866⟩,⟨(R u79 Z657 79),Z1957,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 Z657 79)⟩,⟨Z1017,Z2169,(R u121 Z3037 121),Z1017⟩,⟨(R (R Z1256 u17 17) u27 27),Z2399,Z3319,(R (R Z1256 u17 17) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u91 Z1277 91) 121),Z2411,Z3327⟩,⟨Z400,Z1712,Z2642,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u14 Z683 14),(R u37 Z1969 37),Z2895,(R u14 Z683 14)⟩,⟨Z1037,(R (R Z2193 u44 44) u171 171),Z3105,Z1037⟩⟩,⟨⟨(R u65 Z67 65),Z1338,Z2437,Z3525⟩,⟨(R u65 Z450 65),(R u36 Z1770 36),Z2770,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u36 Z2016 36),(R u57 Z2926 57),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1104 85),(R u37 Z2284 37),(R (R Z3179 u64 64) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R u57 Z2490 57),Z3651⟩,⟨Z479,(R u36 Z1825 36),(R Z2803 u117 117),Z4134⟩,⟨Z923,(R Z2058 u100 100),(R u121 Z2942 121),Z923⟩,⟨(R u85 Z1156 85),(R u14 Z2336 14),Z3210,(R u85 Z1156 85)⟩⟩,⟨⟨Z173,Z1518,Z2590,Z3810⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 Z1911 37),Z2842,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u91 Z971 91),Z2124,(R u121 Z2979 121),(R u91 Z971 91)⟩,⟨Z1214,Z2367,Z3262,Z1214⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1309 u28 28) u154 154),(R u79 Z2415 79),Z3430⟩,⟨Z404,(R u36 Z1727 36),Z2674,Z4033⟩,⟨(R u14 Z689 14),(R u37 Z1974 37),Z2910,(R u14 Z689 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2217,(R u57 Z3117 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1373 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3557⟩,⟨(R u12 Z462 12),(R u36 Z1775 36),(R Z2778 u53 53),Z4116⟩,⟨Z883,(R u36 Z2023 36),(R u121 Z2930 121),Z883⟩,⟨(R u85 Z1109 85),(R u101 Z2307 101),(R (R Z3184 u64 64) u190 190),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z2541,Z3666⟩,⟨(R (R Z507 u76 76) u78 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2813,Z4146⟩,⟨Z928,(R u57 Z2074 57),(R u60 (R u57 Z2947 57) 60),Z928⟩,⟨(R u85 Z1166 85),(R u14 Z2342 14),(R (R Z3234 u64 64) u191 191),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1544,Z2594,Z3818⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u101 Z1934 101),(R Z2855 u117 117),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨(R Z985 u81 81),(R (R Z2143 u44 44) u170 170),(R u60 (R u57 Z3000 57) 60),(R Z985 u81 81)⟩,⟨Z1221,Z2382,Z3298,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1314 u28 28) u154 154),Z2420,Z3500⟩,⟨(R u1 Z415 1),(R Z1737 u33 33),(R (R Z2697 u100 100) u124 124),Z4043⟩,⟨(R u79 Z771 79),(R u101 Z1987 101),(R u57 Z2917 57),(R u79 Z771 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2221,(R u121 Z3138 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1389 91),Z2473,Z3612⟩,⟨(R u14 (R u12 Z470 12) 14),Z1808,Z2793,Z4123⟩,⟨Z899,(R u36 Z2030 36),(R u121 Z2934 121),Z899⟩,⟨Z1128,(R u101 Z2320 101),Z3192,Z1128⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1490 85),(R (R Z2562 u52 52) u178 178),Z3690⟩,⟨(R u12 Z516 12),(R u101 Z1891 101),Z2824,Z4164⟩,⟨Z936,(R u121 Z2093 121),(R u57 Z2951 57),Z936⟩,⟨(R u85 Z1171 85),Z2346,Z3242,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z2616 u52 52) u179 179),Z3824⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1938 101),Z2862,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2166,(R u57 Z3011 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1235,Z2388,(R (R Z3316 u96 96) u124 124),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1331,(R u79 Z2426 79),Z3517⟩,⟨(R u65 Z437 65),(R (R Z1759 u97 97) u100 100),Z2764,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u79 Z775 79),(R u101 Z1998 101),(R u57 Z2922 57),(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2274 u76 76) u100 100) u124 124),(R Z3155 u117 117),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1393 91),Z2484,Z3639⟩,⟨(R u12 Z474 12),(R (R Z1813 u97 97) u100 100),Z2797,Z4129⟩,⟨(R Z908 u17 17),Z2046,(R u121 Z2938 121),(R Z908 u17 17)⟩,⟨(R u21 Z1133 21),Z2330,Z3206,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u14 Z1506 14),Z2580,Z3756⟩,⟨(R u79 Z551 79),(R u37 Z1906 37),Z2838,(R u79 Z551 79)⟩,⟨(R (R Z962 u17 17) u27 27),(R u121 Z2106 121),(R u57 Z2955 57),(R (R Z962 u17 17) u27 27)⟩,⟨Z1195,Z2356,Z3258,Z1195⟩⟩,⟨⟨(R u79 Z346 79),(R u91 (R u79 Z1596 79) 91),Z2627,Z3868⟩,⟨(R u79 Z660 79),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z660 79)⟩,⟨Z1020,Z2170,(R u121 (R u91 Z3038 91) 121),Z1020⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2404 u15 15),Z3321,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,(R u79 Z2412 79),Z3328⟩,⟨Z401,(R u36 Z1723 36),Z2644,Z4025⟩,⟨(R u14 Z684 14),(R u37 Z1970 37),Z2906,(R u14 Z684 14)⟩,⟨Z1038,(R (R Z2194 u44 44) u171 171),(R u57 Z3106 57),Z1038⟩⟩,⟨⟨(R u65 Z68 65),Z1339,Z2439,Z3545⟩,⟨Z455,(R u36 Z1771 36),Z2771,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u12 Z795 12),(R u36 Z2017 36),(R u57 Z2927 57),(R u12 Z795 12)⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),(R (R Z3180 u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1456 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3661⟩,⟨Z495,(R u36 Z1831 36),Z2806,Z4139⟩,⟨Z924,Z2064,(R u121 Z2943 121),Z924⟩,⟨(R u85 Z1157 85),(R u14 Z2339 14),Z3211,(R u85 Z1157 85)⟩⟩,⟨⟨Z179,(R u14 Z1519 14),Z2591,Z3811⟩,⟨(R u91 Z558 91),(R u37 Z1913 37),Z2849,(R u91 Z558 91)⟩,⟨Z972,(R (R Z2138 u44 44) u170 170),(R u121 Z2980 121),Z972⟩,⟨Z1215,Z2369,Z3263,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1310 u28 28) u154 154),Z2416,Z3488⟩,⟨Z405,(R u36 Z1728 36),Z2677,(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1983 u167 167),Z2911,(R (R u14 Z692 14) u142 142)⟩,⟨(R u85 Z1060 85),Z2218,(R u57 Z3118 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z87,(R u91 Z1375 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u12 Z463 12),Z1782,Z2790,Z4117⟩,⟨Z894,Z2025,(R u121 Z2931 121),Z894⟩,⟨(R u85 Z1110 85),(R u101 Z2310 101),Z3186,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),Z2547,Z3668⟩,⟨(R (R Z508 u76 76) u78 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2814,Z4152⟩,⟨Z929,(R u57 Z2076 57),(R u60 (R u57 Z2948 57) 60),Z929⟩,⟨(R u85 Z1167 85),Z2343,(R (R Z3235 u64 64) u191 191),(R u85 Z1167 85)⟩⟩,⟨⟨Z289,(R (R Z1547 u78 78) u96 96),Z2606,Z3820⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1935 101),(R Z2856 u117 117),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z989,Z2152,(R u60 (R u57 Z3001 57) 60),Z989⟩,⟨Z1224,Z2383,Z3304,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1325,(R u79 Z2421 79),Z3501⟩,⟨(R u1 Z421 1),Z1755,(R (R Z2698 u100 100) u124 124),Z4048⟩,⟨(R u79 Z772 79),(R u101 Z1995 101),(R u57 Z2918 57),(R u79 Z772 79)⟩,⟨Z1076,Z2222,(R u121 Z3143 121),Z1076⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1390 91),Z2478,Z3613⟩,⟨(R u14 (R u12 Z471 12) 14),Z1809,Z2794,Z4124⟩,⟨Z901,Z2031,(R u121 Z2935 121),Z901⟩,⟨Z1129,(R u101 Z2322 101),Z3193,Z1129⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1493 85),(R (R Z2563 u52 52) u178 178),Z3697⟩,⟨(R u12 Z521 12),(R u101 Z1895 101),(R Z2829 u53 53),Z4167⟩,⟨Z943,(R u121 Z2096 121),(R u57 Z2952 57),Z943⟩,⟨Z1180,(R u14 Z2347 14),Z3251,Z1180⟩⟩,⟨⟨(R u79 Z334 79),(R u91 (R u79 Z1591 79) 91),(R (R Z2618 u52 52) u179 179),Z3825⟩,⟨Z618,(R u101 Z1939 101),Z2875,Z618⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2167,(R u57 Z3013 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),Z2390,Z3317,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1335,(R u79 Z2427 79),Z3519⟩,⟨(R u65 Z440 65),(R (R Z1760 u97 97) u100 100),Z2765,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u79 Z776 79),(R u101 Z2000 101),(R u57 Z2923 57),(R u79 Z776 79)⟩,⟨(R u21 Z1081 21),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3158,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1422 91),Z2485,Z3641⟩,⟨(R u12 Z475 12),(R (R Z1814 u97 97) u100 100),Z2798,Z4131⟩,⟨Z920,Z2051,(R u121 Z2939 121),Z920⟩,⟨(R u21 Z1140 21),Z2332,Z3207,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1507,Z2586,Z3765⟩,⟨(R u91 Z554 91),(R u37 Z1907 37),Z2839,(R u91 Z554 91)⟩,⟨(R u91 Z967 91),(R u121 Z2109 121),(R u57 Z2956 57),(R u91 Z967 91)⟩,⟨Z1201,Z2358,Z3259,Z1201⟩⟩,⟨⟨(R Z349 u69 69),(R u91 Z1597 91),Z2630,Z3900⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1959 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z669 u69 69) u78 78)⟩,⟨Z1023,Z2188,(R u121 Z3039 121),Z1023⟩,⟨(R u121 Z1268 121),(R Z2406 u15 15),Z3322,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
