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
private def s2739389 : Store4 := (node (node (node (node (node (lf 548871) (lf 5436448837) (lf 3244369) (lf 548871)) (node (lf 5838659603) (lf 6510321749) (lf 15772057652) (lf 5838659603)) (node (lf 1053944579064430754) (lf 68726792429645) (lf 16912466044) (lf 1053944579064430754)) (node (lf 4094074925) (lf 140754468831420) (lf 4094074925) (lf 4094074925))) (node (node (lf 11074117765) (lf 4058707078566841466894) (lf 3187075) (lf 11074117765)) (node (lf 999903581619536014) (lf 53332690001999) (lf 1597547) (lf 999903581619536014)) (node (lf 1450033) (lf 110620845065368920025317422) (lf 1450033) (lf 1450033)) (node (lf 1432213954964701230) (lf 3162371) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 73733) (lf 5839151123) (lf 1335382) (lf 73733)) (node (lf 88255274378863047984037892) (lf 106993846205060452603936802) (lf 14228111444) (lf 88255274378863047984037892)) (node (lf 797232803100295312) (lf 9445818464107209818288) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6778626117) (lf 3211559) (lf 6778626117) (lf 6778626117))) (node (node (lf 1220629) (lf 1777876) (lf 123156577386536) (lf 1220629)) (node (lf 26940786663461) (lf 15638233256) (lf 15301697636) (lf 26940786663461)) (node (lf 101167217803412) (lf 8389566549) (lf 101167217803412) (lf 101167217803412)) (node (lf 4765294601) (lf 3277107) (lf 4765294601) (lf 4765294601)))) (node (node (node (lf 1597573) (lf 7315497029) (lf 3318163) (lf 1597573)) (node (lf 1237127) (lf 68725718556749) (lf 14227767363) (lf 1237127)) (node (lf 4094009381) (lf 110016824868412175078228012) (lf 4094009381) (lf 4094009381)) (node (lf 8389107757) (lf 69827243663455) (lf 8389107757) (lf 8389107757))) (node (node (lf 4764803079) (lf 6510223437) (lf 9664225296) (lf 4764803079)) (node (lf 417827) (lf 69825364418639) (lf 16912449603) (lf 417827)) (node (lf 3288703017) (lf 62129856946257) (lf 3288703017) (lf 3288703017)) (node (lf 4161241136) (lf 3252619) (lf 4161241136) (lf 4161241136))) (node (node (lf 9887797121270329483268) (lf 522464291522641940) (lf 1335398) (lf 9887797121270329483268)) (node (lf 125906229469349) (lf 522473088689405988) (lf 876630) (lf 125906229469349)) (node (lf 3557187603) (lf 1007715) (lf 3557187603) (lf 3557187603)) (node (lf 55531042086981) (lf 3326247) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 172037) (lf 8255152219) (lf 15771959336) (lf 172037)) (node (lf 26391030824968) (lf 909419) (lf 876646) (lf 26391030824968)) (node (lf 12416622761) (lf 7852433461) (lf 12416622761) (lf 12416622761)) (node (lf 4698177544) (lf 3350935) (lf 4698177544) (lf 4698177544)))) (node (node (node (lf 1597587) (lf 5436465223) (lf 3309933) (lf 1597587)) (node (lf 180232) (lf 139103322218715) (lf 15033172035) (lf 180232)) (node (lf 1433647) (lf 1957999) (lf 1433647) (lf 1433647)) (node (lf 8389107757) (lf 69827176546398) (lf 8389107757) (lf 8389107757))) (node (node (lf 11208351879) (lf 101553901350691461298487312) (lf 15771762704) (lf 11208351879)) (node (lf 1351717) (lf 1843297) (lf 14227783764) (lf 1351717)) (node (lf 3288670225) (lf 62129789599792) (lf 3288670225) (lf 3288670225)) (node (lf 1597507) (lf 3350935) (lf 1597507) (lf 1597507))) (node (node (lf 360314359609655304) (lf 990910679573102740) (lf 16107462768) (lf 360314359609655304)) (node (lf 56628003282983) (lf 127558718357668) (lf 1032278) (lf 56628003282983)) (node (lf 270245118056103956) (lf 811059) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 1026932878448541828) (lf 3260715) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 5704425477) (lf 53332555817045) (lf 12080144436) (lf 5704425477)) (node (lf 6789194545579406164104) (lf 1958123) (lf 1032294) (lf 6789194545579406164104)) (node (lf 4228341787) (lf 8523833435) (lf 4228341787) (lf 4228341787)) (node (lf 12175328519692063703106) (lf 3342661) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 4630585349) (lf 7449731143) (lf 3285391) (lf 4630585349)) (node (lf 4093812749) (lf 139103053717709) (lf 835651) (lf 4093812749)) (node (lf 4228243495) (lf 69826572574799) (lf 4228243495) (lf 4228243495)) (node (lf 138551150198956) (lf 141304224686305) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 73735) (lf 5839167571) (lf 548899) (lf 73735)) (node (lf 55528894308389) (lf 6510313552) (lf 14227955796) (lf 55528894308389)) (node (lf 97318524493969) (lf 141303419314353) (lf 97318524493969) (lf 97318524493969)) (node (lf 811075) (lf 3178789) (lf 811075) (lf 811075))) (node (node (lf 1812127763) (lf 51682885648454) (lf 11274838056) (lf 1812127763)) (node (lf 11745435815) (lf 60480052543526) (lf 15772418144) (lf 11745435815)) (node (lf 522450545680875540) (lf 958565) (lf 522450545680875540) (lf 522450545680875540)) (node (lf 5839052807) (lf 3211569) (lf 5839052807) (lf 5839052807))) (node (node (lf 117110136283283) (lf 6241869909) (lf 123157382692916) (lf 117110136283283)) (node (lf 1417379) (lf 62129722662957) (lf 16913358972) (lf 1417379)) (node (lf 499771) (lf 563017031416119356) (lf 499771) (lf 499771)) (node (lf 1695939) (lf 3293515) (lf 1695939) (lf 1695939))))) (node (node (node (node (lf 548883) (lf 6241787981) (lf 3293521) (lf 548883)) (node (lf 5838659591) (lf 68725987057741) (lf 131953475846196) (lf 5838659591)) (node (lf 3288703013) (lf 68726792429613) (lf 3288703013) (lf 3288703013)) (node (lf 499765) (lf 140754468700348) (lf 499765) (lf 499765))) (node (node (lf 11074183301) (lf 1712209) (lf 3219847) (lf 11074183301)) (node (lf 15100813457) (lf 69825498701911) (lf 1925315) (lf 15100813457)) (node (lf 3288719401) (lf 110621361578709332567638062) (lf 3288719401) (lf 3288719401)) (node (lf 1564859) (lf 3187075) (lf 1564859) (lf 1564859))) (node (node (lf 2751537157) (lf 1744981) (lf 15033720928) (lf 2751537157)) (node (lf 88255274414894044026257412) (lf 1876069) (lf 15033172054) (lf 88255274414894044026257412)) (node (lf 1080961229026328744) (lf 9445818464106941382832) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6778691653) (lf 3227943) (lf 6778691653) (lf 6778691653))) (node (node (lf 172051) (lf 1835225) (lf 125355600674856) (lf 172051)) (node (lf 26391030841380) (lf 16108036264) (lf 15772450916) (lf 26391030841380)) (node (lf 103366241058964) (lf 8389566517) (lf 103366241058964) (lf 103366241058964)) (node (lf 5436399625) (lf 3309875) (lf 5436399625) (lf 5436399625)))) (node (node (node (lf 1335431) (lf 7315628109) (lf 3342691) (lf 1335431)) (node (lf 1543675913) (lf 6241820749) (lf 14228676692) (lf 1543675913)) (node (lf 7315234853) (lf 139104396091621) (lf 7315234853) (lf 7315234853)) (node (lf 1024061) (lf 69827243663423) (lf 1024061) (lf 1024061))) (node (node (lf 2617434119) (lf 7583965261) (lf 9664380944) (lf 2617434119)) (node (lf 811043) (lf 12913288357932669026382) (lf 16913031292) (lf 811043)) (node (lf 26941055115281) (lf 62129856946225) (lf 26941055115281) (lf 26941055115281)) (node (lf 507964) (lf 3260675) (lf 507964) (lf 507964))) (node (node (lf 11745239183) (lf 522468140014665748) (lf 1335403) (lf 11745239183)) (node (lf 125906229436549) (lf 522476937181429796) (lf 1925206) (lf 125906229436549)) (node (lf 11289668610479358230546) (lf 1007699) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 55531042021381) (lf 3162411) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 434197) (lf 6376087635) (lf 131952670539816) (lf 434197)) (node (lf 97318121824421) (lf 876643) (lf 1925222) (lf 97318121824421)) (node (lf 4228358203) (lf 8523849851) (lf 4228358203) (lf 4228358203)) (node (lf 5369282568) (lf 3178821) (lf 5369282568) (lf 5369282568)))) (node (node (node (lf 873787397950718084) (lf 6376005711) (lf 3342701) (lf 873787397950718084)) (node (lf 163848) (lf 139103053766869) (lf 15033983072) (lf 163848)) (node (lf 3288719399) (lf 69826572574823) (lf 3288719399) (lf 3288719399)) (node (lf 139100906021045) (lf 69827176546366) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1122313) (lf 132506252353743) (lf 9664708624) (lf 1122313)) (node (lf 29140078370853) (lf 53332690051153) (lf 123159530176596) (lf 29140078370853)) (node (lf 7583703081) (lf 62129655382064) (lf 7583703081) (lf 7583703081)) (node (lf 565315) (lf 3244301) (lf 565315) (lf 565315))) (node (node (lf 7674638256168252850312) (lf 52232641470535) (lf 16912769148) (lf 7674638256168252850312)) (node (lf 56627600613383) (lf 129757741613220) (lf 125359358771296) (lf 56627600613383)) (node (lf 522450545680990244) (lf 679987) (lf 522450545680990244) (lf 522450545680990244)) (node (lf 5839118407) (lf 3309867) (lf 5839118407) (lf 5839118407))) (node (node (lf 5704687637) (lf 68725987057755) (lf 13087703092) (lf 5704687637)) (node (lf 8560118009301034123400) (lf 1941613) (lf 16107044971) (lf 8560118009301034123400)) (node (lf 12685107355) (lf 8523833403) (lf 12685107355) (lf 12685107355)) (node (lf 1679555) (lf 3162443) (lf 1679555) (lf 1679555)))) (node (node (node (lf 2483200005) (lf 5302181903) (lf 3309935) (lf 2483200005)) (node (lf 6241624085) (lf 1826911) (lf 1597542) (lf 6241624085)) (node (lf 7449468967) (lf 69826572574767) (lf 7449468967) (lf 7449468967)) (node (lf 1564735) (lf 17249042672) (lf 1564735) (lf 1564735))) (node (node (lf 2751537159) (lf 6107603027) (lf 1335363) (lf 2751537159)) (node (lf 55528088969221) (lf 9445746397716005191840) (lf 15772319828) (lf 55528088969221)) (node (lf 132503030849705) (lf 9445818464107210014928) (lf 132503030849705) (lf 132503030849705)) (node (lf 1614019) (lf 3227941) (lf 1614019) (lf 1614019))) (node (node (lf 5570224147) (lf 51682885648406) (lf 13087604776) (lf 5570224147)) (node (lf 11342766215) (lf 56631426072614) (lf 138553498501216) (lf 11342766215)) (node (lf 103915996881045) (lf 958549) (lf 103915996881045) (lf 103915996881045)) (node (lf 6912794631) (lf 3244337) (lf 6912794631) (lf 6912794631))) (node (node (lf 117110136283269) (lf 8389369947) (lf 125356405981236) (lf 117110136283269)) (node (lf 1925293) (lf 68727060930637) (lf 1032299) (lf 1925293)) (node (lf 8389107771) (lf 563017031415988284) (lf 8389107771) (lf 8389107771)) (node (lf 1794243) (lf 3342667) (lf 1794243) (lf 1794243))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315529805) (lf 3211615) (lf 9518817198302440767492)) (node (lf 1252047976952643590) (lf 6510321741) (lf 138550545711156) (lf 1252047976952643590)) (node (lf 4094042157) (lf 110016382146554406048989228) (lf 4094042157) (lf 4094042157)) (node (lf 8389107765) (lf 139104060407996) (lf 8389107765) (lf 8389107765))) (node (node (lf 1543577607) (lf 6510223439) (lf 92368640737296) (lf 1543577607)) (node (lf 303139) (lf 69825498701903) (lf 16107044931) (lf 303139)) (node (lf 62125695688745) (lf 132507191861423) (lf 62125695688745) (lf 62125695688745)) (node (lf 1564847) (lf 3195139) (lf 1564847) (lf 1564847))) (node (node (lf 139273) (lf 522468140014780484) (lf 15302156388) (lf 139273)) (node (lf 99517413531813) (lf 522476937181675588) (lf 15301640278) (lf 99517413531813)) (node (lf 1080961229026328720) (lf 958547) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704818693) (lf 3260711) (lf 5704818693) (lf 5704818693))) (node (node (lf 3556941843) (lf 6376104027) (lf 11275124776) (lf 3556941843)) (node (lf 22542538801160) (lf 1925227) (lf 138553766936676) (lf 22542538801160)) (node (lf 12819308711) (lf 7852564565) (lf 12819308711) (lf 12819308711)) (node (lf 5369282628) (lf 3211583) (lf 5369282628) (lf 5369282628)))) (node (node (node (lf 1597575) (lf 3984911095072614285324) (lf 3178861) (lf 1597575)) (node (lf 180244) (lf 8389369941) (lf 704579) (lf 180244)) (node (lf 7315365933) (lf 139104396091597) (lf 7315365933) (lf 7315365933)) (node (lf 68723570810925) (lf 69827243532351) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 4764917767) (lf 62128917192781) (lf 125353990062096) (lf 4764917767)) (node (lf 1351843) (lf 15101321435) (lf 1032259) (lf 1351843)) (node (lf 3288702993) (lf 62129789829200) (lf 3288702993) (lf 3288702993)) (node (lf 507952) (lf 3293443) (lf 507952) (lf 507952))) (node (node (lf 1187857) (lf 118761551593620) (lf 1925283) (lf 1187857)) (node (lf 8412490009117514285188) (lf 129757943210148) (lf 16107044950) (lf 8412490009117514285188)) (node (lf 1482805) (lf 1007667) (lf 1482805) (lf 1482805)) (node (lf 97926681115943859833552900) (lf 3195179) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 696341) (lf 122060556427418) (lf 138549740404776) (lf 696341)) (node (lf 128104984289447) (lf 1007723) (lf 16107044966) (lf 128104984289447)) (node (lf 4094124083) (lf 8389615707) (lf 4094124083) (lf 4094124083)) (node (lf 5369266184) (lf 3227973) (lf 5369266184) (lf 5369266184)))) (node (node (node (lf 1409359877) (lf 7449747535) (lf 3211631) (lf 1409359877)) (node (lf 1270064576834265106) (lf 139103322218709) (lf 15301640259) (lf 1270064576834265106)) (node (lf 4228259887) (lf 62129856897103) (lf 4228259887) (lf 4228259887)) (node (lf 139100905971885) (lf 69827176415294) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1140924423) (lf 132506252353741) (lf 11275624488) (lf 1140924423)) (node (lf 55528357437477) (lf 6510329948) (lf 125358553464916) (lf 55528357437477)) (node (lf 7583703057) (lf 141303419347177) (lf 7583703057) (lf 7583703057)) (node (lf 581699) (lf 3277079) (lf 581699) (lf 581699))) (node (node (lf 7674638256168252833928) (lf 47834326425623) (lf 1335422) (lf 7674638256168252833928)) (node (lf 10846892702916925472774) (lf 61029808136231) (lf 15033221216) (lf 10846892702916925472774)) (node (lf 522450545680990228) (lf 549502932790951986) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 6912860231) (lf 3326251) (lf 6912860231) (lf 6912860231))) (node (node (lf 5704425477) (lf 6510321755) (lf 116560312827956) (lf 5704425477)) (node (lf 483373) (lf 68727060930661) (lf 16108052592) (lf 483373)) (node (lf 1548349) (lf 2072701) (lf 1548349) (lf 1548349)) (node (lf 1794253) (lf 3195211) (lf 1794253) (lf 1794253)))) (node (node (node (lf 4630683653) (lf 7449862223) (lf 3342703) (lf 4630683653)) (node (lf 32987093827596) (lf 53332690034775) (lf 876611) (lf 32987093827596)) (node (lf 7449600047) (lf 69826438291535) (lf 7449600047) (lf 7449600047)) (node (lf 8523341883) (lf 17249042656) (lf 8523341883) (lf 8523341883))) (node (node (lf 1140924421) (lf 5704933395) (lf 14228414548) (lf 1140924421)) (node (lf 55528894341157) (lf 9445746397716005126304) (lf 131955623329876) (lf 55528894341157)) (node (lf 132503030849681) (lf 9445818464107210014896) (lf 132503030849681) (lf 132503030849681)) (node (lf 1613893) (lf 3309861) (lf 1613893) (lf 1613893))) (node (node (lf 3025491222364862709779) (lf 47834259308566) (lf 116559507521576) (lf 3025491222364862709779)) (node (lf 783718705347707014) (lf 60480052314150) (lf 15033417824) (lf 783718705347707014)) (node (lf 103366442524836) (lf 958517) (lf 103366442524836) (lf 103366442524836)) (node (lf 56630687948871) (lf 3195187) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 98966046916740) (lf 53332555767885) (lf 12080431156) (lf 98966046916740)) (node (lf 1925295) (lf 68727060930605) (lf 1925246) (lf 1925295)) (node (lf 68723570860085) (lf 563013732344234044) (lf 68723570860085) (lf 68723570860085)) (node (lf 1053962173398220994) (lf 3178833) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 1335429) (lf 6241755205) (lf 3277151) (lf 1335429)) (node (lf 1237139) (lf 8389402717) (lf 12080627764) (lf 1237139)) (node (lf 7315267629) (lf 110016824881924623630434348) (lf 7315267629) (lf 7315267629)) (node (lf 499757) (lf 1153060608667254972) (lf 499757) (lf 499757))) (node (node (lf 2617319431) (lf 7583965263) (lf 98965710602256) (lf 2617319431)) (node (lf 319523) (lf 69825364451415) (lf 16107724912) (lf 319523)) (node (lf 7583703087) (lf 1974385) (lf 7583703087) (lf 7583703087)) (node (lf 4228358193) (lf 3227907) (lf 4228358193) (lf 4228358193))) (node (node (lf 335881) (lf 522468140014780436) (lf 835619) (lf 335881)) (node (lf 99517145063557) (lf 522476937181675556) (lf 835670) (lf 99517145063557)) (node (lf 3959857203) (lf 958515) (lf 3959857203) (lf 3959857203)) (node (lf 6778560517) (lf 3309863) (lf 6778560517) (lf 6778560517))) (node (node (lf 5704425491) (lf 6241869907) (lf 11275165736) (lf 5704425491)) (node (lf 26391030841352) (lf 893035) (lf 15301853284) (lf 26391030841352)) (node (lf 104465954029718) (lf 7852564533) (lf 104465954029718) (lf 104465954029718)) (node (lf 43985163288584) (lf 3277119) (lf 43985163288584) (lf 43985163288584)))) (node (node (node (lf 1335443) (lf 1695823) (lf 3195245) (lf 1335443)) (node (lf 1476558856) (lf 8389369933) (lf 1597526) (lf 1476558856)) (node (lf 11611185293) (lf 139104396091565) (lf 11611185293) (lf 11611185293)) (node (lf 8389107765) (lf 69826438225983) (lf 8389107765) (lf 8389107765))) (node (node (lf 4765048839) (lf 7584096337) (lf 9664512016) (lf 4765048839)) (node (lf 1368227) (lf 15101321423) (lf 1597566) (lf 1368227)) (node (lf 7583703085) (lf 62129789829168) (lf 7583703085) (lf 7583703085)) (node (lf 491568) (lf 3326211) (lf 491568) (lf 491568))) (node (node (lf 44533509398537) (lf 120960574849172) (lf 16107044899) (lf 44533509398537)) (node (lf 1368103) (lf 1062977070777794724) (lf 16912449622) (lf 1368103)) (node (lf 29140480991253) (lf 811091) (lf 29140480991253) (lf 29140480991253)) (node (lf 125908377247941) (lf 3244331) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 3556941829) (lf 1810525) (lf 11275321384) (lf 3556941829)) (node (lf 128105521225897) (lf 1941739) (lf 16912449638) (lf 128105521225897)) (node (lf 4228341811) (lf 8389615675) (lf 4228341811) (lf 4228341811)) (node (lf 647235) (lf 3293509) (lf 647235) (lf 647235)))) (node (node (node (lf 2483101701) (lf 6375989319) (lf 3244399) (lf 2483101701)) (node (lf 12550627475) (lf 139103322218701) (lf 15302418532) (lf 12550627475)) (node (lf 7449485359) (lf 62129856897071) (lf 7449485359) (lf 7449485359)) (node (lf 103916332548268) (lf 69826371108926) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 2751537159) (lf 132506252353681) (lf 12080930868) (lf 2751537159)) (node (lf 29139809902597) (lf 6510329936) (lf 14227914836) (lf 29139809902597)) (node (lf 91882494582086001678942224) (lf 141303419347121) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 680003) (lf 3293467) (lf 680003) (lf 680003))) (node (node (lf 1543675923) (lf 52232641372183) (lf 98967321215016) (lf 1543675923)) (node (lf 10847144907794593103878) (lf 60480052543558) (lf 15033262176) (lf 10847144907794593103878)) (node (lf 522446697188851732) (lf 1024117) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 6912925767) (lf 3178801) (lf 6912925767) (lf 6912925767))) (node (node (lf 5704687637) (lf 68725718605909) (lf 12080300084) (lf 5704687637)) (node (lf 10994736881380318609442) (lf 62129722662989) (lf 16912449643) (lf 10994736881380318609442)) (node (lf 4094124085) (lf 563017031416119388) (lf 4094124085) (lf 4094124085)) (node (lf 1925325) (lf 3244363) (lf 1925325) (lf 1925325)))) (node (node (node (lf 4630814725) (lf 7449731087) (lf 3252619) (lf 4630814725)) (node (lf 50581561622548) (lf 69825498701915) (lf 1925187) (lf 50581561622548)) (node (lf 8781505959783715618958) (lf 69826438291503) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8523341871) (lf 17248944352) (lf 8523341871) (lf 8523341871))) (node (node (lf 2751537157) (lf 6107619411) (lf 704547) (lf 2751537157)) (node (lf 55528894275589) (lf 6913040483) (lf 138552693194836) (lf 55528894275589)) (node (lf 132503030800529) (lf 8892402629997261095088) (lf 132503030800529) (lf 132503030800529)) (node (lf 5704884293) (lf 3326245) (lf 5704884293) (lf 5704884293))) (node (node (lf 84672462880915) (lf 51682885550102) (lf 11274993704) (lf 84672462880915)) (node (lf 1384489) (lf 132506789388457) (lf 15301656676) (lf 1384489)) (node (lf 103366442524820) (lf 8389566565) (lf 103366442524820) (lf 103366442524820)) (node (lf 56630687883271) (lf 3227955) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1237015) (lf 68725987057749) (lf 12080472116) (lf 1237015)) (node (lf 1532067) (lf 62129722466349) (lf 16107159664) (lf 1532067)) (node (lf 8389107771) (lf 140754468831452) (lf 8389107771) (lf 8389107771)) (node (lf 1679437) (lf 3211601) (lf 1679437) (lf 1679437))))))
set_option maxRecDepth 65536 in
private def p2739389 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe52281c1d704b1 0x8e412d450586d6 0x14261a583948a0f 0xe4a285c1d704bd) (w 0xd4c12d450d8626 0x144611c82468a1f 0x552289c36b06f5 0xd4c1a2818300d6)) (q (w 0xf1620c83c48a2b 0xfd228bc2bf05ad 0xd3c16445198846 0x14761b583908a37) (w 0x96428fc34b0721 0x92e1ad824a8a43 0x542291c36b0725 0xfe20a8c159068e))) (q (q (w 0x3dc0f883d30812 0xd1e03c815e82b3 0x86e10d821f0a41 0x87e07b83b107a9) (w 0xb221eac2390491 0x3640b3452186a2 0x149e17983868a4b 0xe521eac35b07a9)) (q (w 0xc2c19d452986e2 0xf4e1e980f68677 0xafc295c31305ad 0x14be09081ae8a5b) (w 0x54a09ac135035d 0x146420a4531831e 0x107c1d3451983e2 0x14d600283cf0a67)))) (q (q (q (w 0x64e0c981950201 0x7c4002853307ed 0x14de1a482c68a67 0xeba29cc2a304b1) (w 0x8e412c43af8762 0x14ee1b583768763 0x1229ec2fd06f1 0xd0a1d3c3a9074e)) (q (w 0x11c0f443a98446 0x150610f841c8a7f 0x6b22a1c20906ed 0x8bc0f545458242) (w 0x14d407b4547808e 0xf3e1e780f68a6b 0x7c22a4c3490589 0xd2c1bd43f787ee))) (q (q (w 0xe8c1d080048a97 0xe8e15183b08743 0xec603f80610119 0x474190819d0a81) (w 0x24a2a0c391072a 0x1bc049454d8082 0x117c151846e8a9f 0x154e0c581ae8aa3)) (q (w 0x15560ab8351058d 0xb5a2abc04701cd 0x14a2acc25d069e 0xc4c1c840538096) (w 0x70c28d82488ab7 0x6f4169451b86ca 0x157e15f82d88abb 0x158618e831f02b1))))) (q (q (q (q (w 0xde22b1c34f05b5 0x12c08f456585ea 0x47e0eb82da8097 0xd5c2894567857e) (w 0x15ae0de82c88ad3 0x158e0eb856304b1 0xa3411c8357048d 0xd5c1ad84be8adb)) (q (w 0x15c618583808adf 0x14722b9c1d704b9 0xebc00245758626 0x32e0658160875f) (w 0x15de067819b02cd 0x144a2bcc313065d 0xafc16d457b8316 0x15fe0c584ee8afb))) (q (q (w 0x2b4010810f0199 0x3360dd81d08043 0xc2206ec0af01b9 0xb9c183410f85ce) (w 0xc16173830483a3 0x35a06ac0a701a9 0x2a40a540d7814e 0x52e0d981cc8153)) (q (w 0xc820e6c2e90645 0xbac160430785d2 0x30605280c08583 0x86a061c0a50185) (w 0xba42b0421b8552 0xc861d680048613 0x12191c3a50009 0xf2c07b40058756)))) (q (q (q (w 0xeae1e680f6874b 0x2a207bc3d101ed 0xf8405443ad87be 0xf361ee80a88797) (w 0x7c2054c3e30151 0xfd40f843d187e6 0xf7e1fc81f087bb 0xb020f8c3fb03e1)) (q (w 0x10841d242c18816 0xf4621083d0874b 0xc8a1f0c423081d 0x108c1d543238846) (w 0xf3621183cc8757 0xeea1eec42307b9 0x107c1e143bb883e 0xf8e20f83ec8787))) (q (q (w 0x121d6c41f0759 0x106407b40058832 0xede20483b681ef 0x100a1f6c40907dd) (w 0x102419043ef8812 0xf7e20483de8643 0xf221dfc3e9077d 0x128c00943c987d2)) (q (w 0x7e60fc801287d3 0x4a0ddc1bb0025 0x6c400943f38942 0x7ce0f980128363) (w 0x4a0fdc1fb0025 0x125c00943f588b6 0xfee245801287f3 0x4a201c4ab0025)))))) (q (q (q (q (q (w 0x129c0094409895e 0x103e24780128817 0x4a20cc49b0025 0x11cc009441f8926) (w 0x4600881fc8027 0x7f2004c00903f9 0x11341f4400d801a 0xfa622583f283fb)) (q (w 0xb020d8c43b0361 0x10d41fa42c18156 0xfd622283f887e7 0x100a1fcc43d07f5) (w 0x115420443fb88a6 0x1026228840a8807 0x1062205c441081d 0x110c20f440f8892))) (q (q (w 0x4e21b80128833 0x155220fc35102ad 0x14840a944218172 0x51c29a44238172) (w 0x55405b843d8292 0xd9c211444d82a2 0x116e0c181ae8847 0x562239c35f0ac9)) (q (w 0xb2417381070412 0x75c23e448b858e 0x9040ec83a6891f 0x582249c25b04be) (w 0xd642724497818e 0xd7423d449b86ae 0xd9c0a944a186b2 0x6f412744a38172)))) (q (q (q (w 0x8e011815c894f 0x8f611e823b0a65 0x14d2255c06d0125 0x24a257c0d101a6) (w 0xa7c2944535808e 0x155603480928a53 0x1600283b50109 0xcba042c133035d)) (q (w 0x38a1dac2e705d2 0x12052c0a7014a 0x1b404645618056 0x160614f82b48acb) (w 0x9d42c0458384e2 0x18c03485608b03 0x1586049809101ce 0x6ba2c2c0a5008e))) (q (q (w 0x6d42a34587830e 0x11c07445478b0a 0x162603183208b0b 0x13f4004800d0805) (w 0x151e09985468b17 0x13da2c6c0470121 0x163e17382ed06f2 0xdda2c8c36b08e5)) (q (w 0xbb41bb4593850e 0x5fc1b7837a8b2b 0x45408b839282ff 0x6dc0d982448b2f) (w 0xf4420681d08b33 0x166e1738107040a 0xb2a1ebc3a507ad 0xf441fe42cb803a))))) (q (q (q (q (w 0x74608381d087a3 0x14fa025c1a50095 0xb1a1fec1b50366 0xeb41e7459d85d6) (w 0x16522cfc16f075b 0x113c0ac459585ce 0xe4c1888341094a 0x4840d3817b073a)) (q (w 0x4141b5859706ea 0xa7c1bb82f30602 0x151c158836b0ad2 0x84c11183590b2a) (w 0x4141be444f8572 0x8042a483768b43 0xb416d45498602 0x45c089855e8b47))) (q (q (w 0xfc03880928b4b 0x16a615f82c68b4f 0x72411e45ab86b2 0x7262cc82470496) (w 0x8f610b821d05ad 0xf6a2ccc02b0b45 0xafc16243db874e 0xb2e05d82ca8b47)) (q (w 0x16b61fb8063074d 0xb9c0e8821f0825 0xbb4174839083a3 0x6741b983948b5f) (w 0x16ce10582c48b63 0x15522dac2bf0b31 0x11c0f545b7807e 0xadc10a83908b73)))) (q (q (q (w 0xb9c2ce45bb854a 0x16f60ce81aa8b3b 0x91a2dfc07907e9 0x168202dc06700b6) (w 0xfc07445a1820e 0x18429a45c18176 0x171603d83fa8b87 0x11c05283fd0ac1)) (q (w 0x15861b98392814b 0x171e1ef84110609 0x122e4c41d060d 0x169c0e181e9005a) (w 0x11c048809300ae 0xebc2c081f08b97 0xa7c2cd45cd80ae 0xafc2a082b3089e))) (q (q (w 0xb2c16481290692 0x8a42e680bb0b82 0x7a40f6802d0422 0x12c412881bd09a2) (w 0x24404980610b96 0x151c1588263008e 0xd64264848d087e 0x5ec2de4251898a)) (q (w 0x48c09483d28567 0x113e0cf81ac8597 0x6742b085b5060d 0x15c03483a70836) (w 0x24c1fb83df02b2 0x48c02382290122 0x1324246843f0252 0xad414f82b90426))))))) (q (q (q (q (q (q (w 0x94426880a504de 0x102a052c4c50a8e 0x132c0088009001a 0xf9e1f381a084a3) (w 0x9122a3c5b102b1 0x71c0f4423b8476 0x16f610982b48b37 0xf7a2e0c2870569)) (q (w 0xfda2e5c2a5053e 0x162a14fc2a5053e 0x5722c5c4fd0022 0x6240d745cd815a) (w 0x8e011815e8b9f 0x2422e8c16908c5 0x16940d645d38072 0x70418082c48b4b))) (q (q (w 0x8f415b45d586be 0x16f62de82b8847b 0xb5a1ebc3d7026d 0x8f42ebc2150422) (w 0x176620a81cc847b 0x92a096c12d035d 0xde20e5c1cb00e2 0x1fc0b345db830a)) (q (w 0x177e1cc837e8bbb 0xb3a2f0c30b06fd 0x8bc15b45e385e6 0x179618c8390845f) (w 0x124c0408083075d 0x8822f3c3f703e2 0xc640e9821b8436 0x6242d081ae8443)))) (q (q (q (w 0x79c02284288633 0x6cc0da8223046e 0x10a61b5835483cf 0xf522d0c06b0119) (w 0x60c0aa45e980ee 0xe6411b82bc8bd7 0x17be0c581aa8bdb 0x17c60db81b504b9)) (q (w 0x17aa2bdc3570af5 0x6d40f445eb80ee 0xff422c45f38366 0x17de18582cc8beb) (w 0x148a2fcc0450121 0x6dc21445fb8626 0x62429e44298372 0x17d616f85f48a7b))) (q (q (w 0xf5e24e843907ad 0x14aa2fec1830355 0x1232295c1b9036a 0x6dc0da838f04b2) (w 0x180608d81cc8bff 0xb5a301c3c301ad 0xf5a302c1b9036a 0x6b40d581470302)) (q (w 0xc7c2ff804506aa 0x18140f4852b0712 0x6dc0da84ad0932 0xff41ae81b90366) (w 0xfbe1f783c68c0b 0x6d40db860504b1 0xe242564605891a 0x6ac0b683ac8713))))) (q (q (q (q (w 0xc24e84390b3e 0x6b42ff81a082db 0xf141f280d50252 0x5b407a83cb079a) (w 0xd5408d80030002 0x6d416b82db0712 0x6d412c81b9036e 0x3d6302848d036e)) (q (w 0x79c1cc85f50675 0xa8c2958491094a 0x96416b8311095a 0xd5c1ac84a9092a) (w 0x6e40db81b501ea 0x57a07ac499091a 0x3240b0416d82d2 0x441fc41a182d2))) (q (q (w 0x2625d800d0012 0x36105826503e1 0xb5c16d811b01a9 0x17e03c805e8023) (w 0x47a0f3c43d02a9 0x125a053c0ab014e 0x29c21f40ab80f6 0x6940b340a7888e)) (q (w 0x93a19dc0d9023f 0x1b42b643898ad6 0xf2e1ad8510875b 0xde21e6c51f04b5) (w 0x8240f243e58316 0x10f60ba85268873 0xd52029c13900a5 0xa8c15a413986e2)))) (q (q (q (w 0x8441a58538887f 0x6e416044478b76 0x36173800c8583 0x108224bc3450a95) (w 0xd7c2a4442186ce 0x88615482208a23 0x1442214c3570851 0x89c11045118406)) (q (w 0x9c413e81f08443 0x29c034858884e3 0x149e1ae81548a3f 0x3920abc0bf02ad) (w 0xea22a4c0d3006e 0x20412e43a98622 0xaea2b5c1d70482 0xf5c1ed426184c2))) (q (q (w 0xb5a15dc0a7026e 0xf6e15f83d783ae 0xe1e1878195070d 0x96a2b6c02701a9) (w 0x77429945898102 0x29c28382590102 0xf7420282aa8a67 0x70417b82c4880b)) (q (w 0x30a1a2c34f068a 0x14dc23945bb8206 0xd2c2f2453785ea 0xdc415383908bcb) (w 0xa9c15481588beb 0x80c15a45ff814e 0x29c2a04605856e 0xc2605383088a83)))))) (q (q (q (q (q (w 0x12ba226c0a70899 0x29c24544af814e 0xe8605383a08917 0xeba191c0a70645) (w 0x29c1d343af814e 0xc860538320874f 0x87a1e9c0a707a5 0x29c1e7421f814e)) (q (w 0xe9605383a4879f 0x3da1d5c0a70755 0x29c24940f7814e 0x72605381c88927) (w 0x151a002c0a70009 0x29c0ac4547814e 0x167e053859e82b3 0x16b2165c0a70595))) (q (q (w 0x29c0e845ad814e 0x179e05385e683a3 0xf4a053c0a703cd 0xf1c06a41e78642) (w 0x181e02b85990642 0x76418383a7082d 0x182628185390432 0x182e1e783c301a9)) (q (w 0x962306c3af03e1 0x29a307c2a903a6 0x54404180170206 0x18461ae808d0126) (w 0x54a07bc0f707cd 0x5720a9c35d017a 0xa741fb43e782d2 0x45c18346138542)))) (q (q (q (w 0x17ae1b485ea822f 0x2aa30ac1bf0c19 0x1cc1e540ab82d2 0x186613f82468c2f) (w 0x15721c0c2ef0701 0xbbc07481ed0162 0x186e17e81588abb 0x13e22aec0470ab9)) (q (w 0x6bc0ba818b0702 0xa2c1fb43818242 0xdfa30ec3a704f2 0x6040a9437f85de) (w 0xf5a30fc60b02a7 0x1886189850d0692 0x13ac218813f09ea 0xc4c0eb8558827f))) (q (q (w 0xec40b3462389d6 0x60c240816902be 0x15140cd852f02ea 0x8c415f85d68763) (w 0xe9c167840109c6 0x2c400f81bd0402 0x39c07481e901a6 0xbbc023856b0b72)) (q (w 0x13ac0eb8121093e 0x9bc2bd401f8996 0x50c193801e859f 0x3f407d8141009a) (w 0x17ba00fc3b108d2 0x6240ac44018336 0x2de05b80e88a5f 0x24c074801b0bcd))))) (q (q (q (q (w 0xe4418e80470c0a 0xa8c281834b047e 0x127c172801f0996 0xec423484eb0242) (w 0xeec1e7401f89fa 0x7c19c83808763 0xe060cd85dc8673 0x134077813f0c46)) (q (w 0xce427a81450286 0x13f400f80fd01f6 0x3ac166401f8996 0x13600f82ef01da) (w 0x2c40b2815d0901 0xc405081750306 0x37405181a901c6 0xe3c26c84690282))) (q (q (w 0x14e4026807f0536 0x138c1a7857304b2 0x75c2b382db05ba 0x33c09080fd01f6) (w 0x132c27584fd003e 0xc61b58378803f 0xf1a026c2a3045d 0x37600880a18642)) (q (w 0x3ae17c82f702b1 0xe42076c04503d5 0xe72077c2a5063a 0x132a07dc3750562) (w 0x13ac07ec1eb03ae 0x88c11b8431008a 0x7c17782f1067e 0x10401c80dc827f)))) (q (q (q (w 0x132c0eb856b03d6 0x50615f80df093e 0x78c11883ef0021 0x175c2ea80450072) (w 0x71c3034143857e 0x159c1ed81e9063e 0x24404984cb03ae 0x138c15f849f0286)) (q (w 0x51613b823a8287 0x13ac27181430281 0x13f406f813f05be 0x79a09fc4f509b2) (w 0xbc0cf801b00ae 0xacc04880930312 0x6bc2ab81ad01d2 0x8dc2dc84310262))) (q (q (w 0x11c24f82e50446 0x5961d2840c8287 0x82c08383050b2e 0xb942b48379035e) (w 0x79e1ab82b306d6 0x7429182d503d1 0x39407484af034e 0x62424081630162)) (q (w 0x1840f38175030a 0xacc048809300ae 0x11a4023849f05ca 0x50c19f82e10586) (w 0x7c26c84fd08d2 0x69e17782f109ea 0x79e05a812901d1 0x13aa117c3d10461)))))))) (q (q (q (q (q (q (q (w 0x3ee07d813f034e 0xafc2da82570021 0x34c0ef857c827f 0xd040a184fc834f) (w 0x50e00f82ef05e2 0x9cc141821707ed 0x50c26c82b9056e 0xb402b801d074e)) (q (w 0x11c0f680910126 0x88c24f82e50b72 0x7c17782f10682 0x13ac11181408287) (w 0x50c23482df09c6 0xbc400f833d0682 0x3ee07d84f505de 0x7a413784a70975))) (q (q (w 0x5060eb843f0746 0xae20a1c0470955 0x8ee11481ed040e 0x18427e81410995) (w 0x136423480470126 0x13d407d84f90732 0x264028414189d6 0x11c09881af0126)) (q (w 0x88c23482370862 0xbbc17881410682 0xdfa028c4f5003e 0x14426c82b904de) (w 0xbc40a083410446 0x13e427a801f05de 0x6c164405181f6 0x16d402b83a7038e)))) (q (q (q (w 0xd6424f80910126 0xa8c2654141857e 0x7042d982b884e7 0x140c26542838452) (w 0x42152c2b504ce 0xf1c0a0803903c6 0xadc15283df07ee 0xafc11e828304e6)) (q (w 0x50624f82e506b2 0xcfc1118273056d 0xbbc17884e305be 0xc8c1ec423d803e) (w 0xa0e09b80410072 0x37c11e814109d5 0x13e41cc84d909fa 0x11407e423d89ea))) (q (q (w 0x3f611182370862 0x3f426c814109f9 0xd0416f84eb09c6 0x14406f823d067a) (w 0xbbc17884f501f6 0x6742b0401f803e 0x8442f2825880a3 0x9402d800481f7)) (q (w 0x1b42b280930796 0xa5425d835b0b4e 0x127c177838504de 0x4cc26c81af02ea) (w 0x13e202dc01f08d2 0x11a4099805b0aa6 0x1574271405b803e 0x3f600f82f50652))))) (q (q (q (q (w 0xfe049803f0641 0x39a0a0c04703d9 0xe7c1bf423d8232 0x7c19382b504de) (w 0x16c13984f90562 0xe4419580fc854b 0x164c139836b003e 0x16c152835706d6)) (q (w 0xeba02dc4fd08d2 0x13aa07ec0810106 0x9ce00f83710ab6 0xcc4152c31309d5) (w 0x8ac0ac42f1803e 0x6bc17880fb030e 0x7c24f82e504e6 0x3ee27e819d033e))) (q (q (w 0x13f400f82a5072d 0xb6207dc4cb01f6 0xf341a480830c16 0x16c427583130ab6) (w 0x16c06f801f05ca 0x7c097812709fa 0xeba07dc0fb0996 0x24c04080830032)) (q (w 0xaa415381f1011a 0x81c07d849f05ca 0xf541e5806d09fa 0x82c196427380da) (w 0x6bc09785ff0406 0xb941c7819f033a 0xa9607d801f093e 0xe140ba84fd0356)))) (q (q (q (w 0x9cc25d829505de 0x174a178c4d909f2 0x1941d383298106 0x127c172861100de) (w 0xa54177838502ea 0x684066824e8657 0x25219cc0ab052a 0x18404f808d00b2)) (q (w 0xedc19584810672 0x6bc09783d3079e 0xb940fb819f033a 0x13f4153805b003e) (w 0xbbc1c2817501f6 0x7040f24059852a 0xbc402c81aa812b 0x12ec14a838502ea))) (q (q (w 0x136427c82ef04e6 0xa8c27e40598996 0xae204fc0fb0996 0x27c02c40fb84fa) (w 0x27e14282b880b3 0x9cc26541f7845a 0x138c0588536845b 0x5b40d0816102ea)) (q (w 0x1641ab805b02d2 0x66c0d5401f803e 0x1fc0c580db02ce 0x18403c808d03fa) (w 0x16c0b4801f0156 0x8b424084bb00b2 0xddc101832c803f 0xa942b4405b85f6)))))) (q (q (q (q (q (w 0x6140d584fd00b2 0x7e00f80590996 0x1660cf819d07a5 0xb620fec5090a05) (w 0x972116c119023a 0x9ce07e83af03be 0x9f60f882a70b61 0x1472134c26906a9)) (q (w 0x86615482590432 0x35a142c30306f1 0x44e07280e90226 0xa8404680fd04e1) (w 0xa9611c835b048e 0xde2172c02f01c9 0x16ec07342ef86de 0x78404742f181ca))) (q (q (w 0x6404941e184ba 0xd6c11c8249054a 0x8e40f08248854b 0x2a619080a883c3) (w 0x6d407e81d303e1 0x60405e81508657 0xcae13c832a865b 0x18320c4c1890509)) (q (w 0xed2142c1c503a6 0x180c1e743398266 0x1d603a861c867b 0x6e00a801b01d1) (w 0x2ce059818102a1 0xcfe1b9816b0729 0x7aa1b9c1290b0d 0x7641424377804a)))) (q (q (q (w 0xa417241bf837e 0xac01280e4850b 0x7a2072c28504ba 0x3a2142c1d90076) (w 0x12404e42e58216 0x27609983328093 0x64a080c01f0201 0x42c061401f803e)) (q (w 0xcce04481668327 0x421bfc06d0795 0xa412e40118b32 0x19c07e8091075e) (w 0x8040f843978472 0x5dc0c083d2873b 0xe8e04383f482ef 0xe5a1dac111003d))) (q (q (w 0x1b40f0439780e2 0xede132840483c3 0x242152c3970549 0xedc1bf4035806a) (w 0xede06483e6872f 0x4060d281a30201 0x68e15082a504e1 0x139c06a83b5076d)) (q (w 0x13c41e0813f05ba 0x20c04080190646 0x2340498217043a 0xa2c03683970492) (w 0x50c237835b0472 0x68c1d6850108aa 0x13c209fc37f095a 0x8742f5835105ae))))) (q (q (q (q (w 0x9241038397042e 0x68c09f848700e6 0x12b41bf835b0472 0x24c00c853280e7) (w 0x924123820704f2 0xd6c11c84f100da 0x1cc2838083095a 0x4fe0eb84f080e7)) (q (w 0x3c20a1c0db0665 0x71430a41a38066 0x21c044841884e3 0x7861ad81e084f3) (w 0x9c2145c103035d 0x20c03682490366 0xd6c11c81e10102 0x78603982a9054e))) (q (q (w 0x7a2138c31b0725 0xa960ec825d004a 0x7c1f380c50201 0x91402b80748637) (w 0x6d4283802d0492 0xd6c11c860f04b2 0xb0409c407580e6 0x70c0df80fd0152)) (q (w 0x75c03a8081038a 0x96401681b50b62 0x784283835b0472 0x149400f402d80e6) (w 0x1d62f4802c80e7 0x2a61c981170351 0x45e1cc82330579 0xcaa09cc5970351)))) (q (q (q (w 0x8e412c81c5040e 0x185c03a81e10a0e 0x80c0f2402d805a 0xba41eb84e880eb) (w 0x1782016c02d05d6 0xd8430c41bf8732 0x78617d861a8387 0x23a09cc19f0271)) (q (w 0x14b2047c0830072 0x6f42f1420383ae 0x7660ec860c8473 0x916144827702b1) (w 0x1620b2c1650609 0x5c0a842498642 0x54421e842084ef 0xaf613785e08513))) (q (q (w 0x39a160c0370121 0xd5c29d403b8076 0x74608381d081cf 0x176a0abc36702ad) (w 0xb9c0f0432b86c6 0x3ae17380ea83c3 0x722199c35706f5 0x16bc2a041c986ca)) (q (w 0x2be057801e86b7 0xcba1b2c0450125 0x49c10f437f821a 0x7c0af4397825e) (w 0xed60448402875b 0xa221e5c01f0705 0x20404642898172 0x54405f80a6879b))))))) (q (q (q (q (q (q (w 0x14e21b3c367065a 0x8940f185e7047e 0x48c22743d18082 0xfbe0c1836687ab) (w 0x162210c19f04e1 0x61c1e94431825e 0x10c40d7443d82f2 0x8ac10644318356)) (q (w 0x1482106c2f70382 0x55e05f8157038e 0x124c11f834507ed 0x6416442f784b6) (w 0xf7c1158094868b 0x55204ac257054e 0xa2c0a8444f828e 0x28c2f6428b8302))) (q (q (w 0x7ac0e081d888d3 0x22c2f841d983da 0x6dc12c44818be6 0x67c304449f836a) (w 0x179c11f85f50a52 0x15da255c2a3044a 0x8040f444bb80fe 0xb0604182c08997)) (q (w 0x16bc11d84ab056d 0x8ee03780650546 0x129a0b9c173032d 0x65e144842300c2) (w 0xe22144c21f0b91 0x1f412744a7869e 0x11c035809280fb 0x136604780a68957)))) (q (q (q (w 0xe0a0cbc295032d 0xa540cb84e382ea 0xf6c1d485b8832f 0x115c170847d091e) (w 0x65c27343a988f6 0x4fc29f44eb88de 0x170c14a824f037a 0x71c164413f88de)) (q (w 0x55c26c40bb8176 0x9b20abc151017a 0xe0c18782ad02e6 0x13c20b9c2950bbe) (w 0x9b61a0831107b6 0x5cc2c5830d0bbd 0x68c0494173852a 0x334127806102b6))) (q (q (w 0xe0c055816901b2 0x56e09d829503ea 0x162c186823504d9 0xf2c09d84e702b6) (w 0x1ac1b2415b852a 0xabc08b80a30866 0x124a08bc295090e 0xf7407e827304d6)) (q (w 0x73420a841d082e 0x15ac28b81c70382 0xd6415f81d7058a 0x139c27d84ad09e2) (w 0x4ec192834105e6 0x83c19383cb0222 0xa5408b84550466 0xb2c0728320822f))))) (q (q (q (q (w 0xd4c0a38149003a 0x1674251842302a2 0x187a05cc35d0172 0x27a09dc5b506a6) (w 0x10c0f341a38452 0x7d621e81ae8087 0xd642d480e10abd 0x7440a785aa81c3)) (q (w 0xfa0a7c1af06ce 0x7d201fc51f079a 0xb0401f41d18596 0x14fa01fc5b103a2) (w 0xc4c07041d183ae 0xd2c28140e18af2 0x173421b41f58ab6 0x160422383de841f))) (q (q (w 0x4a402c82b70c0a 0x8d615181af0356 0x111c1e885550bcd 0x9ae2c08605056e) (w 0x119c22c846f0aa2 0x24401b85ac84db 0x145a01bc0fd011a 0xada156c31503ba)) (q (w 0x16bc27d42af888e 0xc3619c84f2858b 0x89401bc03703e1 0xadc16282750b6e) (w 0x9d624f8605056a 0x13ec2db81a3006d 0xa8c150829d095a 0x151a01bc26d04ea)))) (q (q (q (w 0xabc0c383d50b02 0xaba0c3c2a3046a 0xa8c30242358546 0xe4408e830684db) (w 0xabe1d083ea84eb 0x75c1a7801104bd 0x9b40c343078a06 0x9b618985f4830f)) (q (w 0x8fc1e180ef07ed 0x16bc28183070696 0xba41ed84e8861f 0xf7408d85d88673) (w 0xfae19c83db0ace 0x184c15b81e304bd 0x5403183a70346 0xc3e302830e83c7))) (q (q (w 0x108e1a7825305ad 0x78a21bc5150a05 0x244046825f0052 0x2fc1a241e3893e) (w 0x127c18743458a9e 0xdc21b848701be 0xf4411d8092861f 0x13430282b7093e)) (q (w 0xc3c274847d09e2 0x5c20f80108477 0x234049825701fa 0x7c41e1806b061f) (w 0xd7414e82a10c26 0xd7418741f783ee 0x194139430f8792 0xaea032c30f00de)))))) (q (q (q (q (q (w 0x524041804f002e 0x24c145811502de 0x6ac0a88527011a 0x5e22d818300d6) (w 0x94c211860105b5 0x7c420a8065069e 0x5c04f404f87ba 0x37c27d84ad009e)) (q (w 0xa7415082a3006e 0x37c11d81f70476 0xbac1eb4017806e 0x12b4243801705d2) (w 0xa8c278823b0546 0x2bc0b340178476 0x5d40d5819b0a4a 0xedc1fa404f82d2))) (q (q (w 0xcdc2d580f301b6 0xcc1cf82f3066a 0x2c40498383070a 0x5b40ae806100f2) (w 0xac40b480ab009e 0x78c137807f00cb 0x5c01b82c5056a 0x16ac0588162813f)) (q (w 0xed2057c38505e6 0x4040a140f3810e 0x1e406281f903c7 0xa640b6815d0b16) (w 0x3cc032804f0526 0xa8c22a81690156 0x5e00b8037013e 0x5c162826b09e1)))) (q (q (q (w 0xdc15184f0806f 0x5e00b8499002e 0x149401bc1430745 0x5a41c383cb0202) (w 0x36c2df83ac809f 0x196055816901b2 0xee41d0849d0749 0x51c0a480830182)) (q (w 0x2341458151022a 0x1ac0d781ab02aa 0x24a04fc35d0306 0x1ac04f80c184ee) (w 0x4c405b409f8306 0xffc1f182310296 0x7ac10083dd07ee 0xaa415380b783d2))) (q (q (w 0x6f42e1824c83ef 0x75c131804703d2 0xc82118c01708c2 0x674165851f079a) (w 0x135211dc1ab035e 0x55a118c0170462 0x1164250817500d6 0x159c08d845708ce)) (q (w 0x11941c1846307b6 0x55e1188399052a 0xd3c11f85d7016d 0x11c2dc81f70a06) (w 0x13ac24a84e103ae 0xc9c00b802d032e 0x67425740b78732 0x4840e381a9090e))))) (q (q (q (q (w 0x15ac2be81e70a7e 0x123c23d83a9008e 0xe6405b847108fe 0x2de0ba823102ae) (w 0xe6423e819709bd 0x65c05b8382832f 0x8c41cc829502ae 0x2de1188295037e)) (q (w 0x12c11180ed0849 0x184057404b8686 0x6bc212817506ca 0x33c0258121027a) (w 0x75c1ed85670622 0x10d423284630796 0x8c405b8399052a 0xebc13e404b85c2))) (q (q (w 0x79c0e385d7095e 0xafc0d385670672 0x20c15740af8402 0x2bc2db80910296) (w 0x15ac0e885b90402 0x2be1fe81d7008e 0xe7429f40ed805a 0xa9c12b80fd03b2)) (q (w 0xfc04880570552 0x11c2db81110a6a 0x13a422484df0796 0x12c09f80ed0932) (w 0x8c405b8399052a 0x12e1188295037e 0x11ac231820308dd 0x6bc09981cc816f)))) (q (q (q (w 0x12bc19081790836 0x79c0e385d701a2 0xafc0d383db0ace 0x15ac0e885b909ce) (w 0xff40eb80af008e 0x12c05b830d005a 0x2de07e83f0815f 0x3462db80910296)) (q (w 0x11c0e885b90402 0xcc410283dc81db 0x35409783c10af2 0x14340ce819f0c16) (w 0xb742fa83490056 0x88418983d70ab2 0x1164233846b08de 0xb4076413d83ae))) (q (q (w 0x4f41fe81d70586 0x10f2057c04b015e 0xf54048803f012a 0x11c0998221035e) (w 0x13a424c84df09e2 0x12c057846509da 0x27411c8140807f 0x27628f843c812b)) (q (w 0x14d40d783d5050a 0x2c404a822b01a2 0xb0c278804701d2 0x13a42768133007e) (w 0xb8c05784650932 0x142a01fc04b005a 0xc8a025c3db071e 0x3541aa83c10292))))))))) (q (q (q (q (q (q (q (q (w 0x56a04ac22d071a 0x12a057c399022e 0x3b615f81d70022 0x182c075812f0af1) (w 0xab42af85f503be 0x67c0ce83130a5a 0x4fe00b84dc827b 0xe440ef834d0c3d)) (q (w 0x67c0ce855f0a2e 0x97c09d825882af 0x1bc196413b85aa 0x108c0ef80950c16) (w 0xafc1c7855f0a2e 0xeb20adc19f033a 0x10640cbc52500f2 0x5a4055814304f2))) (q (q (w 0x1ac1f741a98886 0x55c09d82db03be 0x67c0d4847902b6 0x124406f819b033a) (w 0x5c15f835909ae 0x6960d2831a83b3 0x11e20d4c4430352 0x4fc0ec81a90bfa)) (q (w 0x5ca09fc01709a6 0x121c1cc8117029a 0xfc09f8455015e 0x9040a98248815f) (w 0x53a08bc25b0a1e 0x2f416485ab0412 0xc841aa805902ee 0x77c08b808104aa)))) (q (q (q (w 0x55c1c5813b05b6 0x67415f83590b5e 0xe3c1ed40bd833e 0x2f61a280bc822f) (w 0x3d415f8359022e 0x181c0484117864e 0x6aa09dc04506ca 0x45c1cc829509c6)) (q (w 0x16d4050411786ea 0x12e2b5804b01da 0x12c050c0410b35 0x3d4025c0df03ae) (w 0x4ec00e81e881db 0x11a4213804506ca 0x7f42b3831f0536 0x4ee15f848f07b6))) (q (q (w 0x5e41f380b10915 0xd640d681ab02ea 0x7f418f831d054e 0xa5407a813b07b6) (w 0x37c08b80ed057e 0x3b601f813f015e 0xc8c0c0806f02a9 0x20c1a983c10756)) (q (w 0xd742858503060e 0x60409641178ad6 0xb7421680830c16 0xa6c1c784690ab2) (w 0x138407a81d7022e 0x13a07ac19f033a 0x17f2027c4450156 0x3b4027847b01ea))))) (q (q (q (q (w 0x4fc14a8399015e 0x1622027c03f01be 0x15ac06e40af8482 0x3b615f80dd83ae) (w 0x20c0ef851504b9 0x3d41a280ec81eb 0xfc15f835901be 0x3cc0cb840281db)) (q (w 0x121c0b480ab0286 0x12b40cd845501da 0x3d62fe80ed807e 0x31408bc1e30805) (w 0x5d40b683e700f2 0x121c0b480ab0356 0xfc07680f508aa 0x56c05e40ed89ce))) (q (q (w 0x2f615f835909e6 0x77c05f82530129 0x14b42af859d0b5e 0xd6405e8313027a) (w 0x14ac2524095857e 0x37c04a85fc817b 0x12a04ac0bd06ea 0x78c204404b817a)) (q (w 0x5b41f38079018a 0x5a405581ab02ea 0x80c05fc4510906 0x27a025c0950096) (w 0xfc025809581be 0x59a07ac04f01da 0x2ac03281a5006e 0x111407a847b0ba2)))) (q (q (q (w 0x37c02780ed0096 0xa540df4037807e 0xf7417f85788097 0x35430583c1025e) (w 0x8842ac82dd0056 0x67418985f503ae 0xc4c1eb82eb033e 0xb0c04a404f8c42)) (q (w 0x1940d4847880cb 0xf142b64095802e 0xaac115840703d6 0xd3c11f82db080a) (w 0x3560eb850b0ae6 0x3b601f8065006d 0xba418b831501a9 0x75c2b98559036e))) (q (q (w 0xc8c28f854c81ab 0x1ca07ac3c1078e 0x5d40d5819b08aa 0x35403f83b702d2) (w 0x37c00b84ff090e 0x1022039c0950096 0x5a40d080790286 0x2fc241819b0156)) (q (w 0x3b403980bd009e 0xdc04a804b01be 0x12e2788037807e 0x16840cf808306cd) (w 0x12642fe806b0306 0xdc02584df09d2 0x8dc051805280e7 0x17e4048842f0066)))))) (q (q (q (q (q (w 0xa5422483990796 0x26c04c820c80a7 0xe9c153843107ee 0x18c01c82f70642) (w 0x8840468091002a 0x13a424c805309da 0x78c207401589be 0xeb41f38079018a)) (q (w 0x2ac0b4833b003e 0x54029c44900fe 0xfc025807308fa 0x5600b803709aa) (w 0x5e00a8065007d 0x14c04680610341 0xfc00a801708fa 0x15341904015806e))) (q (q (w 0x1ec06540178a3e 0xbb4173832a806f 0xbac17482d6807f 0x84c1a782588097) (w 0x4d426640538bae 0x1ce012809280cb 0x11da04ac0a304c1 0xfe204cc475005a)) (q (w 0x2ae00a809b805a 0x3c003800b0882 0x9440168008817b 0x24c01281c88013) (w 0x113205fc1cb011a 0x662059c0b30272 0xb6a02fc05f012e 0x16d404880270052)))) (q (q (q (w 0x87c209810e804f 0x8fc15385028053 0xb400a84b2812f 0x3561ab85308197) (w 0x26623b80150131 0x2d42d4810701c5 0x1d61038074816b 0xb3206fc18b0b21)) (q (w 0x7540f240ed815a 0x85c0ac410f8bae 0x4be24b8246825b 0x18429a81690869) (w 0x534056820f02c6 0xd5c036812e826b 0x3fc05e8198825f 0x112207cc13501f2))) (q (q (w 0x6f415280b3009e 0x11cc22280ad05a6 0x1ac0aa835305e6 0x1154225836b06f2) (w 0x2ac22981850876 0x1c07c801306ba 0x1c205800b001e 0xc82027c00b001e)) (q (w 0xcca056c06700e2 0x1ac059c527069a 0x53403e826f031e 0xfec01683f90376) (w 0x7cc0fc82510156 0x59a03ec04f03f6 0x1fc067819b02d2 0x108c2b982dd0bf6))))) (q (q (q (q (w 0xdac0eb83130ab6 0x7e412880ab07f6 0x103c02781fb03e6 0x1f400983f30806) (w 0x170c167824e8027 0x4c01683f90376 0x94405583fb0806 0x13c0fd81f303f2)) (q (w 0x4ac17283788027 0x8b42d2404f8322 0xe406e407d857e 0xac04840cf8082) (w 0x41c0d7402b8072 0x87c00640dd821a 0x3e60c58500801b 0x5a422a8079022d))) (q (q (w 0x9bc1a8838881ff 0x3fc0b681750666 0xd34280848706ae 0x31406384d1002a) (w 0x4da086c0b1090e 0xc841ec8083006a 0x6ac08a83d30756 0x51c0a8806f035e)) (q (w 0x11bc08681850292 0x140405884ad09f6 0x161201ac4d1002a 0x6aa037c1850172) (w 0x20404840b98b3e 0x161409180470172 0x54280806f09f6 0x12b405884d10982)))) (q (q (q (w 0xbd418180350316 0x134426080150a02 0x5bc08c80f6806b 0x2c427d80e3035a) (w 0x5ec0b781aa80df 0x13ec182840d074a 0x134426080150a02 0x8140a040b9806a)) (q (w 0x4cc09180b90412 0x4a42c2406f80de 0x3da037c0b100de 0x3740d781ab022a) (w 0x3242438185028e 0xd4273806f08de 0x130400a850109f6 0xd5c1a683e509a2))) (q (q (w 0x134426080150a02 0x134400a80f8806b 0x392037c1af0982 0xf841918305094e) (w 0xafc01981128173 0x129c010835500aa 0x147c20883050586 0x2c403080b90782)) (q (w 0x861d383b30092 0x204120806300b9 0x28c11b82c10042 0x9bc105828709ba) (w 0x5fc1b782ef02e2 0x16dc21984ff01ee 0x11bc09881330252 0x45409084ad09f6))))))) (q (q (q (q (q (q (w 0x14041ab818b0356 0x17c0b64021802a 0x50c07f80f30806 0x840b480c5018e) (w 0x1bc0c581ab0336 0x2c401a80d5090e 0x130426880150a02 0xd6100814a8043)) (q (w 0x1261b482bd048d 0xbe42bc81030b51 0xe41d3405586b2 0x62c097405d8082) (w 0x9d41ca405f851a 0x28e14a838280df 0x147408e833f0a5d 0xc205cc36b072a))) (q (q (w 0x844029403186ae 0x9641a7801080a7 0x5424440d584be 0xb420540e38952) (w 0x3ce01684b281cb 0x3de268802d0981 0x256137829b0129 0x56207cc0130811)) (q (w 0x6ac1be8115040a 0x3fe18c817f035e 0x4362db82c1074d 0xde4054820b0a31) (w 0x9941b583570ad2 0x8741ab836b06f6 0x145a054c5230a0a 0x792089c57d0c02)))) (q (q (q (w 0x88410a8305038e 0x10e208bc2e907be 0x1d603a80e7040a 0x45c10a8377074d) (w 0x96411f824102b2 0x17fc209851d04be 0x45e1e9821f079e 0xa22014c2e70051)) (q (w 0x11c067411d85d2 0x3460d980d0819f 0x3fa05cc5af0171 0xbcc01840ff8b2a) (w 0x4be0c880308257 0xa9c018842103c1 0xdea098c36b0552 0x12d209ac36d04ca))) (q (q (w 0x8a407d413b805a 0x40e08182c681f7 0x131c0168015096d 0x854109851c827b) (w 0x11b400a845c827f 0x7ac01a81e88283 0x158c25d825e806b 0x50e0eb82a303fa)) (q (w 0x173a0a4c3590b45 0x13c2e341298252 0x7ac0508031045e 0x1741d380b901aa) (w 0x142c1fb80830786 0x11c423f8075063a 0xd2c04c848506ae 0x75c16b8241047e))))) (q (q (q (q (w 0x132c0f5404f869e 0x105420b83dd00ba 0xf042b6405d839a 0x16e400c80390646) (w 0x17410a810f03d6 0x8fc238847f009e 0xb6c16b811b0482 0x7b200cc34f03ae)) (q (w 0x622027c1c10a22 0x89415b405d86be 0x2e606e80308107 0x7d4098819d0c41) (w 0x121423b84710316 0x356241847d0132 0x17fc09781070aa5 0xe4c0cf848f00ea))) (q (q (w 0x11c423f80510a3a 0x264242836b08ee 0x6600c850280eb 0xc9c00c838f0bdd) (w 0x11dc04c84850562 0x6606a807508fa 0x11dc03ac2a30b81 0x11e204cc099090a)) (q (w 0xae200cc0990032 0x266143818b01fe 0x26200cc019090d 0x62c09a82b90426) (w 0x10602081ec8133 0x3561bc8105065d 0x3fe148829704a1 0x1712087c2070a85)))) (q (q (q (w 0x5409d412f80f2 0x56409385c68263 0x133c01684be824f 0x2fe2de80be826b) (w 0x4ee263802d096d 0x634018810b02a1 0x3ce07984c28297 0x131205fc281017d)) (q (w 0xd3419541318262 0x53e01684c2829b 0x552047c08f06cd 0x74c08b414d829a) (w 0x62c236415386b6 0x8e011801882af 0x50205cc0b900b1 0x5425c4141805a))) (q (q (w 0x1ac145415b89ee 0x316062801882db 0x620b0c1610031 0x58c00c415f82be) (w 0x1e603c801882c7 0x6203dc07b0031 0x5a400c40c7818e 0x326064801882d3)) (q (w 0x620b7c1950031 0x7c00c415d82ba 0x5c61db8018803f 0x620b9c3470031) (w 0x4bc00c4037806e 0x224043840a8033 0xbf41d88192810f 0xd8c0a6412f85ea)))))) (q (q (q (q (q (w 0x39e14780e6829b 0x32081c1070205 0x55c199803101ba 0xdac1ba845908ce) (w 0x55c0d5819d033e 0x360a083750552 0x5c23780b90355 0x1164233818b0652)) (q (w 0x11ba00bc141015e 0x3622f8017001a 0x182a00bc36b02a5 0xd4c02440b9805e) (w 0x6aa024c0770bd6 0x67c2ff407780b2 0x17ec2ba805b00a2 0x16e1b5853d0626))) (q (q (w 0x4fc18e82a90435 0x5060b8800c827f 0xd040248325003d 0x3fc11981af0242) (w 0x5d41cc830b0882 0x1782024c4b1037e 0x1261cc8049052a 0x12602483990ae1)) (q (w 0xa2064c0c90019 0x4540534029840a 0x6bc01281ab02da 0x60c1ae8093011a) (w 0x43c0a4402580d6 0x5a053c3570602 0x5e2d8811703ae 0x4e400b82b30bfd)))) (q (q (q (w 0xdac0c581890062 0x6c41f4801306be 0x541fd83f503fe 0x6ec22a840b039e) (w 0x340e8840e802f 0x3fe0de80f905be 0x3b200bc0170199 0xfec0c580ff0256)) (q (w 0x5c20581bb0156 0x102c04d81bb08aa 0x26e05e83fa802f 0x2ae205801507f5) (w 0x56a05ec02d01c5 0x3c04d40cd805a 0x38e1b081448137 0x532076c2e702c9))) (q (q (w 0xb9c09740ff830a 0x4561b58138821f 0x49a08bc1dd027d 0xafc0134107820e) (w 0x316062800c804f 0x32093c2df0019 0x5a400640c7818e 0x36606c800c8257)) (q (w 0x3206dc0db0019 0x1b405f400d81e2 0x7e40fd800880db 0x2604d81f30156) (w 0x26e09380c905a1 0x3b2055c1850165 0x51c2018115011e 0x5540a8810b0416))))) (q (q (q (q (w 0x6c40c280ab01fe 0x241b1801307d2 0xad2047c06b0816 0x9cc20e40998132) (w 0x75c1f58113047e 0x3f42fc40ab8ad6 0x50c04b822f03e2 0x4ac0f585d70156)) (q (w 0x75c2ea80a1019e 0x23c00983e90362 0x102c004840f057e 0x25c05d860c8027) (w 0xafc0d3856b022e 0x100c023804f081e 0x241ab83e90362 0x261fa80130816))) (q (q (w 0x7ac100804701a1 0xb0c20781d703a2 0x2404d80e5008e 0x102c07c8017011e) (w 0x60c06080248013 0x12a427b801380d6 0x9606584da802f 0x113a027c0c902c1)) (q (w 0xc7c291408f82fa 0x8b40964097833e 0xc241c985170a3a 0x2aa04dc36b057e) (w 0x175405081eb00a6 0x14e15f81d7019e 0x4ac0b780c502b9 0x2ae1cb81f08143)))) (q (q (q (w 0x262059c26704d1 0x152c0e14099850e 0x34c01d40bb84fe 0x2b605685348077) (w 0xde2022c0450505 0x129400940bf820e 0x1c00580088183 0xcc0064007801e)) (q (w 0x12bc19e400b8242 0x6c0b581090232 0x2142ab8585035a 0xb5a006c5350266) (w 0x3bc18e81d50692 0x6e0e28040801f 0x40200fc007003d 0xf41904007800e))) (q (q (w 0xf6082837e8067 0x106092823d04e1 0x4a062c13d09dd 0xb62065c4c9091a) (w 0x5a05cc2d70172 0x542804017827a 0xbd404f40d181ee 0x2dc01a409f81fe)) (q (w 0x2f40668012816f 0x27c06540e58196 0x1ae255806b01ca 0x302045c08b016d) (w 0x1ba035c06b09e6 0x4a037c417053e 0x5e00b8499007e 0x4e0eb804b0025)))))))) (q (q (q (q (q (q (w 0xe841f680390069 0x73201ac3b9077a 0xf24305841d0296 0xb6c008808f0236) (w 0x2f42f8848107ae 0x4c0f780010372 0xd7406581d70096 0x12ac00b806b064e)) (q (w 0x172c04183de8003 0x54a008c1a30b02 0x674105836b0bfe 0x2a40188569022a) (w 0x5e039808c8027 0xca01cc0cd0991 0x23404980170102 0xce02484cc802f))) (q (q (w 0xfe15485e50431 0x6ac04680db0701 0x13c0ba80610032 0x66000812b0282) (w 0x75c048801d0115 0x7602381d10a6a 0xb0c26780c50032 0x23200cc4a90486)) (q (w 0x12606c81ab0702 0x13c0ba801f00c2 0x400c812b0282 0xdcc21e80768097) (w 0xe41ea83fd0022 0x6400a84d10096 0x18c01d800c8023 0x314099848d0a6a)))) (q (q (q (w 0xe400884c30066 0x3600c80150096 0x46000807902c1 0xbc200cc2fb01cd) (w 0x3740764039877a 0xc62b48031051e 0xee044840102cd 0x4ac2a9800b0125)) (q (w 0x36c01d400b8002 0xdc0088009001a 0x4600080c90256 0xac0ed803505e1) (w 0x15c2db84c7000a 0xff402385350122 0x4412182c30002 0x48c06b80388057))) (q (q (w 0x6bc07a85b70a3e 0x24400e80810afe 0x11c1ba85350582 0xb0c015800107fa) (w 0x36008800d0486 0x57a008c00102c1 0x40b1402b8002 0xde0008078806b)) (q (w 0x30a01cc00100f5 0x40ae403b8002 0x7e000801e8097 0x8a02bc0010b3d) (w 0x417840238002 0x1ce000817280d7 0x32203bc001021d 0x406340798002))))) (q (q (q (q (w 0x20e000812a80f7 0x13a044c0010281 0x4050404f8002 0xd605880348003) (w 0xefc1d780d300d5 0x352033c07100ce 0x89c1b0824503c2 0x1c400d824b01c6)) (q (w 0x1442bc8077038a 0xc4c02380e90082 0x17da00dc36b0266 0x12f425f8041824e) (w 0x4d2035c079001a 0x1ac01684cd0082 0x2fa020c079001a 0xa3c13d81170566))) (q (q (w 0xd5c1b58569035e 0x122425c82c30982 0x5d400684b70962 0x10402f80410112) (w 0x126024801e8083 0x13c030808902ea 0x15bc02d405f8106 0x12c424484b90982)) (q (w 0x10402f84bf096e 0x12409a405f801a 0x1840448175001a 0x53a024c083009e) (w 0x18404481750176 0x1241b08083009e 0x25428e404f80be 0x19418985690856)))) (q (q (q (w 0xb409d80f70736 0xc9c0448175001a 0x1241ba805f0082 0xf40144041809e) (w 0xf5402883310af2 0x10409982c3010a 0x19c0f840298626 0x11c29a800f01f6)) (q (w 0x6d40dc82da801f 0x104161800e807b 0x1260568040801f 0x12342648583001d) (w 0x3425884d1098e 0x3409a803301e6 0xec2a48048801f 0xacc1e783d30776))) (q (q (w 0xf542d3800f0252 0x3425882c309a2 0x104263848d0992 0xb0c244801c801f) (w 0x104007800d096e 0xa2007c00f005a 0x123426384d10036 0x3c00684b10992)) (q (w 0xd5c02d401b8082 0x12dc260800f0052 0x6c00684b90912 0x22006c01b005a) (w 0x22007c0730046 0x42004c0370072 0x3a00dc03900f6 0x59c06c80db003e)))))) (q (q (q (q (q (w 0x60418001000e 0x21c0008099099d 0xd6405280830036 0x34258848d098a) (w 0x1b426140018986 0x3400084c50992 0x20c06c811e8003 0x3140418142800f)) (q (w 0x1d4000400f8002 0x15a007c00f0037 0x2cc12c82d5016a 0xa8c11f85290bea) (w 0x4341fb401d857e 0x10c1d340238c0a 0x17d400e806f023a 0x10fc302802306e2))) (q (q (w 0xb0405785b1046a 0x13dc254849b07aa 0x5400682a309ca 0x61a00ec00f0002) (w 0xb400e84b90912 0x3e00d8001001e 0x6e006813109c9 0x3e000804d001d)) (q (w 0x7600780250001 0x9ec0ac811709a9 0x62c2b48115051e 0xdac02e84d70922) (w 0x3c00e82b309a6 0x1632000c00d0002 0x62c018400f8102 0x62c08a801b0566)))) (q (q (q (w 0x28c258401d8036 0xac05880610a36 0x112011c0830096 0x234048810300c6) (w 0x1c263807f057e 0x5d400f81af0222 0x133c1cc848d0046 0x600e83590002)) (q (w 0x18c0028027098d 0x11c29a809100d2 0x6246801d0002 0x26c0c5827b0ad1) (w 0x132424684c7014e 0x41b5805d0566 0x4da000c4cd003a 0xf4c1ec851f002e))) (q (q (w 0x6bc0ce81030756 0x741ac80010356 0x2740678092800b 0x1f401382bf000a) (w 0x2f4062801d0002 0xf2003c001019a 0x62c2c780050c16 0xdd415f8097004e)) (q (w 0xd64159836b00ba 0x12640094005803a 0xdd4002857f09d2 0x74000836b00ba) (w 0x3c1904005800e 0x3342db823b087a 0x41ea82c1017a 0xc02b8428800f))))) (q (q (q (w 0x17bc2db858f0476 0xf5416083750316 0x14003836b00ba 0x6000801d06b2) (w 0x1f402a80510171 0xe0008313057e 0x3426484c5098e 0x16428f8534800b)) (q (w 0xb5c02a855f005e 0x13242468313057e 0x1409984c5035a 0x16263800d0002) (w 0x9b402880eb01c1 0x2f403e8003055a 0x4189801b019a 0x2aa001c0c5000a))) (q (q (w 0x154c00c851304f6 0x1384159803f0316 0xd5c0028001092a 0x406f800d0006) (w 0xe26880018006 0xc00a80010a01 0x2406d800a8007 0x20c010801100c2)) (q (w 0x3dc00180010486 0x14c27840038002 0x139c25684d101a2 0xd2000c00d0002) (w 0x6bc074806102ea 0x4cc00180470a6a 0x10006 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2739389 : (runProg 5 (evenMask 217) (s2739389,get4 s2739389 0) p2739389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h52 h60 h64 h79 h91 h96 h100 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739389 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u37 Z1906 37),Z3691,(R u1 Z11 1)⟩,⟨(R u12 Z516 12),(R u14 Z2342 14),Z4045,(R u12 Z516 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2770,(R Z4167 u127 127),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1511 32),(R (R Z3206 u122 122) u125 125),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1983 u167 167),Z3866,(R u65 Z67 65)⟩,⟨(R u79 Z775 79),Z2387,Z4093,(R u79 Z775 79)⟩,⟨Z1182,Z2829,Z1182,Z1182⟩,⟨(R (R Z1579 u15 15) u27 27),Z3317,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 Z2080 57),(R Z3998 u107 107),(R u36 (R u12 Z156 12) 36)⟩,⟨Z906,Z2511,(R Z4123 u127 127),Z906⟩,⟨(R Z1229 u96 96),Z2909,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u36 Z1724 36),Z3500,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨Z459,(R (R (R (R Z2273 u76 76) u100 100) u107 107) u124 124),Z4025,Z459⟩,⟨Z990,(R (R (R Z2697 u100 100) u115 115) u124 124),Z4142,Z990⟩,⟨(R (R Z1338 u89 89) u122 122),(R u57 Z2952 57),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u36 Z1822 36),Z3559,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 Z1911 37),Z3756,(R u65 Z23 65)⟩,⟨(R u91 (R u79 Z555 79) 91),Z2346,Z4081,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u21 Z1081 21),Z2778,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u32 Z1515 32),Z3225,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z2022 36),Z3904,(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2399,Z4099,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1193 32),Z2862,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3322,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z2141 u44 44) u170 170),(R Z4004 u115 115),(R Z270 u5 5)⟩,⟨Z924,(R (R Z2565 u52 52) u178 178),(R Z4127 u107 107),Z924⟩,⟨(R u57 Z1245 57),(R u57 Z2923 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1729,Z3506,Z1729,Z1729⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u37 Z2284 37),Z4029,(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 (R u21 Z2716 21) 37),(R Z4148 u115 115),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u91 Z1422 91),(R u57 Z2956 57),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3613,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1959 37),Z3816,(R u65 Z32 65)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z2358,Z4085,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1129,Z2806,Z1129,Z1129⟩,⟨(R u14 Z1520 14),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨(R u65 Z126 65),Z2035,Z3913,(R u65 Z126 65)⟩,⟨Z883,Z2435,(R Z4114 u107 107),Z883⟩,⟨(R u32 Z1199 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1659,Z3328,Z1659,Z1659⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R Z2169 u122 122),Z4010,(R (R Z379 u16 16) u136 136)⟩,⟨Z943,(R (R Z2591 u113 113) u122 122),(R (R Z4132 u107 107) u127 127),Z943⟩,⟨(R (R Z1309 u28 28) u154 154),(R u57 Z2927 57),(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩,⟨(R Z1761 u100 100),Z3522,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩,⟨⟨(R u12 Z474 12),Z2330,Z4036,(R u12 Z474 12)⟩,⟨Z1036,(R u101 (R u85 Z2742 85) 101),(R (R Z4153 u115 115) u127 127),Z1036⟩,⟨(R u21 Z1461 21),(R u57 Z3117 57),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3641,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1970 37),Z3823,(R u1 Z39 1)⟩,⟨(R u14 Z688 14),Z2372,(R Z4089 u115 115),(R u14 Z688 14)⟩,⟨(R u21 Z1140 21),Z2814,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R Z1550 u78 78) u96 96),Z3304,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z2067 57),Z3989,(R u36 (R u12 Z150 12) 36)⟩,⟨Z898,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4118,Z898⟩,⟨Z1214,Z2903,Z1214,Z1214⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3488,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4020,(R u1 Z417 1)⟩,⟨(R u91 Z967 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4136,(R u91 Z967 91)⟩,⟨(R (R Z1314 u28 28) u154 154),(R u60 (R u57 Z2948 57) 60),(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩,⟨(R u36 Z1774 36),Z3546,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨Z495,(R u14 Z2336 14),Z4041,Z495⟩,⟨(R u85 Z1061 85),Z2766,Z4159,(R u85 Z1061 85)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z3180 u64 64) u190 190),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u101 Z1894 101),Z3668,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u37 Z1907 37),Z3694,(R u1 Z16 1)⟩,⟨(R u12 Z521 12),Z2343,Z4046,(R u12 Z521 12)⟩,⟨(R u21 Z1077 21),Z2771,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z3207 u122 122) u125 125),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R u65 Z69 65),Z2011,Z3868,(R u65 Z69 65)⟩,⟨(R u79 Z812 79),Z2388,Z4094,(R u79 Z812 79)⟩,⟨(R u32 Z1187 32),Z2830,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3318,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u36 Z157 36),Z2117,Z4000,(R u36 Z157 36)⟩,⟨Z908,Z2541,(R Z4124 u107 107),Z908⟩,⟨(R Z1230 u96 96),Z2910,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u36 Z1726 36),Z3501,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R (R (R Z2274 u76 76) u100 100) u107 107) u124 124),Z4026,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2698 u100 100) u115 115) u124 124),Z4143,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u57 Z2953 57),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u36 Z1825 36),Z3560,(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1913 37),Z3774,(R u65 Z26 65)⟩,⟨(R u12 Z567 12),(R u14 Z2347 14),Z4082,(R u12 Z567 12)⟩,⟨(R u21 Z1083 21),Z2790,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z3226,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z2023 36),(R Z3908 u107 107),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2406 u15 15),Z4100,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1194,Z2863,Z1194,Z1194⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z3323,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2143 u44 44) u170 170),Z4007,(R u79 Z334 79)⟩,⟨Z929,(R (R Z2567 u52 52) u178 178),(R Z4128 u107 107),Z929⟩,⟨(R Z1256 u27 27),(R u57 Z2924 57),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z1732,Z3517,Z1732,Z1732⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u37 Z2287 37),Z4030,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1016,(R u37 (R u21 Z2719 21) 37),(R Z4149 u115 115),Z1016⟩,⟨(R u21 Z1449 21),(R u57 Z3106 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3632,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1960 37),Z3817,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z2361,Z4086,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1130 21),Z2811,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1533,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1533,Z1533⟩⟩,⟨⟨Z141,Z2045,(R Z3917 u127 127),Z141⟩,⟨Z894,Z2437,Z4115,Z894⟩,⟨(R u32 Z1200 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3375,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z404,Z2181,Z4014,Z404⟩,⟨Z946,(R (R Z2592 u113 113) u122 122),Z4133,Z946⟩,⟨(R (R Z1310 u28 28) u154 154),(R u57 Z2928 57),(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩,⟨(R u36 Z1770 36),Z3524,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R u12 Z475 12),Z2332,Z4037,(R u12 Z475 12)⟩,⟨Z1040,Z2753,Z4154,Z1040⟩,⟨(R u85 Z1481 85),(R u57 Z3118 57),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1890 101),Z3661,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1971 37),Z3824,(R u1 Z43 1)⟩,⟨(R u14 Z690 14),Z2382,(R Z4090 u115 115),(R u14 Z690 14)⟩,⟨(R u21 Z1142 21),Z2815,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1553,(R (R (R Z3312 u96 96) u124 124) u127 127),Z1553,Z1553⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z2070 57),Z3991,(R u36 Z151 36)⟩,⟨Z899,Z2484,Z4119,Z899⟩,⟨Z1215,Z2906,Z1215,Z1215⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3491,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4021,(R u1 Z421 1)⟩,⟨(R u91 Z970 91),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4139,(R u91 Z970 91)⟩,⟨Z1331,(R u60 (R u57 Z2949 57) 60),Z1331,Z1331⟩,⟨(R u36 Z1775 36),Z3547,(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩,⟨⟨Z505,(R u14 Z2339 14),Z4042,Z505⟩,⟨(R u85 Z1064 85),Z2767,(R Z4160 u127 127),(R u85 Z1064 85)⟩,⟨(R u32 Z1504 32),(R (R Z3181 u64 64) u190 190),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u101 Z1898 101),Z3670,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1908 37),Z3752,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z538 u15 15) u27 27),(R u14 Z2344 14),Z4048,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1078 21),Z2776,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u32 Z1513 32),(R (R Z3209 u122 122) u125 125),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z2016 36),Z3900,(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2390,Z4095,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1189,Z2842,Z1189,Z1189⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3319,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z2138 u44 44) u170 170),Z4002,(R u36 (R u12 Z159 12) 36)⟩,⟨Z920,(R (R Z2562 u52 52) u178 178),(R Z4125 u107 107),Z920⟩,⟨(R Z1232 u96 96),(R u57 Z2917 57),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u36 Z1727 36),Z3503,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z2278 37),(R Z4027 u115 115),(R u12 Z462 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2700,Z4146,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u91 Z1372 91),(R u57 Z2954 57),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3608,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1931 u166 166),Z3810,(R u65 Z27 65)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u14 Z2348 14),(R Z4083 u107 107),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),Z2793,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1518,Z3227,Z1518,Z1518⟩⟩,⟨⟨(R u1 Z103 1),Z2025,Z3910,(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z2412 79),(R Z4101 u127 127),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1196 32),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z3325,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z353,(R (R Z2167 u105 105) u122 122),Z4008,Z353⟩,⟨Z932,(R (R Z2589 u113 113) u122 122),(R Z4129 u107 107),Z932⟩,⟨Z1288,(R u57 Z2925 57),Z1288,Z1288⟩,⟨Z1737,Z3519,Z1737,Z1737⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z2325 u105 105) u125 125),Z4032,(R u14 (R u12 Z472 12) 14)⟩,⟨Z1022,(R u37 (R u21 Z2720 21) 37),(R Z4150 u115 115),Z1022⟩,⟨(R u21 Z1452 21),(R u57 Z3111 57),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3635,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1961 37),Z3820,(R u1 Z37 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2367,Z4087,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1131 21),Z2812,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1544,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1544,Z1544⟩⟩,⟨⟨(R u12 Z146 12),Z2051,Z3982,(R u12 Z146 12)⟩,⟨Z896,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4116,Z896⟩,⟨(R u32 Z1202 32),Z2896,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3427,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z405,Z2185,(R Z4016 u127 127),Z405⟩,⟨(R Z957 u27 27),Z2613,(R Z4134 u115 115),(R Z957 u27 27)⟩,⟨(R (R Z1311 u28 28) u154 154),(R (R (R u57 Z2929 57) u59 59) u185 185),(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩,⟨(R u36 Z1771 36),Z3525,(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R u14 Z477 14),(R u14 Z2333 14),Z4039,(R u14 Z477 14)⟩,⟨(R u21 Z1046 21),Z2764,Z4155,(R u21 Z1046 21)⟩,⟨Z1500,Z3158,Z1500,Z1500⟩,⟨(R u101 Z1891 101),Z3663,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1972 37),Z3825,(R u1 Z44 1)⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z2383,Z4091,(R (R (R u14 Z692 14) u16 16) u142 142)⟩,⟨(R u21 Z1144 21),Z2823,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u32 Z1557 32),(R (R (R Z3313 u96 96) u124 124) u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z2074 57),Z3996,(R u12 Z152 12)⟩,⟨Z901,Z2485,Z4120,Z901⟩,⟨Z1218,Z2907,Z1218,Z1218⟩,⟨Z1712,Z3495,Z1712,Z1712⟩⟩,⟨⟨(R Z429 u137 137),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4023,(R Z429 u137 137)⟩,⟨(R Z985 u115 115),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4140 u127 127),(R Z985 u115 115)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u60 (R u57 Z2950 57) 60),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z1782,Z3555,Z1782,Z1782⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z2340,(R Z4043 u115 115),(R (R Z506 u76 76) u78 78)⟩,⟨(R u85 Z1068 85),Z2768,(R Z4161 u127 127),(R u85 Z1068 85)⟩,⟨Z1507,(R (R Z3184 u64 64) u190 190),Z1507,Z1507⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3689,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1910 37),Z3754,(R u65 Z22 65)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u14 Z2345 14),(R Z4049 u127 127),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u21 Z1080 21),Z2777,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z3210 u122 122),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u36 Z2017 36),Z3901,(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2394,Z4096,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1191 32),Z2859,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u32 Z1608 32),Z3321,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z2140 u44 44) u170 170),(R Z4003 u115 115),(R u36 (R u12 Z161 12) 36)⟩,⟨Z923,(R (R Z2563 u52 52) u178 178),(R (R Z4126 u107 107) u115 115),Z923⟩,⟨(R u57 Z1242 57),(R u57 Z2918 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1728 36),Z3505,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨(R u12 Z463 12),(R u37 Z2281 37),Z4028,(R u12 Z463 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 (R u21 Z2710 21) 37),(R Z4147 u127 127),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u57 Z2955 57),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R (R u36 Z1840 36) u44 44) u164 164),Z3610,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R u36 Z1840 36) u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1958,Z3811,(R u65 Z31 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u14 Z2349 14),(R Z4084 u107 107),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1108 85),Z2794,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u14 Z1519 14),Z3231,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z2028 36),(R Z3911 u115 115),(R u1 Z104 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z2417 79),(R Z4102 u127 127),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1197 32),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z3327,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z372,(R (R Z2168 u105 105) u122 122),Z4009,Z372⟩,⟨Z936,(R Z2590 u113 113),(R Z4131 u107 107),Z936⟩,⟨Z1296,(R u57 Z2926 57),Z1296,Z1296⟩,⟨Z1755,Z3521,Z1755,Z1755⟩⟩,⟨⟨(R u12 Z473 12),Z2329,(R Z4033 u127 127),(R u12 Z473 12)⟩,⟨Z1033,(R u101 (R u85 Z2736 85) 101),(R Z4152 u115 115),Z1033⟩,⟨(R u21 Z1458 21),(R u57 Z3112 57),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u37 Z1878 37),Z3639,(R u37 Z1878 37),(R u37 Z1878 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1969 37),Z3821,(R u1 Z38 1)⟩,⟨(R u79 Z656 79),Z2369,Z4088,(R u79 Z656 79)⟩,⟨(R u21 Z1133 21),Z2813,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u12 Z149 12),Z2057,Z3984,(R u12 Z149 12)⟩,⟨Z897,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z4117 u115 115),Z897⟩,⟨Z1205,Z2900,Z1205,Z1205⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3447,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u1 Z408 1),Z2188,Z4017,(R u1 Z408 1)⟩,⟨(R Z962 u27 27),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4135,(R Z962 u27 27)⟩,⟨(R (R Z1312 u28 28) u154 154),(R u60 (R u57 Z2947 57) 60),(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨(R u36 Z1773 36),Z3545,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u14 Z478 14),Z2335,(R Z4040 u107 107),(R u14 Z478 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2765,Z4158,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1501 32),(R (R Z3179 u64 64) u190 190),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u101 Z1892 101),Z3665,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1974 37),Z3854,(R u1 Z45 1)⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),Z2385,Z4092,(R (R (R u14 Z694 14) u16 16) u142 142)⟩,⟨Z1180,Z2824,Z1180,Z1180⟩,⟨(R u32 Z1562 32),(R (R (R Z3315 u96 96) u124 124) u127 127),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z2076 57),(R Z3997 u107 107),(R u12 Z155 12)⟩,⟨Z903,(R u57 Z2490 57),Z4122,Z903⟩,⟨Z1227,Z2908,Z1227,Z1227⟩,⟨(R u36 Z1723 36),Z3496,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4024 u107 107),(R (R Z455 u89 89) u105 105)⟩,⟨Z989,Z2686,(R Z4141 u115 115),Z989⟩,⟨(R (R Z1337 u89 89) u122 122),(R u57 Z2951 57),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1785,Z3557,Z1785,Z1785⟩⟩,⟨⟨Z512,Z2341,Z4044,Z512⟩,⟨(R u85 Z1069 85),Z2769,(R Z4164 u127 127),(R u85 Z1069 85)⟩,⟨(R u14 Z1510 14),(R (R Z3205 u122 122) u125 125),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z1905,Z3690,Z1905,Z1905⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2739389 ok2739389)
