import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s2744256 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783057) (lf 69825498701903) (lf 12080472116)) (node (lf 11745222791) (lf 864795044787683500) (lf 13429720636300764741676) (lf 16913358972)) (node (lf 10805797015) (lf 972891882010476680) (lf 3162371) (lf 10805797015)) (node (lf 468400752277356552) (lf 6107603027) (lf 3342673) (lf 468400752277356552))) (node (node (lf 872488965) (lf 1482805) (lf 141302345474209) (lf 14228676692)) (node (lf 5570224147) (lf 35738221944865) (lf 17248919785) (lf 5570224147)) (node (lf 6509830161) (lf 1794243) (lf 3277083) (lf 6509830161)) (node (lf 368675) (lf 52232641470535) (lf 92368640737296) (lf 368675))) (node (node (lf 4764803079) (lf 12953526441) (lf 130307497435301) (lf 1597566)) (node (lf 5704687637) (lf 565315) (lf 679987) (lf 5704687637)) (node (lf 55528894308389) (lf 7449747535) (lf 3178801) (lf 55528894308389)) (node (lf 7315234853) (lf 14967070875) (lf 548899) (lf 7315234853))) (node (node (lf 2751537157) (lf 4362575925) (lf 7047258153) (lf 125359358771296)) (node (lf 1543675913) (lf 15369543813) (lf 140754468831420) (lf 1543675913)) (node (lf 1368103) (lf 53331750412305) (lf 3162439) (lf 1368103)) (node (lf 12819243183) (lf 6241820749) (lf 11274993704) (lf 12819243183)))) (node (node (node (lf 155655) (lf 11879686313) (lf 15101321435) (lf 12885450816)) (node (lf 2951695242168969035784) (lf 69823350956079) (lf 15906676909) (lf 2951695242168969035784)) (node (lf 999887088542466190) (lf 1044953874766004360) (lf 3252619) (lf 999887088542466190)) (node (lf 101716705222823) (lf 1744981) (lf 3178861) (lf 101716705222823))) (node (node (lf 1409392645) (lf 29140413874196) (lf 9445746397716005126304) (lf 15033983072)) (node (lf 84672462880915) (lf 35738154827808) (lf 17248886961) (lf 84672462880915)) (node (lf 15100813457) (lf 6241787981) (lf 3309861) (lf 15100813457)) (node (lf 876603) (lf 51682885648406) (lf 116557896908816) (lf 876603))) (node (node (lf 4765048839) (lf 4094124083) (lf 127558718357668) (lf 14227914836)) (node (lf 46732801122309) (lf 1614019) (lf 8389615675) (lf 46732801122309)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3227955) (lf 88255274378863047984037892)) (node (lf 15906250925) (lf 68725987057755) (lf 15033172003) (lf 15906250925))) (node (node (lf 11342520455) (lf 8389140541) (lf 1908905) (lf 138553498501216)) (node (lf 1476558856) (lf 1630279) (lf 69827243663423) (lf 1476558856)) (node (lf 10847144907794593103878) (lf 1712335) (lf 3342663) (lf 10847144907794593103878)) (node (lf 12819226767) (lf 139103322218715) (lf 11275165736) (lf 12819226767)))) (node (node (node (lf 9518817198302440767492) (lf 12953460905) (lf 53332690051105) (lf 123158187999296)) (node (lf 7674566190327676371080) (lf 12953575599) (lf 9298226494919463764140) (lf 7674566190327676371080)) (node (lf 1318945) (lf 745539) (lf 3350935) (lf 1318945)) (node (lf 101716168319113) (lf 46734747664404) (lf 3211631) (lf 101716168319113))) (node (node (lf 10000343173) (lf 103366442524836) (lf 106993846205060452603936802) (lf 1597542)) (node (lf 5704425491) (lf 141300197728433) (lf 1153052362329948336) (lf 5704425491)) (node (lf 303139) (lf 7315497029) (lf 3309863) (lf 303139)) (node (lf 1925293) (lf 15034163412) (lf 9664512016) (lf 1925293))) (node (node (lf 11208417415) (lf 104466222637210) (lf 495453140528414790) (lf 14228111444)) (node (lf 116558232961156) (lf 55531042021381) (lf 68727732019293) (lf 116558232961156)) (node (lf 99517145063557) (lf 16040730831) (lf 3277119) (lf 99517145063557)) (node (lf 1433647) (lf 8389369947) (lf 1925155) (lf 1433647))) (node (node (lf 756683911430455428) (lf 8389107757) (lf 876643) (lf 15772450916)) (node (lf 1270064576834265106) (lf 12027736546106338197510) (lf 69827176546366) (lf 1270064576834265106)) (node (lf 95668787273862) (lf 15101206733) (lf 3260747) (lf 95668787273862)) (node (lf 35737416622121) (lf 139103322218701) (lf 105565196386356) (lf 35737416622121)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 53332622835744) (lf 15772155968)) (node (lf 7674638256168252833928) (lf 1564847) (lf 13503516619794991923246) (lf 7674638256168252833928)) (node (lf 4362346513) (lf 1925325) (lf 3195149) (lf 4362346513)) (node (lf 8560118005452542083208) (lf 120960776315028) (lf 3252619) (lf 8560118005452542083208))) (node (node (lf 13221666949) (lf 1368215) (lf 486445941139456068) (lf 1925315)) (node (lf 434197) (lf 9445602264933595480224) (lf 1007699) (lf 434197)) (node (lf 1351717) (lf 14832771277) (lf 3244331) (lf 1351717)) (node (lf 3288703013) (lf 8255152219) (lf 9664708624) (lf 3288703013))) (node (node (lf 1122313) (lf 68723839311931) (lf 1908841) (lf 876630)) (node (lf 1252047976952643590) (lf 15369609413) (lf 68727664771132) (lf 1252047976952643590)) (node (lf 125906229436549) (lf 16040845519) (lf 3195205) (lf 125906229436549)) (node (lf 4228243495) (lf 68725987057741) (lf 105564391079976) (lf 4228243495))) (node (node (lf 112161729912964) (lf 106115557138605) (lf 1941613) (lf 1925222)) (node (lf 4093911067) (lf 15638143173) (lf 17249050817) (lf 4093911067)) (node (lf 26940786647049) (lf 15101206673) (lf 3211601) (lf 26940786647049)) (node (lf 11215841098488869093392) (lf 53332690034775) (lf 12080300084) (lf 11215841098488869093392))))) (node (node (node (node (lf 155653) (lf 12953460911) (lf 69825364451415) (lf 15772057652)) (node (lf 13892968591) (lf 1135012671898730668) (lf 13429788191944845393964) (lf 1032299)) (node (lf 14966595727) (lf 1044949476048404616) (lf 3187075) (lf 14966595727)) (node (lf 97318121824421) (lf 5704933395) (lf 3211615) (lf 97318121824421))) (node (node (lf 1409359877) (lf 29140480991253) (lf 9445746397716005191888) (lf 704579)) (node (lf 3025491222364862709779) (lf 35738289143856) (lf 15906709681) (lf 3025491222364862709779)) (node (lf 6510092321) (lf 1925339) (lf 3293467) (lf 6510092321)) (node (lf 385059) (lf 47834326425623) (lf 98965710602256) (lf 385059))) (node (node (lf 2617368583) (lf 106115288703145) (lf 129757943210180) (lf 14227783764)) (node (lf 3556941829) (lf 581699) (lf 67076786634802) (lf 3556941829)) (node (lf 55528088969221) (lf 6375989319) (lf 3211569) (lf 55528088969221)) (node (lf 7315365933) (lf 122060556427418) (lf 1597475) (lf 7315365933))) (node (node (lf 2751602697) (lf 68723839311925) (lf 1908965) (lf 15033221216)) (node (lf 2214780937) (lf 125908377247941) (lf 140754468700348) (lf 2214780937)) (node (lf 56628003282983) (lf 53331750395921) (lf 3211591) (lf 56628003282983)) (node (lf 16040468655) (lf 8389369941) (lf 123156577386536) (lf 16040468655)))) (node (node (node (lf 286727) (lf 106114751766673) (lf 15101321423) (lf 13087801408)) (node (lf 97316511015049) (lf 1432179870104240174) (lf 16980484301) (lf 97316511015049)) (node (lf 999903581619568782) (lf 630851) (lf 3260675) (lf 999903581619568782)) (node (lf 97318121824393) (lf 51132995510293) (lf 3195245) (lf 97318121824393))) (node (node (lf 4630683653) (lf 32988905898004) (lf 9445746397715736690848) (lf 15301640259)) (node (lf 1220629) (lf 106115691421857) (lf 1153052362330144976) (lf 1220629)) (node (lf 15101075617) (lf 7315529805) (lf 3211559) (lf 15101075617)) (node (lf 10994736881380318609442) (lf 47834259308566) (lf 9664380944) (lf 10994736881380318609442))) (node (node (lf 11208302727) (lf 4228341811) (lf 61029942616135) (lf 14227955796)) (node (lf 117110136283283) (lf 1630403) (lf 8523833435) (lf 117110136283283)) (node (lf 88255274414894044026257412) (lf 7449731087) (lf 3277107) (lf 88255274414894044026257412)) (node (lf 12684992677) (lf 6510321755) (lf 15301640227) (lf 12684992677))) (node (node (lf 9731907717) (lf 4094074925) (lf 1925227) (lf 15033417824)) (node (lf 2147663880) (lf 56630687948871) (lf 69827243532351) (lf 2147663880)) (node (lf 11745435815) (lf 15101206735) (lf 3162443) (lf 11745435815)) (node (lf 16040583343) (lf 139103053766869) (lf 15771959336) (lf 16040583343)))) (node (node (node (lf 1106053) (lf 11879653521) (lf 53332622934096) (lf 125357211287616)) (node (lf 7674638247921714299016) (lf 1581247) (lf 1957999) (lf 7674638247921714299016)) (node (lf 270353) (lf 12175328519692063703106) (lf 3178761) (lf 270353)) (node (lf 6789194545579406164104) (lf 50583239688212) (lf 3285391) (lf 6789194545579406164104))) (node (node (lf 11074084997) (lf 103366442524820) (lf 1876069) (lf 876611)) (node (lf 3556941843) (lf 7121298999747529801888) (lf 1153052362061512880) (lf 3556941843)) (node (lf 319523) (lf 7315628109) (lf 3326247) (lf 319523)) (node (lf 1925295) (lf 1794139) (lf 9664552976) (lf 1925295))) (node (node (lf 13355901063) (lf 1548349) (lf 495453140528414758) (lf 15033172054)) (node (lf 1237015) (lf 11953868503918561476612) (lf 68726792364093) (lf 1237015)) (node (lf 125906229469349) (lf 14966972615) (lf 3326271) (lf 125906229469349)) (node (lf 3288719399) (lf 53332555767885) (lf 16912449571) (lf 3288719399))) (node (node (lf 1155085) (lf 106115557187765) (lf 1007723) (lf 138553766936676)) (node (lf 12550627475) (lf 13893165191) (lf 69827176415294) (lf 12550627475)) (node (lf 1384489) (lf 1712333) (lf 3293515) (lf 1384489)) (node (lf 35737416605737) (lf 139103053717709) (lf 12080144436) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 53332488618016) (lf 138551351017536)) (node (lf 1204243) (lf 1581121) (lf 13503584176538449985582) (lf 1204243)) (node (lf 6509830161) (lf 1695939) (lf 3244301) (lf 6509830161)) (node (lf 8560118009301034123400) (lf 118761551593620) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 104465954029718) (lf 486445941139456036) (lf 16912449603)) (node (lf 696341) (lf 9445602264933327044768) (lf 1007667) (lf 696341)) (node (lf 29140078370853) (lf 1695823) (lf 3260715) (lf 29140078370853)) (node (lf 4094042157) (lf 6376087635) (lf 11274616867) (lf 4094042157))) (node (node (lf 1140924423) (lf 68723570860085) (lf 7047274597) (lf 1925206)) (node (lf 1237139) (lf 13758931077) (lf 68726725247036) (lf 1237139)) (node (lf 810742502202318980) (lf 14966972559) (lf 3227973) (lf 810742502202318980)) (node (lf 7449468967) (lf 6510321741) (lf 11274838056) (lf 7449468967))) (node (node (lf 9731956871) (lf 139101174472885) (lf 68726792429645) (lf 16912449638)) (node (lf 6241624097) (lf 14564237449) (lf 141304224555201) (lf 6241624097)) (node (lf 468400752277372964) (lf 1712273) (lf 3244369) (lf 468400752277372964)) (node (lf 11215908654132681342992) (lf 69825498701915) (lf 123157382692916) (lf 11215908654132681342992))))) (node (node (node (node (lf 286725) (lf 11879702673) (lf 69825364418639) (lf 138550545711156)) (node (lf 44533509398537) (lf 1564735) (lf 16980484325) (lf 1925246)) (node (lf 14966841499) (lf 1044953874094915720) (lf 3195139) (lf 14966841499)) (node (lf 92919941079177) (lf 6107619411) (lf 3318163) (lf 92919941079177))) (node (node (lf 2483101701) (lf 32988906012708) (lf 8302034753247350751392) (lf 1597526)) (node (lf 10134659219) (lf 35738289143840) (lf 17248919729) (lf 10134659219)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 3178789) (lf 53330676293649)) (node (lf 483375) (lf 52232641372183) (lf 105562780467216) (lf 483375))) (node (node (lf 2617434119) (lf 1531963) (lf 129757943210148) (lf 123159530176596)) (node (lf 5704425477) (lf 680003) (lf 8523849851) (lf 5704425477)) (node (lf 55528894341157) (lf 7449731143) (lf 3244337) (lf 55528894341157)) (node (lf 11879686309) (lf 1810525) (lf 14227767331) (lf 11879686309))) (node (node (lf 9740061023700435124228) (lf 4362575917) (lf 15638241449) (lf 15033262176)) (node (lf 17593662603272) (lf 125908377182341) (lf 139104060407996) (lf 17593662603272)) (node (lf 56627600613383) (lf 1513254010252525584) (lf 3227975) (lf 56627600613383)) (node (lf 11745419407) (lf 8389369933) (lf 125355600674856) (lf 11745419407)))) (node (node (node (lf 548871) (lf 12953460909) (lf 123160269373646) (lf 116561118134336)) (node (lf 97317584773257) (lf 1432213954964701230) (lf 16980484269) (lf 97317584773257)) (node (lf 999903581619536014) (lf 647235) (lf 3293443) (lf 999903581619536014)) (node (lf 128104984289447) (lf 50583239802948) (lf 3309933) (lf 128104984289447))) (node (node (lf 4630814725) (lf 101716973625493) (lf 9445746396616225063072) (lf 15302418532)) (node (lf 172051) (lf 106115557171377) (lf 1153052362330144944) (lf 172051)) (node (lf 123708011454609) (lf 5436448781) (lf 3227943) (lf 123708011454609)) (node (lf 1433773) (lf 51682885550102) (lf 123154966773776) (lf 1433773))) (node (node (lf 13355786375) (lf 4228341787) (lf 61029808365639) (lf 15772319828)) (node (lf 117110136283269) (lf 1613893) (lf 8523833403) (lf 117110136283269)) (node (lf 99517413531813) (lf 4058707078566841466894) (lf 3309875) (lf 99517413531813)) (node (lf 11611185293) (lf 68725718605909) (lf 835619) (lf 11611185293))) (node (node (lf 11342520453) (lf 68723570810925) (lf 893035) (lf 15301656676)) (node (lf 2147647496) (lf 56630687883271) (lf 69826438225983) (lf 2147647496)) (node (lf 11342766215) (lf 123709085573265) (lf 3195211) (lf 11342766215)) (node (lf 8781505959783715618958) (lf 123709890928845) (lf 138549740404776) (lf 8781505959783715618958)))) (node (node (node (lf 1597573) (lf 12953460881) (lf 436900847076114464) (lf 12885737536)) (node (lf 7674638256168252850316) (lf 12953575599) (lf 69826438291535) (lf 7674638256168252850316)) (node (lf 532513) (lf 1695949) (lf 3211529) (lf 532513)) (node (lf 8560118009301034123428) (lf 121510599237781) (lf 3309935) (lf 8560118009301034123428))) (node (node (lf 11074117765) (lf 101167217803412) (lf 59930162520133) (lf 1925187)) (node (lf 46732801122323) (lf 9445602264933595545776) (lf 1153051262549885104) (lf 46732801122323)) (node (lf 417827) (lf 6241755149) (lf 3162411) (lf 417827)) (node (lf 1925307) (lf 6376104027) (lf 15771762704) (lf 1925307))) (node (node (lf 13356032135) (lf 35738222026805) (lf 468430992672604198) (lf 15301640278)) (node (lf 5838659603) (lf 11953940561512599404548) (lf 68727664902236) (lf 5838659603)) (node (lf 125905424130181) (lf 16040714439) (lf 3350935) (lf 125905424130181)) (node (lf 4228259887) (lf 68725987057749) (lf 1032227) (lf 4228259887))) (node (node (lf 9887797121270329483268) (lf 139101174472891) (lf 1941739) (lf 15301853284)) (node (lf 14698373275) (lf 113263053914246) (lf 69826371108926) (lf 14698373275)) (node (lf 26940786663461) (lf 15101206733) (lf 3342667) (lf 26940786663461)) (node (lf 35737416605713) (lf 1135030266232520908) (lf 13087703092) (lf 35737416605713)))) (node (node (node (lf 106662426886276) (lf 3959840787) (lf 141302345490649) (lf 12885934144)) (node (lf 1543675923) (lf 35738356260897) (lf 16040714415) (lf 1543675923)) (node (lf 6510092321) (lf 1794255) (lf 3326221) (lf 6510092321)) (node (lf 8560118009301034107016) (lf 120960574849172) (lf 3219847) (lf 8560118009301034107016))) (node (node (lf 1543577607) (lf 12953526453) (lf 468429893160960036) (lf 16913031292)) (node (lf 3556941829) (lf 9445602263833815416992) (lf 811091) (lf 3556941829)) (node (lf 55528357437477) (lf 5436465223) (lf 3309867) (lf 55528357437477)) (node (lf 7315267629) (lf 6376087579) (lf 12080021539) (lf 7315267629))) (node (node (lf 2751537159) (lf 8389107771) (lf 57731273498665) (lf 16912449622)) (node (lf 1237127) (lf 15369674949) (lf 139104127525053) (lf 1237127)) (node (lf 1026915284316102788) (lf 16040714383) (lf 3293509) (lf 1026915284316102788)) (node (lf 7449600047) (lf 8389402717) (lf 13087604776) (lf 7449600047))) (node (node (lf 11745239183) (lf 139101174472877) (lf 68726792429613) (lf 1032294)) (node (lf 270233571573268492) (lf 14564335753) (lf 17248821441) (lf 270233571573268492)) (node (lf 468396903785332744) (lf 15101206673) (lf 3260753) (lf 468396903785332744)) (node (lf 106114751783081) (lf 53332690001999) (lf 125356405981236) (lf 106114751783081))))) (node (node (node (node (lf 548869) (lf 106114751766697) (lf 12913288357932669026382) (lf 12080627764)) (node (lf 2951695242168969052168) (lf 69823350956091) (lf 15906676941) (lf 16912466044)) (node (lf 855771900466610318) (lf 1044953874766020744) (lf 3227907) (lf 855771900466610318)) (node (lf 128104447402149) (lf 5839151123) (lf 3309923) (lf 128104447402149))) (node (node (lf 4630585349) (lf 32988906012692) (lf 9445746397716005191840) (lf 15033172035)) (node (lf 10403094675) (lf 35738289045536) (lf 15906513073) (lf 10403094675)) (node (lf 12953329809) (lf 5436448837) (lf 3227941) (lf 12953329809)) (node (lf 876591) (lf 51682885648454) (lf 13087408144) (lf 876591))) (node (node (lf 4764917767) (lf 4228358203) (lf 1062977070777794724) (lf 125358553464916)) (node (lf 5704687637) (lf 811075) (lf 8389615707) (lf 5704687637)) (node (lf 55528894275589) (lf 5302181903) (lf 3326257) (lf 55528894275589)) (node (lf 12685025453) (lf 53332555817045) (lf 704547) (lf 12685025453))) (node (node (lf 9731907719) (lf 68723839311917) (lf 15638241449) (lf 15772418144)) (node (lf 2147663892) (lf 8412670172895966150788) (lf 1153060608667254972) (lf 2147663892)) (node (lf 10846892702916925472774) (lf 15101206735) (lf 3293511) (lf 10846892702916925472774)) (node (lf 16040452263) (lf 123709890978005) (lf 11275124776) (lf 16040452263)))) (node (node (node (lf 548883) (lf 11879686289) (lf 1843297) (lf 12885606464)) (node (lf 6493974569610265067656) (lf 12953575611) (lf 139104127590605) (lf 6493974569610265067656)) (node (lf 999903581216882830) (lf 876623) (lf 3326211) (lf 999903581216882830)) (node (lf 97318121808009) (lf 50583239802900) (lf 3342701) (lf 97318121808009))) (node (node (lf 9463472261) (lf 103915996881045) (lf 6913040483) (lf 835651)) (node (lf 3556941843) (lf 106115557105825) (lf 1071986469257216176) (lf 3556941843)) (node (lf 123158188531856) (lf 6241755205) (lf 3260711) (lf 123158188531856)) (node (lf 1532077) (lf 15101272277) (lf 125353990062096) (lf 1532077))) (node (node (lf 11208351879) (lf 12685107355) (lf 61029808136231) (lf 138552693194836)) (node (lf 98966046916740) (lf 55531042086981) (lf 2072701) (lf 98966046916740)) (node (lf 95119098552453) (lf 14966989007) (lf 3211583) (lf 95119098552453)) (node (lf 15906218149) (lf 6241869909) (lf 876579) (lf 15906218149))) (node (node (lf 11342585993) (lf 8389107765) (lf 909419) (lf 15301697636)) (node (lf 6107127827) (lf 12027664488512300269574) (lf 69827176546398) (lf 6107127827)) (node (lf 11745419399) (lf 14027448465) (lf 3244363) (lf 11745419399)) (node (lf 1450033) (lf 139103322218709) (lf 11275321384) (lf 1450033)))) (node (node (node (lf 1204359) (lf 7084346957107568115856) (lf 53332622934048) (lf 12885778496)) (node (lf 7674638256168252850312) (lf 1564859) (lf 69826438291503) (lf 7674638256168252850312)) (node (lf 794657) (lf 1679555) (lf 3326217) (lf 794657)) (node (lf 8560081976655523119240) (lf 120960776315076) (lf 3342703) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 103366241058964) (lf 59930162274341) (lf 1597547)) (node (lf 172037) (lf 9445602264933595545760) (lf 1007715) (lf 172037)) (node (lf 811043) (lf 14027432133) (lf 3195179) (lf 811043)) (node (lf 128655344124076) (lf 6241869907) (lf 138548129792016) (lf 128655344124076))) (node (node (lf 7305658333200028598407) (lf 4362575931) (lf 495453140528185382) (lf 835670)) (node (lf 5838659591) (lf 14295867589) (lf 68727664902204) (lf 5838659591)) (node (lf 125906229502117) (lf 13893165199) (lf 3178821) (lf 125906229502117)) (node (lf 7449485359) (lf 6510321749) (lf 98967321215016) (lf 7449485359))) (node (node (lf 112711552868493) (lf 139100906021045) (lf 1958123) (lf 876646)) (node (lf 119859250946194) (lf 14564335813) (lf 17249050849) (lf 119859250946194)) (node (lf 22542605918217) (lf 1843409) (lf 3178833) (lf 22542605918217)) (node (lf 35737416572945) (lf 1826911) (lf 116560312827956) (lf 35737416572945)))) (node (node (node (lf 1089541) (lf 11289668610479358230546) (lf 141302345474265) (lf 14227767363)) (node (lf 1812127763) (lf 35738356162593) (lf 131407344681134) (lf 1812127763)) (node (lf 4362346513) (lf 1925327) (lf 3277079) (lf 4362346513)) (node (lf 385069) (lf 990910679573102740) (lf 9663963152) (lf 385069))) (node (node (lf 2617319431) (lf 12416622761) (lf 486445941139210276) (lf 1032259)) (node (lf 5704425477) (lf 1597507) (lf 811059) (lf 5704425477)) (node (lf 29139809902597) (lf 6376005711) (lf 3326251) (lf 29139809902597)) (node (lf 4094009381) (lf 4501428942933745877018) (lf 12885426211) (lf 4094009381))) (node (node (lf 1140924421) (lf 35738221977645) (lf 7047274537) (lf 1032278)) (node (lf 2214780949) (lf 14295801989) (lf 140754468831452) (lf 2214780949)) (node (lf 1026919682631049348) (lf 1712209) (lf 3342661) (lf 1026919682631049348)) (node (lf 11879702695) (lf 68725718556749) (lf 116559507521576) (lf 11879702695))) (node (node (lf 13892722831) (lf 139100905971885) (lf 68726792233005) (lf 16912449643)) (node (lf 414348759649124364) (lf 1044953874766020804) (lf 141304157438144) (lf 414348759649124364)) (node (lf 468400752277372936) (lf 5839167571) (lf 3293521) (lf 468400752277372936)) (node (lf 11879702697) (lf 69825498701911) (lf 12080431156) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea2344c4c509e5 0x12e41c6468b86fe 0x12e4279468d89aa 0x102c20483248d1f) (w 0x1a4e26083a88d23 0x136234ac37f071d 0xb7c1cd4697898a 0x2e41134699819a)) (q (w 0x14ba34dc4c104c2 0x1214323452f8b26 0x4ac30d469d8c9e 0xa540db469f8cd2) (w 0x10bc228428f851e 0x1a862ce856c852b 0x1a8e2ec84670c25 0x13ba352c4850885))) (q (q (w 0x12e427746a7898a 0xe4a355c3a70d53 0xb5c1cb46ad87ae 0x1abe26284f085af) (w 0x5340a98671036d 0x1ace22d86608d63 0xaf2103c207036d 0x8407e46b58422)) (q (w 0x14f42c285728043 0x8ca35bc1ab0626 0xd2c35546b98196 0x9ec2714347868e) (w 0x1aae12984e28697 0x1aee07f80fd078a 0x14fe0d585110a7d 0x1af6149816d0475)))) (q (q (q (w 0x10f235fc37f0721 0xcdc18346c1897e 0x7140db4337860a 0x1b160b5823a8d87) (w 0x139a363c42f0879 0x132c27946c988f2 0x1b3624284aa8d97 0x6aa367c4c10721)) (q (w 0x82425a453d8a7a 0x1a3c1d446d1891a 0x11a4108819a8da7 0x1b5e0a0822a8dab) (w 0x1b661af80590611 0x11221e0c3c10819 0x1a842c846db85ba 0x4e40bd46a18626))) (q (q (w 0x1b7e2cc85068dbb 0x6da370c0110a72 0xf141ce46e384fe 0x1b8e13b86e28dcb) (w 0xc4c00886df0add 0x1b9e2cc856e8dbf 0xe9a374c25309ad 0x144428746eb87fe)) (q (w 0xe3425e84388a1f 0x1bb60a0817a8a23 0xe42377c4c509a9 0x31c1c746f1897a) (w 0x12aa37ac3d70de7 0x12ac24884b30392 0x1be61af841a8def 0x141e28485070021))))) (q (q (q (q (w 0x142611484c1071d 0x3aa37dc25309b1 0x14fc2cb46fd80c6 0x1c0606980e68dff) (w 0x6aa381c33109a9 0x12ec11346e18dc2 0x14e629c81aa8e0b 0xc4a383c4b70871)) (q (w 0x9cc0db456f8ade 0x1c2e25c84d88e13 0x8ca386c05901d9 0x304114470f8396) (w 0x1c4e25d84f28e23 0x4238ac3d30719 0xe3a280c5030a02 0xf5c20b450387ae))) (q (q (w 0x1c6608b84168e2f 0x39a38dc1270565 0x1c7e069871d8156 0x77424c82870dfd) (w 0x3b237fc4ef09e6 0x12ec26c4721817a 0x17ba392c2270e47 0x1062393c5e107fe)) (q (w 0xf5c34a47298222 0x422396c0c70e57 0x7dc154472f814e 0x1c2613c87088e63) (w 0xaa2399c2cd073d 0x1cde1348735822a 0x1ce611484bf0875 0x31c39dc3e30d29)))) (q (q (q (w 0xadc10087088e7b 0x724270473f8576 0x1d0603e80968393 0x1c223a1c3e3071d) (w 0x114a3a2c27b0d02 0x16742ac4747885e 0x13623a4c5790ab3 0x8c23a5c4c507c6)) (q (w 0x1ada0d7c1af02ba 0x10b23a6c495092e 0x180c348474f86e2 0x83414746918bea) (w 0xaea3a8c2b7057a 0x9e4384828f03be 0xaf4105828e8ea7 0x1f40f64755856e))) (q (q (w 0x1d4c147820103db 0x1d4e3aa82790e12 0x10f23abc3c50d2d 0x12142704759859a) (w 0x1b0e0f086c28eb7 0x1c22287c50f0021 0xa44384475d8406 0x8d23afc2bd0576)) (q (w 0xba41d3476182b2 0x1d961e286948ec7 0x432387c70f0469 0x1d9e14c823b03ca) (w 0x5723b4c42f08a9 0x8d41cd876b85ba 0x4ac14782ba8edb 0x1dc61f783988edf)))))) (q (q (q (q (q (w 0x1dce13e8275036d 0x19ea3bac2930475 0x1b9c2ad477784d2 0x1d42373c2d50626) (w 0xaf23aec75f0eba 0x8ca3afc279041a 0x7340ae477984f6 0x11dc24f41cd806a)) (q (w 0xbd616582f4893f 0x1242173c2c905cd 0x11b4241449188ea 0x120623684808907) (w 0x5a20b3c13302cd 0x4d410f41698266 0xb5616082d4843f 0xbc2177c2c305dd))) (q (q (w 0x11bc24d42f18586 0xb4e16082d28937 0x10c224cc46f0931 0x4c40a4443188e2) (w 0x52e098814a8293 0x72235ec0dd0d79 0x49c3aa41c984fe 0xd1e20283468ef7)) (q (w 0x1d4a3a6c46f0e99 0x14340084753824e 0x141628280108a1b 0x6aa008c50b0021) (w 0x14dc0d5450b8a6a 0x6ae29d81aa8a6b 0x87a29bc549043d 0x153410f453b8a96)))) (q (q (q (w 0x15262b58312843f 0xc4a2a5c56d0625 0x15cc189454d8ae2 0xc4e2ba83128ad7) (w 0x1582218c5870861 0x166c28545618b36 0x15262cd85488a17 0x162a28cc59d0a31)) (q (w 0x1674282456d8b3a 0x14d62ce85348a0b 0x149a2a5c59d0a95 0x166429645278b32) (w 0x156e2cc855a8a5b 0x14da2b2c5990ac9 0x164c2be45378b32 0x462c980108ae3))) (q (q (w 0x15320d5c5930355 0x1614291454d8b26 0x15762c2855c8a47 0x15fa2b3c5850acd) (w 0x161428645738b0a 0x15ae2c2856a8a1b 0x14ca2a9c5550aa5 0x155428b45338aaa)) (q (w 0x14762aa851c8a2f 0x722a3c5550a8d 0xc6c00e45558c72 0xb26164801c8637) (w 0x722bac5c30039 0xafc00e457d8c6e 0xb2e165801c857f 0x7218bc3170039))))) (q (q (q (q (w 0x177400e43218642 0x1616316801c8aff 0x722c3c6210039 0x18f400e458b8c16) (w 0x1666320801c8b27 0x722cdc6250039 0x18a400e459d8c62 0x17762fa801c8b87)) (q (w 0xc9200ec5a70039 0x54192401b8036 0x6600c8324802b 0x10c2192c2410d79) (w 0x12fc1144431826e 0x17d60a087388b4f 0x892305c141087d 0x1b82310c1410d82))) (q (q (w 0x4fc312c21b0432 0xc22314c22b044e 0x18b61bb846305ba 0xc1a318c2610551) (w 0x1ada31bc37708d2 0x10f423681bd0662 0x54411a46398876 0x19060a082248c7b)) (q (w 0x804360c2910575 0xe7239cc7550ee6 0x94c154477d859a 0x1e0601b82308eff) (w 0x7840db81af835e 0x1de415e82b70392 0x10ec25b84d483c3 0xe0c1c086de857b)))) (q (q (q (w 0x1b3e36782268703 0x58e0b181650dc1 0x8ca0f0c27b03c1 0x8040db41af835e) (w 0xfec36542018416 0xefe26583be8417 0x362365c0b701d9 0x5ea370c0110a3e)) (q (w 0xe3a3bcc1330262 0x2ec1c847838176 0x16ba3c3c2c10f0b 0xf5c20d4789824e) (w 0x1e3605880e68f17 0x1c023c7c4350985 0xfec20b47918222 0x8c23cac3c70f27))) (q (q (w 0x4e411b4797847a 0xf1c20b47998156 0x1e4e1e587928f37 0xb4a3cec1270b71) (w 0x1e7e21c843b0286 0x2b407f47a1896e 0x1e9613282a88f47 0x14323d3c3f305ad)) (q (w 0x6c2c547a9815a 0x16623d5c0150032 0x1eb634280150032 0xaca3d7c3c5071d) (w 0x172a3d8c293047a 0x1ece09881370876 0x10f411e81390461 0x1ed616082c70c56))))))) (q (q (q (q (q (q (w 0x11b423984d70cfd 0x1ee614982ba8f6f 0xb4a3ddc47309a9 0x1ef60c0843f00c2) (w 0x9743dfc4c909b1 0x7540eb84f08f83 0xb14160838c8f87 0x7540eb84f48f8b)) (q (w 0x3ac022817c8f8f 0x15b42a147c980ba 0x6f419581fb0906 0x15242c484828f97) (w 0x11b40de832b0f9b 0x1f3623687cc8f9f 0x142c2a047d1837a 0x15da3e9c1fb0a83))) (q (q (w 0x1e7a2bbc3650a92 0x15e42ac854b058e 0x6f424147d586ca 0xb4c287855e8faf) (w 0x8ca3ecc2c10056 0x1f7605587db847a 0x1f5c3ea84710f3d 0xd942bc85590ada)) (q (w 0x7b614c81ec8ab3 0x14e23eac4710875 0x13c23efc24b0a6e 0x151c18947e18932) (w 0x6ec236847b03f6 0xfec20084d50f86 0x130a3f1c4c50d2e 0x18cc16387d30492)))) (q (q (q (w 0x1f0c0dd82c50b82 0x92626286970fc6 0x15dc3ddc46d0f75 0x11ec1fd841b067e) (w 0x130a3f1c4c509aa 0x3c16385390a6e 0x1f8c12c82c50b82 0x13143e187bb0492)) (q (w 0x1ada124c6970376 0x147c06c800b04ba 0x182206cc09d0a9a 0x3b407580d90f6a) (w 0x884124806303ee 0xfec20d833f0f76 0x1a5c0dd82530f86 0x36626284d508f6))) (q (q (w 0x1efa124c1bb09b5 0x1d43d1451f84b2 0xd942bc85190a0a 0xd9228cc06100ba) (w 0x13522a6c5070af6 0x15e623d83270e0e 0x1152383c74906c9 0x74c3a34749808e)) (q (w 0x2fc07647a383ae 0x10bc21d47b580c2 0xe4c16783808f7f 0x11423f1c7c5071e) (w 0x1f9e1a187e58692 0x5723f4c27b0fb5 0x1143a447eb806e 0x50c015843c8e93))))) (q (q (q (q (w 0x151628385448fdb 0x10e23f7c32705a5 0x9ec11847f1885e 0x1fd634387f3847a) (w 0x10fe1978333087d 0x1fde2b780ad0a0d 0x1fe631d84f90c11 0x1e7e3cf838b0871)) (q (w 0x1f423fdc48d051d 0x16443f047fd8666 0x11c435b854b050e 0x10fc21d87bf096e) (w 0x1f5c29f858e8fc3 0x11bc27747ff88da 0x12dc277480188e6 0xf2c35b83410f3e))) (q (q (w 0xa1c3ff853f0abe 0x2ac11b8253054a 0x4e4098817901da 0x106419481f303e2) (w 0x82a401c8010246 0x1ff63ff87fd050e 0x10ec3df84b70dfd 0x10ea37fc8010ffa)) (q (w 0x13bc14384b70ffe 0xca437f834109ea 0x1264217879e8dff 0x156c14384cd09e2) (w 0x152c2b786b70b22 0xa1c26684f28f3f 0x1a1c27c861c8ffb 0x201e1998438900b)))) (q (q (q (w 0x5a2404c42f0e91 0xdec181480b8f7e 0x1b2e03086ca901b 0x100420c834109dd) (w 0x1f5623687d4901f 0x1612408c2870549 0x1e6407648138196 0xe3a40ac05d0f92)) (q (w 0x1612050c0b10142 0x205e00a801b0032 0x202a124c1bd0491 0x4f40e1817b0f92) (w 0x153c2a885350a5e 0x1e84407480b8ef2 0xf2c1ed856b0906 0x142c29e85570b12))) (q (q (w 0x91c405828d0ef2 0x157a3d0c2a70552 0x1efc3de81690a66 0x70c0bd843f0f92) (w 0x10fe15487a1027a 0x1e860a180610301 0x6023dec0cd0b25 0x1eaa3ccc0ed0f32)) (q (w 0xcac28847ab8c32 0x18c2a64511864e 0xe3c076838300ba 0x105c19f85110176) (w 0x1de43da87c50836 0x1fbc19387068a9b 0x10bc29681688e0f 0x1f5421e81d90a72)))))) (q (q (q (q (q (w 0x1f26153877902f6 0x1d41b2851d0b01 0xc2c1b2432d865a 0x3c429085710022) (w 0xcb407f809f077a 0x4e411b80ab01ce 0x18c38382650f92 0x94c123879900ba)) (q (w 0x1e843bc82a9054e 0x3fe20d8417067e 0x1202185c4cd09e1 0x1262196c56b0b1a) (w 0xf5420b43bd8b2e 0xae43fd84b48a3b 0x160612c88108ae3 0x1c1e0f881f30a79))) (q (q (w 0xa9c13382890d6d 0x160438382a90f33 0xf641e4880f0ad6 0x200c37f47c9898a) (w 0x7cc0f884610832 0x5e43cf80ec8dff 0x7c423087d10fc2 0x1bfc1da840103e6)) (q (w 0xa2421f46ff8f92 0x1f241ed86ff054e 0x183c32c86230b8e 0xa9a21fc38908c2) (w 0x3643cc46ff8512 0x171c34b851f0af2 0x106c19f86590c46 0x1954230841707f6)))) (q (q (q (w 0x10e421786568f33 0x7dc3e78559064e 0xcfc1fd879901fe 0x197c21f84170836) (w 0x118430786230712 0xcfc2bb40ff8caa 0x105c20d851103ee 0x197c3ca83d70a9a)) (q (w 0x196431180ff0c86 0x3fe32a84610c1e 0x6c00a80190b35 0x18c28c443f8cb6) (w 0x141c07680e7013e 0x171c3ed88150156 0x15bc3d082530c46 0xfec06c857908fa))) (q (q (w 0x105c20d869709aa 0x188c262880f07ba 0x118407f865f0cb2 0xa4c15a409f8caa) (w 0x1faa288c23d01b3 0x1fa43f985110392 0x27c32e84f904f6 0x27e08b817301fe)) (q (w 0x1db207fc5510519 0xa3634c80cb0e1e 0x1ada28cc16102f9 0x11ec26a454d8ffa) (w 0x85409382b88aa3 0xdec09385708ab3 0xfd22b8c4f9042a 0xcfc20b431d863a))))) (q (q (q (q (w 0xf2c1ed85768af3 0x1db61ee84168d33 0x1e6620083fb0add 0x1e7e342801b0f59) (w 0x1c223d6c3c5082d 0x1dec3a9873f03d6 0x80c0db41eb824e 0x99c154473f841a)) (q (w 0xcdc17383048ea7 0x1dee065839a866f 0xa9a3c0c7810465 0x1f9c20c47c98f46) (w 0x1f8602482ee8f9f 0x1a3623d82cf0d19 0x7e22bcc5790835 0xcf422845418a82))) (q (q (w 0x1f3e3e787e78682 0xe4a3f5c1f50551 0x114a3fdc2d1017e 0x98c26b48038926) (w 0x20462c484809017 0x25404b802f00f1 0x25608e8716805f 0x205620583670855)) (q (w 0xe9a40cc4f709bd 0x121426f481b87ee 0x1dcc39f86c0903b 0x111a40fc75104ea) (w 0x121c25a482188f2 0x209602a823a9047 0x1daa40fc4f9103d 0xd7c181476b85be)))) (q (q (q (w 0x14042ab82d4904f 0x8d4387815c9053 0xf7412986968e1f 0x20b608b87169057) (w 0x23a1a3c3470699 0x3dc0874035806a 0xebc16e8396811f 0x43e1bb84b481ef)) (q (w 0xaa21a6c12d0e71 0x10aa124c2670492 0xeec1c7473986ee 0x3041c843bb876a) (w 0x1ad2417c2c1058a 0xb143c248318486 0x131426148338582 0xe5c01c8398906b))) (q (q (w 0x20de08b841a8073 0x39a3e2c3d50f89 0x2ec35648398172 0x20ee08e84168d5b) (w 0x1afa04ac3ff0129 0x984113483d818e 0x21061be8428907f 0x118421e484389ee)) (q (w 0xb1416186ea908b 0x212608e82a4908f 0x20fa425c2690549 0xb741cd483f818e) (w 0xb040a08844909b 0x9bc1134845858e 0x1e1430f484f8172 0x21460fb82a68f0b)))))))) (q (q (q (q (q (q (q (w 0x108a429c4850889 0xf1438c485587ee 0x216608c82a690af 0xa9242dc82f0c3d) (w 0x217e134885d822a 0x3b2430c2110969 0x464154486380c6 0x219e205842490cb)) (q (w 0x20d2434c4fb0695 0x892435c2c7058a 0xd44256486d84c6 0x18cc2e0854090df) (w 0x3b436c841a8a83 0x98415246d9822e 0x21ce0ed849a90e3 0xb1416186eb0c7d))) (q (q (w 0xebc31348758c46 0x7bc318487590ea 0x13dc23186cc90ef 0x2ec35f46cd86ee) (w 0x21ee11f823290f3 0x21f611f81530469 0xb0416288750f09 0x21d603583008f0b)) (q (w 0x6400a801b0b0d 0x54c118487f8c9a 0x7f60fe82069103 0xbd2103c37f0755) (w 0xbfc1848355009a 0x221601d815a9107 0x114422a81db02cd 0x2d4064850e910f)))) (q (q (q (w 0x222e06580a89113 0x62397c0a50e5d 0x64a446c36706e2 0x89a447c0370062) (w 0x9b426c46258c4a 0x224e19e82f09123 0x116c2dd887d0b95 0x71c0c9487d88be)) (q (w 0x225e3ab839c912b 0x4d4261837f0b8d 0xbba44cc4c5026e 0x115424a8549070a) (w 0x155c2b085cd08a6 0x1ecc21e847b05a6 0x4cc23184c30b96 0x4c40058005026a))) (q (q (w 0x11642e785c1026e 0x18f2002c899098a 0x4743b6400b819a 0x152623485ba85df) (w 0xd92002c0050ba9 0x16342e685730f9e 0x4dc09184190906 0x4cc0be80630342)) (q (w 0x1ca20d0c4590262 0x68c2e8881f0f96 0x16fc11e85bf0ba6 0xffc03183310342) (w 0x1de40be843d0876 0x175423185cb013e 0x4c409984690b76 0x6860028459026e))))) (q (q (q (q (w 0x4c4099806302f9 0x174427d834d0b3e 0x173440184b08347 0x118c2e5843b08f2) (w 0x116409b81310266 0x1de40f7837709ee 0x172400285d308b2 0x1c32002c5490342)) (q (w 0xc40cc41a1822a 0x3742ba454982a2 0x39a2a4c5490ac3 0x8e42a4470d822a) (w 0x8e611f8005014a 0x17241ff81210831 0xd7c1bd83770b3e 0x11e42498211095e))) (q (q (w 0x4dc09987b308a6 0x140a985cb08b6 0x15262e685c70baa 0x8c438482910d89) (w 0x8e411f85d10a92 0x7bc02c819c8a93 0x1408a82a901da 0x94c2a485bf0156)) (q (w 0x8ea2a4c23f0462 0x1db60b587298532 0x9440b680a70ae9 0x1db40db82970476) (w 0x152401b822f029a 0x8e611f85d10472 0x17242e283af0731 0x1a5c1e283dd07c6)))) (q (q (q (w 0x94c2e886e30ba6 0x8ec06d85608a93 0x5442a4816b0532 0x8e411f8233046a) (w 0x152605d873a8473 0xe7211cc2390ba9 0x171434b83c50ed6 0x15863f485d30e96)) (q (w 0x94c2ea82350472 0x7b42cf47cb8466 0x7bc0fb81ed8926 0x1f2c2df877908a6) (w 0x8e42dd81370266 0x1f2e2e6887d035a 0x12bc18184410399 0xba42cf837b0126))) (q (q (w 0x5f422a81f700b2 0x4dc09881330ef2 0x15842df48038b76 0x94c11c80051006) (w 0x79c0f281df10fa 0x175411a8233035a 0x7b22b0c7cb0b9a 0x1de4229806303de)) (q (w 0x4dc09980d301d2 0x173422f85610156 0x7b639482390b76 0x115402c82e900ad) (w 0xba4406859e8f97 0x1640318803859a 0xdfc0be839108aa 0x117c09b81310266)))))) (q (q (q (q (q (w 0x3340658574901b 0x7b40b7880d0b8a 0x158405585cd0b8e 0x7b611c85bb000a) (w 0x34c04087cb01d9 0x5bc09b813301ce 0x3340658575022a 0x7b4055823d0b7e)) (q (w 0x20611c85bb08be 0x11540fb80591005 0xdfc3bc817d0722 0x4cc22f80810b8a) (w 0x16ec00281370262 0x2ac11e85bf0472 0x2062e385cd03da 0xdfc26184c50ba9))) (q (q (w 0x121416e85d30b8a 0xc0c23c87bf0b96 0x124c2cf837b095e 0x7bc0fb805905d2) (w 0x1de40be845508a6 0x4dc09881350266 0x16ec002887d0ac3 0x16fc2e380810472)) (q (w 0x2062e681ed047a 0x8e42dd845f0b99 0x15d635483a883db 0x15862df85610b99) (w 0xb3416e843d0b95 0xdfc2e283af0612 0x174a2dfc1370262 0x142b045c5906a)))) (q (q (q (w 0x172e11c85bb03da 0xde42df81a30b89 0x105a0d1c137026a 0x17343e784190d32) (w 0x13cc14282b30222 0x7bc2e785c1026e 0x4cc0be80630ef2 0x8e42dd81ed0262)) (q (w 0x2042e88709047a 0x1eb427241378baa 0x13141d485d301c6 0x17241ff81370972) (w 0x8f438485d50346 0x20400285d10b96 0x5f4031859f00b2 0x16ec0f681310266))) (q (q (w 0x209c20c42b38472 0x1e5c17480e30882 0x12e43d986eb0752 0x68c2e483ff026e) (w 0x174411e87090baa 0x167c02c8081000a 0x4c4099817d00c6 0x11e411c85bb03da)) (q (w 0x7b400285610566 0x135a002c2390b76 0x142e3408184d2 0x38e16686ac800b) (w 0x4ce26283ff09dd 0x220209bc3dd0835 0x3b20d1c24304e6 0x48420b41ed8226))))) (q (q (q (q (w 0xace16e839c8473 0x1b220a7c14f0339 0x4d4114444184a6 0x4c600285bd0262) (w 0x20ea09ac0ab0e65 0x2e4098456187fe 0x10b2002c0050b7a 0x1baa098c377075e)) (q (w 0x167e407833d0972 0x127a2ddc45b0ed1 0xd4625684b506a2 0x16f624583750969) (w 0x18b2218c2c70861 0x8fc31e45bf875e 0x171622d87468b83 0x1dc22e3c45b1011))) (q (q (w 0x116c3df45c9875e 0x17361ef868c8b97 0x15422e7c23d0eb9 0x13ec1a645518652) (w 0xc7618a831c869b 0x174622f84610cd9 0x174e2d7845b0b61 0xc4a2eac14d0fe5)) (q (w 0x10f2316c3c707a6 0x1ea2346c42f0282 0x1a32354c005016e 0x51c11446c988b6) (w 0x59402e817c8e67 0x1da600288288ebb 0x10b22b9c5730b19 0x3541d5477986f2)))) (q (q (q (w 0xddc21447a9870e 0x7e42a085448f67 0x19c440b4541800a 0xa9414387068a8b) (w 0x1aa411b82530552 0x1408a80ed0156 0x123413f84e68f97 0xddc1d784229007)) (q (w 0x203601f81669013 0x3b4075809d0fb1 0x3541d44817800a 0x35417586de904f) (w 0x1b7e002868b074e 0x101e2a58583080d 0x106a2c1c63f0d06 0x1c0c1c64829878a))) (q (q (w 0x6e40a5483587be 0x21f608d841a9077 0x10f421c81c10905 0x6c00e4881897a) (w 0x22662da8019002a 0x226e14982410475 0x1faa44ec0c10be9 0xb7c43a47eb823e)) (q (w 0x132c20184ee90eb 0x227e2b482f08997 0x1420184050d6d 0x106419484169143) (w 0x1d36002874c8653 0x58a314c0050c51 0x1431c4163800a 0x140600285008c73))))))) (q (q (q (q (q (q (w 0x1412008c0050021 0x141c04505800a 0x143e002850e8703 0x1432283c0050a0d) (w 0x1429e450d800a 0x14fe002853e8a7b 0x142a29cc0050a71 0x1429a450b800a)) (q (w 0x6ae00281aa8a6b 0x1b823f1c0050fc5 0x142a646e1800a 0x1ade00286b68a9b) (w 0x1c1a3efc0050fbd 0x143e94707800a 0x1fde00287f68fa7 0x1ffa3ecc0050fb1))) (q (q (w 0x1431247ff800a 0x1600288888c4b 0x1782444c50d0a79 0x120a451c6550282) (w 0x10bc346843b0662 0x140428948a58282 0x1434294451380ca 0x14b40b348a78292)) (q (w 0x642e148a98a72 0x22ae333801b002a 0x12b2456c50f0625 0x121425a48af88d2) (w 0x652459c3771163 0x181a45ac19b0066 0x136425d84c5044e 0x3fe0d580fe916f)))) (q (q (q (w 0x8c245cc1450449 0xfe42b748bb847e 0x75c24c48bd87fa 0xf8c063872483af) (w 0xe7c0188300917f 0x8fc005403185be 0x2306066839c8017 0x11d423b83770955)) (q (w 0x231610a85b49187 0xbc2463c50b0aad 0x1382464c56f0aca 0x18c46248cb88ea) (w 0x233616e8442918b 0x46c3c548cf88ea 0xc8c18c831f1156 0xd7c46188cf0c9a))) (q (q (w 0x226423a84770956 0xc64191831f042a 0x1f741c9411b88c6 0x221416e864d07aa) (w 0x1a042218445059a 0x13e425482b11156 0x11d40d8811b09fa 0x19c418c8323063e)) (q (w 0x1e2e1d7842a8237 0x6023eec0af0fb1 0x23142f548c3918a 0xc7c191843e918b) (w 0x8f430148d18632 0x7bc46281810282 0x234e08d85eb08ba 0x46c22e81ef1185))))) (q (q (q (q (w 0xebc33348c38bd6 0x1a5c39d83dd0c9a 0x8c411a82530156 0x1fcc34048d58272) (w 0x57246ac13911aa 0x235446148d78f02 0x1932461c68511a2 0x1a5c1e283e30072)) (q (w 0x6cc3c082530e8a 0x199c098864c8073 0x1a5c1e283dd07c6 0x1a0412982b1055e) (w 0xe40ae87f30462 0x46c21981b11186 0x23140c040398d0a 0x46c0a0845d03de))) (q (q (w 0x234c01c86030bd6 0x2e411540398422 0x24603c80908237 0x19e2157c50f113d) (w 0x221422140398072 0x11d40d882b1888a 0x9a44658680910b 0x18640f782a904a6)) (q (w 0x47430c489f8072 0x1ac422248c38072 0x11d40da81b30ce2 0x231608e82a68d63) (w 0x22e2465c115054d 0x234645488b984be 0x2162469c2130b69 0x234c01c861903de)))) (q (q (q (w 0xe408a861890b3 0xe430c81ef0552 0x8cc38f823a91a7 0xa741308603047e) (w 0x216414288d304a6 0xe7238fc0390c32 0x70c21d47598eb2 0x86c0b14859837e)) (q (w 0x143c2b448d38432 0xa8c14487de91ab 0x130c1c680b109a6 0x10f41bf86bf0382) (w 0x1934364842f0872 0xb3417082df0ce2 0x4c03582f50606 0x117c262846b063e))) (q (q (w 0x7bc01c86190cf2 0x21e432648d98cb6 0x111417348db875e 0x180a173c4750632) (w 0x233c338868d0f96 0x6040b2813905ce 0x236c183805902fe 0x7bc31a846b059a)) (q (w 0xe430c867908be 0x434142885e85cf 0xc0c17f808b083a 0xbd42aa80db05ce) (w 0x186432d8129063e 0x242173c8d90072 0x2364173806700f6 0x12ac27b86810252)))))) (q (q (q (q (q (w 0xc6423b866706fa 0x6cc0d8821708ea 0xb9e01c871f0bd6 0x1bac2dd838702c5) (w 0x15a20ec63508d6 0x15e033807b01ba 0x141c3a384970a71 0xbb42aa809b02c6)) (q (w 0x50c20e82e900ae 0x19c4217843d027a 0x18d423588cf05be 0x1ff40d981b1042e) (w 0x19e42f5845f07fe 0xe430c82e70e3e 0x254326441d859a 0xe430c82e7083a))) (q (q (w 0x158439786e4883b 0x23403583b10aaa 0xc0c02b82ff0116 0x6cc0d8821706f6) (w 0x103c191831f081a 0xe430c82e70e3e 0x23a02bc65b083a 0x1ec347808b850a)) (q (w 0xbd402986eb002e 0x10341ff805705d2 0xc8c18f81b50cb6 0x1c7c0d981b1042e) (w 0x1a14173840f0072 0x186408a889e80a7 0x14e02984a90072 0x15e025818b02e1)))) (q (q (q (w 0x11d40c681830889 0x48c44f408d80a6 0x242047c0390c32 0x23c33380918252) (w 0x15c18c83070952 0x4c0d8821706f6 0x6cc0b8804f00aa 0xa9a047c03900a6)) (q (w 0x199c20681230116 0xc7c0da808f075e 0xe430c81ef0646 0x5c40278051002e) (w 0x18da028c1b300a6 0x5841d785bb05d2 0x19e402981b300ae 0x22e028808d0ce2))) (q (q (w 0x23e24d853f0b2d 0x94c13088bb0c05 0x60c0f781230552 0x14c02880390c32) (w 0x1862028c08b0cce 0x180a045c03910ee 0xaa404582530462 0x47c0c1818903de)) (q (w 0x186402982130b6a 0xdf4048408b8072 0x13c01c821700ae 0x5c400981b10632) (w 0x199c02981b30116 0x17ac36e8444809f 0x5840f784750d62 0x221202bc43300a6))))) (q (q (q (q (w 0x15e2318057011a 0x15c22f808d0bd5 0x13b420b40578cf2 0x14fc2cb862d0936) (w 0xaa415381dd048e 0x17ac0bd813d1186 0x7bc31a846b0116 0x1d1c1a280510c9a)) (q (w 0x1864027845b0b76 0x19e402b86710072 0x135a01cc05302c2 0x1434298404f898a) (w 0x14e06087dc80a3 0x196a02bc117026d 0x484045c41907fe 0x12c41af837b0b6a))) (q (q (w 0x199c01c847508ee 0x11dc25883770d0a 0x4da046c03908ea 0xd7c1bd85b50242) (w 0x15bc1e484128123 0x5c631a846b0f32 0x11dc01c8091095d 0x1a0427e866708ea)) (q (w 0x892048c61909f2 0x125427741898432 0x2f4169418b8802 0x1f4a0c6c7110452) (w 0x1c843d081210f86 0x86410d850700c2 0x18d4235855b031a 0x8e20c6c1410d0a)))) (q (q (q (w 0x1e642b783650792 0x11f40c6857b02e2 0x1b242e5875d08f6 0x62c31a846b0282) (w 0x8c20b8c685098a 0x180c415823d11ae 0x19c42f5867902e2 0x24422c846308d2)) (q (w 0x13f427c86670d02 0x6c430c8685011a 0x2462858588811b 0x6020b8c50d0e0d) (w 0x221a09ec13d03e6 0x63621785c7074a 0xddc3338123026d 0x11a4257813786be))) (q (q (w 0x6ce01c847508ee 0x133c14d840f09fd 0x58c383817e836b 0x1fb431a846b0a1a) (w 0x3b409e85c7013a 0x8aa09ec42f01d6 0x58e13181410182 0x6c41d7887500f1)) (q (w 0xf341c740798632 0x11ac34986df01c2 0x1e320d8c37f0c6a 0x10142b5821f01aa) (w 0x58c26181b10806 0x1e432685cd06fe 0x26404b807b05ea 0x18c2da865b0252))))))))) (q (q (q (q (q (q (q (q (w 0x4f402c806100ba 0x18d4235831f0b02 0x10bc26285eb0072 0x2c407440798cf2) (w 0xb4421e416381aa 0xbb42dd41438286 0x1014189416582ca 0x199c08a80788363)) (q (w 0x1a1422c84630ce2 0x6d43338377095e 0xe423a84770366 0xdf42da4079811a) (w 0x6ce091811f0cce 0x11d423b81370961 0x1e604680790072 0x106409e80630d31))) (q (q (w 0x11ac1ff85610ffa 0x19c421787cf0c6a 0xe4257867908c6 0x196c091847508ee) (w 0x199c04686850bd6 0x4de03c868109ee 0x10c01483350fed 0x21c044817f01da)) (q (w 0xed420081f700c6 0xdec20d84190b6a 0x18d4235813706be 0x23409186850bd6) (w 0x1e434084f70cce 0xa422f86788053 0xddc25840298bd6 0xe423a84770052)))) (q (q (q (w 0x106c1e284de8087 0xd7c0d980430cce 0x11d423b80290962 0x1e4340808d0072) (w 0x12bc1af808a8053 0xe423a847708d2 0x13dc33381230d0a 0x1e401488af0d02)) (q (w 0xe423a8477011a 0xe6143830a8053 0x10e29a854f0515 0x1e607680610a19) (w 0x21e34580df0d29 0x22606a80d70a1d 0x21e1ea80870a39 0x192045c3dd0e31))) (q (q (w 0x9043dc408d8226 0x4f61ed841a826f 0x14f20d9c7eb00c9 0x20d20dac289050e) (w 0x4ec314421786fe 0xd14189421f8456 0xb9e08e83288473 0xc1e0ec81dd08a5)) (q (w 0x65a092c12510a1 0x35c074419782be 0x1cec2f6430b80ba 0xc7e08a87b48633) (w 0xaa4191c2650369 0x103646a8892866b 0x76412381bf0a79 0xaa40bf81810a1a))))) (q (q (q (q (w 0x37c07080d7054e 0x143c17683aa837f 0x201c1c6441d8112 0x14ec261446b859e) (w 0x6a623981a908eb 0x1d1c2dd83450935 0x165c3eb85cb02ea 0x1ff223bc7a30b1e)) (q (w 0x125429e83130806 0x172c0ba874708de 0x14342c784770fae 0x5940f881f3083a) (w 0x1f540bb874688ef 0xbac3f244a988de 0x6a4189851d8dbe 0x39c06a80890022))) (q (q (w 0x10bc0b28115079e 0xe3c19782c10442 0x14c61bf839105a2 0x19f43fe80f10d75) (w 0x210c04c83f700e6 0x442d885210252 0x35406b806309ee 0xf3c07380ed0cf6)) (q (w 0x198c1bb81150e86 0xe3c16083c50a62 0x1ce1bf839105a2 0x632290c11f00c9) (w 0x35436f85050a56 0x4541e780e70b8e 0xb0403985e90bce 0xe44168838f065e)))) (q (q (q (w 0x1f442e5407386fe 0xeac0bc83bb0686 0x11dc06a81630d16 0xb441c7832f0582) (w 0x15ba23bc37f0722 0x4428381a90a3a 0x874261401186fe 0xd0c2e5863909a2)) (q (w 0x58c34583ab02f2 0x11dc1e6801101aa 0xcbc160842f02ca 0xdfc1c882d1071e) (w 0x1dfc273447783e2 0x16427b80730946 0x4543a180ed0cf6 0x198c1bf838f078a))) (q (q (w 0x206c42140738a62 0xc0c2d882e90252 0x3b433d805900c6 0xf141bb81150e86) (w 0xdfc1c78391059a 0x1ce298866300e6 0x35406b87fd02e1 0x19dc1fb868b0cfa)) (q (w 0xd5c03d82f482e3 0x19ea251c303012e 0x5c4421851d8e76 0x11dc2d886630252) (w 0xf14110807303ee 0xe44168838f0582 0xddc1d8407386fe 0x3b20b8c3050606)))))) (q (q (q (q (q (w 0x6840b84477822a 0x4a421641a185d2 0x14c644983a6885b 0x42039c72b00e5) (w 0xf3c07380d501ae 0xe4419782c1022a 0x14ee217837f071e 0xe4416882210bce)) (q (w 0x6a2039c07306fe 0x2ec03941a988e2 0x155623e84d680e7 0xdfc2bdc3cf071d) (w 0x50c23580110176 0x354110837f085e 0x138a2cbc68b01ae 0xa2c0e886e309ee))) (q (q (w 0x16c6014861109ea 0x13342d888690cc5 0x1cc1eb867d09de 0x14142a7838f078a) (w 0xe4416882af068a 0x165c34580d501ae 0x165c28e837f074e 0x6040e981688b2f)) (q (w 0x2ec2cb45b182fa 0x169442186108b2f 0x1fcc01b80d08b6b 0xe242da85cd8fd2) (w 0x1cec30d45b5878a 0xde427e84288bd7 0x17ac3a185b70cd2 0x18c08884110b6a)))) (q (q (q (w 0x26c06a816301ce 0xe3c1dd83c50022 0x165c1fb80730442 0x10bc235814302ca) (w 0x18b20b1c0bb06fe 0x10441fe80e70112 0x3a22dac37f071e 0x17ae044850f00ba)) (q (w 0xbc2301c4050c39 0x17ac2b183ab0012 0x158e189854b0112 0xcbc1dd86170c06) (w 0x18661bf838f0722 0x18d63ea81390fe5 0x18d42b184050cf9 0xe3c19783bb0c32))) (q (q (w 0x14741bf839105a2 0x126024817c8a3b 0x165c0b180bb0a39 0x58e1bf878700e6) (w 0x14762f188690bd9 0x224008862d079a 0xe3c1c883c505a2 0x17a42ed822106fe)) (q (w 0x179c21780d701aa 0x10bc175846b0176 0xdfc34583a70bce 0x460b180730bb2) (w 0x16d42f188690631 0xe3c1c883c505a2 0x17642f485db06fe 0x2ec008807302c6))))) (q (q (q (q (w 0x1ce06a87688023 0xe9c0b1c2c301ae 0x13dc4584319865e 0x18442d2837908c6) (w 0x1ed430983d70226 0x9c016818103de 0xcbc06b80d50ed2 0xe441d382c3071e)) (q (w 0x186a235c68b06fe 0x113c30e846b0d4e 0x1da4013802d02fa 0x1a2c06b80d50c2a) (w 0xe4419783a70586 0x14e2235c37f071e 0x6040e9852d03e6 0x9c016817d0b62))) (q (q (w 0x35c40087fd0632 0xdfc18f83188a5b 0x165e26484d6863f 0xe3c1c8831f08d5) (w 0x5a218fc68b06fe 0x20ec0a5817f033e 0x1c1c0df41698b62 0x35406b850d0ffa)) (q (w 0x4405d831e82ff 0x6fe13d87b0833f 0x58418fc23d0ee9 0xc64013802d02fa) (w 0x1a2c069838f0722 0x440cf80bb06fe 0x11ae1608768833f 0x210c2d2461981aa)))) (q (q (q (w 0x1d0c08986110c36 0x4441e283f7022a 0xcbc30c87b50822 0xe3c00883910616) (w 0x58418f819f06fe 0x1864013802d02fa 0xcbc185801101a6 0x18d61bf838f0722)) (q (w 0x16cc1bc84630605 0x1044373866f0cca 0xd0c02c806100c6 0xeac07480e705d2) (w 0xb34160832f0c6a 0xdfc1c783910776 0x106a0cfc19f0022 0x18b41c685b3864e))) (q (q (w 0x67e05d819e8c6b 0x11dc31bc0270ed1 0x4434580d501ae 0xe3c1c8832f0bb6) (w 0x1b9a326c19f06fe 0xeac0748343004e 0x199e01380ec8cb7 0xe441c785b50822)) (q (w 0x6c42f7441186fe 0x3b401380890b6b 0x19341dd865b022a 0xcbc2f485db0022) (w 0x67c1bf838f0722 0x1a2c1dd865a8023 0xdfc1c78391065e 0xf5c3a1851c8c9b))))))) (q (q (q (q (q (q (w 0xe3c1e280110bb2 0xc4a008c19f06fe 0x2ec008419f8c6a 0x147636f86148023) (w 0xdfc1d382c30c2e 0xabc25483128c6b 0xcd415344a98586 0x19c63fe83358e0e)) (q (w 0x50433cc2610455 0x12a418786710c0e 0xf3c31a811501da 0x35c286838f065e) (w 0x3541d382c30bd6 0x1da41bf83910d16 0xb0c34580d701aa 0xe3c1c8832f074e))) (q (q (w 0x113c27a430f86fe 0xa8411586070a5a 0x8aa14fc3a7053e 0xa7c2f880fb81f6) (w 0xdfc1c8838f0d16 0xb43da817d0302 0xe4418782d1004e 0x5fc303429f86fe)) (q (w 0x30405f86010be2 0xe9c161868b053e 0x17720bfc01106fe 0x1b7c2ff429f8036) (w 0x1a2c06b8601079e 0xe3c19783a70586 0x120a187c37f0722 0x22740a0822b0386)))) (q (q (q (w 0xb0c044858f061e 0xe44197868b074e 0x1a2c18c837f071e 0x1cec1bf838f0722) (w 0x102414f430f8176 0xbc214835b00f6 0x137c2d1848f06f2 0x13ec15c827d0226)) (q (w 0x17ec2fe86050526 0x3ec03dc0290222 0x60439d81ef078a 0xe3c1c882d1005a) (w 0x7c05f80610f6a 0x441bf817f061e 0x101429d856282ff 0xeec30085f10c0e))) (q (q (w 0xe441c7832f0582 0x180c189429f86fe 0x11b410d85eb04c2 0x22740a087110456) (w 0xe4419782c10776 0xa7e14f837f071e 0xc2c30086190cb5 0xc2c039430f8582)) (q (w 0xe3c1c8832f0582 0x86c261407386fe 0x193431b847308e2 0x1ce187807301d2) (w 0xb041dd830b053e 0xdfc1c78391065e 0x1ca14fc01102fe 0xcbc16083bb0616))))) (q (q (q (q (w 0x1ce1bf838f0722 0x180404481b10c0d 0x44442085a2861f 0xc3c07480e700c6) (w 0xfdc2fd860509f6 0xcbc16083c50776 0xc3e1bf838f0722 0x21642f5858f0905)) (q (w 0x10d4388822b0436 0xb04187889d0282 0xdfc1c78391065e 0x4414f873b00e6) (w 0x17c2039c0bb02fe 0x1cec03d429f822a 0xf143da801f053e 0x6040f782d1071e))) (q (q (w 0xdfc05f8391005a 0x1ee03980610022 0xd2429584510b61 0x6040e986b70a6a) (w 0x114433b41d382fa 0x6ec0e9846f053f 0x1c4411584bf0432 0xb41d2818100f6)) (q (w 0xe441dd80e9065e 0x405f8061071e 0xdfc0bf8073000e 0xc4c19e8418800f) (w 0x2fc30080df0112 0xdfc1d382c30e56 0xb3c38a40738d16 0x1cac06f879b00e6)))) (q (q (q (w 0x1da2039c37f0d16 0x18b41c68415064e 0x14a4039816905d6 0x224282850d0a56) (w 0x1cac05f80df01c2 0x1a2c06b80d50c02 0x1bd41bf83a70586 0x2ec208407386fe)) (q (w 0x4403985f30c02 0xdfc00386f5000e 0x97c0a2822a800f 0x13d41dc823880e7) (w 0x1ee28681b509e6 0x30416880730112 0x38606b80d5065e 0x15ea0b1c32f02c5))) (q (q (w 0xdfc00385d70182 0x1b7c2f341698022 0xe3c19785e902d2 0x3041c882d101ae) (w 0x44345837f0bae 0x3ea0b4c0070bb6 0x18dc0768163005a 0xe9c06a80d702d2)) (q (w 0xe4419785db0d16 0xdfc2eb80c1071e 0x14820b1c0070022 0xeac07480e70082) (w 0x2320b4c5170112 0xeac07480e70082 0x101418985170112 0xb441dd838f065e)))))) (q (q (q (q (q (w 0x2361bf80c10722 0x175c2f485db0bde 0x5fe0b180070022 0x9c01680fb0e41) (w 0x3042ed80fb8112 0xeec0bf864d0b6a 0xcbc2f485db02c6 0x175c060838f0722)) (q (w 0x46008837f000e 0x77418985530515 0x5fe133855482c7 0x12d20e9c37705fd) (w 0x99e242823988c6 0x13ca03dc50f00f5 0x15ba123c4cd048e 0x111a187c3df079a))) (q (q (w 0x62218cc48508c6 0x7cc3d2418984b6 0xe44197876886b7 0x10402443b9871e) (w 0x11401e817c8093 0x1842022c0490756 0x19aa024c4f709f2 0x8aa1ddc61d09f6)) (q (w 0x6c209dc13b04d6 0x1fcc2fd41b18806 0x3f220ac6690c22 0xa40db407580ea) (w 0x6de014828e81fb 0x1bda147c0290e11 0xa43a844358052 0x12a601485ce8907)))) (q (q (q (w 0x1dba266c0290d85 0xa43b945178052 0x14a601486e28a43 0x78200ac0290029) (w 0xa43aa41e18052 0x80601482008a5b 0x6a00cc0290031 0xa42b8401b8052)) (q (w 0x7ae01481ea8a77 0x207a2a9c0290e7d 0xa41a645558052 0x7f601481fc869b) (w 0x12a2014c0291119 0x37411d456389fa 0x76c0ec86ae8ae3 0x1346268878e8af7))) (q (q (w 0x164a2dac4bb09ad 0xa400a85cf8036 0x1a014c37106ce 0x1074189400782e6) (w 0x17761bf878286e3 0x181a2f5c211026d 0x5ac14746038de6 0xa4c09582b68c33)) (q (w 0x18d613a81fc856f 0x15fe00a801b0afd 0x9d429081fd0d81 0x1d24443465b8d6a) (w 0x10de21b81488ce3 0x3ac28780410755 0xdfc09180b10112 0x89625d82248d03))))) (q (q (q (q (w 0x173a342c23f0021 0x14f22e7c0150032 0x1362346c25504be 0x7442944225844a) (w 0x119424284468d33 0x1ad606085fc8d63 0x1a0235dc469021d 0x11a40cd4681817e)) (q (w 0xed420346c18426 0x1a063408410880f 0x177202dc05b01d5 0x82407e4407880e) (w 0xc942c946c383fe 0x22ea36ec5ed0c36 0xa5c07e46e382a6 0x21a433546e58532))) (q (q (w 0x1a1c1e2860707ae 0x18d409b46f78c3a 0xeec09bc2b70256 0x1bdc06084110cd6) (w 0x17bc2ee861d0482 0x1524343863f000e 0xff4340862c8823 0x59c34c86e28c5b)) (q (w 0x14ac0c684570cea 0x35401385050cfa 0x3b41a1834901ae 0x454203839101ce) (w 0x17bc1bf83e10176 0x18b42a48687000e 0x6362ee863f0822 0x20fc25f84510cf9)))) (q (q (q (w 0xcbc20383430692 0x63430380c10722 0x17741bf84110c5a 0x9042f8418d8c7e) (w 0xb4428e44078d0a 0x138a208c37f0d46 0x11a425944578a52 0xb41dc451d86ee)) (q (w 0x15fe00c857e8c5b 0x18d6016825f114d 0x6140a98151066d 0x226c17487f5030e) (w 0x1a2c06983a7010e 0x1c2f7837f0712 0x21c1eb8602810f 0xdfc1c4866b0762))) (q (q (w 0x60c3d84087831a 0x4ac0b5828f0462 0x181c34580d31136 0x1cf400385ef0482) (w 0xada0c1c18d010e 0x60c34383bb0a42 0x1a2c069889b02d6 0x6341208087081e)) (q (w 0x21e30e80070bde 0xf3c07680270dbd 0xe441c7832f022a 0x18fc1bf867d0176) (w 0x21c0c6868b01ae 0x22419e8312810f 0x2fc20c87950652 0x1a2c16183ff01be)))))))) (q (q (q (q (q (q (q (w 0xdfc04386eb07fe 0x1b720c1c37f0a06 0x5ac18f80db0c7a 0x1c119827b0e8a) (w 0x9440b580fc830f 0x14720c6c1b71136 0xade10884691106 0x173405280a70319)) (q (w 0x1a7c13d83890baa 0x7f40538250831b 0x6fc13d81510b86 0x19a420a83250526) (w 0x61e0c3818d0ac6 0x63600881830a92 0x8ec06e80db0b15 0x21ec294816b0532))) (q (q (w 0xb441b841bf8b82 0x1854217843d059e 0x184c09c80d10136 0xe2437188bb0f02) (w 0x21c202840306fe 0x7fc447409b8c12 0xa6411d80a501a2 0xe2404d852902d6)) (q (w 0x5b42b8409b837e 0x63404d861a81a3 0x4da04dc5490022 0x636302813789f6) (w 0x4404d85fb0be2 0x4420385490306 0x130c22684308137 0x91c2cb824b09a2)))) (q (q (q (w 0x58a167c4c509de 0xe9c27783450582 0xd142b582cf06fe 0xe441d384ef0582) (w 0x1a2434a83df079a 0x58e043837f098a 0x441218183030d 0x61e04d80bb02c6)) (q (w 0x5ac053825101f9 0x1b94068823b0b16 0x6fc45d8781029a 0x14a437286c4866f) (w 0xcde069833704fe 0x2ec0b1861b0d16 0x26c0088187080e 0x2ec0b1818c830f))) (q (q (w 0x61c2fd85f1080e 0x26e00881830136 0x58e06d80dd0b85 0x199a0c1c1b90551) (w 0xc4c0b48187822a 0x1a541c882c1065e 0x26c003837f0176 0x5a604384050806)) (q (w 0x14a445d814d0dc9 0x9940d98476831b 0xb0c282807b0a2a 0x61c1bf83a7008e) (w 0x1a2c05d8695065e 0x1c043809b02d2 0x5a434580d510f2 0xa8a04dc83d00f7))))) (q (q (q (q (w 0x10a20b4c4f103ae 0x186a0c3c4f706d6 0xa8a0d9c4fd09ee 0xb421b41d78f86) (w 0x98c26b822b0382 0x23407d864c86e3 0xc4c1c5807b000e 0x21c2028403065e)) (q (w 0x2362ee809b0582 0x2d40648507061d 0xa2a07dc391071a 0x149c2a782cf06e2) (w 0xf34187854b0ad6 0x77426282170716 0x11c353834501f6 0x3ee1bf882f074e))) (q (q (w 0x91c05a80c91111 0x3ec34b838f1122 0xe9c353804703ba 0x1314344882f0d16) (w 0x1ec043800706fe 0xa7411540b5811a 0x18dc1dc80ed005a 0xb041bf80e101aa)) (q (w 0x1c4c023832f0716 0x1ec04380c9907e 0x234345837f074e 0x3b408985a481c3) (w 0x10440b8805900de 0xba416082cd0712 0x17aa07dc37f074e 0x5c6207869f0366)))) (q (q (q (w 0x11c07d8241026e 0x3841e7837f074e 0x2d404680070d16 0x38604d832f0716) (w 0x3ee45a815f0329 0xe9a0afc2970999 0x326345837f0192 0x148410884f90569)) (q (w 0x184412082930d8a 0x3241eb80d30cd2 0x38403d868b0136 0x21e043808d016a) (w 0x1ec043837f0de5 0x114c33b40118022 0x6a4297816700f7 0x21e238846f034e))) (q (q (w 0x23606a80b10e19 0x35c1d582ed0ced 0x23430b4087810e 0x1a541f1867f026e) (w 0xffc33280870162 0x11bc239837f09de 0x180434280070bd2 0x58403d40878022)) (q (w 0x1a0a03dc47108de 0x31c043c011010e 0x20340138050811b 0x114422982ed01d2) (w 0xa1411d867701a6 0x69c239868309e2 0x1ec319847108de 0x1c10d808d0722)))))) (q (q (q (q (q (w 0x21c23884730986 0x1a0a028c01106fe 0xe9414f407b89de 0x185c060846f0e1a) (w 0x17a423880510482 0x1ec0088087000e 0x1e008846f08e6 0x460a688950461)) (q (w 0x1b02028c2f50605 0x102c0c3407b80de 0x23624e84b0810f 0x111204dc4f71039) (w 0x111a05ac48508ca 0x75a064c48705b2 0x1d8c18240e18512 0x36c06e8592834f))) (q (q (w 0x24604884808353 0x1ada0d9c5310825 0xbac45641d7828a 0xb41c8421785da) (w 0x1b9a016c2290772 0xe3c001824787a6 0x91a001c02d0722 0x14340da402d8002)) (q (w 0x89c31a8710848f 0x18b4115428b8182 0x9411542978d9e 0x12340db82b4853f) (w 0x128a167c2410422 0x11e430542d980de 0x50421d430f89ce 0x48437e4371885e)))) (q (q (q (w 0xe3609088628717 0x14b415d82750401 0x17d2100c293024e 0x11221dcc22b0882) (w 0x15a2170c2e102b2 0xdfc1c781b3000a 0x178c2308660800b 0xeee0fe819a8367)) (q (w 0x154c08786f50cc5 0x1744242875b04ea 0x175a1e6c4590bce 0x10321e7c5fd08c2) (w 0x104c04e80c5008e 0xdfc1c786eb0d16 0x1792062c3d707fe 0x22cc2f144078eb6))) (q (q (w 0x18c0f6440d8bca 0x4de12081368823 0x99a20ac5d5036d 0x1e44362443186ee) (w 0x1d6c33044378cb6 0x14ec20885ae8883 0x30423084590eb6 0x1d6c1e7444d800e)) (q (w 0x2ac3f443cf82e6 0x11c6003844d079e 0xe3c251c3c50695 0x1c22683cf06fe) (w 0x1ebc3d943cf88e2 0x35c10f444d8256 0x5cc1bf83cc88e3 0x117c2ff800708be))))) (q (q (q (q (w 0xf361e7827b000e 0x1d6c2fe845b0189 0x31600388330e5a 0x139c043848b0afd) (w 0x154c12880f50eca 0x178c09582930572 0x362043c0c1079a 0x3d610880d98482)) (q (w 0xb3c0874087810e 0x21c2eb85fb0422 0xf340038459018a 0x31622d85e6810f) (w 0x105a087c007080e 0x43c41881110946 0x178c09584a8821f 0x43e1e68087021e))) (q (q (w 0x90c10884150569 0x21e043810f04a3 0x43e35f86670ed1 0xdfc08783e1071d) (w 0x19f21e7c0d701aa 0x3d420383e188b6 0x21e1e68087000e 0xfdc1bf844d0bc5)) (q (w 0x2ec1e680f507fe 0xf3c0734087810e 0x17ba160c6bf0582 0xad2043c087079a) (w 0x21a1e7c2110482 0x5ac07d408781ea 0x3140fe80f58482 0x3ee00384590866)))) (q (q (q (w 0x175c37a85530819 0x101e003845906fe 0xdfc206c7af1039 0x9040db8436889b) (w 0x9f429080fb080e 0xf3413d80bb04ea 0x87a043c4f9010e 0x117c30a40fb83a2)) (q (w 0x1c22d8614879b 0x11343094407810e 0x21c2f880c1080e 0x17640a98444886f) (w 0x101c3098485079a 0x10dc043800708b2 0x1241ff882c810f 0x21e2678087100a))) (q (q (w 0x521e6c2050e81 0x77c25644078812 0x111622e87be886f 0x1d3221bc1e7086d) (w 0x113627984ef050e 0x122e1b3840b0845 0xc1c7802d0721 0xb62b581b48007)) (q (w 0x322251c05d01d5 0x13dc2de40c988c6 0x10c627b8430895b 0x1ffa1c0c2c50701) (w 0xb0c15744cd837a 0x1346120865a855f 0x6fa279c2c31191 0xa6c0b841bf8fd2))))))) (q (q (q (q (q (q (w 0x85e161821682e3 0x2292167c4f9059d 0x11741b8450388ba 0x117613788be86e3) (w 0x108a0dfc23f037d 0x12ca296c40907d2 0x12aa297c369093a 0xf1427245319106)) (q (w 0x153e23186a48a77 0x15a607580590605 0x17922d2c5290465 0xe3a062c5d1018a) (w 0x198a29dc37f0a76 0x16f62f185af88be 0x117c33e45c1812a 0x1c122e8c5ef0b9b))) (q (q (w 0x13bc27a80c1053a 0x1bac19e83450832 0x13ca2eac37f07fe 0x11c00283d3078e) (w 0x1bac2ea837f0752 0x1512002c37f07fe 0x30400145dd8a5a 0x112c26584ef0976)) (q (w 0xdfc1ff86eb0baa 0x2540434003800e 0xd9e1b388668897 0x1a2eac0c5000d) (w 0x170400346038ba2 0x42a2e0c0870c06 0xd641428111049e 0xd7415182a901fa)))) (q (q (q (w 0x7bc0e381e3093e 0x11641bb84310956 0x1d6c12984f7090a 0x21c2ea85c109ee) (w 0xf8433a410b800e 0x17f422d85fe838f 0xd760e3800686b3 0x6c21f0c6b30cc5)) (q (w 0x68410383a70112 0xe3c166832f05a2 0xdfc1c480c10d7e 0x686417800708b2) (w 0x116c33b80050cc5 0xd740038359105e 0xc3304005810e 0x14417866d0cde))) (q (q (w 0x21c1ae800706b2 0x116c33b81a08007 0x1c1ac808706ba 0x1ecc1fb8712800b) (w 0xa2c14b8111053a 0xf1406b80d5021e 0x1afc1c7864d065e 0xdfc002866f0d6a)) (q (w 0xd64417810b02e6 0x13dc043835d000e 0x1cb433540038006 0x43e05d82c0800b) (w 0x1ac20d0c0050c0d 0x94c166822b0272 0x42c1bf853b0722 0x6c600180c7090a))))) (q (q (q (q (w 0x21c0d080950bf5 0x3742cc40958362 0x168c08c810e8343 0x2540d884310426) (w 0x42c04380030866 0x1c22583e08007 0xb3443c409586ba 0x25400181530d62)) (q (w 0x7a401740958216 0x34c2e9823b06fa 0x3b40748111023e 0x7fc256819b00b2) (w 0x8fc22c845702d6 0xe3c1e284f71006 0x254003837f0176 0x21e043810b0006))) (q (q (w 0xc04381530169 0x5041dc40038216 0x25610d8228810f 0x39a05ac0d501cd) (w 0x51c31240e981ae 0xe9a085c0730456 0x159c2b58893076e 0x6c61b68424821f)) (q (w 0x7a608982010b59 0x80615481790455 0x3ee12980fb0a41 0x1bfa103c345055d) (w 0xde4216421383e2 0x19ac2dc83ef075e 0xa5e130810a8517 0x17d214ec4f70cd5)))) (q (q (q (w 0xebc3bc42c188c2 0xdb608a85d886bb 0xede1f483f110fd 0x1fc086834f012d) (w 0x25e02082ae80ff 0xabe10882cf0969 0x14f2167c68d0215 0xefa1a7c25704ca)) (q (w 0x18921dcc403070a 0x10f21dfc22b028a 0x864113442d804e 0x97c0c1822a8897) (w 0x6400d82c88307 0xe9a12fc2e505c6 0x81a162c2c3058a 0x3ac1d6857500ba))) (q (q (w 0xb8e06b84a2840f 0x15d41a283850aed 0xffc1d6838b0752 0xe2e143870685cb) (w 0xea41d583fd012d 0x94c310409781d6 0x1884055877c8947 0x4d411544ad810e)) (q (w 0xef209ac1410c42 0x30c39943bd8a7e 0x14ee1b484b08187 0x90429fc7010d89) (w 0x14840db80b9022e 0x36610880d904fa 0x2e407380b908e1 0xa4c2ac85b888e3)))))) (q (q (q (w 0x11c22bac0b9071a 0x94c29081d1022e 0x1d622e0c63f0d06 0xf0408645d3897a) (w 0x1f603e807f020e 0xad203fc2f70965 0x8c2083c2110486 0x942086c243029a)) (q (w 0x1d6c0ae425184f6 0x11a403f41c98392 0x72203fc39d0732 0x8f43f985110f02) (w 0x1baa0e4c27b04a2 0xdc433142b58982 0xbde2fd85e30cc2 0xdc605c830b043d))) (q (q (w 0x12b21e0c2cd0c15 0x9c40b45d58d56 0xee4077850101f2 0x59419887cd0b12) (w 0x198c17b86c90a06 0x50408d826b0c4e 0x3be2fd85e30cc2 0xfbc35583ef0959)) (w 0x14840e8837081f3 0x9ae315866f04a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,1008875591602708533),(3,6980034645),(5,117110136447109),(8,6789217065776767615112),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(16,2213753418328215461893),(20,1135030815786934396),(22,2576128490155799620174094575067180),(23,62871669684270893737582734),(24,8117540287063663362181),(26,53198824209243672341971077),(28,69826370871355),(33,3910998008641085620268),(34,3837314625581896466439),(36,141304223498304),(39,69827377856572),(40,8560226112186577125510),(41,342311508388257798),(43,8389402704),(45,17593662578695),(57,454899300049461268),(58,5435873958800129803247055141994500),(60,122406174390864111850373126),(61,101166412513425),(62,554654568070324189892155941000),(63,77380034096424380750176404),(64,68727664902209),(67,633901772789241148365995319316),(68,1842020080779714564),(69,8389402718),(70,9445795929614452129967),(71,38085258972469627871150124),(72,32947139744644019507281964),(74,29139474219027),(75,252569087675446012425476915204),(77,139103590686940),(79,1026920227353051177),(80,50583239319571),(90,47830903455763),(97,55528894382085),(98,15302197353),(100,15369609380),(104,104465954054279),(108,9445872482559229435957),(112,572024227247915055),(113,13221240917),(116,47830903455751),(119,310374740667027571221509510349235663044686),(122,574473094121388438569734209705),(123,125909182677205),(124,633901772974199483114962985001),(125,5131927531704692757846335783337990),(126,12483674284),(127,4649056922773817245740),(131,9445602264933595521193),(133,2150185501824687082370019671310342),(134,869298094323638441),(135,551275048751903001356574278560723528859654),(141,4026966052),(146,436884902143926289),(152,1153045214430666912),(153,572025879535558743),(154,544758907138607916221928480809),(155,139103321989289),(157,29140078370836),(158,53331683287072),(161,3837377684775725506565),(164,10773348923201055662084),(165,10773348927599370608644),(167,70124486732196270763475077),(175,12819243173),(177,123155436830816),(178,463926292795170823),(179,1324083581899038726),(180,906210496653136089734894305340),(184,1135030814108885116),(191,563017030409134125),(193,292763115857379348),(195,9335065933273747808416),(196,68723436593188),(197,572024229798355023),(198,1139515721233318057),(203,4706083583113257583045430704406660),(207,8275485590897981956027835883208736),(208,83022926872702),(209,1031430430090764457),(211,70125667413868634723508306),(212,138548599619708),(213,1806001728584532012),(215,8412562077158187901096),(216,68010268698602297288294545),(217,1026943871617933408),(218,14905541226988472623148),(219,12953575596),(223,1139510222869659712),(227,15301853289),(228,140754468479157),(230,125355601207437),(233,1044958823105216708),(235,17614319690372888063741565640496234533),(240,633901773084789919550507647136),(244,77380587516749995966201889),(245,1153027619828441233),(246,1342316552),(254,106115355779241),(256,19647258416739891621822473),(259,2576118587844743040495169787019268),(261,69825498669118),(265,571992889958408224),(267,262474421489161483201370275844),(271,262463237818372264576912883718),(274,563000534983155748),(284,1153051262348558512),(291,2576128482901765028581510140182532),(292,563000535318634528),(296,1153060605781254313),(303,1031444175731146949),(307,1153060608197394608),(309,626466575771414900724795351081),(325,9445872493551460024336),(326,7969952807730374049939),(327,106115557138606),(330,495453140528439366),(331,262473816140708868510860869638),(334,141304223744096),(335,270245116042616837),(343,77380587552787039927107753),(344,8707908163810620702888),(345,125908847075476),(346,572010484829044787),(347,77379554463061318355656873),(350,4612172464368527310884),(351,80273342496835),(352,486444288650321940),(354,6308945987),(356,108311694327940),(357,109411205955716),(359,8194355953691415560143200380420102),(361,1459212463857246212),(362,1459221259950268420),(363,120960776315085),(364,70125372265985450637000849),(368,127558718234757),(369,47831507533831),(370,2576128492271751868416518164652054),(371,53332622811201),(375,68725987065921),(376,1468229558850871302),(378,13826056326),(387,468430992672546863),(389,47831507435527),(391,5192923322692562553955805833895977),(393,15053020595190753755202),(395,112709740839044),(396,139103590449316),(397,113809252466820),(398,138553499295951),(399,106115020144790),(400,120406322233476),(401,14905541226988472623165),(402,12953395335),(404,53332622811168),(406,269902968788186869195566759980),(410,122106193731489567393259552),(411,76471642469111448348393495),(419,38387453479846891496267846),(421,1153060607593291957),(422,1139534413736378513),(423,1819512527936528430),(424,1153051262549622958),(428,125356406022196),(429,35737148137504),(430,9445746396616023343249),(435,1013430876934627488),(438,105564390883361),(448,32039670540121858879045636),(453,122106193731489567728869417),(454,53329065574417),(475,9335065932723455115348),(477,70124818818631641123307656),(478,33551602663459632861003820),(479,2150185501824502583400235148558340),(480,7268503610982702424105),(486,936844940499099784),(487,1153027620231151785),(496,125359358812256),(515,1013432525530955909),(518,9445872502344801468436),(520,2751627281),(522,1139516821416091817),(526,123616465476733269268643844),(534,3837377684772436910085),(536,139103590686896),(538,77380550686333686760734924),(539,1153051262549614759),(543,119860593524822),(544,9445872499602934759520),(546,486445391383175204),(549,32989308690452),(550,2576168108166656024956687278940204),(555,1153060607593193646),(558,8389304373),(565,3689691126247949647876),(568,262469584900317699310612717600),(570,120897083408414749952999442),(571,4362240008),(576,1639370194458083372),(577,1153027620096901280),(581,1153045214430691535),(584,1135037413527748780),(588,1648378493358686254),(589,1648386740299874350),(591,16040706222),(593,6973337689753358082089),(596,140750441848992),(613,69826371084375),(614,4575283464424686755886),(616,1153060605781156000),(633,32040297760945562395926534),(640,1751936540138848260),(642,1769950938648330244),(643,1787965337157812228),(644,414377898519330836),(645,1751958533056086060),(646,1823994134176776196),(647,1842008532686258180),(648,1153027620096876720),(649,19948751844240868136501252),(651,9445746381770670342316),(652,752158315127275528),(654,1153052361591488681),(655,68725651284027),(656,139101174472878),(657,3318043),(659,3252517),(660,139100905971886),(662,9445872500154771898576),(663,1153049061848645807),(664,9445795942809195905220),(665,3350823),(666,1769972931565568044),(667,1787960941393371154),(668,1783483730447679532),(669,1153052362329940144),(670,1819512527466643500),(671,7010591506559674875924),(672,1176501089039917271056484411686916),(674,1026940575633997924),(675,3350833),(676,8389320789),(677,14499618272979467206722),(678,21103644601263457654040081686669410348),(679,16980418756),(680,563017030409265229),(681,12953534641),(682,139101174431904),(684,1153027620231151761),(685,3252549),(686,3318085),(688,572010485164728385),(689,123708011618464),(690,3252551),(691,3318087),(692,8560226107788529762326),(693,14942340130748496445506),(694,3219821),(695,14610298737421724516418),(696,104465954029703),(697,2990417),(698,77378373745294724756316201),(699,32039854998555396720312336),(700,53332488609824),(701,69827377356839),(702,80273342496875),(703,981897982156013608),(704,572025876515348512),(705,4649011904371877331020),(706,1026900988382969956),(707,954843394345042004),(709,864771401797632064),(713,1134987379439861884),(715,68726724984891),(716,80273342496894),(717,80273342496854),(718,80273342496870),(719,4685909891720273322016),(722,1139511872942620820),(723,54429382639636),(727,123152349528105),(728,88859885123832280323784710),(729,436899746557763616),(730,68726724984883),(733,56631627399206),(734,123156577460320),(735,125909182619784),(736,626455997522635591704048476201),(737,1008886589873487968),(738,60480052568102),(739,56631627014151),(740,139103322153108),(741,59380540940324),(742,8456577065),(743,1135026966690889852),(744,11275321449),(745,66498779058369931111981092),(746,633901772789732042377867468841),(750,5192923325111779756708510089969764),(757,140750441750688),(762,3984965149811403989012),(780,869298644079419559),(784,3837377668281373466665),(786,2150098844208105591415719610859524),(788,2150098844208105591415721020260358),(792,35737685065760),(796,17282012711237326575327518455906025508),(800,454896551270432809),(824,88859885128367218314510359),(828,35737684967444),(836,69827377741886),(837,51682885672982),(838,14905446628856040955950),(839,69825297276990),(840,1013432525396541492),(841,51682885394454),(843,69827377725500),(845,5570568245),(846,1067469668241670228),(847,1134995625105686592),(848,13540387581146570522690),(850,139103792046276),(851,69827377872990),(852,222655533981702),(853,140754468700221),(854,6510256196),(855,69827377872958),(859,262470492037476332793191841836),(860,959370087072440467),(861,1153051262079860905),(862,106115221495943),(863,47834460618772),(865,12483698857),(866,855785096015585430),(867,468430992873914404),(868,463926291520200745),(869,2751725573),(870,139104194699489),(872,9445872504002324045993),(873,572008835561537558),(874,869295894495019144),(875,454896551270359060),(876,8560262135479393812500),(877,127558718496932),(880,3173137230899041058820),(881,125906699329705),(882,1564844),(884,103912238432364),(886,3837377660034230853670),(887,69827377856604),(888,54431530385428),(892,114905475416096),(893,103912238432348),(897,563017029805252677),(899,14905446628855839596585),(901,68725651431484),(902,4362256404),(903,8412544059460069523588),(905,69825297104947),(907,53332622876704),(908,6510329948),(909,7121298999747529801873),(910,9999482902),(912,29139205685253),(913,68725651243059),(914,563000534983155732),(915,92365487071272),(916,101166815166614),(920,292766963879641105),(922,4362567728),(923,8389140528),(924,1153045214564909216),(930,869298644079460476),(931,495453140528439334),(933,69827377668156),(934,314470321470415540720478142508),(935,9445746396616225038496),(937,562985690770808864),(939,121504558719036),(940,66498779058369931112103972),(941,140754468774076),(942,468430988847120391),(943,9445602261634590810272),(944,1031425481885515909),(947,999900284091367574),(949,959375034069352613),(950,101166815191190),(952,1139534415280119956),(955,138545310736445),(957,972894630655205523),(960,103366442524805),(962,1777731),(964,1026926828717899792),(965,9445746397715535364256),(969,69825498669088),(971,106115490029732),(972,119688342092277903713206338),(974,106113677639696),(975,119860593524862),(976,468429889805295621),(977,468430992873758767),(979,139102718173389),(980,5839044627),(981,981897982156210240),(982,121502545199136),(983,121501739794452),(984,869298094323663008),(985,1153045214564941984),(986,46731995906053),(987,16912310332),(989,8389484636),(990,76170185763930494244798588),(992,8389361723),(993,69827176046639),(994,68725986992195),(995,69825296998447),(996,31435871794158843363450912),(999,3837386691975785865248),(1000,37480722203628425615786033),(1002,58830852235300),(1004,3099395315889445421062),(1005,106115490029716),(1007,32038858743756181790359570),(1008,1468220762757849127),(1009,262473817100029646078455365636),(1011,468430992672694351),(1012,139101174407316),(1013,35738154803217),(1015,1459212464192790532),(1016,486445941273698372),(1017,139101174407332),(1019,262470492037476332790708486148),(1020,141295566217280),(1021,55531511914501),(1022,69825297129531),(1024,8523702366),(1025,1153060607593193645),(1026,141295700901952),(1028,1153045214564942037),(1029,563017030878896181),(1031,572024229395554336),(1032,1747456585514975276),(1033,68916630846242718391238756),(1034,1153045214162182304),(1035,3099395315890183536646),(1036,139104060448988),(1038,140754468774108),(1040,1044961020786016365),(1041,9445777926760882086064),(1042,896320791800627335),(1043,51682885648403),(1044,121502545084448),(1051,6510313552),(1052,3557031958),(1055,46733606690866),(1056,9445746397716004733073),(1057,9335065933273747423377),(1058,55529833930793),(1059,69825498636355),(1060,53330676531260),(1061,68723839320096),(1062,125908578640020),(1063,8389042226),(1065,139103792046244),(1066,9445746396616225063007),(1067,14831853662),(1068,468429893160902701),(1069,14227628085),(1070,4362584124),(1071,8389140542),(1072,9445795942808658911401),(1073,22542136016913),(1074,35738154827793),(1076,1139534415548391605),(1077,69827377520690),(1078,562985691106394148),(1079,9445795942808726134960),(1080,35738289086496),(1081,1648386740299874343),(1085,103366241099924),(1086,53332488618001),(1087,981901280825409620),(1088,110016824845891427021455428),(1091,88859885128367218314510342),(1092,262463237744553761983627837444),(1093,959366236768223379),(1099,7859195762299617910844),(1100,981897982155816976),(1104,2576128491667288936085707345477676),(1105,1026913079789002789),(1108,32038674249289998237229062),(1109,1008926177124515936),(1112,9445872504003733618864),(1114,8560118009301034123397),(1115,810716658577932308),(1116,454899300049502253),(1117,103366241099940),(1118,119687567288493311217205314),(1120,990909029164687493),(1122,53330676531248),(1123,1463728156904374316),(1125,4362584112),(1126,129757943210197),(1128,17614319628469840621752187167046950918),(1129,2150190453584401461496005454520324),(1131,68915708522567426532245669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744256,get4 s2744256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc455849d0a75 0xab4290881d07d6 0xbde2198441090a 0x6dc15d811108e1) (w 0x17ec2f186650c4e 0x9d42a9827d04a6 0xbdc3ad852103a2 0x14842a9808c8577)) (q (w 0x8f446b408d84ea 0x110217bc27b0fe6 0x16b21b8c43304f6 0x7bc0fb84b106de) (w 0x1dc4088871c8773 0x11061f783af0262 0x2ac07680630515 0x18742f781150b92))) (q (q (w 0x12b629084e28517 0xbe40f382df032d 0xe641ce807f05f6 0x1fe2568211035a) (w 0x9040db81e90a7d 0x1fc05584ad035a 0xfcc455407f84a2 0x79e40e819787d6)) (q (w 0x122a0f4c52d0f3d 0xa02128c3ef075e 0x2064271824f091a 0x21a127c3ef0786) (w 0x29406742818172 0x2361b5808c85f3 0xac38380450a19 0x8ac26082190436)))) (q (q (q (w 0x5043ea86410c42 0x17042ba42fb88c2 0x1304468448d8c3a 0x98417d86308a07) (w 0x72430342fb823a 0x814017453b8c3a 0x7242ec402f835a 0x1e4c2b583348a7f)) (q (w 0x15d605b8088866b 0x143a2e0c34f0551 0x180e189857700be 0x2e407680b501d2) (w 0xffc20c83290f26 0x179c21787cf01d3 0x175c2f485db018a 0x14fe29f81170bde))) (q (q (w 0x105c3ec83c5061d 0x128a187c0030652 0x11404e830f0fb2 0x21c05585d30752) (w 0xc1948417078a 0x14ea04ec14108c2 0x123629f830f891a 0x2761ff81170139)) (q (w 0xc4c251c5750719 0x1e4c29dc7cf0aee 0x211c17285ff085e 0xffc20c83291002) (w 0x105c1e2834b08c2 0x14fc04e811707fe 0x1854217853a813b 0xca420c879305ca))))) (q (q (q (q (w 0xffc2308801108e 0x123408b809d0a7e 0x1e2405c838c813b 0x80c148826b0572) (w 0xffc20b83c5095a 0x19d430985e5022e 0x9ac0e485fc84d7 0x3ba04ec09d0c26)) (q (w 0x17541e281970676 0x178c00184cf0442 0x27433586610366 0x3bc0e485fa81df) (w 0xbea04ec09d0c22 0x3be04e85ef108a 0xd0419e82950cf9 0x15dc1a787308393))) (q (q (w 0xca41e581c90ad6 0x1a0c2308419082e 0x7260e8811d0c7e 0x11140bac1750b89) (w 0x126c15487d10cfa 0x152c2b58591069e 0x9ae0e8863f0d06 0xcac21c842f0cf9)) (q (w 0x9ac1ed841b064e 0x11840e483fd07f2 0xc1c1a741c9823a 0x15dc0fb81250552) (w 0x10e2092c11d0ad6 0x10bc09283270656 0xfe4092c67d08c2 0xf1420b841b07fa)))) (q (q (q (w 0x181c08e81c908ae 0x3bc2f786830c7e 0x75a077c09d099e 0x179c21785cb0f9e) (w 0xaa414484cd018a 0x133c1308793054a 0xca43fe8801108e 0x88c2e541c987fe)) (q (w 0x75e154810b099a 0x211c17d811d0391 0x88e13287ea8393 0x9ae2cf85770d6e) (w 0xca41e2845703a2 0x4743c98419082e 0x1ff440088470bae 0x167c19a42fb87fe))) (q (q (w 0x200442384190652 0x72417d83ff0ffa 0x3be04e80ef023a 0x1e4c15481f70aed) (w 0x1064194859f04c2 0x4742f2862b0cde 0x1e4c13541c987fe 0xffc3fe84190652)) (q (w 0x19bc22b81d104d7 0x7242fe811d0c56 0x47433a83ff0f5a 0x1e2077c09d01de) (w 0x170203cc6a9016a 0x35c10341c98e0e 0x1e4004800102ca 0x18e2000c7fd0392)))))) (q (q (q (q (q (w 0xa9414384ed02ea 0x16ea004c42f0552 0x3b42e583a502ee 0x139c354847901ce) (w 0x5940048253069e 0x1e60008403080a 0x198a0bac2df1181 0x17ec22b81d100f2)) (q (w 0x178c33286270baa 0x19ac04e86610366 0xe94073407981de 0x5de0b282950d52) (w 0x3b415381790c71 0xd3c0bb86a909da 0x10bc0b2800904ae 0x84c00084030cc6))) (q (q (w 0x189c03c81970676 0x19840d985e30cca 0x454077866b013a 0x215c40e4009813a) (w 0x242f7807987fe 0x27403c830e813b 0xd7c11c40798012 0x984154841b03de)) (q (w 0x20741e28485023a 0x3be24e8528813b 0xaa40f786f90961 0x1214303879f01de) (w 0x94c1f983eb078a 0x4743ad881d013a 0x1e440e83c50ac2 0xdc415d40798012)))) (q (q (q (w 0x3f204ec0790012 0x207400440ef840a 0x189c109847082ef 0x17ec08a82530cca) (w 0xba0bcc6110bc6 0x44408c85ad06de 0x12741dc80830552 0xfcc0cb81790a52)) (q (w 0x24242825302ee 0x19ac04e86110bc6 0x26004875b00f2 0x3a2017c0b30a1d) (w 0xffc03cc4190b3e 0x1e4c2cf856a8107 0x7cc0da84190652 0x2761ff82a9054a))) (q (q (w 0x1762059c1410235 0x5de207800909f2 0x47415483231189 0xa243e388c482f3) (w 0x176c2f7872704d6 0x3b20d9c11d0bd2 0x5da010c0b70042 0x128c2bb41778366)) (q (w 0x10642cf831305ca 0xffc08b87930652 0x13e43fc88050c2e 0x5dc2078009099e) (w 0x72603080888367 0x39c075805d0fed 0x167c20c42058112 0x8e64008682840f))))) (q (q (q (q (w 0x2202102c2050625 0x2242af858f0fde 0x81419e83a7075a 0x106411c83cb0d96) (w 0x11841628329082e 0x49420d42bb823a 0x1a0c365820507b6 0xffc1fe83f90c7e)) (q (w 0x5dc00184cf0576 0x1532092c1b3023a 0x81c13282130f26 0x5dc08e83ff013a) (w 0x19d4315866f0366 0xffc1034177824a 0x5dc1ff82e6840b 0x49609281b30cea))) (q (q (w 0x1a3c27781dd0931 0x11c27941778972 0x105a0d9c3a70752 0x110a132c3f90796) (w 0xb742a742bb88c6 0x15a2092c12505cb 0x2332173c2e9074a 0x13e443042fb88b2)) (q (w 0xd7c414881c861f 0x121423284f9061e 0xbe05e802e8647 0xeb419e83cb0fed) (w 0xc9e20c84170652 0xc9c45e83630279 0x141c282851500ca 0x362011c023015a)))) (q (q (q (w 0x494267861d100a 0x12b436880f480cb 0xc8c27c821108d2 0x119c16e830281b3) (w 0x12f41d084508647 0xe1c05e8512864f 0xb141d480e701d6 0x1fda19ac3ad05da)) (q (w 0xea40738385017a 0x1921b1c329058a 0x1e6162823900f2 0x105c1af83c501b1) (w 0x1e42f881250832 0xd84020836280f3 0x106419a80eb075a 0x15dc02f821681b3))) (q (q (w 0xbac05c826501da 0xeb40208022866b 0x8e16280eb01ce 0xd8639081470859) (w 0x8e406c80d50669 0x1064194812502e6 0x36634d83a7058a 0x9ac2b587c702f1)) (q (w 0x81419482c504ca 0x8e406c860702f3 0xa2424c407980f2 0x19f206cc20b0996) (w 0x1e433b85ff0106 0x169c3384079858a 0x3b41d28089004a 0x1072041c53301ce))))))) (q (q (q (q (q (q (w 0x20e04180bd015e 0x1e41ff80650c0d 0x214012854080cb 0x754125821b01ae) (w 0x89c07380ed0306 0x98405c88490456 0x21cc22a40258c62 0x20c25e83a1064e)) (q (w 0x20e2a583130b22 0x18fc04180250279 0xffc09281730d06 0x19403c83f907fa) (w 0x19f403c83ff0c0e 0x41a012c07907fe 0x19613d841509f2 0x39203cc23f066d))) (q (q (w 0x66c10b8059016e 0xea41c38469075a 0x14a4361816b0107 0x19403c823f04ee) (w 0x138c25284e4810b 0x32c2c5816d0106 0x1e4c03c808510f6 0x2c11f80650c3a)) (q (w 0xf141948125004a 0x14a203cc239082e 0x94c42482850d8a 0x1b8c2c24083847e) (w 0x12942e5819b02da 0x139402c84790942 0x32c09c80ed09c6 0x20c43d82310156)))) (q (q (q (w 0x34c042c23f0016 0x8e420b8023078a 0x94092817300f2 0xc94065859880f3) (w 0x2de30e800b037e 0x342072c0db0341 0x53418d81078dca 0x21ec118879f0196)) (q (w 0x21404183eb07e6 0x2dc11f800b01ca 0x94092807907fe 0x32c192859c80f3) (w 0x1e400586150fd2 0x19f2012c125004a 0x1e4012823902f2 0x941ff867c804b))) (q (q (w 0x1b52012c11700f2 0x8e40744079886e 0xc62041c3ff040e 0x3640d9408585ba) (w 0x35c087859502ee 0x158401184190652 0x184a011c20507fe 0x20a05bc61508b6)) (q (w 0x444041c3ff058a 0x9042aa8359038e 0x9409280b700ca 0x19424288cc80cb) (w 0x71a032c02508b2 0x9409183590106 0x4143b3408380ca 0x36c05485a50d8a))))) (q (q (q (q (w 0x1b92054c23f0196 0x161406880690022 0x8fc03d812f0152 0x204c2d240118016) (w 0x2c11f816b02da 0x19dc01140118022 0x71c008845b0c5e 0x5cc20781230106)) (q (w 0x19414d8025024a 0x8e05c86788023 0x4424282fb0049 0x1404319850a8023) (w 0x86c06b81490a4a 0x60c11581d50432 0xaa4152822701ce 0x3b2012c2610172))) (q (q (w 0x2e40128065853e 0x3e42f8402584c2 0x1aa41c5407b8c26 0x45407682a50552) (w 0x1aa405a850c8107 0xaa414387070153 0x21206cc115054a 0x5943ae86610272)) (q (w 0x2a41a740858022 0x454365821301b2 0x16f4024829d010a 0x199433180090bc6) (w 0x1ea004c0110c4e 0x4ac2ec407b89ee 0x214095807a810b 0xfbc27b8131018a)))) (q (q (q (w 0x118c298407b8012 0x1eaa074c48505ba 0xbdc245852d0f4e 0x3a41f7807b1006) (w 0x2427b83af06ee 0x3e61d787a680f7 0x13dc245852d0afd 0x14b40008544820b)) (q (w 0x84c16282390916 0xa6c07c81050516 0x4441fb80e900f6 0xebc1bb81311012) (w 0x4400483ef09ee 0x26354834e8003 0x136184804d05fd 0x4c203dc11110c5))) (q (q (w 0x137415740e98256 0x65c2348369096a 0x4308821100fe 0x3a203fc0110092) (w 0x1fc1f780110092 0x14b424587aa820b 0xfbc07c8377075e 0x1fc08280110092)) (q (w 0x14ac10d850480ff 0xc1c27581670986 0x43e27b824e820b 0x2342092c0110cd5) (w 0xa5427782ed0976 0x4be14482870e8e 0xeb41d385c70a05 0x2f4039413d889e)))))) (q (q (q (q (q (w 0xc9c17681051152 0x10bc2768747052a 0x1692039c289050e 0x58c2e186c50196) (w 0x41611f800b01a2 0x115417680b9052d 0x17ec039812f027a 0xa141438289020a)) (q (w 0x10bc332862702e6 0x35444440738022 0x1b4c24b88b90b8e 0x52627a87fd0e26) (w 0x5220b3c11510e1 0x632061c7130186 0x17ea082c1050532 0x494039810502ce))) (q (q (w 0x7a2039c0110cc2 0x9441d780f906ee 0x403f807309ee 0xe1c45c8246824b) (w 0x75a0a4c3a90d26 0x37c21e85cb0662 0x6d434682cf028a 0x3541d1850d0986)) (q (w 0x4f422a82ed0292 0x10bc400812f09d2 0xb12097c289050e 0x4f61bb878510aa) (w 0x4441628361025d 0x10bc404813107ee 0x30e40080c2825f 0x22620a2c6ab0549)))) (q (q (q (w 0x61c2148375021e 0x514088811f1086 0xfbc14d80c307ee 0x133c097822109ee) (w 0x30e1f784f7027a 0x1a4411f86c508ad 0x110407c880901a6 0x43e14284f707de)) (q (w 0xa9c24981ef0a39 0x4c41fb811109ea 0x5cc061810f1012 0x403984f707de) (w 0x1772061c07f024a 0xebc07c83770916 0x30c087c4f707de 0x1ce03f800100e6))) (q (q (w 0x1cc1f0845b021d 0xbb41d640738022 0xe1c413407f81ae 0x43e0b685c28187) (w 0x9208fc1070b31 0x4960b98025822a 0x79a04dc3ef0135 0x124108830f10de)) (q (w 0x443088465090a 0x12421981248093 0x12408285fa8093 0x4039809b0022) (w 0x198c09b80008093 0x19f2039c0490022 0x35c085409b8092 0x2e413088390512))))) (q (q (q (q (w 0x18bc082c11502ce 0x185404d866d0cee 0x167204dc04900e6 0x22ec065814d020e) (w 0x8fc3b685290b4a 0x1722083c0d30016 0x17fc083870d0156 0x403986150136)) (q (w 0x3dc00880490cc6 0x44024866307de 0x20c06b80ea8003 0x3343b04011822a) (w 0x180440586168093 0x20e23c880a80e7 0x26e20483e70849 0xe9a083c40b0361))) (q (q (w 0x42e3f3833f097a 0x154a092c4fd0bd5 0x1d7c241851704e6 0xfa41bb8422825f) (w 0x1834000860e8263 0x51612086c4827b 0x4c609883af0c85 0x44408988410b51)) (q (w 0x59e1f487b28293 0x41413082010049 0x19440b3812b0c1a 0x17dc05c814901da) (w 0x4c4000864b0c3e 0x4041e1410587d2 0x40611f86e50d8a 0x14a413f80630bbe)))) (q (q (q (w 0x4a42d483e909c6 0x442ef41498002 0x94c0a481010ca2 0x14a430f864b04fe) (w 0x1ecc1f484e30002 0xfa40828869027a 0xf407640118262 0x17dc00185f88203)) (q (w 0x17407d84e2820b 0x17e405c862301da 0x1024420405d8696 0x13ec02e81130b56) (w 0x1024008405d87d2 0x178432c805c8023 0x17609584fb09a2 0x13ec02e80030021))) (q (q (w 0x1e8446986ec80bb 0xa4c12982b903de 0x8ac114813b0c92 0x192c30f81410172) (w 0x3ee00085df08c2 0x4c6268823d03c1 0x191a0a4c0010bed 0x4c40a4800101f6)) (q (w 0x23207dc4fb09a2 0xedc27d875b090a 0x13ec07d881d01f6 0x1d6a046c12b0002) (w 0x190a07dc27b09f6 0x4c6046886907de 0x178432a84610501 0x190c27d83ef0bf2)))))))) (q (q (q (q (q (q (q (w 0x190a098c08d0262 0x13ec1284149811a 0x10fc24784de82cf 0x4c40a483ef02ce) (w 0x4dc046805d09f6 0xaac362852080bb 0x1fa42fc408d8482 0x30600180ab0182)) (q (w 0xd340f0807b0b55 0x178427d823d01f6 0x17400180c1026e 0x195410a88b080f7) (w 0x99a07dc45908c2 0xab42704131842a 0x13ec1bc81308293 0x30407680630b56))) (q (q (w 0x17400181370bc2 0x3041e285088263 0x17e409b81311146 0x21c02e800300f6) (w 0xde407d81310caa 0x13ec07680630b56 0x17e406081370bc2 0x21e02e800300f6)) (q (w 0x89c26087af09bd 0x4440a482b904a6 0x44c2d5834d0526 0x1ec2fc80c109f6) (w 0x21e043805d0006 0x178416084850ca9 0x11e403d85f9026e 0x17400180870182)))) (q (q (q (w 0x10fc001887e80bb 0x3b401e87e280f7 0x136a043c7fb01ce 0xa0a060c25308f2) (w 0xe02079c88b01e6 0xe4c1c7803d004e 0x115207dc0e701da 0x171c075803f0082)) (q (w 0x106003860e807f 0x111a075c12b0249 0x89c09c84bb0106 0x1912041c2630456) (w 0x8ca092c0030002 0x412098c243051e 0x136a082c5f90002 0xd0c35b4137878a))) (q (q (w 0x59e1c1838e8293 0xe3a0b9c3ed0e9d 0xf7437741778e16 0x114c3f0845082f3) (w 0x5de05d8176830f 0x109a0c6c3e304a6 0x2fc286419787ce 0x15940c341a18162)) (q (w 0x88406741878f32 0x9bc05c87248363 0x10bc18387c88367 0x75e3918640837f) (w 0x1b1a0f0c12b1029 0x2620f3c67d038e 0x19d2049c0930206 0x9bc115410383ce))))) (q (q (q (q (w 0xa540ed808e83cf 0xaa2047c42f08aa 0x16620e1c1c3037a 0x3920edc6b902da) (w 0x2b43ec41e982a2 0x158c335420181ce 0x11ec1008111022e 0x19f4081844502ca)) (q (w 0x7a42f780d30272 0x197c32880010d0e 0x56407241038cea 0x2e40f341038206) (w 0x1a1c0f3c13902b3 0x7a6303865f0002 0x16e2081c6510206 0xe6c1d7806300fa))) (q (q (w 0x72c117828f0ed6 0x5f40f780590f62 0x8ec2e8816102f6 0x7a411e81390526) (w 0x18c3ce41cb8bde 0x81e08880ed0403 0x8ec0b0820102f9 0x81c05587db0556)) (q (w 0x4e42f781cb0ba2 0x76a0e5c1e9047a 0x6dc362823b051e 0x8f40e5814d02a2) (w 0x40e328810303d2 0x4da0e5c3310fb1 0x1a1a09bc2b304a6 0x32c08f41db84d2)))) (q (q (q (w 0x12fc3ac411f847e 0x21ec12984d9078a 0x12ec3438607023e 0x5440e3865f0002) (w 0x10cc09c8607029a 0x35c02d81f883d3 0x14f429a850d0a86 0x16e15482a503aa)) (q (w 0xeac1a183b50b05 0x37e09180df0d26 0x8ac11280bd00b6 0x7a4131821b0432) (w 0x4e431f86830bde 0x187432f80010d0e 0x92c46341e98982 0xa8c3d082d303b2))) (q (q (w 0x874280420182f6 0x81e16985570a16 0x81c030802b08ed 0x197c022863f0d06) (w 0x1304081861d0272 0x10f4341820103e2 0x40c30e8461097e 0x11ec0f482690272)) (q (w 0x1944000868708fa 0xae081861d0cbe 0x232c12581d901fd 0x18609c868302f6) (w 0x142c12c824b10b9 0x1a1c34184810b12 0x187432f86510002 0xeaa0ecc02b0206)))))) (q (q (q (q (q (w 0x118c06a80c305ce 0xa8429b82dd06f6 0x147c26c853904c6 0x7c42dc81d90666) (w 0x1a1c341806103ee 0x40c30e865f0002 0x19d42e684c10976 0x19aa030c6510056)) (q (w 0x60409180590b7e 0x173403081f30386 0x40c30e86510272 0x37a030c02b0cea) (w 0x75407f40df8982 0x37c0e182a9054a 0x86411582250666 0x17bc0a9860704c6))) (q (q (w 0x1a0c015867500c2 0x194400086870272 0x204081861d0cbe 0x194400086870976) (w 0xae081861d0cbe 0x40c30e800103b5 0x187439a86510cbe 0x174c02240618206)) (q (w 0x1162b685050902 0x26421780590b61 0x10cc2e981cd0986 0x14ac354858d0902) (w 0x1d409c80ab008a 0x28a022c5070a36 0x11406a8387015a 0x1744094837d05c6)))) (q (q (q (w 0xf1419983dd0cd6 0x147c2648597049a 0x7cc36585b901fe 0x18fc34185ef03ee) (w 0x45415281d503de 0x116000868704d2 0x3942cc80f310f5 0x5340a880d1023e)) (q (w 0xa941428045047e 0x181c030811504d2 0x40c30e802b10da 0x197c00086870272) (w 0x9a4432402b8ca2 0x652030c1f7008b 0xe6203ac2430422 0x4c06740818196))) (q (q (w 0x124c1bb84348133 0x1a9c1fb87388147 0x5cc05181050c0a 0x175c22f80070bee) (w 0x17dc1d785ff020a 0x17fc2eb845f000e 0x1a9c1fb878a8147 0x1c2fb81050c0a)) (q (w 0x175c22f84ab0926 0xf143488428819f 0x33c23c84870dde 0x17fc09580a306ee) (w 0xae2051c1050c0a 0x131435782850dd2 0x12d425984790926 0x28c10881050c0a))))) (q (q (q (q (w 0x1d5c21440a386ee 0x34624986a6819f 0x28e27e812b0145 0x1d6a06fc3731045) (w 0x3b2079c2030a42 0x11e40bc41038242 0x17e400385f6823f 0x168c43e85fa82f3)) (q (w 0xf141af837b06ee 0x9a41f181768303 0x3ce27c80f282ef 0x6062158181084d) (w 0x5ca0e6c1050c09 0x5c04c41d989fa 0x2660dd82a6802f 0x22220ddc3dd0399))) (q (q (w 0x73621787a3007e 0xb4a085c33d0215 0x430f41db804e 0x9a430641e98c76) (w 0x7de12f844283e3 0x8061f383ed0afd 0x136c0ea832b0d6d 0x92428f82a9054a)) (q (w 0x82e05c81ec840f 0x85636582e30a0d 0x135c0b483330d41 0x13641da84c50d2e) (w 0x1abc3448349098a 0x1a240ee86a682d3 0x516148814483bb 0x37a086c2790219)))) (q (q (q (w 0x1740b840df88c6 0x86627c875a82e3 0x3d210ec46f0779 0x13f409740f5835a) (w 0x2560578094825f 0x81a01fc45b007d 0x116c0e640af8f76 0x19ec22d8672835b)) (q (w 0x1ce2368072839b 0x5c600181710c35 0x35c197802708d5 0xe3c1c880ed01aa) (w 0xdfc05d81150e1a 0x117c2f6843302e2 0x152400180070cf6 0x1c2a481cc840f))) (q (q (w 0x17b2117c2070006 0x5c2119c67308c2 0x8ca0b8c29b0a92 0xc00381710a92) (w 0xed426c4171840e 0xc3234207898e 0x10ea11cc6550467 0x432441b98372)) (q (w 0x1a9a123c6570006 0x177a124c341067e 0x65a125c5ed0002 0xf9c07b41978812) (w 0x68c0fe819481ef 0x16da0d1c24302a6 0x72c36341fd8242 0x9360d4823a8397))))))) (q (q (q (q (q (q (w 0x69a0a7c06d029d 0x9c1e98507117a 0xe3c06a80d700b2 0x1afc16680e701da) (w 0x11641bf863b0cfe 0x19a400383890762 0xf1c3fb4027845e 0x1a2c20b8047067a)) (q (w 0x19fc1d383290832 0x8bc334837f0c76 0x107404b4047817e 0xfe40cf837f0112) (w 0x2fc058804707fa 0xdfc31d867f004e 0x19a408b822f0cd2 0x5540ce4027845e))) (q (q (w 0x17b422f867a808f 0x25e3a287968113 0x3b2058c45b0fe1 0x1d4a05fc0e70392) (w 0x9a405740d783e6 0x105c20d833f07f2 0x6040ec869082ab 0x13f40bc812b075e)) (q (w 0x2164027417988b2 0xffc0ee418188fa 0x2fc2af81da833f 0x69e17187d9102e) (w 0x13a077c20f01dd 0x13f407441c98386 0x7ce42f85f081d3 0xa240de88a10899)))) (q (q (q (w 0x18040f98737050e 0xf94262829b0be6 0x9a434b804f07a2 0x41430285f90bfe) (w 0x2bc20d41058c0e 0x1352057c3dd04d2 0x7ce1ec84130656 0x1be1bd806f0645)) (q (w 0x6ec38c83ff0c0d 0x1b402341bb8bf2 0x181c0bc80a2808f 0x6ec2fd81050be2) (w 0x47405740a38bf2 0x5e605d81ec820b 0x9ec07981af0aa5 0xa3c05140f38422))) (q (q (w 0x6ee1bb82b6835f 0x7b61f483f1087d 0x1ef2107c32f0e05 0x90c14781310d72) (w 0x4340db824c8263 0x2e00082430016 0x2c0b5816d0261 0xa4180400b8002)) (q (w 0x15da014c3af01ee 0x10643c983290216 0xffc08b80ed00c6 0x55c3b580290cd2) (w 0x17b4044863b0cfe 0x1a1c3ed80ab012e 0x164c33d804b00aa 0x8f414786b90f02))))) (q (q (q (q (w 0x1a7c1c685b68053 0x5740e287b1024e 0x25c2f6829b0052 0xa3c3c087db0156) (w 0x6a418f4029847a 0xa3c3c080290097 0x107c0f54029847a 0xe6c1ce86690b6e)) (q (w 0x39c01d81170226 0x8f402580cd046a 0x172c3ae81ca8077 0x12402540558ce6) (w 0x2b411a813900aa 0x8ec069803b0156 0xd201dc23d0712 0xebc03e4035824e))) (q (q (w 0x18c2db828d024e 0x8f42c981a90bda 0x16da024c0590522 0x1640318049006a) (w 0x2242f681390a32 0xd60ef81e502de 0x8d2024c0cb0f79 0x8f40b78049006a)) (q (w 0xa4148867b0076 0xa632e85ed0112 0x10f421d8331034d 0xee0008232806b) (w 0x193a025c0ab0469 0x56202ac65d004e 0xbf403c407d8282 0x1e610884b506a2)))) (q (q (q (w 0xe7a044c3c503ad 0x25e1e284d30782 0x106a086c2f305fd 0x15e40434127867e) (w 0x57630c81a28263 0x213c13783dd0e45 0x22e1ff808a8347 0x50428083331021)) (q (w 0xc2c45b813b009e 0x28c05c826f02b2 0x69e05c80a28277 0x177c323826f0dad) (w 0x69e11081a7045e 0x3220d4c45d0c85 0x7160d481a703ce 0x4c234806d00a1))) (q (q (w 0xddc0e282db062a 0x158a028c05d00aa 0x14602880a30256 0x1440e2c3ed01d1) (w 0xf9c17a803080a3 0xebc0098377002a 0xc627e83af03c2 0x4ac2158815080d)) (q (w 0x19420e5c37709fa 0x12420ebc65f045e 0x11a435d814f008e 0x13f402e82410422) (w 0x213c10d813a829f 0x8bc2ef813b8146 0x4ac25480a30352 0x72c0eb8785029e)))))) (q (q (q (q (q (w 0x7c028803100aa 0x4ea00fc4fd00ba 0x187c2ef8159027e 0x17402a81a9045e) (w 0x12a405180eb03ae 0x1562018c4fd0256 0xd741e282930df6 0xc040dd8071025a)) (q (w 0x6c26282c90596 0x17400c85cf0f3e 0x1461d7837709fa 0x4ac1d784fd1029) (w 0x3a2028c03100a2 0x7c018805107ce 0x195c11786488063 0x1c612086d480a3))) (q (q (w 0xc5a075c1a70351 0x1472096c0dd01b6 0x13f41088145093e 0x344258413b862a) (w 0x13c067847907ee 0x13f415c81d704a6 0x33e02e805506ee 0x8340ad80c901d5)) (q (w 0x4ac25480a3019e 0x17402a813b0526 0xc40e2812d09fa 0x704115401f803e) (w 0x326136804f0063 0x61a067c15d0dc5 0x1544138825d0e9a 0x10bc22d841b0d2e)))) (q (q (q (w 0x131431186570caa 0x33c20083fb07fe 0xffc32c811708d2 0xd942b9848081a3) (w 0x1bbc20d838d0656 0x94c13887db0156 0x1c9c04f84d90866 0x1c641ff840101a2)) (q (w 0xf7426280a3022e 0x154005802881a3 0x28c068800b8cba 0x8f43c081628053) (w 0x3ae1e282b281a3 0x225a096c70f0d2e 0x19140b182df019a 0x28c06882530e96))) (q (q (w 0x4b406585c281a3 0x136432283c502ea 0x16f4329816f000e 0xa3c0db81450476) (w 0x131411e825304f2 0x7bc38d85ac825b 0x5840be817b00c6 0x178c2de82930476)) (q (w 0x4e435c85c30d7a 0xf8209dc23d0462 0x1c22c85bd019e 0x4b4329813b0c8a) (w 0x19a4068812d0f02 0x28c11e801f0052 0x152c23f85348053 0x11541a2849b0b22))))) (q (q (q (q (w 0x1f0425b84c708a6 0x19f41ee84db09b2 0x1a0c31f85d10d0e 0x58414781d102d6) (w 0x12a068c2530cd6 0x174400380e70056 0x11a40a880748097 0x8f407281170096)) (q (w 0x6dc11d865f01a6 0x19ac11e827901a2 0x1d601587968097 0x11640e380cf0ba1) (w 0x346003865e819f 0x7c0258075019e 0x1442014c0a30052 0xa427c827b01e6))) (q (q (w 0x194a014c0a3047a 0xcc4029404b824a 0x1b243ae8445071a 0x178432a88a30b56) (w 0x48404a803480a7 0x7a42d4842f0282 0x4001803b0496 0x133c123804b00a6)) (q (w 0xf5c0984035818a 0x7c2ac803480a7 0x13e414983cf0052 0xf410f40358432) (w 0x45c05c883901da 0x18ac33786610bca 0xfc1b083be80eb 0x179c21781170172)))) (q (q (q (w 0x25605985e90bb6 0x1d404a80b30bc5 0x14840e88253018a 0xee01d865480eb) (w 0xa401a801f00e9 0x118c24282b080eb 0x9f4014822100ea 0xc8403d4075806a)) (q (w 0xbe442680db00f7 0x1a424280df00f2 0xeec29780f5116a 0x11a4268808d02d6) (w 0x9d410180750482 0xa411080350a42 0xcc40ed403589f2 0x194a03ac5cb0d8e))) (q (q (w 0x2ac04b40798006 0x2360a082bd0bea 0x28a044c0890269 0x81c0574095813e) (w 0x27e0658236812f 0x17b203cc0790c89 0x183a057c5d904d2 0x45c02940b384d2)) (q (w 0x76440a857e80a7 0x21614d8085032e 0x177a062c7810145 0xebc04240cf845e) (w 0x13f42f081710bbe 0xf5c2d980fa81bf 0x3962f480bb0d5a 0xa406f81a30bc5))))))))) (q (q (q (q (q (q (q (q (w 0x37c01a85ec81bf 0x3ce0e481b481bf 0x3d633f80010c95 0x3ee08a80b90305) (w 0x28a096c14d0145 0x32c0514131846a 0x33606680a28197 0x28a09ac22d0145)) (q (w 0x8fc051413b82a2 0x51613b80a2827f 0x28a0a6c1530145 0x8840ad414f82ae) (w 0x54e13f80a282a3 0x28a0abc2310145 0x8dc051415b8a52 0x58e37180a282bb))) (q (q (w 0x28a0b7c2e10145 0x4bc051417188ae 0x5d611082f8825f 0x28a040c0810145) (w 0x1ae4051417b8ef6 0x1ce110807282fb 0x28a00bc221002d 0x27c051400b8016)) (q (w 0x12602480a2813f 0x28e06e80db0b35 0x153204ec11d0139 0x2b405a40db8652) (w 0x61e1f286ee8307 0x19a20d3c1bd0371 0x9a0dbc61b003e 0x203c35b40038006)))) (q (q (q (w 0x119c0a68446804f 0x6ee372823a8373 0x4ba0e0c1a30cb9 0x984307412f8256) (w 0x105c1fe8096838b 0x25e2f085e3015e 0x7261fa848503ed 0x16b20e5c20b0b6d)) (q (w 0x68c0e541d18416 0x7241f581d100b2 0xce41bb837b06d2 0xb7418282ff00b2) (w 0x2e436c41cb88c6 0x7461e2846305ba 0xbd20ecc3ef0095 0x7440ec81cb063a))) (q (q (w 0x12cc210810883a3 0x63c1a9835706aa 0x5d40a880a70036 0x213401981cf0362) (w 0x118c16e84490886 0x16fc1f680f706ee 0x2132053c1cb03a2 0xb741cb80a7002e)) (q (w 0x641b4810c802f 0xe5c1bb81c8814f 0xb2c18b831b05fe 0xb7400b817b08c6) (w 0x29c1b9804c8213 0x5c0b782dd0212 0x10442f140a788c6 0x1b6c0a688370b5a))))) (q (q (q (q (w 0xf14026835f06f6 0xc8442683970156 0x5ec0b780a701ee 0x5e23182dd002e) (w 0x20c11280ab01d5 0x15a026c2dd04c6 0x4842d5405786be 0x1a1a053c1fd0002)) (q (w 0x1064172865d07fe 0xdec02b80a706be 0x1b54023810e80af 0x118c04186110422) (w 0x11c1208610808f 0x118c16e80b90106 0x15c025866905fa 0x672023c017075e))) (q (q (w 0x5340dc84a7027e 0xbf423182dd008e 0xa43084047802e 0xdec2d68061014f) (w 0x15c2f1804b0cd2 0x18c1058017075e 0x15c1bd85ad0bc6 0x672075c017075e)) (q (w 0x8440ac81390482 0xb7405c80830c22 0x20e00b83af08c6 0x32c04f8479026d) (w 0xb74041814d0372 0x11c17e804b0cd2 0x5c1d7805701d6 0x4e441084d6808f)))) (q (q (q (w 0x9bc42781590976 0x12c334846305ba 0x111a02bc017075e 0x29a041c489029e) (w 0x110c23c84d704d2 0x131402b846305ba 0xebc02586690cd6 0xc3c0e24057802e)) (q (w 0x4cc0e0409f8cba 0x1bbc23c84af0926 0xb640fe40a78422 0x19741ff84170222) (w 0x1122053c211014e 0x118c1c480a70056 0xf1416e8057008e 0x29c242830e814f))) (q (q (w 0x46a053c04708c6 0xc640008139013e 0x118c16e84cf090a 0xb7415d409f808e) (w 0x19742b0861a81d7 0xe2401586ef01ef 0x29c02b809f078a 0xb7422480eb08f2)) (q (w 0x118c36d409f88c6 0x5c1d7831c814f 0xb74019830305ea 0x544009804708c6) (w 0x127a009c09f014e 0x12242214033863a 0x4e23182dd0026 0x4c01a80230279)))))) (q (q (q (q (q (w 0x4e05381390712 0x12d425581e30065 0x3dc1e286ef08f2 0x3040ae4023878a) (w 0x8c0158687088e 0xa435284ff078a 0x15c02383af0712 0x118c0098017072a)) (q (w 0x40c00e401385ba 0x7615a8228802f 0x6ea011c1c105d2 0x8c1818191030a) (w 0x4e40558047014a 0x15c1c4802b090a 0xb74221848902a2 0x8e23186db006e))) (q (q (w 0xc0c0378059002d 0x2ac02380230596 0x110c244815100ae 0x118c36d803705ba) (w 0x134038860e802f 0xc0c174801d0cba 0x54400b816d00d2 0xdc01584850912)) (q (w 0xe2436d84430272 0x15c023846305ba 0x180c20c40178156 0x1e4c07682050652) (w 0x761ff80c3022e 0x5e00980170565 0xc0a009c0130565 0x112402c8135104a)))) (q (q (q (w 0x11c37280dd01da 0x2ac16e84630106 0x5c0098057022e 0x4e00980170092) (w 0xe24221811f0055 0x4c02b82dd08c6 0x118c16e844905ca 0x85405680be8027)) (q (w 0x176c04b85ec802f 0xf742f185d9023a 0x92a011c40f0bda 0x3cc15240338006) (w 0x11e27e8084806f 0x37c05786970bdd 0x40948107078a 0xb2024c5e10066))) (q (q (w 0x17bc34b83e507a2 0x46402282a503ea 0x176c2f485d9015e 0xcc00080df0676) (w 0xb602485a10bc2 0x160402d80f10041 0xdc154852303ea 0x26c09485a10306)) (q (w 0xcc2ed85e90766 0x17642f08001015e 0xb5c2bf4021808e 0xddc01682010042) (w 0x84023836c8043 0x8a010c3af0bde 0x37c2ec40238536 0x178c0008023005b))))) (q (q (q (q (w 0x160401340218042 0xaa41ec83c9037a 0x1a5c405812301c2 0xbba011c4c504c6) (w 0x131c20d8105067e 0x1782013c3dd09b2 0x26415240218042 0x20fc260840c8067)) (q (w 0xf5c0934037818e 0x11601085df01ca 0x1c5a023c021019d 0x842ef8123008a) (w 0x11c2f14021805a 0xd1a010c5e10042 0xb61248495080a 0x183a022c1630041))) (q (q (w 0x56a023c05d022a 0x7bc2588037093a 0x183c0f6836b0552 0x94c27b848500ba) (w 0x15c27b8643103a 0x1d6a01bc047081e 0x8201bc03709ee 0x117c0034047829a)) (q (w 0x1360cc80208093 0x189202bc3490439 0xf415280fb03aa 0x98407680e70552) (w 0x8bc2d4403d8172 0x83c058405b8b56 0x30c283406f88f6 0x42c940718f42)))) (q (q (q (w 0x11a401040838b36 0xc5c03d8592810b 0x7a203dc0830636 0xc07a40838006) (w 0x2662a48002812f 0x5ca039c47300e5 0x11b4048409f875e 0x296236832c8123)) (q (w 0xb2053c4c501c1 0x6f4196402d85d6 0xfe217803e815b 0x82046c08d0111) (w 0x4b401040af8412 0x2fe10880208163 0x82060c4650041 0x7fc01040c78482))) (q (q (w 0x1a60348020819f 0x8206ec13b0041 0x5ac01040df827e 0x1b6036802081c3) (w 0x82072c16d0041 0x64c01040eb832a 0x860cd802081e3 0x1122029c0bb00a5)) (q (w 0x117403d40f3808e 0x3de009858681eb 0x55207dc0e50b15 0x1ec1ee82bf0246) (w 0x30407941038b86 0x4160d1807a81e7 0x1ec13786970b31 0xb240d8839f078a))))))) (q (q (q (q (q (q (w 0x4142e14107875e 0x3240214105820e 0x41407a8586820f 0x3cc22f859c81eb) (w 0x166c00380f50592 0x161422d859c81e7 0x3ce2cd800701e6 0xb2c08183af03a5)) (q (w 0xb2404280290b16 0x3cc2c3859b01ea 0xe1406184748207 0xb4037856b1142) (w 0x6ac29e84c5085e 0x84c2c0817f0b3a 0xafc014858b022a 0x40c2cd80f50afa))) (q (q (w 0x16142cc807b098a 0x3d623d818680f7 0x1ee03d80f301ed 0x2e413080650079) (w 0x59c286403d822a 0x33c07e40658342 0x98c04440af815e 0x494334408988c2)) (q (w 0x3ce22e8644819f 0x112a07bc4610dd9 0xd0c1d4410384b6 0x125c35741058756) (w 0xc1c0a441098512 0x1d3427882950d4e 0x1fa086c4c5085e 0x4c1f0410f87fe)))) (q (q (q (w 0x18e0318178822f 0x183208cc0130399 0x5403d411b80ba 0x102c00ac01b0032) (w 0xebc39c4019832e 0x54c05881568037 0x10430640b181be 0x47e08e82648083)) (q (w 0x1832090c2d50721 0x2b426b4125803e 0x4741348026815b 0x7bc02c80f0804f) (w 0x41e081810681e3 0x47612d826d0a71 0x100c34481dd0085 0x17e02f850c824f))) (q (q (w 0x1a6036806900f5 0x52002c0050ca1 0x29c314406d8916 0x4d6123867a825b) (w 0x193a02ec05d0c1d 0x17432e411b8236 0x75c000868680bb 0x4ee2da8226826f)) (q (w 0x10c34480570d5d 0x9b423e804e8087 0x4f642d803c80af 0x10a09fc6230079) (w 0x1992064c0c90206 0x189a099c46f0266 0x9542254149908e 0x9b4018813a829b))))) (q (q (q (q (w 0x1f0c2bd80f68063 0x40407340f7898a 0x17602e86528203 0x183209dc0350c1d) (w 0x196401e4035806a 0xc0008034829f 0x25c32c40358276 0x4f4000813e8277)) (q (w 0x46a01ac13b006a 0x12c02e822f0002 0x40406a805e8097 0x191202ec0e701da) (w 0x2e400e405f822e 0x1974087867f0c76 0x6200ec135006a 0x661d7801b013e))) (q (q (w 0x19fc31d803d036d 0xd43438035003a 0x1a5a00ec1a30037 0x141c189811d0792) (w 0x7cc08380bd005e 0xffc01180c30d12 0x211c0c58133033e 0x8e20784c5021e)) (q (w 0xbe1fe810b0831 0x74329801f0c1d 0x198c00f8614806b 0xf940d9409f803a) (w 0x17c0098661021a 0x49c04c86270c8a 0x184a02fc0310206 0x7c05b8609021a)))) (q (q (q (w 0x11ec3f840bd8026 0x2f405b8613041e 0x8bc0928013003e 0xc4081812700be) (w 0x187202fc0b9098a 0x27c02f866b003e 0xd600e801b006a 0x192c00cc4fd0031)) (q (w 0x19940958659045e 0x7600e80350c2e 0xa6c039862f0079 0x189201ac01b003a) (w 0x17e188840300fe 0x1adc10b800d110d 0x51c295845b00be 0x14d404884bf0436))) (q (q (w 0x53401882270456 0xb4084829b00e6 0x98c34b804f0666 0x116c047400d8172) (w 0xf401282c3061a 0x1cc05c814d0062 0x7401a800d0536 0x188c0a7400d8036)) (q (w 0x1952006c01d001a 0x761d780890026 0x183c00cc12b0031 0x6a400d800d003a) (w 0x1f4330401d8036 0x68c07980130346 0x7600e801b001a 0x10c093847b0219)))))) (q (q (q (q (q (w 0x3dc02b808d0312 0x960a084610112 0x184a01ac2630259 0xf40098057803e) (w 0x18aa012c3af004a 0x9601288450026 0x1cc3dd83c501d1 0xc401a4025804a)) (q (w 0xf409240358616 0x94117864b10b6 0x9600d800d003a 0x17d423d810d0085) (w 0x40c018846101ee 0x4c04c8644807b 0x8c06440438cc2 0x49c01e8043033e))) (q (q (w 0x4cc0188103006a 0x7401281490172 0x19d2011c00d0036 0x8bc328807d0026) (w 0x6c03e800c804b 0x34012801a8063 0x1982006c023003a 0x6c00980310346)) (q (w 0x740068005001a 0x57c01040058046 0x1d6a006c23b009a 0x4ba00dc005028a) (w 0xcac052401d800a 0xf940e180908047 0x242012c697009e 0xc634b804f07ca)))) (q (q (q (w 0x45439b80f101d9 0x8a01ac00501be 0x203c20b841b07f6 0x19c035807a8047) (w 0x10e0028130807b 0x332026c0050195 0x140a5404f800a 0x19e002815680bf)) (q (w 0x56a035c005035d 0x1429b4073800a 0x1fe00287de80fb 0x312044c0050129) (w 0x140b8408d800a 0x2060028080811f 0x2a048c00502f9 0x14014400b800a))) (q (q (w 0x11e00280468053 0x37a04ac00501b9 0x140224099800a 0x1600280b0808b) (w 0x27e30680c70039 0x4c02a80c110a5 0xb405640a5808e 0x1a5c15483e507a2)) (q (w 0x4542198651098a 0x1924321861f0c96 0x29402282530026 0x3aa056c0a502ee) (w 0x30405f806b01c2 0x26402380130c1a 0x112023c0ad008a 0x1160528047031a))))) (q (q (q (q (w 0x1152011c0230ddd 0x8a023c2c3058e 0x8e3e284c507aa 0x1941c183df0241) (w 0x19621981a10a1a 0x194402280490cf9 0x38c2a740498026 0xdc03c80130c86)) (q (w 0x19201bc01300aa 0x149c2ad805f0eba 0x35c2c085390a7a 0x117c10987b5006e) (w 0x190c08a84330cbe 0x195c31186590026 0x47c06d4037808a 0x27202fc3ff040a))) (q (q (w 0x15841e284e504a6 0x114009861f0c96 0x14f4004805c80cb 0xd6c01c82a900b6) (w 0x6c24981ef01de 0x191427b86cd0862 0x192c02a869d00ca 0x194410984330c3e)) (q (w 0x45401b801305c6 0x7c4018401b808a 0x84c00d858101ae 0xa6c00984330ca2) (w 0x16ba00dc045022a 0x10cc00380d70046 0x6c0018045022a 0xdc00d822f006e)))) (q (q (q (w 0x102003c0370092 0x4c00dc61508be 0x1e0148007008a 0x1ea009c0690041) (w 0x1ea010c091011a 0x10a011c04d009e 0x82018c04f012a 0x8ec07080e500e6)) (q (w 0x8604c80050dca 0x28c01080270cb9 0x188c04480990062 0x183c32980070c86) (w 0x196402986528043 0x8600380210caa 0xde16886f10285 0x1ca2010c0290041))) (q (q (w 0x15da01cc09901c2 0x106408f805f0446 0x48c01781bf0652 0x46430d8673005f) (w 0x1c04183ff0002 0x26407285708083 0x183422d802e808b 0xffc02080550472)) (q (w 0x4d400380830006 0x82001c0210276 0x186a001c0030116 0xa4001402f8002) (w 0x1c01d86728007 0xc06780208077 0x1adc01686628083 0x1a5c05383e507a2)))))))) (q (q (q (q (q (w 0x5fc332862704d2 0x4542c08661098a 0x8400186110082 0x4141784003800e) (w 0xb8c06a83870f52 0xe01480028043 0x4542c082690049 0xec13480a70076)) (q (w 0x96003800300ae 0x21a01dc0230b91 0x16ec1e28747068a 0xe40b0808f0cae) (w 0x39c02c80d3001a 0xec32180bb01da 0x21404c86e5008a 0x13dc08a8659000a))) (q (q (w 0xebc03640058006 0x190c00883ef01f2 0xf14047400d89ee 0x16409480a1079a) (w 0x3b408085ab0dc2 0x2ec031803701ce 0x4543118005001a 0xc1bb865d09ee)) (q (w 0x1422d8134800b 0x11403d4005804a 0xc414283c50102 0x361528697075e) (w 0xf941e8810d0cad 0x16040bf80b30d2e 0x45432c8623004a 0x163078005098a)))) (q (q (q (w 0x94002845b0cad 0x1d2002c003003e 0x19c2ae80ed0272 0x454129834f0012) (w 0x1740fc401188b6 0x14d429e85430d52 0xa941548287034e 0x4401bc025000a)) (q (w 0xfc2178003045e 0x1422d8115037e 0x25c0418135004a 0x1f42614011800a) (w 0x228429c83850186 0x1bc084802d0d6e 0x22a40234039885e 0xfc13487b7006e))) (q (q (w 0x5fc267842f0212 0xde0128581098a 0x1141d7808100f5 0x1a5c0b483c5050a) (w 0xdc3bb86770c5e 0x133c00181150062 0x1ddc00640378022 0xc01b845b022a)) (q (w 0x3600884cf004a 0x4542c0803900a1 0x5fc006864b0c3e 0xc1178011098a) (w 0xba006c025000a 0x103c08d804b0016 0x3ec009400b845e 0x1f0405783c50102))))) (q (q (q (q (w 0x460428031048a 0xebc00881270179 0x60430b80050006 0x1314012842f00de) (w 0x18540068003003a 0x2dc001801d001a 0x1c0068003003a 0x264006800b013e)) (q (w 0x360028003045e 0x95c00480b50359 0xa9401982a70d96 0x4541718083012e) (w 0x1b2c05481b48013 0x20c04b800906b6 0x9408a821305c6 0x842864009800a))) (q (q (w 0x1b2c06c834f0ace 0xb8c04180970012 0x2600281150426 0x364007807f10d5) (w 0x9a442f86cb0f6e 0x45410982e3099e 0x3400484c502fe 0xa004c005004a)) (q (w 0x2e00480050016 0x3e21781810219 0x1c2008c0190c2d 0x44c21281fb07ee) (w 0x151c00b83c50222 0xc4c2b781a50f82 0x59407a8003001e 0x142178181005a)))) (q (q (q (w 0x49a007c02508c2 0x60400783d10f82 0x140128461085e 0x18241bb83af0c2a) (w 0x16001801f0022 0x2c002801f0035 0xe00680030012 0xc34340058cbe)) (q (w 0xd2002c0050002 0x10c055802301ca 0xc1c480990056 0x71c0684005800a) (w 0xc00286510013 0xa430e4005800e 0x1872002c003000a 0x40148687004e))) (q (q (w 0x14001863f0112 0x1dc07e4001800e 0xf400a8093079a 0xf140408367084a) (w 0x4a412287c10136 0x7542dc81ef01fe 0x35c42580610e6e 0x4dc00f861d022a)) (q (w 0x197c1bb83af0d06 0x433580050006 0x2400186510006 0x70006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  intro h12 h14 h15 h28 h44 h58 h60 h64 h76 h79 h81 h91 h100 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744256 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1216,Z2390,Z4044⟩,⟨(R u79 Z343 79),(R Z1547 u78 78),(R Z2776 u56 56),Z4159⟩,⟨(R u79 Z751 79),(R u100 Z1866 100),Z3317,(R u79 Z751 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2070 57),Z3696,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z36 1),Z1288,Z2477,Z4082⟩,⟨(R u1 Z421 1),Z1620,(R u120 Z2896 120),(R u1 Z421 1)⟩,⟨(R u12 Z795 12),(R u101 Z1898 101),Z3446,(R u12 Z795 12)⟩,⟨(R u21 Z1045 21),Z2181,Z3900,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1425 91),Z2586,(R Z4102 u127 127)⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),(R u12 Z475 12)⟩,⟨Z898,(R u37 Z1961 37),Z3545,Z898⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3989,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u14 Z1512 14),(R u60 Z2662 60),Z4133⟩,⟨(R u12 Z567 12),(R u100 Z1754 100),(R (R Z3206 u122 122) u125 125),(R u12 Z567 12)⟩,⟨Z936,Z2020,Z3642,Z936⟩,⟨(R u85 Z1157 85),(R u14 Z2347 14),(R Z4024 u107 107),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u120 Z1221 120),(R u79 Z2412 79),Z4065⟩,⟨(R Z379 u136 136),Z1562,(R u120 Z2792 120),(R Z379 u136 136)⟩,⟨(R u79 Z772 79),(R u100 Z1870 100),Z3322,(R u79 Z772 79)⟩,⟨Z1020,Z2117,Z3810,Z1020⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2485,Z4086⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2903 120),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),Z3495,(R u79 Z812 79)⟩,⟨(R u21 Z1057 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3907,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1452 21),(R (R Z2591 u113 113) u122 122),(R Z4117 u115 115)⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),(R u57 Z3112 57),Z479⟩,⟨Z906,(R u37 Z1972 37),Z3557,Z906⟩,⟨(R u85 Z1106 85),Z2332,Z3999,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u14 Z1516 14),(R u120 (R u100 Z2692 100) 120),Z4139⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1765,Z3226,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R Z962 u27 27),(R u120 (R u100 Z2043 100) 120),Z3651,(R Z962 u27 27)⟩,⟨(R u85 Z1169 85),Z2358,Z4028,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1226 120),Z2439,Z4070⟩,⟨Z401,(R u91 Z1584 91),Z2804,Z401⟩,⟨Z777,(R u37 Z1882 37),Z3328,Z777⟩,⟨Z1029,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3820,Z1029⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1336 u89 89) u122 122),Z2511,(R Z4090 u115 115)⟩,⟨(R u12 Z463 12),Z1647,(R u120 Z2909 120),(R u12 Z463 12)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z3505,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1064 85),(R (R (R Z2272 u76 76) u107 107) u124 124),(R Z3911 u115 115),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1496 u89 89) u125 125),(R (R Z2615 u59 59) u179 179),(R Z4123 u127 127)⟩,⟨(R (R Z507 u76 76) u78 78),Z1732,Z3166,(R (R Z507 u76 76) u78 78)⟩,⟨Z923,(R u101 Z1987 101),Z3610,Z923⟩,⟨Z1129,(R u14 Z2339 14),Z4006,Z1129⟩⟩,⟨⟨(R Z188 u76 76),(R u14 Z1520 14),(R u37 (R u21 Z2719 21) 37),Z4143⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1788 u36 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z644 u5 5) u15 15)⟩,⟨(R (R Z985 u81 81) u115 115),(R u100 Z2048 100),Z3666,(R (R Z985 u81 81) u115 115)⟩,⟨Z1187,Z2369,Z4035,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4074⟩,⟨Z405,(R u91 (R u79 Z1596 79) 91),(R Z2829 u56 56),Z405⟩,⟨(R u14 Z791 14),(R u101 Z1892 101),Z3373,(R u14 Z791 14)⟩,⟨Z1039,(R (R Z2166 u105 105) u122 122),Z3854,Z1039⟩⟩,⟨⟨(R u65 Z70 65),(R u123 (R u91 Z1387 91) 123),(R (R Z2562 u58 58) u178 178),Z4094⟩,⟨(R u14 (R u12 Z471 12) 14),Z1656,(R u57 Z2924 57),(R u14 (R u12 Z471 12) 14)⟩,⟨Z883,(R u101 Z1933 101),Z3521,Z883⟩,⟨(R u21 Z1077 21),(R u37 Z2284 37),(R Z3917 u127 127),(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1504,Z2647,(R Z4127 u107 107)⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1750 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z538 u15 15) u27 27)⟩,⟨Z929,(R u101 Z1998 101),Z3633,Z929⟩,⟨(R u21 Z1140 21),Z2343,Z4019,(R u21 Z1140 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1537,Z2753,(R Z4149 u115 115)⟩,⟨(R u14 Z674 14),(R u100 Z1858 100),(R u120 Z3305 120),(R u14 Z674 14)⟩,⟨Z1001,(R u100 Z2055 100),Z3690,Z1001⟩,⟨(R Z1205 u56 56),Z2383,(R Z4040 u107 107),(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1217 120),Z2394,Z4045⟩,⟨(R u79 Z346 79),(R Z1550 u78 78),(R Z2777 u56 56),(R Z4160 u127 127)⟩,⟨(R u79 Z759 79),(R u100 Z1867 100),Z3318,(R u79 Z759 79)⟩,⟨Z1016,(R u57 Z2074 57),Z3752,Z1016⟩⟩,⟨⟨(R u1 Z37 1),Z1296,Z2482,(R Z4083 u107 107)⟩,⟨(R Z429 u137 137),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2898 120),(R Z429 u137 137)⟩,⟨(R u12 Z796 12),(R u101 Z1901 101),Z3447,(R u12 Z796 12)⟩,⟨(R u21 Z1049 21),Z2185,Z3901,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1431,(R (R Z2588 u113 113) u122 122),(R Z4114 u107 107)⟩,⟨(R u14 Z476 14),(R u37 (R u1 Z1672 1) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z476 14)⟩,⟨Z899,(R u37 Z1969 37),Z3546,Z899⟩,⟨(R u21 Z1085 21),(R (R Z2325 u105 105) u125 125),Z3990,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1513,(R u120 (R u100 Z2685 100) 120),(R Z4134 u115 115)⟩,⟨(R u12 Z570 12),Z1755,(R (R Z3207 u122 122) u125 125),(R u12 Z570 12)⟩,⟨Z943,Z2026,Z3644,Z943⟩,⟨(R u85 Z1159 85),(R u14 Z2348 14),Z4025,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1222,(R u79 Z2417 79),Z4066⟩,⟨Z385,(R (R Z1574 u15 15) u27 27),(R u120 Z2793 120),Z385⟩,⟨(R u79 Z774 79),(R u37 Z1874 37),Z3323,(R u79 Z774 79)⟩,⟨Z1021,Z2135,Z3811,Z1021⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2486,Z4087⟩,⟨Z459,Z1635,(R u120 Z2906 120),Z459⟩,⟨(R u79 Z813 79),(R u37 Z1908 37),Z3500,(R u79 Z813 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3908 u107 107),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1458 21),Z2600,Z4118⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),(R u57 Z3117 57),Z495⟩,⟨Z908,(R u37 Z1974 37),Z3559,Z908⟩,⟨(R u85 Z1107 85),(R u14 Z2333 14),Z4001,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u14 Z1517 14),Z2700,(R Z4140 u127 127)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1782,Z3227,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),(R u120 Z2045 120),Z3661,(R u91 Z967 91)⟩,⟨(R u85 Z1170 85),Z2361,Z4029,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1227 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4071⟩,⟨Z402,(R u91 (R u79 Z1585 79) 91),Z2806,Z402⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 (R Z1888 u5 5) 37),Z3351,(R u14 (R u12 Z788 12) 14)⟩,⟨Z1036,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3823,Z1036⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1337 u89 89) u122 122),Z2541,Z4091⟩,⟨(R u14 Z465 14),Z1653,(R u120 Z2910 120),(R u14 Z465 14)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),Z3506,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),Z2276,Z3912,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R (R Z2616 u59 59) u179 179),(R Z4124 u107 107)⟩,⟨Z512,(R Z1734 u36 36),Z3178,Z512⟩,⟨Z924,(R u101 Z1995 101),Z3612,Z924⟩,⟨(R u21 Z1130 21),Z2340,Z4013,(R u21 Z1130 21)⟩⟩,⟨⟨Z247,Z1527,(R u37 (R u21 Z2720 21) 37),Z4146⟩,⟨(R u79 Z656 79),(R u100 Z1798 100),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z656 79)⟩,⟨Z989,(R u120 (R u100 Z2049 100) 120),Z3668,Z989⟩,⟨Z1193,Z2372,Z4036,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4077⟩,⟨Z406,Z1606,(R Z2830 u56 56),Z406⟩,⟨(R u14 Z792 14),(R u101 Z1894 101),Z3375,(R u14 Z792 14)⟩,⟨Z1040,(R (R Z2167 u105 105) u122 122),Z3866,Z1040⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R Z1388 u89 89) 91),(R (R Z2563 u58 58) u178 178),Z4099⟩,⟨(R u14 (R u12 Z472 12) 14),Z1657,(R u57 Z2925 57),(R u14 (R u12 Z472 12) 14)⟩,⟨Z894,Z1958,Z3522,Z894⟩,⟨(R u21 Z1078 21),(R u37 Z2287 37),Z3981,(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1507,(R u60 Z2649 60),(R Z4128 u107 107)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u100 Z1751 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u91 (R u79 Z550 79) 91)⟩,⟨(R Z930 u81 81),(R u101 Z1999 101),Z3635,(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R u14 Z2344 14),Z4020,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1539,Z2770,(R Z4152 u115 115)⟩,⟨(R u14 Z687 14),(R u100 Z1859 100),Z3306,(R u14 Z687 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 (R u100 Z2056 100) 120),Z3691,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1206 u56 56),Z2385,Z4041,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1218 120),Z2399,Z4048⟩,⟨Z372,Z1553,(R u120 Z2790 120),(R Z4161 u127 127)⟩,⟨(R u79 Z766 79),(R u100 Z1868 100),Z3319,(R u79 Z766 79)⟩,⟨Z1018,(R u57 Z2076 57),Z3756,Z1018⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2483,(R Z4084 u107 107)⟩,⟨(R u65 Z434 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2900 120),(R u65 Z434 65)⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z3488,Z797⟩,⟨(R u21 Z1050 21),Z2188,Z3903,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1447,(R (R Z2589 u113 113) u122 122),Z4115⟩,⟨(R u14 Z477 14),(R u37 (R u1 Z1677 1) 37),(R u57 Z3106 57),(R u14 Z477 14)⟩,⟨Z901,(R u37 Z1970 37),Z3547,Z901⟩,⟨(R u85 Z1103 85),Z2329,Z3995,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u14 Z1514 14),(R u120 Z2686 120),Z4135⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1758,(R (R Z3209 u122 122) u125 125),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨Z946,(R (R Z2034 u36 36) u56 56),Z3645,Z946⟩,⟨(R u85 Z1167 85),(R u14 Z2349 14),Z4026,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u120 Z1223 120),(R (R Z2429 u107 107) u127 127),Z4068⟩,⟨Z396,(R (R Z1579 u15 15) u27 27),(R u120 Z2794 120),Z396⟩,⟨(R u79 Z775 79),(R u37 Z1878 37),Z3325,(R u79 Z775 79)⟩,⟨Z1022,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3816,Z1022⟩⟩,⟨⟨(R u1 Z45 1),Z1328,Z2487,Z4088⟩,⟨(R u14 (R u12 Z460 12) 14),Z1643,(R u120 Z2907 120),(R u14 (R u12 Z460 12) 14)⟩,⟨Z823,(R u37 Z1909 37),Z3501,Z823⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3909,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),Z2606,Z4119⟩,⟨Z505,Z1712,(R u57 Z3118 57),Z505⟩,⟨Z920,(R Z1983 u167 167),Z3560,Z920⟩,⟨(R u85 Z1108 85),Z2335,(R Z4003 u115 115),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1518,(R u37 (R u21 Z2710 21) 37),(R Z4141 u115 115)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1785,Z3231,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),Z2046,Z3663,(R u91 Z970 91)⟩,⟨Z1180,Z2366,Z4032,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1228 120),(R (R Z2457 u44 44) u176 176),(R Z4072 u115 115)⟩,⟨Z403,(R u79 Z1587 79),Z2823,Z403⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 Z1889 101),Z3352,(R u14 (R u12 Z789 12) 14)⟩,⟨Z1037,Z2156,Z3824,Z1037⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1338 u89 89) u122 122),Z2547,Z4092⟩,⟨Z469,Z1654,(R u120 Z2911 120),Z469⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1914 37),Z3517,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1073 85),(R u37 Z2278 37),Z3913,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1501,(R (R Z2618 u59 59) u179 179),(R Z4125 u107 107)⟩,⟨(R u12 Z516 12),(R Z1735 u36 36),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z516 12)⟩,⟨Z925,(R u101 Z1996 101),Z3613,Z925⟩,⟨(R u21 Z1131 21),Z2341,(R Z4015 u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1530,(R u101 (R u85 Z2736 85) 101),(R Z4147 u127 127)⟩,⟨(R u79 Z660 79),(R (R Z1817 u107 107) u115 115),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z660 79)⟩,⟨Z990,(R u120 Z2051 120),Z3670,Z990⟩,⟨Z1196,(R Z2379 u78 78),Z4037,Z1196⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u57 Z1254 57),Z2467,(R Z4078 u127 127)⟩,⟨(R u1 Z408 1),Z1609,(R u120 Z2842 120),(R u1 Z408 1)⟩,⟨(R u14 Z793 14),(R u101 Z1895 101),Z3380,(R u14 Z793 14)⟩,⟨Z1041,(R (R Z2168 u105 105) u122 122),Z3868,Z1041⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1421 91),(R (R Z2565 u58 58) u178 178),Z4100⟩,⟨(R u12 Z473 12),Z1658,(R u57 Z2926 57),(R u12 Z473 12)⟩,⟨Z896,(R u37 Z1959 37),Z3524,Z896⟩,⟨(R u21 Z1080 21),(R u37 Z2291 37),Z3983,(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u14 Z1510 14),Z2651,(R Z4131 u107 107)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u100 Z1752 100),Z3204,(R u91 (R u79 Z555 79) 91)⟩,⟨(R Z932 u81 81),(R u101 Z2000 101),Z3639,(R Z932 u81 81)⟩,⟨(R u21 Z1144 21),(R u14 Z2345 14),Z4021,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1541,Z2771,(R (R Z4153 u115 115) u127 127)⟩,⟨(R (R u14 Z692 14) u142 142),(R u100 Z1862 100),(R u120 Z3310 120),(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2057 120),Z3692,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1213,Z2387,Z4042,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1219,(R Z2406 u15 15),(R Z4049 u127 127)⟩,⟨(R Z378 u136 136),Z1557,(R u120 Z2791 120),(R Z4167 u127 127)⟩,⟨(R u79 Z771 79),(R u100 Z1869 100),Z3321,(R u79 Z771 79)⟩,⟨Z1019,(R u57 Z2080 57),Z3773,Z1019⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2484,Z4085⟩,⟨(R u65 Z437 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2901 120),(R u65 Z437 65)⟩,⟨(R u79 Z811 79),(R u37 Z1906 37),Z3491,(R u79 Z811 79)⟩,⟨(R u21 Z1052 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3905,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1449 21),(R Z2590 u113 113),Z4116⟩,⟨(R u14 Z478 14),(R u37 (R u1 Z1678 1) 37),(R u57 Z3111 57),(R u14 Z478 14)⟩,⟨Z903,(R u37 Z1971 37),Z3551,Z903⟩,⟨(R u85 Z1104 85),Z2330,(R Z3997 u107 107),(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1515,(R u100 Z2689 100),Z4136⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1763,(R Z3210 u122 122),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R u100 Z2042 100),Z3649,(R Z957 u27 27)⟩,⟨(R u85 Z1168 85),Z2356,(R Z4027 u115 115),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u120 Z1224 120),Z2435,(R Z4069 u107 107)⟩,⟨Z400,(R u79 Z1582 79),Z2796,Z400⟩,⟨(R u79 Z776 79),(R u37 Z1880 37),Z3327,(R u79 Z776 79)⟩,⟨Z1027,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3817,Z1027⟩⟩,⟨⟨(R u65 Z62 65),Z1331,(R u57 Z2490 57),(R Z4089 u115 115)⟩,⟨(R u12 Z462 12),Z1646,(R u120 Z2908 120),(R u12 Z462 12)⟩,⟨(R (R Z829 u76 76) u78 78),(R u37 Z1910 37),Z3503,(R (R Z829 u76 76) u78 78)⟩,⟨(R u85 Z1062 85),(R u100 Z2260 100),Z3910,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),Z2613,Z4122⟩,⟨(R (R Z506 u76 76) u78 78),Z1729,Z3158,(R (R Z506 u76 76) u78 78)⟩,⟨Z921,(R u101 Z1986 101),Z3608,Z921⟩,⟨(R u85 Z1109 85),(R u14 Z2336 14),Z4005,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u14 Z1519 14),(R u37 (R u21 Z2716 21) 37),Z4142⟩,⟨(R u14 Z625 14),(R Z1787 u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u14 Z625 14)⟩,⟨(R u91 Z979 91),(R u120 Z2047 120),Z3665,(R u91 Z979 91)⟩,⟨Z1182,Z2367,(R Z4033 u127 127),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1229,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4073⟩,⟨Z404,(R u91 (R u79 Z1591 79) 91),Z2824,Z404⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 Z1890 101),Z3359,(R u14 (R u12 Z790 12) 14)⟩,⟨Z1038,(R (R Z2164 u105 105) u122 122),Z3825,Z1038⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1339 u89 89) u122 122),Z2560,Z4093⟩,⟨(R u14 (R u12 Z470 12) 14),Z1655,(R u57 Z2923 57),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),Z3519,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z2281 37),Z3916,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z139,(R u14 Z1503 14),(R (R Z2619 u59 59) u179 179),(R (R Z4126 u107 107) u115 115)⟩,⟨(R u12 Z521 12),(R u100 Z1749 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u12 Z521 12)⟩,⟨Z927,(R u101 Z1997 101),Z3632,Z927⟩,⟨(R u21 Z1133 21),(R u14 Z2342 14),Z4017,(R u21 Z1133 21)⟩⟩,⟨⟨Z289,Z1533,(R u101 (R u85 Z2742 85) 101),(R Z4148 u115 115)⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1855 100),(R u120 Z3304 120),(R (R Z669 u69 69) u78 78)⟩,⟨Z992,(R u120 (R u100 Z2054 100) 120),Z3689,Z992⟩,⟨Z1199,Z2382,Z4039,Z1199⟩⟩⟩,⟨⟨⟨Z35,(R Z1256 u27 27),Z2473,Z4081⟩,⟨(R u1 Z417 1),Z1614,(R (R Z2858 u115 115) u127 127),(R u1 Z417 1)⟩,⟨(R u12 Z794 12),(R u101 Z1896 101),Z3427,(R u12 Z794 12)⟩,⟨(R u21 Z1044 21),(R Z2169 u122 122),Z3898,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1422 91),(R (R Z2567 u58 58) u178 178),(R Z4101 u127 127)⟩,⟨(R u12 Z474 12),Z1659,(R u57 Z2927 57),(R u12 Z474 12)⟩,⟨Z897,(R u37 Z1960 37),Z3525,Z897⟩,⟨(R u21 Z1081 21),(R Z2299 u173 173),Z3987,(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1511,(R u60 Z2656 60),(R (R Z4132 u107 107) u127 127)⟩,⟨(R u12 Z566 12),(R u100 Z1753 100),(R (R Z3205 u122 122) u125 125),(R u12 Z566 12)⟩,⟨(R Z934 u81 81),Z2011,Z3641,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),Z2346,Z4023,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1544,Z2773,Z4158⟩,⟨(R (R u14 Z693 14) u142 142),(R u100 Z1865 100),(R (R Z3313 u124 124) u127 127),(R (R u14 Z693 14) u142 142)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2067 57),Z3694,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),Z2388,(R Z4043 u115 115),(R u120 Z1215 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
