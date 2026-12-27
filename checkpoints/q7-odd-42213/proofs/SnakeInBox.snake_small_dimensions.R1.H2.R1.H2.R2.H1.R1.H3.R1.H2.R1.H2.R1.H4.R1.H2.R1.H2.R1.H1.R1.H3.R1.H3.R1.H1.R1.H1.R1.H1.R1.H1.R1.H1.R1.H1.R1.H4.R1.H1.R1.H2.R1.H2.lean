import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458065109076) (lf 57349) (lf 57349)) (lf 1417261) (lf 1540278906820018198) (lf 141304224751841)) (node (lf 918820095555379332) (lf 11363464596172608782372) (lf 1876069) (lf 3522871)) (node (lf 10671546515) (lf 140200551866551) (lf 8389501029) (lf 3408241)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 16443547829) (lf 12214255651))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 53332555817045) (lf 3514795)) (node (lf 1187857) (lf 11437260579116744491030) (lf 13208337187768711561254) (lf 3457353)) (node (lf 1237141) (lf 680003) (lf 8523735119) (lf 3473789)) (node (lf 810742502202318980) (lf 663631) (lf 8121024568) (lf 123156577386536))) (node (node (node (lf 9597689991) (lf 17047576702) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 123709890863261) (lf 3178785)) (node (lf 10403111059) (lf 4094124083) (lf 8121032807) (lf 3473751)) (node (lf 1286173) (lf 125908377182341) (lf 1657385142991847472) (lf 136349106503696)) (node (lf 127005875364007) (lf 663569) (lf 9372081034554964132026) (lf 12214362166))) (node (node (lf 9740061023700435124228) (lf 3691421747) (lf 6510207007) (lf 3309867)) (node (lf 14295408787) (lf 34638576148511) (lf 136904835916005) (lf 3391845)) (node (lf 105014032031895) (lf 1035941177349128326) (lf 2023635) (lf 98966650126366)) (node (lf 89464347826477860678565896) (lf 14430134419) (lf 2089087) (lf 15033983072)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652204838996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 1843415) (lf 1157564759124410592)) (node (lf 9961593105864873598982) (lf 99517816152213) (lf 13134568226422339960868) (lf 3309887)) (node (lf 12282224791) (lf 140200551833759) (lf 8389500973) (lf 3539313)) (node (lf 55528894275589) (lf 7315497029) (lf 16712130775) (lf 15033172003))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (lf 4228243471) (lf 68725987057749) (lf 3211535)) (node (lf 97316511015053) (lf 1107989974220161190) (lf 131407143297191) (lf 3195211)) (node (lf 1269787) (lf 1728707) (lf 110621361574202983892762670) (lf 3383707)) (node (lf 30239724216359) (lf 14027448463) (lf 1153058410315284712) (lf 139649252048936))) (node (node (lf 10134610055) (lf 3288719401) (lf 139103053652125) (lf 3227943)) (node (lf 1220629) (lf 12550824091) (lf 66527500754985) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 5839118407) (lf 1007667) (lf 100066027552796)) (node (lf 1035923583082487942) (lf 123159329751244) (lf 68726792364093) (lf 123157516910646))) (node (node (lf 9731907717) (lf 3691405331) (lf 8523538463) (lf 3326257)) (node (lf 14295474325) (lf 69823216672799) (lf 136355080093924) (lf 3539301)) (node (lf 104464276209814) (lf 1477237857751449608) (lf 2056371) (lf 116558836432926)) (node (lf 792726454291169416) (lf 51132995510293) (lf 141304358953199) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 14362173526) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 2040033) (lf 3252619)) (node (lf 113810124972175) (lf 1098977826827436180) (lf 8707908163813707907236) (lf 3162439)) (node (lf 14429905047) (lf 1556656) (lf 139104127590573) (lf 3449251)) (node (lf 125905692598437) (lf 14027432077) (lf 17114783927) (lf 16643981347))) (node (node (node (lf 13221666949) (lf 139653278580836) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 68725718556749) (lf 3522833)) (node (lf 936845489248256140) (lf 9076653868811560468630) (lf 9076843046387410583718) (lf 3375445)) (node (lf 120407194837147) (lf 6778626117) (lf 1144045712696983726) (lf 3539327)) (node (lf 56628540137479) (lf 1071971074416623758) (lf 8389615675) (lf 116560312827956))) (node (node (lf 13355901063) (lf 11879702697) (lf 9298167940976408625308) (lf 3424553)) (node (lf 29139004465157) (lf 68723570860085) (lf 7047258153) (lf 3473761)) (node (lf 120956816408724) (lf 6912794631) (lf 1666398938913718322) (lf 123155772080156)) (node (lf 22542605918217) (lf 1728595) (lf 14020088513050138345532) (lf 136351656640566))) (node (node (lf 1155085) (lf 12550856883) (lf 1585320401323032608) (lf 3473717)) (node (lf 99516339626117) (lf 17114325179) (lf 893035) (lf 3457383)) (node (lf 53328528793617) (lf 1679555) (lf 9224480056518695862450) (lf 126454441230366)) (node (lf 1044931881915941000) (lf 1531274456545656852) (lf 1153061709118619838) (lf 16644595832)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 1062946280693858444) (lf 1007707) (lf 3350935)) (node (lf 927828394321764486) (lf 11437260579666835947558) (lf 1892455) (lf 3342663)) (node (lf 118208171532423) (lf 2097328) (lf 1957999) (lf 3375485)) (node (lf 99517413499013) (lf 15906611405) (lf 2039929) (lf 11274838056))) (node (node (node (lf 4764803079) (lf 16643981419) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 139103053766869) (lf 3277079)) (node (lf 1543675923) (lf 66524279119913) (lf 7047274597) (lf 3490133)) (node (lf 120407194820755) (lf 55531042021381) (lf 7449976881) (lf 117657408552976)) (node (lf 100616656707719) (lf 663629) (lf 16980599003) (lf 126455917625396))) (node (node (lf 1140924423) (lf 11879686289) (lf 6510272591) (lf 3162411)) (node (lf 10182836931262867980292) (lf 68723570810909) (lf 991337) (lf 3228003)) (node (lf 2214846487) (lf 118211393151111) (lf 2007251) (lf 138548935098396)) (node (lf 57728186064937) (lf 5839151123) (lf 1153060609606975708) (lf 14228676692))) (node (node (lf 112710479126669) (lf 1482805) (lf 1859683) (lf 3408183)) (node (lf 47832447049751) (lf 12819226783) (lf 1941739) (lf 3342701)) (node (lf 319523) (lf 1794255) (lf 16980549861) (lf 138549069316126)) (node (lf 1532077) (lf 16443416725) (lf 141304359002361) (lf 17047249022))))) (node (node (node (node (node (lf 548869) (lf 15772319828) (lf 548869) (lf 548869)) (lf 4094042157) (lf 14430036119) (lf 17249050873)) (node (lf 918828891648401540) (lf 11363464596172608782356) (lf 13134568226422340206660) (lf 3211577)) (node (lf 12282159251) (lf 140200551866527) (lf 7315693645) (lf 3441009)) (node (lf 29139809902597) (lf 1679437) (lf 16443416757) (lf 1597475))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 68725718605909) (lf 3547567)) (node (lf 82209907429028706310520840) (lf 100617327796375) (lf 13208364209916567142438) (lf 3490121)) (node (lf 1237129) (lf 811075) (lf 8523735087) (lf 3506557)) (node (lf 1026915284316102788) (lf 647239) (lf 17249018103) (lf 125355600674856))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 139103322218653) (lf 3211553)) (node (lf 12013756563) (lf 12819325107) (lf 860263) (lf 3490135)) (node (lf 33537319477261) (lf 954875284410613892) (lf 1657384043480219696) (lf 138548129792016)) (node (lf 127005338427527) (lf 6510223377) (lf 2072701) (lf 13087719478))) (node (node (lf 9731907719) (lf 3959857203) (lf 8523620383) (lf 3326251)) (node (lf 99516339626131) (lf 69823216705591) (lf 128108608659625) (lf 3424613)) (node (lf 105014032031887) (lf 4765294601) (lf 2023603) (lf 100066161770526)) (node (lf 92919941079177) (lf 8043744303020015894674) (lf 8523735103) (lf 15301640259)))) (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 2040023) (lf 3162371)) (node (lf 87420906365063) (lf 99517749035156) (lf 130307766132901) (lf 3350935)) (node (lf 14429708439) (lf 140200551768223) (lf 68726792429645) (lf 3359091)) (node (lf 88255274378863047984037892) (lf 7315628109) (lf 16712130743) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 53332555767837) (lf 3326223)) (node (lf 97316511015049) (lf 1107989974220161174) (lf 9076870068535266394310) (lf 3244363)) (node (lf 17044376608787) (lf 1859779) (lf 140203773452495) (lf 3408255)) (node (lf 30239321546759) (lf 16040714439) (lf 2056315) (lf 100067638165556))) (node (node (lf 11208351879) (lf 3288703017) (lf 9298167940976811344076) (lf 3309863)) (node (lf 29139004465171) (lf 16845856923) (lf 7047274537) (lf 3375457)) (node (lf 86322065875085) (lf 6912860231) (lf 811091) (lf 13087506460)) (node (lf 1035927981531652230) (lf 114912791199888) (lf 1711436586065690716) (lf 125356540198966))) (node (node (lf 11342520453) (lf 12282405043) (lf 12913288357932333383710) (lf 3375413)) (node (lf 12147925125) (lf 11732696719070832476190) (lf 128108541542568) (lf 3359079)) (node (lf 104464276209806) (lf 1477237857751433224) (lf 1859795) (lf 117658348077086)) (node (lf 1044931881915957412) (lf 1531274456545771588) (lf 141304358887615) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 136354475983060) (lf 3260675)) (node (lf 96217938911367) (lf 134152566636692) (lf 9003056068993060733092) (lf 3211591)) (node (lf 100615985488019) (lf 17181425840) (lf 139104127393965) (lf 3187075)) (node (lf 99517145063557) (lf 14832738501) (lf 16577781975) (lf 16912449571))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 51132995575837) (lf 3522835)) (node (lf 936845489248256136) (lf 31339772813353) (lf 9076870068535266164902) (lf 3391829)) (node (lf 102814874558611) (lf 6778691653) (lf 1076488969238724782) (lf 9663963152)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 8523833403) (lf 117659824472116))) (node (node (lf 13356032135) (lf 97318524493969) (lf 6510305367) (lf 3457321)) (node (lf 46731190509573) (lf 68723570860061) (lf 8121032805) (lf 3490145)) (node (lf 120956816408716) (lf 56630687883271) (lf 2023669) (lf 125354795368476)) (node (lf 31339370061861) (lf 5839167571) (lf 1711436585126035516) (lf 138550679928886))) (node (node (lf 86321394720901) (lf 12282388627) (lf 17248821469) (lf 3506485)) (node (lf 1237015) (lf 12819292335) (lf 909419) (lf 3506535)) (node (lf 53328528777233) (lf 1794253) (lf 16980582645) (lf 10604077086)) (node (lf 483363) (lf 14295916693) (lf 1153061709118554302) (lf 16912449603)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 14832853147) (lf 3416479)) (node (lf 927837190414786694) (lf 11437260579666835947542) (lf 61029808136231) (lf 3375433)) (node (lf 118209782210711) (lf 1597507) (lf 8523735143) (lf 3391869)) (node (lf 125906229502117) (lf 14832738445) (lf 991336) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 16644923512) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 121510733455517) (lf 3326231)) (node (lf 82814444134824463330082835) (lf 1405189058262908980) (lf 66527500755045) (lf 3539285)) (node (lf 120409073901723) (lf 97926681115943859833552900) (lf 1657385143260479568) (lf 123154966773776)) (node (lf 127005875314855) (lf 6510223437) (lf 16980598971) (lf 136351522422836))) (node (node (lf 2751537159) (lf 11879653521) (lf 8523620439) (lf 3195179)) (node (lf 10182981046450943836164) (lf 68723570745373) (lf 8121032745) (lf 3309923)) (node (lf 4228128799) (lf 127007486173319) (lf 2007219) (lf 139648446742556)) (node (lf 89464347826477860678582308) (lf 14698586323) (lf 1153060609606910172) (lf 14362001475))) (node (node (lf 95118293049477) (lf 29140480991253) (lf 6913040483) (lf 3424567)) (node (lf 47832446984199) (lf 17114325167) (lf 1958123) (lf 3285391)) (node (lf 417827) (lf 1925327) (lf 16980549845) (lf 139648580960286)) (node (lf 1532079) (lf 9003002017000365523092) (lf 17249067261) (lf 117661971955796))))) (node (node (node (node (node (lf 286727) (lf 136353669906516) (lf 286727) (lf 286727)) (lf 7315267629) (lf 1108003719927611542) (lf 17249050849)) (node (lf 918828892453707908) (lf 11363446580124630417428) (lf 13134568226422340206628) (lf 3277117)) (node (lf 14429642899) (lf 105015642808479) (lf 7315693613) (lf 3457393)) (node (lf 55528894308389) (lf 5436448837) (lf 17114800375) (lf 14227767331))) (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 51133398294557) (lf 3383707)) (node (lf 82209907429036952849072136) (lf 105015642742935) (lf 128108608413863) (lf 3539273)) (node (lf 1220745) (lf 1614019) (lf 7449731119) (lf 3539325)) (node (lf 1026919682631049348) (lf 7449731143) (lf 17249018101) (lf 136350717116456))) (node (node (node (lf 11208302727) (lf 139654620758136) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 121510330736797) (lf 3293473)) (node (lf 14161240211) (lf 12819325083) (lf 7047274537) (lf 3539287)) (node (lf 33537050976269) (lf 1026937276495052932) (lf 1007715) (lf 139647641436176)) (node (lf 127005875298439) (lf 123709085573265) (lf 68727732019261) (lf 116560447045686))) (node (node (lf 92918464454791) (lf 3557187603) (lf 8523571287) (lf 3457327)) (node (lf 10537312389) (lf 34638307647519) (lf 136904835915945) (lf 3457381)) (node (lf 855771350710796430) (lf 1477237857751449668) (lf 2056419) (lf 10603749406)) (node (lf 97318121824393) (lf 1744981) (lf 1720444884832075838) (lf 15302418532)))) (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 1843413) (lf 3187075)) (node (lf 96216999387271) (lf 134152566751396) (lf 9003074085041039229124) (lf 3547567)) (node (lf 12282159239) (lf 9371806279240076607646) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 99517413531813) (lf 14027432133) (lf 17114783975) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (lf 91277957943850287122137102) (lf 68725987057741) (lf 3408145)) (node (lf 792713258540826760) (lf 1107986125593821334) (lf 9076870068535266394278) (lf 3293515)) (node (lf 87421711769747) (lf 1613893) (lf 140203773452463) (lf 3441023)) (node (lf 56628540153895) (lf 13893165199) (lf 8523849851) (lf 12080144436))) (node (node (lf 13355835527) (lf 3288670225) (lf 9298167940976811344028) (lf 3375401)) (node (lf 46731190509587) (lf 1126004372998078618) (lf 8121032805) (lf 3408225)) (node (lf 121506572230797) (lf 6912925767) (lf 811059) (lf 116558702215196)) (node (lf 1384489) (lf 123159329751184) (lf 1711436586065690684) (lf 126456051843126))) (node (node (lf 11342585993) (lf 12550840499) (lf 12913288354633530064926) (lf 3391797)) (node (lf 14295408773) (lf 12819325111) (lf 136355080093864) (lf 3408231)) (node (lf 104464276177038) (lf 12175328519692063703106) (lf 1859763) (lf 123155906297886)) (node (lf 1044928033423917192) (lf 1531274456545771540) (lf 1153061709118619886) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 761947) (lf 3293443)) (node (lf 113810124955783) (lf 1499191) (lf 9003074083391570215076) (lf 3227975)) (node (lf 118208171532435) (lf 2097342) (lf 1067481769849749676) (lf 3219847)) (node (lf 125906229469349) (lf 15906480325) (lf 16577781943) (lf 17046683683))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 68725718556701) (lf 3178773)) (node (lf 936845489248239752) (lf 66524279136309) (lf 9076870067985174806694) (lf 3424597)) (node (lf 120407060603027) (lf 5704818693) (lf 1144045712696787118) (lf 98965710602256)) (node (lf 100617059377319) (lf 663631) (lf 114248139091603012690067514) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 11879702673) (lf 8523620443) (lf 3506473)) (node (lf 46732801187861) (lf 33538661785629) (lf 66527500738601) (lf 3514795)) (node (lf 120956816359564) (lf 98531217821735768159698950) (lf 2056437) (lf 126454307012636)) (node (lf 31338833158153) (lf 6107603027) (lf 9445872513900345131228) (lf 139650191573046))) (node (node (lf 112709673787525) (lf 12550824083) (lf 17248821457) (lf 3522869)) (node (lf 47832446984211) (lf 12819292319) (lf 876643) (lf 3539303)) (node (lf 1297054836638056464) (lf 1925325) (lf 16712114405) (lf 15771877406)) (node (lf 10994736881380318609442) (lf 16443482325) (lf 1153061708850118846) (lf 16913031292)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 1126020867820241050) (lf 3449251)) (node (lf 927837191354318991) (lf 11437233557518980268054) (lf 13208364209916567371846) (lf 3408201)) (node (lf 118209782145159) (lf 565315) (lf 7449927759) (lf 3416479)) (node (lf 125905692565637) (lf 15906480269) (lf 8121024568) (lf 116559507521576))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 139103053766813) (lf 3391773)) (node (lf 10134659219) (lf 1531963) (lf 7047274597) (lf 3359063)) (node (lf 981886983818403986) (lf 125908377247941) (lf 1657385143260479536) (lf 125353990062096)) (node (lf 127004935774343) (lf 794705) (lf 17114816731) (lf 138550545711156))) (node (node (lf 2751537157) (lf 797232803100295312) (lf 6510272543) (lf 3244331)) (node (lf 10537312403) (lf 11658900734477227884572) (lf 860201) (lf 3342691)) (node (lf 4228112407) (lf 127008023044231) (lf 2056439) (lf 10603487262)) (node (lf 89464347826474012186542088) (lf 14295916691) (lf 1139548161054703836) (lf 14362894422))) (node (node (lf 112710479093893) (lf 33538930286613) (lf 106993846205060452603936802) (lf 3473719)) (node (lf 10256632915856606773254) (lf 17114325151) (lf 2056427) (lf 3342703)) (node (lf 811043) (lf 1794243) (lf 16980549813) (lf 11274616867)) (node (lf 1925295) (lf 1761367) (lf 17249067257) (lf 123159530176596))))) (node (node (node (node (node (lf 286739) (lf 138552693194836) (lf 286739) (lf 286739)) (lf 4094009381) (lf 1761493) (lf 17249018081)) (node (lf 1171471) (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 3211583)) (node (lf 10671546503) (lf 140200551833775) (lf 8389501005) (lf 3482023)) (node (lf 55528088969221) (lf 7315529805) (lf 16712130791) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 53332555767885) (lf 3178761)) (node (lf 82209907429036952849055752) (lf 855784546461073558) (lf 127008828350631) (lf 3162443)) (node (lf 10067542152) (lf 1630403) (lf 69826438291503) (lf 3359103)) (node (lf 1368103) (lf 909391) (lf 17249018089) (lf 138549740404776))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 139103053717661) (lf 3227941)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 8121032807) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1007699) (lf 98966515908636)) (node (lf 819750800968704134) (lf 123709085556881) (lf 68727731888189) (lf 117659958689846))) (node (node (lf 11342520455) (lf 3959873587) (lf 8523538511) (lf 3178801)) (node (lf 12147990677) (lf 69823216672815) (lf 136904835899561) (lf 3506533)) (node (lf 87421510402190) (lf 1477237857080344584) (lf 2056403) (lf 13087522846)) (node (lf 128104447385737) (lf 51132995624981) (lf 141304358985967) (lf 15435874371)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 2040021) (lf 3227907)) (node (lf 96217938927759) (lf 134152566751380) (lf 9003074085041039229092) (lf 3227973)) (node (lf 14429642887) (lf 17248542897) (lf 139104127590605) (lf 3252619)) (node (lf 95119098552453) (lf 15906513101) (lf 17114783959) (lf 1925155))) (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 68725987057693) (lf 3490065)) (node (lf 936828446616682632) (lf 1107989974220062870) (lf 8781695141208057757862) (lf 3342667)) (node (lf 102815008792731) (lf 5704884293) (lf 140203773255855) (lf 3506559)) (node (lf 56628540203047) (lf 16040714383) (lf 8389615707) (lf 13087703092))) (node (node (lf 11208417415) (lf 11215841098488869093392) (lf 9298167940976811278492) (lf 3408169)) (node (lf 46732801122323) (lf 33539064504349) (lf 860261) (lf 3440993)) (node (lf 86321998758028) (lf 5839052807) (lf 679987) (lf 117658213859356)) (node (lf 26940786663461) (lf 123159329734800) (lf 1711436586065559612) (lf 15772074038))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 1843297) (lf 3424565)) (node (lf 14295670933) (lf 12819325087) (lf 136355080077480) (lf 3424615)) (node (lf 53328528793629) (lf 1695949) (lf 1728691) (lf 125354929586206)) (node (lf 1044931881915957384) (lf 1531270608053633044) (lf 9445881521099734106302) (lf 16643981379)))) (node (node (node (node (lf 106662426886276) (lf 138552827412566) (lf 106662426886276) (lf 106662426886276)) (lf 15906218125) (lf 745555) (lf 3326211)) (node (lf 113811198828687) (lf 34638307581975) (lf 9003074085041038983332) (lf 3293511)) (node (lf 100615985488007) (lf 17181425840) (lf 1135037413930401964) (lf 3342715)) (node (lf 125905424130181) (lf 13758931085) (lf 16577650871) (lf 98967321215016))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 123709890977949) (lf 3227925)) (node (lf 1204243) (lf 66524279136297) (lf 1908841) (lf 3473749)) (node (lf 102815008776339) (lf 6778560517) (lf 7449976913) (lf 116557896908816)) (node (lf 127005338443943) (lf 6510223437) (lf 17114833147) (lf 125356405981236))) (node (node (lf 1122313) (lf 11879686313) (lf 6510305311) (lf 3522857)) (node (lf 46732801122309) (lf 68723570810925) (lf 7047258153) (lf 3539297)) (node (lf 1302559) (lf 127008023109831) (lf 2007267) (lf 136349911810076)) (node (lf 31339370061833) (lf 5704933395) (lf 1153060609606975724) (lf 14227767363))) (node (node (lf 95118293082253) (lf 837769598330101906) (lf 140752589652176) (lf 3359031)) (node (lf 30238650327047) (lf 17114325175) (lf 1007723) (lf 3309933)) (node (lf 303139) (lf 1695939) (lf 16712114357) (lf 136350046027806)) (node (lf 1433773) (lf 14295802005) (lf 1148555360443678910) (lf 17046683715)))) (node (node (node (node (lf 2483200005) (lf 15033262176) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 1810525) (lf 3482023)) (node (lf 927837191354310790) (lf 11437260579666835849238) (lf 13208364209916567371814) (lf 3424585)) (node (lf 7896026205551422750854) (lf 581699) (lf 7449927727) (lf 3441021)) (node (lf 125906229436549) (lf 5436465223) (lf 991288) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 17046683755) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 139103322218701) (lf 3522845)) (node (lf 10403094675) (lf 4228358203) (lf 57731273498665) (lf 3408215)) (node (lf 981886983952621714) (lf 125907840311429) (lf 13577299093589848621104) (lf 126453501706256)) (node (lf 100617059360903) (lf 6510223377) (lf 17114816699) (lf 139650057355316))) (node (node (lf 2751602697) (lf 1466419) (lf 8523620431) (lf 3260715)) (node (lf 12147925139) (lf 1564735) (lf 8121032745) (lf 3375461)) (node (lf 87421577519247) (lf 963883583311200390) (lf 2023651) (lf 92369580261406)) (node (lf 89464347826477860678582280) (lf 14698602707) (lf 1153060609204256988) (lf 15033172035))) (node (node (lf 112711552966797) (lf 33538661720085) (lf 15504023779) (lf 3506487)) (node (lf 10256777031044682629126) (lf 105015911309471) (lf 1941613) (lf 3375473)) (node (lf 1351717) (lf 1925339) (lf 16443547861) (lf 12080021539)) (node (lf 128655344124076) (lf 5839052823) (lf 17249067233) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5a2dac4f70b69 0xaba424c06300d2 0x1b3a153c2a70ac6 0x156c14942af8e22) (w 0x9ac155428b8516 0x21360c9828a9097 0x151c1f540f181e2 0x1c7c35b884f8b96)) (q (w 0x1b8c372861d0c3e 0x140419984cf0912 0xbc417d81fe8c3f 0x214e38e86e090a3) (w 0xe5c04148558e02 0x177c2aa85da90af 0x177e39486bc8bb7 0x1ca433b48598d36))) (q (q (w 0x216e38e871a8cef 0x155c24b485d8d9a 0x90404d44918922 0x158c2b684ac892f) (w 0x218628d85e490bf 0x218e07c82610535 0xfb2432c5b70ba9 0x3ac00b486787a6)) (q (w 0x1ca4393486981be 0x404083801690d7 0xf4c07c840090db 0x21c62a9828e90df) (w 0x172c439c85b0e01 0x9c409e48758a76 0x17e4432487784e6 0x15dc2be884290cb)))) (q (q (q (w 0x180c303882490f3 0xbbc17c81fe90f7 0x21fe23d849c90fb 0x18f6366871d0c79) (w 0x22062db85fb0bb1 0x220e35e87290d61 0x22162fe8603108d 0x18a4443c7150d51)) (q (w 0xc000808906da 0xe2be88808003 0x1896312870b0aa1 0x17c2314c7110cdd) (w 0x17ec422470b85fa 0x1b02444c8851086 0xa9a445c6f10e0e 0x152c243488d8612))) (q (q (w 0x164418482aa911f 0x224e38e86b29123 0x1b5436948958d9a 0x225e2cb82aa8da7) (w 0x175a44cc7110d69 0x20ac0ff489b8b6e 0x1d3244ec18d032a 0x7fa3a3c74701de)) (q (w 0x2144404489f84ae 0x89414c48a19006 0xe742ee42258452 0x16142c488188453) (w 0x228e39486fe8b13 0x3bc40248a58dd6 0x15ec40248a78f76 0x1b2435648a98ae6))))) (q (q (q (q (w 0x22ae0fa836d0cc2 0x22b62be85730f75 0xc5a457c18d0515 0x186433148b185fa) (w 0x1644155466383ea 0xbd40dc82a69167 0x22de15a859e916b 0x7fa45cc2f70629)) (q (w 0x3a43d848bb8b76 0xab23a3c74701ce 0x9ac14747b18ab6 0x3f430c863a917b) (w 0x18ee10681fe81fb 0x5a45fc71d0cd9 0x1b5433948c18fe2 0xfbc14288c38d72))) (q (q (w 0x231e38386b6918b 0x121c1f788c98dca 0x225644a84709197 0x7fa466c1b5054d) (w 0x22541f843018602 0x234636a86b8919f 0x234e2c285f90b51 0xbe4177821103fd)) (q (w 0x235e39486ea91ab 0x19840fa48d98dbe 0x1c9e45187268cc3 0x6340f848a38bca) (w 0x1d9c00b48db84ae 0x42c08781050ecf 0x1f74436876a91bb 0x40c00b48dd91ba)))) (q (q (q (w 0x237e3fc87d5021a 0x1c7a314c6290e3d 0x10bc2e748e18e22 0xb64301881691c7) (w 0x8dc117831091cb 0x39406e801691cf 0x23ae2fe880891d3 0x19b6336871d0c9d)) (q (w 0xa0a476c3950a2d 0x1c4434f48ef8a9e 0x23ce1b486cf11e3 0x19ea47ac5b70bd9) (w 0x183a33dc72d0e22 0x2432e88f78e1e 0x124c10a851691f3 0x8540f848fb891a))) (q (q (w 0x15c247ec5170422 0x1c4432848ff8b82 0x23dc35549018e06 0x173a47bc36d0012) (w 0xa02481c47110ba 0x1514242490584c2 0x1acc38e869c920f 0x1072485c3651213)) (q (w 0x123a486c131087a 0x98414c490f8a1e 0x244e0c284869223 0x23b230bc6190c2d) (w 0x123c0f884930422 0x16f42b84619832a 0x24562a5848291db 0x186c35986e107d6)))))) (q (q (q (q (q (w 0x245e13885708c37 0x19fc48cc6d50d85 0x24760c281da9237 0xfb248fc27103fd) (w 0x11c2490c42b01aa 0x14043e5485d90ba 0x24961de84709247 0x249e2d485550bd9)) (q (w 0xa72494c5bf03fd 0x1b54351492b9236 0xc52496c6550d47 0xfaa497c25710fa) (w 0x15dc2d449318666 0x24d644c871e9267 0x13fc19685cb07e2 0xfb249bc48f0926))) (q (q (w 0x1ae449cc5cf0a8e 0x19cc30e86210e3e 0x183c00446218cde 0x15d449b460f8c22) (w 0x187435a83ec8c23 0x173c141871f0a9e 0x15d4246461d8c42 0x614308880c8cdf)) (q (w 0x4bc0b4461182fe 0x24ee19987b68d6b 0x172a49ec3330f95 0x247c15543898712) (w 0xcc1a2493f8382 0x250e135828c9283 0x194239ac3bf0e69 0x77c23882af855e)))) (q (q (q (w 0x251616385708ca3 0x77c32bc6230cad 0x1a063118680928f 0xda24a4c26f002d) (w 0x19d24a5c3bd09ba 0x23e40fa46238c46 0x23e60cd89428ceb 0xfc24a6c6210505)) (q (w 0x133c1de83331216 0xef41b2494f9062 0x197632e81f492a3 0xfb24a9c54d0531) (w 0x255e2e58955926a 0x120a4acc5470b95 0x1aac1b6495b8a8a 0xa3c0c989488d57))) (q (q (w 0x1c1c382495d8526 0x150c4afc6d10e0b 0x133c1b2496188e2 0x4c420e49638666) (w 0x214c34e441d8b7a 0x259e017828e92cb 0x9da4b4c7070d41 0x24241f740c38186)) (q (w 0x25b6288848e92d7 0x224b7c42707d5 0x5a2305c60d0c16 0x239c0e3460d825a) (w 0x194e383865292e3 0x24a2495c92b0801 0x98414e492989fa 0x25d61a0849292e7))))) (q (q (q (q (w 0x7724bbc3090bed 0x5424bcc18509ae 0xbd40b6497b825a 0x1e7c22d87a892fb) (w 0x260609680c692ff 0x22124c1c3030bed 0x2616301881708b6 0x16a2062c0c507c5)) (q (w 0x26142d449878c06 0x205c22d8846930b 0x15542d285730bda 0x12224c2c40b130a) (w 0x2ba4c4c6d50dce 0x12a44c2498b80d2 0x19324c2c587094a 0x3544a6498d8e52))) (q (q (w 0x15c1b4498f85b2 0x264e28085ca9323 0x26561af83ad12f9 0x14c193840b0ed6) (w 0x17040628570932f 0x5b40b382c50186 0xde41d680c5864e 0x102c409899986be)) (q (w 0x9e42e18053064e 0x102c3b5499b87ca 0x161c22d89971336 0x265e4c285a5094e) (w 0x103c3b4840b1329 0x26624cac053064e 0x103c40187690816 0x265413c8053064e)))) (q (q (q (w 0x16942e184a70b0e 0x23fa4cac997130a 0xb242b8427784ee 0xb0c4a242cb8596) (w 0xf8c13b82cb02d6 0x1dac08482778202 0xd7c1bc83ad08b6 0xc9c2c3840f0816)) (q (w 0x26142e184a700a6 0xb0e4ca85a504f2 0xdec3ba810b06bd 0x14c19389950586) (w 0x142416b85cc8587 0xb0e23182c28eeb 0x1dec19382770189 0x210413c85c308ba))) (q (q (w 0x4244be40c59032 0x3cc02b812684ef 0x11743bd48ff8192 0xeb40628277128b) (w 0x102c40c835f06f2 0x161c2d282c3081e 0x26142538053064e 0xdb444386c6818b)) (q (w 0x16fc4c1427788da 0x11b611c809a8587 0x1002443c12d02cd 0x31248dc2a11236) (w 0x116c3df40c58bfa 0x3143d985fd12fb 0x9ac4b840c58816 0x14c434895d051e))))))) (q (q (q (q (q (q (w 0x3160628577064e 0x20324aec61f1019 0x1a7422d83bd12c6 0x16b42e7871b0e3a) (w 0x253a38dc429068e 0x1c6c3df875b01aa 0xc324a7c3470852 0xc6418a82c5125e)) (q (w 0x2022497c8e902a2 0x260e3fd897188b6 0x265616c897d0f65 0x26543ad845b0e9d) (w 0x17b44978983129e 0xdec1b783790896 0x15542ba840b06be 0x71c499840f0b52))) (q (q (w 0x129402983270b0e 0x26142e1846f0952 0x9fc308492f818a 0x116c3d9895d0f3e) (w 0x10a420585ad0e36 0x1ea40c2861e8c23 0x10a430887bf1062 0x15dc20585ed1306)) (q (w 0x103c2d485550aea 0x129c25285870376 0x129e06289850952 0xc62308c40b0ff5) (w 0x314253892f045e 0x129e2088826818b 0x12a42528587124e 0x181c41344a5818a)))) (q (q (q (w 0xfaa38dc4a5018a 0x249e19985d3126a 0x263a497c90103bd 0x1ca436f494f886a) (w 0x12942fe871a92bb 0x1c6e2a68484894b 0x10d443389350b9d 0x246a4c1c2d901aa)) (q (w 0x27a4c2c2e901f2 0x8340d1409f8472 0x68c1068318931f 0x14f24cac28f005e) (w 0x152c24e48a39146 0x10d443349978802 0x175c245828c9333 0xc5428888508917))) (q (q (w 0x21424cdc5b70bae 0x267618a831904b2 0x175c2b4820d0519 0x66c43e499f8422) (w 0x26561468315132a 0xfb24d0c3c106d1 0x1c4439649a3886a 0x138423f84b0934b)) (q (w 0x14b40ff49a78b0e 0x26ae484836a9353 0x250a470c8e10dc5 0xa2a4b3c26b12ce) (w 0x21124d6c319041a 0x25542e749af88d2 0x26c62d6843512ab 0x222e251888b0801))))) (q (q (q (q (w 0x7e413681a30519 0x14402982ac9367 0x20b421a861e936b 0x14d24dbc19b0eae) (w 0x84c0aa49b98756 0x140428d88a29377 0xd9a451c5ad09a2 0x1c44381485990b2)) (q (w 0xb9c23288aa937b 0xe841c3850905c6 0x1cb42a0853d0bca 0x1bbc39487110dfe) (w 0x16b40d684a30dd6 0x220c20043878a36 0x1ca61e9834d10ce 0x1282441c8d90909))) (q (q (w 0x1b0c2a686d50de6 0x1742361c4011236 0x1c4437145d1926a 0x236646484828dc7) (w 0x1bc248dc9a50ddd 0x263437546f18e0e 0x8bc08681c88dd7 0x1efa4c6c2a90556)) (q (w 0x17324d2c7d50566 0xd1c25a49bf8a02 0x1ae24e1c5191383 0x12d235cc5011312) (w 0x1c1c37249898a6a 0x271602884b48dcb 0x150c4dec9bd0d3d 0x271e02f83c106d6)))) (q (q (q (w 0x1a7c24481d506d5 0x1c0c38e87110dc2 0x21f20eac5430e02 0x1a7e18a831904b2) (w 0x7fa370c2110631 0x4bc16649c985da 0x164417b82a89397 0x8c012828a939b)) (q (w 0x273e28089c6804b 0x2141cb839d0919 0x157c23a80af09da 0x7244c6804b008a) (w 0x166a4c6c25d04d6 0x71446089d189b6 0x3ac06f81a3131a 0x250c147820d01ce))) (q (q (w 0x1dda4c6c1cd04d6 0x211440a89d388d2 0x10240b689d113ab 0x26340e3804f0096) (w 0x239c18883150bfe 0x2c4037498d839a 0x275e24a882c8163 0x49c1358045038d)) (q (w 0x20410c49d9851e 0x255c09e84ff06e6 0x2cc21a85ad02ce 0x11d4421884513aa) (w 0x32430285ff061e 0x102440a83d30eae 0xccc4eb4081914e 0x1c7434e836b065a)))))) (q (q (q (q (q (w 0xf0421a88670d66 0x1d0442184dd00be 0xc6410882590bae 0x9b414481ff0102) (w 0x32441d85690ada 0x9e445380df01d6 0x102440a80e70eae 0xa264d787768103)) (q (w 0xc64106887d10a2 0x66c41649d79076 0x275421a887d0c3e 0x275c30285ff1086) (w 0x20ec040828d02fe 0x39c3ab8279114e 0x210a4ebc409102a 0xc6441686051146))) (q (q (w 0x228e419820d0336 0x21a4025804513ad 0x8dc3f881cd13b2 0xa9402781c693af) (w 0x175c41e42a5846e 0x8340ff84fd09f2 0x275a41ec9430632 0x7344c682a513a2)) (q (w 0x26364e88814854b 0x274440249d78812 0x275e20689d707a6 0x20ec0ff88a31285) (w 0x274417982ed05be 0x228c4e888449147 0x121c4ae86bc9147 0x11ec1a683330802)))) (q (q (q (w 0x132c0cf882d0d7b 0x274440288331182 0x484081829102fe 0x228c15380f3021a) (w 0x9ac4e689d7081a 0x48414748a3854a 0x9ac4518595055a 0xadc3e748a3854a)) (q (w 0x8c431d47cf9076 0x39c4d187568c77 0x1344c4495d8192 0x4944348081012a) (w 0x158c17c87f10242 0x11c25849898ada 0x5c277812713b3 0xa4c0cc819b10da))) (q (q (w 0x158c2b6826f1312 0x262643e87f1039a 0xa34073817f136d 0x1ddc43e8989051e) (w 0x17fc421884508d2 0x26de20688050c0a 0x2656422899513a5 0xc6411889890619)) (q (w 0x26dc0e6899504da 0x2741d784b49313 0xa342b68081009a 0xbf417d8319041a) (w 0x26242c6899d10a2 0x1fc4090812510d2 0x9b431d4081936e 0x27618c828f0526))))) (q (q (q (q (w 0x1f3c4e889b70102 0x13bc0cf886c8103 0x8d4119885f02da 0xa4c136820d03fe) (w 0x11a43bb8311051e 0x73418a85ff108a 0x24c0b642338fe2 0x2940a180a28527)) (q (w 0x1c7402f83c10c5a 0x21c04586b30e82 0x21140b6895d1362 0x18142ff89d51086) (w 0x4844348757062a 0x201411980c901ce 0x1f3c204840d0fe2 0xa944eb88a30102))) (q (q (w 0xe1c422408193a2 0x20e430285ff1086 0x210a043c7910fde 0x211418c899f070e) (w 0x3e43bb82fd10fa 0x21c18a82df0d86 0x1f441a684cb035a 0x20e43f787911066)) (q (w 0x228c3e7808113a2 0x206204898d13ae 0xbb42e186051079 0x1044040408785e6) (w 0x172c43985428287 0xa3c01289488467 0xbee21a8756854b 0x5fc015861f02aa)))) (q (q (q (w 0x1fc4090886d0516 0x39c17d89568c5b 0x18b409342fb8192 0xfac49a85ca8c5b) (w 0x4b43ab8435107b 0x18b40918849018e 0xccc4e3874105f6 0x11a441687770a02)) (q (w 0x15642ad858107a6 0x2042398805102a 0x16b43f8840d0812 0x13742ff8411108a) (w 0x15b414648a393a2 0xf041b549498aae 0xa2c0cc887c9313 0x263c145498d862a))) (q (q (w 0x1d024dbc319132b 0x263408f49cf939e 0x4844db800d0016 0x26224c6c409039a) (w 0x26743a089b780be 0x273a4ebc469108a 0x1a744eb87770d3e 0x49c4ae86b30e3a)) (q (w 0x20b426b8333131a 0x201440a858107a6 0x1f3c20684090102 0xa42359c4111146) (w 0x17ba3e7c5570ada 0x944ca498d846a 0x185c00449958632 0x273e2d682328c2f)))))))) (q (q (q (q (q (q (q (w 0xfaa4ebc2110929 0x2652350c6a1118e 0x1acc04081250b02 0x1ace4518411039a) (w 0xc52451c05f06d5 0x274435948c785be 0x21e415b87d28d67 0x50e35981430afa)) (q (w 0x140414585ad05f5 0xbdc176863b108a 0x1ace41d83150632 0xee41b684231079) (w 0x14042d681d5076a 0xccc35985ff108a 0x16041e9882d09ae 0x10240408805102a))) (q (q (w 0x1a0c38a86a9081a 0x9e441c87ef0576 0x27440a182950822 0x181404383148103) (w 0xab2043c84310f2 0x274404341d5838a 0x20620881430102 0x1b0a043c24d0e6d)) (q (w 0x20641e98143869a 0x212215dc7d51012 0x10d4316875712f6 0x1fc4280861f05f6) (w 0x21b40cf828a85f7 0x49c03182a48c5b 0x2ca152c5810c5a 0xa9409288690116)))) (q (q (q (w 0x1ddc3a082fb105a 0x2114234824d0b5a 0x17fc23984751086 0x20541e983190c0a) (w 0x103420487f1100a 0x2040e982450822 0x20604081d90b36 0x173a0ecc3070601)) (q (w 0x67c14842a5886a 0x8ec15442fb8b02 0x212c11b82ac8603 0x26f41b4462d84d6) (w 0x1a0e1e0851b0a82 0x212a359c47b093d 0x8e40b6483d8b2a 0x1282424c305054e))) (q (q (w 0x212a434c34d08f6 0x222a436c2f70b22 0xc424cac51b069a 0x1ae41f749bd848a) (w 0x1bbe38886ee8d73 0x268a388c3d31361 0x4244e949db81aa 0x21124efc9d113bb)) (q (w 0x27444ef89e19172 0x278e2ff89ae93bf 0x2744084877713be 0x2796206880493bf) (w 0xc544f3c2f513a5 0x27864e889e113a2 0x554010807700dd 0x12c0ff88e9024e))))) (q (q (q (q (w 0x5a41538239025e 0x278c3bb82f502da 0x11cc40289830eae 0x210c42285ad081a) (w 0x277c4f086050bfe 0x1eec3f8883b039a 0x26823f8c9d10102 0x102440a48e980be)) (q (w 0x1fc620889d10fe2 0x26863dd82b70f55 0x277e15c82b30fa1 0x1fc420889a19342) (w 0x42444840818102 0x159424a47f184d6 0x15a427c85d69123 0x27618a828f013a))) (q (q (w 0x17ce2f9855d0be9 0x17d64cf88bb0bb1 0x68a4f0c333105d 0x125a109c02b0426) (w 0xb442b4497875e 0x27e025809e90af 0x1702236c04b08d9 0x13ec29945c189fa)) (q (w 0x14c627d85308a67 0xd7a1b0c32706c1 0xca41f1435f864e 0xd0e192834287c7) (w 0x14d21a2c3250689 0x13e428a453589f6 0x145e27c85168a2b 0x25024f1c5771285)))) (q (q (q (w 0xb240614941864a 0xb262c589328187 0xa3a4dcc4fb1371 0x13c428649e981ce) (w 0x21c62b188708a1b 0xcea0d9c1790365 0xc7c1aa433b863a 0x14a6279852886ab)) (q (w 0x62a23ec4f508f9 0x45c45a418b82ee 0x243e2bc890e916b 0x25d24b6c57912d9) (w 0x12f443449758afe 0x24fe2ca893e90d3 0x271a27cc4f911f9 0x130c4ca48fd849a))) (q (q (w 0x18662bb8618932b 0x1a0a4cdc5791335 0x13141c346838986 0x185630a8008870f) (w 0x2ea004c6130011 0x19640fa40bb8c66 0x18ce32d81f48c27 0x8b20fac65f03e9)) (q (w 0x1a9c1b6422d8cca 0x196e354836c8cb3 0xdb232fc6ad06d9 0x1b6423e436d8d5e) (w 0x1a9e36e847c8ccb 0x154223ec6db08f9 0x1c5c2da45518e1a 0x154638e85508b6b)))))) (q (q (q (q (q (w 0x18ba116c7070459 0x1a3431f462f8daa 0x18c634686308c7f 0x1a4205dc68d0175) (w 0x1c4c309468d8e26 0x196638986588c27 0x196a319c7150c65 0x1c3c31b465b8e2a)) (q (w 0x191e38786468c6f 0x1a3a324c70f0c91 0x1c3c34a468f8e1e 0x199638786648d23) (w 0x7d2004c6fb0011 0x1b2432241f58df6 0x1a5636486968c8b 0x197a30ac6c90c29))) (q (q (w 0x1a2c315465f8d92 0x19a634586688c57 0x5a1bbc377002d 0xc9400b43298652) (w 0x1a2e3c18016864b 0x5a34bc7ed002d 0xc9c00b431b8636 0xcae1958016864f)) (q (w 0x5a1b8c371002d 0x1e6c00b437d86fa 0x1ab63f280168d53 0x5a357c7d9002d) (w 0x1fe400b46c98fea 0x1b663ee80168dab 0x5a36dc7c3002d 0x1f8400b46dd8fd2)))) (q (q (q (w 0x1c1e3d780168df7 0xe0200bc74b002d 0x3c1c04015802a 0x4e0098380801f) (w 0x1a9a1c0c57712cd 0x5f423e46a782fa 0x19960be866488fb 0xa9a386c57d133d)) (q (w 0x131c2cd470f927e 0x1c5626e88fc8e27 0x266a30cc4e70c31 0x12f435e47178bf6) (w 0x1c760c284888d7b 0x3c00980151181 0x40c192474b9076 0x1c6c1404783821a))) (q (q (w 0x1c9438f86230dc6 0x61426885010b9a 0x6ec2ca84b08e37 0x1ebe15a859c8f37) (w 0x20c23e1c34d0f71 0x64c14847d98666 0x1f8626988308fbb 0x12123f2c4d90b35)) (q (w 0xa042a286710dca 0x14040c284d10e36 0x95412c89c88fd3 0x1fa23f6c319062a) (w 0x22238dc71b0a92 0x8f405640898c56 0xbc146423d8462 0x1fa64d9826d0c57))))) (q (q (q (q (w 0xc54386823103fe 0x5523fac09d0632 0x172a3fcc28b0426 0x214c42d84850a8a) (w 0xf5c1ea88f691fb 0x24fe1de836a91ef 0x152c145817f090d 0x259e1f883eb0192)) (q (w 0x259a4cdc2150a29 0x266a4cfc89310a6 0x1764146899b8732 0x26ce2ae85630bae) (w 0x176c2ec82111175 0x18742a4894c9177 0x25362db85f08c3b 0x68a3fac57d0fe9))) (q (q (w 0xa34147802f042a 0xbe2ed85d90ad2 0x68e13687e9051d 0x1fa612c825503fd) (w 0x17b24e3c1ad0d65 0x5dc0ed49eb8a32 0xf7c48649ed82f2 0x1fa43a045b98b72)) (q (w 0x1bdc286490d9076 0xbd415546f78cbe 0x27be2cb826b0236 0x27c626d84d11059) (w 0x1d8a4f9c58f1299 0x1dea4fac7d505fa 0x27d64fa82f505ee 0x23044fbc08b02d9)))) (q (q (q (w 0x17ec17e89f293f3 0x27ee0d684a093e7 0x1d2a4fec3990bb1 0x226c2ec83990872) (w 0x6ac14e44398b6e 0x280628d849c93ff 0x11c2501c0770159 0x13cc29d43bb8776)) (q (w 0x12143c54a0589e2 0x54a503c17702fa 0x14042414a09827e 0xc8c3f187f31417) (w 0x16b44df4a0d863a 0xc4417b8608941f 0x16c42e74a118632 0x17da50ac2d31427))) (q (q (w 0x8842f24a178b1e 0xc741f54a19843e 0x17ec44d4a1b8642 0x287e184894c943b) (w 0x87610f821d053d 0x172a510c21f0531 0xf42504a2392b6 0x28961d3849c807b)) (q (w 0x120a01ec03b0079 0x13fc2ea4a2788f6 0x256e4ad85cc8bab 0x3c00a80130d59) (w 0x28ae32981de9453 0x1792516c5ab0bed 0x4c36c4a2f8b66 0x28c64098015001e))))))) (q (q (q (q (q (q (w 0x11c2519c5650bed 0xf541f548f391e6 0x112421e874a946b 0x28e62dd85dc946f) (w 0x1bd251dc8e10905 0x115432f4a3d8d02 0x11543554a3f88be 0x17e444d4a4188be)) (q (w 0x13fc20f861a9487 0x29162db8a430bb2 0x17da523c5010a85 0x17b44204a498756) (w 0x101227ec4fb09fa 0x15ac2584a4b868e 0x140430d4a4d880a 0x214c241461b8852))) (q (q (w 0x20ac34f873c949f 0x12ac11d81c68e7b 0xabc0ef4a518962 0x18ae315828e855f) (w 0x290a529c23f0a65 0x22c05649fd93fa 0x295e214861e94ab 0x120a512c34b1449)) (q (w 0xd92285c3310a16 0x12b252cc31f063a 0x178425584a5894a 0x30409f4a5b8b0a) (w 0x11441b9844c94bb 0x146c2d68874889b 0x17fc4d6885088a3 0x2762be809c935b)))) (q (q (q (w 0x1f943d24a5f8c0a 0x752531c41114c3 0xd3434141d58b2a 0x276602289d88d07) (w 0x722532c5fb1171 0x299e029823b0952 0x29a62e7827d07d9 0xc6418a88d50bad)) (q (w 0x29ae1e1854291ab 0x257e2a0895f08e1 0x27ae1a689eb0939 0x174a536c4cd0b35) (w 0xf0c238485d90ba 0x16540e44a6f82e6 0x14442ee4a718472 0x29d610885dc94e7))) (q (q (w 0xc42452c8a50945 0x17f445c4a7784b2 0x29ee2c1828e94f3 0x1e9453ec5fd0629) (w 0x11743af82fd0fca 0x1d7e53187a10f3e 0x1d7c530c40b14c1 0x1d7c530897e8ebf)) (q (w 0x16a23afca630f42 0xbf418a497f8b0e 0x12ac06284ac94c3 0x138423f866e818b) (w 0xc0611f83008cdf 0x3124d3c1c5134d 0x298e2c384e108fe 0x29fe2c384e10b51))))) (q (q (q (q (w 0x282a540c7e90631 0x1c9c29d4a8388f6 0x2a1619988ca8e4f 0x17c2543c7e90621) (w 0x5fc47e4a898bfa 0x177c46b89969517 0x250c176863a932f 0x2a3e46c83ee951b)) (q (w 0x1212548c33307e1 0xfb2549c47b0972 0xa6220bc415082e 0x1f8a54ac17902f6) (w 0x29b43f144cd899a 0xc54162863a952f 0x10a450d4a998632 0x1fdc38587649437))) (q (q (w 0x230e46182828e17 0xa2a3d6c8b70f59 0x3541414a9b832a 0xc8c18f89fa953b) (w 0x2a6654c828a953f 0x2a8628885791135 0xc52551c6230dd1 0x10443ef4aa58c06)) (q (w 0x2aa620587da954f 0x2a7a555c06d024d 0x102c3f74a9f8996 0x2abe2bb828e955b) (w 0x1fba558c5190939 0xc7c4a84ab38822 0x4642024951863a 0x243c1a18492956b)))) (q (q (q (w 0x120c42a853a921f 0xd944b28a0c90ab 0xc7418f87e3099e 0x2ae620787d6956f) (w 0x17b62f68a530be1 0x1012529c06703dd 0x21f41884abb86b2 0x2afe3f287ee957b)) (q (w 0x49a2d0c4df0b41 0x3bc04e4ac180ce 0x2b1613085509587 0x1682563c2610505) (w 0x12dc2cd45a1856e 0x2b2e10b85169593 0x2962566c47f0925 0x2802567c6f30d46))) (q (q (w 0x161c3fb87e70986 0x2806191831f0b0a 0x1f7a559c7e51565 0x29143eb4ad192a2) (w 0x214c3fb8a0d081e 0x29643ed869d08b6 0x12dc18e87e30816 0x291655987df077a)) (q (w 0x13843f38acf153d 0xef425b87c1148a 0x27aa522cab30fbe 0x214c46b8a0d0b6e) (w 0x1fdc34e869b0b0a 0x102c3ed845b14b2 0x1e6427284e70fce 0xc8c25b83bd148a)))))) (q (q (q (q (q (w 0x16a2506cab30fbe 0x280650688d71402 0x2964261897f0fcd 0x1f7c1de8a010d36) (w 0x1c2a500ca0d1566 0x102c3ed845b08ba 0x1f7c50085530aaa 0x116c3ef470b9566)) (q (w 0x1c2c2fe87f71566 0x1ac18d470b9552 0x39c0a84a0180ce 0x1fbc54d84cc941b) (w 0x6f40f644cd8e16 0x2a5c26081950fce 0x37c0758a010636 0x133425b870b0fde))) (q (q (w 0x13342d08798899b 0x13363e0870b0fde 0x1334385859b0fdd 0x1c2c3f787c10f5a) (w 0xa9c138863a899b 0x6ec0f681ef055a 0x131c26f87e70f32 0xab2385c4cd0fd6)) (q (w 0x1e640dd8a0104e6 0x133426384df0fce 0x1f062ca87e68f5b 0x65c500c1bb03d9) (w 0x137c26387990fce 0x40c18d8123099a 0x2b242cd84cd021a 0x104422e87de948b)))) (q (q (q (w 0x4443ed8a450fde 0x296626681090eca 0x1c3a54fc5fd0b51 0x2ace26687eb03b2) (w 0x124a23bc5ff08ed 0x13843378ab3042a 0x29643f287ef0aea 0x116c3ed4ab388fe)) (q (w 0x1fdc208840b0fbe 0x49a559cabf1566 0x1eb43854acf8192 0x1eb62cb82b08e17) (w 0x2b4e55987130fcd 0x235c44681a70941 0x117434d87f70eca 0x1f6c261895108b6))) (q (q (w 0x1fbc208840b0fbe 0x296455987e715a6 0xc7e2668323063e 0x107c27f88650fed) (w 0x15cc498848308b6 0x1a7455b889310a6 0xc842678951077a 0x2ae43f18323063a)) (q (w 0x1fba432c31f0ecb 0x1f8c432888d94da 0x107c2ea4865863e 0x9ec2a845d58906) (w 0x2ace17b82a694b3 0x1f6c556831f152d 0x1f8c4468aa710ca 0x6ec156431f863e))))) (q (q (q (q (w 0x2a5e2078abe90cb 0x12dc26387c10e15 0x1044568470b899a 0x27ac3f347c18d46) (w 0x17e42db85a909c2 0x1a744498a1b0fe6 0x1fdc3b2857512a2 0x2a5c3eb832308b6)) (q (w 0x1f0437984cd0b16 0x1e623b2caa9154e 0x135c01387c19402 0x13343f183451282) (w 0x130c3f384b7063e 0x1f021a2ca970eca 0x1334013803309ba 0x8fc0ff47c1896e))) (q (q (w 0x64415682a704e2 0x1f5e26687eb0376 0x123c3eb84dd0f31 0x1f043c18343072a) (w 0xd142ba8a6308fe 0x10443ef84c30fce 0x13342c58765096e 0x166a18fca97063e)) (q (w 0x291418f87ef0e16 0xa421a2c31f0fde 0xa42385c26b0b02 0xa462c0819501be) (w 0xd143f1831f1119 0xd162c88976863f 0x1c2a09bc1370599 0x54357470b832a)))) (q (q (q (w 0x1d964018013001e 0xa323ccc2350a69 0x227a3e0c19504da 0x165415447d784a2) (w 0x1f9e2c684aa8fc7 0x21a41a681d106cd 0xe2c20a836c8fd7 0x10562ca89168717)) (q (w 0x1fce17182e71155 0x6ca019c0330341 0x89e24e84a1044e 0x28923fbc47f0f35) (w 0x28e40ff48038986 0x33c06b8616911b 0x4f6162813c913f 0x173400f86170715))) (q (q (w 0xb1614085cf0506 0xa9c02481090131 0x4f40b3409988da 0x276301809c827b) (w 0xe2e2d682d911c5 0x10122e6c2d70b9d 0x1fda04dc09b06ae 0x27fc0c547f789c6)) (q (w 0x197430a864701f6 0x82c2e948e38cc2 0x9041d785328417 0xb5c1058280922f) (w 0xc52105c85b117e 0x254617b89418bfe 0x1e1a463c8c71529 0x1e244bbc40b08b6))))))))) (q (q (q (q (q (q (q (q (w 0x17f4303879513ff 0x1df4385878a9403 0x1af225dc4c90976 0x3ac17d46bd87a6) (w 0x434081868b05f7 0xef4479470b84d6 0x102c22e87869437 0x128251cc7f10eba)) (q (w 0x5f40bc8a45869a 0x1e2c2808484952f 0x2a9e54b878d09c2 0x1e22554c85311ae) (w 0x28e651c8aad8822 0x1e2451c89770f29 0x146c24f49778822 0x1e2c2808a069473))) (q (q (w 0x25dc5648790956f 0x2afe19984869573 0x1e42564c17d02ee 0x9344f64ad18b36) (w 0x1e3c30287ed0e66 0x40c3454ad38102 0x2a340f74ad5821a 0x1a2c0dc8067054e)) (q (w 0x2ae43c780df01d6 0x12ec2cd4ab98aa6 0x1e344bb87911572 0x3ac3ee44bb8b2a) (w 0x9ac2a984bb15aa 0x2b54075884c8977 0x2ae62ac80c68fbb 0x1e3c145818d1391)))) (q (q (q (w 0x12ec3ee884b0c5a 0x37c075868a8c5b 0xab40dc862d1393 0x12ee13584bb0fba) (w 0x22f415681c51391 0x1e2c2ca85810e16 0x9ac26484d50f1a 0x12ec3be89770f22)) (q (w 0x12ee4bb87910b36 0x18b60be81791471 0x10fe21f85150bad 0x1f5c2fa82c70f82) (w 0xc6418a870d04a2 0x12ec2d08780858f 0x1684163877c8b43 0x10443c8857d0f1e))) (q (q (w 0x103c3c242c78c0a 0xc54386887c8b43 0x1d722fac78f0632 0xb1c3c485f508ba) (w 0x17d62058786858f 0x167c3c842c7858e 0x1f7626c87908e17 0xb1c3c8859b058e)) (q (w 0x7aa4bbc603058f 0x25dc56841eb831a 0xb1c30187dc92ef 0x19ec2f242c792ee) (w 0x1f7632789ec8cf7 0x10124bbc3950685 0x1e2a4e4c5f70ace 0x5dc2738a398c3e))))) (q (q (q (q (w 0x154256bc42915ab 0x2b660be817b07a6 0x2a5416f85a7062d 0x214c3788aa6952b) (w 0x5f40bb86790cfa 0x224c4334aa7896e 0x1e144f684290c9e 0x2a5420780c9048a)) (q (w 0x1e241638793024e 0xa7407984b70822 0x12ec3c0817b02f2 0x193225dc40b0f0e) (w 0x15c0ee864f1552 0x5dc0bc8aa70976 0x1e1c163879302fa 0x252a25dc4b70816))) (q (q (w 0x2a5c1a686f30d46 0xdac19985a09553 0x1a8c380854303ae 0x140424286e710a6) (w 0x1e4c25b817d02ee 0x1e2425d83bd058e 0x17f44ce4adb8822 0x1ccc2a0851b0f2a)) (q (w 0x235c02f81d70dfe 0x13843c68a971552 0x12ec1de8adb0f16 0x1e2420587870f1e) (w 0x2a5a0ebc4b70822 0x1e2c3c685011106 0x75c3be84e709ca 0x1e4c0be8177096e)))) (q (q (q (w 0x75e2058787058e 0x1614163c45b0f29 0x1cce2fe89328977 0x1cca3c3c41113fd) (w 0x1e1c3ca87338b0a 0x10a443341d783ae 0x13640eb8ad08f0f 0x13e20ebc1d70f22)) (q (w 0x220e2478493072a 0x1f02499ca6d0f15 0x1c4c3c847c18b02 0x2aa63f2879093ff) (w 0xd7a3c2c785081e 0x2b6e2568ad18756 0x2b7625b84e7156d 0x1e2256fc24513d9))) (q (q (w 0x13843c644bb8976 0x1ac0c781f095c3 0x6d43eb868b03fe 0xa9c13982710372) (w 0x1a2e17b878f1166 0x1d72571c1bd06bd 0xbd43ca8ae588d2 0x104425d4ae785ee)) (q (w 0x16a42ba8a388977 0x10a422d87950bfa 0x1e140bb84110f12 0x2a5225dc4bb1473) (w 0x2a5c37a865715be 0x1df427082b30f1a 0x1e2452b8ad70f16 0x5dc25d84b70822)))))) (q (q (q (q (q (w 0x2a563c281d70efe 0x2a5456bc8b70f21 0x16a254ac1d70efe 0x17145038575154e) (w 0x5dc0bd82811402 0x214c45f81d70efe 0x16b43ca85850cf2 0x16a42ba8ab682ef)) (q (w 0xacc3be8add0bfa 0x1ebc3c8858502ee 0x1e5442981d70efe 0x2a5433c8ad90b5a) (w 0x12dc25d41778f0a 0x75c3bf8ad702ee 0x17c42df87d682ef 0x11743c485ff062e))) (q (q (w 0x12dc34581090eba 0xae43be878f0b36 0x1dfc2cf82f70b22 0x12ee0bb878103ae) (w 0x13060dd84c10f19 0x1304153810915c9 0x12ec3ca859b15ce 0x75c3bf82b90efa)) (q (w 0x12ee2cf81770f02 0x28e2260c4291559 0x162c3c284c115aa 0x5dc3c084bb0f22) (w 0x1e442c58a388983 0x16fe0bb87810976 0x1a2e2d688b90f29 0x1c643588a6913d9)))) (q (q (q (w 0x1a2c2a886250c9e 0x5f40bd8319048a 0xb1a3d7c1d70efe 0xf4c21487af0bfa) (w 0x13043be81770f02 0x12ec3c885bf096e 0x15443ee42c78f0a 0x20418c868b048a)) (q (w 0x5ec16387890c0e 0x1e443c283d302fa 0x1df40bb87810976 0x5de2df84b70982) (w 0xb1e1ce82170a29 0x16d225dc3fd0825 0x116c22e845301fa 0x160f98007000a))) (q (q (w 0x1e2a003c4270775 0x18b43c684e11592 0x18943ca86ed0dbe 0x5ec2d585b70aa2) (w 0x281a07ec4b702fa 0x1bb436f8a9715c2 0x5f40bd85510c4a 0x5f625b8aa907a6)) (q (w 0x2b4c20080050f11 0x1bd437986571232 0x1e343be834d152e 0x5dc3c984e109ce) (w 0x12dc554829507a6 0x7ce4648930800b 0x5f4002878b140e 0x107c27f84b707a6))))) (q (q (q (q (w 0x16a407e85d90bae 0x2aa42b983d30b16 0x231a002c1770f26 0x2a5c15986f50d02) (w 0x1384273878d0efa 0x12dc55481d70efe 0x24c420f85d882fb 0xeee56486e711a2)) (q (w 0x15cc1dd817d0f15 0xf4c55480fd096e 0x1d7207ec1770f26 0x1e341a6898511aa) (w 0x15742c285870f2a 0x5ec0bc80fd0b52 0x2aa42b983d30f1e 0x143c081770f26))) (q (q (w 0x5dc3c98aa90c06 0x3f622185d8800b 0xfea002c0050b41 0x1438541778ace) (w 0x5ee13889ca82f3 0x1f5a0bec00513fd 0xd7c4da8a5304e2 0x6ec27184ad0756)) (q (w 0x1e3c2ca87f708fe 0xeec0be878c8777 0x1e0415c877d07fa 0x143c88179056a) (w 0x1e4449981d70efe 0x1655485f5000a 0x22ca0bcc2450631 0xc8c23e417d85ee)))) (q (q (q (w 0xeee191866483af 0x2b2a191c3230d4d 0x15cc521439d873a 0x13062fd8aa088fb) (w 0x2a22062c5870189 0x16dc4fe45a18b0a 0x16fe2a989b28b6b 0x1bda21cc57b0871)) (q (w 0x15f4017457b89e2 0x26e2c9809a805f 0xf361e7836f0799 0xf3e257855f0965) (w 0x271a148c26f0521 0x17e42da44af897e 0x1084213836c8967 0x17d623d89128b6b))) (q (q (w 0x27aa316ca5907dd 0x199637685550aa6 0x1a2e2ed82c702a9 0xafc05c803d0ce9) (w 0x76c1428281043e 0x195c3118911053a 0x140d682610d02 0x76c10182808ceb)) (q (w 0x98432b86230cea 0x6c1424203835a 0x133413086230406 0x14e42424203852a) (w 0x12bc27982030dd2 0x6b425f81dd03b6 0x26ac1f5420388f6 0x14e61e98333095f))))))) (q (q (q (q (q (q (w 0x121a33ac58b0b51 0x235c4b486e50fd6 0xf4c49886b10d6e 0x2a8c24346a788f6) (w 0x164450f46f3850a 0x173c49a89a28def 0xa62385c5490a9e 0x127a3aec2bf0582)) (q (w 0x88410f877d92a6 0x1e061a6849c8eff 0x20ac514478588f6 0x1e2e2fd85da8f13) (w 0x11aa26ac4d50f51 0x1002235c65b0d8e 0xf7c20246c7869a 0x10c41c483ea87bf))) (q (q (w 0x3621c4c85b1126 0x366002860b0c6a 0xd23c6ca6d1075 0x3bc426478f873a) (w 0x118c22e88188f23 0x1dac22d877a8f27 0x14b41e747938f26 0x17a42f38570879f)) (q (w 0x17a60b987408bcf 0x294c3cac7e51181 0x160c147826f081e 0x17da3d7c25101de) (w 0x8fc4e247dd8a5a 0x2af40938311023e 0x239c3d781e709d2 0x101c3c881fd04a2)))) (q (q (q (w 0x158c45e8a9b081e 0x160c147826f0ada 0x47e077828b031a 0x47c0ff878d1139) (w 0xa2c0c6828f04da 0x47e207858301de 0x216c2808907137d 0x13ec4d441e790a6)) (q (w 0x13ee2c684b503fb 0x3622c1c5f911e9 0x23da06cc0f501f6 0x141c1f683f1066a) (w 0x15ea3c6c0050b92 0x15ee29d8541040a 0xa6c14c803b01fd 0x119423388aa81ff))) (q (q (w 0xf140074791800a 0x15ac1fd43c5878e 0x141c343c78aae 0x182e002860a870f) (w 0x23da004c0050011 0x1430b47af800a 0x183e002860e8c2f 0x198230ac0050c29)) (q (w 0x143314661800a 0x1976002865c8cc7 0x18ca309c0050c25 0x140fa4633800a) (w 0x1fae00288aa83eb 0xb123f9c0050fe5 0x1444f42c5800a 0x1600288e29057))))) (q (q (q (q (w 0x213620784071029 0x20a244ec0dd1181 0x2302414c4e509ce 0x6ca44fc0dd01ca) (w 0x2e401e86150c96 0x166442686108367 0x192e42f82ac8c23 0x1f52455c82b06d9)) (q (w 0x231e33a85a90b0a 0x2a1246ac3bd0a81 0x161c41b48e388f6 0x4c37d48f78b0a) (w 0x241e4108015001e 0xd92489c61706d9 0x19ec48849338692 0x19ee0d7852705ce))) (q (q (w 0x253a4a9c1850509 0x5524c2c9830a92 0x44415549a9842e 0x1aaa4d5c56f0ac2) (w 0x247a4d9c45908a6 0x162c15382ab036a 0x7660ec85f6923f 0x21924dac32f1225)) (q (w 0x61452b48658b2a 0x27060d389c0938b 0x7824e3c59b1075 0x138c24749eb830a) (w 0x27f61ae8ab493db 0x13f24ffc1ad1221 0x204c22d88410b0a 0xdd4208840b120e)))) (q (q (q (w 0x21821bac37f06f6 0x146c46a437b8b5a 0x13f628487ea86ff 0xa9a3c0c54d0f01) (w 0x3a409348618222 0x281e1a683649403 0x9840f0866d0501 0xc41a1466d830a)) (q (w 0x123c019848c943f 0x28a607281268067 0x5b251cc04d02d9 0x1d7a521c04f0096) (w 0x4241534a598102 0x29b613582a894d3 0x542542c10b024d 0x1a62544c1530052))) (q (q (w 0xccc2fa4a958c2e 0x1140f281c88beb 0x2a5e029836083cb 0x2102550c51f0fd5) (w 0x181c41085fd08b6 0xdd6205881306ea 0xd92409c6e50905 0x2106241882192ca)) (q (w 0x259628285030fd5 0x2a8e2e589351261 0xd82553c1850501 0xdd44e3404d809a) (w 0x98e131828086c3 0x271e19984231469 0x61e0c38339090d 0xce632e81ab0c1d)))))) (q (q (q (q (q (w 0x14ea2d9c5b30fd5 0xe2251ac541040a 0x69c522438987a6 0x127e2a2849e948b) (w 0x1502554c06b1451 0x3ec3074aad8456 0x3fc0048638956b 0x3fe199899e8013)) (q (w 0x183a31cc333111d 0x136441d488f81ae 0x15021b0c36106ea 0xbaa1bac3a70742) (w 0x140447e43a18d0e 0x20ee0d384b08d0f 0x1a120b2c12f02c9 0x1fe20fac2dd03ea))) (q (q (w 0x1a163a882dd81ce 0x14ea4cfc6050631 0x7fa1cfc39f074a 0xd8415582ed05e6) (w 0x10942198912874b 0x13d4312443381a6 0xcbc1b644f589ee 0x2ade17a831489ef)) (q (w 0xd340ebc65f03ad 0x92432e43498692 0x108c3554ac98496 0xb441314acb8862) (w 0x13de27b83ea84c7 0x17da569c04b0391 0x55256ac16d075e 0x178c2514ad780fe)))) (q (q (q (w 0x252a56cc1ad13fe 0x16c1b34add80b6 0x6b42514adf869e 0x29c60258a7095c3) (w 0xc52219c0cd0865 0x21424d6c361135a 0xd840ff485186c2 0x21f61b0887c83ff)) (q (w 0x1862387c3610e1d 0xd8447d461986c2 0x1c5e1b0871691f7 0x1a7a31dc3610c75) (w 0xd84007469f86c2 0x1fd61b087f4801f 0x26723f6c3610fd9 0xd8445d499d86c2))) (q (q (w 0x1fa61b087e89177 0x52009c3610025 0xd84543401586c2 0x2a661b08a98950f) (w 0x2a02546c3611519 0xd843eb4a8186c2 0x22361b0888c8faf 0x2af21e2c3610789)) (q (w 0xd8448f4abd86c2 0x7661b081d8923f 0x5b21b0c17308e1 0x29c40b64ae5922e) (w 0x42417a82a70556 0x16044f44a7184d6 0x1a1634287b495cf 0x1fcc3f582e108d5))))) (q (q (q (q (w 0x2bae280848895d3 0x1aca05dc12b0175 0x224c498412b834e 0x2bb642883148d67) (w 0xda2577c31904ae 0x2894235405980b2 0xc4220cc5450832 0x2bba235c87d0fae)) (q (w 0x6440f84a258bf6 0x1f042dd843e95e3 0x94438687d71176 0x1f5a21fc57d133e) (w 0x2bce18c831505da 0x41c04a813d02d9 0xf601e8226827b 0xa02113c0730069))) (q (q (w 0x138c5664af58a92 0x2bd657a85ce959b 0x121a57bc34f0801 0x1e428a4af988f6) (w 0x1e60aa85dd00ee 0x1f762c6830b0fb9 0x2bba57bc0fb15ed 0x6545664afb8bfe)) (q (w 0x39437d4acd8b02 0x4bc0ff4afd81ba 0x5540a8807715ff 0x16040ca89429603) (w 0x21c40c683a49607 0xbfc0ff4b058516 0x65403c42ff860a 0x15f4147828b0ad2)))) (q (q (q (w 0xc162ad89ca80f3 0x3c00a8013002d 0x2c1e0bf8484802f 0x282205dc2650175) (w 0xbb40ff426581ba 0x2c2e28f85409613 0xf94586c46f0825 0x15a41144b0f87fa)) (q (w 0xa3c03c818d0106 0x3c42be828b02aa 0x5ac024816880f3 0x11ae097846a8453) (w 0x8a6235887d0451 0x95c588c46b02a1 0x96c0414b138622 0x2c440a783110736))) (q (q (w 0x10fa235c46b10fa 0xb340ff443f8c0a 0x10cc30b84f69623 0x19c08381268867) (w 0x34c066843289ef 0x6d40dd81e4819b 0x4245348311024e 0x95c43e40d385ea)) (q (w 0x18140f2c3150632 0x29a61798b088867 0x17924dac3351369 0x138c0f64b098a46) (w 0x1ad40ff4b15837a 0x14f258cc2ff162f 0x183c5654b1b8a46 0xfac58ec0cf01ae)))))))) (q (q (q (q (q (q (q (w 0xb642e84b1f87de 0x23022e8c9db086a 0x12c2089c1170226 0x12b208bc4e515b6) (w 0x1e3c2484adb9372 0x20bc4f084868f1f 0x2c8e11f89b89643 0x264a592c26b155d)) (q (w 0x2bca49ac931126a 0x2c9e22d87b50c0e 0x2bca594c4110f69 0x17f45794b2b8c06) (w 0x26d41f74b2d8f7e 0x3041358b04965f 0x6e40ff88c1059a 0x64c53482a9036a))) (q (q (w 0xa2c4388555031a 0x2302582c26b117a 0x2c1405e810d01d6 0x279c4254b318b36) (w 0x212e43688450aa6 0x6e416680bf1181 0x157446682a703fe 0x250c0c683a514d2)) (q (w 0x2c14598884b0c56 0x2c9205fc26b0b36 0x278a425c0bf0242 0x162c42583a5031a) (w 0x3f205fc26b017e 0x2c8c3cd40fd8c02 0x15b415384e510be 0x2cba156c58b055a)))) (q (q (q (w 0x11e449b46019126 0x250e250884b8a8a 0x1ed24f1cb271659 0x15542d049e788b6) (w 0x278c3dd4b0585ee 0x25fa05fc59b017e 0x41c460497f89ca 0x10d449a49e38202)) (q (w 0x22bc2354b238eae 0x1ddc078c0e701e2 0x16b4591859b08d2 0xd9a235c59b07a6) (w 0x1bfa457c96900ae 0x2bec4224b23932e 0xa3a235c59b08d6 0x9bc071812d1572))) (q (q (w 0xf94235841281c7 0xef444a446b87fa 0x10fc41148959262 0x166c2358843161e) (w 0x49c03588c0887f 0x2bdc066446b89ee 0x20cc4a489ec819b 0x3244ab872909fe)) (q (w 0x3c43ab84351536 0x21142d684690eee 0x6542c083d315f6 0x20b41fe83e50826) (w 0x2112078c59b087e 0xd3457d84a30a36 0x7a44198413034e 0x1ac40338b1511ae))))) (q (q (q (q (w 0x11ac075895d1182 0x3cc07c87770522 0xf943e087d701e2 0x2fc1fe87d107a6) (w 0x166c21f882d032a 0x1f043eb899e81e3 0x27b62cd8843105a 0x166c4f68b0f1045)) (q (w 0x25b64b681fe93db 0x3c621f80f113d9 0x8bc3e0894912d9 0x26d221fc1ed03e2) (w 0x39c145496d81ea 0x1adc2a2881293db 0x204e2808931126a 0x21f418a4ab9886a))) (q (q (w 0x2c9620880f095f7 0x1c8c24089231445 0x24c435b88d10dca 0x1f4c49e87c90852) (w 0x2c9424080bf07a6 0x1bec08080e29247 0x39c22d876d09ee 0x2c944f6819308d2)) (q (w 0x13942968a5a81c7 0x18944378418927b 0x120c36f85df11ae 0x24f440e847b069a) (w 0x209c28089270862 0x207220cc33307a6 0x18940ff847b127a 0xa3c12f856d04da)))) (q (q (q (w 0x10640ff425f8aee 0x171c147856d04da 0x2bac36f825f0a92 0x39c1e988270c3e) (w 0x63452b83330aee 0x133407189ed02fe 0x248c59280f1017e 0xccc55c875081c7)) (q (w 0x10a41e9881284bf 0x97e1e9825f0666 0x97a20cc5fd15dd 0x1b22071cb2501c6) (w 0x209212fc06b00ce 0x7c06c45c788b6 0x177c1f784870d8e 0x1a7434d889310a6))) (q (q (w 0xf4c23d834d06ca 0x7fc13689e881b3 0x2c841a388208c3f 0x24f40db8479079e) (w 0xa2c0bf818d0c3e 0xef406c883509ca 0x50407385c7108e 0x12044f08577099a)) (q (w 0x1a7c3bc43cf904a 0x5cc0b788850e86 0x1d64215845b112a 0x248c0718825079e) (w 0x3c405f83d3164a 0x1bec035861881c7 0x65414884f70f9e 0x116c073881b0eda)))))) (q (q (q (q (q (w 0x106441843cf88d2 0x10441e789ed032a 0x250a1e7c0e301e2 0x7b43e681a7069a) (w 0x1ac403388d7162a 0x32407589a30db6 0x65414884351536 0xf4c3e5874909ce)) (q (w 0x3344d145c78aee 0x114c22c88930bbe 0xf4c23886cd0d96 0x17f439e40cd886a) (w 0x187e0b9816f0ede 0x249239ec977091d 0x224c41886cd0c3e 0x206c21a89a308b6))) (q (q (w 0x24da3a1c3d30ea6 0x16b43a884351292 0x11e4250474988b6 0x20740d38619069a) (w 0x1ac458a81ed11ae 0x1d4437d89a300ce 0x20da3e7c4e707a6 0x19c58a81ed148a)) (q (w 0x139c39948218daa 0x1ac446b884b1042 0x1d243e7842907da 0x3ac208874309ce) (w 0xf4c14580c901be 0x3c407183cf0aee 0x187c1de80cc8e87 0x104440d845b1062)))) (q (q (q (w 0x171c3a181950ea6 0x3c405f84cd079e 0x11e430c40cd81c6 0xfb435888d70942) (w 0xd3420888250856 0x3ac3648b15106a 0x27b43ac8a9b0192 0xa4412f81ed034e)) (q (w 0x33441784e7032a 0x33607883d301c6 0xa3413687d70631 0x25b2071c5770c06) (w 0x1164363836508a6 0x97e1e98af7069a 0x11f2146c4e5130d 0x3321e7c4b30a2a))) (q (q (w 0x207223ec0f1013a 0xa3441b84b388b6 0x10441e783d311c6 0x12cc47b428d8aee) (w 0xa342c383d311c6 0x5fc23e80c90822 0x3c406680e3031a 0x11f622d8830851b)) (q (w 0x206c0c68577079e 0x3c4071828d0822 0x65421f40e3819a 0x19c195890e851b) (w 0x654148828d00d6 0x15dc1f280e309ce 0x2102066c0cd01e2 0x286458d40e38a02))))) (q (q (q (q (w 0x123c018897681e3 0x6c4361428d8926 0x17f441b429186a6 0x12ce28384fc887f) (w 0x166c27ec4110f75 0xef412f45c78f6a 0x166c3dd84e50f72 0x31428c88d48c33)) (q (w 0x7c4122822f0396 0x21a43dc461f83da 0x7b430f81a7037a 0x1b439a85388c3f) (w 0x5fc30f46c380ae 0x235c2cd87bb14ae 0x1adc4b486190e0a 0xf4c49886b10bbe))) (q (q (w 0x1b0c05f84cd0f56 0x282a30cc0cd0852 0x1adc372861908f2 0xf4c2e384291262) (w 0x11e6066893b0f6e 0x83408b800b0349 0x155c2a981ed03de 0x10dc22080148b8f)) (q (w 0x33423c87bc8c33 0x1efc2c28a9e88f3 0x139c20887b508b6 0x3343dd84790aea) (w 0x14d425544798b36 0x161c08b835f036e 0x1b0e46c83ea8c3f 0x13f239ac2fd0b41)))) (q (q (q (w 0x25fa27ec59b019a 0x13f44f347438c06 0x10ac3594749819a 0xef44b180d90d3a) (w 0x17e44bf87b90f86 0xf4c49d87490f7e 0x15cc05f87ab099a 0x1ed42cd87bb08f2)) (q (w 0x2fe06687b709fa 0x25f406cc57311a5 0x166c3dd80bf09ce 0x33427e87b508f2) (w 0x3362ea83ea817f 0x216223cc52f0bed 0x23ea27ecaf7069e 0x2b8c256452f8686))) (q (q (w 0x2a6c4a4828c8bab 0x1ace19986c28bf3 0x1a0437887810535 0x1b0e36386c50d82) (w 0x175c18a851110f9 0x1afc449862c8e93 0xccc1e986c70d7a 0x9ec243462d88f6)) (q (w 0x224c429855107de 0x5b448b85f6890f 0x11ac239897a8ea7 0x45a3c0c0c908d7) (w 0xbfc48f47ab8376 0x1f0e3718b068f7b 0x219415385eb10bd 0x208627287cf8376))))))) (q (q (q (q (q (q (w 0x13e61ca806b09f1 0x7b4117c22f0395 0x2644093482f83e2 0x1ca436080c912d2) (w 0x20d61a683d30d8e 0x1adc2ef896904bd 0x2274235425f8d62 0x1d5c4e98aa9116a)) (q (w 0x21142d689dd1306 0x166c05f88230bfe 0x17f423488269097 0x216608486070eda) (w 0x1ef63de82570621 0x11a43b6485f85ea 0x17f4413885f110b 0x212e42588590c0e))) (q (q (w 0x1cbc3ba87f30bc9 0x119c23287190712 0xd344cb86bf1232 0x16b41e9851b0d8e) (w 0x2c4c0b0815090b3 0x1d5c072847302c3 0x278c2d680bf1306 0x17fc42284690eee)) (q (w 0x217e2cd88230b36 0x21ac25182970bc9 0x26d41f786b111ae 0x2164233846501ea) (w 0x16b41e9851b069a 0x8a612b8228852f 0x138c41683330d71 0x8a40f48a5302fe)))) (q (q (q (w 0x19c14b8833037a 0x11ac06e88c1006e 0x260c3ab8aa90f02 0x16b4234877710be) (w 0x208c3e885ff108a 0xc7c2cd80bf07a6 0x107c0b0446b9096 0x5861e983331026)) (q (w 0x65c35cc47f1105 0x16942d381611036 0x21643a8881d15fa 0x16b4079831f1306) (w 0x41c08086fb00d6 0x17f441384690eda 0x212c23586070f92 0x22bc35b4161817e))) (q (q (w 0x26d414b8b1f159e 0x119c23280f501f6 0xc7c1e9834d10b2 0x26244848b1e852f) (w 0x187a27ec3d309fa 0x206c23f88fb06de 0x119c27e832d0666 0x2aac27b80570e76)) (q (w 0x1db418f83fd024e 0x209c14b881d08d2 0x8a40f744fd817e 0x13f457e8125037a) (w 0x11a43b685a50b4e 0x20742d689830ea2 0x1f242fe8827052e 0x212c23581610c0e))))) (q (q (q (q (w 0x108c3f54161817e 0x21ec42142298862 0x204a0b0c59b02c2 0x2c3c0b042978666) (w 0x65c35c882e88d7 0x242c58f44fd8aea 0x116422983ff136a 0x4243c9461f87a6)) (q (w 0x27d43de46b987fa 0xff422e845b0f26 0x17f435c82950bfa 0x13f235cc16108d6) (w 0x1f6440944fd89ce 0x1b5403584fd1062 0x116c3c981070202 0x13f621483d307fa))) (q (q (w 0x58423585fd0d72 0x125c44386d48df7 0x2aac27b875b00d6 0x1e0606480d5024e) (w 0x5fc31285c5050d 0x13fc283848f0692 0x177c38284010a76 0x1aec35886b70c46)) (q (w 0x11fc28c878107da 0x10fc414857514c6 0xef414b88351062 0xd2621480bf07a6) (w 0x3d42e2c0fb0c3d 0x1f5413083bd0692 0xff422d84530f26 0x58423585fd017e)))) (q (q (q (w 0xd2618f86b90df6 0x166c1a4845b1111 0xc0c35a416182c2 0xd260f287768607) (w 0x2bbc422446b88d2 0x11ae2cd816108d6 0x19d230fc58b0f55 0x171a312c4e70aea)) (q (w 0x162c0dd861f13b2 0x1894272897f0aae 0x139c2ba85a88b8f 0x1ae6208881c8d6b) (w 0x1bee23481e50ed9 0x104437d8aef104d 0xa5a37dc46b02c2 0xa5e1e986fb0852))) (q (q (w 0x45a324c6491365 0x104440d41178b0e 0x1e023d5c6250f03 0x161425347bd89ce) (w 0x1ef43c085750b52 0x204e57987ca8f7b 0x20c2414c45b0df5 0xa5c414882f95de)) (q (w 0x171441a429782c2 0x13f412f83ed019e 0x231c2c288f7077a 0x139c2ba86250b52) (w 0x58405f83d3052e 0x1bec214831f08d6 0x2bbc42342979052 0x5860b082971052)))))) (q (q (q (q (q (w 0x166c0b086051045 0x25ac49f4297961e 0x13f6302841288d7 0x2224302845b1045) (w 0xa22312c5c30b8b 0x24aa144c433144a 0x12d21a9c1b106a6 0x110c345443386be)) (q (w 0x110e06480d50eae 0x16d237dc33307dd 0x14ac47a48299056 0x5841448822906b) (w 0x116c422484b8b36 0x166c4258aef10b3 0x1bdc4224297852e 0x299442246f788b6))) (q (q (w 0xafc10381f49097 0x117437b8776840f 0x58430182968def 0x217e4bf86b882c3) (w 0x214c06648838ae6 0x18b435f85ab1126 0x11ec19983d30d8e 0x121c2d580cc8c5b)) (q (w 0x6ca066c89310a6 0x1bb4434887f0a3e 0xccc23d862d019a 0x6ce06b834d07a6) (w 0x1bb44b1853710fd 0x11ec54780cd0d3a 0x14642c144878666 0xccc06686ed0f0a)))) (q (q (q (w 0x16142b983d308f6 0x160e20887c88a6f 0x7340d987858f56 0x121c3c241b38ae6) (w 0xd3418f83d30366 0x3320d9c5731106 0x1922066c47b0666 0x1bb41b2803d076e)) (q (w 0x18b419980cd0d3a 0x2fc0e683d308f6 0x584409834d02c2 0x1f345328836807b) (w 0x116c46384e7007a 0x6cc2b9897f063e 0x1e4a01ec0bf02c2 0xff435a858503ca))) (q (q (w 0x3e40f2877a819b 0x6ce2b9862d0a6e 0x58422d80cd105e 0x1dc2066c03d017e) (w 0x3340f2848788ba 0x3362b9816112fe 0x1afc21280bb0c01 0x1ca414884670d8a)) (q (w 0x2ee07c82e910de 0x3f418c85bb0fad 0x2ec3b640fd8ae6 0x10443a881e501aa) (w 0xc7c05f816107a6 0x2ee01e80cd069a 0x1b0427f87050a7d 0x21bc1e0851b0bae))))) (q (q (q (q (w 0x1f5c3b6873b0b76 0xd342b981e501fa 0x2ec18c825b048a 0x217c0b0803d019a) (w 0x2ee066857302c2 0x2ec42f81b30f79 0x2fc2b9803d019a 0x235c101403d82c2)) (q (w 0x33607d83528177 0x2b6207ec4110f41 0x6ce159867711ae 0xc6418a82311175) (w 0x15cc1f6841f06a7 0x15c0bc81de884b 0x19343588425159e 0xacc49580f30366))) (q (q (w 0xd3422d80fd035a 0x5e6130803d07a6 0x6ce0c283331189 0x109640e8a7f1035) (w 0x15cc1e981b30822 0x14de07e82b304c2 0x195c14d88ff03c1 0xb7c1f586bb0d02)) (q (w 0x1a2c18a8245083e 0x12040c283330632 0xf4c20884250ea2 0x32415982610ae6) (w 0x116c07e853701aa 0x24aa07ec179007a 0x238a0bcc1ab069e 0xcb4257434f830a)))) (q (q (q (w 0x18061df88a28a6f 0x1f2418a82f51109 0x3f607e845b0822 0x1ba436f86570175) (w 0x2ee23d8185090a 0x26ca242c4c110a1 0x16c244860f0a06 0xef435b85390dca)) (q (w 0x20c43ec8931030a 0x26ca316c3d309c2 0x3341f5860f065e 0xf4c13082b304be) (w 0x192622e89f4819b 0x18b441b83bd019a 0xc5411888bb083e 0x35c3d488270632))) (q (q (w 0x10442b985a9019e 0x107c0f9871c819b 0xccc44d888109fe 0xc6410883ce83e7) (w 0x18b62b9889b079f 0x226c316851115d9 0x1304576462d8ae6 0x1b062b985a909d6)) (q (w 0x332362c05f1295 0x1dea066c03d0c5a 0xc54495887d01f2 0x9840d685d70422) (w 0x1f544d2834d0632 0x16142c588f70f52 0x15cc1e980cd0aba 0x2692066c279007a)))))))))) (w 0x15343a281b30fda 0x61423588cb00be 0x9e427088310fb2 0x8d7))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,140204712886453),(2,231979223440663917566649083371293077455485437705601028),(3,1585320400853245984),(4,421964425521710937873090705925288419704836),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,981897982155915292),(18,12147826821),(23,9445872501804106162344),(25,604186074354943536044875022504),(30,76473745330340620778790997),(38,126457663250575),(44,12101532530699875262471),(60,9335043392732199624852),(64,15099961385),(67,954842291477291049),(68,15089787958356128948230),(76,927845989125062799),(77,571993285661066193087746924678),(78,139104932503700),(79,113260906135695),(88,515036255277526834930227658884),(93,267426484357436293273302245417),(95,6235476935654773530676),(97,100067639189659),(98,9187550532977523703905),(102,348491185613039668790513566715458135433237),(105,100616656642196),(108,140204713124072),(113,37782769240641937099767876),(120,115465993148859566548385839),(126,5192923331455024252393724582731829),(127,15385399766187703500885),(137,9150409306713055330424),(139,75264155684703894810968198),(143,14295670953),(149,13208620918393929523301),(155,9224227823600260079763),(158,8043712748681874784391),(161,257522661221316971963724644374),(176,9482387620504831451221),(178,7010605008561659625614),(187,9261364524271848161428),(188,215426351881241329456046587911),(189,9224227823600595624093),(190,140200014921878),(195,107598235323386772274356229),(197,10773348923201055662084),(209,1099003665954807976),(217,250089580634831885207498727444),(234,1040432131183132807),(235,262474119626695511910847709250),(236,9408965512754617573548),(242,17181253791),(243,15385147564608570490916),(245,8560104498502420471974),(249,42540468506037647299656521585361592361),(250,37480611392548597035008028),(254,1148549312122667180),(255,12483674284),(257,7261835529744121306507266079662116),(259,37480611401557445557133340),(261,126035128795205474451865645),(265,125355601207437),(270,11437233557518913232918),(274,11437233557518980341775),(275,59243416400319521383055493),(276,2535563671855448907461402672087084),(278,128452426897000134244352014),(279,1035927981732978822),(281,37783433354957087375491120),(286,860283745827127432),(303,56660493513272687749864098435200204855),(305,11363757331797856657444),(306,66498963696977144620163212),(315,311992929754936902669436469278),(324,9335169517711021506647),(325,12148048020),(326,73753035317191154599231637),(328,257522661221316971963724513287),(329,855780147139362951),(331,9150346227178059522133),(338,14020088513048594579485),(339,104465886920854),(342,76775977064509790529831062),(343,106691540755986326418145288),(349,42207329826767847853008238625417379862),(353,1148553160883134623),(354,34714098371530974360834819559070265760292674879494),(355,15906668685),(356,1153058409375260853),(357,9076897086833086128283),(366,1026941673467609245),(381,125906229543045),(383,105015642783903),(384,1108016912255041711),(385,1148520719988269206),(386,9224475523229636878493),(397,80273342496835),(399,67),(401,224307217989731),(402,108311694327940),(403,109411205955716),(404,116008275722372),(405,124804368744580),(412,17613609726801645310645872814238875652),(413,11953940565911115702276),(417,116561924366468),(418,1148555359906357407),(420,1153057855391072286),(423,257522661737839327821456285716),(425,140754468896988),(426,12027736550504854511622),(431,117661570228358),(432,12986944727638283100177),(438,15053020595190753755202),(440,112709740839044),(442,202317119479856),(443,113809252466820),(445,1720444885033345086),(446,120406322233476),(447,13577375652584423694384),(448,136901480063109),(451,21104029996760417319555382555177254953),(452,15385147574503235821645),(453,14020097521897922011165),(462,16913375373),(463,1657384043480211527),(464,14462814841979846115358),(466,1107986125593870486),(477,218259904036963),(482,1013429776952729733),(483,1022438075987951764),(486,15034097808),(487,77380661434361470351417572),(495,1108005919286411414),(497,981902380739747986),(522,75566866777478066511241399),(523,186923084324884),(524,17114800297),(526,9408830389920510238877),(530,77380440032886435764535392),(537,609138438938087858917432672390),(540,77380661434360918514974840),(543,1157562008867946598),(545,5192923331156519575730108234113045),(550,1135030266232471708),(552,38388006945228844958449744),(565,23386858730894615984578488413086731981877665931284),(566,113260906021007),(571,140202833838288),(572,9408965512752537256111),(574,1144039656389353559),(578,140204712960191),(579,1035914782559707223),(581,633901773896676369315980026034),(584,1062977070777794724),(587,131401304367238),(591,13208422760010325221414),(594,616568497283720817802066059390),(595,139654687866976),(599,31435465893740974772355080),(601,309517956961044677848063229998),(605,136354475966551),(608,140204712960173),(614,1491011),(618,9371702663459204046949),(634,227056332455986),(635,92919404068999),(636,9298226493817871474821),(637,77077544414117043620905126),(638,1157564209099882708),(645,13134644787616005505101),(646,13429788191944442740780),(650,130307430383788),(651,138554371571884),(660,13503584176538181550126),(663,623995532835148849703758168196),(664,139654017630382),(665,131407076245678),(666,139654017433774),(667,59543433953165718906863624),(668,31435797966662248050589704),(680,1878068121400131634),(701,61147003097275227364555517762478899266),(705,136901412257846),(708,136905774579798),(720,140204511797438),(729,2576170584953281332432423753203756),(730,123314344747336099095494722),(732,1139531116677685405),(735,1153060609405518005),(736,1144052860663316666),(738,9482766000940198592599),(739,77380439974334148487053481),(742,14020088513049064284205),(744,37783433354946641343717405),(746,4990062092083231716643599101255849),(749,140754468831452),(751,3383639),(755,77682892848727232232439986),(756,9150233644883486449693),(758,9445881521099734040782),(761,140754603065534),(762,107598235332395620796637225),(764,73753035317183455937503396),(768,12101532540045590077457),(773,1751936540138848260),(774,855771350912123027),(775,1787965337157812228),(776,16710811732),(777,1751958533056086060),(778,1823994134176776196),(779,1842008532686258180),(780,1013431426018943123),(781,126035128849273411945013316),(782,37782326446705681700921364),(783,75264155684703895750516870),(784,11400650838089163833364),(785,3547445),(786,1157564209099112535),(788,3121461),(789,134152566751365),(790,140754603188473),(791,3514641),(792,3547409),(793,1769972931565568044),(795,3252501),(796,13134550210373489418276),(797,105015844151461),(798,2892061),(799,3547421),(802,3318049),(803,3252517),(804,860256804570587190),(805,74357719601440899416244374),(808,17281931566740608370934409412074536968),(809,3481897),(811,3547433),(812,14352044320389790793794),(813,14499618272979467206722),(814,1783483730447679532),(815,14942340130748496445506),(816,1819512527466643500),(817,1842030525603495980),(818,1030043493346834641665347305559),(820,3350833),(822,2109620680803662948188856632287240),(823,1121526065091354820),(826,1153058410180968631),(827,3383607),(829,38387896242220013063675951),(832,3547447),(833,4685936913315822444552),(834,68917036850263168278495260),(835,15385147564608570753060),(837,9445872501804105965716),(838,3187015),(839,3252549),(840,3252551),(842,3318087),(843,80273342496875),(847,17181171857),(848,1481734860644696132),(849,3514697),(851,257522661737870855769774653481),(852,756685010740740136),(853,14610298737421724516418),(854,1026900988382969956),(855,954843394345042004),(857,32644834507279763912695890),(858,1153058410315161769),(860,136904633532512),(862,3800484190580992409622),(864,77380661434361470485577896),(865,2231322579062905063606161433354262),(866,1477234008789426193),(867,1540287703248683030),(868,1134987379439861884),(873,3514721),(874,1143994578694602878),(876,963850593599782998),(877,819735405523927094),(878,1035908187637710950),(880,17181810861),(881,3449189),(882,3481957),(885,2941225),(887,3449191),(888,3481959),(889,2109620692288900960889202582781972),(891,77380587624830885169995863),(893,1531279404348096532),(898,3481969),(899,810728206269186100),(901,37782326446705681365180436),(902,1153060604975915181),(903,1040435979809554582),(904,38388006850642804537008148),(905,991335),(906,59378191638545),(907,17114833125),(909,4612140914978859687977),(910,107598382910851808959569961),(915,1724939137671037008),(916,3800443658184345960468),(921,140204444549301),(922,140204511797407),(926,604184865318429938479120285828),(929,1139547611298848937),(931,81919253839900),(932,9445872513900345073823),(933,1117012568181407864),(937,77078245480481429585649814),(942,11437256077716543168550),(943,1376296),(946,981901280825409620),(947,711649014467035166),(954,1711436586065240109),(958,7261870194180952373618037546737702),(959,7261870192367526539034915118637094),(960,136904499298400),(961,108314177495172),(963,12544348973408069525524),(964,1026940575633997924),(965,140204713017564),(966,56494725391962349291945290659000385542),(967,623991905946860888497117528197),(968,314468809722782156182425813036),(969,139652339318881),(970,136349240836228),(972,139654017433777),(973,8560329705973257527465),(982,7932955736241568268438),(983,262468981064678267941168398340),(984,1108020210789826710),(992,125906632220841),(993,15532901663382566641762),(999,77682892794679635771465878),(1003,12483698857),(1006,1148555359436529823),(1008,1144039658134380649),(1009,1040435979809603750),(1010,121),(1011,9408911461862038323398),(1012,12483698833),(1013,262470492037476332793191841836),(1014,17181368465),(1016,140200014946463),(1017,2576128490155799620174094440783916),(1018,1153060608130064552),(1019,1040457421293019305),(1020,8412706189046654935188),(1025,196819494387791),(1040,77682892871240829436764310),(1044,2150175606465360032561456377667590),(1045,15089819494550180372486),(1050,9445881522749001490639),(1053,9076843046387410583591),(1054,1040435979809628310),(1056,32644834507279763107266628),(1060,100617059295382),(1061,1139547057448534136),(1062,14295171158),(1063,114860497212369227316109380),(1064,17114325164),(1065,3416421),(1066,33249445004552116728627268),(1067,108313439240333),(1068,1144050652847808599),(1069,3416445),(1070,37782916796576829731733536),(1072,118210252169382),(1073,93694961032856553415680031),(1074,1040432131183288470),(1075,1531274456680013844),(1076,1612345298226176038),(1077,3383679),(1078,140200014946454),(1079,12617964806318856790047),(1080,16577372308),(1081,3121521),(1082,37783433363966486458892368),(1083,981885336094474395),(1084,134702322122872),(1085,141303955292256),(1086,12819202207),(1088,140204713083100),(1090,1008893186473197655),(1092,141295700902008),(1093,272378244514514778272773226518),(1094,9335151509363248971948),(1095,119989023840511190087385094),(1096,9261364533069014925476),(1097,3416405),(1099,968378385771675798),(1100,3449173),(1101,1153061709319930092),(1103,1116979029250982008),(1104,954868135906754644),(1105,12101532530699741241361),(1106,13614192579538177277990),(1107,1116974629257904180),(1108,139104663568468),(1109,2150158272886700134584118252052486),(1110,139104663568436),(1112,140754602557599),(1113,1148522370866495638),(1115,8120623157),(1116,17181958327),(1117,9445872510600199151790),(1118,134152700993684),(1119,3416373),(1120,1116972980930379896),(1121,12580949705037439189012),(1122,210474592166826171374978236436),(1123,9445854496202494558262),(1124,2924885),(1125,257522057164249056065618214932),(1126,855784546259771542),(1127,29319845709414273399390228),(1128,3514709),(1130,1657385142991986736),(1131,3383655),(1133,1044934630963486856),(1134,83021986971678),(1135,1143997327339405366),(1136,3121509),(1138,77682671352606235182931997),(1139,1433767),(1140,1477237857080123409),(1141,1157562007659987028),(1142,77078097897519443577815218),(1143,11363568181163262910484),(1144,3449161),(1145,31435650392705809076453384),(1147,136905774579814),(1148,1099004215442186413),(1149,76171329691790631067287748),(1150,126035128867289459990429732),(1152,3023145),(1153,37783433305410893599178784),(1154,11363464596172743024676),(1155,1008926177124515936),(1156,2793801),(1158,1116994974048518160),(1160,11437260579666835972134),(1161,262470492037476332790507159556),(1162,13134568226422340083780),(1163,16040902799),(1165,3137895),(1166,732891939054749636707565772838),(1168,12544222866021097578525),(1172,140204578291884),(1173,215426352397754669868924583958),(1174,2695465),(1175,111527244034444843116969992),(1176,1531279404817883218),(1177,12101532534548837556292),(1178,4612235513113439019090),(1180,114860497212360430753120276),(1181,1026919676791791668),(1183,1477237858892283912),(1184,17114603710),(1186,1144001175227211863),(1187,130870057148278909912268808),(1188,15235195044),(1189,1477234008789426184),(1190,1153061709319946430),(1191,4612068855185597153309),(1192,17114603703),(1193,93091014604860055328464916),(1194,37783433282889047305846804),(1195,37783433354950489835978772),(1196,1711436585126035539),(1197,940942028867007175288410374204),(1198,841874186793267153695102640210),(1199,33249297399069380650074144),(1200,32644834489262066062721056),(1201,1477236208819634246),(1202,269902968825080357342314709038),(1203,881516073344047783783642603588),(1204,3481929),(1207,12544222866021097775172),(1208,1144030860094922836),(1209,11437233557519181594646),(1210,8560320698775009263749),(1212,89464237146016167200342024),(1213,990879339733221523),(1215,1153058410180960425),(1216,63475173286816934754680979),(1217,4612235505416387600413),(1218,4612077878327971848221),(1219,1139547611433173224),(1220,1477237856945709064),(1221,936828446616682629),(1222,77380661420849018577494191),(1223,1026918033095172228),(1225,1711436586065633372),(1226,4685936913318104317974),(1227,124825649627337670324174870),(1228,12544348967910376710164),(1229,130307430523045),(1230,17181958289),(1231,16980385968),(1232,1116992775226073129),(1234,9371765743541136334889),(1235,9187519006128649724039),(1236,1067474069576982676),(1237,118211661512887),(1238,1153061707440365716),(1239,1144050652847726623),(1240,38388006841633956014825492),(1241,14610298741270619193410),(1242,262470492295739758674184388614),(1243,1477237856945905681),(1244,139654017376430),(1245,990887036851560596),(1246,1556529),(1247,1711436586065633340),(1248,9076870067985173766183),(1249,9076838540034976899143),(1250,4612140935321770958889),(1251,1531292599561445461),(1252,77078097870491797090189462),(1253,9224227823600260079773),(1254,140200014921894),(1255,38388006945228844220153904),(1256,991273),(1257,1116979577530286167),(1258,1144050659156541560),(1259,73752924623199418436657316),(1260,9076843046387410083975),(1261,12544348966810663952413),(1263,1116992766971650089),(1265,1116980128896811128),(1266,136354542321748),(1267,1008905281101029428),(1268,134152566751389),(1269,732891939054749636707565772808),(1271,118209782390943),(1272,136354743525417),(1273,140204712845471),(1274,105011816611870),(1275,855771350442320007),(1276,614075689328720546893587841144),(1277,108202698242201285109932073),(1278,9076838533990616129671),(1279,93695551328666912121331753),(1280,117108525678728),(1281,6494033123002691993736),(1282,202317321011280),(1283,12101532543345400348740),(1284,66498963696977144620138636),(1286,120958427046042),(1287,1711437685778587708),(1288,1135043460573094064),(1289,1711436584052031547),(1290,1711436584052023325),(1291,1148555359906619582),(1292,1720444884831576111),(1293,3837359667077674434568),(1294,140204713083116),(1295,116561924366485),(1296,93693817303195487094300710),(1297,940942028867007175288410570820),(1298,17114833065),(1299,13134568226422474448964),(1300,86321730224261),(1301,128452205509049651562856456),(1302,1148553160883159163),(1303,1720444884026376251),(1304,981902380337037398),(1305,1148553160883462334),(1306,1657385142991847469),(1307,9335169515514481582200),(1308,896320790122905735),(1309,14056905430107817787460),(1310,2941239),(1311,14942434715138039316546),(1312,14610393321811267387458),(1313,104464813121671),(1315,13577366645385034596400),(1316,9408965512752537329854),(1317,1108003719927218247),(1318,74357498235999620187865238),(1319,15385071003414905503812),(1320,609136625549358428175966994566),(1322,6493970066010503446663),(1323,563005485268770852),(1324,15100870713),(1326,981886983952621719),(1327,139103321890964),(1328,17181958303),(1329,1121527164602982497),(1330,17114833079),(1331,131404995559591),(1332,12819292332),(1333,13577290084191100600337),(1334,1107989974220185766),(1335,1585320401322614801),(1336,100617462022303),(1337,9335178535359664062637),(1338,9335178535359059730605),(1339,12752101521),(1340,17114800311),(1341,117110136520852),(1342,17114800318),(1343,1153058410180960485),(1344,17181393041),(1345,13134644787616139747396),(1346,118208171507848),(1347,12752208017),(1348,120956816408709),(1349,126036604683378749644513372),(1350,1098983324721258673),(1352,1531279404817883156),(1353,1603340847884836900),(1354,1472713363241877508),(1355,126457663250599),(1356,140749636329620),(1357,125906229469332),(1358,93090424327065744601137181),(1360,2251609940426824538008949281472556),(1361,37783433354955438108090450),(1362,16980582590),(1363,93091014622876103306788905),(1366,13577272056596169883695),(1367,136901345820820),(1368,13208945174268498165830),(1369,140200014823574),(1370,119989097627488584571437060),(1371,17181368479),(1373,9076766473647597731975),(1374,11812569247),(1375,13134550210374361849892),(1376,92918800089223),(1377,140754468642997),(1378,15385134050509878386741),(1379,11363464596172743024660),(1380,1783483730447704105),(1381,119688268305299409180672066),(1382,1040457421158785193),(1384,131406002446470),(1385,1035923583082487951),(1386,77078245480468785201930390),(1387,990904629574475924),(1389,628947897455209185316324098214),(1390,1477234008789426183),(1391,12101532534548031938567),(1392,108202919607636518030991401),(1394,1076486767530729622),(1395,125906229543069),(1396,17614218278324869805389448653153091628),(1397,13134644787616005259300),(1399,17181958313),(1400,8560320671284534255752),(1401,17181368489),(1402,940927521757099717952000139300),(1403,1540278906819895303),(1404,13134550211474074664996),(1405,17181278367),(1406,1008892638194090080),(1407,783720903834050715),(1408,8117351106189076889745),(1409,125906363785385),(1410,140204444655799),(1412,1720444884831682607),(1413,13577272069241694453807),(1414,136353804877921),(1415,136345952116821),(1416,9224227818652189425818),(1419,7010546468913463664790),(1420,6752292051881529942166),(1422,2535563671855448907461402336337926),(1425,111527465611576749402406934),(1428,136901278040116),(1429,139104932520105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107c1f6825f0c91 0xc6418a82311176 0x11ac41b83bd07a6 0x16a41e987a9104e) (w 0x33431684110ae6 0x1d243bd425f807a 0x6b4418892b01f2 0x26941a6834f04c2)) (q (w 0x162c47b87a90faa 0x33412f855d0b0a 0xc7c01e857307a6 0x1c72066c0fd04f2) (w 0x1b8428a40fd9192 0xc54386887c84bf 0x279c3df434f933e 0x122a324c7f508d7))) (q (q (w 0x1c340ff85bb04da 0xc64118864908d6 0x10442b985a9062a 0x1e5c35387b888d7) (w 0x122e2df87b71276 0x2652212c4870849 0x1e843b681ad01f2 0x1096212845b0f92)) (q (w 0x1dec0d680f90575 0x10943d488f70faa 0x10443a4831505be 0x176420f848b0902) (w 0x15cc1e983fd07ca 0x11ac2c585870aba 0xf3a066c0cd007a 0x15cc44d86c109c2)))) (q (q (q (w 0xf406680d90b0a 0x3365688a50807b 0x232a01ec6030079 0x6ce0d982bb8a9a) (w 0x6ca1e7c5190a7d 0x26d20d9c1850666 0x8ec153431d863a 0xc541088850884b)) (q (w 0x20fa235c3191136 0xf4301845b0c5a 0x121c208881e890f 0x15cc4c3403d807a) (w 0x23da243c03d096e 0x121c01e84c308b6 0x122c26186b88917 0xf62438587007a))) (q (q (w 0x2532243c09303fd 0x2c3a245c4c110a2 0x110c0d944c1807a 0x208c04087f50f76) (w 0x1e941e984810982 0x6ce01e859b052e 0x14da221c58d0915 0x125402f83c1083e)) (q (w 0x144410687411176 0xc6457d869f0462 0x11a43bb8579062a 0xa5c3d2882d07a6) (w 0x110c422847f0b36 0x20cc0d9859b105a 0xf9427e803d0b36 0x1e920d9c03d07fa))))) (q (q (q (q (w 0x2c3c41184dd0512 0x133c4164289807a 0xa2614481b28887 0x1f8a15cc2b90ebd) (w 0x1f5c0f744c184e2 0x135626a883089fb 0x6ce0d984d90511 0xf40d987e51071)) (q (w 0x194c37882028367 0x14ca144c1850cfa 0x21f44e94235846a 0xcb4248882c8a6f) (w 0xf0420f84af0a72 0x84448685db00be 0x13b429b81f9041a 0x12641e983150632))) (q (q (w 0x199229bc4cb039a 0x11ec2fa81f310a6 0x20b20f9c4cb07a6 0x21140f98315090a) (w 0x130c14b41f38a6e 0x20e40d981f30f4a 0x107c35341f3807a 0x7342408333005e)) (q (w 0x3e4361402f8996 0xb7c43e87d10eee 0x296418a870d151a 0x146c22d8823133e) (w 0x121626581cd07a6 0x20b424287171089 0x130c05f402f805e 0x22b43dd802f0f4a)))) (q (q (q (w 0xf441c81b303e6 0x1c4c01e85c30b8a 0x2b6c258402f8366 0x6ce0ca85f8807b) (w 0x7fa0f9c5950c95 0xa244ff417b82f6 0xcc106848e8513 0x14de17f870e890b)) (q (w 0x177428882ff02f5 0xbfe496893e82f7 0xd1229cc51d1541 0x14fe184810915ca) (w 0x552140c1810501 0x18c460454d913e 0x5e607d81788b7f 0x25c04982410865))) (q (q (w 0x90613582fa812f 0x76217dc3210f5d 0x135c2fa41d98b22 0x10ce2c98a4c8643) (w 0x1c2a2e2c4dd136d 0x17fc4d645d9886a 0x4f6008813c8beb 0x12ca235c5fb08d5)) (q (w 0x13c44b244b389e2 0xa4607d82908bf3 0x14e20d9c5810365 0x8e404b44f389e6) (w 0x14e60d7877e812f 0x80a05dc4bf0175 0x15e40bd4203830a 0x18b615989fe82f7)))))) (q (q (q (q (q (w 0x25ea09ec3790279 0xacc101464981ba 0x192e278878c8407 0xee61dc805d1225) (w 0x80e46b86530405 0xac212fc25f0bad 0x1282158c55d0ad2 0xd8c0ef44a1947a)) (q (w 0xd941dc83668baf 0x12f4416436789ba 0x163441a43b99066 0x1a9e09881688ccb) (w 0x78235cc57d0345 0xc2c23c42ff85fe 0x6b4265814288f3 0x1b06382867c8287))) (q (q (w 0x20da361c96911d1 0xaaa264c7a90992 0x176a36fc55f0ada 0xf1405746e1888e) (w 0x5b2098c13102be 0x208415643c58122 0x1443cd42ad8376 0x4c230fc4e50c3e)) (q (w 0xb54330413180e6 0x54192470b859e 0xcf61a0833d0026 0x123a2c051054d) (w 0x19d2002c1850302 0x12156c4e5055a 0x1614a84cd04c2 0x36a02cc3c100b1)))) (q (q (q (w 0x182e18f860b0c6a 0x18d617381a91221 0xd6c25a83af00a9 0x2be04580ae86b7) (w 0x18523a4ca690e1d 0x32e38580cb01a2 0x3462c688350871 0x1d7a21cc3bf0e7d)) (q (w 0x1bac4bc477b8566 0x152c25046eb90d2 0x21a2250c92b053a 0x324345477f835a) (w 0x1e360e287e28f0b 0x24fa3cbc063024d 0x1c3a02ec05d066e 0x1eae17a833794ee))) (q (q (w 0x13b23d7c24b0fe5 0x1ede24a849108fe 0x78419684ff02fe 0x93402f88a30a86) (w 0x1eae08487aa8f73 0xcea3dec0f51569 0x761b48365003a 0x130219dc4c7106d)) (q (w 0x1072260c4fd05da 0x1654536441d87b6 0x2e430544fd8376 0x20cc05d87ba8b2b) (w 0x1f9420787a5105a 0x2a9c10f80ca8c17 0x16c316891d12a6 0x1d5c34086570c46))))) (q (q (q (q (w 0x98437086f50dd6 0x1eec25f877f035a 0x1f9441687a51066 0x1892065c31f081e) (w 0x13fc065421f8c06 0x1f9410f860b09e2 0x208c37b87d08197 0x87c06584bf881e)) (q (w 0x103c4d040cb8fca 0x32c25f875f052a 0x199a065c7e5043e 0x103406544bf8c26) (w 0x32e3f2821f1586 0x32c22d80d11089 0x2222065c7e51046 0x208c22d87e50b86))) (q (q (w 0x103420780cb0fca 0x3461d585328197 0x87e26783330c35 0x2812305c41b0895) (w 0x1ec44634613877a 0x186e0dd84e51042 0xccc379854f1195 0xfb2312c18509ae)) (q (w 0x6a419c466791de 0x1b8626e88d48673 0x71a182c5550609 0x1bae25684ab00a6) (w 0x1bd62ae85631395 0x1bde06a88c313b5 0x1dfe0c183351189 0xf2a3d8c4d10911)))) (q (q (q (w 0x22a21b9c37306f2 0x20523e6c815005e 0xccc51347d98822 0x54401480828fc7) (w 0x136c3ce402982a6 0x1d92041c411100a 0x205226dca31005e 0x166a3b2c02f0fca)) (q (w 0x1d9420888050106 0x10443028af30812 0x10ec20e4083881a 0x1d962618a06883b) (w 0x1f9e29583570fcd 0x161c23f84e10955 0x204e17a88968feb 0x20860fc81fb04b9))) (q (q (w 0x1ee2140c2d70501 0x1be428647b98782 0x1384249450d8cc6 0x20be22d87fc8df3) (w 0x10443fe48358c22 0x162c47585a890bf 0x22e22c5c809160a 0x116c404858b0b4e)) (q (w 0x162e20887fd0c22 0x704387823f03e5 0x16bc25945a983ee 0x1c3e2178a150b9e) (w 0x21a626288a50dc1 0xbdc0be85690b41 0x21fe22d88ea8b43 0xb2627282c90b8d))))))) (q (q (q (q (q (q (w 0x98406780d70011 0xeb41d789c88013 0x223a1d7c16d0b1e 0xd4425145c7819e) (w 0x103c35741b18362 0x12fe25f824e9107 0x28ba127c669049d 0xb9c259466985c6)) (q (w 0xcbc283884e910f 0x19ac1018670909f 0x108e21185ce8407 0x1e52427c431109d) (w 0x1a341aa488f8816 0x12ac11d8534912b 0x18ec18c423b8962 0x2b343544897862a))) (q (q (w 0x133c26e86dd0f12 0xddc192837d0986 0x2fc441489b86e2 0x28c444d82790d2e) (w 0xdf41b88377111e 0x11743f88766913b 0x223c518845b0daa 0x1fc61be837106ee)) (q (w 0x1fc4451c411120d 0x1fc61bb837106fa 0x13fc280866f0f11 0x10d416e8016914b) (w 0xf4c5518017883e 0x161c52884e10d5a 0x22743f883270656 0xc9426d86c9114a)))) (q (q (q (w 0x223c518840f0d5e 0x22a61be837106ee 0x1b9c468801707d5 0xccc45485450906) (w 0x229452884e10d5a 0xc9c192832b0b0e 0x28c41e9889d1136 0xdf444784db0d92)) (q (w 0x103c357837706e2 0x10a445140178fe2 0x103c35784db0d92 0xdf41bb8371111e) (w 0xc74350836689b7 0xd9e1e980fb01ea 0xb7c28c85fd0be5 0x114c1b381431116))) (q (q (w 0x1a5c22d86d508b2 0xd340d683d30636 0x227435487f10db6 0x1abc44d80170dba) (w 0xdc44478a31081e 0x228c26d837d06ee 0x5e1be837106ee 0xdf41b883771145)) (q (w 0x68428b84948287 0x26a44dd849489b7 0xc2415883448d43 0x7dc36d85330392) (w 0x139c35484db06ce 0x1a5c195857511f6 0x3cc00b83250636 0x116c36a834d0932))))) (q (q (q (q (w 0x11743b3845308b2 0x28c401786c90852 0xdf41b88377111e 0x11ec07143098286) (w 0xef418486ad0666 0x1b241a684c30286 0xddc4478a31005e 0x256a071c37d06e2)) (q (w 0x216c37d848904fe 0x50e199889310a6 0x22c213fc9c51145 0x14643b3853d048a) (w 0x1b6c255823b01f2 0x1aa40b082c909ca 0x133c0a1870104fe 0x1c1c19386970656))) (q (q (w 0x22942c383d3002e 0xbc36480e30dba 0xddc1b8888f1462 0x23ea184c37d064a) (w 0xc243c4857509c2 0xc9419580e30dba 0xddc4478a31005e 0x275a071c37d06e2)) (q (w 0x116c36a4309841a 0xc6430385fd120e 0xdc41bb888f1462 0x139c26d830906fa) (w 0xc94195857511f6 0x223c518802f002e 0xc6e1be837106ee 0x1b2418d827f0d59)))) (q (q (q (w 0xddc4478a31005e 0x5c383837d06e2 0xa8416f85f084ff 0x69c11d855504c2) (w 0x45c272897f0db6 0x9fc35481610592 0x1afc36386dd0b0e 0x133c28081430cf2)) (q (w 0x1b24071831b0d5a 0x1a5c195802f07a6 0xddc4478a31064e 0x5c383837d06e2) (w 0x1d9200bc7951106 0x38e1e983eb1212 0x45e2a385450d65 0x9ac436804f1399))) (q (q (w 0x9fe08b85ca809f 0xb2606f80eb0db1 0x1b6218dc0ef14f5 0x2552192c06900c6) (w 0x188414385490a9e 0x22fc42d8af4864f 0xd162a285ce8657 0x211c1b3c2d90ded)) (q (w 0x211a1b8c02f07a6 0xfaa1bbc02f0852 0xdf644988530c72 0x211426dc40f1011) (w 0x14ce0d6897289cf 0x14f605a83a90159 0x153e0d6834d0941 0x7fa2a4c549137d)))))) (q (q (q (q (q (w 0x4fa1d2c3a504e2 0x66c3a4413f8836 0xce2264c4c909aa 0x1f842cd45f185a2) (w 0x1d2419d859a8c43 0x1f5446f86210322 0xcec0cb86208677 0x202408f87bf056a)) (q (w 0xad6273859f09ce 0x1efc3ea84c90b35 0x167c3d482b9056e 0x139a19dc4e7056a) (w 0x13542cd44c98b3e 0x1efc3ea88df0482 0xcec26482b9056e 0x90627382b50f52))) (q (q (w 0xad62ba847f0df1 0x188c3908549050d 0x140454986e90dca 0x23dc25287f4856f) (w 0xde422742b988fe 0x45c551433b86de 0x120c2a58aa2889f 0x16b44c9871f0dc6)) (q (w 0x1c042a28a4e8907 0x1296280853b10ea 0x7ca264c40b0f65 0x135620185a91372) (w 0x1df2273c6471481 0x124a2a4c6810dde 0x13e60cb848f09f2 0x10443da845b0991)))) (q (q (q (w 0x74c11944c98f76 0x13742148a57022e 0xc4a2cfc501077a 0x1d8211ac5ef046a) (w 0x17f418a82fd08ba 0x1ecc3dd8b290f76 0x99e13383388bdf 0x17be3dd840b0bdd)) (q (w 0x179439885490e59 0x137412585428a93 0x18e62a58a3a8c43 0x13262f784c90f7d) (w 0x31a2f7c57514fd 0x165c202427584ea 0x163c24546478236 0x1012354c5fb0d2f))) (q (q (w 0x25ba356c56f0546 0x18c05746af865e 0xdac01c8354815f 0x16f42f646b386ca) (w 0x214c42d895a8b7b 0x1b2611f85348bdb 0xb601683970685 0xccc28089150df5)) (q (w 0x5921cbc8531126 0xd7a0b2c7e905de 0x152c37942ef9492 0x1b6e2c088bc8dab) (w 0x17062e083790a69 0x1b762c088f914d1 0x1e320eac10d03a9 0x20f2379c26b0dba))))) (q (q (q (q (w 0x18ac00b46dd8dba 0x1b6c37986dd017a 0x125205ec58104d6 0xbc3cf462b805a) (w 0xbdc18846db8f3a 0x253c06a85d88dbb 0x205c4a7874e8de7 0xd9a37bc7fb0f66)) (q (w 0x13743d2436787a6 0x253c3ab46f989b2 0x1c1e40287bb1086 0x1d86402802f1029) (w 0xae21a7c605069d 0x41c3cb42b989c2 0xa3c13780168ecb 0x1d9e1458581033e))) (q (q (w 0x16ac2a28ab10bed 0x1e26097816a8efb 0x1d0a3c6c5730f99 0x126415c47438ae6) (w 0xbce17988cc8573 0x204a05dc2b30175 0x15540d1411b8236 0x18d615986348347)) (q (w 0x1bca278c4f10a19 0xacc336450d85b2 0x17626b805c8cdb 0xdf230dc5870c35) (w 0x132c2a7437d8666 0x153e06b877e8997 0x22002c2b30009 0x7343dc4009863e)))) (q (q (q (w 0x29a43eb81ea8de7 0x7ae0dd84fd05da 0xbb632f8b090cc1 0x154227ec00f002d) (w 0x1cf20ebc4f503ae 0x11fc2c08acd032a 0x13d62d68992832b 0xa6a0edca2103b5)) (q (w 0xa2a15fc2c1057e 0x13c429d42c181d6 0xec411f853089e3 0xd6608c835902da) (w 0x88e111822b0945 0x27aa115c3d30df5 0xd7c11d43b189ae 0xaee15d88c48947))) (q (q (w 0x210a095c8d70255 0x154620885318fca 0x40e081827302f9 0x8fc1af805102d9) (w 0x1464dc83ab012e 0xdbc1d5c00b0a5d 0x1cf623f823b14a2 0x2224530477f80a2)) (q (w 0x1e5e2fe8a608f2b 0x116c3bc8795108d 0x16642a8882508ba 0x102c42145318a62) (w 0x154629888170fca 0xfb41ea83d70639 0x61c17d477987e2 0x61e26b854b0a16)))))))) (q (q (q (q (q (q (q (w 0x1302285c54b1261 0x5c423844c18376 0x166426447b38786 0x9fc47087e28993) (w 0xdbc1bc844a8f6b 0x186c20187f68f73 0x12ca30dc5e1052a 0x15e453947bf8a46)) (q (w 0x1f8629682428f9b 0x10560ff89290829 0x12a620284a90bed 0x13b23f1c5190dc1) (w 0x12362468495032e 0x1fc632c864102e9 0x1eea310c5090c41 0x1eec2cd84c909b2))) (q (q (w 0xbf41d744c98992 0x1fcc58443af8216 0xde42de47bb8fd6 0x150410284be8b7b) (w 0xeb402642058a76 0x53c0978a86809b 0xe4409e83c8875b 0x22c03180b3015a)) (q (w 0x9bc06f8aae827b 0x49c073813c897f 0xc3c25f83250db2 0xc960ab88dd0d3e) (w 0x118c3b588dd13ed 0x202c18a85fd1032 0x9b455744bf8016 0xb2625f82c9150e)))) (q (q (q (w 0x8f405983910109 0x1e4a042c1f704aa 0x26743c940b38bfa 0x202c07583250166) (w 0x181c16440b38822 0x76a059c0b3062a 0x76e0d486810cae 0xa2a11ec7c10991)) (q (w 0x201a12ac87d0336 0xe9c17642c98856 0x21f43c442ed8bca 0x99a192c7e904b2) (w 0x151c481426784d2 0x1b3444982d91242 0x5a134c42908e2 0x205a25fc28f01be))) (q (q (w 0x80c4a946d98a62 0x10a41f6420384c2 0xa0431485cc8f83 0x72e11b81ca8b9b) (w 0x149c0d785390459 0xa2a112c2e7044a 0x8b650e80031336 0x10e0228043054d)) (q (w 0x1d32022c1990581 0x3f20ccc429085e 0x8ac2808333099e 0x3f6405881b0f42) (w 0xca115c5fd0a69 0x145c1a1848f033e 0x70c1af836f11f6 0x1bac25684ab03ee))))) (q (q (q (q (w 0x17f42f741c388fe 0x149e20787c4846f 0x116c3ea45398852 0x1f1a11bc583046e) (w 0x8de11b86298816 0x1bae0e28745134d 0xca156c61f0559 0x186c26a40338a2e)) (q (w 0x15d40dd87f7055a 0x135230dc4e108fe 0x1bac1af44d594ce 0xf8c006852e8dd7) (w 0x7e42e085710816 0x8ac1b783790066 0x17f405e85870602 0x11fc062861b081e))) (q (q (w 0x15d427085ef0c06 0xdbc00584a28457 0xad447d82150342 0x11fc2ba85870cde) (w 0xa8c093430189c2 0xcc0fb89b90962 0x161c19f8031004e 0x11fc06280bd0aea)) (q (w 0x17bc2fe860309c2 0x16a429a40318c36 0xc4297878306de 0x103c2fe80bd0602) (w 0x180c23f80c50c36 0x8ac2ba84e10bde 0x135435684b08063 0x17f430d822b0062)))) (q (q (q (w 0x11fc2c380c50bde 0x552018c23709c2 0xdbc1bc8a1f0896 0x1bac11d4033805a) (w 0x11fc2c380330d92 0x17f4303860309c2 0x1ee40aa40338bde 0x12ac0e28afd06be)) (q (w 0x260c3a88033095a 0x162c180880b005a 0x11fc2c3840f0816 0x180c05e84c909c2) (w 0x17f430388270b5a 0x2092019c5ef10f6 0xbc40540bd8822 0xc40198236818b))) (q (q (w 0x187a018c2370c36 0x156c3cd88650806 0xab2019c4e50aae 0x8ae2b6879b0806) (w 0x161c3e785eb0552 0x8de27286750376 0x161c154822b054d 0x1302115c4e50376)) (q (w 0x15b443282a38246 0x8dc11f89b90f36 0xce019822b09ca 0xcc0f984e50545) (w 0x113a019c4e50376 0xf4c0f9c501099e 0x1f2c293840b0f8e 0x1f243e985390062)))))) (q (q (q (q (q (w 0xce20887430066 0x7ca115c05f05fd 0xa8e1e982378852 0xc43e5802f0a62) (w 0xaa629386290b06 0xab63a6802f0e9d 0x1b94214850b157d 0xbfe33988d10ce2)) (q (w 0xc0601780cb0b15 0x1fb4122822b0e71 0x152c15d433f8632 0x180c19f42bb8c4a) (w 0x271419986d9005e 0x103c2c5433f830a 0xcfe26e833f06f3 0xc041f1c40b0db1))) (q (q (w 0xc0601880330552 0xcfc180859f06f1 0x2132180c2a90816 0x2adc3c9433f8b32) (w 0x162c4e288170c06 0x102c1808a79067e 0x116c40643018552 0xcfc53c8830867f)) (q (w 0x102c15480310602 0xde620786da8603 0x1e9c20782a30f39 0xc043d1879f06f2) (w 0xc0620580330062 0x15dc0ea8381097d 0xc04264837984d6 0xed449943018552)))) (q (q (q (w 0x271c415843106da 0x3f41e98adf07d6 0x1a8c468840b1016 0x1f7c1998aeb0dce) (w 0x1e840c284d1103e 0x3f61bc84c91036 0x2094017840b1015 0x103c3fe40fd81fa)) (q (w 0xcc15480fd06f3 0xc618084110062 0x61a019c13f029d 0x25a4372836b00b6) (w 0xaea07ec33309ae 0x4fe19984d7030a 0xf4c2f782371061 0x1044413802f0a62))) (q (q (w 0xdbc028823a830f 0x1e4c154c4f90a5e 0x8dc418847f0572 0x104441381870b4a) (w 0x14c41e983e50b0e 0x61e2728819005e 0x11fc270877f0571 0x161c11b88310f26)) (q (w 0x14c41f28031052a 0x15dc0c383d3005e 0xaee40c8411104e 0xc0601787870a61) (w 0x5541c0c60b029d 0x123c146802d072a 0x188c142817f056a 0x104441387c10d76))))) (q (q (q (q (w 0x20c42ba847f09c2 0xf941b8813f0eb6 0x2064017853107a6 0xa540c387a9134a) (w 0xc415d84c904c2 0xa040ed865c851b 0x24c417f82630d76 0x76e13084d7030a)) (q (w 0x5e42e383831365 0x2694266828d04c2 0x1ea415d84c9052a 0x20fc40c83d3030e) (w 0xeac06642b58062 0xae42ba82b509c2 0x171c0ed883108fe 0x20fc266858702f2))) (q (q (w 0xf4c017853107ca 0xa540c387a9134a 0xc415d84c904c2 0x129c40c8377051a) (w 0x19c43728aea819b 0x33620580cc830f 0x61e0c2818712a5 0x1404429885b1445)) (q (w 0x33606684da83b7 0x15d423f82a914c5 0x332146c4e50b0e 0xad620c82a988b6) (w 0x102c20887fd0ff6 0x133c31c42b9881e 0x8dc199850109ea 0x118c3b5828d101a)))) (q (q (q (w 0x1d0c36c8429019a 0xae415a841907ca 0xad6208880a851b 0x1db415dc16103c9) (w 0x1e0440f8469099e 0xbfe06684110572 0x1db411d80510ba9 0x13e4297846906de)) (q (w 0x104417f857508fe 0xf943a18587019a 0x139414682b50572 0x10d408b85d08477) (w 0x8ea08bc4cf0a02 0x133c07f423b8832 0xa6401d800881ff 0x9a2004c2610536))) (q (q (w 0xf9c0a1403b877e 0x133c28081db072e 0x76e205823a8287 0x247402d85c71591) (w 0xa04131833912f2 0x35c37486570c46 0x14040c387b1019e 0xccc1308295099a)) (q (w 0x1dec0c3c4d7030a 0x107c21a86848477 0xc4240823b03e6 0xf4c0ed87a1103e) (w 0x1db211dc40b1016 0x33439e846900a2 0x13842f781c30bfa 0x8ec40d857508fe))))))) (q (q (q (q (q (q (w 0x76c01882950b0e 0x102c40583e50b86 0x2b2c3bc41c38822 0x2b1419183bb1056) (w 0x8ee14a84cd1126 0xde2131c3ff06d1 0x1ff20e1c1c30822 0x103c208840b018a)) (q (w 0x2f60e180bd018b 0x133414d8267053d 0x14ac2f941c3852a 0xbc065876884cf) (w 0x140419985ec8197 0x133416b85f08503 0xdf434e428d852a 0x259c26442b58c02))) (q (q (w 0x107c16e81988573 0x16dc39a80ca85ff 0x17bc22d80cd08ba 0x103c30888070c06) (w 0x8aa065c0bd03b6 0x132439c877b030a 0x15a42dd89e91502 0x9141a9844904be)) (q (w 0x4fa115c80d0632 0x1e4a191c77b01aa 0x1a742e287390d3e 0xdc62f0833301fe) (w 0x171411680b30e71 0x3fc1b8869d019a 0xab419184c90856 0x203426e83330456)))) (q (q (q (w 0x180c01786db0bde 0x32c1f286d90ae6 0x102c05e81db0062 0xe9c07e87208197) (w 0xccc11b84a504fe 0xef426e84290a02 0x118c028876a81fb 0x1ccc028c0cd0e7a)) (q (w 0x203423f84e114c6 0xa542c3857701fa 0x76c3cf85c30062 0x103c20587fb1022) (w 0x17f4028422b817a 0x11fc2708a630bde 0x170c14a85870aea 0x76c05e840f0816))) (q (q (w 0x61c40640518062 0x8ac264877b00a2 0xc43cf88110ff6 0x146207840b03b6) (w 0xc5417e845d0edd 0x8dc2fe80bd0457 0x2f422d83d3019a 0x1d1c0bf828a845b)) (q (w 0x2584380817311fa 0x103c39b808714d6 0x2672156c50104f2 0x116c191c0cd11d6) (w 0x1e743ff84dd055a 0x1440ed82ff045a 0x2f406583bd081e 0x150c48083b0845b))))) (q (q (q (q (w 0xc8c39b808700be 0x2f41de879d08b6 0x140401881db0ef6 0x2f415184cf0196) (w 0x1324065840f00a2 0x17f41154031845a 0x2f4018833f019a 0xc606580510816)) (q (w 0xc42f785fd0551 0xc606580bd00a2 0x1212028c1ab0ef1 0x2abc26440878422) (w 0x3e0078328817b 0x10dc065c01309f9 0x32a066c4410c32 0x14042414015802a))) (q (q (w 0xed41cf83648197 0x1c7a0edc7010d3a 0x133c065422b8f86 0x8b621480cb8666) (w 0x3a151c507147d 0x221c2f2400f8026 0x1334391872f0b96 0x19a4009c5ad052a)) (q (w 0xaa6358886b11a2 0xab621e84490029 0x150a17fc6d51189 0x14c2191c71d070a) (w 0x2672194c02f1332 0x1b4c003433f8bfa 0x117c22a87eb0026 0x10a428d85ad0cf6)))) (q (q (q (w 0x4e25c8a82800f 0x18321b8c8ab0ef1 0xa6a08ac2fd022a 0x874556437982b2) (w 0x5de2aa8176843b 0x13221c2c55b018d 0x9bc26440e781ce 0xe562aa889084df)) (q (w 0xe5e2918a190a81 0x24e20d9c4e30365 0x13221cfc6bb0e4a 0x27a4264418d831a) (w 0xa3e14784c8874f 0x1322077c0ef0991 0x37c264428b8516 0x3ae07584c881bf))) (q (q (w 0x13221d5c5770991 0x160426443b58afa 0x64e0c984c88777 0x1322135c26b0991) (w 0x66c264426d84da 0x67e0cf84c88337 0x6920d0c2790341 0x21e426441a584f2)) (q (w 0x100e46d84c887cf 0x1322061c2790185 0x1c342644025804a 0x10c64ae84c88833) (w 0x132221bc9490991 0xc264443d93de 0x11063fc84c88007 0x1322225ca9b0991)))))) (q (q (q (q (q (w 0x274264444f9532 0x120e50684c8813b 0x132208fc11f0991 0x17d426444858e66) (w 0xb7616e84c88947 0x1322252ca710991 0x297c26444ab95ce 0x1e603c84c88963)) (q (w 0x132225cc8710991 0xc6c26444bf8d72 0x13e02784c88637 0x1c1a0d1c1a30991) (w 0xd3c26444c184f2 0x7ae0f584c8869f 0x1bda0cac1950991 0x1d9c26444cd84f2))) (q (q (w 0xb0616084c889a3 0x132226acb030991 0x95426440b38166 0x11602284c884ab) (w 0x21a07fc0ff0991 0x6cc264408784f2 0x201401888008367 0x1da423488a084f3)) (q (w 0x98454e44c98ff6 0xa360c1828c89b7 0xda2227c44f0905 0x89a241c1df1382) (w 0x111400a422781ca 0x1624245443b8876 0x203a222c6031032 0x2a2a270c279005e)))) (q (q (q (w 0x1404220828b083e 0x13d6017853089cb 0x9242a4838915d1 0xe1c0d686ed0496) (w 0x119c28d85ad15c2 0xb64152424b88ca 0xe1e3f28756854b 0x2c3c4118951135d)) (q (w 0xb7616e87568713 0xee227cc41f086a 0xa5c25b84d503d6 0xe243e841eb9072) (w 0x118c41142978fca 0x211426ac4090773 0x227c09344fd82fa 0x230413984fc8a17))) (q (q (w 0x118c42244fd8222 0x280a298cab30a4f 0x14e60fc8741121a 0x13b407e80871059) (w 0x7140df83a51422 0x2acc36f88430ab6 0x211417b8a6502fa 0x208c2cb87a509aa)) (q (w 0x21e08884fd0812 0x208c04381b90a61 0x21e08884fd0812 0xce0fc803302a9) (w 0x29a41d288e7054d 0x49c010803301fb 0x2c0068157113e 0x210c01d890c8067))))) (q (q (q (q (w 0x7e42938a650dba 0xcc3ab816f01fa 0x4442cb84091046 0x224c3334033810e) (w 0xcc40a403b917e 0xce41c82970fa2 0x21e0d580f70539 0xb2c202810b14b9)) (q (w 0x1524378849e81fb 0x10a43da41bf8cfa 0x1ad440686110a02 0xa5e018880f0986) (w 0x127e26185010f69 0x29e43c944d58852 0x34c40a87d91016 0x13f63728af881a7))) (q (q (w 0xe94406825715e1 0x4842d3822d05e6 0x17f440c8611024a 0x34c5958817052e) (w 0x34e40a87d91016 0x2a4435b86e50025 0x10a4018880f0666 0xdec48d81b08027)) (q (w 0x117c15487f30ef2 0x1144284850708aa 0x20641de84c30a36 0x4c40686b50bfa) (w 0x204406486110852 0x202c018880f0fb6 0x34c3e388150fb2 0x112c13e80088027)))) (q (q (q (w 0x1bbc2e781b10ef2 0x1cac396868110b6 0xaa43f9837b0e62 0x1424283845508be) (w 0x16b428d845108c6 0x20641de84c30852 0x204435a85fd0c22 0x1f1c3ec880b0fb6)) (q (w 0x2054018880f01a6 0x135430840138026 0x203c40687d91016 0x4e00988150062) (w 0x180c0f28a250f25 0x1f644058013102e 0x16143c94013902a 0x4c0f287d91016))) (q (q (w 0x5cc13440d3902a 0x4c2d180d28363 0x5143254013902a 0x216c3878351014e) (w 0x147447986311126 0x17c36b86cd0a3e 0x1314238895f12c2 0x1842069c24d0786)) (q (w 0x20543ec880b0852 0x8c441081fe852f 0x2a9405983190832 0x2054009809d0c06) (w 0x203c3ed80d2813b 0xa5c009879f0062 0x3bc3fd809d102e 0x202c059873902e6))))))))) (q (q (q (q (q (q (q (q (w 0xa4a059c8150fb2 0x118c3b588dd04aa 0x13440cf819b03fe 0xc440784d5101a) (w 0xa2c069c7d91016 0x206405980bd04da 0x27440b88150bfa 0xa5e30888148463)) (q (w 0x9b414b8231112d 0x205405980bd0516 0x6b40df862c8167 0xf9455284cc837f) (w 0x2cc3bd82610282 0x8c640a82970026 0x205c122837f0889 0xa0c16c88e50632))) (q (q (w 0x19e433e88bf0e0a 0x203411882df0c5a 0x202c130877b0406 0x2cc14b80d50fb2) (w 0x203c009879f098a 0x1e4a101c8150062 0x2052118c2f505ee 0x74c19342f3954a)) (q (w 0x1c1437085d9099a 0x205c16c838b0e42 0xc4407851b05e6 0xf940a080130f3e) (w 0x80c3e3823101aa 0x202c05982970856 0x2062059c8150fb2 0x80c3e380b314f2)))) (q (q (q (w 0x17c4a340b3902a 0x1a7c46a87390e12 0x146c0df82e90ed6 0x6b426287d91016) (w 0x2054018880f0f3e 0xc6412280130ef6 0x10a402f865083a7 0x203c3cf81ad098a)) (q (w 0xc64122877b0062 0x29843b581710786 0x74c40c840f0ff6 0x1f6440588150026) (w 0x8c63c6846a8407 0x205c101833f0e71 0x20540e988190462 0x2840ba800683a7))) (q (q (w 0x198432284630166 0x1f6c14b84290b9a 0xb8c13087d91016 0x1e7c262851b037e) (w 0x180c40b85ad0cf6 0x4c3bd8031101e 0x20540e985fd1032 0xa8c4e740079022)) (q (w 0x1c39c824d0786 0xa5c21485cd0cc2 0x16b40df867b05c6 0x180c40c88170a36) (w 0x9843bd81d30bfa 0x1f6440587db1022 0x203c009879f098a 0x5b2003c8150062))))) (q (q (q (q (w 0x424153884915a6 0x1e4c101c2f503a7 0x205400980310bc2 0x29e440c87d91016) (w 0x9b40694013902a 0xa5c40a83ab074e 0x2cc3a780e70516 0x1f1c003809d102e)) (q (w 0x17f444b409d8026 0x9b4145809d1032 0x1c1d583a701ce 0x2cc3a780130f8e) (w 0x13642cd8007902a 0x9bc1474013800e 0x125410b8034813b 0x92458540b3833a))) (q (q (w 0xf741ed800e81a7 0x85e2af8a32801f 0x185a0a3c63d028d 0x43c09342318072) (w 0x67c160429780c6 0xcbc1db8364833f 0xb064de85408547 0x1de2174c98509e9)) (q (w 0xe4c1c042f3806e 0x2a5219fc44d005a 0x1acc1eb803901ae 0x1abc15183f1127e) (w 0x1de21bdc3bd065e 0x1f943ec437f8b8e 0x3143b0402f805e 0x103423788b70812)))) (q (q (q (w 0xe06591853a818b 0xc5420c80ef0991 0xbc4cf834f0962 0xbe06286050812) (w 0x1f42062c1930515 0x13f435b40838106 0x64e5488333097a 0x108a0a9c2c702a5)) (q (w 0x6c118434f8b5e 0x9e200dc36b06ca 0x126401888430852 0x66416487588463) (w 0xdae0b9885c8593 0x179219fc33f02a9 0x101c00943938e4e 0x7c60f8875e874f))) (q (q (w 0x28721d5c3b5051d 0xede1da80030732 0x20743af81b31035 0xf0e26384df09a6) (w 0xf6e2ab856d051d 0x102c41183c30b35 0x4c2048013074e 0xf0e073828a874f)) (q (w 0x5b220cc9d10ebd 0x108e045813d061e 0x111606f826f0755 0x4f4186808d0109) (w 0x113a042c00b00c6 0x11bc30482c901ce 0x39c03c408d883e 0x5c0878ac080f3)))))) (q (q (q (q (q (w 0x13a2186c445018a 0x63420181e9037a 0x4f2201c067157a 0x18ac10c444b84b6) (w 0x100c0c68511086e 0xd221dac3b5157a 0x102c422860908c6 0xe9c3f2846f0b86)) (q (w 0x118c3bb43498026 0x1f5c00b83b50807 0x47c222823d033e 0x1d5c22585e8847b) (w 0x1ddc07580e7002e 0x1b342388463061a 0xef411e882d01fe 0x102c2228805108a))) (q (q (w 0x11bc08f83490aa2 0x3fe00983a70fca 0x201421580790ead 0x1e620f811f0816) (w 0x3fc03c840b0119 0xe9c08f87e50026 0x15bc023840480f3 0x149c3bb4047824e)) (q (w 0x3fe211869e811b 0xd5405280890d31 0x148428d85230c62 0x11c44af88f30dae) (w 0x1d04126817300be 0x11bc3ab842b01fe 0xef40ab810f006e 0x2261d387e50026)))) (q (q (q (w 0x2a14052c04102d9 0x1be404480e704aa 0x1114460810f011a 0x211403c875f074e) (w 0x101c402882d033e 0x18ea044c7e50026 0x12ac18c831504da 0xcb43db408d8786)) (q (w 0x3240cd8173119e 0x1a7c12a887d0e82 0x118c119877709fe 0xc5437c8245077a) (w 0x201421483bb0632 0x2343ab85ad080e 0x1544422846f0c12 0x27606f809c811b))) (q (q (w 0xe9c00980890119 0x2263f2882d00f2 0x100a046c6090d3d 0xe9c0098025150a) (w 0x233a11ec0eb0fca 0x10ac0b98333077e 0xf0c14587570192 0x4c2038805074e)) (q (w 0x43c460430d8fca 0x10ac16e4105820a 0xccc15a410f883e 0xc340bf82b589ae) (w 0x101c402810f0ebe 0x1e404484810026 0x43e3f28741074e 0x21f454384bf0c11))))) (q (q (q (q (w 0x1b8c15c42dd8d3e 0x11bc04642b99132 0xa5a046c3a7021e 0x1114460808501ce) (w 0x7e412c8a87011a 0x43c237843d05ba 0x2114044823d0902 0x4c1d387e500f2)) (q (w 0x1f941d388450806 0x97a03cc0130816 0xf9c44485b7076e 0x9fa042c5e10aa2) (w 0xae438f80850a02 0x21641684430666 0x5cc3bb80ff0e81 0x11bc467808982de))) (q (q (w 0x23607387570192 0x224c42d89590861 0x1ddc09e874081ff 0x150c0b78173048a) (w 0x3fc366870108e2 0x3fe073875708de 0xef4237808908e1 0x9242a040898eae)) (q (w 0x3fc28486610a4a 0x6cc3af86f91072 0xf5c40186151066 0x10c43bc8a150a96) (w 0x224c42d88d70e0a 0x22436686cb0da2 0x39c3ab808d066a 0xef441c831f0192)))) (q (q (q (w 0xeec04e88c1006e 0xa3a01bc805033e 0x4142c78037008e 0x67c1dd809d1182) (w 0x102c2038805010a 0xe9c3f280790026 0x11e4448696806f 0x178404280370aa2)) (q (w 0x1e42058407100a 0x154201bc0130fca 0xdc20f84290006 0x1e42058407100a) (w 0xe00983a70fca 0x104a009c82310b2 0xde00183fd023e 0x1342009c7e50025))) (q (q (w 0x278c4c78127014a 0x4c17e8311006e 0x57c4c540798516 0xecc13681a3059a) (w 0x29bc2a18741121a 0x10bc47e86cd0e02 0x1d7c4f88311048a 0x2160cf882d0a02)) (q (w 0xeb43808a6b0e81 0x1404042875709ca 0xac41689f1024e 0x208c03c819f004a) (w 0xa2c01b875f02fe 0x17ec2a88311048a 0x1e600982fd062a 0x2162aa8569051d))))))) (q (q (q (q (q (q (w 0x1e4046c45d0eed 0xc25180799046 0x17f403c409d817a 0xc14584a3112e) (w 0xc4a03cc09d04da 0x27642881ff131a 0x166425180370831 0x116c001403780f2)) (q (w 0x296001888500f3 0xc0528945104d 0x1f944ea40a5806e 0xdc208800307fa) (w 0x9bc09b40a5814a 0x21f455e80170fae 0x2140c680c509ee 0x2c2042c0a50516))) (q (q (w 0x31c093816308ea 0x127a058c0170202 0x20144168833086a 0x276422083870fca) (w 0x41c09384ef08e6 0x263c18883190162 0x154418d83db0972 0x2f400985590756)) (q (w 0xeec10980a5006e 0x2c6042828b051e 0x201441684350195 0x11041c3859d108a) (w 0x11457d84730df2 0x4c1dd8a590162 0x2f418d828f0aa2 0x21405280370756)))) (q (q (q (w 0xf4c27c8934808b 0x2114402882d0b5a 0x154452c859d0006 0x21437c80370962) (w 0x11413688970c0e 0x41c14940b18516 0x66c12a801703fe 0x114136826f033e)) (q (w 0x103405880a50516 0x2f623e881a8163 0x2072062c82f0481 0x3cc05e8a570d7a) (w 0x5fc0cf8025024e 0x9b444b86030aa2 0x11420780c50062 0xa2c01b80b10026))) (q (q (w 0x93434140258006 0x31e413881d0e76 0x2f207fc25502d9 0x10406380ff14ae) (w 0x41c3b2812700ae 0x103c0628025002e 0x4c01886030aa2 0x9b413788970162)) (q (w 0x294042875f008a 0xdc145817f0006 0x174c22c870e8027 0x20e405f4025885e) (w 0x104445340378b36 0x6b412689468083 0x1f443a0805f0d76 0x296426284110862))))) (q (q (q (q (w 0x13c577899d0ebe 0xf4c27a87130bfe 0x3ac06f80170006 0x251c35d40458026) (w 0x1142088844809f 0x10600987130082 0x10c423284670551 0x10d41e9851b0fa2)) (q (w 0x154445380e7070e 0x4c07787130ec2 0x106020800307fa 0xe240f584a50eed) (w 0x1c4c00188a70082 0x12ec020c4110026 0x11600980ef0006 0x3bc0018041105d))) (q (q (w 0xb2450d40858026 0x13ac0b9805f0e2e 0x267457787370ebe 0x20244758485096e) (w 0x1ff41a68045010a 0x3bc07380030e8e 0x11602084990026 0x1ef4042c9f50629)) (q (w 0xcbc19a86130d56 0x117422c870508a6 0xef435b80e30e52 0x130c27a83010332) (w 0x1adc361873a814b 0x2fc194899d0ebe 0x29440f8751104e 0x32418f834d0986)))) (q (q (q (w 0xc02280ef01ce 0xbb2052c0130082 0x141c18a886b05be 0xb6c16986b108ca) (w 0x10d44d8832912ae 0x16b422d881f0ea2 0x39c064831f014a 0x11427a83d30026)) (q (w 0xbb2052c0410006 0x1e4446b886b0446 0xb4c35884650a0e 0xd34261895705b6) (w 0x1d4421a89b10652 0xf4c2d6845b103e 0x285433140b189ea 0xdb43af862101a6))) (q (q (w 0x5843828723065e 0x2344071845308b2 0xc041de84c30d6e 0x209c41f875b06ee) (w 0x29427a85fd0162 0x4c07380c9063e 0x29600180450082 0x131c058c0891181)) (q (w 0x1b3405280df01d6 0x1ca407983011126 0x11427a80ef0332 0xc00980c901ce) (w 0x2f42cd80b0817b 0x224c366872901e6 0x3ac06483010332 0x4c06f80ef01ce)))))) (q (q (q (q (q (w 0x294001804509ea 0x1143898822808b 0x1d7a020c041014a 0x65437c404580ce) (w 0x136441984b70886 0x10400980ef01d6 0x1ddc4f1808880cf 0x37c07588c108ba)) (q (w 0xca444986cd086a 0x166c3ab84f50192 0xc00980e700ce 0x29613581d48113) (w 0x255c23287bf0551 0x10d41e98a1508ce 0x16b419488d10e46 0x32418f884509ea))) (q (q (w 0x2943e880e70eae 0x3ac46080411066 0x19c2cd801301be 0x13fc1e740a58006) (w 0xeec23f87b70906 0xccc0f0882d02fe 0xf042e2805f065a 0x16344ce8741049a)) (q (w 0x208c52c80a50bfe 0x195c4b487050112 0x32419486bb0d6e 0x39c3ab80370ebe) (w 0x19c2cd88330026 0x9e201bc0410006 0x3bc01b80410fca 0x19e20880378026)))) (q (q (q (w 0x10403380791039 0x1cfa03cc0370062 0x20dc4ce843906c2 0x19c40e8079087e) (w 0x10d419488930d9a 0x138440087550aa2 0x10401b80310b32 0x4c06480e701de)) (q (w 0x1dc2001c00307fa 0x104440e845d14c2 0x1d8a009c0310bfa 0x184c35587bd0f2e) (w 0x1adc07987050b42 0xf4c18f83ed0e52 0xde22c845308ba 0x27d414887730639))) (q (q (w 0x33c53e82df05fa 0x11641978335006e 0xef4071845d08a6 0x17841e980030986) (w 0x132a01bc4290026 0x106130875f0ef6 0xc3b680f915de 0x17f453e82fd0822)) (q (w 0x1f22009c013006e 0xdc009841114f2 0x91402f86828027 0x1fb418c875f0e76) (w 0x20743e4882715e6 0xde00980310822 0x19e22d845d0109 0xda03cc45b106d))))) (q (q (q (q (w 0x27d40e9403780ce 0x130c22e879302c2 0x116c21f883f0faa 0xc4009803707fa) (w 0x11a4101876c80cf 0xc440e84c302c2 0x1f244138607103e 0x4c01b860700ce)) (q (w 0x19e16c8710806f 0x1aac3de82bb0081 0x1e4c071832f066a 0x130c1de845308b2) (w 0x20fc1fe8003063e 0x10a401b801308b6 0x1e6009803100f2 0x4e03c8013094d))) (q (q (w 0x20740f284c302c1 0x11a43b6881f0062 0x21600980790822 0x207c262834d0495) (w 0x1e4018831f103a 0x2143bd80130ebe 0x4e2088003006e 0x1a01bc5ad0549)) (q (w 0x166400980798816 0x4c27a80788027 0xbc41a40138b32 0x103c1f1858b0f8a) (w 0x289440440798026 0x4c20783e300f2 0x21424584ea810b 0x1e4404858501b2)))) (q (q (q (w 0x4c1f186030062 0x16144b84031881e 0x166420580070d6a 0x21fc00984110ffa) (w 0x102c00384110ffa 0x23aa03cc5990026 0x4c042c607106a 0x3e453087688113)) (q (w 0xc22d88090082 0x162c3e2827900f2 0x22420580070026 0x1e009885f0b32) (w 0x2022020c01310bd 0x1d7c020845b15de 0x1f1401885010176 0x1c3ff80030b16))) (q (q (w 0x1844009859904f2 0x1e00980850026 0x174a009c45b1099 0x1a018c2d9085e) (w 0x7b43af4007881e 0x7e00f85948083 0x1e626184d91065 0x1ab2042c3950bb9)) (q (w 0x163c2de40898ac6 0x2c60348226814b 0x298205dc98309e9 0xacc14440bd8bfe) (w 0x3162678280817f 0x61a063c58d0951 0xacc0df40d38566 0x160c1800481b3)))))))) (q (q (q (q (q (q (q (w 0xc8a06fc09506b1 0x95c3af40e78a06 0x3be0c7875e81d7 0x1d7a07fc2510ebd) (w 0x138c3af410f84b6 0x4de129875e823f 0x1d7a036c06d0ebd 0x1943af406b80d6)) (q (w 0x5860da875e80cb 0x1d7a0b1c1b70ebd 0x6ec3af4187837a 0x63e0c8875e831b) (w 0x1d7a0c8c1970ebd 0x6e43af419583c6 0x6660f4875e832f 0x71a0cdc1ef0ebd))) (q (q (w 0x7340e4419f839a 0x6860e681a08347 0x13b20d9c1cd04b9 0x73403741b5839a) (w 0xb64217836a80df 0x6e60c682a6836f 0x12520ddc2f50621 0x15a406341bd8afe)) (q (w 0x31e4d58ab302fa 0x5160b98145014d 0x201422386871085 0x6fe26b841f056a) (w 0x6ac05c80010c1d 0x1d7415f84551482 0x18d4282852103ea 0x22242a186e101ce)))) (q (q (q (w 0x5c452388430d16 0x55403880a3014e 0x3240a28757037e 0x19dc317870912a6) (w 0x195432b88bf10a6 0xec4336864f0c9a 0x9843f78839049a 0x12041df805f0566)) (q (w 0x3f2000c4d7030a 0x15542b28567009a 0x1a9c3a9816d02d2 0x2732038c10b0b1e) (w 0xac0d040a3831a 0x181c2ff89d48057 0x8fc43040a78fca 0x63423f803d095a))) (q (q (w 0x2e60778198807b 0x39e0cb811d054d 0x27ea077c13304e9 0x188c46b8725068a) (w 0x65c55940fd8cd6 0x6444ba410d821a 0x10208ec11f08fe 0x5a099c1f1045e)) (q (w 0x5b4096812f090e 0x3fc0ff414582d2 0x3ac03580b882e3 0x15bc1398415002e) (w 0x4340c6855b0ada 0x18cc1d040b98146 0x6861d18400832f 0x15a42b682ef09f5))))) (q (q (q (q (w 0x4340c681f703f6 0xbdc2c680b90146 0x1960328a548147 0x7fa05cc2f701cd) (w 0x63c0cc40e781d6 0x14440c7848e821b 0x1ac00b418d8af2 0x8540f841bf808a)) (q (w 0x27c05641c78422 0xfa400d409f8a7a 0x32419f40ad819e 0x224c196802d07e2) (w 0x41c24b41c98852 0x5c0df8a28839b 0x2e605c81030222 0x1c20e9c37f0cb9))) (q (q (w 0x3ac428407185fa 0x5c6075817083ab 0x23544948519142d 0xc4412280eb01fe) (w 0x104029813283c7 0x796087831080a7 0x14f410c838f0791 0x50a03bc077016a)) (q (w 0x4dc12140b58666 0x14b40b1830b011e 0xc1c21281d8826f 0x344044414383ee) (w 0x50c15388b3142e 0x3461a88adc8113 0xdc20a1c4f309e1 0x213c068846108ae)))) (q (q (q (w 0x68a0ecc429063e 0xbdc06341a38472 0xbdc04480c78222 0x226088817d0ad2) (w 0x5c0ce806900ed 0xc0c08a87e903fe 0xbf40b6808b011e 0x12c0d140778216)) (q (w 0x5b429f82b1033b 0x24406641a38212 0x16e02d831c8123 0x2aea0f4c2d11425) (w 0x1a4435941198232 0x1fc289821883d7 0x4b40df407f957a 0xb020f6ca8502a2))) (q (q (w 0x2c5a0f7c2df0bc6 0x63455e887d01fe 0xd1c323418d88fe 0xdec22a87f083eb) (w 0xef424c845f08e2 0x15a42ad8a7483f3 0xbd43a4811b0622 0x1a84015808483f7)) (q (w 0x17740aa8565005a 0x16c1b4402b8af2 0x6141be405b86ca 0x91c2d981d6810b) (w 0x7740ef818104f6 0xd8c320803f02ea 0xfac1f68659063a 0xd1c20283d10d5e)))))) (q (q (q (q (q (w 0x117c449847100b6 0x5cc2318455010a 0x5b201fc3bf08e2 0x75e580808f0216) (w 0x42c0eb83c50559 0x148c12486e083af 0xa0c10382848407 0x50e51a8142840f)) (q (w 0x176c16382650d15 0x84e28d83928423 0x1c1411286690285 0x19c433b88d710d6) (w 0x5120a1c51b0cd6 0x54c2ee421590fa 0x5c42dd812f060a 0x27f20a9c2f50376))) (q (q (w 0x28e432341718b26 0xbe01780828447 0xf608f85970079 0x20e32989690905) (w 0x89618c80eb14d1 0xff4113c84d1009 0x47c085818c845f 0x22044228403031b)) (q (w 0x8bc21587570af2 0xc3c0a24239883e 0x37c00a807f01d6 0x223211ec5b90216) (w 0x143c03f80eb01fe 0x52c032407f8af2 0xea41e68167064a 0x220403f874b047a)))) (q (q (q (w 0x16e4085857906a6 0x852032c89f01ca 0x7b40728065031e 0x8bc21587570216) (w 0x1dda03fc823083e 0x211411c807f0772 0x107c42185791102 0x8340d2407f9046)) (q (w 0x46454b80530336 0x159c2ae8053880a 0x156402941198bba 0x215427f81190aa6) (w 0x39444f81250a36 0x42c0a981ed108a 0xef4215875713e6 0x8bc19984431046))) (q (q (w 0x20cc23d84e9083e 0xbc411a4053905a 0x844075851506de 0xc642db878b014a) (w 0x118c42288890b1e 0x10ac3ab80530eee 0x208c20f8843045e 0x15ac0b8405380fe)) (q (w 0x2540498535096a 0x4940c3835d00aa 0x27cc08581ed113e 0x1d5c2018593083e) (w 0xc5202ac22f0856 0x16dc075809d05e2 0x2114444807f8632 0x210c029859300aa))))) (q (q (q (q (w 0x163c03f40539046 0x210c02ac8451112 0xd441a5882880ff 0xc44103824510d2) (w 0x3640a182df05ce 0x108413082b3035a 0x146c262842b084e 0x239c0bd4093877a)) (q (w 0xbd408d88610ad2 0x20e418f80930fa2 0x15e444088450902 0x14c117842b0eae) (w 0x24e411841f1086 0x2762bc83090289 0x12d435281a7128d 0x1d043cc805f0b8a))) (q (q (w 0xd0c1c680af06de 0x91404e832d005a 0x107c2bc88810622 0x137423f85930216) (w 0x27644f835d01ca 0x21f43e6856702e1 0x27620f889f013a 0xac01085110429)) (q (w 0x42c20f8a8502aa 0x7ec4ef809c8043 0x20cc085841f0042 0x10ac3ab83e50126) (w 0x210c4118053045e 0x15e444085268043 0x843bb841f1086 0x2b437d40219046)))) (q (q (q (w 0x258c1a585b505f6 0x1a8c468805d01a2 0xc7c1de83210dce 0x2c02015c839084e) (w 0x1d0406481d705f2 0x984159800105fe 0x6142158757083e 0x7ec3e8405d8666)) (q (w 0x20cc20f810b00ba 0x118c444402b8056 0xacc17f80c90d16 0xac3bb803304c2) (w 0x1d5c421841f0666 0x20b44f881850856 0x208c029822f0042 0xff421482268043))) (q (q (w 0x1c20488230042 0xa657f80288043 0x127440183510ef1 0x1c7c28d88d71132) (w 0x20cc03c854b0e32 0x211401e89b1006e 0xae16c88390042 0x1eb201bc18f0431)) (q (w 0x134323856f033a 0x5b4111809a807b 0x824273818a80a7 0x17613082870292) (w 0xb54167845f0f75 0xfb42a383d500ba 0x188c31f889310d6 0xcbc36b86cd0d96))))))) (q (q (q (w 0xef44678471066a 0x47c0e5405d81aa 0x63c0cc81f10127 0x43c09e8311157a) (w 0x5bc3a0877700da 0x843e8805d02e6 0x208c3ab87ef1072 0x3fc1d2405d8902)) (q (w 0xcc3bb81bb01d6 0x26e14a85970222 0x170c02e80471089 0x2252023c22f0136) (w 0x18427486270932 0x15c0bf818903e2 0xe5c2fc40398072 0xa1c2448545059e))) (q (q (w 0x1d040878039157e 0xff4537845f08aa 0x1aec31182610fde 0x1c1437286b110d6) (w 0xef44b188930d9a 0x2a4435b8969127e 0xccc22180d50042 0x1f440238055105a)) (w 0x208c3ab822f0136 0x398b86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614054530986816237518518034449),(1,52),(2,51509734987502575441508606129801043986),(3,249),(4,6287759928510736232138759754465301),(7,117112150016204),(9,117106512167009),(10,14631420108),(11,9798992004),(13,1012734087889932557149410598930),(14,812186592599971418776158175302),(15,3099219652964123844614),(16,118205553811509),(18,940872212367812165840188850205),(20,66498447134107581939949712),(21,2832532238374887260462631597163090558027276308),(22,14228693133),(23,139104865755256),(24,14020088505352818434077),(25,9150125539248090554399),(27,8707894623874210431016),(28,626472621544328230819512885288),(29,126033911278573611454472212),(30,569517404844666206934417924137),(31,772658231713370436249423588399670776019764942810255178823387961393832790367289361),(32,1044926384022028328),(33,104465886683271),(34,9195020328),(38,15436669071),(39,103064763297142438894026760),(40,6896281736338326593700355950043156),(41,4685768996136044698220462964129936),(44,1477237857079926791),(45,54500498020118270004728277602044026898),(50,23112760245797351453812556270632338745760645316648),(51,38388006850642804067246100),(53,9195003944),(54,9731907624),(55,648593671881523241),(56,1148544363246379165),(59,77077470618142893564731537),(60,16644882537),(63,9150553403757377290280),(64,15099961385),(65,578520902354251256326222122600198475948040),(66,126034354072506568653840425),(67,93693817303195486557298695),(68,17114521783),(70,1116979577060335703),(72,8302030216108658794639),(73,70428378461625503995445288),(75,74357461319992923332534415),(76,927845989125062799),(79,6494006101954683568264),(81,1148544912935280680),(83,141302345416862),(88,882795697455374469),(89,604183958513249633632395526277),(90,1878069770868924469),(92,1148536114761670696),(93,549486988999696413),(94,17114603679),(95,3800484176835083935785),(97,100067571884085),(98,1878069770868924476),(99,140203236450487),(101,572025878931538005),(102,123709890871453),(104,1477237309136248839),(105,37782843027611083434532905),(108,314470019275912664308439752745),(111,76775276016191141974368391),(113,3800443658184346435652),(115,102266461077544),(117,11879686184),(119,7748474770410060284051),(120,115465993148859566548385839),(126,6267574083974059259697620790468649),(127,11879702568),(129,17114259603),(130,1117010915222388856),(134,8449401514412288835624),(135,11879456808),(137,9150409306713055330424),(138,1148536113151058067),(139,4612140928724499865629),(141,118209782366367),(142,1040457422299242536),(143,128108608659496),(149,15237762766501980201061),(152,557121078272726585324201902213),(153,70126183859667699789512744),(155,9408879905323732836392),(158,8264934065977940910215),(159,3726625139647538602004),(162,7010537454567249068164),(163,106691098052134158999961620),(176,100617059360808),(177,127005338427432),(178,6530863560755663478926),(187,1130524467044843668),(188,26297162094878091974615047),(190,140200014921878),(195,127004801294376),(198,76473081517829871952437288),(199,125905692565544),(200,125905155432488),(201,3800484193329771479060),(202,91820295004200),(203,38085074311363110877102110),(204,792724804889280552),(207,819750800901324841),(208,1540278906820091926),(209,9408875409972053401641),(216,37782510914157413711192081),(217,797232803100098601),(218,136355080093737),(219,37782916796570230849773585),(220,1040435979809374248),(222,8707894651364685938852),(223,9799016488),(225,6287809439160762819127105703559172),(227,1067480666646577192),(228,8458388794210214603646486222479445),(230,1076447732250574991),(233,462801633149612617364626349141550552154118),(234,140200551784488),(235,76472491046348341319467153),(236,517285696562587190436831745182526752497695),(237,1873556825593995332),(241,111230584212401856413704232),(242,12751872040),(243,15385147564608570490916),(244,1711436584052023349),(245,983023526947182519640178409540),(246,8117535753773799079976),(247,1657394488840683583),(248,1044931881580167208),(249,563005484933226578),(250,968389380887797831),(252,17678402926244311452742044862245908953497411744632907118116880),(254,1148549312122667180),(255,12483674284),(257,1657394488370651177),(258,7464199112992829002547930111213584),(259,51177793118972444890362744494667038740),(261,126035128795205474451865645),(265,38387896264764402701041726),(266,774706557619454084),(267,140203706310846),(270,7464694288403194724572744542183446),(271,1878069770869022805),(274,140750307647528),(276,2535563671855448907461402672087084),(277,14057162137485802512482),(278,572025878931578965),(279,136353871233108),(280,9298199461219823001693),(281,37783433354957087375491120),(283,563005485268770898),(285,4649875535349972517949877382022667729516273670),(295,15089657353967874932752),(305,12101532534548837097480),(307,1153061707843231934),(308,37782510914157413711216669),(315,311992929754936902669436469278),(319,114852565035854140124397653),(326,2535563662182935433296210846588946),(337,12101532540046731223110),(339,104465886920854),(342,139103053660317),(343,106691540755986326418145288),(346,30528956027997584028368913),(347,37782732347132897147518996),(353,1148553160883134623),(354,34714098371530974360834819559070265760292674879494),(357,9076897086833086128283),(372,391859900583944221),(377,102763675765575525170003988),(385,1148520719988269206),(388,9003042556542897758381),(398,32039855016569794759639046),(402,797224555756265614),(403,37782326446705681499455508),(405,126035128795207673676472356),(411,1040435979809374353),(412,2150098843603716459575852614696964),(413,1135030266232430748),(414,1031444175731146949),(415,76170591731938093320798348),(423,1711436583985127484),(429,609136323133350497794323972231),(431,117661570228358),(435,37782141979262745380798493),(438,15053020595190753755202),(441,14698553488),(442,202317119479856),(444,93694038668630720082354207),(445,3791573151497639196496790960405645673124872245),(447,8052958443916356020440079561826310),(448,272379453477299941392855384086),(450,9039850436711890976915),(453,14020097521897922011165),(458,1130533264211607716),(462,16913375373),(463,15938549880221713530900),(470,7010478906671977603212),(471,140202162643103),(482,932349587141869713),(483,1022438075987951764),(486,15034097808),(495,1108005919286411414),(513,1116979577530286177),(523,186923084324884),(526,1148538315798208669),(537,8560329699925943435414),(541,121510330744989),(545,136354743648361),(566,113260906021007),(571,140202833838288),(572,9408965512752537133215),(577,3657725147760045242221036917539496693059624968),(582,614092012668444265344075858053),(584,1062977070777794724),(587,131401304367238),(591,563006585048891477),(592,2109625640724585885447466298687510),(599,31435465893740974772355080),(601,37782953658532082238308398),(608,623996741022769880327166271538),(613,31133049840777345768955926),(621,93090424327065744735379485),(634,8322211925),(637,77077544414117043620905126),(645,9150292208173934755960),(646,562996686424023069),(651,138554371571884),(660,13503584176538181550126),(663,623995532835148849703758168196),(665,93695551301644764466978838),(667,1040432130780553366),(668,74959784096699728287170576),(670,932341889620869256),(671,1148555359369486495),(678,9150575938799018229880),(679,25692699185069677875634181),(701,61147003097275227364555517762478899266),(732,1139531116677685405),(735,9150242665829321703544),(739,14647097636781151133702),(742,309521885453296455196713787433),(747,732891937948003540729415933990),(751,3383639),(755,77682892848727232232439986),(756,9150233644883486449693),(782,37782326446705681700921364),(784,1657393387718156329),(785,3547445),(790,11437445230550093045801),(793,1769972931565568044),(794,11437553313092724973609),(795,3252501),(796,14056905430107817664580),(804,120956950651027),(809,3481897),(811,3547433),(813,14499618272979467206722),(814,1783483730447679532),(815,14942340130748496445506),(816,1819512527466643500),(818,1153061709319823567),(832,3547447),(833,4685936913315822444552),(838,3187015),(839,3252549),(842,3318087),(849,3514697),(851,986392782670373014),(852,140204712960215),(857,812187197062890234389511913540),(864,3023159),(866,1477234008789426193),(867,1540287703248683030),(873,3514721),(880,1657385142521823273),(889,61151141169391593562277898683723096081),(890,1112493574115811485),(898,3481969),(901,14905446626656480772125),(906,59378191638545),(909,4612140914978859687977),(916,3800443658184345960468),(933,1117012568181407864),(944,1139547059529613432),(946,87421107708039),(954,1711436586065240109),(956,102762605791365006471888902),(958,886442146225986545258905526342),(962,9445872501804105965589),(964,855786744209186958),(967,623991905946860888497117528197),(970,1148505324610617464),(981,127005875232913),(983,21103644591356310488466181658901880873),(985,1585320401322631185),(990,14647106643980540108804),(998,1139548160047939757),(1006,1148555359436529823),(1008,77077544251975361669415054),(1009,1657456061021814825),(1010,121),(1011,9408884439714182652111),(1013,262470492037476332793191841836),(1053,9076843046387410583591),(1056,32644834507279763107266628),(1060,100617059295382),(1061,1139547057448534136),(1062,14295171158),(1063,1711554783766814797),(1064,17114325164),(1067,108313439240333),(1068,1144050652847808599),(1069,3416445),(1072,118210252169382),(1073,93694961032856553415680031),(1075,1531274456680013844),(1079,12617964806318856790047),(1081,3121521),(1083,981885336094474395),(1086,12819202207),(1092,141295700902008),(1094,9335151509363248971948),(1097,3416405),(1100,3449173),(1103,1116979029250982008),(1112,140754602557599),(1119,3416373),(1120,1116972980930379896),(1127,29319845709414273399390228),(1128,3514709),(1131,3383655),(1142,77078097897519443577815218),(1144,3449161),(1145,31435650392705809076453384),(1153,37783433305410893599178784),(1154,11363464596172743024676),(1156,2793801),(1160,11437260579666835972134),(1163,16040902799),(1172,140204578291884),(1175,111527244034444843116969992),(1176,1531279404817883218),(1184,17114603710),(1189,1477234008789426184),(1190,1153061709319946430),(1199,33249297399069380650074144),(1204,3481929),(1210,8560320698775009263749),(1216,63475173286816934754680979),(1220,1477237856945709064),(1226,4685936913318104317974),(1227,124825649627337670324174870),(1230,17181958289),(1236,1067474069576982676),(1237,118211661512887),(1240,38388006841633956014825492),(1241,14610298741270619193410),(1249,9076838540034976899143),(1250,4612140935321770958889),(1253,9224227823600260079773),(1258,1144050659156541560),(1263,1116992766971650089),(1265,1116980128896811128),(1266,136354542321748),(1273,140204712845471),(1276,614075689328720546893587841144),(1280,117108525678728),(1284,66498963696977144620138636),(1287,1711437685778587708),(1301,128452205509049651562856456),(1302,1148553160883159163),(1307,9335169515514481582200),(1311,14942434715138039316546),(1312,14610393321811267387458),(1313,104464813121671),(1315,13577366645385034596400),(1317,1108003719927218247),(1328,17181958303),(1335,1585320401322614801),(1346,118208171507848),(1347,12752208017),(1348,120956816408709),(1352,1531279404817883156),(1369,140200014823574),(1371,17181368479),(1374,11812569247),(1379,11363464596172743024660),(1386,77078245480468785201930390),(1387,990904629574475924),(1403,1540278906819895303),(1405,17181278367),(1414,136353804877921),(1416,9224227818652189425818),(1420,6752292051881529942166),(1422,2535563671855448907461402336337926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x146c0d6892f0dc1 0xcbc3d7404789ba 0x233c4af845508be 0x1de202ac4dd077a) (w 0x117c34e88d101a2 0x35426d803b0ce6 0xf7c00a405d8566 0x5b41e28383009a)) (q (w 0x7fa030c10b147e 0x5420d813b0f9a 0xf141c1855d011e 0x28fc030816902da) (w 0x5cc3a0805d0e16 0x36416f82e700aa 0x20e401088330a36 0x42c06a84dd0fde))) (q (q (w 0x6ac2f18910802b 0x11541bd87790af6 0x19e434e870111a2 0x136c01d867308be) (w 0xacc06a84dd077a 0xfc448486b28077 0x1c2c3f58695065e 0x15616782d501aa)) (q (w 0x17631a86c10405 0xec22a845f00a9 0xee02e84dd077a 0x126423180150eed) (w 0x20e401083fd0076 0x5624085c30fde 0xbd40e0833700a5 0xf601e816c8077)))) (q (q (q (w 0xbd44d588610076 0x1f4401981110eee 0x1eac3bb4015802a 0x277c419874108c6) (w 0x61409f8193056a 0x8bc06a8015105a 0x213200ac8230042 0x1aa4416403b87fa)) (q (w 0x35401982b3027e 0x27cc3bb803b100a 0x1d5c01c8015108a 0xc5c0158092802b) (w 0x17840658609105a 0xc9c0bf819903e2 0x1b406a802105b2 0xef40d88741021e))) (q (q (w 0xc42015c8231086 0x4f4015884505fa 0x1d040b7810f0eee 0xec40281b104d2) (w 0x544218757077a 0x7d402d402b9046 0x11541e883d713be 0x3544d8850d08be)) (q (w 0x118c3bb803b100a 0x20e41c5871f11e2 0x210c3ab82d9077a 0x277a01cc4dd1046) (w 0x101c402850d0112 0x210c0158039108a 0x100a00ac757002a 0x102400a402b8216))))) (q (q (q (q (w 0x10140268166802b 0xe608583e1025a 0x59c0b2814b0a79 0x227c06f8095079a) (w 0xe40df8a850077 0x2af201cc10b002a 0x143c0c7888d01fe 0x28dc3a581ed00ca)) (q (w 0x1362bc80150b72 0x42c5428981037d 0xea02ac5630ac2 0x5401c8055024a) (w 0x4ac02040398216 0x64c548817f0d62 0x20b427480c9024a 0xe451b804d03da))) (q (q (w 0x211428d84c30042 0x5420388051066 0xc640758afa8073 0xe4020c6090077) (w 0x211441184630eee 0x17c12680468073 0x11c5438740808f 0x36416f8169025e)) (q (w 0x146c26187d113be 0x208c422802b002a 0x11c17a803c808f 0x211441980390056) (w 0x211441184031046 0x3dc0d781d28073 0x82c14d829903d2 0x1b34340889310b6)))) (q (q (q (w 0x227a01ec2610dae 0x224c023c0c905e6 0xa6c0368679024e 0x11c43d981590e82) (w 0xef441c87ef007a 0xd4402c403d84c2 0x82c478865d06fe 0x1ecc36686cf1126)) (q (w 0x7943a0404d8986 0xb7c17082e5009a 0x20e43f78461007a 0x20e4023403d84c2) (w 0x1de413e834e808f 0xda405b8351063a 0x49c02b81bf1312 0x216c4788461008e))) (q (q (w 0x1ecc36686cf1126 0x1361de84c31072 0x63c2e588510ef9 0x8140cc84b30936) (w 0xa840f481a7035e 0x1a0446b87050e46 0x1aec35886b711a2 0x118422b8159008e)) (q (w 0x130c41c87ef08e2 0x127c4168261077a 0x1d040368127021e 0x11a02ac03d009a) (w 0x84366889308c2 0x101c4028823002a 0x15202cc06d024e 0x1d0402c847102b6)))))) (q (q (q (q (q (w 0xef4010803d009a 0x178403f88230b1e 0x201400a80b90fa2 0x21440f1403d880e) (w 0x724382803500f6 0x6442e186cd0da2 0x1cc04f8198809b 0x1343d98741021e)) (q (w 0x48409181050322 0x201424f882d007a 0x1ddc2618021080e 0x208c2f0801500fe) (w 0x93415787b2807b 0xb7c05f404d80be 0x2224354894d105a 0x163c2f088331086))) (q (q (w 0x216c4b481d880ab 0x18b433c867d1126 0x1661de847102b6 0x1a04316815d0a65) (w 0x15415980590dae 0x8420388050066 0x1ddc01e88331072 0x20cc411801500e2)) (q (w 0xd6a01cc4090072 0x6fc542889f030e 0xd5c202856b07c2 0xe42c980150e96) (w 0x29044b481ea807b 0x32454886b708be 0xf41c1844903da 0x63441684430666)))) (q (q (q (w 0x1fbc01083fd0b72 0xef401c84991072 0x21142038805002a 0x211420188230082) (w 0x208c422802b1046 0x51407583108057 0x6fc54280e5007b 0x15600a82fd022a)) (q (w 0xf4408f82371059 0xd742c984050866 0x4d41c24059830e 0x1242030c74b0a5e) (w 0x58c0ca81ff1352 0x2b5c0ff4065823e 0x11fc03284ad0a5a 0x7f42564065823e))) (q (q (w 0xe642488195031e 0x47c3f3806100ca 0x87c0e4882d08fe 0x3bc3a087b30d9a) (w 0x6fc035806d07c2 0x1ddc02c889f024e 0xe42c9802100aa 0x1fc2e18407100a)) (q (w 0x208c00a802b0bc2 0x1e3c016833e80ab 0x9fa016c11f0322 0xccc28081f30c72) (w 0x414016882d0886 0x170c02a81210246 0x201401585e100fe 0xe400a8021080e))))) (q (q (q (q (w 0x2402889108057 0x1b5c36686811126 0xacc1de845f08e2 0x11e22f8046805b) (w 0x196c346832f0d65 0x11540ba86430c82 0x1a7438086f308be 0x14626e83bd0c9e)) (q (w 0x101428783570e95 0x5fc19683d1092a 0x8414283f107da 0x98420388050b26) (w 0x1562bc803908fe 0x1c1436986f303f1 0x19f433f865312d2 0x22fc44980550012))) (q (q (w 0x5043f7857900a2 0x137401c8499002a 0x101c402802d0566 0x1561fe80211072) (w 0x21409f86790011 0x841fe8055105a 0xacc203880509ba 0x195c478803e80ab)) (q (w 0x1b8438486ff0e06 0x93415984dd0bc6 0x23c438286f2807f 0x1b5c36786d10cae) (w 0x33c0eb8741007e 0x22fc4498207008e 0x50441c87ef0042 0x137401c85930932)))) (q (q (q (w 0xacc1308407100a 0x15416f85c300ba 0x21140ab80150b72 0x1c040f7403f8af2) (w 0x15426e83bd007e 0x21140ab80150b72 0x1d0406481d6807f 0xfc4168001027e)) (q (w 0x542dc805505be 0x55c4228407100a 0x213c3f5403f8566 0x11e449885b03d2) (w 0xb441a382a30fd5 0x242ac861d080a 0x11c33c869d00a2 0xff4016845f08aa))) (q (q (w 0x16b42e6805d09ba 0x28fa016c2610566 0x11e449885b109e 0x117c359832f147d) (w 0x198434980470d3a 0x20b401682e30c66 0x210c2d6822d0b9a 0x984159805d007e)) (q (w 0x20e43f7802107fa 0x164c24c80150282 0x201426e83bd0072 0xb60ab8845080e) (w 0x9c40fb8a8700a5 0xbd408d85371356 0x208c01c802d0fa2 0x211423187770216))))))) (q (q (q (q (q (q (w 0x1b0414c402d9046 0xf5c13b833906ea 0xa141f684170306 0xce4515403f84c2) (w 0x2406b80cf0cfa 0x224c45f84dd007e 0x216c0f482610416 0x1b144e186e08013)) (q (w 0x195432b86a30e12 0x1f8c241403f849a 0x13741de869d0e02 0x240f48196808f) (w 0x6a40c0804710b6 0x93401f81df03c2 0x1dc3a0846d00be 0x277c1c1882d08fe))) (q (q (w 0x5b43a589c50fa2 0xbf442180c70d4e 0x55c08589f3075e 0x20e43f7802107fa) (w 0x137441180390b26 0x17842038805002a 0x4fa004c02b005a 0x199441682ad0f0a)) (q (w 0x5401c85fb0d52 0x292c02d403f900a 0xa6433e896908c2 0xf441ea83d70672) (w 0xef414283ed0306 0x82c44988bf09ba 0x216c0f482610566 0x9242eb801a808f)))) (q (q (q (w 0x115c3f5836d00b6 0x19f4329896908c2 0x244400dc4dd077a 0x11c06b80cf0672) (w 0x216c10581e9109e 0x11e15982611126 0x19e4366837908e1 0x1461598261077a)) (q (w 0xce4058804d0e81 0xfb414283d702fe 0x98426e88390fde 0xa7a026c0190566) (w 0x13406783390036 0x213c07981050032 0x82c0e4804703d2 0x14445f889310b6))) (q (q (w 0x5441c87ef0042 0x201441180390b26 0x210c01582b304c2 0xf5423087ea802b) (w 0x6c043403987da 0x35c06785c70672 0x82c427865d0072 0xacc130889310b6)) (q (w 0x1b340ad84708037 0x5417082e50036 0xac41c87ef0042 0x210c4028823077a) (w 0x1ddc01982b3007e 0x101c402802d0012 0x146404140098056 0x2200ac95f0da2))))) (q (q (q (q (w 0x89418a40098812 0x2600380088037 0x7fc089812f1511 0xbd418880eb1632) (w 0x2442c88148043 0x2342fd8a608057 0x2440a88430056 0x4e009884a805b)) (q (w 0xe6004845b1029 0xfe01c87951089 0x98415981ad0941 0x1d2c20d816a808f) (w 0x85c19d839b122e 0xd41ce848d078e 0xc2026c1910682 0x140423d81330456))) (q (q (w 0x3b4026882d09d2 0x20cc2e1846f0016 0x29ba005c75700f2 0x22c3a08173028e) (w 0x3240708129002e 0x278c093816902da 0x2e3ab842f0016 0xf1c23c814d1621)) (q (w 0x12343a5855f0ada 0xe7403d807d072a 0x10740c88341006a 0x1b1c1ec80da809b) (w 0xadc4d986bf0c6e 0x21040bf833103ce 0x13a4280847b0266 0x41c00c804d105a)))) (q (q (q (w 0x504074812713c6 0x170c41c87ef0016 0xf9422e8777077a 0x2054419834d00f2) (w 0x943ab40198012 0x216c4cb812d0a3e 0x40434e869b02d2 0x1fbc02b81bf06d2)) (q (w 0x2440a834d077a 0x14642808380804b 0x15542bf85f7105a 0xd3401280190aa6) (w 0x1ddc1de883300f2 0x66004881508ba 0x7fc37e8201049d 0x146411082c30a52))) (q (q (w 0x4dc382853b148e 0x6dc01887410e42 0xef441684430a02 0x205422e877708b2) (w 0x21142c684990012 0x124c0c781fe804b 0xfcc1fb82cb012e 0x278c093816902da)) (q (w 0xc608f811d08fe 0x13607f81630fc1 0x4bc02680e70621 0x25a026c2fd02be) (w 0x1462c687dd0aca 0x3ac24b82c303fd 0x5ac028831103ca 0x3a40938107009a)))))) (q (q (q (q (q (w 0xbf401880250eae 0x2440a845d0eee 0x240a018c8450b1a 0x17dc21781730b56) (w 0x5b409684970eae 0x1b4080874102d2 0x2a22022c1bf008a 0x49c3ab89e3009a)) (q (w 0x15fc1fa83f9004a 0x642c680450062 0x11743bb82fd077a 0xe44228009102a) (w 0x245864019805a 0xaac2b4853e804b 0x16440518109009b 0x1ddc17e80250032))) (q (q (w 0x2114004881508ba 0x21cc31040198072 0x5453740258eea 0xef402f824d02e6) (w 0x744041401589ba 0x188c14e8905039e 0x173c39287210d02 0x163413085f70b56)) (q (w 0xd3402387d08073 0x2440a88330346 0x4844fc404789ba 0xbaa029c0e101da) (w 0x19e4380829b043a 0xd4344817f0656 0x9841c180750cbe 0x91438086e0806b)))) (q (q (q (w 0x6f40bf8abd0656 0x13ec15e80350a2e 0x67c1af83410166 0x14c093876513c6) (w 0x1464296852b0e82 0x11fc2bf8039002a 0xacc260871b105a 0x20e43f7829504c2)) (q (w 0x178426e83bd0b86 0x163422c845302ae 0x2440a82fd008e 0x1d5c21780190056) (w 0x2b5404c4035805a 0x5b4209856900a6 0x1f44084817d024e 0xbf4023858d006a))) (q (q (w 0x64015846f0012 0x30c2f388b0806b 0x5b40b483dd0156 0x18c03489e31182) (w 0x15fc01c80150e82 0x130438d882d08fe 0x170c14a82610566 0x163417e84dd077a)) (q (w 0xfea029c757085e 0x15bc20988770836 0x5a401180270ab6 0x424021801702fa) (w 0xd402987d10206 0xb401582fd008e 0x8e00c846f0012 0x15bc3ee89cb03fd))))) (q (q (q (q (w 0x9e17e83fb02ee 0x107c21d852b0071 0x278c1a080b3004e 0x1374074857f024e) (w 0xacc38d882d08fe 0xef420982fd008e 0xd623780090056 0x42409380e90825)) (q (w 0x11bc00480350fa2 0x7fc1078154806b 0x5b418180510622 0xe607482fd0246) (w 0x5f40b68051033d 0xd1c25a8a430246 0x173c38f88f11296 0x85c2fb85690b56))) (q (q (w 0xe420f843b0a56 0x10e02b858d05fa 0x11c01180350826 0xac17e846f0012) (w 0x2054046802d0032 0x11bc02040198012 0xc7407140238b86 0x1b42f488f2806b)) (q (w 0xfe4005404180ae 0xd44028041024e 0xef441c8757085e 0xd3403c802305fa) (w 0x205422c84531066 0x6fc500400b8012 0x5a4005812d0826 0x11bc004802305fa)))) (q (q (q (w 0x104c1fc80308017 0x640798045024e 0x163417e85e1077a 0x11bc004802d0046) (w 0xa54079802d0016 0x205400c80fb01ea 0x1644026400b8012 0x1f4417a81b90046)) (q (w 0xb400c80f30016 0x2e0048815011a 0xb140d485b10009 0x188c42d81df03c2) (w 0x1a9434e86810cae 0x98422c83ff0d8a 0x17c26e80fb01ea 0x4e419e4005849a))) (q (q (w 0x5fc4ba8493002e 0x245c07e8217120a 0x15fc26e8833036a 0x1dda011c71b105a) (w 0x6440a80f9007e 0x4c3b040318012 0x210c01887d10012 0x77400f8ac68027)) (q (w 0xda435286570c46 0x3ec159834d035a 0x7c01c8832803f 0x1d5c074812700ae) (w 0x107c214842f100a 0x1ddc26e83bd01e6 0x7e004881501f2 0x1d0404583c50045)))))))) (q (q (q (q (q (q (w 0xd34002816902da 0x3cc41c87ef1066 0x205407c87770566 0xcac34e40058012) (w 0x1a3c3de801d0306 0x761ff82b31366 0xe0c00788ed0e95 0x5a41e280c3003a)) (q (w 0x20e43f780150e82 0xa5426e83bd01e6 0x15fc1f280f90eee 0x1c6c416847f0b1a) (w 0x3e00488150566 0x1d5c0748043024d 0xbf40798005001e 0x2440a80f90eee))) (q (q (w 0x116c4228413003e 0x2054237800b0032 0x5b2002c0130012 0x3b4093806908da) (w 0x2b5429f81c5002e 0xbdc2c88ab30206 0x1ddc209817d0ad2 0x143e8802b08ba)) (q (w 0x3cc2378009102a 0x7343c440058032 0x7fc37a83030bee 0x79407f80eb1252) (w 0x1d5c01582fd0622 0x2e002802d05b2 0x47c23f883b0541 0x2c046400f85ca)))) (q (q (q (w 0xa72005c009102a 0x8cc33e84b30352 0x137402f824d0106 0xdfc0d4804e8027) (w 0x12bc19789b30fd6 0x13741de805f049a 0xf4c0bc845908a6 0xa340f0401584c2)) (q (w 0x1b14352865703be 0x5e26e805f049a 0x86c19683090365 0x8c43f587150afe) (w 0x20e43f7842d0b92 0x6623f87410b86 0x5541078857004d 0x14ac5168012803b))) (q (q (w 0x3a42bf801d0876 0x11fc00c8015100a 0x1fbc3a08001105a 0xef416b82d11072) (w 0x984188845908a6 0xbf4023858d0566 0x1401682d90eae 0x2440a845d0eee)) (q (w 0xeb2000c02b0016 0xc0c02480a9113e 0xbf41888a87064a 0x3d41ff80168027) (w 0x2c41c82b30002 0x11743bb80130e82 0xb643ab8009102a 0x6002802b005a))))) (q (q (q (q (w 0x5b4236856915a9 0x164408482a702fa 0xbf400980010fa2 0x2440a845d0eee) (w 0xb416c87570056 0x1a42df4001800a 0x2e2068822800b 0x19c40a40138002)) (q (w 0xbc42180d50012 0x3a00ac0011046 0xd1c41984b30b1a 0x174c43787290342) (w 0x234434085df0e46 0x20b42d785b10d62 0x45c05d8867073e 0xf4c16c82610fde))) (q (q (w 0x1f4407c843501aa 0x2f43bb8009102a 0x4c4028015108a 0x208c01788430eae) (w 0x52c01b400f8002 0x5b40b3887d061e 0x21f4187810c802b 0x20ca00bc04b007a)) (q (w 0xf0425b811f0426 0x21f427f8539038e 0x5c0b6801505be 0x56072889f0242) (w 0x47c0d389951065 0xa200bc1f10332 0x3fc0aa807d01d6 0x278c0c88017021e)))) (q (q (q (w 0x5600a812701e6 0x2bdc1f78b1d1261 0x76c38f86bf1132 0xccc2808a0f018a) (w 0x20e43f7882d0886 0x5e004881507a6 0x11cc32481bf0029 0x16b401d8009102a)) (q (w 0xbc42180bd108a 0x8a200ac0011046 0x76c380872b01e2 0x32c05a82d105ae) (w 0x110c00b83330a02 0x20e43f78015105a 0x2c40283d30fa2 0x21142d68009102a))) (q (q (w 0x208c0178843017a 0xc52005c00f0002 0x2754053831903aa 0x441180090016) (w 0x44f288228017 0x84239801a801f 0x5842d680bb0eae 0x42405e82a7108a)) (q (w 0x208c019877705ea 0x13d400582950002 0x2e0048815001e 0x19e434e82630385) (w 0xf0423386830476 0x16b426e805f049a 0xf4c2a7817901a6 0x178c2a0401584c2)))))) (q (q (q (q (q (w 0x9411d80150e02 0x16b412683c10d06 0x9841e9817901a6 0x192200ac4dd08ce) (w 0x1409681670122 0x20e402b80150e82 0x1ddc00088230102 0x20543e8800b08d2)) (q (w 0x17c00a40058012 0x8540458538802b 0x1304093850b01ca 0x201400a874104c2) (w 0x210c23487770026 0x208c04087d1005e 0x2440a800b0002 0x201426080051072))) (q (q (w 0x20401788430026 0x98400088230016 0x218a002c8450fa2 0x14ac16f80830cfa) (w 0x5e2c6808104ce 0xe444a082f11411 0x2f423b83730796 0x17c1e08017019a)) (q (w 0x9142ff84dd0142 0x6e4ce87408033 0x34008806f0a15 0x11fc00d80a10032) (w 0x1ddc07c84cb1066 0x142ff80bd0632 0x1d5c41c80d3105a 0x984005808106ce)))) (q (q (q (w 0x4c40284f50fa2 0x44118009102a 0x1cc098814e800b 0x13043a080e500d2) (w 0x278c0098805002a 0x205441c84690eee 0x984004800b0102 0x208c01788430fa2)) (q (w 0x643bb400d8002 0x39406e89e30632 0x11fc1b387570bfe 0x20413084cb1066) (w 0x34c4168009102a 0x344228013100a 0x20e43e8800501e6 0x4411802f1086))) (q (q (w 0x3040a840118016 0x5c06683190032 0x17c12683c10022 0x11fc2ff84dd0e82) (w 0x34c41684cb1066 0x1d5c05e87771072 0x984005808106ce 0x4c4028009102a)) (q (w 0xbc42187d101e6 0x208c002800d108a 0x28400d40118002 0x3442285ff0022) (w 0x1600280011046 0xc44025820f0a99 0xa9c424816d1632 0x1d5c002810905ea))))) (q (w 0x3c005808105d2 0x44118009102a 0x1414a80328013 0x242398ab68017) (w 0x2c3bb80011046 0x1f940038005001e 0x6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h47 h56 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4117,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R (R Z2194 u44 44) u59 59),Z3302⟩,⟨(R Z295 u69 69),(R Z1310 u58 58),Z2541,Z3579⟩,⟨(R u76 Z539 76),Z1592,(R u56 Z2764 56),Z3827⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u121 Z2981 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),Z2330,Z3337⟩,⟨Z353,(R Z1367 u59 59),(R Z2618 u59 59),Z3656⟩,⟨(R u108 (R u76 Z595 76) 108),(R u37 (R u1 Z1677 1) 37),(R u56 Z2814 56),Z3877⟩,⟨(R Z930 u81 81),(R u47 (R u37 Z1960 37) 47),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z4025⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4161,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),Z2370,Z3469⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),(R u56 Z2652 56),Z3721⟩,⟨Z671,Z1758,(R (R u56 Z2884 56) u64 64),Z3915⟩,⟨Z980,(R u56 (R u36 Z2030 36) 56),Z3155,Z4051⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1239 57),(R u47 Z2391 47),Z3524⟩,⟨(R u76 Z489 76),Z1565,Z2675,Z3776⟩,⟨Z762,(R Z1814 u100 100),(R u121 Z2937 121),Z3964⟩,⟨Z1015,(R u121 Z2106 121),Z3211,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R u108 (R u76 Z2256 76) 108),(R Z3311 u120 120)⟩,⟨(R Z326 u5 5),Z1322,(R Z2567 u58 58),Z3611⟩,⟨(R u76 Z544 76),Z1598,(R u56 Z2768 56),Z3832⟩,⟨Z903,(R u37 Z1911 37),(R u121 Z3028 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4141,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1143 21),Z2341,Z3384⟩,⟨Z382,(R Z1389 u92 92),Z2639,Z3663⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),Z2832,Z3881⟩,⟨Z941,(R u101 Z1988 101),(R Z3100 u92 92),Z4033⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1189 56),Z2375,Z3501⟩,⟨Z459,(R u85 Z1490 85),Z2656,Z3756⟩,⟨Z697,(R u36 Z1770 36),(R u57 Z2925 57),Z3945⟩,⟨(R Z985 u81 81),(R (R Z2058 u100 100) u120 120),Z3178,Z4056⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1251 57),(R u47 Z2401 47),Z3551⟩,⟨(R u76 Z498 76),Z1572,(R (R Z2694 u100 100) u120 120),Z3783⟩,⟨(R (R Z773 u80 80) u111 111),(R (R u36 Z1843 36) u44 44),(R u121 Z2941 121),Z3970⟩,⟨(R Z1036 u92 92),Z2135,Z3242,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u108 (R u76 Z2268 76) 108),Z3322⟩,⟨Z335,(R Z1338 u92 92),Z2590,Z3642⟩,⟨(R u76 Z548 76),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2797,Z3861⟩,⟨Z922,(R u101 Z1935 101),(R u121 Z3038 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4147,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),Z2346,Z3399⟩,⟨(R Z403 u80 80),Z1393,Z2644,Z3707⟩,⟨Z648,(R u36 Z1724 36),(R Z2854 u120 120),Z3886⟩,⟨Z956,(R Z2009 u111 111),(R u57 Z3112 57),Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1213 96),Z2381,Z3510⟩,⟨Z476,Z1507,(R u56 Z2660 56),Z3761⟩,⟨(R (R Z720 u80 80) u94 94),(R u36 Z1775 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3952⟩,⟨Z992,Z2064,(R Z3183 u58 58),Z4062⟩⟩,⟨⟨Z247,(R u121 Z1274 121),(R (R Z2461 u44 44) u64 64),Z3568⟩,⟨Z502,(R u96 Z1583 96),(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨Z786,(R u101 Z1890 101),(R u121 Z2945 121),Z3974⟩,⟨(R Z1041 u92 92),(R (R Z2143 u44 44) u58 58),(R Z3260 u111 111),Z4098⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,(R Z1128 u94 94),(R u47 (R u37 Z2290 37) 47),Z3328⟩,⟨(R Z348 u69 69),(R Z1363 u59 59),Z2594,Z3651⟩,⟨Z556,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2806,Z3873⟩,⟨Z926,(R u101 Z1939 101),Z3052,Z4020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2361,Z3427⟩,⟨(R u1 Z408 1),Z1409,(R u56 Z2648 56),Z3713⟩,⟨Z657,Z1732,(R u56 Z2863 56),Z3908⟩,⟨Z970,(R u56 (R u36 Z2023 36) 56),(R u121 Z3137 121),Z4043⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1222 96),(R u47 Z2387 47),Z3517⟩,⟨(R Z480 u12 12),Z1519,(R u56 (R u36 Z2664 36) 56),Z3769⟩,⟨(R u47 Z731 47),Z1809,(R u121 Z2933 121),Z3959⟩,⟨Z1007,(R u57 Z2080 57),(R Z3207 u94 94),Z4082⟩⟩,⟨⟨Z288,Z1288,Z2488,Z3574⟩,⟨Z531,(R u96 Z1587 96),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R u121 Z2977 121),Z3979⟩,⟨(R u85 Z1062 85),(R u108 Z2159 108),Z3291,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),(R u108 Z2205 108),(R u96 Z3303 96)⟩,⟨(R Z296 u69 69),(R Z1311 u58 58),(R Z2562 u58 58),Z3582⟩,⟨(R u76 Z541 76),Z1595,(R u56 Z2765 56),Z3828⟩,⟨Z897,Z1905,(R u121 Z2982 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),Z2335,Z3339⟩,⟨Z376,Z1381,(R Z2619 u59 59),Z3658⟩,⟨(R u108 (R u76 Z600 76) 108),(R u37 (R u1 Z1678 1) 37),(R u56 Z2815 56),Z3878⟩,⟨(R Z932 u81 81),(R u47 (R u37 Z1969 37) 47),(R u108 Z3084 108),Z4026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,Z2371,Z3470⟩,⟨(R u65 Z449 65),(R u85 Z1484 85),(R u56 (R u36 Z2653 36) 56),Z3722⟩,⟨Z685,(R Z1760 u100 100),(R (R u56 Z2885 56) u64 64),Z3916⟩,⟨Z981,(R u56 Z2031 56),Z3158,Z4052⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1242 57),(R u47 Z2392 47),Z3525⟩,⟨Z491,Z1566,Z2677,Z3778⟩,⟨Z764,(R u36 Z1822 36),(R u121 Z2938 121),Z3965⟩,⟨Z1018,Z2112,(R u47 Z3231 47),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u108 (R u76 Z2259 76) 108),Z3317⟩,⟨Z331,(R (R Z1335 u92 92) u94 94),Z2580,Z3613⟩,⟨(R u76 Z545 76),Z1599,Z2770,Z3833⟩,⟨Z906,(R u37 Z1913 37),(R u121 Z3029 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2342,Z3390⟩,⟨Z385,(R Z1390 u92 92),Z2641,Z3665⟩,⟨Z619,(R u101 (R u65 Z1704 65) 101),Z2849,Z3882⟩,⟨Z944,(R u101 Z1996 101),Z3105,Z4034⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1195 56),Z2376,Z3505⟩,⟨Z465,(R u85 Z1493 85),(R u36 Z2657 36),Z3758⟩,⟨Z702,(R u36 Z1771 36),(R u57 Z2926 57),Z3948⟩,⟨(R Z988 u81 81),(R (R Z2060 u100 100) u120 120),(R (R Z3179 u58 58) u64 64),Z4057⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1265 121),(R u47 Z2406 47),Z3563⟩,⟨(R u76 Z499 76),(R Z1577 u32 32),(R (R Z2696 u100 100) u120 120),Z3784⟩,⟨(R (R Z774 u80 80) u111 111),(R (R u36 Z1844 36) u44 44),(R u121 Z2942 121),Z3971⟩,⟨(R Z1037 u92 92),(R (R Z2138 u44 44) u58 58),Z3246,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u108 (R Z2270 u100 100) 108),Z3323⟩,⟨Z343,(R (R Z1340 u92 92) u94 94),Z2591,Z3644⟩,⟨Z550,(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2799,Z3866⟩,⟨Z923,(R u101 Z1936 101),(R u121 Z3039 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),Z2347,Z3410⟩,⟨(R Z404 u80 80),Z1396,Z2645,Z3708⟩,⟨Z650,(R u36 Z1726 36),(R Z2855 u120 120),Z3898⟩,⟨Z957,Z2011,(R u57 Z3118 57),Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R u47 Z2383 47),Z3512⟩,⟨Z477,Z1510,(R u36 Z2661 36),Z3762⟩,⟨(R (R Z721 u80 80) u94 94),Z1785,(R u121 Z2930 121),Z3953⟩,⟨Z1000,(R u57 Z2067 57),(R (R Z3184 u58 58) u64 64),Z4063⟩⟩,⟨⟨Z284,(R u121 Z1277 121),(R u108 Z2473 108),Z3569⟩,⟨Z512,(R u96 Z1584 96),(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨Z792,(R u101 Z1891 101),(R u121 Z2973 121),Z3975⟩,⟨(R u21 Z1053 21),(R u108 Z2147 108),(R Z3261 u111 111),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4133,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u101 Z2311 101),Z3331⟩,⟨(R Z349 u69 69),(R Z1364 u59 59),Z2613,Z3652⟩,⟨Z557,Z1659,(R u56 Z2811 56),Z3874⟩,⟨Z927,(R u101 Z1940 101),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),Z2362,Z3430⟩,⟨Z429,(R (R Z1417 u12 12) u32 32),Z2649,Z3715⟩,⟨Z660,Z1737,(R (R u56 Z2880 56) u64 64),Z3909⟩,⟨Z971,(R u56 Z2025 56),(R u121 Z3138 121),Z4047⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1225 96),(R u47 Z2388 47),Z3519⟩,⟨(R Z481 u12 12),Z1520,(R u56 Z2665 56),Z3773⟩,⟨(R u47 Z734 47),Z1810,(R u121 Z2934 121),Z3960⟩,⟨Z1011,(R u121 Z2096 121),(R Z3208 u94 94),Z4083⟩⟩,⟨⟨Z290,Z1296,(R u57 Z2490 57),Z3575⟩,⟨Z532,(R u96 Z1588 96),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),(R u121 Z2978 121),Z3980⟩,⟨(R u85 Z1066 85),Z2168,(R u96 Z3294 96),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4121,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1080 21),(R Z2222 u111 111),(R u96 Z3306 96)⟩,⟨(R Z298 u69 69),(R Z1312 u58 58),(R Z2563 u58 58),Z3602⟩,⟨(R u76 Z542 76),Z1596,(R u56 Z2766 56),Z3829⟩,⟨Z898,(R u37 Z1906 37),(R u121 Z3026 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),Z2336,Z3341⟩,⟨Z378,Z1384,Z2630,Z3660⟩,⟨(R u108 (R u76 Z606 76) 108),(R u101 (R u65 Z1692 65) 101),(R u56 Z2816 56),Z3879⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),(R u108 Z3090 108),Z4031⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2373,Z3473⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),(R u56 Z2654 56),Z3724⟩,⟨Z688,(R Z1762 u100 100),(R u57 Z2923 57),Z3917⟩,⟨Z982,Z2046,Z3167,Z4054⟩⟩,⟨⟨Z173,(R u57 Z1245 57),(R u47 Z2394 47),Z3540⟩,⟨(R u76 Z496 76),Z1570,Z2682,Z3780⟩,⟨(R Z771 u80 80),(R (R u36 Z1839 36) u44 44),(R u121 Z2939 121),Z3967⟩,⟨Z1021,Z2117,(R (R Z3233 u59 59) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u108 (R u76 Z2262 76) 108),Z3318⟩,⟨Z332,(R (R Z1336 u92 92) u94 94),Z2588,Z3620⟩,⟨(R u76 Z546 76),Z1605,Z2778,Z3835⟩,⟨Z920,(R u101 Z1932 101),(R u121 Z3036 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4145,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1154,Z2343,Z3393⟩,⟨(R Z400 u80 80),(R Z1391 u92 92),Z2642,Z3668⟩,⟨Z645,Z1712,Z2850,Z3883⟩,⟨Z945,(R u101 Z1997 101),(R u57 Z3106 57),Z4036⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1201 56),Z2378,Z3508⟩,⟨Z466,(R Z1496 u94 94),(R u56 Z2658 56),Z3759⟩,⟨Z706,(R u36 Z1773 36),(R u57 Z2927 57),Z3950⟩,⟨Z989,(R (R Z2062 u100 100) u120 120),(R (R Z3180 u58 58) u64 64),Z4058⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),(R u47 Z2408 47),Z3564⟩,⟨(R u76 Z500 76),(R u96 Z1580 96),(R (R Z2698 u100 100) u120 120),Z3786⟩,⟨(R (R Z775 u80 80) u111 111),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3972⟩,⟨(R Z1039 u92 92),(R (R Z2140 u44 44) u58 58),(R Z3258 u111 111),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u47 (R u37 Z2278 37) 47),Z3325⟩,⟨Z344,Z1341,Z2592,Z3645⟩,⟨Z551,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R Z2802 u120 120),Z3868⟩,⟨Z924,(R u101 Z1937 101),(R u121 Z3040 121),Z4015⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,(R u85 Z1159 85),Z2348,Z3412⟩,⟨(R Z405 u80 80),Z1398,Z2646,Z3710⟩,⟨Z651,(R u36 Z1727 36),(R Z2856 u120 120),Z3901⟩,⟨Z967,(R u56 (R u36 Z2017 36) 56),Z3129,Z4041⟩⟩,⟨⟨Z139,(R u96 Z1216 96),(R u47 Z2385 47),Z3514⟩,⟨Z478,Z1517,Z2662,Z3763⟩,⟨(R (R Z723 u80 80) u94 94),Z1791,(R u121 Z2931 121),Z3954⟩,⟨Z1003,(R u57 Z2070 57),Z3205,Z4064⟩⟩,⟨⟨Z286,(R u121 Z1280 121),(R u108 Z2478 108),Z3570⟩,⟨Z528,(R u96 Z1585 96),(R u37 (R u21 Z2719 21) 37),Z3792⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1892 101),(R u121 Z2974 121),Z3976⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2155 108),(R Z3262 u111 111),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R Z2325 u111 111),Z3333⟩,⟨(R Z350 u69 69),(R Z1365 u59 59),(R Z2615 u59 59),Z3653⟩,⟨Z558,(R u37 (R u1 Z1666 1) 37),(R u56 Z2812 56),Z3875⟩,⟨Z928,(R u101 Z1941 101),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z4023⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),Z2365,Z3452⟩,⟨(R u65 Z434 65),Z1447,(R u36 Z2650 36),Z3716⟩,⟨(R Z669 u69 69),Z1755,(R (R u56 Z2881 56) u64 64),Z3910⟩,⟨Z972,(R u56 (R u36 Z2028 36) 56),(R u121 Z3143 121),Z4048⟩⟩,⟨⟨(R u36 Z157 36),(R Z1231 u120 120),(R u47 Z2389 47),Z3521⟩,⟨(R u76 Z486 76),(R Z1524 u32 32),(R u56 (R u36 Z2666 36) 56),Z3774⟩,⟨(R u47 Z743 47),Z1811,(R u121 Z2935 121),Z3961⟩,⟨Z1013,(R u121 Z2100 121),(R Z3209 u94 94),Z4084⟩⟩,⟨⟨Z291,Z1300,Z2511,Z3577⟩,⟨(R Z533 u12 12),(R u96 Z1589 96),(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R u121 Z2979 121),Z3981⟩,⟨(R u85 Z1068 85),Z2170,(R u96 Z3297 96),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1081 21),(R u108 (R u76 Z2253 76) 108),(R u96 Z3309 96)⟩,⟨Z300,(R Z1313 u58 58),(R Z2565 u58 58),Z3608⟩,⟨(R u76 Z543 76),Z1597,(R u56 Z2767 56),Z3830⟩,⟨Z899,(R u37 Z1908 37),(R u121 Z3027 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2340,Z3351⟩,⟨Z379,(R Z1388 u92 92),Z2636,Z3661⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u101 (R u65 Z1698 65) 101),Z2824,Z3880⟩,⟨Z936,(R u47 (R u37 Z1972 37) 47),(R u108 Z3095 108),Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,Z2374,Z3491⟩,⟨Z455,(R u85 Z1488 85),(R u36 Z2655 36),Z3752⟩,⟨Z694,Z1765,(R u57 Z2924 57),Z3944⟩,⟨(R Z983 u81 81),Z2052,Z3168,Z4055⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1248 57),(R u47 Z2399 47),Z3545⟩,⟨(R u76 Z497 76),Z1571,Z2688,Z3782⟩,⟨(R (R Z772 u80 80) u111 111),(R (R u36 Z1842 36) u44 44),(R u121 Z2940 121),Z3968⟩,⟨Z1031,Z2124,Z3239,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R u108 (R u76 Z2265 76) 108),Z3321⟩,⟨Z334,(R (R Z1337 u92 92) u94 94),Z2589,Z3635⟩,⟨(R u76 Z547 76),(R u96 Z1641 96),Z2796,Z3854⟩,⟨Z921,(R u101 Z1934 101),(R u121 Z3037 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),Z2345,Z3397⟩,⟨(R Z401 u80 80),(R Z1392 u92 92),Z2643,Z3670⟩,⟨Z647,(R u36 Z1723 36),Z2852,Z3885⟩,⟨Z954,(R u101 Z2000 101),(R u57 Z3111 57),Z4037⟩⟩,⟨⟨(R u65 Z128 65),(R Z1203 u32 32),Z2379,Z3509⟩,⟨Z469,Z1506,(R u56 (R u36 Z2659 36) 56),Z3760⟩,⟨(R (R Z718 u80 80) u94 94),(R u36 Z1774 36),(R u57 Z2928 57),Z3951⟩,⟨Z990,(R (R Z2063 u100 100) u120 120),(R (R Z3181 u58 58) u64 64),Z4060⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1271 121),Z2435,Z3566⟩,⟨(R u76 Z501 76),(R u96 Z1582 96),(R (R Z2699 u100 100) u120 120),Z3787⟩,⟨Z781,(R u101 Z1889 101),(R u121 Z2944 121),Z3973⟩,⟨(R Z1040 u92 92),(R (R Z2141 u44 44) u58 58),Z3259,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4131,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1112 85),(R u47 (R u37 Z2287 37) 47),Z3327⟩,⟨Z346,Z1358,Z2593,Z3649⟩,⟨Z555,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2803 u120 120),Z3872⟩,⟨Z925,(R u101 Z1938 101),(R u121 Z3041 121),Z4017⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R u85 Z1166 85),Z2359,Z3415⟩,⟨Z406,Z1403,Z2647,Z3712⟩,⟨Z656,(R u36 Z1728 36),(R u56 Z2862 56),Z3907⟩,⟨Z969,(R u36 Z2022 36),(R u121 Z3132 121),Z4042⟩⟩,⟨⟨Z141,(R u96 Z1219 96),(R u47 Z2386 47),Z3515⟩,⟨Z479,Z1518,(R u36 Z2663 36),Z3764⟩,⟨Z724,Z1808,(R u121 Z2932 121),Z3958⟩,⟨Z1006,(R u57 Z2074 57),(R Z3206 u94 94),Z4081⟩⟩,⟨⟨Z287,(R Z1282 u81 81),(R (R Z2485 u80 80) u111 111),Z3572⟩,⟨Z529,(R u96 Z1586 96),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R u121 Z2976 121),Z3978⟩,⟨(R u85 Z1060 85),(R u108 Z2158 108),(R Z3263 u111 111),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4135,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),Z2329,Z3335⟩,⟨(R Z352 u69 69),(R Z1366 u59 59),(R Z2616 u59 59),Z3654⟩,⟨Z564,(R u37 (R u1 Z1672 1) 37),(R u56 Z2813 56),Z3876⟩,⟨Z929,(R u37 Z1959 37),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2369,Z3458⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2651,Z3718⟩,⟨(R Z670 u69 69),Z1757,(R u56 Z2882 56),Z3911⟩,⟨Z979,(R u36 Z2029 36),(R u121 Z3144 121),Z4049⟩⟩,⟨⟨(R u36 Z160 36),Z1235,(R u47 Z2390 47),Z3522⟩,⟨(R u76 Z488 76),Z1553,(R u36 Z2667 36),Z3775⟩,⟨Z761,(R Z1813 u100 100),(R u121 Z2936 121),Z3963⟩,⟨Z1014,(R u121 Z2102 121),(R Z3210 u94 94),Z4085⟩⟩,⟨⟨Z293,Z1305,(R u121 Z2516 121),Z3578⟩,⟨(R Z534 u12 12),Z1591,Z2753,Z3826⟩,⟨Z883,(R u101 Z1901 101),(R u121 Z2980 121),Z3983⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u47 Z2188 47),(R u96 Z3300 96),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
