import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2740301 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 8781505959783715618958) (lf 122609976533143) (lf 3424537)) (node (lf 15944059559941) (lf 12819341499) (lf 15436906723) (lf 3473751)) (node (lf 47830433718279) (lf 13758963909) (lf 69826572574799) (lf 1835104)) (node (lf 10773348923201055662084) (lf 6376005711) (lf 8523833403) (lf 10773348923201055662084))) (node (node (lf 13221568645) (lf 132503030849705) (lf 16846119067) (lf 3408169)) (node (lf 96216999387271) (lf 68723839311917) (lf 1062977070777794724) (lf 3539301)) (node (lf 10805780629) (lf 127007486189767) (lf 140203773255855) (lf 10805780629)) (node (lf 127004935774343) (lf 1712209) (lf 16980484285) (lf 127004935774343))) (node (node (lf 11208302727) (lf 1532083) (lf 69825498701915) (lf 3506485)) (node (lf 10134659219) (lf 1564735) (lf 128108608659625) (lf 3482023)) (node (lf 103914654638235) (lf 128107132035271) (lf 9445818464107209818288) (lf 103914654638235)) (node (lf 163831125229612) (lf 132506252353743) (lf 141304359002305) (lf 163831125229612))) (node (node (lf 79791760605864921497911300) (lf 1564823) (lf 140202833862863) (lf 3375433)) (node (lf 10268876947) (lf 35738356260913) (lf 68726792429613) (lf 3359103)) (node (lf 123708011454621) (lf 14631420108) (lf 2056371) (lf 123708011454621)) (node (lf 15906218149) (lf 1761491) (lf 3326211) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 62125695688745) (lf 1108003719927611542) (lf 3440925)) (node (lf 9887797121270329483268) (lf 16845856923) (lf 1603340847750594596) (lf 3318163)) (node (lf 10268893319) (lf 125907571875973) (lf 13503521126143398363182) (lf 1966192)) (node (lf 125905424130181) (lf 7449731087) (lf 17114816731) (lf 125905424130181))) (node (node (lf 13221798021) (lf 132503030833321) (lf 16980336797) (lf 3522857)) (node (lf 10035389090457605750792) (lf 68723570810909) (lf 1612349146651181094) (lf 3457383)) (node (lf 6107144219) (lf 127007083520135) (lf 62129856946257) (lf 6107144219)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 1720444884832075838) (lf 1035923583082487942))) (node (node (lf 13356032135) (lf 29140480991253) (lf 6510338135) (lf 3375425)) (node (lf 14161207443) (lf 69823350956079) (lf 132506789388489) (lf 3506547)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 1007699) (lf 6936696433977169445004)) (node (lf 12483674284) (lf 132505178579145) (lf 141304224686273) (lf 12483674284))) (node (node (lf 92918464454789) (lf 1482921) (lf 1843297) (lf 3539273)) (node (lf 10537345173) (lf 175926223028272) (lf 132507057823917) (lf 3539327)) (node (lf 123708011454609) (lf 5436448781) (lf 1126035161941164210) (lf 123708011454609)) (node (lf 3288719399) (lf 14430134419) (lf 3547567) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 62125695672361) (lf 6376087635) (lf 3408159)) (node (lf 112710479126669) (lf 35738222026781) (lf 130307497681061) (lf 3473761)) (node (lf 14429642887) (lf 1630279) (lf 132507192058063) (lf 14429642887)) (node (lf 810742502202318980) (lf 16040730831) (lf 2072701) (lf 810742502202318980))) (node (node (lf 2617319431) (lf 132504104607913) (lf 15101173917) (lf 3309867)) (node (lf 7674566190327676371080) (lf 103916399665309) (lf 131407143297191) (lf 3244399)) (node (lf 119859250954395) (lf 963883583378350214) (lf 1657386792661942320) (lf 119859250954395)) (node (lf 1333091880732508168) (lf 62128917192781) (lf 140204578824383) (lf 1333091880732508168))) (node (node (lf 40133852209159) (lf 1387137825643986964) (lf 6376087639) (lf 3506497)) (node (lf 29138736029715) (lf 12953575611) (lf 1080992019110461608) (lf 3219847)) (node (lf 6375858199) (lf 1044949476249731208) (lf 679987) (lf 6375858199)) (node (lf 7315267629) (lf 132505178579089) (lf 1157563658807279808) (lf 7315267629))) (node (node (lf 110511187435657) (lf 1384601) (lf 193520556818512) (lf 3293515)) (node (lf 12147990677) (lf 17248559281) (lf 139104127590605) (lf 1277980)) (node (lf 1351717) (lf 15906513101) (lf 16577781975) (lf 1351717)) (node (lf 7449600047) (lf 1613973) (lf 3293453) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 62125695639569) (lf 2056411) (lf 3211559)) (node (lf 3154255887) (lf 35738221977645) (lf 1062977070778040516) (lf 3162467)) (node (lf 153933305790484) (lf 56630687948871) (lf 132507191861423) (lf 153933305790484)) (node (lf 56627600613383) (lf 13893165199) (lf 1711436586065690684) (lf 56627600613383))) (node (node (lf 4765048839) (lf 3557187603) (lf 16980222109) (lf 3211569)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 9076870068535266164902) (lf 3375473)) (node (lf 33537050976269) (lf 12101424440460528091144) (lf 141303419347121) (lf 33537050976269)) (node (lf 15637815465) (lf 101553901283135817486237712) (lf 9445881521099197104318) (lf 15637815465))) (node (node (lf 22541666230281) (lf 12685058197) (lf 123710025195735) (lf 3227973)) (node (lf 29138736029701) (lf 140200686117039) (lf 62129722662989) (lf 3441021)) (node (lf 1288081174635397134) (lf 181425459019852) (lf 2023635) (lf 1288081174635397134)) (node (lf 11879686309) (lf 132506252353681) (lf 3227907) (lf 11879686309))) (node (node (lf 7379454317793297612932) (lf 4094124059) (lf 1153045214564843680) (lf 3342673)) (node (lf 1677910035) (lf 55530505183301) (lf 1135037413527748780) (lf 123158724870216)) (node (lf 55528894308389) (lf 1679501) (lf 8523849851) (lf 55528894308389)) (node (lf 11745419407) (lf 1540282755446358038) (lf 3277077) (lf 11745419407))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 1108007568553951430) (lf 3473689)) (node (lf 24740957921293) (lf 16845873339) (lf 1876069) (lf 3490135)) (node (lf 5838659603) (lf 125907840344261) (lf 69826572574767) (lf 138553498501216)) (node (lf 10773348927599370608644) (lf 7449747535) (lf 17114833147) (lf 10773348927599370608644))) (node (node (lf 10000375941) (lf 106114751783057) (lf 1843419) (lf 3424553)) (node (lf 113811198713999) (lf 68723839311901) (lf 1892455) (lf 3359079)) (node (lf 720660063086346376) (lf 113812943986823) (lf 1080995317645164718) (lf 720660063086346376)) (node (lf 11745419399) (lf 53331750412361) (lf 1153060609606910140) (lf 11745419399))) (node (node (lf 13355786375) (lf 1466515) (lf 6510338139) (lf 3522869)) (node (lf 12013707411) (lf 4362592315) (lf 132506789404873) (lf 3506545)) (node (lf 103914386186381) (lf 114912455614601) (lf 9445818464106941382832) (lf 103914386186381)) (node (lf 1433773) (lf 123709085573265) (lf 141304358904033) (lf 1433773))) (node (node (lf 110510650499207) (lf 1368215) (lf 140202699612375) (lf 3424585)) (node (lf 10537312403) (lf 1441187619047702576) (lf 13429734148748914294828) (lf 3383707)) (node (lf 106113677861009) (lf 1679437) (lf 1859795) (lf 106113677861009)) (node (lf 12684992653) (lf 1794259) (lf 3350935) (lf 12684992653)))) (node (node (node (lf 1089541) (lf 62126769446959) (lf 1108007568553853078) (lf 3490077)) (node (lf 86321394720901) (lf 9224227824150620029082) (lf 1603336999258325028) (lf 3375457)) (node (lf 118207768879239) (lf 15369609413) (lf 13503584177088541343790) (lf 2064508)) (node (lf 125906229502117) (lf 100949364644900102929432590) (lf 17114816699) (lf 125906229502117))) (node (node (lf 7231862348606289805445) (lf 106114751766673) (lf 1843405) (lf 3162411)) (node (lf 10035389090457605734408) (lf 68723570745373) (lf 1612345298024710182) (lf 3178861)) (node (lf 120407060603027) (lf 127008023109831) (lf 1657386792662171728) (lf 120407060603027)) (node (lf 1384489) (lf 53331750395977) (lf 1720444884831944766) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 69825498701903) (lf 3408193)) (node (lf 7748434236364146507923) (lf 8523358271) (lf 132506789388457) (lf 3252619)) (node (lf 4228079639) (lf 8560226109437932765320) (lf 1007667) (lf 4228079639)) (node (lf 1417261) (lf 114912724066449) (lf 141303419248833) (lf 1417261))) (node (node (lf 110510650499205) (lf 1482905) (lf 193520556818512) (lf 3162443)) (node (lf 10268876933) (lf 175926223011888) (lf 139104396091597) (lf 1179664)) (node (lf 864779649611399312) (lf 7315497029) (lf 17114783975) (lf 864779649611399312)) (node (lf 4228259887) (lf 14698569875) (lf 3383707) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 62126769446957) (lf 6107586587) (lf 3522847)) (node (lf 918828892453707908) (lf 68723839311931) (lf 130307766132901) (lf 3490145)) (node (lf 1253401) (lf 47834058006599) (lf 132507192058031) (lf 1253401)) (node (lf 1368103) (lf 14027448463) (lf 208915598884972) (lf 1368103))) (node (node (lf 4764803079) (lf 132504104607889) (lf 2072781) (lf 3326251)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 9076870068535266394310) (lf 3285391)) (node (lf 119859250946194) (lf 1035941177416278150) (lf 1657386792527724592) (lf 119859250946194)) (node (lf 1333091880732491784) (lf 62128917192777) (lf 9445881521099734106334) (lf 1333091880732491784))) (node (node (lf 40134925950983) (lf 1387141674136010772) (lf 69825364418639) (lf 3522881)) (node (lf 29139004465171) (lf 140200686117051) (lf 1049465172316979368) (lf 3375485)) (node (lf 1288081172219478030) (lf 647245) (lf 1666398938913718322) (lf 1288081172219478030)) (node (lf 7315234853) (lf 132506252353737) (lf 3162371) (lf 7315234853))) (node (node (lf 110512261177481) (lf 12953493657) (lf 23623114832) (lf 3342667)) (node (lf 12147925125) (lf 17248559265) (lf 139104127590573) (lf 1376296)) (node (lf 29140078370853) (lf 1679557) (lf 2023655) (lf 29140078370853)) (node (lf 11879702695) (lf 14094467220) (lf 3326221) (lf 11879702695)))) (node (node (node (lf 9463472261) (lf 62126769446929) (lf 1794203) (lf 3227943)) (node (lf 3154239495) (lf 35738221977629) (lf 1062977070778040484) (lf 3391845)) (node (lf 1261021641035644936) (lf 56630687883271) (lf 140203773452495) (lf 1261021641035644936)) (node (lf 1324114368627269638) (lf 16040845519) (lf 208915598770236) (lf 1324114368627269638))) (node (node (lf 79187223900077411688054791) (lf 1482931) (lf 1135030266031079580) (lf 3391797)) (node (lf 1204243) (lf 103915996946589) (lf 9076870067985174806694) (lf 3408241)) (node (lf 1279055281468424212) (lf 1477220814650114056) (lf 9445818464107210014928) (lf 1279055281468424212)) (node (lf 15637749897) (lf 123709085573321) (lf 9445881518900173848766) (lf 15637749897))) (node (node (lf 40133852274697) (lf 12148056213) (lf 140202833862875) (lf 3342661)) (node (lf 29139004465157) (lf 17114325179) (lf 68727060930637) (lf 3473789)) (node (lf 88521223381137) (lf 1695949) (lf 2023603) (lf 88521223381137)) (node (lf 12685025453) (lf 1728595) (lf 3252619) (lf 12685025453))) (node (node (lf 7379454317793767399558) (lf 8254890043) (lf 6913040483) (lf 3359063)) (node (lf 47830433718291) (lf 55530236715013) (lf 1957999) (lf 1638472)) (node (lf 55528088969221) (lf 15906480269) (lf 8389615707) (lf 55528088969221)) (node (lf 16040452263) (lf 1540278906820018198) (lf 3293461) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 35737416622121) (lf 999917328870719638) (lf 3490073)) (node (lf 42333143965709) (lf 16845889723) (lf 59930162274341) (lf 3539287)) (node (lf 5838659591) (lf 15369576645) (lf 69826438291535) (lf 1867876)) (node (lf 125905692598437) (lf 7449731143) (lf 16980599003) (lf 125905692598437))) (node (node (lf 13221601413) (lf 132504104607919) (lf 2072795) (lf 3457321)) (node (lf 113261375774854) (lf 33538661785629) (lf 61029808136231) (lf 3408231)) (node (lf 1269787) (lf 127008023060679) (lf 1144046262788145326) (lf 1269787)) (node (lf 15503581351) (lf 62127843434569) (lf 2089087) (lf 15503581351))) (node (node (lf 13355835527) (lf 1482805) (lf 53332690001999) (lf 3391803)) (node (lf 14161191059) (lf 69823350956091) (lf 132506789404841) (lf 3539313)) (node (lf 12684894365) (lf 128106595147913) (lf 9445818463007429755056) (lf 12684894365)) (node (lf 1532077) (lf 132505178595473) (lf 141304358904001) (lf 1532077))) (node (node (lf 110511187370119) (lf 1107989973884518550) (lf 140202699579599) (lf 3457353)) (node (lf 12147925139) (lf 1441187619047702576) (lf 139104396091621) (lf 3408255)) (node (lf 123705863905425) (lf 5436448837) (lf 1859763) (lf 123705863905425)) (node (lf 15906349229) (lf 1728659) (lf 3416479) (lf 15906349229)))) (node (node (node (lf 872488965) (lf 35737416605737) (lf 9076798001593970114710) (lf 3522845)) (node (lf 95117487743109) (lf 1548349) (lf 1603340847750348836) (lf 3408225)) (node (lf 14429659287) (lf 15369543813) (lf 13503584176538181550126) (lf 2080894)) (node (lf 125905692565637) (lf 14027448519) (lf 16846119099) (lf 125905692565637))) (node (node (lf 1105927) (lf 132504104607917) (lf 2072801) (lf 3195179)) (node (lf 97317584773257) (lf 106115557187741) (lf 1612349146650951718) (lf 3309933)) (node (lf 120409073885339) (lf 127007486173319) (lf 1657386792662171696) (lf 120409073885339)) (node (lf 1333091880732508196) (lf 62127843418185) (lf 1720444884026638398) (lf 1333091880732508196))) (node (node (lf 1122313) (lf 1387141674136125476) (lf 6510338127) (lf 3440961)) (node (lf 1220629) (lf 8523341883) (lf 128108474212521) (lf 3449251)) (node (lf 6375563287) (lf 1044945627757707400) (lf 811091) (lf 6375563287)) (node (lf 3288703013) (lf 132506252353741) (lf 1157564759124345056) (lf 3288703013))) (node (node (lf 110511187370117) (lf 1581225) (lf 23623114846) (lf 3195211)) (node (lf 12147957909) (lf 12953575585) (lf 139104396091565) (lf 1245208)) (node (lf 1008911880453062808) (lf 7315496973) (lf 17114783959) (lf 1008911880453062808)) (node (lf 7449485359) (lf 1728661) (lf 3490055) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 35737416572945) (lf 12765696389844703002650) (lf 3227941)) (node (lf 1171471) (lf 68723570860085) (lf 128108474179749) (lf 3514795)) (node (lf 1261021641035644936) (lf 56630687899719) (lf 140203907735759) (lf 1261021641035644936)) (node (lf 25841275035655) (lf 14966972615) (lf 1711436586065690684) (lf 25841275035655))) (node (node (lf 2617434119) (lf 8855301943827497320616) (lf 1679517) (lf 3391789)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 9076870068535266394278) (lf 3309935)) (node (lf 1286173) (lf 1035945575865442438) (lf 132507192107217) (lf 1286173)) (node (lf 97318121808009) (lf 53331750363153) (lf 9445881521099734106302) (lf 97318121808009))) (node (node (lf 22541666164741) (lf 12148170917) (lf 6376054863) (lf 3547567)) (node (lf 15944596496389) (lf 12953575599) (lf 1941613) (lf 3391869)) (node (lf 1288081174635429910) (lf 745549) (lf 2056439) (lf 1288081174635429910)) (node (lf 7315234829) (lf 123709085524113) (lf 3187075) (lf 7315234829))) (node (node (lf 110512261243017) (lf 105565197238424) (lf 15101206689) (lf 3359055)) (node (lf 6641530511650192507012) (lf 9445602264933595480224) (lf 130307497500845) (lf 1474612)) (node (lf 55528357437477) (lf 15906480325) (lf 2023639) (lf 55528357437477)) (node (lf 12819243183) (lf 1761367) (lf 3211535) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 91882494582086001678942224) (lf 16846151899) (lf 3326247)) (node (lf 5301723143) (lf 68723839311925) (lf 1044961022799544484) (lf 3424613)) (node (lf 153933305790472) (lf 12027664488512367419398) (lf 140203773452463) (lf 153933305790472)) (node (lf 127005338443943) (lf 14966972559) (lf 16980599021) (lf 127005338443943))) (node (node (lf 9597689991) (lf 12550840499) (lf 1826911) (lf 3424565)) (node (lf 1543675923) (lf 139100905971885) (lf 132506789404901) (lf 3441009)) (node (lf 1279055281468424204) (lf 1477224663142154248) (lf 9445818464107210014896) (lf 1279055281468424204)) (node (lf 8560081976655523119240) (lf 132505178595529) (lf 9408965512754617893054) (lf 8560081976655523119240))) (node (node (lf 40134926016521) (lf 846776247694688404) (lf 123710025162959) (lf 3211591)) (node (lf 10182836931262867980292) (lf 17114325167) (lf 68727060930605) (lf 3506557)) (node (lf 123705863938201) (lf 1794253) (lf 2056419) (lf 123705863938201)) (node (lf 11879686285) (lf 6107619411) (lf 3260675) (lf 11879686285))) (node (node (lf 7379454317793767399556) (lf 4228341787) (lf 194620404039779) (lf 3408215)) (node (lf 1677910023) (lf 1459208065542299652) (lf 69826572574823) (lf 123159664394326)) (node (lf 55528894341157) (lf 1695823) (lf 8389615675) (lf 55528894341157)) (node (lf 16040583343) (lf 1540282755446259734) (lf 3375385) (lf 16040583343))))) (node (node (node (node (lf 1204359) (lf 26941189333009) (lf 1108007568553951382) (lf 3522841)) (node (lf 9887797112474236461060) (lf 12550824091) (lf 1603340847750594628) (lf 3359067)) (node (lf 10268893331) (lf 13490495621) (lf 69826438291503) (lf 1884262)) (node (lf 125906229469349) (lf 5302181903) (lf 16980598971) (lf 125906229469349))) (node (node (lf 11074183301) (lf 132503030849681) (lf 1794205) (lf 3506473)) (node (lf 44533509398537) (lf 68723570810925) (lf 1612349146651181126) (lf 3424615)) (node (lf 3959660571) (lf 118210990497927) (lf 1974385) (lf 3959660571)) (node (lf 15503515783) (lf 62128917192783) (lf 1720444884832075870) (lf 15503515783))) (node (node (lf 13355901063) (lf 33538661834773) (lf 69825498701911) (lf 3350935)) (node (lf 12013723795) (lf 4362592303) (lf 128108608430249) (lf 3391859)) (node (lf 10537312397) (lf 1044949476249747652) (lf 1007715) (lf 10537312397)) (node (lf 1532079) (lf 123709085556937) (lf 141304358772929) (lf 1532079))) (node (node (lf 110512261111943) (lf 1581237) (lf 1144037465621479630) (lf 3490121)) (node (lf 86321931657349) (lf 175926223028284) (lf 132507057823949) (lf 3441023)) (node (lf 123708011454617) (lf 7315529805) (lf 1728691) (lf 123708011454617)) (node (lf 15906218125) (lf 14698602707) (lf 3514795) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 26941055115281) (lf 1794139) (lf 3359007)) (node (lf 95118293082253) (lf 35738222026805) (lf 128108474425509) (lf 3440993)) (node (lf 14429642899) (lf 1026932878649892996) (lf 140203907735783) (lf 14429642899)) (node (lf 125906229436549) (lf 14966989007) (lf 1144052860663316666) (lf 125906229436549))) (node (node (lf 1543577607) (lf 132503030833297) (lf 1843357) (lf 3244331)) (node (lf 6493974569610265067656) (lf 139101174472891) (lf 128108608643239) (lf 3211631)) (node (lf 119857237680274) (lf 127008023044231) (lf 13577312605488510795824) (lf 119857237680274)) (node (lf 1333088032240467976) (lf 44535388905489) (lf 140204578824415) (lf 1333088032240467976))) (node (node (lf 22541666164743) (lf 1387141674136125460) (lf 8523620447) (lf 3473729)) (node (lf 15944596496403) (lf 8523341871) (lf 132506789159081) (lf 3187075)) (node (lf 6375858203) (lf 1044949476249747592) (lf 811059) (lf 6375858203)) (node (lf 4094042157) (lf 123709085556881) (lf 1157564758318907584) (lf 4094042157))) (node (node (lf 110512261111941) (lf 1581209) (lf 193520556818512) (lf 3244363)) (node (lf 10537312389) (lf 141300197744801) (lf 132507057627309) (lf 98966515908636)) (node (lf 1008911880453062800) (lf 1712333) (lf 2089207) (lf 1008911880453062800)) (node (lf 7449468967) (lf 14161584277) (lf 3178761) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 62126769446953) (lf 1827035) (lf 3309861)) (node (lf 1140973575) (lf 68723570860061) (lf 130307497435301) (lf 3539297)) (node (lf 1261021641035644936) (lf 47833655336967) (lf 140203907735727) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 16040714439) (lf 208915598884924) (lf 56628003282983))) (node (node (lf 4764917767) (lf 3959857203) (lf 2072733) (lf 3178801)) (node (lf 7674638256168252850312) (lf 106115557073053) (lf 9076843046387410583718) (lf 3342703)) (node (lf 33537051025429) (lf 1646665) (lf 141303419347153) (lf 33537051025429)) (node (lf 11342749833) (lf 62128917192721) (lf 9445881521099733975230) (lf 11342749833))) (node (node (lf 40133852209157) (lf 12685058213) (lf 8523604055) (lf 3178821)) (node (lf 29139004497941) (lf 17114341567) (lf 68727060930661) (lf 3416479)) (node (lf 1288081174635429902) (lf 745551) (lf 2023651) (lf 1288081174635429902)) (node (lf 90673421238059478307602444) (lf 132505178546321) (lf 3195139) (lf 90673421238059478307602444))) (node (node (lf 6198790635083801870468) (lf 1531963) (lf 17248821409) (lf 3178833)) (node (lf 1237015) (lf 1613893) (lf 1135039063399170220) (lf 1572928)) (node (lf 29139809902597) (lf 1941709) (lf 2056315) (lf 29139809902597)) (node (lf 11879702671) (lf 1540282755446358086) (lf 3522833) (lf 11879702671)))) (node (node (node (lf 11074084997) (lf 91882494649641645491191824) (lf 14967070875) (lf 3375401)) (node (lf 9961593105863934074886) (lf 35738221912093) (lf 1062975421309026468) (lf 3457381)) (node (lf 153933305774088) (lf 118211393167559) (lf 131407143362735) (lf 153933305774088)) (node (lf 15503532199) (lf 16040714383) (lf 139105067180221) (lf 15503532199))) (node (node (lf 10134560903) (lf 12148170899) (lf 53332690034775) (lf 3473717)) (node (lf 1812111379) (lf 9298023808194401632412) (lf 128108608659657) (lf 3457393)) (node (lf 1279055281468375052) (lf 1477224663142137864) (lf 8892402629997261095088) (lf 1279055281468375052)) (node (lf 385069) (lf 114912858284177) (lf 141304359002353) (lf 385069))) (node (node (lf 40134926082057) (lf 1564839) (lf 140202833862871) (lf 3227975)) (node (lf 86321931657363) (lf 1581121) (lf 68726792429645) (lf 3539325)) (node (lf 106113677893777) (lf 1794255) (lf 2056403) (lf 106113677893777)) (node (lf 15906250925) (lf 5839151123) (lf 3293443) (lf 15906250925))) (node (node (lf 1155085) (lf 94905178124558541550665754) (lf 15504023779) (lf 3424599)) (node (lf 5838675991) (lf 1459221259950268420) (lf 62129856897071) (lf 1753174)) (node (lf 55528894275589) (lf 5436465223) (lf 8523833435) (lf 55528894275589)) (node (lf 16040452239) (lf 12617996332616565440534) (lf 3408153) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa6c387c4370de1 0x1c4e366868e8e23 0x1c5e23687158c02 0x72238cc5790b55) (w 0x16aa169c2d305b2 0x1b5c34d471b8a92 0x17ac33d83fc8d37 0x112438ec11d0bfa)) (q (w 0x1c8622483fc8e3f 0x1c8e2b684650805 0x1b52392c6e30cf5 0x1ca634687278dae) (w 0x1cb6236872b8b26 0x159425a472f89be 0x13f42d4455b8ab6 0x15642af85b28e63))) (q (q (w 0xfe439285fc8e67 0x1cde2a883f88e6b 0x1b4c39cc6e30dc1 0x115c2cb85ab0e77) (w 0x1564205473d8af2 0xc1c1f94405880a 0x1cfe2af840b81e6 0x14ac2c987270d75)) (q (w 0x1d0e06b824e8e83 0x1c823a2c5510536 0x1b5c325472181fe 0x1d26368866c8e8f) (w 0x1b843a5c6e30d15 0x18f6366863c8e9b 0x1c2c38685c10ded 0x1aa436086808e9f)))) (q (q (q (w 0x1aa626684988d03 0x1a4a3a5c74b0cf5 0x1d4632886938d2a 0x1d1c31d475388e2) (w 0x1d5e349846e8eab 0x169a3acc3250811 0x1d761fb875b8a92 0x19223afc5830b45)) (q (w 0x1b8c35c47618dc6 0x1d962b085a28ec7 0x19c22f3c5e70c15 0x7041ac86310d12) (w 0xe1c1c4875c8c17 0x7042f186328713 0x1d762a7848a8c67 0x18ea3b3c1d90391))) (q (q (w 0x1a5432047698dae 0x1db616d81c88ed7 0xba43b0c7610dc1 0x1a8e37186a28edf) (w 0x1b82318c6310381 0x1cc2370c5310ec6 0x18f436c47638ec2 0x1dce36686d88ee3)) (q (w 0x1dd612987710b2d 0x101a3bbc5790b2d 0x1d1c36a477987c2 0x19323bdc2e70e8f) (w 0x12723bec6230d9a 0x1a2c236477f860a 0xfdc2f5c67b0bd6 0xd643a486ae8cf7))))) (q (q (q (q (w 0x1b3433f47498a12 0xba23c0c6e70cff 0x1b3433147838596 0xcf43c2c68f0cc7) (w 0x1e262c185b28f0f 0x18bc3c5c6cb0bb1 0x78427b478d8002 0x7223c7c499093a)) (q (w 0x1b343114791857a 0x1e423cac6bd0f27 0x1e2c33747918566 0x11aa3c5c3590002) (w 0x1b542cb472b8e56 0x1ca42cb47978bca 0x12223cdc4730f33 0x111c1fb479d8a8e))) (q (q (w 0x1e7e278849887ef 0x17823d0c1790915 0x8fc06545e18bc6 0x1e8e12085688bc7) (w 0x1a0a3d2c7250da5 0x5e40d646838d2a 0x1ea639484728f4f 0x1eae236875105cd)) (q (w 0xb9a3d6c77b0b2d 0x11ca3aac24f0eaa 0x13bc1b047af8766 0x1ec62a1853d071a) (w 0x14ea3d9c79908d9 0x1c823dac54303be 0x1ed427c45eb8bd6 0x162c0e4453b8a76)))) (q (q (q (w 0x1ee63a385948f6f 0x1c7a3ddc29d05d6 0x1a54333471f81fe 0x17a430346678c4e) (w 0x1eea3dec11f0c0f 0x4723dfc21709ae 0xedc23847c181ee 0x176c2ec80008f87)) (q (w 0x176e38b811e8bb3 0xcea3e2c0590239 0xdac2c947c780be 0x188e389862286d7) (w 0x722314c5e90c51 0xecc19e419d833a 0x190a3e4c05f0e27 0x1e340e047cb8bd2))) (q (q (w 0x1e163c284728f1b 0x121a317c62f0381 0x19bc1ac47cd8a8e 0xaec15881c88cdf) (w 0x1f463a3859a8f9f 0x1a4435fc6c10d7d 0x1f5623985330fa7 0x1f5e1d987850e25)) (q (w 0x1f6631d86d70bfd 0x1b123edc2170f4d 0x17a632985330bd2 0x180c332c6c10cc9) (w 0x17c389811f0fbb 0x47c38a84728e27 0x1f862a585aa8fbf 0x174e2ea85d30001)))))) (q (q (q (q (q (w 0x180c2eac6c10c49 0x1f9607b83fc8fc7 0x18022f5c4490bd5 0x1f9e32686018d9a) (w 0x1fae17487e98232 0x4623f6c2410515 0x160c2da47ef819a 0x1fce02b811e8fe3)) (q (w 0x4723fac30d0939 0x17c17587f78fce 0x1fee02f811c8ff3 0x1ff60f28283057d) (w 0x6ba3ffc0d9023d 0x13405b480182f2 0x20162a585969007 0x18ec36a8807849e))) (q (q (w 0x1dac12745e58bca 0x1d2c238463b8c0a 0x1f7408e46d587fa 0x10f42bb87b28ed7) (w 0x202602f88008fbb 0x202e1f282430ad1 0x201a3dec7bd0d2d 0x11ca403c6dd0c82)) (q (w 0xaa43d9480d8ea2 0x204626b8592901f 0xa1e14482870ad1 0x472144c21505d5) (w 0x189631286c10c06 0x1fa417548138362 0x20561f083f28fd3 0x16aa40bc2a305d5)))) (q (q (q (w 0x122240cc4570596 0x2076128881b8a9e 0x195436686430d3a 0x47a321c6df0db2) (w 0x17c0d8881f8fc6 0x208e02f81b09043 0x20961fd854d094d 0x182a413c4fd0b4d)) (q (w 0x169a093c1270252 0x14740e446e18dc2 0x16543b9869c9053 0x43c1f484088ee7) (w 0x43c004482b8aea 0xab415b81c8905b 0x20be1cb8524855b 0x1af2418c47f0969))) (q (q (w 0x12a4353852d0d9a 0x20ce2a384a68d7b 0x1b8234ec6cd0d39 0x117423c46e18af2) (w 0x135c2ca48358782 0x1a7e360869e906f 0x1d9a360c4e50b45 0x3b41f9476783ea)) (q (w 0x12ec2ae85b49073 0xdec049483b8ad6 0x17862f08000907b 0x4ec09f8083024d) (w 0x20fe0ef849e8107 0x1db239ec2cb0e79 0x71c15f42dd85ba 0x21063b085ac8edb))))) (q (q (q (q (w 0x194a421c4fd0a59 0x11ec25546538caa 0x1e041fc44ab862a 0x1e062bc84571032) (w 0x1a9a422c7b70b69 0xc0c24c46a78d9a 0xabc0e446cd89ce 0x11fc25942b98572)) (q (w 0x184e32a8612908f 0x1eda424c5791031 0x212e2dd85b70a2e 0x1dbe42482cb0edd) (w 0x16ea426c55d093d 0x1ff22dcc5b90aaa 0x114c1c4459f8b3e 0x16ee2ef80008713))) (q (q (w 0x22ebc5d70001 0x17b401d40018bba 0x177631581c08077 0x75a0e0c62d0381) (w 0x191413f41d78c6a 0x177e335835884ff 0xd622f6c66d06b1 0x19cc1ac462b8ce2)) (q (w 0xe2e33a838a86b3 0x11f220ac6870829 0x1b1c2a9447d8d32 0x154e36485528c5b) (w 0xe2a307c6e30c1d 0x1b8c20a438b8dc6 0x75e36b81d6882b 0x18b213fc6d704fd)))) (q (q (q (w 0x1a54302462d8dae 0xee34a803a8c0b 0x17da306c6550c19 0x1b3c2ee45f78caa) (w 0x177e36785de8bbb 0x175a23ec6cf08f9 0x1b440e045d78da2 0x17b636885ec8383)) (q (w 0x186a30ac6cb0c29 0x1b2c32c461b8d96 0x1916365865e8c6b 0x17c2000c6b30001) (w 0x1a242fd45f18d12 0x16ee34485ba8bf7 0x1872315c6890c55 0x191c2f9461d8c8e))) (q (q (w 0x191e0bc881c8be7 0x93232ac1790919 0x1e3232cc1790eba 0x5dc32fc239046e) (w 0xd42335c253049e 0x19b61e984c9060a 0x19663b4869b0cb1 0x151c325869b0911)) (q (w 0x5e426b87bf05d6 0x42408380088ce3 0x1a7440d824c8ce7 0x165436f86d90f96) (w 0x12da33ac17909ae 0x1a260cf86878ae6 0x176234ac2f707e5 0xfe41fe83df062e))))))) (q (q (q (q (q (q (w 0x1154228862a8d33 0xa7415186ee8d67 0x143c262855a8d8f 0x1b263ca85328ab7) (w 0x86402c83b70366 0x18fc34f84888d97 0x5e433a824d0a8e 0xa7433846cf89ae)) (q (w 0x152c3674671842e 0x1f2437d46758cea 0xbaa367c311064a 0x1c9c2cd46d1851a) (w 0x1b8e3e882ea8daf 0x164a377c21709ae 0x1a6c39384890a8e 0x1e561d9833e8ebb))) (q (q (w 0x1e323c2c785067d 0x16da3c6c1970332 0x88c0e447bf8b06 0xec41ac42238456) (w 0x157c204422b874e 0x1ff606a811e8fa3 0x16ca40dc44308d9 0xbaa40ec4fb087a)) (q (w 0x181c362484f842e 0x214e031800890a3 0x1d34236485580d6 0x21662b687be90af) (w 0xe6c42dc46306c1 0x21662b687f110b2 0x6cc066817104b9 0x21763c98601023e)))) (q (q (q (w 0xd22000c0010bf1 0xdcc1b045f98646 0x1d7c1bb885890bf 0x218618f872290b3) (w 0x10cc431c42506c1 0x219e1f0886110cb 0x194c13387830ded 0x100c21e846c90d3)) (q (w 0x15d41f084810d9e 0x102408880088d9f 0xd8418f886b9056 0x1b3c2b485850e7e) (w 0x10cc43486690d2e 0x15d41f083b30df6 0x21a434b46698476 0x1c34334844f08e2))) (q (q (w 0x1a3c23946698dfe 0x1bec02f83b310ba 0x1bfc11d866910ce 0x21a606785ba8cd3) (w 0x1c1c23d84fd094d 0x14ca436c311064a 0xecc19f81b3090a 0x1cfc004486f80be)) (q (w 0x20ac20485690222 0x21b42ba823b0d9e 0x1bec1f088670e1a 0x1afc349870510de) (w 0x194435187930cc6 0xbac324864d0c9e 0xa3415a86ff0dee 0x1ac05c46698cd2))))) (q (q (q (q (w 0xb342d5408b8116 0x13c07e811c859b 0x85c13386f68d9f 0x66a334c6690e7f) (w 0x15f42cb486d88f6 0x1c3214bc29710df 0x1a542434871889e 0x1c1c004847b01ca)) (q (w 0xf842058325064e 0x113c2b6870c8d2b 0x1bfc1f0843d0806 0x334026811490e7) (w 0xd8418083f30692 0x100c204846301ee 0x21d6386856d10c2 0x21de213843506c1))) (q (q (w 0x1f5243cc3e110c2 0x65c35e487b8766 0x11ba35ec54709fe 0x1a6c349869510e6) (w 0x1bfc29986bb0d86 0xd2407288528d87 0x118c1b0830107e6 0x1af438383250806)) (q (w 0xedc11586eb0c66 0x21842b6840b0742 0x1bc415586c307c2 0x15e413d870d10f2) (w 0x1bfc2cd85930af6 0x444416427b89ae 0x1c1c2b8886a8557 0x14b41d0887509fa)))) (q (q (q (w 0x1a7435f86950a66 0x1b7c36c86db0c0e 0x21ec37d840b04f6 0x1c1426b86ff07c2) (w 0x9ee39f86690e16 0x16a60f581ed0b51 0x1e2a2e0c5c10ebd 0x8ec12e466981fa)) (q (w 0x87c2ee86368d2b 0xee42ef8676843f 0x15c419284028bbf 0x196e2f0865a8c6f) (w 0x1e2235ec01705fa 0x5c08f46c38b7e 0x20b60e7859a8e7f 0x372429c29310dd))) (q (q (w 0x21b424540018002 0x5c434a486b835e 0x1cfe02a873e90db 0x150a439c36505f9) (w 0x11ec24348758a1e 0xd5c1aa83b890f7 0xb142c085aa86ab 0x21f628785b886af)) (q (w 0xb0c173827902ad 0x55e36785d90c5e 0x169a13cc05f0679 0x21fe22584710706) (w 0x73e27081cf0b29 0xcf23e6c7cd0b29 0x2f400048818746 0xa4c16182e69107)))))) (q (q (q (q (q (w 0x13843ce81ce910b 0x1e760e8882c839f 0x20b60bd80550365 0x220a443c3e10eb1) (w 0x6c408e811f006a 0x47c3f181b29113 0x6cc066886c8fc7 0x20b4444486d823e)) (q (w 0x181c314886c9117 0x1ac6358850890db 0x19e2446c2c705d1 0xda404483b90be6) (w 0xfcc1b9843a8773 0x223e276875e8cf3 0x1ab42714891857a 0x1adc28446ad8c56))) (q (q (w 0x224e38a811c8a13 0x18c244ac5170f21 0x12d244bc205041a 0x222a44cc513034a) (w 0xbac32686010f26 0x192439c85aa9117 0x1cfc05e80dc9137 0x17c3c2811d023e)) (q (w 0x91409a88790df6 0x225c2fd86970c0e 0x11cc346872710a6 0x15ec226860a913b) (w 0xa8c2cd859709be 0x1c9c429889d0de2 0x81438684730d1a 0x1d1c442489d841a)))) (q (q (q (w 0x227e221860b10a6 0x1bfc43c86fb0756 0xe0410682050e1a 0xb9c0a7813c9143) (w 0x166c36f86530c1a 0x227c15184df06d2 0x22741c088a10de2 0x53e37f8205041a)) (q (w 0x21e437f489f8e0a 0x194c17582a30de2 0x17c44448a18d2e 0xa8c45088898df6) (w 0x181c31482eb105a 0x91423986970ca6 0x1de420582aa9147 0x1bfc2ba86fb07c2))) (q (q (w 0x193444648a5887a 0xa4c150885d0c16 0x4d422182451116 0x1c3445183810476) (w 0xbac42e864c9117 0xeac44586f10546 0x227c45188a500be 0x2176386823b0e0a)) (q (w 0x1c3437f889d1145 0x15ec05e86689117 0x165c08e811f105a 0x193439386010f26) (w 0xbac02f83ab0c96 0x222c1c0814f114a 0x53e382885d051a 0x1bec132805f0f81))))) (q (q (q (q (w 0xf4429f84c3095e 0x143c2de846306c2 0xdf41f085690902 0xb0426a84df0c16) (w 0xb9c2cd85770af6 0x1c3411d85750f66 0x80c34b86070ca6 0x214c10282150dd6)) (q (w 0x1c14236868d0e4e 0x1cfc43544af841a 0x2f436780dd02f6 0x1bec02f811d023e) (w 0x12bc15186f110f2 0x225c0e085fb0c32 0x1bfc1228205041a 0x181c386827b0e12))) (q (q (w 0x214c34d86970c52 0x53c236868d0e4e 0x228423640dd8e0a 0xbac41682a31112) (w 0x194c303862901ba 0x1c340a7846d0d2e 0x1c6206ec705048a 0x194c39c878305c2)) (q (w 0x11b43d986970d16 0x3740a7c579089e 0xaac20340dd8dee 0x444204417b8aea) (w 0x217a0e0c575064e 0x20ac1f9841f063e 0x2408780e50196 0x102c11d817b0382)))) (q (q (q (w 0xc041a442e187c2 0x118c01f83610792 0x15b443084030812 0x16da20fc32707c2) (w 0x160c2df889105ba 0x194c368886c895f 0x18661f0840c8bf7 0x21c2334c78708e5)) (q (w 0x9ec384843d095e 0x1bfc2ba80dd0e16 0x1fc444a8858895f 0x1c2c2df889105ba) (w 0x226c17346cf8aea 0x27a39fc2910da3 0x175c0ab85f5070e 0x1e1433482fb006e))) (q (q (w 0x47c05e86130ca6 0x11b434b8607023a 0xd5c305409f80be 0xb9c09b841482af) (w 0x1ce432982cb0e36 0x15fc02f8607023e 0xe8c1d581570e1e 0x854102820d013e)) (q (w 0x1a5c34585fb0e72 0x12bc367870d08da 0x1bdc13d87090dfe 0x17c38280dd0e16) (w 0x1934173409f8df6 0x1f9c08f40dd8c02 0x55e39c85ac826f 0x1bfa13dc84105d1)))))))) (q (q (q (q (q (q (q (w 0x212a04fc09f05c2 0x27a170c5c505a6 0x199419f409f84ce 0xb4c42242fb8c06) (w 0xd5e2e2822d044a 0x18da1c3c5d50365 0xf241b0441587c2 0xdcc18744af877a)) (q (w 0x1dec3bb45f587e6 0x184e2c385a28bf7 0x1eca31bc8570e31 0x1dee22786cf8af2) (w 0x1eb23c3c55d0969 0x1ee417347ad8546 0x112c220862a8f73 0x112c220866e8f83))) (q (q (w 0x21063be82e2905b 0x11b20abc1570d15 0x135c29948458ea2 0x8b411281c890af) (w 0x217638a847090b3 0xd82395c5790e55 0xa8c377485f863e 0x21ae3e9846e8ddf)) (q (w 0xf84205486d8a66 0xa8426e86e290e3 0x222e07283f29113 0xba2446c1fd0a45) (w 0x163a3b1c5790ec6 0xfa400448918832 0x11b43a685a6912b 0x226e2bc85a68e9b)))) (q (q (q (w 0x16d229dc5150a75 0xb2c13d489d8a2e 0xfc412e489f889e 0xbe426f84869143) (w 0xc7601c831c890f 0x2d2285c6af0a15 0x11c2357c0b70036 0x118c20148a3889a)) (q (w 0x229e14e8594914b 0x11c1ca84010661 0x2dc00d80928803 0x15e43a0401b816a) (w 0x51c04948a989fa 0x2dc0ee802306f2 0xe5419a40238162 0x1fc62b787f09157))) (q (q (w 0xd5e2b5850f06ad 0x1512456c0430665 0x1ca423748af89ce 0x11b43a583f88e53) (w 0x203e2bc880e9163 0xedc29948b3889e 0x22de0328008916b 0x22e610d83b70fa9)) (q (w 0xb2c22784fd0b59 0x14c43e984728b5b 0x1ecc2a488b09177 0x1ea63d4859a917b) (w 0x22fe274818b0935 0x126a460c44908e1 0xc541fe48c388fe 0x3ec08085e0918b))))) (q (q (q (q (w 0x19bc1ac8699118f 0xc4c1c4838a9193 0xe2639c87250a02 0xe2e1fe8681094d) (w 0x140639286a31049 0x1512330c6610679 0x11ec244468187a6 0x10fc1ee88b0904b)) (q (w 0x1e763ce82ea9197 0xf4c23c48cd8542 0x234623f8568919f 0x16e2469c0d70231) (w 0x143c2d948d58a2e 0x11842dc48d78ad6 0x102246dc51511b3 0x7840c848dd8ae2))) (q (q (w 0x238628d84ba91bf 0xfca3acc5710eb1 0xe5420448e3860a 0x18840d948e5880e) (w 0xdce1b983f291cf 0x129a474c21505d1 0x199419d48eb89f6 0x154e341855291db)) (q (w 0x101a341c3e10805 0x16da477c403008e 0x48a446c5b3111a 0xca41a648f185e6) (w 0x184e272861291e7 0x13da47ac1f50a81 0xf9447148f783ce 0xe3c1c885b891f3)))) (q (q (q (w 0x23f60b3847891f7 0x23ba47fc1e509ed 0x24405c490187ce 0x132418283468123) (w 0x134a481c31f077a 0xc841a744d38356 0x1941c78348920b 0x11b2483c10b080a)) (q (w 0xccc20149098892 0x243616082649217 0x1de2487c3e7080d 0x1262488c575021a) (w 0x237c24c49138ac6 0x23e246fc563093a 0x15d4132491581c2 0x186e30d819a922f))) (q (q (w 0x4ae1f5812b0195 0xd221f5c29d05cd 0xf0429d491980d6 0x225229dc5c306b6) (w 0x15c42028407065e 0xe5c0218334912b 0x12ca48dc34706a2 0x15c4443491d8ad6)) (q (w 0x1e8e2b987a2910f 0x12e6287856b0971 0x178a3a6c5790e99 0xd8248fc3e501ca) (w 0x1fc21ddc3bb078e 0x197c12743c785ba 0x15b41f388a48cbf 0x15e415485968fe3)))))) (q (q (q (q (q (w 0x13d627a849e914b 0xe7e0ff839f0a45 0x462291c2a30f65 0xc5438f40dd81ba) (w 0x20c2491c05f1243 0x1d6c1fc4831834a 0x249602c811e8eb7 0x209a493c3e111c5)) (q (w 0xcc2494c579088e 0x1a2634484b5072e 0xfda495c2cb05cd 0xfde43f837f0a92) (w 0x165a418c5731061 0xf6423c487f8dbe 0xdec47b43d982ca 0x73e0e681ce91ef))) (q (q (w 0xe22444c2131111 0xc03e438988a6 0xe941c4407b80f6 0x1bcc03986ea80fb) (w 0x1bcc03380088713 0x1e8623d87a0925b 0xbf2434c0d510d1 0xfea497c66f0c6a)) (q (w 0x24c618a83df01f6 0xa60148495061d 0xc3e1d984d70f51 0x125623d8315094d) (w 0x160c499c56f0ad1 0x24de07d83f8926b 0x135c3d7875d0d19 0x24ee18a83fa9273)))) (q (q (q (w 0xf9e2b683e70819 0xff249ec1ef0a19 0x20a425d474b8e96 0x7bc29848298ad6) (w 0x1a6c323493f83d2 0x246618389189283 0x250e07f845107f1 0x224a2c0ff0239)) (q (w 0x119a06fc0df01ce 0x39e2048395082e 0x2f605e80bf02a9 0x2fe22782cb0f55) (w 0x5560f081d90a7d 0x18603085d30bdd 0xbd2233c3b30a61 0x43c20345ef82be))) (q (q (w 0x9424a3c3e90aea 0x10fc337494982f2 0xb742de494b888a 0x253e0218330929b) (w 0x1cc24a8c4bd0969 0x137430549538af2 0x255e2b585b492ab 0x12ec13283110fc9)) (q (w 0x135c29647e58ae6 0x256e1ef862c92b3 0x1e324aec30d093d 0x182a4afc2370472) (w 0x3fc38e49618542 0x259602f81b292c7 0xbaa35bc6330d6d 0x1c9449d49678496))))) (q (q (q (q (w 0xecc223846a92d3 0x25b642282ea92d7 0x6ca4b7c1790499 0x1eba4b8c2eb0efa) (w 0x11419947bd8f7a 0x25d611b824c92e7 0x25de22585050b4d 0x225a355c5dd0d55)) (q (w 0x225c17549798b76 0x5d410681b292f7 0x25fe1d5847292fb 0x15c02885d70c71) (w 0x17c19f421d843a 0x15f414a85948baf 0x26062bc88268c73 0x260e16482c50c61))) (q (q (w 0x6ca398c8330e61 0xe40d7498580b2 0x5e414d8252930f 0xa640be82529313) (w 0x263626183469317 0x12da4c7c61b0c5d 0x540d94991834e 0x81c3174015801e)) (q (w 0xb362c082cc840f 0x14ba4c9c4f3093d 0x14be10481b103de 0x12f4287847f1239) (w 0x265e2b78264932b 0x266610882090c5d 0x81a4cdc2dd132d 0x13242504207841e)))) (q (q (q (w 0xa544ba420f89ca 0xb0c163862e92eb 0xd6430e819a933b 0x261a0cdc313062a) (w 0xbc0d740338066 0xce01983fb006a 0xd60b982a504a5 0x2542152c50f12ad)) (q (w 0x18762b5847f0a1e 0x25462b782d70b6d 0x261e23f84bd0931 0x6b20c1c1d30305) (w 0x85c29941d3832e 0x268614e859a933f 0x18c24d1c54b0499 0x165a4d2c28f0532))) (q (q (w 0xc5c1fd49a39346 0x122e23d848a87f7 0x722246c4d70919 0x234a4d3c2210452) (w 0x4141fd49a981fe 0xe541cb85b287f7 0x133c2a149ab866a 0xb440e449ad87a6)) (q (w 0x26c627f8530935f 0x8c4267891b1359 0xb5616a89ae9237 0x14c2281c5030a59) (w 0x3fc3c049ad8fa6 0x116c21883608f03 0x14642a049af88c2 0x1f418986608a33))))))) (q (q (q (q (q (q (w 0x140e2d485028cc3 0x22c22d4c4db12a9 0x181c4a249558892 0x6ec0dc80b69367) (w 0x6ee17d811c8373 0xbee27383030941 0x26d622d846106c1 0xcd24dbc32306c1)) (q (w 0x26e61a68351071a 0xe2e22983190715 0xbaa229c5570939 0x4623a8c4730ea2) (w 0x1aac27149bb8fb2 0x1aae1db847289c7 0x15124dec5d91339 0x4dc17349bf8792))) (q (q (w 0xc6c18c878a826f 0x1e2e10982ea8633 0x22d24e0c39106c1 0x3fc08c48b58436) (w 0x21ae435852a9387 0x160c2da839b0f7d 0x119e35f84668f7f 0x46a4e2c0350cd5)) (q (w 0x63c24e49c78fb2 0x147425a43098612 0x4fc04280829393 0x2160bc87048107) (w 0x21624e5c7d904a5 0x6744e446138c26 0x1e7a0cec56b0392 0x130c37d479f8606)))) (q (q (q (w 0x230e25e88c29393 0x2e405881f70469 0x188433e803283ef 0x8d6027811c8067) (w 0x1e524e6c20b1349 0x5600780150cce 0x2672333c51d1061 0xbaa30dc2c70c36)) (q (w 0x5cc12647538ea6 0xf9e23183e6939f 0x226217dc4c905f5 0xf744a148998ae6) (w 0x25362b7894c9287 0x66a330c3a50cc1 0x3fc4aa419b862e 0x1d7e1bb875e92ab))) (q (q (w 0x94235bc6b70a19 0x82c31949d182ee 0x17fc4e149d38426 0x275e216870093ab) (w 0x94239ac7350231 0x26ee11c80fb1376 0x1cd61ef80fb0e69 0x262c129817f0cbd)) (q (w 0x25063b4894082ff 0x1ef24c5c42f0de1 0x26b423847bd80be 0x276638a8118935b) (w 0x1bb422487171385 0x178411549db93ae 0xfde1fb847093bb 0xba2238c1a50391))))) (q (q (q (q (w 0x260c4e6c2e7139a 0x11fc25f877e93bf 0x13c4185849e93c3 0x181c34b890889e3) (w 0x7d40e449e38232 0x67c2b9868883eb 0x279610989828d13 0x1fd24f3c1df0379)) (q (w 0x2ba0c4c47f0312 0xa7c31841438286 0x279417549e98522 0x6fc4d249e585ce) (w 0x93a0dfc9df13ca 0x73417549df846e 0xd820e6c29904a6 0x35c38749e58616))) (q (q (w 0xe1435849db93b6 0xe161fe875b0d32 0x1ac602883170e39 0x1a5a4f5c42d0b9d) (w 0x8d2055c0ab0bee 0x40435842358202 0xfe40f8871a8d63 0x1bd21c2c3850eb6)) (q (w 0x259c0d9471b93b6 0x1c9439c838492cf 0x27b617b87c6870b 0xbac17382c5112d) (w 0x27c6109899c93df 0x259a4f9c51b13c9 0x4724b3c6530c52 0x8405849f590ba)))) (q (q (q (w 0x41434c4021804a 0x1c6c37640258bb2 0x5600b80148e37 0x1d4e1d982170ea5) (w 0x19aa284c6330a11 0x244c47149f7805a 0x244e27283050992 0x27e612982390d79)) (q (w 0x21ea009c0130301 0x18ec08c49fb85ee 0x1c9439b824e8c77 0x27f62ff85fd0ed2) (w 0x4624ffc0d711a6 0x4bc14549fd93fa 0xa2e450849e825f 0x2286375805b0df5))) (q (q (w 0x1502500c3e30ad1 0x13b61c784ed03b6 0x35c46987d91291 0x1f6439287368fb3) (w 0x1f664d480ff0bfa 0x47a10fc1e9043d 0x234e14d80d71396 0x14623b5c76b0679)) (q (w 0xabe15782b910b2 0x15bc1e384ed0f11 0x116c46b43c78a2a 0x146602f894489db) (w 0x30407a49cb8df6 0x28160bc88d29407 0x239e10c805911cd 0x225a503c45712c5)))))) (q (q (q (q (q (w 0x8141744a098c56 0x283626a88249417 0x6a505c2c91415 0x72200dc0b503c6) (w 0x1c41a84227844e 0x2846191834c941f 0x9634c81030049 0x5e44b789f90cb1)) (q (w 0x1a6602a88c68cb3 0x1ffa3fec0550ff9 0x1c941fb49f980aa 0x1af44a443f78e72) (w 0xa7c10682ea9427 0x285e25f8350942b 0xd4250cc563093d 0x1d61828075099a))) (q (q (w 0x12ac2f681ef0a15 0xefc4824495892a 0x36406885e08957 0x1334182834a8a17) (w 0x286e266877e920b 0x27b23e3c3150f8d 0x21a44f449ed862a 0xd44021834693d3)) (q (w 0x40418d83fc943b 0x24de1ef8936943f 0x1fb24c2c2191309 0x1fcc2dd42d185a2) (w 0x63c4ae47ed90d2 0x25762e486f68fe7 0x2fa510c26f0ded 0xf7433d4a238536)))) (q (q (q (w 0x267c24281b28cf7 0x17541d982170f2a 0x2432242c6bf0cca 0x1ec40e447958326) (w 0x16242c588990966 0x143c1ab89570aba 0x1de2259c2d70b8a 0x144442347b188be)) (q (w 0x24363d28594908f 0x192c36bc4d70dad 0x267e1b6808892af 0x2542512c04904c9) (w 0xc7c201445b88b6 0x20040f481b2944f 0x289a0f4c17900be 0x11c425d4a2788ba))) (q (q (w 0x15543e8447188fe 0x1f4602f88928aab 0x28a618284cd0941 0x21940d089e709ed) (w 0xc2c24b8331129e 0x15a42ad832f060a 0x6844f283e30b12 0x68623f84c10ad6)) (q (w 0x126c0c282410339 0x16242b484c10342 0x27941f1856b08fe 0x31c2318894833b) (w 0x15a40ce80090662 0x11fc4f283e30b12 0xc142b584c10312 0x146c195891c8313))))) (q (q (q (q (w 0x4740078118833b 0x8341508970801f 0x2654024861c8343 0x125e15389ce8483) (w 0x32a2adc56706e5 0xfa61f48243021e 0x1eaa30ec29d017d 0x21040d9491d8892)) (q (w 0x16a2420c21500ba 0xff22d4c57d0af6 0x20763928501103a 0x121c49d84110929) (w 0xe0434d87250d46 0x4743b585ff0bfa 0x104618a847b0e3a 0x1da439287451275))) (q (q (w 0x35c08c85ff0bfa 0x160c2df86c0892b 0x1d163b888a48d83 0x1eba3b8c38d0665) (w 0x19d2242c4850d22 0x13f444f493b8552 0x12a418e84a6913f 0x129e10b87e2863b)) (q (w 0x24d23f1c21b05d5 0x8ec49949358476 0x7660ec883e9267 0xcac2b4842106c1) (w 0x12f447f483f88fe 0x63c3f98695093a 0x127a4a7c47f061a 0xa1a2cfc2570b3e)))) (q (q (q (w 0x21924b8c91f07ca 0x161c0e484710a3e 0x146c4f549cf8ae6 0x12f424988650b46) (w 0x240d384bb096e 0x63c23f89cf1016 0x124e2b982570316 0x17c3018217070d)) (q (w 0x12f437d89cb0e12 0x16245004387897e 0x17c503870d139f 0xd8418886ff0df6) (w 0x127424d837513c2 0x11fc37982750476 0x62424e43758226 0x6f4101876f0e1a))) (q (q (w 0x1a240cf8043065a 0x44c23f871b0e16 0x278413486ff0dee 0x17c47686028087) (w 0x127437d89cb05ee 0x10c37983750642 0x10e18886ff08fe 0x6449e81830a59)) (q (w 0x208c19d86170d6a 0x175433286bf0d66 0xeb438e8a07074a 0x17c3b58603042e) (w 0x272c3848387048a 0x12f437982750df6 0x1bdc02184c1097e 0x3fc08984a30906))))))))) (q (q (q (q (q (q (q (q (w 0xd2a021c3110dfe 0xc1425f878f0796 0x17c02c86fb0dd6 0x11fc376811d009a) (w 0x85c175864d0c02 0x7c1a541838e12 0x12640f083710322 0x3ac1f941898f1e)) (q (w 0x166c3a3884e84eb 0xfca296c2a306eb 0x25ba014c3730052 0xdce3b48727100a) (w 0x1a263b487271345 0x27d2359c6250365 0xcac423474780be 0x23b618288de900b))) (q (q (w 0x57c05c8393015d 0x25be344868c927b 0x139c24c49a38f5e 0x23b647688e293cf) (w 0x20361da880d0511 0x1b6c126854b106d 0x2094350869f0f96 0x1b7c4d046a189ae)) (q (w 0xe544f2483789ae 0xf8444a8409082e 0x189440048958ae2 0x11fc343462580be) (w 0x35c154825293d7 0x4ce20d813293eb 0x225a20dc3e51115 0xd9417f486990d2)))) (q (q (q (w 0x116622c890e9117 0x2213ac30704e9 0xcd2487c0270186 0x2806001806d142e) (w 0xdd243ac5c310e9 0x13bc4df43758d8e 0xd6c1af843a8d8f 0x1b3e22386ce937f)) (q (w 0xa8c2fdc2cb0bf5 0x28ae10a876e942f 0x17b4416857f104d 0x3d22bfc65d0c8a) (w 0x280c2fa45ed8006 0x19163cc846a8beb 0x19763e283b710b9 0x11e23ccc2ad05e9))) (q (q (w 0x15fc18e482791f6 0x14ca18ec6a30e72 0xc441f342118422 0x15fe1e488ae87cf) (w 0xae611282b90c25 0x30c203841d0ad1 0x31c2b444078182 0x101c1f98419112a)) (q (w 0x31e23f857107c2 0x261a203c5711009 0x184e4f2841d89ce 0x31a402c9d908e5) (w 0x24041994005800a 0x1442ec40c78fe2 0x904198482d80ae 0x1ccc3914241932a))))) (q (q (q (q (w 0x1a8c39c87308e47 0x172415c46a389fa 0x1b603688b68573 0x17ba361c56d0d85) (w 0x119436145ef8466 0x12f420346c38a2a 0xb862b682e0880f 0x2412398c32f11b9)) (q (w 0x182a42ec0670646 0x15f430548958886 0x2376227846c915f 0x17b247dc605023d) (w 0x162444645ed800e 0x21f62e2887c9203 0xba417582c712c1 0xe8c4514905910a))) (q (q (w 0x1a6c39387cc9147 0x135c29586bb0f9b 0x261e0fe852492c3 0x276618382ab110d) (w 0x150c2d9858b134d 0xfde22383f6934f 0x76e14081db03e9 0x239420483451159)) (q (w 0x3e407e89bc83eb 0x3e407e85d88503 0xb1c16185dc915b 0x15cc1948990945b) (w 0x98e13185e2945f 0x20c40fec1fd04c9 0xcc22f1c573034a 0x20bc08783610d9a)))) (q (q (q (w 0x1a1c25a8265072e 0x1edc142858d000e 0x11fc11d83e50ad2 0x1b360e281c70ae6) (w 0xa1c36680e504c5 0x98e23f857307ca 0x794143c0e504b9 0x6940e4818b0936)) (q (w 0x1b36131823b08fe 0x16c424d84e9130d 0x9942b481c904b6 0x8ec06080c50bc6) (w 0x12d4343839704c6 0x3162b9847f0d9a 0x62c24d81e504b9 0x1e7c2c283609063))) (q (q (w 0x32419885691122 0x72433385e3021e 0x12d41cb80c51062 0x1c13186cd0d0e) (w 0x1e11d847f0ae6 0xf8c4f289e706c1 0x11c13282850ad2 0x72411d84b10662)) (q (w 0x15cc23f8899117e 0x63c00440c58a22 0x1fd400440c9834e 0x3260d380c904c7) (w 0x11fc00380c5096e 0x63c13140c58ae6 0x32425a42638012 0x3262b9800708fe)))))) (q (q (q (q (q (w 0x62c41883ef0939 0x20bc2d882dd0ad2 0x1a1c02385e304ca 0x8ec23f8263034e) (w 0xa160648573000e 0x31451783090011 0x1c23f80c9050a 0x11fc0038262818b)) (q (w 0x15cc1978990800f 0x1e23f80c5000e 0x1bda062c7f7109d 0x1bfc37686f3070e) (w 0x10c37640c98982 0x7de04981f68087 0x99c142c1710191 0x99c021800704d6))) (q (q (w 0xd82198c57304d6 0xe1e3f9841906ee 0x20fc21084350261 0x24087891f12e2) (w 0xcac1f08569070e 0x11fc2b98331065e 0xcbe415810f8476 0x9742ce837711fd)) (q (w 0x261a198c18f0fe6 0x12ec48b839b0b5e 0x15cc08881a7081a 0xcc60798330870f) (w 0xe1c198832f0011 0x11fc2b983e10ad2 0x43c00384bd0476 0x62c15e825c865f)))) (q (q (q (w 0x11c40d281fc857b 0x43c11d85730392 0x97415d813083fb 0x25c421081fd0316) (w 0x202c072823b123e 0x272a098c47f0ae6 0x1c2437b884f0fce 0x99c37686ff0de6)) (q (w 0x13041978131020e 0x7f600384bf097a 0xa34142c28504b9 0x41c197823b03fa) (w 0x39413380070262 0x163c1af8524820f 0x4c42c489f28263 0x1fcc00481a70976))) (q (q (w 0x97415d81e50b3e 0x15cc0e181c50316 0x1c25e823b08fe 0xd82098c107021e) (w 0x11c40e484f10a3e 0x16142c382bd0926 0x43c11d847f0ae6 0x14743b7870c83fb)) (q (w 0x43c2b984710392 0x1c2410b832f0dfe 0x1c2c26086f3097a 0xa0c1424331800e) (w 0x1bdc0fe81310662 0x15a4197800704d6 0x4c62b9847f0476 0x7f615f843511fd))))) (q (q (q (q (w 0x127c0fe84f106c1 0xa141f189e504ae 0x11c40e4851f04d6 0x12f411d847f0ae6) (w 0x4c4197810f000e 0x13c414681828263 0x32407f817104ba 0x1bfc37686f30dee)) (q (w 0x130425e823b08fe 0x326197810f000e 0x3220c1c18b09e9 0x4ba064c26704d6) (w 0x14942c582dd04b2 0x1c2a097c23b038e 0x1bb437b870d0f02 0x163c2b483db0dfe))) (q (q (w 0x20a4133825b09e2 0x240d384bb025e 0x32407980ed01e2 0x1c25e823b0ae6) (w 0xd6c083832f021e 0x11fc185818306ba 0xb2c22b827a8193 0x1bcc384870d042e)) (q (w 0x13ec26084bd0dfe 0xcbc087847f0976 0x1bdc2b981a7000e 0x273c1b0400784ce) (w 0x69c25d80070a36 0x11fc11d80c9021e 0xacc09840078ae6 0x253c133825d09e6)))) (q (q (q (w 0x24079818f0fe6 0x8ec23f80c9000e 0x27c41734007820e 0x264a064c82d05d6) (w 0x279424c40ed8316 0x43e344864a820f 0x69c2b9832d11c1 0xfcc21385ec825f)) (q (w 0x3ac004413187c6 0x85440b40e181c2 0xc041e483508307 0x7ac1b3860a834f) (w 0x214c17582e70b36 0x8d42ec41c7919a 0x15b43d841eb8ffa 0x151c47585bc83fb))) (q (q (w 0x7442ca42598aee 0x226a0e8c2a105ca 0xd820f8c71903e2 0xa0e211827b8856) (w 0x223a0eac1d5133d 0x162422d42858b7e 0xc2e25e88468567 0xf1a196c4c90afd)) (q (w 0x15bc259432f8b7e 0xd7623287228663 0xaba1b3c5050715 0x3444dd42af8b92) (w 0xe2e151891c870f 0xb421cdc7690cb1 0x4b62c682ad025a 0x13b2168c3030839))))))) (q (q (q (q (q (q (w 0x4aa1e3c5c30b12 0xb74425412b8486 0x7cc25a43db8ade 0x7ce2b5855d0f6e) (w 0x165a0e1c1c30ed9 0x15e440843ef8af6 0x10861548742883b 0x116e2b6845f11dd)) (q (w 0xcea238c7d10f5d 0xcee32d833d1116 0x17f4303869707ed 0xfde2618334867b) (w 0x11fc4f083050311 0x124e02f85da8313 0x127608c8699023d 0x83415084e10dc5))) (q (q (w 0x10fc11584728963 0xdec27c44b388da 0x111c0f8437b83ce 0x86e10d8816896f) (w 0x12a225dc0ff0189 0x2202254c4ff032e 0x8bc11344ed8626 0x32e09280ca844f)) (q (w 0x2052092c6231309 0x7c3bf44f1803a 0x1d42279c56311be 0x1d2c48444f58546) (w 0x19ea27fc44909f3 0x171c1594505887e 0x7243db87a28567 0x12641bb878e8a23)))) (q (q (q (w 0x147e2c185d08a3b 0xc6227fc31109fd 0x1c8407f8937001e 0x3fc1fe45258892) (w 0x84626e82108a8f 0x20f20c4c4bf0311 0xd7c480456983ce 0x16161cc89728aff)) (q (w 0x246a157c2af0b45 0xad437a458787a6 0x126024834c856b 0x1d1a00bc017125d) (w 0x119442d458d8892 0x163e4ec834c88cb 0x15fa2cac10b0e61 0x5e44fa459d88c6))) (q (q (w 0x16be3a289f48b3f 0x1bd22d8c323068d 0x99c37a426984d2 0x176e11c895a84cf) (w 0x1a02116c22d0d8d 0x4cc0a445e38992 0x2841004133856e 0x110c1ac40a18346)) (q (w 0x282c4d289ee8293 0x8064b7846c8347 0xc3a221c54b114d 0x1f040df430f853a) (w 0x8643648984837f 0x19660bc875c8c47 0xcae28d832b06b9 0xd762bd843f0e59))))) (q (q (q (q (w 0x93a319c2a10c65 0x1a4c25944438886 0x1784259465b8bc2 0x1274259467b846a) (w 0x27e04f86f48967 0x163201cc0390c35 0x25fc3e0458d81fe 0x1814403461b88da)) (q (w 0x8fc1434687822a 0x9ce13986f4847f 0x181439386510f39 0x1912143c2a10bfe) (w 0x146c46c42a18af6 0x1a66223872a8c8b 0x24a364c217102d 0x2c605b80b103ba))) (q (q (w 0x11b2078c0f10de9 0x105c1b0415782ae 0x19541b2853283bb 0x474068882c86cb) (w 0x249438a86aa8d9b 0x1c564a088e68dc7 0x1082391c82d0239 0x1eea395c0d7138e)) (q (w 0x1d844a9472d8af2 0xc72398c2cb1256 0x20443a086d30762 0x15e423d84fd09ae) (w 0x1aba18ec57912ee 0x1cec20e46af844e 0x8cc048431d863a 0x157c1f9409182be)))) (q (q (q (w 0x15c06c811a8e77 0x1d0e18f89068e83 0x176a1f7c3ef038d 0x23d42da45db8afa) (w 0x20b43ff47458a2e 0x252c00685d88e97 0x11b409f810101f6 0x1a342f38119023e)) (q (w 0x35c2f288070bfe 0xec426d87a8801b 0xd7c23180c681f7 0x1d462bd87b2818f) (w 0xa6c3d6854b0ea9 0xdac1d6833e8eab 0xdae12d81bc867f 0x194c173814b0231))) (q (q (w 0xa8c306813b0c0e 0xaee15d86f48ec3 0x3d212ec25d0de9 0x39437a40f5848a) (w 0x3ce07986f481cb 0x1bd212dc25b0de9 0x8ec37a426b84d6 0x95612a86f48477)) (q (w 0x1bd211ec23d0de9 0x61c37a42b18562 0x62e0c586f4830f 0x6420c7c18f0de9) (w 0x95c37a4191848a 0x1db63e786f484af 0x1bd23b7c8390de9 0x1a5437a47818f22)))))) (q (q (q (q (q (w 0x102e20586f48d2b 0x1bd23c8c24511bd 0xc2437a479d90e2 0xa2e14586f48613) (w 0x1c6a3d1c7f30de9 0x914501471b848a 0x1ec649986f48f5b 0x17d220dc41b0de9)) (q (w 0x9141ba45f5848a 0x1ede49a86f486eb 0x1bd2003c0070de9 0xaf437a426384c6) (w 0x4c61228130857b 0x1bd22f6c2450bd9 0x9140c440ed81da 0x13ce12284f28313))) (q (q (w 0x23b211fc23f0de9 0xdac37a4245848a 0x1bd60b9825286d7 0x1f0635681e90c15) (w 0x209a3e7c0d913a1 0x1f4623082d70b8e 0x12ae03984c70955 0x15ac2de851f0b71)) (q (w 0x1f9e216870a8a3f 0x1fce03189190011 0xd243f982ed02d5 0x11e42d985b7072e) (w 0xeec2af855906c2 0x10bc4da842311f2 0xbb6215830511c6 0x1e8c02681f70dd5)))) (q (q (q (w 0x1a240d989850316 0x193424f879302e2 0x85c42784d50c96 0x171c37b852d0546) (w 0x133437982ed08ee 0xeec38486f10f1e 0xc14471842f0ac6 0x1f9c2c886ed0846)) (q (w 0x6e426841f78856 0x2464010832106a2 0x213c37940218162 0x1c1c4fd83488373) (w 0x1c1401084ab0732 0x8410d86ea8043 0x1b64329869d0372 0x10ac141859b0dbe))) (q (q (w 0xa8c384870509ae 0x86a010c6f70de2 0x1bc415186d70c96 0xa0a176c6eb0dee) (w 0x1b5c32581b90956 0x12ae37b82a30e0a 0x21ec34f86db0b35 0xfca36bc2a309ae)) (q (w 0xd2423b83970e66 0x1c1c14186d705ee 0x1c2401082ed0956 0x7dc382842b136a) (w 0x863f386f70de2 0x1c1403989570371 0x1bc4151870505da 0xf5417640738dee))))) (q (q (q (q (w 0x7dc38280730042 0x8621787e70e12 0x1b6c2cc82a904cd 0x15dc383887b0d3e) (w 0xbdc16b89510c8a 0x1c1414186f109ae 0x171c21589b5085e 0x1cc39d895080e7)) (q (w 0x10ac4da85c70e12 0x860fb87e70042 0x1ce42785e50c95 0x9720dcc1790e29) (w 0x1dda0fbc23d0562 0x1c64372823d8e4e 0xd1c19482628563 0xbb620d847f097e))) (q (q (w 0xac1f988f71431 0x106c004818f01e6 0xfce2b686188653 0xd82149c2930c65) (w 0x229223bc41706de 0xc7c23b44ab8e52 0xf844304619869a 0x1b5e06787348c67)) (q (w 0x1c5636b871703d5 0x110a291c5490a45 0x166a221c7690e4e 0xa6c21087cb0dbe) (w 0x1cc438644218a96 0x1bdc383829d0e12 0x15d451347198e16 0x10ac21183e106c2)))) (q (q (q (w 0x162423185b28e53 0x71409944638ada 0x139c26484988267 0x8f432541c58606) (w 0xc0e14e8596847b 0xc0c36e86930c35 0xa742bc823d0346 0x13340c384a08347)) (q (w 0x13242578350847b 0x139e2d084f68607 0xaa30dc0e911c5 0xae0c6849f03ce) (w 0x1c2c0c6c29d0e79 0x1cce51186f08e63 0x1cc421684370e02 0x253437f86f70e1a))) (q (q (w 0x38400485630056 0xd241cb8323072a 0xf8448a806d060a 0x972398c26f0abe) (w 0x1cc40c787a309ce 0xc8c07080090056 0xd242b1856706b6 0x245403683510992)) (q (w 0xb7c0b740e1860a 0x6440ec80b31442 0x10ac1bb8123093e 0x11c50083ed086a) (w 0x12fc1f08335008a 0x1b4182834906a2 0x3841b0826b06f2 0x1d42b1891507c6)))))))) (q (q (q (q (q (q (q (w 0x3861b7843a80eb 0xaa42248757100d 0xde6154807282df 0xf8c03a83bb01c1) (w 0x12bc1b884f689cf 0xc1450d86a9030a 0x1cc603a83e30ac6 0x1bcc510810f0511)) (q (w 0x43c14e8a20821f 0x17441778132821f 0x22a438685b30b7a 0x127c26a84f703ce) (w 0x624383810f02e2 0xe341c787090dd6 0x12bc3858391077e 0x139c074843506c2))) (q (q (w 0x158c2af8559060a 0xf8c03a83bb0742 0xd82087c731122a 0x12a432f4133871a) (w 0x93c0b981770a9e 0x8244d841e784a6 0x12a615485e485df 0x1aa41a683710265)) (q (w 0xf8c2b18305099a 0xdc603a891500da 0x158c1a6879f0265 0x139e33988f08267) (w 0x6b40c981090095 0x1c44144864d0f26 0x1c2410c84e70dee 0x111c4d641098012)))) (q (q (q (w 0x253438641ad89fa 0x42401581ad09cf 0x1c2438386eb0432 0xf8437f86f30e02) (w 0xfb42b1849f02e2 0x8640d6402b8abe 0x1c0438487070dd6 0x1c34084c6ff0de6)) (q (w 0xf842ac802b0f12 0x9bc2d686f68057 0xb0447443ed8e72 0x1c343c485bd0e9e) (w 0x1b1435c865307da 0x1c1c37582190a66 0x135437987010e12 0xe4c1df838f0056))) (q (q (w 0x12fc1a088650722 0x43c2c881330992 0x1b42af8559060a 0xf8c03a83bb0742) (w 0x139a015c371122a 0x1c32076c0ed0212 0x9cc2e885b3035a 0x1c0437f83a101da)) (q (w 0x1c2437582190e0e 0xe3c1a684bf0de6 0xef41c883bf071a 0xdc4015836f06c2) (w 0xf8403680750776 0x15642af856307c6 0xd82015c915060a 0x108c21583bb0bf2))))) (q (q (q (q (w 0x24540048065060a 0x17e2036c02b04ea 0x1140114075877e 0x12fc47940238692) (w 0x219420b80e0808b 0xc9c3a184050692 0x1c2a076c0650216 0x42e38086f102de)) (q (w 0x42a087c6ff019a 0x1bda099c3a110ca 0x20c146829b0b82 0x135430686bf05de) (w 0x11bc43686970d22 0x42438682190892 0xdf41df89bf0dd6 0x1c1c37886f30266))) (q (q (w 0x1dbc1d087010e12 0x19402288e3019a 0x2403680ed0dfe 0xac30d8275122a) (w 0x8a022c271060a 0x42c1db86eb02c6 0x219438583790dee 0x1c0438486f10de6)) (q (w 0x9c402283490646 0x19403680ed0dfe 0xc143b789150012 0x238c06682750c36) (w 0x22dc1a840238056 0x9d448a8008808b 0xc9c08740838056 0x1941b0834d084a)))) (q (q (q (w 0x238c30d876f0106 0xef41e9836f0742 0xac13a84c9008a 0x8e0118305122a) (w 0xae26481b70efd 0x1c2c3788447101d 0x14d429b85b30e1a 0x1140db8a28808b)) (q (w 0x155c1e986ff0e02 0x1dc3d684050056 0x109420c88e3003a 0xef41b083e3082e) (w 0xd341a3836f07ae 0xae2648023060a 0x642022c90310c9 0xcb411680270462))) (q (q (w 0x161a032c4c905f6 0x7403b40838b96 0x11e4279816911c6 0x8c18288ab0106) (w 0x172c33683d30992 0x11e405685428107 0x7427988e2815b 0x12aa076c30500de)) (q (w 0x1c04378870d089e 0x14d429b84630e16 0xc0c1a884a10742 0x1324182801d004e) (w 0x22013c729124e 0x16ba013c027128e 0x192084c2fb02e2 0x52c08a40658b8a)))))) (q (q (q (q (q (w 0x181409d87550217 0x19432086090dee 0x42438689f50c7a 0xbec0b88927019a) (w 0x3841a8804d0876 0x13243948045082e 0x1c2c37882a9060a 0x8c02280270dda)) (q (w 0xd6c1688334804f 0x1b7c26a89a0808b 0x27d40da87cb0a7e 0x20c0aa86f70322) (w 0xd0c07689bf072e 0x132418289b9066a 0x8c37680270056 0x19638581710de2))) (q (q (w 0x243c386856b11a1 0xf8c20c88e30d9e 0xc8414183610e02 0x11438582a900ca) (w 0x9c37f86f10056 0x1bfc01186ed13b6 0x269c3864045804e 0x135410185390e5a)) (q (w 0x1c34372881880cb 0x35c2e185e50842 0x19403b41098552 0x1bdc0848543015a) (w 0x3b44df83970106 0xcd438584d50686 0x83c25089b91156 0x1bfc022845313c2)))) (q (q (q (w 0x8c18286ed0de2 0x9e013802b0992 0x19c0e2866d0875 0x238c48982450ac6) (w 0x9c00185ed0262 0xe2648023060a 0x1e4400483bd10b9 0x132418283e506c2)) (q (w 0xd841de85b0804f 0x238c07180088057 0x10d4213802b004e 0x9e18284c90006) (w 0x109c01380ed0605 0xe26483050006 0xc14001841b0011 0xac1e48a1c804f))) (q (q (w 0xc242b1840a8057 0xc140158026808b 0x9e2648003008a 0x238c015c25b0941) (w 0xf8c18280030992 0x1a643864065804e 0x16cc37f870b0e02 0x108c03284d50a6a)) (q (w 0x28741d08419084a 0x114004855711de 0xc20b841b0992 0x19601383e3060a) (w 0x238c03285370055 0x13240228009143a 0xf8c18280030836 0x96c3bf402b804e))))) (q (q (q (q (w 0x9c1f188e30056 0xd82001c4c90006 0xfc132402787c6 0x2892015c34b0082) (w 0xae0158045808e 0x2422023c5c51139 0x1962cd86dd0d26 0x1bfa033c2dd0b69)) (q (w 0x3c437840778892 0x2b607188f88107 0x3b603580630012 0x1bfc07f88931211) (w 0x1c0401186ed124e 0x1b8c4964109885e 0x2b408480cd01de 0xc384842f0e02))) (q (q (w 0x1bac02680230dda 0xa7403940ad81da 0x5c407f86b281db 0x12a44ed870a81df) (w 0x35c026811f0bfe 0x8c37680ad0de2 0x43e13486f28213 0x4c632886930d55)) (q (w 0xedc09c80ab0d55 0x85c09887e30dc6 0x189c080865a8157 0x129c0d986b301aa) (w 0x85c376823f02e2 0x19ea06ac0bb0dee 0x194430086930ffa 0x354146884f0c9a)))) (q (q (q (w 0x1ac03180090176 0x1bdc08780ab0dd6 0x1bb405686f1009a 0x42400187090046) (w 0x2ae494870c80d7 0x1ae035810904cd 0xddc3bc88e503b9 0xf841828a2908a6)) (q (w 0x24b406081b7099a 0x1bfc493801d0de6 0xb5c48b410180d6 0x26040d7870d0326) (w 0x1bdc31086e502e2 0xddc1bc84a90942 0x105c43283610e16 0x5ec0fa88e5087a))) (q (q (w 0x30c3ac87070aea 0x1c24182841b0182 0x2b4378804d0006 0x249c00e80cd07c2) (w 0x30e080806b0dfe 0x7406181c10011 0x1ac37f892707c2 0x192c2d4879680d7)) (q (w 0x65c0c182a30a5a 0x1c2c1be881f0362 0x2b4378842d0506 0x1c2410c82670dee) (w 0xeec18282ed0e0e 0x8c376804d0846 0x1bac03587010006 0x3d4496800900c6))))))) (q (q (q (q (q (q (w 0x2b401180cd003a 0x35c15481e68187 0x1b9c13387cb0d4e 0x1d8c4a986f70dd2) (w 0xfc02082650582 0x35c2544041805a 0x23fc421825d0d76 0x2207ac49f09aa)) (q (w 0x86407a801f0082 0x1c1c37987f30dd6 0x1e3c25f84cd068a 0x1c342ac85670ac6) (w 0x10b401088e30e16 0x1c2418280c30856 0x2b437880230dda 0x1c0400184230776))) (q (q (w 0x23ec403401f80d6 0x8c37680d7009a 0x1bc4216870b0552 0xc1400f841b015a) (w 0x2200fc06b0e02 0x106493879d01ca 0x1c1c23f84bf0a39 0xa0c191832880d7)) (q (w 0x108c1dd8349085a 0x2b600f83050006 0x30e146844912d9 0xdac07980490011) (w 0x23fc0ef825d047e 0x22024c37709ee 0x97411f80f31422 0x12407ac5a110ca)))) (q (q (q (w 0x61c11e8a1b0aca 0x7c0018305099a 0x40613386f68093 0x97407886f10a5a) (w 0xc1407a870b11fe 0x1bcc00f80030e12 0x3d61bb84d50092 0xe841df86230dd5)) (q (w 0x352084c3230696 0xefc375805904ce 0x8c37680490de6 0xc38480ad0e02) (w 0x13c02a89dc8263 0x99c10180d50faa 0x141436586eb0166 0x4c41a583110732))) (q (q (w 0x15a408482630176 0x219421b86ff0de2 0x95c24884f7124e 0x5c40c7818b04b6) (w 0xc384830501ea 0x1c0400f80230dda 0x135402486f3015a 0x9543bf40bb86ee)) (q (w 0x25342e740d58aca 0x3d61ca839704ce 0xefc23981250dd5 0x168c07a834b0742) (w 0x3d6384870110ca 0xbc42de839f015d 0x17342e882d305e6 0x2bc44680aa815f))))) (q (q (q (q (w 0xefc43b84770126 0x18a439c89850dd6 0xdbc23986970d16 0x1c2438087070742) (w 0x1a8c38640938e16 0x205c16082dd0c92 0x21dc19a86f10056 0xae18887070e12)) (q (w 0xc8c4d5889f0e19 0x1bdc2e882170056 0x1c2c049834b04ce 0x1c1c49386ff01ea) (w 0x63c0c5825b04ae 0x155c2ae847f02e2 0x35405d84990942 0x1bb40018709060a))) (q (q (w 0x2b4380801f0046 0x1d32015c0490de6 0x22049c44709fa 0x1ec41f280ab80ea) (w 0x1a5c31489850dd6 0x1c04384844908da 0x1c04049870d0e76 0x1272057c70b0e12)) (q (w 0xd6430081eb019e 0xe9c326843f1296 0x13d440b84db12da 0x1bdc10b852d0546) (w 0x2bc43b86f104ce 0x1bcc00f83050e16 0x63c0b887070092 0x1c0401186ed091e)))) (q (q (q (w 0x1bfc0018709015a 0xac25f825b124e 0x2ee2248700815f 0xa7c31481d30c5d) (w 0x1c544b686970522 0x1bdc10b80bb08da 0x2bc21b86f104ce 0x5c412d89270dfe)) (q (w 0x8c37680030e12 0x12437980ad0e02 0x2be01584bf0e0e 0x97411f80f30155) (w 0x972055c5a110ca 0x1c2c47f852d0106 0xddc45c86eb0156 0x25b2041c70909aa))) (q (q (w 0x26fc151888d087a 0x2ae38587010de2 0x1db415d852100cd 0x2ac07888770d2a) (w 0x1c2c2e880930e1a 0x1bdc10b87010e0e 0x1a52033c7090de6 0x1bdc38482170186)) (q (w 0x2bc13387010de6 0x2ae00180ad0092 0x1b8c00480750dd5 0x2ac06680f301ca) (w 0x21342ab806710ca 0x99c37b8083093e 0x1bcc00f83050476 0x2bc01584bf0092)))))) (q (q (q (q (q (w 0x2b438080230dda 0x102015c0030e12 0xac37f83e10382 0x106146884e8057) (w 0x1f2c0cc81971389 0x165c35286df095a 0xaa427e85790bca 0x171c16b85b88093)) (q (w 0x1cc37b80490e1a 0xe541cb80d70552 0x10b414186f10e16 0xc4438386f3085e) (w 0xd441a484bf099a 0xc1438084230776 0x8c37680030e12 0x21fa024c02b003e))) (q (q (w 0x79c16b87cb04b2 0x1de407b8115009e 0x14a441940678ada 0x22203ac59b0b2e) (w 0x1f2c4fa803502ee 0x8ac2f980750dbe 0x1f0c23783630252 0x1a94033843d08ca)) (q (w 0x201c2f3813f0276 0x12cc37f83790dee 0x35c254868d0bfe 0x1fc407040678de6) (w 0x19c38340758692 0x1bfc03a8311064a 0x4d423486f30966 0x35c254868d0bfe)))) (q (q (q (w 0x9b42e840678e16 0xd4430c80e10afe 0xc182856d064a 0x13340248469003e) (w 0x3607d800c8107 0x3437f808300e9 0xc384830500ce 0xac00f80230dda)) (q (w 0x4d4385804908d2 0x1d4410588ae801b 0x2224224896d0f66 0x1c2c07d826d0dee) (w 0x19e02480030e12 0x5dc1ac88c71179 0x1bcc22482010ea2 0x18cc37f80fb00ce))) (q (q (w 0x34378887706fa 0xc38480230dda 0x36015870b0092 0x19e24e82350a15) (w 0x19c1ac83dd12a9 0x250c292407586fa 0x13343c7847f0e0e 0xac18280750de6)) (q (w 0x1a2c39286970c0e 0x12431986ff1212 0x1d600180230dda 0x80c10c893d0dd5) (w 0x2262a489548107 0x1c9c03a84db0b26 0x18cc37f89090d1a 0xaa43788877086a))))) (q (q (q (q (w 0x1c2401186ed001a 0xac38580490006 0xc1908188801b 0xe8422786e080eb) (w 0xc7c0a383490106 0x13f404986ff124e 0xc1437980750e0e 0x124015801f0e12)) (q (w 0x21dc006870d0e16 0xc7c1a640758006 0x11fc38380930dfe 0x7c38483050f1e) (w 0x34386870b0092 0x20e21a800310ee 0x12fc26680750e31 0x3401580030106))) (q (q (w 0x1ac227898080eb 0x1bc445286d30e72 0xc14006870d00ea 0x12401580030e12) (w 0x214408a400d8e16 0x16410c80f70a62 0x1bcc375840509fa 0xe841df838f0e0e)) (q (w 0xd341a484bf099a 0x2194319831f0e1a 0x1c241828927019a 0x7c01186ed0006) (w 0x35c4f1401f801a 0x7c37f84370de2 0x1bb40158049001a 0x111c3ad40498046)))) (q (q (q (w 0x122035c7390e4a 0x1bb400f86ff01fe 0x170c46d40238046 0x1d60c5825c8093) (w 0xfba041c44f0599 0xbaa049c381053a 0x231437f40a7814e 0x13c41a440ab8df6)) (q (w 0x2252056c38f060e 0x180a057c46d1146 0x208408f84a508ce 0x30e10b805f0e26) (w 0x122a067c4af0691 0xc3440a40d58d36 0x3d6154859a81c3 0x150a07dc4e90a81))) (q (q (w 0x143c1208357071a 0x42625e85c5132a 0x1672092c4cf0de5 0xd6c30941298ada) (w 0x31e2b680c68263 0x11a048c3d10121 0xa74221404785b2 0x4e62e482ae8267)) (q (w 0x1bca0a3c4d906c9 0x132c37941558452 0x5be26086f282c7 0x1bca0bdc4c50de5) (w 0x9b43794187898e 0x64611086f28313 0x1bca034c0690de5 0x67c37941ad84e2)))))))))) (q (q (q (w 0x6160c286f2833f 0x1bca037c06f0de5 0x6ac0d441b5837a 0x1ee0d5807a8353) (w 0x1e20dbc1ab09a1 0x14c4bc40798356 0x6bc0e7821e8357 0x4412841bd8366)) (q (w 0x230a008c0d90236 0x283409c41c589d2 0x1c1444385550e0e 0xfc004401f803e) (w 0x20541a480c1003a 0x1c2c00f87a105ee 0x6440e4401d82f2 0x6ac3d3401f82aa))) (q (w 0x10dc385403f9002 0x270a09cc61d0183 0xcea0c8c6410c0a 0x208c0d981990032) (w 0xc5433f87931262 0x6633187c700be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587496001439842308),(1,16175112393),(2,1040457422702567571),(3,15504023604),(6,16913309897),(7,153933305790469),(8,93097618525725993520513029),(9,10773348923201055662093),(10,34155733401252737667211269),(11,3320765255824928448533),(12,1042376646607885936211198812185),(13,515044718533180521813973803150),(14,32521098963086412548974528673824385956965840756777),(15,132503634845736),(16,9408920465210988494996),(17,1876169),(18,14648255077280830267396),(19,14161658060),(20,1049454175321366676),(21,15369576500),(25,15348082927576656674823),(26,11363433064927097757716),(28,3763455582348647956519),(29,129659876868988179732037639),(31,49183484548170749036448963635211026436),(32,1441255792191217705),(33,609136323244062505578733535384),(34,1107994922492248199),(35,9408965512754818982063),(36,1148550411231813822),(48,21762140573662811898560516),(50,563009333559484476),(51,15090697708022389874713),(52,79723788017704),(53,15237582622516415488022),(54,125909182521497),(55,110510113595432),(57,37783101119884784753254420),(58,8449455560357066211380),(59,14362091615),(60,7379382251952721133609),(61,900803498022608937),(62,15237582624165011775561),(65,210015244525627),(66,125347882672165),(68,67626475380761),(69,62871559003799854209179781),(72,8892253987565024190600),(73,114859759342599131370102837),(79,8412152194057900466201),(80,8781505959783715446919),(83,11806281034482084618249),(85,12618536826695666352150),(86,8228216244607288656005),(87,106389051136751374774419500),(88,515044717463179285298995593348),(93,15033163863),(94,1288081174635388947),(95,69825498456124),(96,1286268),(97,279805582297348167637781389332),(98,34154552751081375735660552),(99,1148544363515273416),(100,792315779990564890934025273353),(101,7748434234164989026331),(103,8892312538760978399368),(106,1878057676240879652),(110,2398355985746165415956),(111,86321931657350),(112,125908510998661),(114,10000425012),(115,76775866352542144200851606),(118,4612194960922965778452),(119,6087817383882764001288),(120,10537312308),(121,10000310324),(122,1711436585125715997),(125,77380144857962414540718253),(128,524340),(131,8707908163813708087502),(132,77077913371533560258298049),(133,10330460422898958106632),(135,426024),(146,132506789158952),(147,2878034374362090676251),(148,9445881515601102069975),(149,986374640124461203),(150,986394433817002141),(151,1148544913740783751),(152,1085494519159013581),(153,15385147566805177770004),(155,2398355985746165399560),(156,707134966995623989),(161,467994533489602041545992814728),(163,911231467481404650877782196265),(164,1837521980657090636),(167,69827377766465),(170,132503030833192),(171,572017632325910590),(177,132506789388328),(183,128108608659496),(189,132506789404712),(191,762601591975086493424551100422),(193,11806479192864413949969),(194,125905692565544),(195,128108608430120),(196,1581096),(197,125905692565556),(198,572025877991792693),(199,125905155432500),(200,169880385167380),(205,27204041017111690512547879),(206,9408884439714182652111),(207,15503515688),(208,4611978777144930369544),(209,38388006895672204076687401),(211,1085495067304075400),(212,1035923583015108649),(214,1253416),(218,8560081975006121230376),(219,1080992019110461481),(220,279807093602106553326165458961),(221,2951807851951399550984),(222,4237626198995285235835198611802949880532566024),(223,792320012706817202465853153333),(224,118211594494087),(225,1135012671898640540),(226,1085494519158644900),(227,940931148534549566186618101820),(230,11807303351597028188180),(232,114859759342613973703311405),(234,1207024624592855044),(235,126034501461787381667758092),(236,1031448572636569773),(237,12819341489),(244,89464237222577361268318233),(248,1720444885033271343),(249,77078282337941882249027756),(251,842263300809064500),(254,140202833797270),(256,4612122919272316313636),(259,1783457341564592145),(264,13577366650331427348521),(269,11806479219254303629329),(270,18610672678221916912980718385530798089),(273,106115355779217),(275,132503634845841),(277,1837530776884428881),(282,1261055727171215367),(285,1466420),(302,846774597487591476),(307,1581108),(309,1253428),(316,12101424440460527869977),(317,15101280462),(319,126035017979635242799349786),(320,2398360480549699772420),(321,1843406),(322,1148557009375166637),(323,154489772843053),(324,1441187618913329169),(325,71335072983965762107768884),(329,1842040971433844782),(331,208915598368797),(336,4612122919274396909628),(338,9445881521099398504638),(341,14429642884),(342,106115557081245),(344,572025878461530172),(345,140202833830081),(346,139101174472756),(348,1139543212245393585),(349,103915459944500),(350,9335083923479846879284),(362,12953575596),(366,17114325164),(368,9408924967162288283820),(389,9076883578784258318534),(391,37783101282034713646080053),(396,31133160660864922755940356),(398,314474553079777633937912414280),(405,1153061707843297487),(407,1148557009375322301),(408,1148550411701772481),(414,1265581320789745743),(415,940933566386332928225162371080),(426,12396716470724299653136),(427,1148550411634352305),(428,224306412503116),(430,563009333559517271),(435,4685936919365754150934),(441,15385147562956551528489),(442,47152719159955101084721193),(445,138554371768461),(450,8376949636931804880066891426742276),(451,391842307055493139),(452,110510112833552),(453,4612122915424361234461),(461,1032472520945181810018459394054),(463,131957436235919),(476,277323052425788736680382013444),(477,123709689569481),(483,1148550411634614491),(492,9445818456959444263057),(493,1153061708514443436),(499,1148538315932352583),(500,118207835963539),(501,1441220604597878837),(505,1148539965200187542),(507,72846377778403339872559238),(509,1540278906820042759),(512,122608969900183),(515,1085494519158989007),(520,20937876512142583823452369075241664520),(522,127008492937417),(526,1711437685778686053),(527,1148550410560675975),(528,37783470248423791700189209),(556,1108009218089869462),(557,1148541614467727495),(561,1153061708313092311),(562,140202699579596),(568,4169401049957139685398),(574,213861857525859),(578,34155881083305463906639880),(579,13134644785966536564809),(582,13134644792563807584292),(585,3579091728799551922196),(586,255041944922882352690147565590),(587,11363757328498919055401),(596,1878069767647240212),(600,563005483120959529),(603,14093884498192760496175),(604,9408924972660920205478),(605,34155364430349063527014408),(617,1049465172316979241),(625,33853944789819433645621292),(630,12101501009351378804744),(634,4612122911576070422557),(636,436900846740488214),(639,109407917236246),(640,15237506057473788264470),(641,115465993148859566883962927),(644,33854018585804027250196524),(645,1842001386330562566),(648,9408879933364702134444),(652,1261055729318830105),(655,631421964366411451708906930366),(657,4612122919273859915805),(662,4612194984563271082013),(663,911213333594141958286417928200),(669,77078319244940828349309135),(675,1540282755446259737),(681,1544801748974714930),(685,13758783636),(706,126457260597391),(710,3579060207452598640665),(711,8560329699926145024136),(714,1040449725516685447),(719,93091900251237576014536729),(724,4612240023311276949550),(727,4686035973815121715225),(732,1153061708313116862),(733,222652312633348),(745,213856219611140),(746,3481897),(747,12101424440460393652249),(748,218254266122244),(749,126035128822244115048996883),(750,213858904293420),(751,33853243727977340482420752),(752,224851335888900),(753,77380144848955216427032752),(754,1878069768117198868),(755,3514653),(756,1445717610041311280),(757,53332152991769),(759,77380144655278989489971345),(760,3318029),(761,3350797),(762,564564133899063447984381394997),(763,3547409),(764,7674777890300112208007),(765,69827377504316),(768,3449113),(770,3514649),(771,3547417),(773,3320765255823988736044),(774,3547421),(775,3383583),(778,3252517),(786,30528070408617471045214230),(788,3547433),(789,222657145061452),(790,1878068121400131634),(791,217707194990636),(792,222105241501740),(793,140202162643145),(794,3252549),(795,572025878663118910),(796,1711436585125765173),(797,2213848007114865426452),(801,14056905428455328612372),(802,9445881510652964102334),(803,107605761626495690282967060),(809,3547457),(810,13134568224770857803817),(812,15385147566807593689129),(814,34155733495824480477560849),(816,4685981949314176983048),(817,3449161),(818,3481929),(819,1148545463832322223),(820,436893149219569672),(821,762589200042650530363560067078),(823,217709342736460),(824,4612194980714980483113),(825,10268893316),(826,4612194980714644938793),(828,9298167939327006572692),(832,77380144848956865694474416),(833,135254830145734),(835,37781145710950532478304264),(836,1878069768117198884),(841,3514721),(845,3416421),(846,3449189),(847,3481957),(848,37783101291044111051563044),(854,33853944789827131569438764),(855,72845455315073572302602373),(856,423386198627786759),(857,1771072098453726347272),(859,38085258954455229361668140),(862,2804229396311583113222),(863,3481969),(864,1148557009375502524),(865,1148557009375387855),(867,77380144830927622167199917),(868,11806479219254303727645),(870,119996218102225134472577045),(872,4686022485558174400572),(874,3579091736498750930966),(875,423386195674996755),(887,4612194980714980384797),(890,11363464594522804396052),(903,2072604),(906,119989466688488441722937369),(907,18858385502),(909,139098422173749),(910,3468379737509561810952),(911,436896997308571656),(912,1540284404713701401),(913,14647975842554900037650),(914,3383639),(915,3416445),(916,15101255881),(917,37780887443024900887068680),(919,4612235513113774637133),(921,702631367368253493),(923,1540282755446104086),(924,3383679),(925,16845930644),(926,572025877991792700),(927,38387896201692564689477661),(928,10330505473188882989061),(930,633902378359595188228338614447),(931,29319919473868719998050326),(932,33854018585810625662386222),(933,119996218102225134472544261),(936,563003286044237884),(937,34155733495842075348271145),(938,4611978786491584454676),(942,1878069771338817572),(943,1153061709319610556),(944,15975443353521967276052),(946,1153060608666992819),(947,105015844151461),(948,3416373),(949,2951807853050911178760),(952,1035942826683719814),(953,1607853794636169276),(954,4612235490570833002516),(956,135254830145686),(957,69827377766460),(958,2629929),(960,139100905914420),(961,175930383802416),(962,436893149219553288),(963,9261373541367982907558),(965,1441214007528095789),(966,31131979875570177766735876),(969,3449129),(970,1107983374934859815),(972,77378373754329416970010781),(973,563017030140821564),(976,13134545706772720951337),(978,3121495),(979,10920927384338698674214),(980,563009333559427132),(981,436900845264027708),(983,193521630584905),(985,563017030140936252),(986,9445818464106941382829),(987,1148557008368713780),(988,4612235516959917588540),(989,4612235516959917514800),(990,4169401049957139685396),(991,9445881522749001294014),(992,3300662753995469857954343727406486902555353113),(994,1261030437330010129),(996,99136086609449551411879961),(997,3547445),(998,15385147566807593812028),(999,11363433067675876794373),(1000,1148541613930717344),(1001,3023201),(1003,508960089106333704),(1004,30528845324997551448104985),(1005,89464680070542517336350758),(1006,1130526110405894204),(1007,436893145997934600),(1008,1720444882952634419),(1010,6937173413731375992848760355668055),(1011,1843324),(1012,2398346971949840908308),(1013,2398355979149095649300),(1014,122414069741441198682423302),(1015,153941627314198),(1020,22065294554938933353062422),(1021,1261048030589820950),(1024,10920927384338228887560),(1025,7674638256168252850185),(1026,436893145997950996),(1027,1927609364018274324),(1028,89464237222577360865640473),(1029,137455464104083),(1030,3578997148810605830161),(1032,1711436586065731685),(1033,1771072099553237975048),(1035,1441220604597764125),(1037,23623114843),(1038,8377269068686499480202566817071126),(1041,10920801280799883444249),(1042,1603340847884836900),(1044,77077544414117043620905126),(1046,1787969185918369801),(1050,9445818456958974943392),(1051,15938549891767659405365),(1053,77380661366797577248817318),(1056,22065294563952729677660177),(1058,21542740062),(1060,1720444885033214017),(1062,1130533264211607716),(1063,1441214007528095785),(1066,110510717673609),(1067,13577366650332836921392),(1068,132504104681649),(1071,981902929958609095),(1073,16980230348),(1074,2072782),(1075,140204712845513),(1076,160949736339449430612774133766),(1077,4169459615997507649616),(1079,208915598377019),(1081,1459210814321369092),(1082,77077913376038260135559344),(1083,1687709),(1084,140202162593949),(1086,9408924972110560370878),(1089,1918587497101152796676),(1090,175930249584699),(1092,68727060570157),(1094,633902378359595187678180262094),(1097,194065480204296),(1099,1819489987478298665),(1100,1085495069049110703),(1101,1720444885033402462),(1104,109960826658825),(1105,193520556695625),(1110,218254736023556),(1112,436900846740586518),(1113,572025878662783005),(1114,13577312604388260847633),(1117,508967237542608944),(1118,4612122919274128310294),(1120,193520556761168),(1124,6936816844380297962602180143947780),(1125,53332421566486),(1126,1711543788650373165),(1127,9445818456959444656288),(1129,2398315440155648008200),(1130,9445881516150320775343),(1131,9445881521099398504670),(1134,23623360609),(1138,1108003719927685270),(1150,9445746397715199697049),(1154,96718677660555613882032176),(1156,23623114839),(1157,609136020754357694537387278470),(1158,1544803399852982332),(1160,14899929241),(1163,968378385436033174),(1164,936859236700397701),(1168,3800466176181677531144),(1169,3800466176181677662233),(1179,1540282755445891091),(1180,4612194980717128130596),(1181,4612194980714175078429),(1183,1657386790648406055),(1185,188022595969049),(1186,153937466564616),(1188,11363649242107862130708),(1194,53332153090073),(1196,13577366650333441073200),(1198,141304224686144),(1199,31131795439656287464644612),(1200,37783101322569309785456700),(1201,423386198426460168),(1202,10920801280799883427865),(1203,130868618288730361684992008),(1204,15237474523479968129046),(1205,12987079847173117632585),(1206,436900845264011312),(1210,1387177408666705956),(1213,14906410399176231174185),(1214,10920927390935567114248),(1215,193520556679241),(1217,1819524072808636460),(1220,93091014645392451370721300),(1221,1843228),(1222,8892371089404626256068),(1223,3763397025106856566790),(1227,1148522370530853014),(1228,1783487578738401321),(1229,1148515773058433174),(1230,217707664891948),(1232,1711436585125814325),(1233,37783101264007120124551204),(1234,1819489987679658030),(1236,1261055727976554521),(1239,140202833862813),(1241,238050106089480),(1242,140202833862860),(1243,981896882443313287),(1246,2398360480549229871108),(1247,138553499181212),(1248,131406270963916),(1249,153937466564628),(1251,1391626030229389320),(1252,132506789404744),(1254,14906410425564845817909),(1257,1842034374364053553),(1258,228704257253396),(1259,2072672),(1263,1387141674538803220),(1268,19647295278696244109811718),(1269,1044962122512515238),(1270,99139185689483229163495449),(1272,1783487579208278065),(1274,11363757328497979400217),(1275,762611867660054247989624250388),(1276,1261037035473543173),(1278,28412966764657727445843988),(1279,28412966764657727714304022),(1282,30527775260712291088408584),(1283,572004986129686536),(1284,27203708975713964821717033),(1285,1441221704109383721),(1287,8560226109437798195345),(1289,51177326549277879107529656045695811590),(1290,1441187617906696221),(1291,69827377504285),(1295,12618036868861837647879),(1296,1253440),(1297,572010483352510493),(1301,4686035992508765642769),(1302,213859374194732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740301,get4 s2740301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d20ccc43d12c5 0x196201ec0b9007a 0x5342d540b589ae 0x93c09d854b0296) (w 0x34411c82508357 0x61c192858e839f 0x25640f787a6830f 0xa544ef41d38412)) (q (w 0x84435b852a83bb 0x79e31a82fe83bf 0x12220f5c9c704a5 0x13843b984e102fa) (w 0x1094083417d854e 0x139423f84bd080e 0x1e041b78744820f 0x7be2c184eb0ebe))) (q (q (w 0x18920fac33307e5 0xad42d1420f8326 0x13a40aa85448433 0x116c485416382c6) (w 0x7ca10fc56d08be 0x7ce28788750f6a 0x1a0c2dc8397043d 0x134a10fc45f07c2)) (q (w 0xf0428a854301f6 0x8860b0879881f7 0x1502114c3c106c1 0xd82116c3cd09de) (w 0x23f421583c10846 0x8e641a82828463 0xd8211ec4230775 0x11e211fc2b30fa2)))) (q (q (q (w 0x8f621589b5047a 0x90614085bb1399 0xa02122c9d306b1 0xd82127c21300ae) (w 0x94636184390852 0x7cc0ce83cd06c1 0x170c22f88d70aba 0x118c1b0419d878e)) (q (w 0x7be36185bf03de 0x6a2129c3fb1379 0x1142de899703f6 0x1d615d807483f7) (w 0xa8212ac97f015d 0x263c0cd8295087e 0xc5c18a83b3127e 0x11f42ed85d28337))) (q (q (w 0x5dc17f86570bba 0x202441181af0412 0xecc108805f0336 0x77a0cdc317062a) (w 0x66c26d86390a5e 0x1f242eb84ed062a 0x66e39383b300be 0x77e0b08431047d)) (q (w 0x1242db858906c1 0x82622f856d0b86 0x1e0211fc29510dd 0x15b436081ef0a2e) (w 0x95e27485e283df 0x872057c2c3015d 0x1fbc39d405b80b6 0x15b43bc888d01ee))))) (q (q (q (q (w 0x18cc09483610602 0x87607c82408253 0x90621986c310c5 0x2ca0cec17b0339) (w 0x5ac2fa808d00d2 0xb5c488801f02c6 0x8e40fe82db05ba 0x1dc42c285c3043e)) (q (w 0x10bc2b6868308b6 0x7e39483e1033a 0x732034c3251319 0x1c32046c6530f96) (w 0xb0c122419d9446 0x3720e6c0dd0fd2 0x1d2c45640dd8d9a 0x228c33780dd01f2))) (q (q (w 0x193432886010d26 0x126a06ec29d07d6 0x27e4140421f82de 0xe8c22686070e8e) (w 0xb1c057860b0d2e 0xd82057c0dd0586 0x1a5a098c4070262 0xf3c1b0424592ce)) (q (w 0x93c08f42598786 0x17fc17382eb0232 0xb2c158424f8c96 0x1bd212dc29b087a) (w 0x62437b4263854e 0x4ae095885e84cb 0x1f7a00fc45f003d 0x1bec37588a1076a)))) (q (q (q (w 0xa54153862e84d3 0x9c61ad887684db 0xc1c1af831f019d 0x872037c87700de) (w 0x23408f802f00ae 0x1a5c3298607100a 0x1bec38483b30f5e 0x1f5a10ec7010dee)) (q (w 0xde028811d006e 0xb1c4ce89a50f15 0xdc2dd85d9139a 0x181c10e80d901a2) (w 0x1c243d786970ca6 0xde38086f70df6 0x219c3858761106d 0x8c3828a230e1a))) (q (q (w 0x87637680d70e12 0x10f40df81290e19 0x1a4c1c4846d030e 0xec41db86530c0e) (w 0x26843d486df0dba 0x1744382829d09ae 0x1c2421b80230e16 0x87437887010dee)) (q (w 0x1bb40c486f7006e 0x90438540378e02 0x522094c5ff0952 0x526236897f1146) (w 0x194c046828105cd 0x3e42f081490d2e 0x46408f802f00ae 0xa6c511870d0252)))))) (q (q (q (q (q (w 0x62437886f701ae 0x1bec01b87010dda 0x11b40498472805f 0x181c39386510d2e) (w 0x16a046c5ff0c0a 0x46408f81ed01f2 0x1a5c329860705d2 0x113c46e829902ae)) (q (w 0x1bec29380bf0596 0x18bc456811c8127 0x181c3c181ed00b6 0xa3c0ab86970ca6) (w 0xb2c22788dd0532 0x24c06c80d1017e 0x1bec29387010dee 0xfac0a8846c8127))) (q (q (w 0x179408c864b0d1a 0x1c8a05fc08d053a 0x206c06e866f02a2 0x234236897f1146) (w 0x16c140811c81bb 0xfac17588cd058e 0x1a5c34686530e4e 0x2fc06c80d101ba)) (q (w 0x944385829d011a 0x1c0437b80930e1a 0xdc01786fb0a4e 0x1192017c6ed0312) (w 0x3dc0268779034e 0x1c340948119023e 0x15d406b86f71446 0x10d4095405b824a)))) (q (q (q (w 0xaac004840901c6 0xf8403785750382 0xdc017805b0de2 0xbe0c487010dda) (w 0xaaa01bc7bd0df5 0x217c4728403015a 0x10cc2ba842510ca 0x8c382893b0e16)) (q (w 0x1bb437880d7006e 0xf84384802f0e02 0xcfc0f3899880b7 0x1c9c331893912ca) (w 0x1a3c14a824b0c52 0x1e6c06c86970d1a 0x17c01b87af0f0a 0x1c2c2bc86fb0766))) (q (q (w 0x1c24017870d086e 0x1be376870100b6 0xfcc049c43508c9 0xc4430387fb01ee) (w 0x17c3d787d70d2e 0x1c04376806f0df6 0x1be02d8709005e 0x123421e887308dd)) (q (w 0x1c1c34e80d9082a 0x107418e86d90c86 0x1c1426b833707ea 0x21e438640ad8046) (w 0x74c1368635015a 0x19d4310868d0d76 0x5e421b870b016a 0x16c03780230e0a))))) (q (q (q (q (w 0x1c2401787010dda 0x17c12287ae80b7 0xde10b86fb006e 0x4a434b88dd0e19) (w 0x1bec02f811f0c0e 0x35c380805b005e 0xc7c00e406f8dda 0xb3c432801d8a12)) (q (w 0x1f841d083a90b4e 0x2524237854b046e 0x1a6c39c8697006a 0x17fc2fe86070ed2) (w 0x164401187050a4e 0x2b6120870d089e 0x3dc2ba88e510c9 0xe0c00e40b587c2))) (q (q (w 0x1f842d382cf10ca 0x11bc1eb854b046e 0x1a5c37580351292 0x2b43b4869b0e72) (w 0x149c2ff85fd0c0e 0x113c2c880230e0a 0xaaa00ec2410e1a 0x219442f88e51232)) (q (w 0x1bac1eb8575084a 0x2d400e811500b2 0x1c041f0802f0dee 0x1bc21986ed01ae) (w 0x1c34511805b0de2 0x1bc4380805b0482 0x19bc1d4846e803b 0x20408a88ad029a)))) (q (q (q (w 0x1340de403580b2 0x1bac1eb82330166 0x1bdc02380a5006a 0xd603f856d0a4e) (w 0x17c40ea80550215 0x1d540c18817112e 0xdb42bb857b006a 0x4fc14b80f50b2e)) (q (w 0x107c34f86df0276 0x18fc3e585e70c66 0x17fc310868d0e1a 0x16bc4fa88070c96) (w 0x7438582a90952 0x1bc011870502f2 0x1c0437686f101ae 0x1f0200ec05b005e))) (q (q (w 0x98c0ee859312fe 0x1da439385d50d2e 0x112c2ff86030c0e 0x17c249811f0882) (w 0xb5c2f740358af2 0x1c3417085c5056e 0x9a42498035087a 0x1bb437d84370e16)) (q (w 0x16c293802f0e02 0x2c1554035803a 0x1e841b082fd11ca 0x9b4284840f0c6a) (w 0xb3c1d4889b0c16 0x164c3f0846f09be 0x1c9c39c86971292 0x17f430387690d36))))))) (q (q (q (q (q (q (w 0xa5422783e10bfe 0x5e42bc8775054e 0x39c3bc400b8aea 0x452037c3e10aea) (w 0x246402686eb0016 0xc1c18f83bd0692 0x1bc07b82ab10ee 0x1c3421b870b04e2)) (q (w 0xcdc01188790e0a 0x1c0437686f7006a 0x7402d8527005e 0x47c04680c08017) (w 0x1c3201ac6fb00be 0x20643c807f8272 0x1c04376800b006a 0x9b2005c01d005e))) (q (q (w 0x1ce43fd88ad03e2 0x1dec34b868b0c0e 0xd606c844f11ba 0x9b431881730d11) (w 0x16ec10380a90132 0x1fec11f80fd115a 0x1a3430385f70e4e 0x3641da84730d2e)) (q (w 0x235204cc05f01a2 0xa3415680470fba 0xb5c04c86eb0bde 0xd4386856d0b8a) (w 0x1bdc37d84370e16 0x11e44988dc806b 0x1b940d780830f19 0x183c0a940838c42)))) (q (q (q (w 0x6bc04b84130c3e 0x1e3400b86bd0c5a 0x25d43d0824709be 0x1da434d83730cb2) (w 0x1bac23d817d0106 0x1a448c804d0e0e 0xdf418f83bd019e 0xaac43b830706be)) (q (w 0x15e4227806f01ee 0x1c14386870b02f2 0xcdc0118879086e 0x34406c8701006a) (w 0x16ec442897a802f 0x1fec34b80fd0ca6 0x1c2c046829d01ba 0x5c04086fb086e))) (q (q (w 0x7400580d901a2 0x16c01787010dda 0x1f2c0d581148017 0x18142f386e50dbe) (w 0xaa440385e50b2e 0x1c2c4c585790dda 0x262a00bc00b085a 0x17c00b801d81ae)) (q (w 0x5e00586fb0dda 0x1bc406b82a90d0d 0x1c340fe842f01ee 0x17c216870b002e) (w 0x99400586ed0df6 0x1c3200bc00b0e52 0x10b4005401f803e 0x75402b810a805f))))) (q (q (q (q (w 0x185400987750842 0x9f4318862f0be2 0x86c40b82e70416 0x179c325813b027e) (w 0x201c2f288890c0a 0x1bec241802f0e16 0xa6c37680d70e12 0x42a009c0170de2)) (q (w 0x4ec3e5817f00a2 0x179c3dc86df0416 0x10844d087bb0c0a 0xbc38584d7100e) (w 0x35c14d80130e0a 0x1bec37680170de2 0x10bc00540138e12 0x2c2178012806b))) (q (q (w 0x1bc414d85fa8027 0x2c00f8051802e 0xd4009802f0e16 0x5ac11780fa8027) (w 0xa0c104832b05ba 0x170c00fc2390856 0x1cc02887090e1a 0x35c14d802f0e16)) (q (w 0x5c16f800b0de2 0x1ca401a86ed0026 0x14004400b8016 0x1bdc137800a800b) (w 0x5e06686788027 0x2a017c0eb01c1 0x10f44884035835a 0xbac328869308de)))) (q (q (q (w 0xa6c0058035042e 0x1bec1d980130de2 0x1c2a028c7010e12 0x8c43387051276) (w 0xd4511870d0e12 0x14438080130de2 0x244412d87e680a3 0x1bc402880130016)) (q (w 0x4340fe805080af 0x15c38640518016 0xbc002405180a2 0x161f085950262) (w 0xbe02882410339 0x4a02bc6f10026 0xe8c093405b8e66 0xb1c09d846f142a))) (q (q (w 0x1d542f386930c96 0x1a614d88070952 0x11941b181ad002e 0x1c2c02d870d018e) (w 0xf84488843d00ae 0x2c00986fb0de2 0xbc38040178e02 0x1bea017c0130de2)) (q (w 0x1c0400980350346 0xfa02bc02f0e16 0xb9c442855b0f2a 0x188406680d301b6) (w 0xd8c1b980690c96 0x1421e84650e0a 0xa6c37d80511222 0xd400b85710de2)))))) (q (q (q (q (q (w 0xbc385800b021a 0x15c38687010026 0x1c342fd870a800b 0x1bc414d81fd085a) (w 0x2c0868013000a 0x5e399870c800b 0x10f438581790401 0xc48882410e0a)) (q (w 0xa6c00280510016 0x4c00b80350de2 0x1600287290e02 0x1400580931221) (w 0x1c3409c80048017 0x10bc380800b0026 0x1a4c3d74005800a 0x4e22e827a8017))) (q (q (w 0x1bfa00bc8a1022d 0x1632017c0050e36 0xbc38540358766 0x232407f8740807f) (w 0x1c9436f860708ae 0x15e42cb86d300fa 0x1437f86ed0e1a 0x14601f87090df6)) (q (w 0x84418b801d0cd5 0x1bdc281818904f2 0x1b4c39c86df0f96 0x1b6c35f86d90cc6) (w 0x1b74349896b0e02 0x1bfc38685790b2e 0x1c241d684db000a 0xfc37680510df6)))) (q (q (q (w 0x14622b86fe803b 0x19a02bc0050e1a 0xd640f886e90c0e 0x99402f86610c16) (w 0x1c2438686ff00ae 0xa9c14a80050df6 0x15e00e803f0dda 0x25ac02dc42f0e01)) (q (w 0x164c36e869300d3 0x1c24386857909b6 0x1bc400286ff0df6 0x7402b803f0552) (w 0x15e33a8188803b 0x1be2c8800d0e0a 0x36417e863504d9 0x624323865503a6))) (q (q (w 0x1f2c34e86bf00de 0x1b7c36c86db0c52 0x3438284d71022 0x1c342bc85910dda) (w 0x1be01f8709066e 0x3438280570e11 0x176202bc03f0b22 0x266406c854d0066)) (q (w 0x51c3238489039e 0x15c14a818902f2 0x1bfc376800d0e0a 0x1f2c3938591000a) (w 0x1afc36c869d0dbe 0x1bc26d85930db6 0x15e438486f7003a 0x250a00ec03f0e1a))))) (q (q (q (q (w 0x1bfc36980338e4a 0x1a2c0344057800a 0x165c15486f10066 0x1c2437686fb00ae) (w 0x74386803f0af2 0x2042019c0050dfe 0x1644006870500ae 0x1bb400e80330af2)) (q (w 0x634384870d007e 0x1437f870d007e 0x1a2c3928720803b 0x1c04019c3150f5e) (w 0x1a6002807680af 0x1be00280bb0dfd 0x171c159864504f5 0xb5c383806f00e7))) (q (q (w 0x10bc0374077803a 0x1c9c044859680df 0x1bfc1d9846b0d1a 0x1f638486ed000a) (w 0x1bec03e80730e01 0x622039c01d05ae 0x18a433186bf0336 0x1a5c346868f0d22)) (q (w 0x1bfc38083b308d6 0x1bec00e85a50e12 0x1bc40ef86ed000a 0x1c1c03b80730552) (w 0x1ce01f86f7003a 0x1bb400280570dfd 0x200a02bc6fb0e12 0x45c0b482590446)))) (q (q (q (w 0x3fc28085fd002e 0x1bfc18a86f101ae 0x162c15986fb000a 0x16e427d856f0b6e) (w 0x10bc37b82d70b8e 0x128c37685b9073e 0x1cc02b85c705ae 0xa0a00bc6f7003a)) (q (w 0x15c00b807788c2 0x242200bc01d00e6 0x6240bc875d0d1a 0x1bdc006870509ae) (w 0x1bfc38d870b002e 0x6e202bc709000a 0x1c1406686eb09ae 0x34010818902d2))) (q (q (w 0x5c38486ed047a 0x1437f871b0e16 0x7402b87010b8e 0xaa44fe400d8dee) (w 0x135423f821e802f 0x268c3d4870502e2 0x1bec1d98037061e 0x1c6c385829d0e12)) (q (w 0x1bb400680050dfe 0x1c1426b8064806f 0x1c2c14e80370046 0x1bfc38487070e36) (w 0x1bfa01bc00d000a 0x1bec38480050066 0x15e14d89fe8067 0xc6430387cb0021)))))))) (q (q (q (q (q (q (q (w 0x15441ee83df0d2e 0x4627c88b108da 0x3c49b88b500c1 0x1c9435f87db023a) (w 0x129418d86070c52 0x1b5434b868b0d22 0x13641d8846d10d6 0x1437f80690022)) (q (w 0x8c38283370e12 0x1437f80ff0066 0x4600686ed006e 0x136c099403393ae) (w 0xde14e824f039a 0x3142ff81810d11 0x185c444882d128a 0x36414e862b0cde))) (q (q (w 0x114422a803701a2 0x67c0b784b480c3 0x17c25d406588fe 0x9c0c2851080d3) (w 0x27ac333851b0086 0x11fc215816f00ca 0x1b7a013c19f0ade 0x19bc2cd882d1366)) (q (w 0x6ec32580c88087 0x10c1d682f90f9a 0x344013870509ae 0x742288455006e) (w 0x1a416f80110e02 0xcc385829d0df6 0x1bfc3768709001a 0x1e942a34037800a)))) (q (q (q (w 0x1961ac83130b36 0x192c286820b05d5 0xeb417c87cd12c2 0x1ee2039c4d706a6) (w 0x1942bd87bb13e2 0x1ad438284d700e6 0x16ec28585d9004e 0x27f435880d901a2)) (q (w 0x1c2437f8069006e 0xb7c376801d0b4a 0xa740088701000a 0x1c1c00680330e16) (w 0x1bb437f80ff0df6 0x4cc4ea4027800a 0x8438280cd09ae 0x1bfc01380378046))) (q (q (w 0x34376801d0e12 0x1c2c0088701000a 0x15444b440278066 0x270c31d80658bfa) (w 0x1437f80ff053a 0x1ce2f482ea80d3 0x2674317857d0f71 0x20b403982130416)) (q (w 0x15ec48640738ed6 0xeb403080430156 0x3fc18a829d00e6 0x1a406880050dfe) (w 0x2674173407d8df6 0x1ac434285d90ca6 0x136c26e80610156 0x1437f80ff053a))))) (q (q (q (q (w 0x1bec03480d101b2 0x1cc1d2807c80c3 0xc5407f829d00c2 0x1a406880050dfe) (w 0x154c4a140618df6 0xe94021857b07ba 0x1a840398249075a 0x344030847b09ae)) (q (w 0xa7437d831500d2 0xdc00286ff01fe 0x7438486ff004e 0x1c04002800d0dda) (w 0x36019870b0022 0x17c39580650235 0x1bec37f80d70312 0x722008c6ed000a))) (q (q (w 0x424382401d825a 0x248c13240278e1a 0x1bec37f86ed0e0e 0x83c3824033800a) (w 0x42428782d71076 0x1f3c1c2870d0b8a 0xc443b487250e6e 0x1fec38f85ff0bfa)) (q (w 0xcc251826500be 0x1bdc00685270df6 0x1bfc22486ed01fe 0x11243ec4033800a) (w 0x1cdc26f8a12806f 0x1c943d08825143e 0x17fc2fe87690d36 0x7fc156404382f2)))) (q (q (q (w 0x18611985ef0a82 0x15e41b3872f06b1 0x1842e288cb0e1a 0x2dc047837b05aa) (w 0xf5c119815f0172 0x1f14033804d0dd6 0x10dc3858043023a 0x5e41c380370de2)) (q (w 0x1c1c001870508f6 0x1bb407f86f7001a 0xcdc00286ff0892 0x1d2201bc2650066) (w 0xcf439c806b096e 0x144c00e40438bfa 0xd84047837b0a7e 0x57c048837d0172))) (q (q (w 0x1bac1ac83d70466 0x4743e28067009a 0xc382872f0086 0x15e445988cb0de2) (w 0x272438583310e1a 0x99401b84a30e36 0x149c2248033066e 0x1bfc07f86f7001a)) (q (w 0x262a00ec6ed000a 0x10b438587070022 0x1bb400286ff01fe 0x4600e87010dee) (w 0x27f40bc8457004d 0x3406b82a903d6 0x1c2c00286ff01fe 0x1bdc00e8701085a)))))) (q (q (q (q (q (w 0x1bb437d826500be 0x97c11040278022 0x12f423f89eb1132 0x121c38240338b96) (w 0x1f3c464854d0066 0x1c9439b894307f2 0xc4418987690d36 0x47438e85ff0bfa)) (q (w 0x10b438580ff001a 0x17c37b801d0e02 0x4437686fb04ca 0x1c3422b80270de2) (w 0x263a019c0050dfe 0x20040f48317092e 0x17544ba83fd0e6e 0x17f430187690e4a))) (q (q (w 0xde0bc805f0bfe 0x6944cd84011051 0x15742b0858b056e 0x16d443e82f50442) (w 0x172c019850f05ae 0x5840088573001a 0x1c0437b80270de2 0xc2c13d4033803a)) (q (w 0x1c7401b83110e0a 0x1c3409687c508ae 0x21641ab82250dd6 0x9c37880330466) (w 0x17c00884a30ae6 0x3fc00686fb04ca 0x1c2c37680050dfe 0x1bdc00e8701085a)))) (q (q (q (w 0x1da42cf87048023 0x1bfc4d485ff0006 0x1c2c00686ed000a 0x4400e8701085a) (w 0x74380898b04ca 0x3fc06b80168023 0x15141b789c0802f 0x17aa00ec4250a7a)) (q (w 0x1bec37f8707062a 0x9e3768701000a 0x1c340cf84ff0971 0x1c2c14e80ff0e7a) (w 0x1bfc013871b02f6 0x443808005001a 0x23408f40278dda 0x834057403381ae))) (q (q (w 0x16343fc87510756 0xfc14e80ff0892 0x4437f8701004e 0x9e37680050df6) (w 0x1e1a01bc70b085a 0x170c46b817b033e 0x1c34383850f0ad6 0x1bc406b873d00d2)) (q (w 0x1437d800d0dfe 0xdc14e80270dda 0x9c217843d0022 0x10e4f6884c807f) (w 0x1c140b881c50e0d 0x17c50288d3092a 0x1bec01f83db01fe 0x10f4013800d0b86))))) (q (q (q (q (w 0xa74376873d0e1a 0xdc00286ff0022 0x1bc201fc0271316 0xdc00286ff002e) (w 0x9c21786ed007e 0x9e0028050802f 0x1437f842d0175 0x29c1b485de806f)) (q (w 0x1a4c325813f08e6 0xcc40385e50bce 0x35c14d843f088a 0x2814092853a8067) (w 0x3400187050506 0xfe37680170022 0x6d42c4825f0b6d 0x1b1c29d81e106c2))) (q (q (w 0x4940aa81630d02 0x170c1ed856f07a6 0x1c140c8898880a3 0x164375822f04ae) (w 0xf6c01f804d00a2 0x4400b80050dfe 0x342e186ed01ae 0xdc38580330e02)) (q (w 0x1bfc37880270e1a 0x440068527000a 0x10f400b83370dda 0x3fc02b400d80de) (w 0x1bfc00886f1001a 0x22f200bc6ed000a 0xa7437680ff001a 0x1bfc008802f0e16)))) (q (q (q (w 0x3600b805b000a 0x288c008c6f704de 0x6b400640178e1a 0x1bc403f8010804f) (w 0x1c941294017802e 0x1a2c081820d02ee 0xe2c45e896d0402 0x112414d852308da)) (q (w 0x15bc3df8864805f 0xb043d540338b7e 0x1c24017870b0066 0xa6c22480270ea6) (w 0x1bfc37d8011002e 0x5dc012402f800a 0xb9c1268497133a 0x1a2c32987cb0e4a))) (q (q (w 0x1124484829d0d2e 0x942a587b2804b 0x1c2c14e80270892 0x1bfc37d8011086e) (w 0x9601786f1000a 0x1f6c0d980310735 0x1a6c3c986bf028e 0x213c325864d0c9e)) (q (w 0x1c3c0bc82170536 0x1c1401386710e16 0x9419b80110046 0xcbc432402f8e12) (w 0xc601982dd050a 0x71c0a5837f07fd 0x179c2a486df0276 0x262440387750f96))))))) (q (q (q (q (q (q (w 0x5e4344867d0c96 0xfdc50740338536 0xf5c1838919137e 0x1b7c306813c806f) (w 0x54c04e81c70772 0xfc33980ca807f 0xdc00483e50486 0x36c2ec802d020a)) (q (w 0xd5401980cd01a6 0x2674516846f0cee 0x60c17386eb0892 0x1a2432586110d1a) (w 0x11a4378829b0962 0x149c19b80050dfe 0x9c0bc8011001a 0x1c2c01280230e0a))) (q (q (w 0xce00b802f0062 0x9c01183730e09 0xbc018870b053a 0x8e0128011002e) (w 0xf5c04586730245 0x1bac101815b00e2 0x8c325828905d6 0x1c2c019829d01d2)) (q (w 0x5c00680270062 0x4601780250022 0x8c200bc5c70479 0x8e2e1842b136a) (w 0x654029809b0075 0x19bc2ec8317020a 0x36c26d857b0b52 0xdd42cb837d01a6)))) (q (q (q (w 0x10b4385828301da 0x213c32586510e4e 0x9c37f86f10536 0x9bc37b87090df6) (w 0x140088701001a 0x960088701085e 0x10b438582a90e79 0x1bc438680050dfe)) (q (w 0x44380826f0dee 0x8c006402f801a 0x8e0088701004a 0x257c271812704fd) (w 0xce40d883af032e 0x1c9c33187930b32 0x19340bc817705ee 0x15dc26981d90c96))) (q (q (w 0x3ec17188410aba 0xb042d987b50396 0xf04024851507b6 0x149c141837d08c2) (w 0xa6c2b780250b86 0x1bec02e86ff062a 0x8c37b8027042a 0x10b438586f1005e)) (q (w 0x1400887010e0e 0x10ac4da83d88067 0xcc01bc6eb0b86 0xbc0088701001a) (w 0x2144204033804a 0x235c16081f3097a 0x9c23083c10092 0xcc14d85c30df6))))) (q (q (q (q (w 0x1bdc0088701004a 0xa0c378802f0046 0xbc01b80110e02 0x940088701001a) (w 0x8e0088701085e 0x24ec012c06d0e09 0x443f387008067 0xfe00889d68077)) (q (w 0xfc3858a2b1441 0x1bfc386800d004e 0x1c2a028c6eb000a 0x9c378803f0066) (w 0x8c00680110e02 0x27dc06f40338e12 0x22c3398123019a 0xb940e88203040a))) (q (q (w 0x1b9432987cb0e4e 0xa7442482cb0dd2 0x15e4017826f0dee 0x1c40b2842d0e16) (w 0x1bfc386805107aa 0x340118027000a 0x92002c0110e02 0x5a012c6f70ce2)) (q (w 0x1c24002802502ba 0x1c0401380330076 0x5e011800d0022 0x5a012c1210019) (w 0x352001c0230006 0x1cec383864b05ee 0xb042d984c305c6 0xa0c02485150a76)))) (q (q (q (w 0x1c140bc87050b86 0x15bc14d80250006 0x59c37b82150062 0x5c00286f1004e) (w 0x44380800d0046 0x44380800500ee 0x1400b85c3047a 0xdc00887010046)) (q (w 0x1c040028017001a 0x26bc46740038022 0x5c2e1800302ba 0x443808023000a) (w 0xefc1b04003801a 0x361e68228800b 0x9aa002c3cb0009 0xc08740118006))) (q (q (w 0x8e07980e0802f 0x27a2012c0110dd9 0x11c249850701fa 0x113c16581570f56) (w 0x9437b801700be 0x7bc386802b0df6 0x30437881070e0e 0x22ea013c0030e16)) (q (w 0xbe1d9821709fa 0x1bdc01780070e0d 0xc01586fb0e12 0x25940058626805f) (w 0x1032005c21702e2 0x1fe421e80f703f6 0x2c12e828d0ea6 0x33411d82bd05ba)))))) (q (q (q (q (q (w 0x1bec1f087070186 0x160c2b682170056 0xbc38680070006 0x1bdc38580270e12) (w 0x275c0018025002e 0xc133400b8e16 0x1b42005c00b004f 0x18bc4f489830b02)) (q (w 0x2854505811f0fda 0x11b434b86530c0e 0x111c35887150dae 0xc4386402f80be) (w 0x1bec21b86f1005e 0x1c22017c0030056 0x1bec0178033806a 0x1bfc00886ed0056))) (q (q (w 0x5c37b870b0016 0xbe38589d70006 0xa2c24980cd0051 0x1c342ae855f088e) (w 0x1b0410c8765003a 0x1bec272895d0572 0x1c0415a82df0056 0x6240198003085a)) (q (w 0x1bfc017842d0e02 0x1bb4385802b0df6 0x2e001800b0022 0x4a00ec0030045) (w 0xaaa009c77908b2 0x15d4009801d803a 0x1c040a7800a8027 0x1aba011c6ff0026)))) (q (q (q (w 0x21dc0a283c50146 0x7e40a081428053 0x2403c899707d2 0x89c05080290556) (w 0xa3428b880d0dd6 0x1bec0fb825d0392 0x4c38080170226 0x1d416e802b004a)) (q (w 0xa600180f10476 0x228c4428a091209 0x1a4c327897f1036 0x64c0d786270baa) (w 0x5c40c782ab132e 0x1bec00b805f0052 0x4c380802b004a 0x8ec03a82dd0016))) (q (q (w 0x25b2014c00301e2 0xfcc21e849310d2 0xb7415f804504ee 0xb416f85750476) (w 0xd82016c0030222 0xf141e8866907ce 0x8bc0f1803d0742 0x1bc402f8111005a)) (q (w 0x952016c80d0dd6 0xa1c102802f8d2e 0x3dc3fd87f90c0e 0xb7415f899704ee) (w 0xc16f823b0b22 0x1dc41ad801a8067 0x10f420681f50b0a 0x8ec48b82c10f56))))) (q (q (q (q (w 0x8bc00e80030aea 0x70c01681a90066 0x1bac1f080070b22 0x2c37882a3101a) (w 0xac38080170df6 0x44c009802902da 0x6e00182df004a 0xa1c16382c3005d)) (q (w 0xa8c08f81370c0e 0x8ec00d825c803b 0xa4378801d019a 0x5c02f80130e02) (w 0x2c01586fb004a 0x228c356401b8006 0x1a4c2cd897f1036 0x6bc31086270e4e))) (q (q (w 0xb7415589970326 0x5c40c5818f0342 0x17c11d84830036 0xac01286fb002e) (w 0x1c2401486f10546 0xc00987010016 0x6e37f80230e1a 0x11c400180fd1105)) (q (w 0x30c1d9801509ea 0x5c005801b042e 0x1c0400387070df6 0xac01286ff0026) (w 0x4e00181010006 0x17c00389210e0d 0x1bec0098025002e 0x281a00ac0030056)))) (q (q (q (w 0xc54012801700be 0x1c1c01586fb0026 0x10a00dc003000e 0x17f4301881d0cca) (w 0x13a418a80ff0a32 0x6642e183db0316 0x17c00d870d0ade 0x4c18a8025002e)) (q (w 0x1c383802b0df6 0x5600180150e02 0x1bc407880ef04b9 0x193442786c9051a) (w 0x5438482170032 0x17c11d800b0906 0x1c38386fb002e 0xc012802b0026))) (q (q (w 0x972003c0030202 0xc078400b8006 0x5600180e48027 0x8ea00cc00301e5) (w 0xc000401b8006 0x76001809e8003 0x22001c0030f6d 0x5a00ac0150032)) (q (w 0x1c00886ed003a 0x1c38240118e02 0x83414f896c8033 0xb143174023888e) (w 0x160439f40298592 0x18bc4228a0a8057 0xa401184470056 0x1c3c22387150046))))))))) (q (q (q (q (q (w 0x9437b80110e16 0x111c31b4023802e 0x8c37b80110596 0x1f9c008c701004e) (w 0x4621780108047 0x285c013c0270ded 0x4601180110de2 0x8e4be877d1429)) (q (w 0xa623a85f90505 0x1c2a015c0110e19 0x72016c7090062 0xf7c003801712aa) (w 0x8d44e1800f0002 0x5c012801d01fe 0x742248717000e 0x4d40038017004a))) (q (q (w 0x3fc22488bc801f 0x7400786f10546 0x5c015802d004a 0x3e0138701000e) (w 0x15040f081e50015 0xf6c141822f0a2a 0x170c00d842b136a 0xfc4014402d87a6)) (q (w 0x5ac016801500c6 0x44c2e1823d085e 0xb7c007802b004a 0xa637d80270e12) (w 0x7a016c2030459 0x7e00b85c3085e 0x17c38380ff0821 0x5c382842d0e16)))) (q (q (q (w 0x1442017c011000e 0x64c0d28813005a 0x10f42ae855f0fca 0x1242dc82a506c2) (w 0xf1c287801b0b86 0x54005402d802e 0xd840f081e5025e 0xb8c101822d0a82)) (q (w 0x157421786f10546 0x1c2c00d85c311ae 0xf1c006850f085a 0x9840258014801b) (w 0x204c03d800b0326 0x80c113876703b6 0x5641168311012a 0x3421e89b50332))) (q (q (w 0xb416082db05ba 0x181430787250ca2 0x143c07f89450bfa 0xcdc00f86ff005e) (w 0xa4012805f0226 0x3c01585c305be 0x1c2401380170036 0x1bf44338702801b)) (q (w 0x5c003801d0df2 0xc044db8008801f 0x141a78351060e 0xc40583e310aa) (w 0x15bc2c18481036e 0xba2001c007002e 0x5c2248217108a 0x204c01c871e800b))))) (q (q (q (q (w 0x2600b80ff0046 0x246428f839d0161 0xd6c190851b077e 0xb04004804d10ca) (w 0xc251816d000a 0x112407f865d0dd6 0x44c10b82df0a4e 0x10dc37887050e02)) (q (w 0x3c3858007002e 0xe00680250056 0x5c432880410015 0x85c08e86b30c0a) (w 0xc37d4005802e 0x430780bc8007 0x85c17487eb0c92 0x7407f8449001a))) (q (q (w 0x75a000c017000e 0xa4c3258175010e 0x8ac482860b0be6 0x14b410b83a70762) (w 0x2302004c01709ae 0xb0c00488570fa6 0x13c02a8001058e 0x112407f865d000a)) (q (w 0xd74296801b042e 0x5c00684d7003a 0x14b43788013000e 0x34001870509ae) (w 0x1c040038017004a 0x1bc2001c7e70003 0x8426b80130a5a 0x44c293870d0e0a)))) (q (q (w 0x40068003004a 0x1bec0088007002e 0x17c242800c8003 0x6438080170002) (w 0x1bbc3784001804a 0x3400c87e7085e 0x1380170002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u91 := (R (R (R Z4062 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2740301 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1180,Z2214,Z3434⟩,⟨Z258,(R u85 Z1475 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3721⟩,⟨Z521,(R u106 Z1749 106),Z2814,(R (R Z4138 u60 60) u124 124)⟩,⟨(R Z906 u17 17),(R u37 Z1960 37),(R u57 Z3118 57),(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),Z1215,(R u101 Z2322 101),Z3509⟩,⟨Z332,Z1515,(R Z2593 u122 122),Z3783⟩,⟨(R u92 Z603 92),Z1797,Z2852,(R u92 Z603 92)⟩,⟨Z972,Z2011,(R u110 Z3204 110),Z972⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u91 Z1274 91) 121),Z2385,Z3569⟩,⟨(R u65 Z434 65),Z1553,Z2677,Z3830⟩,⟨Z700,Z1850,Z2909,Z700⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2045,Z3294,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z164,(R u92 (R u91 Z1373 91) 92),Z2416,Z3652⟩,⟨(R u106 Z489 106),Z1608,Z2771,Z3880⟩,⟨Z819,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2941 121),Z819⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2093 106) 121),Z3327,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1189,(R Z2220 u108 108),Z3454⟩,⟨(R Z270 u5 5),(R u85 Z1493 85),(R (R Z2563 u52 52) u58 58),Z3756⟩,⟨(R u91 Z546 91),Z1754,(R Z2829 u53 53),(R (R Z4162 u60 60) u124 124)⟩,⟨Z925,(R u37 Z1974 37),(R u121 Z3143 121),Z925⟩⟩,⟨⟨(R u65 Z71 65),Z1221,(R u110 Z2365 110),Z3515⟩,⟨(R Z378 u16 16),Z1519,(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R u15 Z622 15),Z1801,Z2862,(R u15 Z622 15)⟩,⟨(R Z985 u81 81),Z2020,(R (R Z3233 u59 59) u64 64),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1296,(R u15 Z2389 15),Z3614⟩,⟨(R u65 Z447 65),Z1562,Z2685,Z3840⟩,⟨Z718,(R Z1866 u108 108),(R u57 Z2924 57),Z718⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2049,Z3305,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z179,(R u92 (R u91 Z1422 91) 92),Z2435,Z3660⟩,⟨(R u106 Z498 106),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2792,Z3886⟩,⟨Z823,(R u37 Z1909 37),(R (R u121 Z2945 121) u122 122),Z823⟩,⟨(R u21 Z1130 21),(R u121 Z2106 121),Z3339,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1195,(R u37 Z2287 37),Z3462⟩,⟨Z288,Z1503,Z2574,Z3761⟩,⟨(R u91 Z558 91),Z1765,Z2838,(R u91 Z558 91)⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),Z3158,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),Z1226,(R u110 Z2370 110),Z3524⟩,⟨Z401,Z1532,Z2639,Z3821⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1813 u97 97),(R (R Z2884 u52 52) u64 64),(R (R Z668 u69 69) u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2025,Z3252,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z150,(R (R Z1312 u28 28) u58 58),(R u15 Z2395 15),Z3618⟩,⟨Z462,(R u91 Z1580 91),(R Z2695 u124 124),Z3868⟩,⟨(R u15 Z743 15),(R Z1870 u108 108),(R u57 Z2928 57),(R u15 Z743 15)⟩,⟨(R u21 Z1080 21),Z2053,(R Z3316 u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨Z185,(R u92 (R u91 Z1428 91) 92),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩,⟨(R u106 Z504 106),(R u92 Z1650 92),Z2796,(R (R Z3958 u60 60) u124 124)⟩,⟨Z883,(R u101 Z1934 101),(R u121 Z3039 121),Z883⟩,⟨(R u21 Z1144 21),(R u110 (R u106 Z2161 106) 110),Z3378,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1201,(R u110 (R u101 Z2310 101) 110),Z3500⟩,⟨(R u15 Z308 15),Z1511,(R Z2588 u122 122),Z3765⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1782,Z2842,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z946,(R u101 Z1997 101),(R (R Z3183 u46 46) u58 58),Z946⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u110 Z2375 110),Z3546⟩,⟨Z405,Z1541,Z2645,Z3826⟩,⟨Z688,(R Z1841 u52 52),Z2900,Z688⟩,⟨(R u92 Z1033 92),Z2034,Z3261,(R u92 Z1033 92)⟩⟩,⟨⟨Z158,(R u92 Z1326 92),Z2409,Z3635⟩,⟨Z473,Z1588,Z2765,Z3876⟩,⟨(R (R u15 Z749 15) u16 16),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2937 121),(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1103 85),Z2057,Z3321,(R u85 Z1103 85)⟩⟩,⟨⟨Z191,(R u21 Z1455 21),(R Z2486 u108 108),Z3696⟩,⟨(R u15 Z513 15),Z1724,(R Z2804 u117 117),Z4105⟩,⟨Z898,(R u110 (R u101 Z1940 101) 110),(R u57 Z3106 57),Z898⟩,⟨(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),Z3417,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,(R Z2217 u108 108),Z3436⟩,⟨Z261,(R u85 Z1482 85),Z2541,Z3722⟩,⟨(R u15 Z525 15),Z1750,Z2815,Z4139⟩,⟨(R Z908 u17 17),(R u37 Z1961 37),(R u121 Z3132 121),(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),Z1216,(R u110 (R u106 Z2356 106) 110),Z3510⟩,⟨Z336,Z1516,Z2594,Z3784⟩,⟨(R Z613 u108 108),Z1798,(R Z2855 u117 117),(R Z613 u108 108)⟩,⟨(R u91 Z979 91),Z2016,(R Z3206 u122 122),(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 (R u91 Z1277 91) 121),(R u15 Z2386 15),Z3570⟩,⟨(R u65 Z440 65),(R u15 Z1556 15),Z2679,Z3831⟩,⟨Z705,Z1851,Z2910,Z705⟩,⟨(R u85 Z1060 85),Z2046,Z3298,(R u85 Z1060 85)⟩⟩,⟨⟨Z174,(R u92 (R u91 Z1375 91) 92),Z2420,Z3654⟩,⟨(R u106 Z492 106),(R (R Z1627 u16 16) u28 28),(R Z2776 u53 53),Z3881⟩,⟨Z820,Z1905,(R u121 Z2942 121),Z820⟩,⟨(R u85 Z1110 85),(R u121 (R u106 Z2096 106) 121),Z3328,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z35,Z1191,(R Z2221 u108 108),Z3456⟩,⟨Z284,Z1496,(R (R Z2565 u52 52) u58 58),Z3758⟩,⟨Z547,(R u106 Z1755 106),(R Z2830 u53 53),(R (R Z4165 u60 60) u124 124)⟩,⟨Z927,Z1983,(R u121 Z3144 121),Z927⟩⟩,⟨⟨Z87,Z1222,(R u110 (R u106 Z2366 106) 110),Z3517⟩,⟨(R Z379 u16 16),Z1520,(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨Z651,Z1808,(R (R Z2880 u52 52) u64 64),Z651⟩,⟨Z989,Z2022,(R (R Z3234 u59 59) u64 64),Z989⟩⟩,⟨⟨Z139,Z1305,Z2390,Z3615⟩,⟨Z455,(R u15 Z1563 15),Z2686,Z3854⟩,⟨(R u15 Z736 15),Z1867,(R u57 Z2925 57),(R u15 Z736 15)⟩,⟨Z1076,Z2050,Z3310,Z1076⟩⟩,⟨⟨Z180,(R u92 (R u91 Z1423 91) 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3661⟩,⟨(R u106 Z500 106),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2793,(R (R Z3915 u60 60) u124 124)⟩,⟨(R Z824 u79 79),(R u37 Z1911 37),(R u121 Z3036 121),(R Z824 u79 79)⟩,⟨(R u21 Z1131 21),(R u121 Z2109 121),Z3341,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1197,(R u37 Z2294 37),Z3467⟩,⟨(R Z298 u69 69),Z1504,Z2580,Z3762⟩,⟨Z565,Z1770,Z2839,Z565⟩,⟨Z936,(R u101 Z1988 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z936⟩⟩,⟨⟨(R u1 Z92 1),Z1228,(R u110 (R u106 Z2372 106) 110),Z3525⟩,⟨Z402,Z1533,Z2641,Z3823⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1814 u97 97),(R (R Z2885 u52 52) u64 64),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2028,Z3258,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z151,(R (R Z1314 u28 28) u58 58),Z2399,Z3619⟩,⟨Z465,Z1583,(R Z2697 u124 124),Z3873⟩,⟨(R (R u15 Z746 15) u16 16),(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R u15 Z746 15) u16 16)⟩,⟨(R u21 Z1083 21),Z2054,Z3317,(R u21 Z1083 21)⟩⟩,⟨⟨Z186,(R u92 Z1432 92),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3670⟩,⟨(R u106 Z505 106),(R u92 Z1651 92),Z2797,(R (R Z4031 u60 60) u124 124)⟩,⟨Z894,(R u110 (R u101 Z1936 101) 110),(R u121 (R u91 Z3040 91) 121),Z894⟩,⟨(R u85 Z1156 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3380,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1202,(R u110 (R u101 Z2311 101) 110),Z3501⟩,⟨(R u15 Z317 15),Z1512,(R Z2589 u122 122),Z3776⟩,⟨(R (R Z589 u28 28) u44 44),Z1785,Z2849,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1998 101),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨Z113,(R u121 (R u91 Z1265 91) 121),(R u110 Z2379 110),Z3564⟩,⟨Z406,Z1543,Z2646,Z3827⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z1842 u44 44) u52 52),Z2906,(R (R Z694 u16 16) u46 46)⟩,⟨(R u92 Z1035 92),Z2042,Z3262,(R u92 Z1035 92)⟩⟩,⟨⟨Z159,(R u92 Z1328 92),Z2411,Z3641⟩,⟨Z476,(R u91 Z1592 91),Z2767,Z3877⟩,⟨Z814,(R u101 Z1889 101),(R u121 Z2938 121),Z814⟩,⟨(R u85 Z1104 85),Z2064,Z3322,(R u85 Z1104 85)⟩⟩,⟨⟨Z192,(R u21 Z1456 21),(R u57 Z2490 57),Z3716⟩,⟨Z516,Z1728,Z2806,(R (R Z4111 u60 60) u124 124)⟩,⟨Z899,(R u101 Z1941 101),(R u57 Z3111 57),Z899⟩,⟨(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),Z3418,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1187,(R Z2218 u108 108),Z3437⟩,⟨Z262,(R u85 Z1488 85),Z2560,Z3724⟩,⟨(R u15 Z530 15),(R u106 Z1752 106),Z2823,(R (R Z4145 u60 60) u124 124)⟩,⟨Z922,(R u37 Z1970 37),(R u121 Z3137 121),Z922⟩⟩,⟨⟨(R u65 Z68 65),Z1217,(R u110 (R u106 Z2361 106) 110),Z3512⟩,⟨(R (R Z352 u69 69) u79 79),Z1517,Z2613,Z3786⟩,⟨Z618,Z1799,(R Z2856 u117 117),Z618⟩,⟨(R u91 Z980 91),Z2017,Z3211,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2387,Z3591⟩,⟨(R u65 Z441 65),Z1557,Z2680,Z3832⟩,⟨(R u110 Z713 110),Z1854,Z2911,(R u110 Z713 110)⟩,⟨(R u85 Z1062 85),Z2047,Z3299,(R u85 Z1062 85)⟩⟩,⟨⟨Z176,(R u91 Z1393 91),Z2425,Z3656⟩,⟨(R u106 Z495 106),(R (R Z1628 u28 28) u64 64),Z2790,Z3882⟩,⟨Z821,(R u37 Z1906 37),(R u121 Z2943 121),Z821⟩,⟨(R u85 Z1111 85),(R u121 (R u106 Z2100 106) 121),Z3331,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1193,Z2222,Z3458⟩,⟨Z285,Z1500,(R (R Z2567 u52 52) u58 58),Z3759⟩,⟨(R u91 Z548 91),(R u106 Z1758 106),(R Z2832 u53 53),(R (R Z4166 u60 60) u124 124)⟩,⟨Z928,(R u101 Z1985 101),(R u121 Z3150 121),Z928⟩⟩,⟨⟨Z88,Z1223,(R u110 (R u106 Z2367 106) 110),Z3519⟩,⟨Z396,Z1529,(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨Z654,Z1810,(R (R Z2881 u52 52) u64 64),Z654⟩,⟨(R (R Z1011 u28 28) u52 52),Z2023,(R (R Z3236 u59 59) u64 64),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R (R Z1310 u28 28) u58 58),(R u15 Z2391 15),Z3616⟩,⟨Z459,(R u15 Z1569 15),Z2689,Z3861⟩,⟨(R u15 Z737 15),(R Z1868 u108 108),(R u57 Z2926 57),(R u15 Z737 15)⟩,⟨(R u21 Z1077 21),Z2051,(R Z3311 u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨Z182,(R u92 (R u91 Z1425 91) 92),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3663⟩,⟨(R u106 Z501 106),(R u92 Z1638 92),Z2794,(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z826 u79 79),(R u37 Z1915 37),(R u121 Z3037 121),(R Z826 u79 79)⟩,⟨(R u21 Z1133 21),(R u110 (R u106 Z2150 106) 110),Z3347,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1199,(R Z2299 u46 46),Z3491⟩,⟨Z300,Z1507,Z2583,Z3763⟩,⟨(R (R Z586 u16 16) u28 28),Z1773,Z2840,(R (R Z586 u16 16) u28 28)⟩,⟨Z942,(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64),Z942⟩⟩,⟨⟨(R u1 Z102 1),Z1230,(R u110 (R u106 Z2373 106) 110),Z3528⟩,⟨Z403,Z1539,Z2642,Z3824⟩,⟨Z671,(R Z1817 u97 97),Z2888,Z671⟩,⟨Z1027,Z2029,Z3259,Z1027⟩⟩,⟨⟨Z155,(R u92 Z1316 92),(R u15 Z2400 15),Z3620⟩,⟨Z470,(R u91 Z1584 91),Z2753,Z3874⟩,⟨(R (R u15 Z747 15) u16 16),(R u37 Z1875 37),(R u121 Z2935 121),(R (R u15 Z747 15) u16 16)⟩,⟨(R u21 Z1086 21),Z2055,Z3318,(R u21 Z1086 21)⟩⟩,⟨⟨Z187,(R (R u92 Z1446 92) u124 124),(R u110 Z2476 110),Z3680⟩,⟨Z506,Z1656,Z2798,(R (R Z4047 u60 60) u124 124)⟩,⟨Z896,(R u101 Z1937 101),(R u121 (R u91 Z3041 91) 121),Z896⟩,⟨(R u85 Z1157 85),Z2170,Z3384,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1205,(R u101 Z2316 101),Z3506⟩,⟨(R u15 Z318 15),Z1513,(R Z2591 u122 122),Z3778⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1787 u33 33),Z2850,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z969,(R u101 Z1999 101),(R u110 Z3192 110),Z969⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),Z2382,Z3566⟩,⟨(R u1 Z408 1),Z1544,Z2674,Z3828⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z1843 u44 44) u52 52),Z2907,(R (R Z695 u16 16) u46 46)⟩,⟨Z1038,Z2043,Z3263,Z1038⟩⟩,⟨⟨Z160,(R Z1339 u122 122),Z2413,Z3644⟩,⟨(R Z484 u42 42),(R u91 Z1597 91),Z2768,Z3878⟩,⟨Z816,(R u101 Z1891 101),(R u121 Z2939 121),Z816⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),Z3323,(R u85 Z1105 85)⟩⟩,⟨⟨Z193,(R u21 Z1461 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3718⟩,⟨(R u15 Z517 15),(R (R Z1734 u33 33) u42 42),Z2811,Z4124⟩,⟨Z901,Z1958,(R u57 Z3112 57),Z901⟩,⟨(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3432,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1188,(R Z2219 u108 108),Z3439⟩,⟨(R Z269 u5 5),(R u85 Z1490 85),(R (R Z2562 u52 52) u58 58),Z3733⟩,⟨(R u91 Z541 91),(R u106 Z1753 106),Z2824,(R (R Z4151 u60 60) u124 124)⟩,⟨Z924,(R u37 Z1971 37),(R u121 Z3138 121),Z924⟩⟩,⟨⟨(R u65 Z69 65),Z1218,(R u110 (R u106 Z2362 106) 110),Z3514⟩,⟨Z372,Z1518,(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨(R u15 Z621 15),Z1800,Z2859,(R u15 Z621 15)⟩,⟨(R u91 Z982 91),Z2019,(R (R Z3232 u59 59) u64 64),(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1294,Z2388,Z3613⟩,⟨(R u65 Z446 65),(R u15 Z1561 15),Z2683,Z3835⟩,⟨(R u110 Z715 110),(R Z1865 u108 108),(R u57 Z2923 57),(R u110 Z715 110)⟩,⟨(R u85 Z1066 85),Z2048,Z3300,(R u85 Z1066 85)⟩⟩,⟨⟨Z177,(R u92 (R u91 Z1421 91) 92),(R Z2432 u79 79),Z3658⟩,⟨Z496,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2791,Z3883⟩,⟨Z822,(R u37 Z1908 37),(R u121 Z2944 121),Z822⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),Z3337,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1194,Z2276,Z3460⟩,⟨Z287,Z1501,Z2571,Z3760⟩,⟨(R u91 Z554 91),(R Z1761 u97 97),Z2837,(R u91 Z554 91)⟩,⟨Z929,(R u101 Z1986 101),(R Z3155 u117 117),Z929⟩⟩,⟨⟨(R u1 Z90 1),Z1224,(R u110 (R u106 Z2368 106) 110),Z3521⟩,⟨Z400,Z1530,Z2624,Z3820⟩,⟨(R (R Z666 u69 69) u79 79),Z1811,(R Z2882 u52 52),(R (R Z666 u69 69) u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2024,Z3251,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z149,(R (R Z1311 u28 28) u58 58),(R u15 Z2392 15),Z3617⟩,⟨Z460,(R u15 Z1573 15),Z2692,Z3866⟩,⟨(R u15 Z740 15),(R Z1869 u108 108),(R u57 Z2927 57),(R u15 Z740 15)⟩,⟨(R u21 Z1078 21),Z2052,(R Z3315 u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨Z183,(R u92 (R u91 Z1426 91) 92),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3665⟩,⟨(R u106 Z503 106),Z1642,Z2795,Z3944⟩,⟨(R Z827 u79 79),(R u110 (R u101 Z1933 101) 110),(R u121 (R u91 Z3038 91) 121),(R Z827 u79 79)⟩,⟨(R u21 Z1142 21),(R u106 Z2152 106),Z3351,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1200,(R u110 (R u101 Z2304 101) 110),Z3495⟩,⟨(R u15 Z305 15),Z1510,Z2586,Z3764⟩,⟨(R (R Z587 u16 16) u44 44),Z1774,Z2841,(R (R Z587 u16 16) u44 44)⟩,⟨Z943,(R u101 Z1996 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z943⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R u110 (R u106 Z2374 106) 110),Z3545⟩,⟨Z404,Z1540,Z2644,Z3825⟩,⟨Z677,Z1818,Z2899,Z677⟩,⟨(R u92 Z1029 92),Z2031,Z3260,(R u92 Z1029 92)⟩⟩,⟨⟨Z156,(R u92 Z1325 92),(R u15 Z2401 15),Z3632⟩,⟨Z471,(R u91 Z1586 91),Z2764,Z3875⟩,⟨(R (R u15 Z748 15) u16 16),(R u37 Z1879 37),(R u121 Z2936 121),(R (R u15 Z748 15) u16 16)⟩,⟨Z1102,Z2056,Z3319,Z1102⟩⟩,⟨⟨Z188,Z1447,(R u110 Z2477 110),Z3689⟩,⟨Z512,Z1712,(R Z2803 u117 117),(R (R Z4076 u60 60) u124 124)⟩,⟨Z897,(R u110 (R u101 Z1939 101) 110),Z3105,Z897⟩,⟨(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3399,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1206,(R u101 Z2317 101),Z3508⟩,⟨(R Z323 u5 5),Z1514,(R Z2592 u122 122),Z3780⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1796,Z2851,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u91 Z971 91),(R u101 Z2000 101),Z3193,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2383,Z3568⟩,⟨(R u1 Z411 1),Z1550,Z2676,Z3829⟩,⟨(R (R Z697 u16 16) u46 46),(R (R Z1844 u44 44) u52 52),Z2908,(R (R Z697 u16 16) u46 46)⟩,⟨(R u21 Z1044 21),Z2044,Z3292,(R u21 Z1044 21)⟩⟩,⟨⟨Z161,(R u92 (R u91 Z1372 91) 92),Z2414,Z3645⟩,⟨Z486,Z1606,Z2770,Z3879⟩,⟨Z817,(R u101 Z1895 101),(R u121 Z2940 121),Z817⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),Z3325,(R u85 Z1106 85)⟩⟩,⟨⟨Z247,Z1470,(R u121 Z2516 121),Z3719⟩,⟨(R u15 Z519 15),(R (R Z1737 u33 33) u42 42),Z2813,(R (R Z4130 u60 60) u124 124)⟩,⟨Z903,(R u37 Z1959 37),(R u57 Z3117 57),Z903⟩,⟨(R u85 Z1171 85),(R Z2196 u59 59),Z3433,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
