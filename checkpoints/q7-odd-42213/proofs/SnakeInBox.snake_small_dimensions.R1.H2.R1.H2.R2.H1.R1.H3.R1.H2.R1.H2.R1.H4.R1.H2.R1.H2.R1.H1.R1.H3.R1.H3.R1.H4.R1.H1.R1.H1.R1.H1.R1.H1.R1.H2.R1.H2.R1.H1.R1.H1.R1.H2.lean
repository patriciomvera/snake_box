import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654083887216) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 141303419347177)) (node (lf 110512261111941) (lf 1466419) (lf 1843401) (lf 69826371108926)) (node (lf 10256777044238822162438) (lf 4228341787) (lf 436900847076114464) (lf 3227955)) (node (lf 1351717) (lf 113812943986823) (lf 8855486620552901755048) (lf 131951596797976))) (node (node (lf 11074084997) (lf 4094009381) (lf 132505178595529) (lf 67076786634802)) (node (lf 113811198713999) (lf 32988906012708) (lf 14967087323) (lf 141304358904033)) (node (lf 13745439023113) (lf 8389107765) (lf 59930162274341) (lf 3342663)) (node (lf 125905424130181) (lf 43985364631620) (lf 132507057823949) (lf 131953475846196))) (node (node (lf 11208302727) (lf 4228259887) (lf 6107586579) (lf 8523833403)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 16980386013) (lf 3326211)) (node (lf 4093911067) (lf 17114325179) (lf 60480052543558) (lf 3162467)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 69826572574767) (lf 1867876))) (node (node (lf 40133852209157) (lf 8781505959783715618958) (lf 52232641470535) (lf 139105067180253)) (node (lf 99516071190675) (lf 101717107974313) (lf 140202833862863) (lf 3211559)) (node (lf 10403111055) (lf 13758931077) (lf 128108608659657) (lf 3187075)) (node (lf 26940786663433) (lf 6376005711) (lf 1080995317645164718) (lf 136353804124246)))) (node (node (node (lf 1204357) (lf 385069) (lf 62128917192783) (lf 9445818464107210014928)) (node (lf 7379454317793767399558) (lf 3959873587) (lf 1646745) (lf 140204578824383)) (node (lf 12282175639) (lf 16845873339) (lf 17248821471) (lf 3277119)) (node (lf 55528894308389) (lf 118211393151111) (lf 1941613) (lf 100066832859176))) (node (node (lf 11074183301) (lf 11879686309) (lf 132505178579145) (lf 1859795)) (node (lf 26940249612297) (lf 103916265447603) (lf 16846119067) (lf 1157564759124410592)) (node (lf 17593863946260) (lf 139100905971885) (lf 59380406452260) (lf 3260747)) (node (lf 810742502202318980) (lf 13490512069) (lf 132507057627309) (lf 1490998))) (node (node (lf 11208417415) (lf 7449468967) (lf 1728659) (lf 17114816731)) (node (lf 14161207443) (lf 34088551759894) (lf 53332690034775) (lf 3195149)) (node (lf 4093911053) (lf 17114325167) (lf 131407277777095) (lf 3178861)) (node (lf 100616656707719) (lf 3984911095072614285324) (lf 13503584177088541343790) (lf 2064508))) (node (node (lf 40134926016521) (lf 62125695672361) (lf 51682885648454) (lf 1153060609606910172)) (node (lf 12147925125) (lf 136901614297257) (lf 17114587355) (lf 3162411)) (node (lf 999903581619568790) (lf 1630279) (lf 132506789404841) (lf 117657408552976)) (node (lf 26391030841352) (lf 5302181903) (lf 62129856946257) (lf 131956428636256)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 62128917192781) (lf 9445818464106941382832)) (node (lf 95117487743109) (lf 12550840499) (lf 1117015867253129368) (lf 1153061709118423230)) (node (lf 14429642899) (lf 16845856923) (lf 1859683) (lf 3178821)) (node (lf 10773132750418941878276) (lf 963883583378350214) (lf 68727060930637) (lf 125355600674856))) (node (node (lf 2617319431) (lf 12684992677) (lf 132505178546321) (lf 2039929)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 6510321755) (lf 3162371)) (node (lf 12416393353) (lf 138551150149804) (lf 1062977070778040516) (lf 3211601)) (node (lf 56628003282983) (lf 1695949) (lf 139104127393965) (lf 126456051843126))) (node (node (lf 1122313) (lf 11879702695) (lf 1728709) (lf 2072701)) (node (lf 1677893651) (lf 101717107859607) (lf 69825498701903) (lf 3211543)) (node (lf 6241624085) (lf 55530236715013) (lf 131407143297191) (lf 3162479)) (node (lf 127005338427527) (lf 15906480325) (lf 132507192058031) (lf 126457259802696))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 14967038151) (lf 1153060608667254972)) (node (lf 47830433718291) (lf 136901614182553) (lf 17114587343) (lf 3309867)) (node (lf 1318945) (lf 47833655336967) (lf 132506789388489) (lf 92369177608216)) (node (lf 92919941079177) (lf 14027448519) (lf 62129789829200) (lf 136354743648356)))) (node (node (node (lf 4630683653) (lf 1417261) (lf 62127843385361) (lf 1007667)) (node (lf 1216014783430647814) (lf 12550824083) (lf 6376087635) (lf 141304359002353)) (node (lf 14429905047) (lf 68723570860085) (lf 15436906723) (lf 3342661)) (node (lf 95119098552453) (lf 44535120453701) (lf 13429734148748914294828) (lf 138549740404776))) (node (node (lf 4764917767) (lf 15906349229) (lf 8855446076609772716176) (lf 8523849851)) (node (lf 1204243) (lf 846776247694688404) (lf 8389402717) (lf 3252619)) (node (lf 14698111123) (lf 1432179320012849198) (lf 1062977070777794724) (lf 3277139)) (node (lf 56628540203047) (lf 1679437) (lf 69826572574823) (lf 139650191573046))) (node (node (lf 40134925950983) (lf 11745419407) (lf 1613973) (lf 68726725247036)) (node (lf 3556974613) (lf 855785096552530070) (lf 12913288357932669026382) (lf 3326231)) (node (lf 414364152811913228) (lf 125907840344261) (lf 1071984270166769830) (lf 3285391)) (node (lf 1035927981531652230) (lf 15906480269) (lf 140203773452495) (lf 123159664394326))) (node (node (lf 110512261111943) (lf 132503030833321) (lf 1843415) (lf 69826438225983)) (node (lf 47832446984211) (lf 1531963) (lf 53332690051105) (lf 3244337)) (node (lf 53328528744465) (lf 12027664488512367419398) (lf 136905372803273) (lf 117657945423896)) (node (lf 97318121808009) (lf 16040714439) (lf 132507192107241) (lf 138553901154406))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 1712209) (lf 141303419347121)) (node (lf 92919001391241) (lf 3691421747) (lf 2040033) (lf 141304358985967)) (node (lf 10268893331) (lf 8254906427) (lf 53332622934048) (lf 3277107)) (node (lf 29140078370853) (lf 127008023060679) (lf 9150634525732254580904) (lf 136349643374616))) (node (node (lf 13221568645) (lf 7315234853) (lf 132506252353743) (lf 2056419)) (node (lf 11745222791) (lf 32988906012692) (lf 16846135515) (lf 141304224751857)) (node (lf 18143619768329) (lf 8389107757) (lf 59380406698052) (lf 3162443)) (node (lf 99517413499013) (lf 40136872591368) (lf 132507057823917) (lf 136351522422836))) (node (node (lf 13355786375) (lf 7449485359) (lf 1522266157846519826) (lf 17114833147)) (node (lf 10134659219) (lf 34088551858214) (lf 16980353229) (lf 3350935)) (node (lf 2214764557) (lf 12819292335) (lf 60480052543526) (lf 3195235)) (node (lf 100617059377319) (lf 7315497029) (lf 69826438291535) (lf 1884262))) (node (node (lf 40134925950981) (lf 1450033) (lf 52232641470487) (lf 139105067180221)) (node (lf 12147925139) (lf 101717107974297) (lf 15101321423) (lf 3227943)) (node (lf 12819030159) (lf 125907840311429) (lf 128108608659625) (lf 3219847)) (node (lf 26940786647049) (lf 7449747535) (lf 1144046262788145326) (lf 138552827412566)))) (node (node (node (lf 1204359) (lf 483373) (lf 53331750412305) (lf 9445818464107210014896)) (node (lf 7379454317793767399556) (lf 3691405331) (lf 2039961) (lf 140203773386943)) (node (lf 100615582834823) (lf 12819325083) (lf 17248821457) (lf 3309887)) (node (lf 55528088969221) (lf 127007486173319) (lf 68727060930661) (lf 1376296))) (node (node (lf 13221798021) (lf 12685025453) (lf 132506252353741) (lf 1859763)) (node (lf 2951623176328392572936) (lf 103916265447589) (lf 9224371956933029675162) (lf 1157564759124345056)) (node (lf 13745371906056) (lf 103916332548268) (lf 130307497681061) (lf 3293515)) (node (lf 1026915284316102788) (lf 13490512009) (lf 139104127590605) (lf 109963377180726))) (node (node (lf 13355901063) (lf 4228243471) (lf 14698602707) (lf 17114816699)) (node (lf 14161240211) (lf 101717107957927) (lf 69825498701915) (lf 3244301)) (node (lf 6241394701) (lf 1613893) (lf 131407277777063) (lf 3195245)) (node (lf 127005875314855) (lf 14027432133) (lf 13503584176538181550126) (lf 2080894))) (node (node (lf 40134926082057) (lf 62125695639569) (lf 51682885648406) (lf 1153060609606910140)) (node (lf 810731505810817156) (lf 136901614297241) (lf 140202699579599) (lf 3195179)) (node (lf 999903581619568782) (lf 47834058006599) (lf 136904835915945) (lf 131951059927056)) (node (lf 26391030824968) (lf 7449862223) (lf 62129856946225) (lf 136354475212896)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 53331750395921) (lf 9445818463007429755056)) (node (lf 112709673787525) (lf 12148170899) (lf 1794139) (lf 1153061708313116862)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 6913040483) (lf 3195205)) (node (lf 10773348923201055662084) (lf 1035941177416278150) (lf 68727060930605) (lf 126455112319016))) (node (node (lf 4764803079) (lf 11611185293) (lf 132506252353681) (lf 17249018041)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 8389369947) (lf 3187075)) (node (lf 6789122479188201341064) (lf 1564735) (lf 1062977070778040484) (lf 3244369)) (node (lf 30239321546759) (lf 1794253) (lf 1080994217999302828) (lf 131953610063926))) (node (node (lf 13745036271623) (lf 12819243183) (lf 14161584277) (lf 68727664902236)) (node (lf 29138736029715) (lf 100617327796375) (lf 69825364451415) (lf 3227927)) (node (lf 414348759649124364) (lf 1459208065542299652) (lf 1071984270166999238) (lf 3211631)) (node (lf 127005875298439) (lf 13758931085) (lf 140203907735759) (lf 131954818023496))) (node (node (lf 92918464454791) (lf 132503030849705) (lf 14430036119) (lf 2089087)) (node (lf 30238247673863) (lf 1116994424628740248) (lf 9371954918371161194702) (lf 3326251)) (node (lf 2214797329) (lf 56629748359175) (lf 132506789388457) (lf 100065759117336)) (node (lf 101716705222823) (lf 14966989007) (lf 62129789829168) (lf 139653278580836)))) (node (node (node (lf 4630814725) (lf 3288703013) (lf 62128917192721) (lf 811091)) (node (lf 9731956871) (lf 1482805) (lf 8255168603) (lf 141304359002337)) (node (lf 118209782145159) (lf 8389107771) (lf 1876069) (lf 3162439)) (node (lf 125905692598437) (lf 40136939708425) (lf 13429788193594314162220) (lf 139649252048936))) (node (node (lf 4765048839) (lf 15906218125) (lf 1728595) (lf 8389615707)) (node (lf 1543675923) (lf 846777897163456660) (lf 8389369933) (lf 3260675)) (node (lf 14698373275) (lf 1432213954964701230) (lf 1892455) (lf 3211615)) (node (lf 56628540137479) (lf 5436448837) (lf 62129856897103) (lf 1638472))) (node (node (lf 13745036271621) (lf 16040452263) (lf 14832672917) (lf 141304224768237)) (node (lf 29138736029701) (lf 828762948696850582) (lf 12913288357382577635406) (lf 3178789)) (node (lf 10805764239) (lf 15369576645) (lf 1071983720075411622) (lf 3309935)) (node (lf 1384489) (lf 8707854109071898083468) (lf 140203773452463) (lf 125358687682646))) (node (node (lf 84122371432581) (lf 132503030833297) (lf 1761481) (lf 69827176546398)) (node (lf 47832446984199) (lf 4228358203) (lf 53332689952801) (lf 3309873)) (node (lf 10805780625) (lf 12027736546106405347334) (lf 136905372803241) (lf 123155503644696)) (node (lf 101716168319113) (lf 13893165199) (lf 141303419363565) (lf 139653412798566))))) (node (node (node (node (node (lf 141838207991812) (lf 139654889193596) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123400) (lf 53331750412361) (lf 141303419314385)) (node (lf 110512261177481) (lf 3959857203) (lf 1843353) (lf 141304358887615)) (node (lf 100615582834835) (lf 12819341499) (lf 53332622835744) (lf 3309885)) (node (lf 55528357437477) (lf 127007083520135) (lf 9150666052579047833768) (lf 138548666662936))) (node (node (lf 11074117765) (lf 7315365933) (lf 123709085573265) (lf 2056403)) (node (lf 13892706439) (lf 29140413874196) (lf 14832853147) (lf 141304224751841)) (node (lf 18143619751945) (lf 11658900734477227950124) (lf 59380406698020) (lf 3195211)) (node (lf 125906229502117) (lf 43985364631560) (lf 139104396091597) (lf 138550545711156))) (node (node (lf 11208351879) (lf 4228243495) (lf 1761491) (lf 16980599003)) (node (lf 10403094675) (lf 34088551858198) (lf 1135030266232520908) (lf 3178761)) (node (lf 4093911061) (lf 140200551833775) (lf 56631426072614) (lf 3309923)) (node (lf 96218610196615) (lf 5167947789) (lf 69826438291503) (lf 1966192))) (node (node (lf 22541666230281) (lf 26941189333009) (lf 47834326425623) (lf 141304224653501)) (node (lf 99516071190661) (lf 136901614297269) (lf 17114603743) (lf 3309863)) (node (lf 855771900466610318) (lf 15369543813) (lf 136905372803303) (lf 83572547584016)) (node (lf 26391030841380) (lf 6375989319) (lf 1144045712428351662) (lf 125359358771296)))) (node (node (node (lf 9798992004) (lf 483375) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 1155085) (lf 11289668611578937106450) (lf 16711950489) (lf 1153061709118554334)) (node (lf 118209782161559) (lf 16845889723) (lf 17248821409) (lf 3326271)) (node (lf 55528894341157) (lf 127008023044231) (lf 62129722662989) (lf 117659019165736))) (node (node (lf 7231862348606289805445) (lf 11879686285) (lf 123709085556881) (lf 1728691)) (node (lf 6493974569610265067656) (lf 103916265447573) (lf 1810525) (lf 1157564758855909600)) (node (lf 17593863946248) (lf 138551150198964) (lf 130307766132901) (lf 3342667)) (node (lf 1368103) (lf 8560226109437932765320) (lf 139104127590573) (lf 117659958689846))) (node (node (lf 13356032135) (lf 7449600047) (lf 14430134419) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 53332690001999) (lf 3211535)) (node (lf 6241624097) (lf 55530505183301) (lf 128108608413863) (lf 3309933)) (node (lf 127004935774343) (lf 15906513101) (lf 140203907735783) (lf 117661166649416))) (node (node (lf 79790579942186610048679940) (lf 11215841098488869093392) (lf 47834259308566) (lf 1153060609606779068)) (node (lf 1237015) (lf 101716973658265) (lf 14967038159) (lf 3244331)) (node (lf 999903581619536014) (lf 56630151028807) (lf 128108608430249) (lf 138548129792016)) (node (lf 97318121824421) (lf 7449731087) (lf 62129856716849) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 62128917192777) (lf 1007715)) (node (lf 112711552868493) (lf 12550856883) (lf 6376104027) (lf 1148555359906676926)) (node (lf 12282159239) (lf 1548349) (lf 194620404039779) (lf 3227973)) (node (lf 10773348927599370608644) (lf 1035945575865442438) (lf 68726792429645) (lf 131952670539816))) (node (node (lf 1543626759) (lf 15906218149) (lf 8855446076609906966728) (lf 140754200363192)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 68725987057741) (lf 3195139)) (node (lf 1269787) (lf 69823216705591) (lf 1044961022799544484) (lf 3293521)) (node (lf 56628540153895) (lf 1794255) (lf 1135039063399170220) (lf 136351656640566))) (node (node (lf 22541666164743) (lf 16040468655) (lf 1810629) (lf 68727664902204)) (node (lf 3556941843) (lf 105015642742935) (lf 69825364418639) (lf 3277079)) (node (lf 414364153214615572) (lf 1459221259950268420) (lf 1071984270166999206) (lf 3244399)) (node (lf 819750800968704134) (lf 15906611405) (lf 140203907735727) (lf 136352864600136))) (node (node (lf 110510650499207) (lf 132503030849681) (lf 118211661586583) (lf 69827243663455)) (node (lf 47830433718279) (lf 1116994424628641944) (lf 1843297) (lf 3178801)) (node (lf 6509830169) (lf 56630687948871) (lf 136904835899561) (lf 1245208)) (node (lf 128104984289447) (lf 16040730831) (lf 62129789599792) (lf 131956831289446)))) (node (node (node (lf 2508919334607006007301) (lf 4094042157) (lf 101553901283135817486237712) (lf 811059)) (node (lf 11745239183) (lf 33538661834789) (lf 6376087579) (lf 141304358969585)) (node (lf 1253401) (lf 4094074925) (lf 59930162520101) (lf 3211591)) (node (lf 99517145063557) (lf 44535120453641) (lf 13429788191944442740780) (lf 1474612))) (node (node (lf 9597689991) (lf 1433647) (lf 6107619411) (lf 8389615675)) (node (lf 3422724115) (lf 1499191) (lf 16980353243) (lf 3293443)) (node (lf 119859250946194) (lf 12819325111) (lf 56631493189671) (lf 3293535)) (node (lf 10846928735012546469894) (lf 6241787981) (lf 62129856897071) (lf 1753174))) (node (node (lf 40133315338245) (lf 16040583343) (lf 120960373522580) (lf 141304224768221)) (node (lf 3556941829) (lf 855785096552431766) (lf 140202833862875) (lf 3227941)) (node (lf 12819112087) (lf 125907571875973) (lf 132506789404901) (lf 3342703)) (node (lf 26940786663461) (lf 1695823) (lf 131407143362735) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 132503030800529) (lf 2040023) (lf 69827176546366)) (node (lf 10256632912558071889926) (lf 4094124083) (lf 53332555735073) (lf 3326257)) (node (lf 15100813457) (lf 12027736550504854511622) (lf 132506789159081) (lf 125354526933016)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 132507192074417) (lf 136355548954736))))) (node (node (node (node (lf 1106053) (lf 8560118009301034107016) (lf 62127843434569) (lf 141303419314353)) (node (lf 7379454317793297612932) (lf 3557187603) (lf 2040009) (lf 140204578824415)) (node (lf 10268893319) (lf 12685107355) (lf 53332488618016) (lf 3211583)) (node (lf 29139809902597) (lf 127008023109831) (lf 9150666052578913616040) (lf 139648178307096))) (node (node (lf 13221601413) (lf 3984766962290204639244) (lf 132505178595473) (lf 2056371)) (node (lf 13892968591) (lf 32988905898004) (lf 14967070875) (lf 141304224686305)) (node (lf 144128933447761928) (lf 139100906021045) (lf 55531914428452) (lf 3244363)) (node (lf 125906229436549) (lf 43985364615176) (lf 139104396091565) (lf 139650057355316))) (node (node (lf 13355835527) (lf 3154436111) (lf 1794259) (lf 16980598971)) (node (lf 14161191059) (lf 30239925518358) (lf 1826911) (lf 3211529)) (node (lf 6241394709) (lf 17114325175) (lf 60480052314150) (lf 3342691)) (node (lf 127005338443943) (lf 7315628109) (lf 13503521126143398363182) (lf 2031736))) (node (node (lf 40133852274697) (lf 62125695688745) (lf 52232641372183) (lf 141304224522429)) (node (lf 12147957909) (lf 101717107875993) (lf 14967070935) (lf 3326247)) (node (lf 999887088542466190) (lf 1026932878649892996) (lf 132506789404873) (lf 1179664)) (node (lf 22542538801160) (lf 7449731143) (lf 1974385) (lf 126458870415456)))) (node (node (node (lf 1089541) (lf 163831125229612) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 9887797121270329483268) (lf 12282405043) (lf 16711753881) (lf 1153061709118554302)) (node (lf 12282159251) (lf 12550824091) (lf 9445746397716005126304) (lf 3350935)) (node (lf 55528894275589) (lf 1035945575865450695) (lf 62129722662957) (lf 123156577386536))) (node (node (lf 1543577607) (lf 15906250925) (lf 132505178579089) (lf 137454121795762)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 68725987057755) (lf 1157563659344281824)) (node (lf 17593863929864) (lf 138551150198956) (lf 130307497435301) (lf 3178833)) (node (lf 30239724216359) (lf 181425459019852) (lf 130307497500845) (lf 123157516910646))) (node (node (lf 7305658333200028598407) (lf 4058562945784431820814) (lf 1810643) (lf 1144052860663316666)) (node (lf 1220629) (lf 105015777091735) (lf 69825498701911) (lf 3178773)) (node (lf 6241296397) (lf 42336097181701) (lf 127008828350631) (lf 3342701)) (node (lf 127005875364007) (lf 14027432077) (lf 132507192058063) (lf 123158724870216))) (node (node (lf 79791760605864921497911300) (lf 11216124826914795126800) (lf 51682885550102) (lf 1139548160517701820)) (node (lf 30238247673875) (lf 136901614280873) (lf 17114587351) (lf 3260715)) (node (lf 999903581216882830) (lf 56630687899719) (lf 136905372803301) (lf 139647641436176)) (node (lf 101716168335525) (lf 4058707078566841466894) (lf 62129722499121) (lf 139653010145376)))) (node (node (node (lf 2483200005) (lf 12483674284) (lf 53331750363153) (lf 1007699)) (node (lf 112161729912964) (lf 12282388627) (lf 6241869907) (lf 141304359002361)) (node (lf 14429642887) (lf 4094124085) (lf 15504023779) (lf 3293509)) (node (lf 99517413531813) (lf 1646665) (lf 68726792429613) (lf 136350717116456))) (node (node (lf 2617434119) (lf 12684992653) (lf 8855446076609906933904) (lf 2056315)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 6510321741) (lf 3227907)) (node (lf 12550627475) (lf 69823216672815) (lf 1062975421309026468) (lf 3162451)) (node (lf 56627600613383) (lf 14631420108) (lf 1957999) (lf 138550679928886))) (node (node (lf 40133852209159) (lf 12819226791) (lf 1810581) (lf 68727664771132)) (node (lf 1677893637) (lf 855785096552530086) (lf 12913153249393756520526) (lf 3293463)) (node (lf 414364153214615564) (lf 13758963909) (lf 1044962122311188646) (lf 3260783)) (node (lf 1035923583082487942) (lf 14832738445) (lf 132507191861423) (lf 139651399532616))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 999917328870719638) (lf 69827243532351)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 53332690051153) (lf 3211569)) (node (lf 6509830161) (lf 56630687883271) (lf 128108474212521) (lf 109961363914776)) (node (lf 101716705222821) (lf 14966972615) (lf 62129655382064) (lf 136354877866086)))) (node (node (node (lf 9463472261) (lf 7315267629) (lf 101553901350691461298487312) (lf 679987)) (node (lf 13892722831) (lf 33538661720085) (lf 4501428942933745877018) (lf 141304358969569)) (node (lf 18143619768341) (lf 68723570810925) (lf 55531981545509) (lf 3227975)) (node (lf 125906229469349) (lf 44535120437257) (lf 139104396091621) (lf 123157382692916))) (node (node (lf 10134560903) (lf 3288719399) (lf 5839151123) (lf 8523833435)) (node (lf 5570207763) (lf 30239992635415) (lf 15101305037) (lf 3318163)) (node (lf 2214813717) (lf 140200551866551) (lf 61029808136231) (lf 3318163)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 69826572574799) (lf 1835104))) (node (node (lf 22541666164741) (lf 16040452239) (lf 1761367) (lf 141304224768189)) (node (lf 10182836929063844724740) (lf 855784546461073558) (lf 15101321435) (lf 3309861)) (node (lf 14966595727) (lf 15369609413) (lf 136904835916005) (lf 3252619)) (node (lf 22542605918217) (lf 5436465223) (lf 140203773255855) (lf 131955757547606))) (node (node (lf 92919001325701) (lf 1080961229026328744) (lf 1761433) (lf 69827176415294)) (node (lf 10256777027746147745798) (lf 4228341811) (lf 53332622934096) (lf 3195187)) (node (lf 123156108083344) (lf 127007486189767) (lf 9150666052579048063176) (lf 126454038577176)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 132507191877809) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a2403c36f08d1 0xb62404c375099a 0x18e433f480b851e 0x203e30b867e901b) (w 0xb0a408c36f08dd 0x64c1078337035e 0x1acc35c86db0dda 0x204e00286b10d6e)) (q (w 0x19f240ac62b0aa9 0x19c09648178b72 0x206e30c82c49033 0xb1240ec61f08d5) (w 0x190c334481f8506 0xa5c14a813c9043 0x1a9635287be9047 0x1502412c2ed0f15))) (q (q (w 0x121c3dd48278a26 0x1f22415c7c71053 0x2082416c7cb0d2e 0x1f2c3e287c10b3e) (w 0x1d8c392482f8f92 0x20ce321866c9063 0x1a6c32183290cd9 0x20de1a48216906b)) (q (w 0xb7241cc82d0f8d 0xd1c16c483b868e 0x20fe24487ba907b 0x21063c582e70f51) (w 0x20f43d448438eea 0x185c33d48458f96 0x1dd2424c469108f 0x190c335484b904a)))) (q (q (q (w 0x213e34d8832909b 0x85a428c6d101f9 0x1b4407f4853832e 0x92c12382c281ff) (w 0x92e14182a4848f 0x1b4625685890cdd 0x1b5a42ac59f0ce1 0x20943ce46bf8d7e)) (q (w 0x209607387a08daf 0xebc378873f0e55 0x175410b4857841e 0x38c14982b490b3) (w 0x2176071800c90b7 0xfa61f483ed1091 0x1bca1f6c33305b1 0x149a379c20f0d86))) (q (q (w 0x191c10b485f8c3a 0x1b4e3af86d290c3 0x141236cc6c30db1 0xa5c0064863899e) (w 0x219e0e5855890cb 0x85a434c1c305b9 0x1a5c31a433f867e 0x21b6177863490d7)) (q (w 0x19fa437c5890ce1 0x1bc410748718c7e 0x21ce2dc86808de3 0x195a43ac3f90bc9) (w 0x217243bc4b90642 0xa0c151485d81d2 0x21ee1ea83b690f3 0x195a43ec4a30989))))) (q (q (q (q (w 0x624150487f8c72 0xfdc25384f29103 0x14d2253c16d02ca 0x1934317488386b6) (w 0x221e06782a6910b 0xa8a444c6190cad 0xccc161488b8c3e 0x223e2678468911b)) (q (w 0x133c448c4150a09 0xebc41887529127 0x13fa44bc5c7112b 0x10ec4474899895a) (w 0x227614182c29137 0x1ada44fc6430d19 0x1437688a18ebe 0x14d411a85b49147))) (q (q (w 0xca410b48a58a62 0x18b4333845c914f 0x792454c2b70576 0x12b422e48ab8312) (w 0x229e19388a6915b 0x1c9a253c171094d 0x22861d780051142 0x22be16c882302dd)) (q (w 0xada458c4b90a0d 0x6b416348b390a6 0x22de1b288a4916b 0xa8245cc58b0bed) (w 0x185429248bb8506 0x22fe14782b6917b 0x14c2460c291042d 0x62429348c38b56)))) (q (q (q (w 0x1b0636186c0918b 0x85a361c2930199 0xadc15a833d0462 0x18ba463c28f1016) (w 0xa5410b48c9852a 0x233620a85069197 0x182c1f885a9076d 0x3dc16445a98c22)) (q (w 0x18441178608919f 0x11c6238869291a3 0x1ea2469c47d0f79 0x1a4c19982cd119e) (w 0x1340d6839107ee 0x121c31a88d308be 0x752467c54d0aa2 0x1dd246ac25103e6))) (q (q (w 0x192c10b48cf919e 0x236620a83a491af 0x1ac1d248db80d6 0x237e1b488da91bb) (w 0xb1a470c0f708dd 0x239607b88e38506 0x1ecc473c4cf11c1 0xfc430887c491d3)) (q (w 0x1e2a475c4870722 0x944475882b11be 0x237e026863103aa 0x1e2a475c5930ca9) (w 0xda4318882b11b6 0x129e27a84a691db 0x36425c832102a9 0xfdc253816f026a)))))) (q (q (q (q (q (w 0x1e74243839107f6 0x237c16682d105ca 0x4d62a68551009a 0x1ea20aac0d9025d) (w 0x238626784a791c2 0x23843dc88e50f4d 0x4d40e582ef0f4f 0x11f40d683690f7a)) (q (w 0x4b209ac8cf0eea 0x4d431a48e181da 0x1adc00241358a9a 0x19409646b78d72) (w 0x112e22588848d73 0x1832442c06b0745 0x3b409448e58b12 0x23c61e1865291df))) (q (q (w 0x23ce0e788cb05b1 0x18ba47ac28f0565 0x85c4798295061a 0xa4c00648f7839e) (w 0x23ee0e3821691f3 0x83a47ec3330cf9 0xb9445f48a39146 0x240620a83a091ff)) (q (w 0xb0a376c6ed041d 0x185429149038c3a 0x241e0b8812e920b 0x23e2393c727075d) (w 0x23e615d82b5033a 0x22ce31383091165 0x85c0ea86471191 0x1844468825103e6)))) (q (q (q (w 0x1e2c46d87c483e7 0xa415a49098f76 0x243601080869217 0x23d2487c2310569) (w 0xb94405491185ca 0x24562d685329227 0x1248bc6190cfd 0x140a358c6b30d62)) (q (w 0x3dc23646b382ea 0x246e076846e9233 0x247607683331225 0x192448fc4e90d29) (w 0x248e079812c9243 0x6040c485350f81 0x249e14a8312924b 0xb22494c6430d1d))) (q (q (w 0x11f446f492b8666 0x15440e381cf11bf 0xcaa496c54d0eea 0x19b433483070472) (w 0x4ba497c62f089e 0x23643e2493180c2 0x1ac1c883f10c22 0x18c4415878b090e)) (q (w 0x13422f877506d2 0x2422499c5510a9a 0x23b43ba4909890e 0x245445587c091db) (w 0x98c13f87a10452 0x1894497816e9157 0xb440d688ab03e6 0x22ae0ea82cd0596))))) (q (q (q (q (w 0x1e6c3ca889b03e5 0xfec1f883f71156 0x24a422f83690722 0x121c02681d5059a) (w 0x24b40ea82e50a9e 0x15442a68635009a 0x1e9a0f9c8ed1266 0xda41c883f7113e)) (q (w 0x72c177848708be 0x154402681ad03e6 0x234c2a686350eea 0x11bc48e880e83e7) (w 0x1ef23d3c4cf111e 0x12f41db489b899e 0x226a476c4c31157 0x1a8c484489b88fa))) (q (q (w 0x72c3ba81f306d2 0x1ef41b484a6923b 0x1eea253c89b0706 0x1a8c0ba87c51122) (w 0x7cc48e84a71136 0x7cc328882d0eea 0x133c25686b283e7 0x1174011800c894f)) (q (w 0xadc103862d0526 0x217447c81970456 0x226e224800c905b 0x217415b862f033a) (w 0xed4262882d1182 0x11f424383910762 0x71c17788f91166 0x13442e854f0a9a)))) (q (q (q (w 0x11b430f82c68a9f 0x14d2459c0f7105b 0x7cc19748c186ca 0x11b247cc2150422) (w 0x18cc46f491d8c3e 0x237e3ba85510a9a 0xa4c22e802b0019 0x237c15a82bb0c5a)) (q (w 0x7cc2a7804d10ba 0x131447c81cf09ea 0xed41d884f503e6 0x134243847d0722) (w 0x23e6035812c91bf 0x1a543de87a70f95 0xfdc10b8309060a 0x8c423e84870722))) (q (q (w 0xb9414788ff056a 0x21742a788df03aa 0x154402684f506d2 0xc24197454f83e6) (w 0xd1c34a47a78472 0x23fe0c481e691bf 0xa8a496c34b1201 0xc84151492f9112)) (q (w 0x1dd43e4893381b2 0x24d63d4828303e6 0x13fa49bc2831265 0xda448d4939899e) (w 0x24ee25685069237 0x223a49ec0d90251 0x18e443b493f8c3e 0x250e26785029283))))))) (q (q (q (q (q (q (w 0x1d9c4a2c4170a09 0x25264a087ca928f 0x24224a5c1750ee9 0x1dd44a4869d06d2) (w 0x552484c9350396 0x1f220aac06b02ea 0x4ba484c1f31212 0x1ac47f493580d6)) (q (w 0x1e34267879a9293 0x112414b862e929b 0x254621e888e929f 0x153e2a789090f39) (w 0x1e2a484c3410d29 0x25563d489538396 0x7cc2a781350f91 0x1ec05741358916))) (q (q (w 0x153e04180b483e7 0x2d4059807b012d 0x162c329495782f6 0x256e247839092b3) (w 0xc3e188830f0c5d 0xc461d788310e75 0x192c484483189b6 0x257630b84689213)) (q (w 0x153a4afc231065d 0x84c198454f84fa 0xfdc4ad432d865a 0x1fba198c4710d26) (w 0xbc40ea4471891a 0xcc412b863505d6 0x1fba178c04d08e2 0x4d417888cf0906)))) (q (q (q (w 0x18d2178c54d0aa2 0x1ac0f4433185ca 0x123606c82a288e3 0x1efa467c5890a65) (w 0x4d417887cb0d3e 0x1a7e30e852485e3 0x186c2a0495b854a 0xe924b1c46d12c3)) (q (w 0x27405a49658832 0x25a62dc867a92cf 0x157c4b5c5170aad 0x25be2ed821692db) (w 0x242e147890b1221 0x1a424b8c4470279 0x144c2a1497389ca 0x1c4e3b1871292eb))) (q (q (w 0xb6a4bbc0ed1089 0xaea4bcc04b009a 0xfe42f1497b8302 0x170c2e2885692fb) (w 0x260630d854492ff 0x151a4c1c5170aa9 0x39c15b4985836a 0x262631c867a930f)) (q (w 0x156a4c5c58b0ca9 0xc144af498d86d2 0xe9a4afc2b7056a 0x274130498f8832) (w 0x6b41b485569323 0x26560e782d69327 0x19c24cbc98108d9 0xd2c29349998982))))) (q (q (q (q (w 0x26762cf866a9337 0x26224cfc0430aad 0x188c34749a18b72 0x269631582b29347) (w 0xada4d3c34b074d 0x1b0400249a98c56 0x26ae31c86528d83 0x26b628b855d0aad)) (q (w 0x151a4d7c069074d 0xd1419f49b186de 0x26ce10a832e867f 0xb5a4dac1a7056d) (w 0xd1434789b784b6 0x95c16d43458c86 0xada4dcc28f1016 0xccc16e490f921e))) (q (q (w 0x17ca4dec1ad1377 0xc544bd49bf8b72 0x2706289854492f7 0x8a413f49c386de) (w 0x231e4dc88c6938b 0x229a4e3c2350ce1 0xb5a1a2c28f068a 0xd6429849c98092)) (q (w 0x145c2a949cb8b42 0x273e31c867c939b 0x1a4c34885d511ad 0xa3c084883c93a3) (w 0x242441b89d093a7 0x188c29b49d58b9a 0xd0434849d78cd2 0x6aa4ecc8d7042e)))) (q (q (q (w 0x1e9a4edc0250466 0xb8c4e946638cc6 0x242e172890a8f4f 0xfa24bbc0f712ed) (w 0x1af400243e989aa 0x1ad635a80048d7b 0x83a002c6bb0009 0x1bac10746bb8dd2)) (q (w 0x83e377820e8dd3 0xa32375c7010519 0x1bfc14646ef8e06 0x1bfe39183ae851b) (w 0xeba380c725075d 0x1cac1d747038e52 0xebe39683ae8e47 0x110a392c7390885))) (q (q (w 0x1d1c28a44438e6e 0x1cae3a185148e53 0x1452396c7450a29 0x1d8438d45158e82) (w 0x1cde3b087508e37 0x1bfa35dc7610d75 0x1d8422146ff8ec2 0x14563b085148887)) (q (w 0x1d2a364c7630d91 0x1d8c35a47398ec6 0x1ba63b186e88d6b 0x1c02146c7630519) (w 0x1d8c39547018ec6 0x1b763af86dc8e57 0x1c52371c75f0dc5 0x1d7c38f47158ebe)))))) (q (q (q (q (q (w 0x1bae3af86ea8e3f 0x123a0c7590ead 0x1d6410740058eb2 0x1c0e3ac8702841f) (w 0x1cd238bc73f0e2d 0x1cfc39e47358e7e 0x1af639f86bc8e7b 0x1c32391c73f0e45)) (q (w 0x1c3c373470d8e1e 0x1bf638786fc8dcf 0xa92387c8f305b9 0x6244ad473f8c3a) (w 0x42c082800c8e87 0x1d1e2c485368e8b 0xa823a5c1890a51 0x228a3a8c18910be))) (q (q (w 0x61c3abc287050a 0x6aa3acc2a70546 0x1d7e15b890f0042 0x155a3b0c69f0541) (w 0x10ac30447638396 0x8e433648f38b42 0xad24e9c5b312b7 0x189c325890f065e)) (q (w 0x277e19f82d893bb 0x149c10f83c310ad 0x173430549e18a4a 0xdc435b49e38ad2) (w 0x2796235846f087e 0xada4f3c10b0019 0x27ae14789e9833a 0x7aa4e9c9d30cd1)))) (q (q (q (w 0x11724f6c26b00ca 0x16dc33e49ef8696 0x27c631186370ab6 0x194a4f9c0290565) (w 0xe9a4fac5250c2a 0x104428349f7882a 0x19b4117886093f3 0x6dc45148618ce2)) (q (w 0x190c34849fb8362 0xa411a81aa93fb 0x19b431382b3056a 0x3bc35b49ff8ce2) (w 0x21c626588709403 0x280e2048411075d 0x17c224fc63f093d 0x35c0974a058b1a))) (q (q (w 0x28260da8974940f 0x1b4628386d10bed 0x1a32505c0ef1141 0x332506c5b7098e) (w 0x1b52066c44d0222 0x1672002c101000a 0x1b02226c7230e9a 0xa2c1624a0f80aa)) (q (w 0x140a509c0ef1423 0x16dc2fa4a158996 0x286630f82c4942f 0x2ca50dc6470cd9) (w 0x4440064a1d813e 0x12c450a4a1f822e 0x28861e98096942b 0x148c292818b06a5))))) (q (q (q (q (w 0x54e06881529447 0x19b2512c1b50a89 0x34435e4a2787aa 0x144c2dc85409453) (w 0x28b623d87ba9457 0xb1a517c6190585 0x190419c4a318366 0x3cc5004a338e1a)) (q (w 0xd2c06788ac9403 0x10541d3812f0a0e 0x5d42228a2d00d6 0x162c29148ad8f7a) (w 0x28de31c898a946b 0x28e619d820f0e11 0x12e43294a3b85f6 0x28fe31e8656947b))) (q (q (w 0x1af436f4a418636 0x904121867c9487 0x9041218680948b 0x2926067812e948f) (w 0xaec15c828f05e9 0x4b401b81e69497 0x1ce437b4a4d80aa 0x87c1df826f0b36)) (q (w 0x1bfc3a4859a8e73 0x294610f83bf149f 0x293a529c05f03cd 0x28bc5224a55843e) (w 0xdf2517c241047e 0x27840f385130076 0x28bc137820b0436 0x132c38086f70e3a)))) (q (q (q (w 0x171c33d49e187ca 0x296630a851314af 0x9bc52dc6bb0de9 0x297e00c852894bb) (w 0x1074397c6ff0e5d 0x298e19a82c294c3 0x298a532c21f0b35 0x1b0438c4a638512)) (q (w 0x29a600c835314cf 0x227a4c8c3431321 0xd1c4fe4a6b8d32 0x4b40f082c694db) (w 0x29c600c812e94df 0x278436083511109 0x4b405d80f3075e 0xf84530806b025e))) (q (q (w 0xe1c1db49e18996 0x144c31787d10c8a 0xa3c29184770a22 0x111408c83b90776) (w 0x29ce53087ab14a2 0x293408086d9075d 0x1bd411e826e8db3 0xca419386ff042e)) (q (w 0x1b640c0821b1496 0x4bc09680cf0176 0x474539806b081a 0xf8426388ad03b6) (w 0x10344f04a738996 0x27864568a730f76 0x1462539c4170f75 0x227c147862f0b9a)))))))) (q (q (q (q (q (q (q (w 0x1f2c22286430d32 0x1bb253ac7c50f52 0x229a17fc2ff0dd6 0x22b453a46eb84b6) (w 0x29d653989e1098e 0x16dc2e68a090f85 0x1f143e58699113e 0x29cc4f08a7514ef)) (q (w 0x140c26388ad08f6 0x324f0c1750a0e 0x1f2253ac11b0226 0x1bf41d749e193c2) (w 0x29ee04d800c94f3 0x29f6120823f0591 0x215a53fc2410585 0x132c28383e10636))) (q (q (w 0x165443f821d148a 0x1882540c6390ca6 0x1962541c5c70a26 0x2972542c597043a) (w 0x1882543ca851482 0x221420e8731051a 0x148428e80050072 0x4b40f380bb0316)) (q (w 0x54a146c29b025e 0x1cc436486b5011e 0x1ac02f8055083a 0x10741be888482a7) (w 0x1adc36087330e42 0x62c29080f31412 0x4b40f3828d01de 0x126424e865302a6)))) (q (q (q (w 0x141c1f088310c76 0xeec482865282a7 0x8fc0a9428d8b2a 0x2a14543820d0486) (w 0x54e0ba8507051a 0x2934377851d0c41 0x194c06b86b701e6 0x1cf426d863b0932)) (q (w 0x2904378820f0dda 0x4bc09680bb0536 0x2a040a9806504ca 0x22b40ba850707c2) (w 0x1f2a0a9c9e1150a 0x604525420d89de 0x54e0a986b2841f 0x1f22132c0390a89))) (q (q (w 0x144c29244db94ee 0x1b261f585408a3b 0x17c53846ef87ca 0x4b405d86c08e67) (w 0x27860f1818b025e 0x1a42132c03704c9 0x1ea4321834709de 0x1492504c7c90f96)) (q (w 0x29f40f1861d0e72 0xd4a538c12d14de 0xefc5324a778776 0x2a062e6861094cb) (w 0x79a542c5130a45 0x297a543c1c100d6 0x27845294a5f8316 0x294e3a4874f0d62))))) (q (q (q (q (w 0x2a263e488a70571 0x10143934a8b851e 0x4bc0678a8a951b 0x1bdc25b87009517) (w 0x78c545823d04de 0x14a2545c1810436 0x1ada547c3c1078e 0x19f2548c72701a2)) (q (w 0x9bc2e3820b0672 0x1c2437e875b148a 0x1c0c1d787230c2a 0x2a3c52a851d0a4a) (w 0x134424a84f91516 0x2ae0a780aa8dfb 0x2ec0c58005006a 0xd454786d8806b))) (q (q (w 0x194096812f0176 0x13dc24a84d10dfa 0x2fc221403589f2 0x46416f414f892e) (w 0xbfc1f18a828db3 0x1cdc0a7867f0cf6 0x4bc37a86410176 0x78c1378a5d025a)) (q (w 0x53e523829b0436 0x1c4c3738a8714ed 0xf8c2e387530eba 0x14a430a87330cf6) (w 0x53c526851d0a4a 0x53e2828a470e72 0x14140a7847b14e5 0x54c3d4803502ea)))) (q (q (q (w 0x3bc35a4035915a 0x9bc09686f701e6 0x53e10d81e30316 0x18743998a0b14dd) (w 0x2a3c52a85250a52 0x264055426f949a 0x3cc07786b50d9a 0x62c0a7812d025e)) (q (w 0x1254268826f03c6 0x171a04cc4f909ee 0x1adc33d875507c6 0x293407786150e66) (w 0x29c428e85250a52 0x2ae5178739029e 0x1d745328a591445 0x7744f08a530e32))) (q (q (w 0xb04438414f877a 0x3bc0a781e704de 0x105c205812d01e6 0x5d428280ab00ca) (w 0x22b401a8a2f0132 0x189c336403582a6 0x190433f40998572 0x53e34c87c48157)) (q (w 0x148a137c7c90f96 0x83426d42ff878e 0x102c1378a088817 0x117201ac8ad006a) (w 0x136e1a5840b888a 0x134428283e30cf5 0x165c10e865489ef 0x1bf648286548d9b)))))) (q (q (q (q (q (w 0x1b362cb88bd0d99 0xd60a984b90069 0x1f020a9c0551245 0x5c0f34035806a) (w 0x62c02f81ea8e27 0x1cde0ef82c68e67 0x2a442058405134d 0x4b40978037019e)) (q (w 0x1ac39981e9095a 0xd425884b7145a 0x7ac067820e8e73 0x5d439c420f825e) (w 0x22b6199867e8e73 0x83e0ed811d041d 0x1b2c24e808f02ad 0x105c35b86c1075e))) (q (q (w 0x2ec0c2840d080a 0x7a42838503006e 0x4b4097873303d6 0x1ac107831500d6) (w 0xd639c8035145a 0x171a047c1810a51 0x5d401a41578eaa 0x83e13d860e806b)) (q (w 0x213224ec6410cf9 0x83a365c3290b4e 0x16dc47e47338b6e 0x20ce34c88328e73) (w 0x23f607681ad05bd 0x166201ac0350f81 0x171a4f0c7230e9a 0x18ec32b4a098eba)))) (q (q (q (w 0x288e0c585269417 0x29362e881cf0aa9 0xe9a01ac0350f79 0x29561a58a5380d6) (w 0x1a4252cc6230d29 0x1a643658a65867e 0x111423b46cb8c86 0x29c61a883a294df)) (q (w 0x79a541c5130a4d 0xefc3294a87836a 0x2a3e2db867a9517 0x56e05b815b0161) (w 0x19aa549c3b50989 0x242c0d54a958c8e 0x19aa485c2e511ea 0x2a5e10b88a70b4e))) (q (q (w 0xd254cc34b0745 0x12e4281403588fa 0x1a3431185529537 0x2a7e1a489d0953b) (w 0x2a8626884cb0e45 0x2a8e26884cb0e4d 0xeda552c4050a09 0x1a5c4264aa789da)) (q (w 0x2aae26385049553 0x10d2556c3f90d29 0x104c2834aaf87e2 0x2ace1b484769563) (w 0x18ec3294ab581da 0x27ce4f982b4956f 0x193a513ca271551 0x7742f94ab98946))))) (q (q (q (q (w 0x208255dc52512ea 0x2ca55ec5a50986 0x1a3a55fc275013a 0x242a560c5d50692) (w 0x2652485c2e5068a 0x8d448849958686 0x190c1a2890b0cd6 0xae2335c2e50d2e)) (q (w 0x116c15c490b8526 0xd601a87bc9587 0x2aee28985b91575 0x178a4ffc45713fd) (w 0xdb43644ac587ea 0xd342ca85228d93 0x2b261b683a0958f 0xb1a377c6ef0a09))) (q (q (w 0x1bb435e8a010376 0xf7c2a04acb8de2 0x1bbe3778acd87c6 0x2b3e039807d0019) (w 0x1722568c2810c41 0x7c0594ad38ea6 0x70c16b4ad5816a 0x2b662c4865895af)) (q (w 0x195a56dc2230321 0xbc42aa4add8c2e 0x2a6a178c6730aa6 0x5e44a24a9b82ea) (w 0x2b7e297845c928b 0x2cc05a801f012d 0x2b8607682dc803f 0x19a2571c3f70729)))) (q (q (q (w 0x167c3344ae58d4e 0x267e020899e95cf 0x1502574c5890a45 0x19ba575c5bb06da) (w 0x111c22e4aed8b5a 0x26064c0880695df 0xccc07682dd035a 0x16dc4844af19022)) (q (w 0x168c0d2853295e7 0x2bde2b2863495eb 0x4d62a981350aa9 0x18d257cc5170a65) (w 0x145c2984afb8ade 0x9744db4afd8abe 0x2bfe0e9896c936f 0x272614789c91225))) (q (q (w 0x4d2024c04903ad 0x18d2580c55f0a2e 0x16fc33d4b038abe 0x3c407a86c0960b) (w 0x1c9c1d789e5160f 0xfa61f483ee9613 0x2b21f7c5bf06d6 0x19c4c74b0b804a)) (q (w 0x2c3628b862e931f 0x24f2587c1750a0d 0x1754349493d82ea 0x1a9c219850e8bab) (w 0x2c4e1bf85529623 0x1a4a346c5cd0d19 0x6a258ac5d309c2 0x13c43494b17846a))))))) (q (q (q (q (q (q (w 0x145c4414b198ba6 0x2c761ad85389637 0x4ca58fc4cf0cfd 0x27f2590c17b0106) (w 0x16dc2a04b238d2e 0x2c9e08b8476964b 0xb12594c59f0a65 0x3dc0964b2b81ee)) (q (w 0xe261c48476965b 0x14d254ac59f1529 0xfd43494b2f8a2e 0x8e42da4b3187e6) (w 0x2cd62eb860a9667 0x14c259bc33305bd 0x2ce63148535162e 0xb7a59dc1cb0405))) (q (q (w 0x100c2874b3d868e 0x1a9c42a4b3f898e 0x167c34c86689683 0x9242e44b438c86) (w 0x130434d8820968b 0x2d260e582da968f 0x2d2e0cf80e1056d 0xad2119c2330351)) (q (w 0x67c45f4b4d85c2 0x20741634b4f85c2 0x2d4e12a85e296a3 0x2d560cf82910565) (w 0x215a5abc5cd0ab1 0x6a25acc335066e 0x14c41188b5b8056 0x151412481bc96bb)))) (q (q (q (w 0x145c3b14b5f8a82 0x194c1e083a096c3 0x20aa5b1c591081e 0x8ec0594b65872e) (w 0x38c3614b67845e 0x2bb410b4b698892 0x2bb61a1833d114e 0x24a2185c30b0279)) (q (w 0x20741624b6b867e 0xc1410b4b6d81ee 0x2dbe33686690472 0xa8a5b8c10905b9) (w 0xc2c0b347578eae 0x2dce18f86568617 0x1f40cc82770401 0x2dde2d7853696eb))) (q (q (w 0x19625b0c56316c1 0xffc2f04b798446 0x2de415043ff84be 0xec2364b79863e) (w 0x27a25bdc0fb058e 0x162c4fa49e981d2 0x266e4cd845c96fb 0x2dfe170828f13d1)) (q (w 0x260a5c0c4c708d5 0x16242924983839e 0x211e423846a9707 0xada5c2c065025d) (w 0x17344944b878c5a 0x2e2e18a866e9713 0xe825c6c0e71641 0x1c0c3924b8f8786))))) (q (q (q (q (w 0x2e4e34e86349723 0x19ea5cac62508ed 0x2c825cbc639099e 0x5cc0974b9985da) (w 0x225644a85c89737 0x2e762aa83f90721 0x11725cfc5b70be1 0x2e743b14ba186b6)) (q (w 0x2e961e685309747 0xbc25d3c0f716a1 0xc544374ba98b9a 0x221e18a888690df) (w 0x11725d5c36f11b5 0x9c44b34bad8c4a 0xf7c30b888e975f 0x15945d44bb189ee))) (q (q (w 0x169421586129753 0x24b6496840a9767 0x2e224e4c2e51391 0xb844f54b898d32) (w 0x2d2e1768b4a93d7 0x29424eec64313b9 0x190c5134a518bde 0x20be137882e944f)) (q (w 0x2a4a366c21b0d99 0x13541f74a938762 0x224003808a87df 0x10e41d884368113) (w 0x10de1498b4a8117 0xa3221cc697144d 0x101c1f7428d877a 0x289e0c4824a87df)))) (q (q (q (w 0x28a2462c5131189 0x189456f4a2981ae 0x2d2e33686710132 0x228a5dac1190f51) (w 0x90417d80bb04ca 0xb1c0f282a50542 0x2ede0da8283113a 0x2edc0f2821d0541)) (q (w 0xa925dbc1b50506 0x79c1418bb70022 0x2ede0c48513036a 0xd4e393871506a5) (w 0xa92394c7290c41 0x1a6c44f4bb9831e 0x2ef617486349777 0x1d325dfc2750ecd))) (q (q (w 0x6d44e147358e6a 0x26e445389fe9783 0x3dc3d482e5118e 0x1efc0ba812d01da) (w 0x1a8c2b788d30906 0x1e2c2bc87bb00d6 0x15e624587750af6 0x1efc4ffc17511f1)) (q (w 0x1ef45e1c0f70906 0x15e419887a908fa 0x6d45a84bc58d46 0x1e2c5e2882a978f) (w 0x15e443687750c62 0x11b22bcc48b0d46 0xdbc415c43f01e2 0xbec17e82c290db)))))) (q (q (q (q (q (w 0x9044818542978b 0xdbc2a049038486 0x27ba5e5c5131793 0x11a41d08bcd8876) (w 0x2f4607b812a979f 0x18ba562c2551589 0xca43384bd38c86 0x3c42354bd58b4e)) (q (w 0x1c0439d84d897af 0x2f6e1b7846c97b3 0x186c1a6858d0a45 0x21741d4845c97bb) (w 0x3e414582c68753 0x2f7e12485ca8517 0x141a5f0c21b0329 0x12e420b8be382ee))) (q (q (w 0x2f9e25c865897cb 0x262a5f4c5db0d29 0x156a45ec58b117a 0x1a5c44f496f92de) (w 0x125c24c84fe97d7 0x8fc12485f4892f 0x17d410f844c97db 0x12643924bef8be2)) (q (w 0x2d361478b4c8e4b 0x2fc631f84d30cf5 0xdea5f9c81b0cf9 0x135442b4bf58e42) (w 0x10941db4bf789a6 0x1a6c5364bf9885a 0x2ff6314845c97f7 0x2ffe28283bd0a05)))) (q (q (q (w 0x1f863c1847f0fc1 0x1f8423e848b0ef1 0x215c1a685228fc3 0x1af437281be9803) (w 0x1f6c58d87dc9807 0x205416d47db8f9a 0x72c2b185549637 0x70c10b4c058a2e)) (q (w 0x301e313864705b6 0x302611a82290c19 0x1b1603786b10d89 0x6f2521ca430325) (w 0x17d2605c6ed0dc6 0x18742a14c0d882a 0xcdc44e4c0f858e 0x6241524c118372))) (q (q (w 0x81401081fe9827 0x305e3138668982b 0x290a065c0cb12e1 0x25c615082a3002e) (w 0x16fc33d83e10be1 0x13541b584689487 0x214635a88509833 0x306e10882150655)) (q (w 0x1c9a60ec2e111e9 0x232a60fc4cd0992 0x232e16e89df0386 0x308607282e31369) (w 0x1172611c33f0d29 0x18e440b4c2581d2 0x309e0d6898c902f 0x7aa595c2831655))))) (q (q (q (q (w 0x7542ad4c298312 0x30b6267880c9857 0x1552021c0430721 0x1ac5e84c2f8aba) (w 0x1c9c38f837a9863 0x2c9e1c68b269867 0x30d614181b50585 0x215a61bc1b503d1)) (q (w 0x6d44714c398b26 0x30f60da8ba69877 0x12616b804905b1 0xe8261fc6790591) (w 0xda42ac4c4186de 0x2fd63608bf49887 0x156c48dc91b05bd 0xb1c30f8918988b))) (q (q (w 0x14cc5ad8530988f 0x31261b2853696b7 0x261a625c0f908d5 0xb0a626c28f05c6) (w 0x286448c4c4f922e 0xb9c5b84c5181ee 0x884112852496e3 0x3156407880698a7)) (q (w 0x315e03f819d0405 0x27ee142828713f5 0x260207fc6b501fd 0x3ec4cb498186de) (w 0x6d44c0499786ee 0x316e36e86ec98b3 0x187c23441918322 0x3b44dd880e98bb)))) (q (q (q (w 0x317e03581ea9377 0x1d72570c33315c1 0x318e2e48c618de6 0x7d60fa81ed0a71) (w 0x1472632c5bd10ad 0x18e432a4c678312 0x16e407b896298d3 0x1af43724c6b86de)) (q (w 0x12bc4bf4c6d96be 0x31c60c082a698df 0x24e2515c36f1455 0xd442934939882a) (w 0x31ce39386b70316 0x163e2c7858d10ad 0xe4a63ac1751199 0x12bc27f4c77808e))) (q (q (w 0x31ee077812898f3 0x2b6e2938adb0a45 0x297263ec2850541 0x3b42354a6394c6) (w 0x13442e1867a98ff 0x1b0438c83549903 0x10f426984689907 0x1aec3a44c8586de)) (q (w 0x321e14380048e93 0x2702397c72f083d 0x141a644c1b706ee 0x322e20683a70782) (w 0x10341a682ff0a0d 0x25d40ee851c85ff 0x25d612281e883bb 0x323637681b30d6d))))))))) (q (q (q (q (q (q (q (q (w 0x323e31d84950ca5 0x140c28284af1405 0x18f418c86549923 0x325610e88569927) (w 0x17c264bc04b0721 0xe8264cc5f5043e 0xc46234c9b869a 0x22f264ec0f70066)) (q (w 0x1ba437048bd8302 0x194c1de85f0993f 0x327c0df4ca18b22 0x328e0d682c8993f) (w 0x150a3afc75f0265 0x16e44b48ca58c2a 0x2ac625a8ab0994f 0x1ada654c24d0be9))) (q (q (w 0x6ec4cb4cab81f6 0x32b611285f6932f 0x4aa657c41509fd 0x7a2658c05501ea) (w 0x32ce1bd80330076 0x32d61f583e10be9 0x1b025fdc4e517f5 0xddc2364cb781f6)) (q (w 0x262265ccb070d82 0x1a843494cbb87ce 0x32f62e684e5068e 0x1efc3d48bfb0f95) (w 0x7ac11f81c0997f 0x135465f41c183ce 0x330e01d81e69983 0xcea662c5cb0be1)))) (q (q (q (w 0x18dc33d433b8e0e 0xa3c59e4cc78cde 0x18f631e86549993 0x33263d48cc90f95) (w 0x332e3d48a6d0f95 0x2f860f38be103d1 0x242e4ed890b0019 0x26f665389bd10e5)) (q (w 0xb62666c1d30aad 0x23a667c637115a 0x23e33880990b12 0x13a04cc0110e25) (w 0x702389c09b00e2 0x18fc1d74cd18dc2 0xa9c112859a99a7 0x204a2cdc1890e86))) (q (q (w 0x204e0c482830306 0x335632082fb0cfd 0x335e2ae85cd1399 0x1bb2396c72d0c41) (w 0xb7a66cc26904ce 0x15c429c4cdb867e 0xc6463e4cdd8b3e 0x337e30c865298fb)) (q (w 0x275a544ca890f39 0x167c42a831518e2 0x227c182885898e3 0x267466e823113a2) (w 0xcc6614ce18c86 0xdc01781e69987 0x1efa661ccc308da 0xf0c2fb4ce38d4e))))) (q (q (q (q (w 0x8ce012823299cb 0x33965018ce5075d 0x1efa673c3c30899 0x1ea2674c7cb0d36) (w 0x1ea2675c64311be 0x2e2c1514ced94da 0x60c18e82a69717 0x33c614386c099df)) (q (w 0x1ca2679c0f908d9 0xb1c16281b50cee 0x1ca60d885468cef 0x30be28b85cd185d) (w 0x33d61b880590745 0x1cb267bc2411139 0x14c233ac6750b72 0x1e9c3e5472d8c46))) (q (q (w 0x176c5dd4cf98eea 0x14c267dc8a71777 0x3e45084cfd8aba 0x213c67d87c29423) (w 0x6c00a81e699f7 0x6a267fc28b0d82 0x6d41bd4d018b5a 0x33f628b8cfc86f7)) (q (w 0x21420cac2230329 0x99c2fb4d038176 0x1ea2682c5f10b96 0x45416e4cf999f2) (w 0x27d44bd86589a0f 0x92412289ce92f7 0x25ee2c5897a9a13 0x15cc0cd85a30a71)))) (q (q (q (w 0x232e1a388ca9a17 0x1752560cac113b1 0x343645385d58692 0x41c052830b02d9) (w 0xc2e1328b5e814b 0x2cba687c6190541 0x343c32b4b2f8ac6 0x34461b8846c9a1f)) (q (w 0x5b2689c34913f9 0xd243494d1587fe 0x338634c8ce09a2f 0x1a4a5f4c34917d1) (w 0x3ec6884d198b6e 0x1a6468688329a23 0x34360cf8b2e9067 0x85a56bc33f15ad))) (q (q (w 0x307268dc27304f2 0xcf410b4d1d833e 0x144c5af4d1f8686 0x34865b087fa96bf) (w 0x1d9a5afc6e116bd 0x13c41db4d238836 0x28c0274d2589d2 0x8c4338404f838a)) (q (w 0x34a6468833e9a4f 0x34ae3ba828f12ed 0xeda4b9c62712e5 0x100c1d34d2d8b56) (w 0x13e03b804e9a5f 0x15a42e682790c15 0x34ce1478b489a63 0x34d65a4862b0ec5)))))) (q (q (q (q (q (w 0x9140df4d378ada 0x3269cc28b1422 0x34f608a8d3b821e 0x229c0e1834305ba) (w 0x341a4f5c9eb169a 0xc4c10b4d078392 0xb7400681c3018a 0x65c68f8c071a0e)) (q (w 0x27ac1478c1d13e6 0x229c68f8868980f 0x812434cc070652 0x3c3604c079a36) (w 0x34fe08a800c983b 0x2dc26a0c5c10cf9 0x25f46024d439a3e 0xa546034d4596c2))) (q (q (w 0x72c69b8b490756 0x108c2874c078afa 0x17042f94d378d4e 0x34d62b48d349a8f) (w 0x2b9c2b9859f0e59 0x35260b987668e5b 0x1c9a519c2451465 0xef41d04d4b8dc6)) (q (w 0x15ac5ce8556877b 0x35364be8554973b 0x301c021c0430409 0x25f41fc821704f2) (w 0x15ac40a876304ba 0xb6c14a862b05ba 0x353e0cd8914980f 0x40e08181070019)))) (q (q (q (w 0x4a2083c5d10aa9 0xf342874d5181ee 0x1a6c27289d30cd2 0x1a9c5734d538c86) (w 0x355e2d682169aab 0x2d544d28915042d 0x80c1038251114e 0xaec68988a6934b)) (q (w 0x2416482895896ab 0x1552689c6b7183d 0x26926acc67d0b6e 0x29146a349a5833e) (w 0x1842e08c029a8f 0xa444294d5b8cfa 0x11ba429c2b50576 0x30e26aec4cd06ea))) (q (q (w 0x2fb46014c398b22 0x35862ef86949abf 0x19f401d853f17e9 0x2a7c4ec4d639232) (w 0x1fc03b800c953f 0x1de21b8573134a 0x1fe2d083590a71 0x20541fc8d1b0085)) (q (w 0x72c5a48d35052a 0x269602b812a8087 0x1a5269ac5b70ab1 0xb726b2c16d07fe) (w 0x359e0e58c050d0a 0x2e726b4c3711141 0x1a1440a4b9d8396 0x35ae0e58b4905ba))))) (q (q (q (q (w 0x35aa4bcc9790019 0x9440ec4d6d8ad6 0x28ea0ecc2070406 0x35c61638d6f848a) (w 0xb7a3a4c7490b31 0x72c6a28d738686 0x35d6263881c9a8b 0x35de02883690759)) (q (w 0x307a6bcc10505b5 0x22826bdc30b0dc6 0x228a6bec37706ea 0xda469a4d7f8376) (w 0x360662d81929a6b 0x24a26c1c3910ab5 0x21326c2c5db0692 0x41c10b4d878b5a))) (q (q (w 0x347c16f862b052a 0x362e20b83a49b13 0x363607a837712c5 0x1d2a409c1871025) (w 0x26f26c7c6710b12 0x26ba4dec46b01da 0xff44fe4d91882e 0x1ae26c9c6430d1e)) (q (w 0x5e45c246b982f2 0x7ac3718cd8970b 0x33bc3ac4d958382 0x366632283b69b2f) (w 0x21be153886f0e85 0xd244538d8713b1 0x8c40d449d993fa 0x366e2bc879c9b0f)))) (q (q (q (w 0x34062988d010a69 0xd761ae81a70a69 0x208a6cec5db0aa9 0x367e0b6816509be) (w 0x34c26d0c5b30cdd 0x23ec6ce4d318b4e 0xd644614d9d842e 0x23ec2ee85549187)) (q (w 0x191432383b7042e 0x3840e9800c9b47 0xb8c3a282b505b6 0x169c10b4745851e) (w 0x188c3238a4d0ce2 0x8ac3054da58cda 0x9d44b34da78b4e 0x36a62e78b1292cf))) (q (q (w 0x14ca2fcc5f916d5 0x34d25adcb5b0452 0x169c2fc4d35835a 0x20de1a088368bf3) (w 0x24a257cc55d15f1 0x131c5364dab8bc2 0x36be68f870e9b5b 0x340a6d8c8130541)) (q (w 0x1540964d038072 0x36ae6c98daa9b67 0x35ca6dac3050655 0x349c48a4d73839e) (w 0x176c4c149158b5a 0x31962dd8c649a4f 0xd1c0848d1511bd 0x36de0c182a09a2b))))))) (q (q (q (q (q (q (w 0x360a6dcc05903d1 0x28e05380a304be 0x308212fc0271441 0xb846994a21851e) (w 0x1fe2b8807e9843 0x315a5d9c6a71765 0x159c6d44c5785da 0x33062668cc09a67)) (q (w 0x1da6b6c2e91ad9 0x18042fc407785da 0x29600580a48bf3 0x28a695c6731a55) (w 0x6e448140a384b2 0x333e3138cce9207 0x10a001c0031a71 0x188c6d140438ad2))) (q (q (w 0x27ae17089ea9a73 0x2dba052c3b50149 0x2a5a5ddc9fd1776 0xe041d64d838682) (w 0x36a6033812e9b47 0x325a6ddc62705bd 0x30145b0804307f2 0x232e02588ca992f)) (q (w 0x20ca6dec2250be5 0x360c5c44dbf89ca 0x360e34c86431b0a 0xa92630cc610b95) (w 0x1441d64dc1830e 0xd246b04dc3825a 0x17641784d6189e2 0x1d7a178c5170abe)))) (q (q (q (w 0x1d7e171828f0212 0x1a02429c8a710a5 0x133c4478c4f1a6a 0x371631582d8989f) (w 0x2d7628b8b5d15f1 0x1a645c48d31067d 0xb7c19986809a63 0x155c2ac862b0b6e)) (q (w 0x223c235836901da 0xb9c0214dc7899e 0x30bc0f689e28087 0x7b62cf8af90d32) (w 0x278e4538a1b042d 0x30ca50dc6230cd9 0x9d44c84dc987ce 0x21be0c4886e9323))) (q (q (w 0x4a26e5c2870549 0x3d40944dcd81e2 0x167c5ae8b409b9f 0x120c3df4dd18aba) (w 0x131c2678cca9ba7 0x374c0ba812e9bab 0x121c3c587bb00d6 0x1d960bb87649baf)) (q (w 0x18426ebcdd70ee9 0x375c3e34dd98ba2 0x376e2678cce9baf 0x256e321895b1041) (w 0x24526eacdd50a05 0x1f046d785170ac2 0x1eec09480ed10de 0x18c449a879d05ee))))) (q (q (q (q (w 0x37763608a02922b 0x375c6ea84ad1229 0xe744a88b089bab 0x1e2a4a8c061080a) (w 0x37560ba87a91baa 0x131c16c882302d1 0x208e094850301da 0x22bc6efc09f076d)) (q (w 0x3b427a882302fe 0x208e28184c70252 0x208c457c3470f95 0x140c26184bd099e) (w 0x208e31882f7095a 0x21163138ddb1089 0x16b43ce87430f81 0xa8c3ce4ddb8b12))) (q (q (w 0x376c33783151bc3 0x376e16c82810c4e 0x37841378619163d 0x179c2d3866f062a) (w 0xccc1a388450d5a 0x19444118daf1bb6 0x4a40768dd509ea 0x1e2c6eb863105ee)) (q (w 0x21165d885049047 0xa92411c8230f51 0x208a58fcd95050a 0x73c10b482382ea) (w 0x214666188509b2b 0x1efa411c8230ee9 0x24563c589150982 0x1eea6eac09507b5)))) (q (q (q (w 0x338c3568ddb8902 0x24d43188ce90ce6 0x375c411878b122a 0xccc6a049158f52) (w 0xc5416c86370eb2 0x1f144cc8c170cd2 0x8643e08dd10b5a 0x32fc2608daf10de)) (q (w 0x374631882f70f7e 0xd2c66784670745 0x16b429b87bb0cde 0x6243e085170902) (w 0x333e26080ed0302 0xa0430c83ed1a81 0x333c18a82a30eb2 0x36bc3e28219163e))) (q (q (w 0x37443df8cbf19c6 0x48c29d8cb11046 0x18c417b80ed122a 0x1efa091c79d1bae) (w 0x1ac41183ed9bb6 0x1ea43c581230256 0x138c04f816c8247 0x145c2b088829047)) (q (w 0x16ac1af8536922b 0x88c10d85f6963f 0x48e09187749963 0x72c1748d6d180d) (w 0x2e740258762980f 0x2d4c1004b9d8ad6 0x94e129821696a7 0x2e8a477c8ef1679)))))) (q (q (q (q (q (w 0x103c2f84ba38396 0x1f2c2538da4999f 0x371a253cd310f7e 0x1e743df87cb1116) (w 0x34c425383151117 0x226450d44a78396 0x170437985551406 0xa9433d82210b6e)) (q (w 0x335430f8617087a 0x1f2c44584cf1b8e 0x364a6d7c79d0f7e 0x12f4457c3b7115e) (w 0x190c426866d07aa 0x22ba6d7cdaf0ce6 0x22be33984bd0986 0x336c34880ed1ae9))) (q (q (w 0xa04457895b067e 0xc5444582a30c86 0x129c3ce87c51b5e 0x68446044a78396) (w 0x205448d488b8a2e 0x19ec19985b70ab2 0x133c6e38617101e 0x9dc69186d0915f)) (q (w 0x36740c0820104c6 0xa043158295054a 0x4bc0768051167a 0x190c328826f0252) (w 0x5d40e588af0f96 0xa040ba88ee9237 0x1f2c48d83150546 0x129c3ce87bf115e)))) (q (q (q (w 0x2d4a253c1230396 0xa943b1818107f2 0x72c140862b102a 0x246e3118b6e91df) (w 0x143c2ac85ff1589 0x14426383690402 0x187c095881d08da 0x14941e18bf68bff)) (q (w 0xa7448b8d410a4e 0x3214ec6190c3a 0x23bc4cf8ba30102 0x2ba040c62b052e) (w 0x5842d98bf907b2 0x191c189866f0276 0x274585820082c3 0x5860b0821704e2))) (q (q (w 0xb3c68f81991675 0x66608a810f001a 0x362416f87391b4d 0x4a40b885fe852f) (w 0x18640c0829701da 0xc5415182a70502 0x2fec0e586a71b4a 0xb3e6a689f0852f)) (q (w 0xc4e1998b6f1236 0xa9c15282850539 0xb3e31182ce853b 0x14242558ddf02cd) (w 0x11241b3845d018a 0x1d9c5ba8acf010a 0x144097817102e6 0x19bc11785b10402))))) (q (q (q (q (w 0x1d5a062c4c10396 0x1446a0812b01ea 0x8ac15182010c32 0x63c16780c5062a) (w 0x864189829d0302 0x35cc3e083331a3e 0x1f140e58d4505be 0x2fec26082970102)) (q (w 0x5843b340c588be 0x5860b884c102e6 0x5860b08b751a91 0xe741318a170ab1) (w 0x8041b4803317ea 0x20740c0846d1982 0xa8c153861f050e 0x6644458161062a))) (q (q (w 0x4ac0068051001e 0x3b408a810f0252 0xa5c3e28081018a 0x14ec22f8bfb197e) (w 0x1e7426084f50396 0xf22040c4a70246 0x3162c6834d081e 0x586269843d093d)) (q (w 0x2fc41d7858d199d 0xc5c18e86f0852f 0xa9c0c68756853b 0x1af414b85c1053a) (w 0x127e07a80f1160e 0x63c5dc835110bd 0x10fc14380c0831f 0x3140b083af0d82)))) (q (q (q (w 0x3060a681490282 0x1b043ab85c1052d 0xa8c1538287031a 0x4a409580570182) (w 0x13d465f83ef093e 0x1f040c785690f8a 0x3062b687bb0ac6 0x279421e8bdd0e4d)) (q (w 0x12dc450449f88d6 0x3c407a84cd0992 0x5d40948891119a 0x1f040c780c10f7e) (w 0x158c3ce87c50f76 0x48c04085690ada 0x1a6c2728bba8103 0x2043d440c18c86))) (q (q (w 0xcfc14a82de8103 0x129e14282a28247 0xb5a040c0810ee9 0x16dc199855b0c56) (w 0x11bc423880f06d2 0x2634234452788d6 0x15b6340880f0b6e 0xb245088d5b17a1)) (q (w 0x3dc40d8c5106e2 0x16dc6218c508b63 0x3dc65180f717e6 0x30626080c08bff) (w 0x327a34dc43f1805 0x91464e822105f6 0x2cac1638bd110f2 0x1ce607b82830496)))))))) (q (q (q (q (q (q (q (w 0x2d443abcd35108d 0x1cdc39c485f91ce 0x1e7407b82830496 0x206040853b17a2) (w 0x2d4423583370d35 0x4a234dc0f716da 0x3dc42f473782ea 0x2043ba4739899e)) (q (w 0x133c4078c4e8103 0xee01d846e90bf 0x3562477c0fb058e 0x311248dc6230c6e) (w 0x188c3138637151e 0x2122456c637115a 0x2d8460283690b6e 0x1d860c487609093))) (q (q (w 0x20250bc35f076d 0x72c457408181b2 0xd346b44a8f8ad2 0xe8a562c3a7074a) (w 0xf9c0ab4acf979a 0x55e237884713ca 0x2fd2585c04b05b9 0x103c52a4b3b8066)) (q (w 0x10ec21e872708ba 0x33424f2c46b13ca 0x10ec2354a558d6a 0x2dd6388835496a7) (w 0x36ca5ddc3bb0745 0x2043ce4bcd81ea 0xf9c21e8a608103 0x11bc35c846b108e)))) (q (q (q (w 0x73c4564bdd899e 0x11ac126880e915b 0x300a0abc157108e 0xb2426a8d631a22) (w 0x3dc6288b6d08c2 0x1a6a40dc0f71036 0xee07b8b510076 0x1a6e2b58c071779)) (q (w 0x2a425b6c34b1109 0xdc45674bf3880a 0x2fd62ec8a16959f 0x11ac23684cd1675) (w 0x2fde183832a9677 0x2fe60138023015d 0x10f42354c0586ce 0x1dd2621c4d3180f))) (q (q (w 0x340c23440818102 0x3116269843d02ae 0x312a627c0170541 0x28545464c4b887e) (w 0x2272546cbff0a0a 0x285a651c337035e 0x246c4f885870716 0x1214040438b8c8a)) (q (w 0x26c057491b8f7e 0x245c31b8b8a93e3 0x1af414e4b8b8cfe 0x19dc12286f29983) (w 0x3e41458a111896 0xa0c5138813087e 0x19de12588790442 0x19dc07dc0fb1461))))) (q (q (q (q (w 0x1af433a46778506 0xb1450881b308c6 0xcd45e2849d19aa 0x92c51381870cee) (w 0xc543a844638506 0x28c66b982168cef 0x19c431386470b4e 0x1a7c4404ccf8cda)) (q (w 0x1f942c487608d3f 0x27ba668cae70cd2 0x21bc3a88d03819e 0x306466188a09a47) (w 0xa1c00c834d188a 0x22043a882a70c3e 0x1bcc5044c458312 0x35406e86bc9413))) (q (q (w 0x35162cf8af89a6b 0x367c33780a31aad 0x145c16f8dbb052a 0x34d669a829c9a93) (w 0x16b431386471461 0x2202518c6710cda 0x42441d4d4d8506 0x356618e8a3a9aaf)) (q (w 0x24f26adc0d91aa1 0x34943484d6381ee 0xd1c6b4c643157a 0x367e06c89349aeb) (w 0x2d762cf855d16b9 0xd441b584b11589 0x105c6c883a50a02 0x186c234450180d2)))) (q (q (q (w 0x36960ba8d509b23 0x266a681cd030e95 0x14da4cdc43b0c36 0x2c62561c1a51586) (w 0x2a5e54b83b70682 0x183a58cc4470c5d 0xfce1f985a70456 0x36be321834916dd)) (q (w 0x2b9c3968645142d 0x285c3228ae68e5b 0x2c0457e85cf08aa 0x22d42ab4b018b3e) (w 0x362e0338d8a916b 0x24ae0da892b1645 0x1e3c3f28c670fcd 0x1894668479f8f3e))) (q (q (w 0xd2c3a54b239a46 0x319e312858908ba 0x2c8c18a866d0ce2 0x34d2591c86f019e) (w 0xa0c651824b01f6 0x18745c18ae49947 0x130469188810c4a 0x319c3364b838312)) (q (w 0x33c5c183151332 0x31c24ccc4c110de 0x183a5c1c45d019e 0xfcc44f4c6787fa) (w 0x1a321f9c5d316d6 0x27bc0474c7189ba 0x1f2c2608dbe811f 0x29c271816e93df)))))) (q (q (q (q (q (w 0x14445748ae499a3 0x73c2e8855b0c46 0x22141b783690f86 0x1174240834b0f76) (w 0x29c2004ae98982 0x11ac23684c706d2 0x3b468f8cd09a6b 0xedc21185d71a6a)) (q (w 0x111c0658ae50b4a 0x85426086250876 0x334621e88068baf 0x353c68d8b35042d) (w 0x15cc2cf86230c8e 0x34d60b98818966b 0x169c26f8bf70955 0x19142238ae50cda))) (q (q (w 0x300c1634bf78982 0x148c30e85131807 0x34464e845d0696 0x4a409680cf01ae) (w 0x2f2c3e14db381ee 0x183c2b485b71b7f 0x191c68d8bb39766 0xedc2d2842b15ca)) (q (w 0x1f0426087bb17ee 0x2c443b34bf78902 0x32588c17102e6 0x371e68f8d079a0e) (w 0x36cc3d48b7f05c2 0x137c25581391622 0x19142238ae50b12 0x2f544f1823d03b6)))) (q (q (q (w 0x2eca09cc7c10982 0x4e41db85a50856 0x1f0424287bb0eea 0x2fdc5ea89e304e6) (w 0x36a43b341398982 0x34dc0b8817d01b2 0x1e74242877509c6 0x1cb2215c7bb0982)) (q (w 0x6d445944ab966a 0x6d41b788b289bf 0x2bac21e88a089c7 0x27f2396cbdb10da) (w 0x33c22e843b1702 0x3dc59588790666 0x2f6c2638cfa9143 0x120421d87bb08d6))) (q (q (w 0x13044e983d108ba 0x354a4fecb470c86 0x27f4067812902e2 0x2d4c22e49fd8982) (w 0x2cd63398cbe95cb 0x31444b183331a31 0x158c6ce4b8181ee 0x33ee4cc879c9767)) (q (w 0x34b65a384e11a59 0x14741a68c53149d 0x144c0c488c51102 0x354e5ea89e29a6f) (w 0x3dc5c084c708dd 0x21346d38b6a9703 0x160c3d485890b6e 0x14ec5db851d1796))))) (q (q (q (q (w 0x1eec3e081890c62 0x34943464d9d8f16 0x2af43218d9d0f86 0x6c436485c89b3b) (w 0x270c5e588070ea6 0x2f400c8a690d6a 0xc5444082a70c3e 0x14741e18589109a)) (q (w 0x19cc0c48c89118a 0x360c3e140bd8a26 0x1b2a6c1c79d1782 0x1e2c6c187a91a4a) (w 0x2af43e0879d0f76 0x12f454b46cb9b3a 0x175669288330baa 0x204440382c1101d))) (q (q (w 0x10141d748339302 0x51c0b084ff081a 0x1b0435b8a8d027e 0x312c43c82a1002e) (w 0x1f2a54bc28311de 0x1e2c0c488811946 0x170c69b4d838506 0x201c5e5861f087a)) (q (w 0x1f2c26787bb1b3b 0x369e3c585e70ca2 0xc743a18161149d 0x103420281450282) (w 0x333c25684ff0a06 0x4740848c45062a 0x19443e187a90102 0x1f2c267878b0bce)))) (q (q (q (w 0x333e6d387bb0536 0x134c1d78cf11a6d 0x32246ce83c306a2 0xf743f3879f118a) (w 0x2c8c47687ef1236 0x360c667878f0f9e 0xa6c36585e70ca2 0x2f043dd479f8f82)) (q (w 0x183c1ec801e918b 0x9d404e8b23957e 0x1404201876702f6 0x18c00e45018a0a) (w 0x1c9c35b818b06a2 0x51c258836b06e2 0x13fc5e784b70296 0x742018b22803b))) (q (q (w 0x5dc3b38275013a 0x278c2e8850102e2 0x7a0a5c0e717aa 0x6aa280c21104ea) (w 0xa4454489db03e6 0x169c10741f3842e 0x1d9c04f850103e6 0x100c20b81710b9e)) (q (w 0x130c27f8503076e 0x1f0c0a584ad097a 0x1dfa0a5c65101ce 0x5d4596420f82ea) (w 0x1dd4667c06b1647 0x2314625879d0296 0x1b2c3e584cf0f16 0x251a0a5c7bb0f3e))))))) (q (q (q (q (q (q (w 0x1ea43af817102f6 0x3d45f948c581ce 0x14145ff8a1501ae 0x1ac0ba812f025a) (w 0x1e2c3ce88c50eea 0x1e7c3e584cf0296 0x52e3df87bb0d96 0x1034365c4b70a0d)) (q (w 0x251e30d888e8f3f 0x1d7e073817b0ebd 0x7aa5f9c0d7160d 0x18c29483a714a2) (w 0xd3467a86bd0316 0x52c3e04a518e46 0x298402d86c08297 0x37346e7805b875e))) (q (q (w 0x2ffc50a80d9025e 0x363a678c4cf0a0a 0x2ffc2818a69095a 0xe5c625814519eb) (w 0x1f0a69bc315144e 0x1f2c6c1c6430d1a 0x220407d8d37098e 0x1a7a5dbc283176e)) (q (w 0x19b441083150b12 0x1ea234fc6430312 0x159c5c485cd1a52 0x12b427f84030f86) (w 0x2f62f380bd0d3e 0x2ec67a8a690ced 0x33c4cd846b1986 0x2ffc28184ad10de)))) (q (q (q (w 0x2f43e545678312 0x2f42638cca817b 0x2f63c5879d176e 0x175655e86430ba9) (w 0x52c05e86778f96 0x266e2448774817b 0xe5c2b38b8982ea 0x3dc5ee4567899e)) (q (w 0xe5c5ff85051336 0x1e2c2f38b89099e 0x2ede5f98b849713 0x144c3778a61075e) (w 0x2f740768d730f86 0x12b46a984890eea 0x2ffc2828503142a 0xa3c26783970bce))) (q (q (w 0x159c3ce8b890f52 0x1d7c3b34bf38f16 0x2fcc0ba81770eea 0x159c5c4879d0f52) (w 0x1f040a580bd0f16 0x194441740bd8f7e 0x1a420a5c51b0bce 0x190c6c18c350666)) (q (w 0x159e2638ced098e 0x33843dd8c590f85 0xedc1f987a91a4a 0x21342b38b5d08aa) (w 0x1f2c26184bd0b3e 0x52e33b879d0296 0x3ec62583351b61 0x23f440843f38506))))) (q (q (q (q (w 0x1ea43e187bb1302 0x2e0c5ae835b07e6 0x18942cf8c170536 0x19fc1998855062a) (w 0x52c2678ae70c6e 0x183c2138a168acf 0x1d9c073827508ba 0x19de0ba81770eea)) (q (w 0x9d42b88a730ecd 0x1414201860f0c12 0x159c3ce8d530cee 0x18dc322867b0b6e) (w 0x133c2cf8ae70c4a 0x2ac40945678296 0x312c1f982a101f6 0x8dc00f40ab8506))) (q (q (w 0xc1c0b243f38166 0xfcc13d832b1b6a 0xc5405587a90212 0x1ccc33d41658536) (w 0x267454a8637042e 0x1d9c04f850102ca 0xedc0ba81770eea 0x130c25e84cf0b3e)) (q (w 0x2b0c10b416582e2 0x267454a86230c4e 0x1d9c04f8501114e 0x5943ce83b702ee) (w 0x140c27f81710806 0x159c25684bd0986 0x1e2c0a584cf0b3e 0xac422e40bd817a)))) (q (q (q (w 0x9d410b414b93ae 0x2f605e87be82cb 0x162418a87610f81 0x1f02158c78b0f3a) (w 0x1e2c3ce83151a46 0xac433485678c4a 0x19de06b8a908563 0x1cce07b81530252)) (q (w 0x176c2f981dd0f85 0x1ccc3ba41dd8b6e 0x22442588409107e 0x345a42ac5030a0a) (w 0x105400e48fd898e 0x5d43ba80e7107e 0x1ea447e8c4b10aa 0x16241dc81dd16d6))) (q (q (w 0x1f2c321882113a6 0x7763e089e30f8a 0x265407682ad15c9 0x1ccc3d4828f1ae6) (w 0x22445d8883f0eea 0x1f0c2678a150a0a 0x312c00e42ad9576 0x39c41f88c5082a)) (q (w 0xf4415681750eea 0x1f142c485b30772 0x77426787c113c6 0xab242ac3290f16) (w 0x22442f487bb06ae 0xd5e1dc84cf0a0a 0x11740b683610205 0x1dd43b380e7013a)))))) (q (q (q (q (q (w 0xd5c0b8817502ee 0x19ec27983b70666 0x189431b86450cfe 0x19cc26788550cd2) (w 0x1e2c3e289e303ba 0x117c15883290f82 0x159c4e941dd817a 0x251c29142b18762)) (q (w 0xab438f834b1966 0x22442f485ed0e4e 0x133c5ff8505142a 0x30145578552855b) (w 0x28422e84890b0e 0x5dc3ba876701ce 0x1f0c156817102ea 0x133c33d89690b6e))) (q (q (w 0x1e2c3e287cb13c6 0x190c15883290f82 0x274c31186250c6e 0x18c40ee83b107ba) (w 0xa0c67640a1817a 0x1f043ce87cb1102 0x77618a84c7099e 0xa1c40e80dd10a1)) (q (w 0x2204153861f0506 0x1f043ce81750312 0x47c00c8850855b 0xa9c30f8287103a) (w 0x2ac3a881891102 0x77415685028563 0x349468b41dd862a 0x20fc3ba43578bbe)))) (q (q (q (w 0x24e4281817509e7 0xd5c3e584cf0acf 0x7743e283b7114e 0x12b425e84c30f16) (w 0x21ba050c0bd0142 0x35436041dd9a06 0xeec30d83af1986 0x1d0c3a5852514be)) (q (w 0x141c26484cd0312 0x1d843a181450a06 0x100c50e87668bbf 0x140c27f817102ee) (w 0x14459687748cd3 0x27c05980b102f6 0x141c201841b0ece 0x17c42db889e8e87))) (q (q (w 0x131c676874309f6 0x12f411783b70cd2 0xf542d9823b095a 0x190c426866d0b12) (w 0x1d92334c7c50f96 0x62c53b474382ea 0x223c30d85250a46 0x1c9c38a871f1966)) (q (w 0x2ffc4488a150bda 0x149655d84cf0a0a 0x5d43ba80e7011d 0x19ec521879d0a4a) (w 0x1624312863703ba 0x1f0426786710cda 0x23c2568566811f 0x1e2c33484cf0f8a))))) (q (q (q (q (w 0x1f12047c0bd0142 0xbe442b40a1817a 0x349453241dd8656 0x12243ba87330f52) (w 0x20842d587bb0962 0x2ffc281864312b6 0x1f2c28284091122 0x90c13481dc85f3)) (q (w 0x141c2f885f7096e 0x37406a8ddc83bb 0xcae141887901f6 0x133418a81dd0f52) (w 0x131c3218a650992 0x26142338c0e83bb 0x7760ee879c8a4b 0x1f0c2db81b50a49))) (q (q (w 0x33b410b8d8511fa 0x20842c481dd064e 0xbe43e584c712b6 0x776047878b0142) (w 0x132428383150655 0xd5c45342f98a06 0xbe4195c79d076e 0x1f2c28184c719da)) (q (w 0x77425684bd0986 0x11a20eec78b0142 0x187c40e87590072 0x17dc1518cef0486) (w 0xbe627e81470be2 0x1eec3498415173d 0x1dd42448d251b5e 0x20842c485ab02ea)))) (q (q (q (w 0x8ac13f44fd8f96 0xfcc1fa889e8a4b 0x1d9c692809f0a4a 0xa6c60d83b702ee) (w 0x130c25e8171017a 0x1f2c26184bd0656 0x2840ee808f09fa 0x1dd413f89568143)) (q (w 0x1ea46ad8357013e 0x1f1420d83b70ece 0x141c263840314ca 0x2cc20eec6430a06) (w 0x85c04f801f0682 0x5dc1ab876704fe 0x2f40ee8171076e 0x23c42685ab0b5a))) (q (q (w 0x190c33684bd095a 0x34944ec41dd8142 0x21342d581dd0f3a 0x2863e580a1011e) (w 0x21cc4b483030671 0x329c519896883bb 0x1864582427f90e6 0x12c467782a3089a)) (q (w 0x133c25b814705f2 0x25a430b89bc85f3 0x20417b87c30607 0x18c414d80ab0f52) (w 0x73c2b088ae8657 0x8f438681dd0f86 0x1ccc4538a030f52 0x1dd4195879d142a)))))))))) (q (q (q (q (q (w 0x14145ff8409107e 0xc5426788910f76 0xd5e49c883e8683 0x146c328832b05f2) (w 0x1f141a08315099e 0x2f404780a10f16 0x33fc0d6855a85f3 0x1adc28b8063074e)) (q (w 0xdbc1b885b70f86 0x2fbc39383af06d2 0x12243dd83ef179e 0x13fc25684b70962) (w 0x133c62580e70a36 0xdbc4ca87c28657 0x1ea45e7828f05c6 0x105449c832b095a))) (q (q (w 0x229c3ba80e7107e 0x194417c879d02ea 0x1e2c3e28341099e 0xbe604780a1017a) (w 0xd064b48617100d 0x2ac231829f1945 0x162429840ab899e 0xfce0da8ca6853f)) (q (w 0x1f0c2db85611625 0x19144b4867b076e 0x19b450d85ab0c6e 0x140c3dd84ad0ce2) (w 0x105419544639122 0x1ea4055879d107e 0x25a410b87c3115a 0x19b42d686370c8e)))) (q (q (q (w 0x2ae26786510ce2 0x252c05584ad06ad 0x1e2c3e284cf08c6 0x23c05e80a105f2) (w 0x2860da8c0e811f 0x282055cc3f174d 0x23c3df42f98b72 0xb8c08488c6811f)) (q (w 0x281c584432b81ce 0x1044365435792a2 0x2a5c6ce8c4488c7 0x4c445444fd899e) (w 0x2744ed825f016a 0xca44538275157e 0x156213ac17b01ce 0x27404d839103aa))) (q (q (w 0x16942d3801f013e 0x14962fd86010c06 0x18dc2e383370cfd 0x9d4292866f198e) (w 0x1d7c3d48bc10f86 0x1d9c27e879d02f6 0x1e2c22f8397082e 0x100c28184ad023a)) (q (w 0x14145d887230eb6 0x1f0450a84cf17fe 0x23c32885e704de 0x295a27ec83f09ea) (w 0x894629851d0c2a 0x166c1928209030a 0x1d6c27e8cd502a2 0x2ec439187050e9a))))) (q (q (q (w 0x28545ff85030a0a 0x19442f3826f099e 0x13d404787c10f16 0x13f644c801c864b) (w 0xac05b827b0355 0xad415c813113b6 0x19bc312862708ba 0x242a015c0e704ea)) (q (w 0x2d40598ad500e2 0x27c28081f304f6 0x12f42618667076e 0x13f420185250056) (w 0x117c1cb8bc10f86 0x312c07381710f82 0x5dc3b3875f0f52 0x19442f3826f099e))) (w 0xab4158883f0057 0x19442f3826f099e 0x23c19287c10f16 0x1f389ea))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,3173083187703512612868),(14,299473075657111427540825306303290205806610),(15,62871669684270893737582734),(21,23478191421965330628670773134081561056383888334881),(26,8412530502476195242009),(29,314467601055266492132563820548),(33,596756922297743321426035941526),(36,69520245219352135872135336),(39,7305698876042773708935),(45,18611017558423014092934916021231362054),(59,9335137994713458876569),(63,1085493418036633764),(64,1139537711398584407),(68,900812294652559497),(69,1080987069898621072),(71,9445872499601592754263),(76,22542538678277),(80,495452587550908438),(81,8523413693230765957263),(82,999912927468396679),(85,38387490341792246518718486),(94,77380587593328230988193879),(96,140204712976609),(98,4169419074803425943564),(101,14161494171),(102,968371786755506323),(125,391843407506776071),(127,3172948079714691497988),(129,10268893316),(131,8892375605650314879142),(145,9408681751339047633046),(154,9187550532977523703905),(156,5192923329040899391451793896841303),(165,5192923327529778987905855465693365),(167,141304359002224),(169,247720521641435143),(170,436889299586457625),(171,314470623664994976676645617668),(173,7674638251220450508936),(176,572007736318550042),(178,1085469776657350801),(199,454903698095767557),(200,17531343052985563626119172),(202,10773389486384832880644),(204,70126220793698691430146184),(224,88859811120683203371794438),(236,574473698252265855907775185030),(238,96114288641321130665623598),(246,9408979020804251230377),(249,5132046385737778683711055272271932),(250,8707894634869595381927),(262,14967038078),(263,1035911484024823841),(281,98967322140813),(291,30239925592079),(293,30240126828564),(297,105015844151468),(303,13221855373),(306,56631425687559),(311,141295700902000),(319,15090008671576409227318),(325,47832447107091),(326,68726255394893),(331,1010197459621102680942528020553),(334,222105442885678),(335,1044961022799544429),(342,564555063155107800164270940193),(359,5152353557771355055135735476641854),(376,1148554809681158351),(380,4685981958108659130390),(383,3726683708984293662752),(385,55617339782623201728381015),(389,88859848212345678522023959),(391,124258908332187),(392,192970331111500),(393,348491351847951068734410817982379710529663),(402,5132046385737778683711055272271904),(405,12282405017),(406,16912982196),(408,1153058409375260853),(413,1765480327390117934),(415,140200551833772),(416,4685981958111276752969),(418,77380661434328480975610037),(425,3320765255824928448516),(427,172879561192054989791806948017150387027993),(430,8560320698774204096645),(445,807160482324201356930176049158),(452,8191322758109539254407),(453,2821385952321448669247605760115924944408272958),(468,8117513258868225253510),(471,224306412503116),(478,418877101442646084),(500,38387453479846891496267846),(502,786504),(503,572019280922140745),(505,4685981958111276490793),(511,131957436235919),(517,120960709066900),(533,9335137992516180705460),(539,1031423831812808851),(540,1148557009912176828),(545,1751949738842415122),(549,1017933926738911410),(550,37480722248671019093557292),(561,62128917159968),(568,328789163828887577),(582,32988906012697),(587,53332421533776),(590,69826370846779),(591,279804977723820953424692953092),(595,32989308690452),(597,77380587638373577205186729),(621,120960708673605),(623,3800421130838347161625),(625,3800421132487614603289),(633,589848),(635,572024229395554336),(650,213861857525859),(654,59380540940324),(659,571983915489803958286568579094),(679,72845455238512379174199438),(694,69823804758733514997424190),(700,139104932995253),(711,34156176249234388490338350),(717,901257829432690471489281269780),(724,633898146676441616215547707565),(728,21103786597936816965403925563062820884),(746,1153061709319905461),(747,626470505961019393814465708119),(751,32644723808797624275214377),(764,9408979020804653916343),(767,70126220505415531538866201),(798,68726724984891),(817,16846266557),(821,77078356174455570743861416),(826,1000293939306824141793743487026),(827,3320765255821773938694),(838,9445881521099398504670),(845,9187518997881305768086),(847,77380661434345517834739753),(850,141304224751712),(856,213856219611140),(857,53332622934041),(858,216055242866692),(859,218254266122244),(860,436871705521209361),(861,213858904293420),(862,222652312633348),(863,3318039),(864,224851335888900),(865,7748447747163028619411),(866,21762140573662811898560516),(868,463924644064911433),(869,53331683287072),(870,68726255132717),(872,626473224678613065226743316512),(873,3252503),(875,101715093651496),(876,968378385771675814),(878,3252517),(881,3252519),(883,3350823),(884,216057927548972),(885,1139542110049312935),(886,217707194990636),(887,463924644199129120),(888,222105241501740),(889,224854020571180),(894,563009333827764284),(895,213861052039244),(896,216060075294796),(897,220458121805900),(902,3350847),(903,8523251547150365327510),(905,7305658334849832984711),(906,3252549),(907,3318085),(909,3187015),(911,3252551),(913,222657145061452),(914,1801492083522560018),(915,217709342736460),(916,495452588557590569),(917,216060880781411),(918,18777434771313657467564969080142217220),(919,33853465129440271045066768),(922,2990417),(923,53327991848980),(924,70126220505421030774726681),(926,3318111),(927,54429382639636),(928,3285359),(929,83572548182049),(930,8523242539401220399236),(931,1031448572636463213),(932,33853944789819433645621292),(939,574473998380395573308752715798),(940,18135842856281025699545094),(945,8560329705973257527465),(946,684626314707345432),(975,53331481927712),(979,140200014946457),(1005,70125593482758460514418760),(1008,8053768216),(1027,463922444504809545),(1028,463924093772251215),(1029,855785096552554646),(1030,69827377741886),(1031,69825297276990),(1032,463922444504735766),(1033,314454301432251563378183651334),(1034,1071984270166614182),(1035,572025879736934462),(1036,328780366661992465),(1037,21103563454285419167940409969057349636),(1038,51682885394454),(1039,34088551882774),(1041,8301967182756507205777),(1042,1080948033208582196),(1043,60480052568134),(1044,2039880),(1045,47833453633555),(1046,391851654179504150),(1047,990861195576475748),(1048,4649007398023202455628),(1049,4685936917166730846263),(1050,9408979012007419617453),(1051,17114325164),(1052,141295700902008),(1053,1148519072331514006),(1054,1148519072331612310),(1055,1253448),(1056,101715093667880),(1057,101708449775640),(1058,4685909895568966672416),(1059,572017632124526614),(1060,69823915515782242878865495),(1061,101716972601368),(1062,1153061709319864508),(1063,1148557008301686972),(1065,9334881263145949929620),(1067,3320765255823988736044),(1068,1148550412171165868),(1069,103366442524819),(1070,12147925126),(1071,70126220505421030774784055),(1072,9445872497403912134830),(1073,572010484829126688),(1074,100617327526020),(1075,8781695141206178586793),(1076,9334881264245931319446),(1077,1148557009912398008),(1078,463918595274121235),(1080,69825498669118),(1081,572019281996005438),(1082,1144045712428294318),(1083,68727664812085),(1084,32989040254996),(1085,130306960736462),(1086,1135045109840847052),(1087,69827377725500),(1088,454896551270432809),(1089,1044961022799585444),(1090,328801260268757017),(1091,103913848479780),(1092,68725651243059),(1093,1044962122512277637),(1094,105007051849766),(1095,572010484829143110),(1096,508960090515644448),(1097,4685981954812271992864),(1098,38085295888482371839295534),(1099,33854018585810625662386222),(1101,14161068164),(1102,34088551882790),(1103,1153061709319880926),(1104,42540468506030397138876679232380379161),(1105,2140029502323630850052),(1106,76171182117838041390874820),(1107,139100905971886),(1108,77682818845547915690410132),(1109,139103053660364),(1111,70126220757660545743331415),(1112,68725986951200),(1113,391851654179504153),(1114,70126220951332917074083862),(1115,76171182117838041390874757),(1116,563012082606932016),(1117,32989040255012),(1118,743162665576996924),(1119,828762948898160788),(1120,1044961022799282309),(1121,9335097462319832735945),(1123,828762948898046100),(1124,1126024165750956215),(1125,77076363633336894583283847),(1126,508960090381426720),(1127,1044961022799282285),(1128,9445818464106941382829),(1129,2039894),(1130,833265998501306502),(1131,140204578291884),(1132,508960089106333704),(1133,4169401049959085973529),(1134,360328107062009881),(1135,1148555359906676919),(1136,83015275585544),(1137,30240126844950),(1138,8892402627796626964589),(1139,4685909891719534927897),(1140,594266229667752448791673356313),(1141,563017031214399533),(1142,16980353230),(1143,423386197420032007),(1144,563017029805252677),(1145,77380144857964065217847501),(1146,846777897297813668),(1147,571996610207115187458072174742),(1148,328785314934104086),(1149,1040433780048076967),(1151,454892702174330888),(1152,508960089106333764),(1153,56628540219439),(1154,4612194984565687418948),(1155,88512363921416),(1156,140203706269883),(1158,7379454324941129851014),(1159,828761849185280148),(1160,1121499673590669476),(1161,1121500773102297238),(1162,127008962584740),(1163,69825297104947),(1164,391858252256043033),(1165,1139537711398125655),(1166,47833453846550),(1167,1148555359906652350),(1168,140203706245310),(1169,247715573369208839),(1170,8560307171472714309669),(1171,9224227824150620070042),(1172,1153061709319880894),(1173,631425893781112969947026628630),(1174,66498852845351173483995206),(1175,563000534983155732),(1176,328780366661976069),(1177,68723033915417),(1178,328785314934104084),(1179,68723168157721),(1180,4685981954812607651913),(1181,121502545084448),(1182,53329870921750),(1183,572010484829044787),(1184,69827377766453),(1185,572010485164728352),(1186,436900845800595473),(1188,3726571094801937383449),(1189,10201341985),(1190,9371909852130196578344),(1191,137454121574547),(1193,127005875298344),(1194,127004800630824),(1196,563017031214735452),(1197,1153061709319733421),(1198,67626274054214),(1199,9298019301845659697300),(1200,60480052420678),(1201,495452589698629654),(1202,508946894765039624),(1203,8892267488468502978696),(1204,572024230469492830),(1205,1044962122512515238),(1206,1121523316177813670),(1207,77077544414117043620905126),(1208,247606143699950350403966746630),(1209,1153061707440439475),(1210,283753167957860360),(1211,6789203529133858168855),(1212,7342632904285098229892),(1213,55617266090229096805867612),(1214,1144046262788087982),(1215,38387490413869084560539692),(1216,463922444504735782),(1217,8781695141208258961583),(1218,495452588557656105),(1219,828761849185206425),(1220,69827377872990),(1221,563017031214735420),(1222,1071983720075149383),(1223,508946894630887441),(1224,8892402600856377409681),(1225,1044962122310148135),(1226,1040432681274720431),(1227,56630687752199),(1228,77380587593328776247156777),(1229,1646616),(1230,9445872513900143747260),(1231,1044962122310688903),(1232,572025879736934494),(1233,1153061708313157822),(1234,328776518169952263),(1235,108307264643080),(1236,1022418282630906004),(1237,69827377856604),(1238,1085494519158849702),(1239,360328106927792145),(1240,495452589698654246),(1241,138551150108844),(1242,8449437547608159715461),(1243,1076461478293684399),(1244,828762948898250902),(1245,55617339958271283173154839),(1247,572019282331623472),(1248,56631627399206),(1249,463926292795432998),(1250,1080961229026295973),(1251,9445872497403912102053),(1252,1121500773102297223),(1253,8892375604550803497161),(1254,1071984270167023814),(1255,69827377872958),(1256,9445881516150320775340),(1257,77380587633869427754893516),(1258,9445881516150925017260),(1261,125355601207437),(1262,1148555906038276244),(1263,9408668240540568223894),(1264,33853944789827131569438764),(1265,9445872497403442348204),(1266,299473075900492913028457381847289347358724),(1267,824242854582960260),(1268,828761849185247365),(1269,1139511323186765972),(1270,508929300297359377),(1271,1139543211976859774),(1272,7674566190327542120583),(1273,846777897163571333),(1274,563009333827960868),(1275,508960089106317320),(1276,508960090381459488),(1277,31131795439656287464644612),(1278,42540468506036442949187936366843076630),(1279,436889298781020182),(1280,1787959290313760772),(1281,1837530776884428881),(1282,508967237811044429),(1283,17593863831557),(1284,33854018585804027250196524),(1285,68725651497020),(1286,1153061709117513823),(1287,15089621313624238792708),(1288,47832917008403),(1289,34088551653395),(1290,69825498669088),(1291,125908712800453),(1292,45633893752854),(1295,14429642884),(1296,1031424932129742981),(1297,454917442997919749),(1298,463924642386993193),(1299,454893802491289620),(1300,222652782518278),(1301,4685981958111746515017),(1302,1761352),(1303,69822679752751),(1304,633901773195632533371029479574),(1306,563012082607079492),(1307,572025879736918076),(1308,567488191557648428),(1309,567488191758975020),(1310,68727664902241),(1311,68725651243067),(1312,8389361723),(1313,572024230469533775),(1314,69827176046639),(1315,69825296998447),(1316,81915763957768),(1317,74960337607122626161082516),(1318,8892375605650314944687),(1319,37480832969667857997201452),(1320,8214682929137367047065519568265234),(1321,360328106927792153),(1322,252556090025577527100190015492),(1324,1148548762098712766),(1325,167679415926828),(1326,4132331908230449299472),(1328,33853243727977340482420752),(1329,314470621930798349222781698064),(1330,9445881521098123042988),(1331,178671847522308),(1332,2804229396311583113222),(1333,1148557009375576286),(1334,1153061709319749815),(1335,122060220711062),(1336,454903699236519941),(1338,118209782145156),(1340,167681563672652),(1341,80274080784516),(1342,30239858483222),(1343,247725470584791078),(1344,77380661380308928101482672),(1345,56631627382820),(1346,59380540940356),(1347,463901000940683272),(1348,6567824606745649446964),(1349,563017029805285453),(1350,14610393316863263711264),(1351,72846303851795110653861975),(1352,27203708975691972105781252),(1353,138553499295951),(1355,314466089897991983743042510901),(1356,108306794856456),(1357,68725987065881),(1358,77380661366798129219485894),(1359,1153061708514443436),(1360,1824027674583752780),(1361,1783495277937418316),(1362,436900846203641888),(1363,122610177990860),(1364,1148557009912430780),(1365,122602056712224),(1366,9408965499558397796542),(1367,8855446076609772716231),(1368,563003284902903825),(1369,999917328870326343),(1370,999917328869679127),(1371,68726725247067),(1372,1144052860663341242),(1374,1153061709319905485),(1376,9445881521099398430892),(1378,2048746225472978488259036617703428),(1379,563005485335814217),(1380,463914747386470468),(1381,2089231806845254059076751080964100),(1382,56631426162767),(1383,66496380706909224848916487),(1384,98414478770258),(1385,14462814868921438027822),(1386,7674638256168252850309),(1387,77075810226508335091646633),(1388,130300517253180),(1389,88255311515560969450618884),(1390,68725651431484),(1391,8744788136213368578196),(1392,828762947890700311),(1393,1035950524204638342),(1396,344405802881424896568545309395588659617817),(1397,508963389319012425),(1398,76473782494107423842164917),(1399,120960977502356),(1400,455617246613719975830416310335),(1401,140202632241263),(1402,8892375604550803300525),(1403,1153058409979633848),(1404,1085497268072390820),(1405,1153058409979617464),(1406,1121526065091354820),(1407,9187519006128649724039),(1408,77380587629366378084737121),(1409,1153058409308528824),(1411,1842020078028251140),(1412,232759931426677612220204130308),(1413,7342659926432953974919),(1414,1126026915805282482),(1415,53332488618009),(1416,76473450434700800017309721),(1418,9445881516150522241214),(1419,1067452079008948356),(1420,137454121869490),(1421,71939646596753318401589398),(1422,1062977070777835684),(1423,1139536614974398628),(1424,6789163011584847675537),(1425,436896996301938696),(1426,131398552535110),(1427,1040453574143393927),(1428,9335137996365948010660),(1429,391847256133115929),(1430,391843406298685448),(1431,1040457421158686884),(1433,1135039063399170237),(1434,140204711870518),(1435,824256599484973119),(1436,70126147096801536703266948),(1437,2069045966237253913933491984211972),(1438,1148518522240155798),(1439,9445746396612466040913),(1440,9335137994716412084412),(1441,1148557009375502556),(1442,13503584177088541343783),(1443,140204713017569),(1444,8523224525002509721750),(1445,77380587539282837779161236),(1446,846777347407683732),(1447,1031424932129874068),(1448,423386197419933718),(1449,116004785676310),(1450,633902378470167534939766292628),(1451,9408924972660920205478),(1452,38386715538020300621275180),(1453,71335183677961894102442152),(1454,76473450461726243993059496),(1455,118478530806414892184436742),(1456,1040457421293019305),(1457,4612235519709502054470),(1458,1646712),(1459,8744693534779314937998),(1460,99516138307731),(1461,9445881522748464226476),(1462,887249263464357913),(1463,9445872513898734149806),(1464,855784545857093785),(1465,563017029805056045),(1466,1747451636101980164),(1467,8449626711987856973988),(1468,563000534513369133),(1469,391858251249369095),(1470,563012082607030308),(1471,100617462030469),(1472,77380660758732454125559833),(1473,633901773564567414846697013301),(1474,436871705521192977),(1475,950360688592978068),(1477,626468994618899083486350974996),(1478,6789217063576670486673),(1479,490936345016475718),(1480,3320801288470640820242),(1481,1148554810352271544),(1482,1130525566690705558),(1483,572025879535558743),(1484,6678482547142590365841),(1485,13745237663752),(1486,616563963369094323335022846103),(1488,1031445275041407124),(1489,574474002033391393988452622470),(1490,8560320698774741164228),(1491,423386197419933721),(1492,1148554810352263394),(1493,34155954870289455863111705),(1494,138003474841748),(1495,7674633757517434462344),(1496,4685909891720273322016),(1497,77077544427643235665805481),(1498,14429642806),(1499,123616244115781842014232593),(1500,454892702778163205),(1501,364833905914200072),(1502,1153058409375260841),(1503,132503030849552),(1504,3800484190580187258921),(1505,9186870402010803675161),(1506,33539064520742),(1507,3800452665381587591190),(1508,495452590436966473),(1509,495452590638293065),(1510,391835709717291015),(1511,66496380738436621734060102),(1512,391843405828882440),(1513,1148557008368713906),(1514,9445872508950931742893),(1515,423386199231766547),(1516,4649011904371877331020),(1517,463918595878494230),(1518,21103766303147813216090663786872250390),(1519,13503584176538181550119),(1520,88255274414892394825711620),(1521,53332488618001),(1522,68725986893841),(1523,68726725287996),(1524,1148555359436914863),(1525,1148557009912447198),(1526,62127776063527),(1527,307043285955912527111399260236),(1528,69826371084375),(1530,9408915964911775596741),(1531,5192923329040899391451792554664023),(1532,7674732831760427630725),(1533,140204712927415),(1534,124809335308436),(1535,53332622811168),(1536,2190750330704319398414422263578668),(1537,2068941968090061800866585428148228),(1539,51683154124822),(1540,8892402627796626940069),(1541,17531416839961858464342022),(1542,508967237542551600),(1543,495452587550883862),(1544,572013781216305199),(1545,454892702778335252),(1546,8560118009301034123397),(1547,1153060608667254963),(1548,572004986935435337),(1549,12685050031),(1550,224859053506566),(1551,1783478785128718412),(1552,1040432131384615062),(1553,9408965508355497320620),(1554,990907379897245829),(1555,1071983720074371111),(1556,454892702644117512),(1557,589329282504743889796995547270),(1558,572025878663061566),(1559,1148550411634647206),(1560,3210062261837581459476),(1561,30830929165428868883472390),(1562,463904850171043881),(1563,463901001410486280),(1564,37783101318059662709833774),(1565,463901001746030614),(1566,3800452665381587591193),(1568,463918595744276548),(1569,69825095983126),(1571,3210048751038498021398),(1572,1062975421308764293),(1573,51682885427219),(1574,100617461989529),(1575,270245118055981061),(1576,391851654649405465),(1577,55531914371117),(1578,4685936917166730846270),(1579,8560104494653659881605),(1580,3800452665382795665449),(1581,161082346160172),(1582,51682885550131),(1583,328789163828871193),(1584,38085258954455229361668140),(1585,38085295888475773427105836),(1586,34156250045217882449068076),(1587,77380144848951916751347888),(1588,69827377856572),(1589,38387564200843729929953305),(1590,255045269358156281734655688708),(1591,2576175538225075449395465706487852),(1592,77380661420846272550281435),(1593,2048766033420227623070914335358982),(1594,508960090381426713),(1595,1035941177416278159),(1596,563003286044237904),(1597,247715573369307155),(1598,68723436593188),(1599,83019436843090),(1600,572024229798355023),(1601,3689691126247949647876),(1602,572013783632502857),(1603,25993897608793307228454916),(1604,463926292795170823),(1605,436891499951816712),(1606,143617668984422448746939432964),(1607,68726725271643),(1608,15053106176229332729888),(1609,68726724976693),(1610,27203708975711765798461486),(1611,596756922851208703378961391785),(1612,62129789599789),(1613,454907547997511750),(1614,391843405828792327),(1615,30829748429675369062522886),(1616,563017031214809165),(1618,67627347927078),(1619,572019281996005414),(1620,508950742586228783),(1621,14647106637931078631428),(1622,508950742452011053),(1623,508960090515800137),(1624,62127776047141),(1625,98531217785703672605704233),(1626,62128782958640),(1627,15089828495700107870212),(1628,123616465476733266517180420),(1629,572025878461669447),(1630,1148550411634614455),(1631,139096677417014),(1632,2250741493062791380996),(1634,906210194089666827543739220014),(1635,76473265944723366846775390),(1636,815242802086527030),(1638,8560329705973257527431),(1639,3579060203603099983897),(1640,463922444773285961),(1641,1837538475210555468),(1642,69825297096763),(1643,1148550411634647238),(1644,1783487578738401321),(1645,9408663734191759081622),(1646,9335137994714801275044),(1647,68726725247027),(1648,77078356138427326098120900),(1649,141304224686176),(1650,123314603001751481291939888),(1651,37480722248671019093499948),(1652,141304223744096),(1653,1148557009174118454),(1654,1153061709319749686),(1655,29140078370836),(1656,2576143347552223279466818176286745),(1657,391858252256043027),(1659,247727119852232742),(1660,99514258472984),(1661,77380587593328781549150249),(1662,1085497268072390852),(1663,123615875099843272185790470),(1664,626467786025566774630070681732),(1666,906210194089666827543739220009),(1667,7010591510957722321028),(1668,69827377356839),(1669,1085493417432424617),(1670,1040457421158785193),(1671,563000534983155748),(1672,391858252457369607),(1673,29319956398883712532529156),(1674,631424986754742959874925396121),(1676,1153061707239112815),(1677,132503634845865),(1678,1031427681043259561),(1679,12819292332),(1680,76775239046128054444212326),(1682,17114587340),(1683,9408884439714383716527),(1685,77075810226509982814887959),(1686,9408979014206778761434),(1687,114903864606728),(1688,9408979020804250853545),(1689,1085494518957596873),(1690,40133852315665),(1692,76473819401112418329657513),(1693,100615448477828),(1694,12282159236),(1695,100615448576132),(1696,572024230469156911),(1697,824253301151547545),(1698,1139543212379906212),(1699,572024230469533743),(1700,23112570688101369780689708677646502398000314450070),(1701,162184005533772),(1702,454896551404675113),(1703,9335097462319832473769),(1704,391843406298685460),(1705,9445872508950931742894),(1706,9335178533710396661980),(1707,1148519072331514009),(1708,567488191759032366),(1709,391843407708028953),(1710,463924093772226582),(1711,279805279438555332391464910852),(1712,140204511453359),(1713,436896996302168089),(1714,631424986754742959875395158166),(1715,636378257737113081443870122134),(1716,1153061709319905470),(1717,636378257774015576790543966358),(1718,77682892871240829436764310),(1719,567488191758958631),(1720,38083487882363923601915926),(1721,1040432131183337622),(1722,1153061709319905463),(1723,8560226109437797523465),(1724,6789226075724599992467),(1725,17115798362061032546993464388738154519),(1726,31133160660864922755940356),(1727,255033179546521786635035754500),(1728,30225285519868054475153412),(1729,9445881522748665872486),(1731,851279296895164548),(1732,72846340961463739788607638),(1733,436889300727177233),(1734,495452589698260999),(1736,54432134520902),(1737,1153061709319626942),(1738,1040433780786299047),(1739,2213848004916915896326),(1740,139105066926284),(1741,139104932995124),(1743,328791912607907865),(1744,626473226597592430477972045996),(1745,70125372315538792245166215),(1746,436896996301938708),(1749,77380661434356521609183406),(1750,1153061709319430239),(1751,1153061709319733439),(1754,105016045502636),(1755,270245118056177705),(1756,328789163828887559),(1757,1130507972356915350),(1758,508967235126427693),(1759,1035888394213449801),(1760,238718270792957957),(1761,574467049787519346382024679446),(1762,1022421581367271574),(1763,6789226072426266378372),(1764,33551455035462749084246022),(1765,29139474219027),(1769,2039904),(1770,71334740861516989100040337),(1772,77380144830941916288123055),(1773,1843272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d342cd802b0f39 0x179c20684050e46 0x58441f87c10ca2 0x5340a2814109fe) (w 0x9bc267832503e6 0x23c3c586510bce 0x2edc530402b89ea 0x2ec41ab83af17ba)) (q (w 0x5d450a8bff0a0a 0x9d63ba81f3899e 0x19442f3826f0056 0xae3c584f5011e) (w 0xac63e28891107d 0xac3e243258056 0x5340a382a686af 0x312c00e87ba89fb))) (q (q (w 0x19cc0738cf90912 0x12b40a686ad055a 0x13d4047863109fe 0xc9408e802b0f16) (w 0xab620a883e803b 0x763e08357003a 0x35406e80fb0d6d 0x2202192ca270506)) (q (w 0x99c14e858f050a 0x16dc15685f50be2 0x1c8c19286ad19d6 0x131c27a86310e4e) (w 0x133c13784c9099a 0x162466243258ca2 0x229c368866f04ce 0x12b432187c317d2)))) (q (q (q (w 0x288c6be43578a0e 0x6d42a28cff0516 0xd5a280c5131912 0x33e43ad8501055a) (w 0x1ab43ce83af0e46 0x13d43188463064a 0x132426684c7023a 0xab632884cf04de)) (q (w 0x9bc192858d0bbd 0xab427c8651099e 0x2ca192c4f5011e 0xae455789db138a) (w 0x2940ea88150ab2 0x130c1db809f0bb2 0x229c3d380e7097a 0x28421abc64317d2))) (q (q (w 0x1d6c34a8a510666 0x16242f88d050b6e 0x2fa445383570cde 0xe5c5e085870f86) (w 0x33e441f86430ca2 0xc94356879d0ece 0xab40b8817709f6 0x474015878b0c62)) (q (w 0x9bc26484cd098e 0x23c328801d099e 0x1e0200ec7c109ea 0x2c1a0f9c26f03e6) (w 0x312c65b42ad80be 0xc9440e88ee864b 0x13fa192cc4b0d82 0x2a421abc411096e))))) (q (q (q (q (w 0x2c1c094812d00aa 0x149602f8a068a03 0x12c42048a030a02 0x1dd40ba85030a0a) (w 0x140632881f306ae 0x4a409680d1141d 0x159e1d78525160e 0x9bc3ba817508c6)) (q (w 0x1334264858d8ca2 0x74280859b899e 0xac27a808f0f16 0xae21f846c803b) (w 0x772280c4cf1089 0x7766538873048a 0xa7435b8c4f1b2d 0x6c401b861f087e))) (q (q (w 0x16964c088071022 0x2d6c66385b70c19 0x167c2ae851716ba 0x1f0c2d2883e8b4f) (w 0x133c00e879d0b4e 0x23c32885e704de 0xb8c16e45a789ea 0x11bc3d4833301da)) (q (w 0xdbc0d681b5101e 0x9bc2678981100e 0x79c16088468bbf 0xc9419b80630b8e) (w 0x229a300c4cf10be 0x18043d48745149a 0x145c57c8181034e 0x1eec2ef87c30aba)))) (q (q (q (w 0x1c8c3a985a70912 0x28543808727075e 0x211400e859f0f16 0x14142018503095a) (w 0x19442f3826f099e 0x9bc13a84f5011e 0x13d404786510bce 0x9342e342758f16)) (q (w 0x185c40785a78cf6 0x1c241f981dc8c03 0x12c428284090e06 0xe461946678a06) (w 0xd52334c46908d6 0x105446c83a100c6 0x172c104844c8e0b 0x1d4c382836f1a0a))) (q (q (w 0x2fbc37f87010e22 0xa7443c4209882a 0x9bc104883e8b97 0x1324328851b099e) (w 0x1632158c2b1099a 0x1dca2c6c5030962 0x60440581e50582 0x2e8448a8081055e)) (q (w 0x3b42b387770efe 0xccc2f68cb308de 0x185c21d880f0cf6 0x199c38086690e3a) (w 0x12c420a84090b1a 0x140c28281f3095a 0xac42cd82b10ca2 0x23c00e878b04ea)))))) (q (q (q (q (q (w 0x118c13741f389ea 0x19440f98bff099e 0x16120f9c4f5011e 0x60429b85390a2e) (w 0x17dc0f5834b0b12 0xe5c1358069135e 0x7842a28d0480d3 0xf0c35a85f70ea6)) (q (w 0x23641d0806300b2 0x133c30d843f08c2 0x3564150426b899a 0xb1416381af03be) (w 0x37c0ac41df8506 0x2f1416183010542 0x1adc3678cd90512 0x37e2fb80f90d62))) (q (q (w 0xdac391875b0c01 0x1e7407385df179e 0x5340a384b70546 0x187c13784ff095a) (w 0x16943ce4159887a 0x1c9c3ad86010bbe 0x56420684050e46 0x4ca0acc26f087a)) (q (w 0xc9407387a905c6 0x14403183af0f3a 0xe9c25884b709fa 0x217a13ac17109fe) (w 0x6b445787a90582 0xd2c13a839d03ce 0x145c57c85310302 0x11ac3e180ed0aba)))) (q (q (q (w 0x56460c8469100e 0x1f142cf87c504de 0x7427a808f0ca2 0x299a0acc78b03e6) (w 0x1c1421f806300b2 0x8241b5846911b2 0x105427f83570962 0x5642f386ad0ce6)) (q (w 0x13d404786310ca2 0x5663c5801d0a36 0x6d42fb81e301bd 0x18c02c83c50786) (w 0x345446c83a10f52 0x47429d836f17b6 0x33fa0f1c5e70f96 0x1d742ad8ceb035a))) (q (q (w 0xf0c2f88d050b6e 0x85a13ac65104de 0x16242d685f115e6 0x30aa158c64317d2) (w 0x12f41db80a50bb2 0x77c3ce88a70cde 0x1f2c3218be9057a 0x19bc11b8216814b)) (q (w 0x98c25e813b016e 0x5a42fa83b7086a 0x4241a385b70bb2 0x14405287a919d6) (w 0x119c1b8827513ee 0x1d9c1dc839706d2 0x145c31885e700d2 0x78c3e182b117d2))))) (q (q (q (q (w 0x1324104864304d6 0x1e2c26684f90a36 0x133c13787cb02e2 0x13ec27a808f0ca2) (w 0x740ac84c703e6 0x78406f8cea814b 0x14dc2fb85490302 0xf141e182750a62)) (q (w 0x11b403180590696 0xac405288d90742 0x5c40f187c30a2e 0x1f2c32184f9098e) (w 0x1334264820904d6 0x133c137801d0a36 0x13ec27a808f0ca2 0x4743c5815903e6))) (q (q (w 0x252c41f81f31296 0xc2c237401d83e6 0x166403836f0c36 0x18e26484b10a05) (w 0x2961b484671b85 0x186c21e88951791 0x37e4c088070372 0x4ee0a6814710f1)) (q (w 0x566448841509fe 0x141428184b11405 0x78606e818e83bf 0x1b54234803901f9) (w 0x1c0c30f8287103a 0x5340a384b10546 0xc941d741e386ae 0x12c4282840517fe)))) (q (q (q (w 0x7843e041f38a06 0xbb442941f383e6 0x19b46da8d688413 0x9ae321829b12b6) (w 0x9d655e8d251b05 0x13fc206840501be 0x1a642f3826b095a 0x17543ce40df8f96)) (q (w 0x1f2a06fc0df0f96 0x37e41f80df0d32 0x1e743b381031719 0x3c135c1db0dae) (w 0x28540f983af064a 0x2ffc422801d082e 0xbb606f883f0a0a 0x312c0f08cc1152d))) (q (q (w 0x217c19b828311de 0x743e087c30ad2 0x9aa180c0df1066 0x5dc47d856918ae) (w 0x20cc10882150f86 0x1b5c3ce80e710a6 0x37c180801d03b6 0x3f206fc83f05da)) (q (w 0xdc21f86e50d7e 0x260440380591022 0x1f2c3d48d310f86 0x37c08e801d03b6) (w 0x20440d689ba81fb 0x2a3c3e18981100e 0xbb60ed88410f52 0x10f43718c810e4d))))))) (q (q (q (q (q (q (w 0xc0640380590c2e 0x37c00e82ed01f9 0x209410440df907e 0x5ec5d781f30f42) (w 0x224420b876b0106 0x141420180df003a 0x8ec60b40fd907e 0xd1c5a480b70d5a)) (q (w 0x2dc4084817b04ee 0x1643fa81cb1a86 0x20c03187270dc6 0x105c3d9876b05ce) (w 0x13d43188891080a 0x2ffc06f801d03b6 0x140c25685050806 0x127a07ec83f01fa))) (q (q (w 0x2f3c07681f386d6 0x12b40738b99001e 0x56427f879d04d6 0x1f043e28767082a) (w 0x3f406f801d02ee 0xa8c1b58c5c8413 0x39c3ce81e383c6 0x13fc0998147029a)) (q (w 0x1d9c20a81090106 0x5dc3e288410f52 0x8240b8811d03b6 0x20fc07e80df003a) (w 0x2e2c19b829c81bf 0x20bc3ce8a9701ba 0x1dc39183af064a 0x2ffc28d86510b3e)))) (q (q (q (w 0x12b428284051122 0x22443e285030962 0x179207ec0df003a 0x20c2a78baf013e) (w 0x2d62104c60d02f6 0x2a5c3408bf1063a 0x184c306826f0b6e 0x13fc201840d080a)) (q (w 0x1d9c3ce827d0276 0x179c2b9859f00ee 0x5dc06f801d0ca2 0x18b4612407781fa) (w 0x9ac256836513d2 0x56427f86d70f3a 0x5dc03b87c5082a 0x37c00e81db01fa))) (q (q (w 0x20bc42487c280ef 0x1b9c02c851b0f52 0x101425684b1075e 0x1944282850317fe) (w 0x20ba07ec5e703b6 0x4241768b2108ae 0x5dc42087a90ece 0x76c32885e701fa)) (q (w 0x1dc06f851b003a 0x353c465880081fb 0x158c4248b611746 0x1b9c02c87f50a2e) (w 0x12c43d982e7075e 0x140c5ff8891080a 0xe5c0ed845f0a0a 0x5340a381e280b3))))) (q (q (q (q (w 0x2d3a09dc41509fe 0x4ec3d4879d01ce 0x7407e80590f8a 0x16603b80df023a) (w 0x10e3dc80430ff5 0x20fa03bcd210f71 0x9f4104405980b2 0x1a646d78d6881bf)) (q (w 0x3e607c8caa81fb 0x2b1409dc0310d6d 0x9146ac887901aa 0x307c07c82c7058a) (w 0x132426684cf0f3e 0x1f1420a81e10506 0x1f040ed86d702b3 0x22520f1c059003a))) (q (q (w 0x2f2c28981b905fe 0x179c34c82751386 0x1f043e581e30413 0x16426484cd099e) (w 0x1324266820883c7 0x56402c84cf0f96 0x1a520acc0590f82 0xd243e18bcb0b6e)) (q (w 0x39c429864317d2 0x5643ce87c10f96 0x133c263801d03c6 0x924569415980b2) (w 0x78e5e589c30e02 0x21346da84551a15 0x20bc13787cb1ad2 0x146c267801d0ca2)))) (q (q (q (w 0x8262cf85e70536 0xd5211dc15900b2 0x9ae1d283a1002a 0x119c1b78bdf058d) (w 0x1c543a98bef04d6 0x13342678c1f0e02 0x155a13ac4150992 0x1f0c0d685170ac6)) (q (w 0xda4233836f058e 0x141c13a83c10742 0x146c32887c5082a 0x16400e82830476) (w 0x40c027423b82b2 0x35841b2800d071e 0x2d5442988a917d2 0x67c07384370c86))) (q (q (w 0x76c36b879d0f96 0x117c0ac823b009f 0x16426784c7003a 0x1a646764159872e) (w 0x36fa176c4c70477 0x237c5b885b712aa 0x190c3e087a9068e 0x131c00e87cb03b6)) (q (w 0x56417fc059099e 0x9ac38a8c1e864b 0xe3e1d083c106af 0x16dc28384b717dd) (w 0x19443e28ceb082a 0x8ec28d84c9099a 0x5641928059098e 0xf1667c879c8477)))))) (q (q (q (q (q (w 0x1dba1c7c38f0a0d 0xe3c201841701be 0x167c64b804306de 0xb9c28d83970ae6) (w 0x117c26787b90212 0xda41b780768087 0xe3c20a880080ef 0x133c03b851b0086)) (q (w 0x740ac83250476 0x326c0f1404380b2 0x1a343e187c106de 0x133c26385e70d32) (w 0x10c27d84c9099a 0xaa03bc64300b2 0xd3460f86b701f2 0xdbc4cb83a106a2))) (q (q (w 0x16dc50287008057 0xccc0df86950dc2 0xdc416382c5048a 0xb1a06fc4c708ce) (w 0x1b8c07c80030276 0xe941a8834d183e 0x1f1401580df0742 0x190c26484cd03b6)) (q (w 0x16402184fb003a 0x1de3e080770506 0xac4298be90f85 0x1b5c3e0879d01ce) (w 0x190c27d84c703b6 0x7402c804300ee 0x1ad421f8cf28057 0x2a4036c06d0d8e)))) (q (q (q (w 0x1f1413a83c30bee 0xe841d280150412 0x76c328836f132e 0x10c27d811d003a) (w 0xa0c015851b00b2 0xda423388b480ef 0xd2c15885308153 0x7b43e280a90742)) (q (w 0x1dc3e185170ac6 0x10c27d84c7003a 0x1de141802b00b2 0xe841d2801500d9) (w 0x13a036c36f132e 0x7422f802b00ee 0x1641cb84cf098e 0xae02c84cf0f96))) (q (q (w 0x359a027c6230ab5 0x1ea468a8a6d0212 0x76c42082ff05da 0x5c402c84c7003a) (w 0x1f2c321802b0086 0xae41f8059099e 0x1b02021c36f1701 0x11ba02cc0db01a6)) (q (w 0x1e7c60f8505073a 0xf7c2588a9080ef 0x14142818bff08de 0x307c20986ca8153) (w 0x1b1c03b806f0152 0x4406886b70d6a 0x76c094812d193a 0x743ba817501ee))))) (q (q (q (q (w 0xac3ba406f8056 0x14f456882de80ef 0xd6c1d640a9835a 0x2b5c45340df8aee) (w 0x4ee14782e10652 0x56630d84610a81 0x1b1207ec0fd0f89 0x4a4096843f01b6)) (q (w 0x6fe237837708d6 0xc740548c650a85 0xa9c30c861d050a 0x4bc3628013054a) (w 0x76c23280d90962 0xd1c07880f501da 0x10f46a5830a8153 0x6fc05484690c36))) (q (q (w 0x2244204841b0f52 0x140c5ff84ad01fa 0x1bc00e81db0a0a 0x1f2a054c79d00ee) (w 0x1bc00e81db0602 0x1f2c4228cf081fb 0x1dc0548bff01fa 0x1c1c5f8870081fb)) (q (w 0x10243e581dd0b72 0x1bc2828bff01fa 0x2043e1879d0152 0x36b43d940a98056) (w 0x1cfc18540fd829e 0x4bc2338b070026 0xebc37180d90252 0x118c26484cd183e)))) (q (q (q (w 0x740ed82ed01fa 0x1e743e5807700de 0x2043e180a9099e 0x2d4c5e940a98056) (w 0x4ec6958d1d0a32 0x14ec3d482e1051e 0x74054802b00de 0x3f603787a88057)) (q (w 0x53e17080ed10d1 0x35f402880d7024d 0x10fc2be846f040a 0x49e408846b0f76) (w 0xc9c4538d1b0386 0x19ba0dfc14f05c2 0x346c43086470c06 0x340e4812704e6))) (q (q (w 0x53c0df8b4d01c6 0xb8403b87cb142a 0x2ffc00e80a916fe 0x3f43e28503095a) (w 0x1ee413f81de824f 0x53e015812700de 0xac09383030f95 0x2a40a7801d05c2)) (q (w 0xd1c0718d068057 0x1ea41708b7f13d6 0x15dc44141278f96 0x49e2678126829f) (w 0x2a4037801d0056 0x6fe29387ca8057 0x25540cb833f05ad 0x76c09d88f50f86)))))))) (q (q (q (q (q (q (q (w 0x1f0a0eec28f05c2 0x3b40df41ed8056 0x7740f68c210396 0x74170802b00de) (w 0x7409380fd0152 0x1dc0ba80a900de 0xf341e58530803b 0x9cc6ec402b886a)) (q (w 0x7bc16f406f9aa6 0x19ba03bc62b1b8a 0x2a63118bfd110e 0x12143ba40fd8302) (w 0x7467180bd024f 0x77667d87c0837f 0x7b63e184e30f75 0x6fe0df878b0f52))) (q (q (w 0x1dcc3bf8bc10ef9 0x2f20f7c7770ee2 0x6fc00e8ce30902 0x74671808e817b) (w 0x6fe1b78884811f 0x23c3c586a703b9 0x1ac54c8b8283bb 0x18943dd879d06de)) (q (w 0x1dd43c581dd1aaa 0x23c35384c1090a 0x18440b98bbe83bb 0x33c20185b7126a) (w 0xdbc03583a51796 0x1e2c3dd85d715d2 0x18c42c187750f82 0x13043538bd51aa6)))) (q (q (q (w 0x23c05e81dd090a 0x52c1b78b6c817b 0x1e2c31287bb0eea 0x2f42cf8b411aaa) (w 0x1a9c26081dd090a 0x23c24087c3011e 0x2f600e87be811f 0x1e74515869f0f95)) (q (w 0x1eec26087c50f82 0x1e2c05e808f0f86 0xebc60e8d008297 0x2f242a38511036e) (w 0x23741a583bb07de 0x2fc41b781bf10da 0x138c65f81b78b72 0x1f143dd84850eea))) (q (q (w 0x16140a587c3003a 0x1e2c05e8631011e 0x1f040db81268297 0x1f0c3e287bb1456) (w 0x743c5814b19d2 0x2f4318808f0b0a 0x16dc41a8b6a8297 0x2f045e587cb0f52)) (q (w 0x137469641b79456 0x1304321883514ca 0x131c0be850e83bb 0x1d9c0ee87cb0682) (w 0x23743d484030832 0x1f04242877509c6 0x1f143dd836f036e 0x1304047878b0f86))))) (q (q (q (q (w 0x19f20dbc14b017a 0x3b430a81ad166e 0xa3c4b18bc90a8e 0x16e41b789850f52) (w 0x1e2c3e187c50f76 0x740a581b719d2 0x120405e408f811e 0xb7a047c08f0297)) (q (w 0x10ac5fb41b7822a 0x2f20eec01d19c6 0x121405e4209824e 0x204433c87ca8477) (w 0xdbc07b8c511702 0x29c1a1826084eb 0x9cc13a87a90272 0x16dc0d681dd1aa6))) (q (q (w 0x23c3dd8bcb1386 0x2f4260801d19c6 0x2f424087c10412 0xc544508b3483bb) (w 0x743df84c1109e 0x1ea407b89fc84eb 0xf4413a879d0276 0x190c5a3884f13a6)) (q (w 0x9d600e87bf0982 0x1f2c13fca2b1bb5 0x743df87c504ea 0x9fc67442b18f82) (w 0x1efc3e287c10562 0x23c00e820903ba 0x9fe50c8bda83bb 0x29c2158c21b137d)))) (q (q (q (w 0xddc23742e780c2 0x10fc5eb42ed81ea 0xdbc4368c6c85ff 0x13042558d548603) (w 0x258c16085468617 0xc2e353830a864b 0x1f2a09dc13b1a39 0x7465f43719702)) (q (w 0x746748371071f 0x204433c89628797 0xf361b780f71656 0x1ad420780610749) (w 0x9140de86e10e02 0x2f242a386150cfa 0x16e41f78d8d17e2 0x21b41e583cd0f8a))) (q (q (w 0x2f418581db06de 0xdc20dec0bd1bb6 0x12043d487bb06de 0x33a43ce87cb0276) (w 0x8240de80bd003a 0x11ba09dc08f03ba 0x3dc62889630cf2 0x38c1948dc68617)) (q (w 0x2d3c5bf8d1d05c2 0xdbc185879d0f52 0x2f409d8ddb037a 0x23e04781dd0412) (w 0x1ad41a780610745 0xfac26c8bd90e76 0x24644b1846f087a 0x21b41b780f7132e)))))) (q (q (q (q (q (w 0x23e04787c28277 0x246a0dec1f308dd 0x27bc0eec08f003a 0x131c58841f3817a) (w 0x1eec0358157025a 0x30c21a7c5e70f16 0x1e2c3dd834f01ae 0x1304047853b03e6)) (q (w 0x2f411d877501ee 0x1f042eb8ae883e7 0x354c0f987a90f16 0x1dd426086a717aa) (w 0x7ce0ee80bd0476 0xdc63c58c310f75 0x24d40b989910ecd 0x1e2c3dd85d1039e))) (q (q (w 0x1dd41b887a91aa6 0x774353823b011e 0x7cc06780bd0982 0x3dc4fe87ca83e7) (w 0x77400e8ce90eea 0x89a1b8c23b017a 0x163c42b8269030a 0x50c09f8161018a)) (q (w 0xcd40968145028e 0x1ac61883ef066e 0x1eec3e280f70bfe 0xdc43ba878b0f82) (w 0x7cc2c3823b011e 0x2cfc4f241858c62 0x35c0b88161158a 0x4b40a3813f01a2)))) (q (q (q (w 0x278a113c06b0256 0x35cc4538a89138e 0x23c328822701da 0xfbc147829b0982) (w 0x5ac065845c844f 0x343b3809d17f2 0x3b408a810f1a6a 0xc9c4538d1f1ae6)) (q (w 0x24321b8c28f0652 0x98c05b80b3007a 0x276c4f681eb0ece 0x14341b88a4b0302) (w 0xe3c113850b0a12 0x1eec3e287a900d6 0x18c43ba878b0f82 0x8ec0ee84c1011e))) (q (q (w 0xf60c281f3017a 0xb3c2858b670cdd 0x229c1998d1f0626 0x19cc6b982df0136) (w 0x5cc65f80ed0ece 0xa3c0e9812b02e2 0x1ea4006806b126a 0x3a43ba878b0f76)) (q (w 0x61401e80cf01c6 0x774260808f003a 0x7cc2c380bd0476 0x24c435e403d8c62) (w 0x120401e41859452 0x74c0db403d817a 0x4e4211806e836f 0xf42b481dd0982))))) (q (q (q (q (w 0x1be05e86a7011e 0x82401e82750f95 0x4e600e8ce900de 0xa5c33c85c11035) (w 0x34464e803b0d82 0xfbc094812d0022 0x1f14047853b01ee 0x4e403787c10f76)) (q (w 0x7ce01e81db0412 0xebc3608acf1a21 0x4fc0688161018a 0x49406b81470286) (w 0x1b9c00186c08287 0x18401d8679052e 0xfbc2d8812b193a 0x7cc0a1822781ee))) (q (q (w 0x50c4f587a88287 0x1f043dd87c507de 0x2f4260808f0a76 0x82401e81db03ba) (w 0x30820a1c13900de 0x3411387a9022a 0x3a43e087bb0f8a 0x4e40a180cf01c6)) (q (w 0x23c29d820900de 0x120401e81db03ba 0xaac102403d817a 0x2b7c337406f8402) (w 0xae209cc6270c5a 0x2bba0a1c66f0a5e 0x109452983b70696 0x131c2878403085a)))) (q (q (q (w 0xd3c3e283ef13ca 0x5c43b380c10f96 0x30c40968d3501ae 0x1e2c3ba806b01ee) (w 0x2f424284c10a76 0x26341d140c1811e 0x7c1a5825104aa 0x7ce28b8b1f0a6e)) (q (w 0x7c35b83b90e4d 0x7ac0f382630366 0x229c04e81f30302 0xad200fc3290cca) (w 0x58400f8a4b0272 0x5c40a3813f0ece 0x34d428580d101ae 0x3dc1f78c31025a))) (q (q (w 0x1dd417a87c500d6 0x3043538ce90f16 0x1214260801d0c62 0x23c01e80bd03ba) (w 0x30c43ba401f857a 0x121400f80cf0f16 0x131c0b5401f817a 0x117421d80cb08d6)) (q (w 0x4b4006817106ca 0xd0c076810f022a 0x1ac14780a31ae6 0xc9c453878b0f52) (w 0x130428b845f1696 0x23c01e84850eea 0x28e05e81dd003e 0x4541558c490019))))))) (q (q (q (q (q (q (w 0x229c4a78d73132a 0xf428b86650cbe 0x3522060c28f011e 0x117c68f817d1a7a) (w 0x27b40f38767035a 0xae40c081a5034e 0x1f14035828f0182 0x28c353878b0f52)) (q (w 0x77424284c10eea 0x7c047803d017a 0x35cc4538a308147 0x1ac147812b01da) (w 0x33c3c587750f52 0xe2c32d85368183 0xb7c157833315da 0xa3c0e9811505b6))) (q (q (w 0x1a9c67487a9001a 0x28c07180e90182 0x130428b801d0c62 0xf405e81dd090a) (w 0x763dd801f011e 0x34ba00fc1a71891 0x27403780b300a2 0x34d43b3827102fa)) (q (w 0xc9c45388fb04be 0x954100406f8696 0x23ec10b899f102a 0x28e1498291001a) (w 0x50c3d480f700dd 0x145c2b18d4f169e 0x114c317406f9a1a 0x34e43ba80a300de)))) (q (q (q (w 0x13046868d4f1116 0x158c28b819f163e 0x2f400e81dd090a 0x2f46ed808f007a) (w 0x1a8c3e3401d8296 0x1eec1a087c4807b 0x1a94037c4cf0f86 0xf432888390f8e)) (q (w 0x23e24587c6807b 0xd043cd40a3803a 0x1e3c3c9894d0f2a 0x5543ba40b388be) (w 0x1eec3df878b0146 0x120c3c140a38f3a 0x2f6051801d090a 0x74060c4830f2d))) (q (q (w 0x744cc87f08197 0x28c06584830d4e 0x2fec51588028197 0x1ff400e84e30f6a) (w 0x304241801d0fe2 0x28c05e80cb003a 0x2f424187f6817b 0x1f5205ec0a3003a)) (q (w 0x28c00e80bd0906 0x2f424187a2817b 0x1f1a051c01d0146 0x28c2bc80bd803a) (w 0xcc424581ee8183 0x562065c5810146 0x131c5f58bdb0b6e 0x2cc3c480f708de))))) (q (q (q (q (w 0x236c3d940b386de 0x32c05984df0f5e 0x3042c080bd0662 0x7401e836f0146) (w 0x1dfc1078b2c8167 0x30600e87f70916 0x35c46380ed02ad 0x1fec267812f019e)) (q (w 0x3043d882e50cd6 0x1ac3f3820f0bce 0x743fb848b0efe 0x2cb43d840c18f26) (w 0x1ac06085810662 0x28c245820f0efe 0x1e4c3f3801d0fee 0x1eec00e803d0166))) (q (q (w 0xf424180bc807b 0x19ac43187ca807b 0x28c59687a88147 0x1dd420a817500d6) (w 0x2043c587bb0f8a 0x2f4245803d017a 0x15e424580808147 0x2cc05187be8167)) (q (w 0x2f4241803d017a 0x190419a867e807b 0x15441fc85e08147 0x18946dd847704b6) (w 0x18d2059c6910d26 0x3062b582e91ada 0x16ca065c0e91369 0x10e429682350bf2)))) (q (q (q (w 0xcc41a289111552 0x4fe2e789cc8273 0x1ada0a1c6a31601 0x6bc646414b81b6) (w 0x1adc259872682af 0x5ae0a3865882b3 0x36420eec3c30b31 0xb1a0f7cacd07c2)) (q (w 0x34c06d81571402 0x743de41f38506 0x4b455a83a48413 0x1841418c86844f) (w 0x4a409782a3005e 0x8ee076812a846b 0x7aa12dc04d05bd 0x62403588ff047e))) (q (q (w 0xa5e1fc860e84eb 0xb3e28b8d950ab5 0x1a02189c3231475 0x4a21a1c4d10b7e) (w 0x22ca1a2c12d0022 0x1ab21a7c1bb06ee 0xdc6338866f0c86 0xdde66b804d185d)) (q (w 0x23021c5c31f1b6d 0x1a21c7c1a71352 0x1d3c2ce40698832 0x104450243cb8de6) (w 0xfbe2af8534879b 0x73c387825d1635 0x18ec61c44138422 0x106625c8a410cae)))))) (q (q (q (q (q (w 0x10964b18a0d08dd 0x4bc07680cf118d 0x12d4329442b825a 0xef61e083bc885b) (w 0x2b22188c31109ad 0x16ac29b4437959a 0x190c34c899c8873 0x6ec1b9854688ab)) (q (w 0x11961f8839288c3 0x16e440b8ae112c5 0x4944d3840a893f 0x296c1364125819e) (w 0x12de19a849c8957 0x1092260c4af156d 0x28ec43c442581ee 0x137e147862e89bb))) (q (q (w 0xd3407b834f0e59 0x162c289852306a2 0x13f625c8c74869f 0x142619080d9125d) (w 0x215a291c5b91791 0x12cc18d83231a8e 0x11a2296c98b0976 0x13fa297c43d191e)) (q (w 0x11b22a4c4150992 0x12a41db454f8c2e 0x159e28b83870c5e 0x292c29a855d1665) (w 0x2d3c1b281a7003e 0x198c29b45798a2e 0x112418745818556 0x2e94452458396d2)))) (q (q (q (w 0x30e419186548b0f 0x290c296458d8de6 0x14b62c586391356 0x1ee22c7c0d30d69) (w 0x2224440459b89c6 0x18402b83008b3b 0x169625a85068603 0xe1c09f45b1881a)) (q (w 0x36419082a6827f 0x27c21380ae8b67 0x175e2d085308bab 0x11ba2efc3211a1d) (w 0x1ac54345e1899a 0x52e069814a8bdb 0x2da2fcc06b044d 0x318a0afc0b102be))) (q (q (w 0x144c2a288270492 0xe6455582268c03 0x15c49143998736 0x5ae0a2816a8c1f) (w 0x1d61c280750759 0x1962308c3e51865 0x29a232dc3230b26 0x35c4162465f8b2a)) (q (w 0x1c9c0ac8a0a8cc7 0x19961dd835482b3 0x285a1f7c51707dd 0x86c15344e789ce) (w 0x1a845404667843a 0x2e9c4c9846e8cd3 0x25f458d467181ee 0x3aa209c4730826))))) (q (q (q (q (w 0x268c09a40eb800e 0x1a9613485f68d3f 0x250a353c4150be1 0x1afe25c86ad82ea) (w 0x154c2aa804d11a9 0x1b162d08cfc809b 0x1624363c6391479 0x27dc0ba83988d97)) (q (w 0x18321ccc06b11b6 0x46423b46cf84c6 0x18402b86b68dab 0x53e0d0814e8dcb) (w 0x1b9e66b83770721 0x9aa382c5a319f9 0x13ac535470f8e2a 0x157409f44eb8ba6))) (q (q (w 0x169e2d3867e827f 0x2af2396c07113e1 0xcc1be47338d32 0x2da1bec3a1074e) (w 0x2fc5c846058c0a 0xe0406f473f8932 0x4dc06640df80f2 0xe061108528819b)) (q (w 0x26241268cd50671 0x1c8c38586390cfe 0x3ae00580ea8a53 0x2a32385c1791031) (w 0xd9420547459546 0x2dbc12e889e8e97 0x1a643a6c6430d22 0x1d7e42c8c228ea3)))) (q (q (q (w 0x178a08bc1170711 0x158c6a7438984ba 0x36c2c747618a2e 0x7be1ef81ee8b1f) (w 0x94e182822b04a5 0xc161c883f71559 0x1b0a3b5c3851999 0x1b0e14782b505a2)) (q (w 0x260c3b7c25d05bd 0x272c1c84783839e 0xfe44be8113076e 0x2c2ab855505be) (w 0x18bc46b830d0c9a 0x85428b828f0892 0x38c36147898426 0x18bc18783090f12))) (q (q (w 0xc3e14785170892 0x8e4361c0e30571 0x73c10b81a50a66 0x1e26187828f0a2e) (w 0x1a2429985a30711 0xb6c3178217055e 0x30c063878305be 0x155c1fc830f051e)) (q (w 0x31e28b87890aaa 0x69429982390571 0x1e3e4618d98855f 0x18bc3c78ab90751) (w 0x1e0c08980c90722 0x31c15782171a4e 0x1e242ab855507f2 0xa3c28b800b061e))))))))) (q (q (q (q (q (q (q (q (w 0x285c2eb83b6818f 0xb7c186862f088e 0xa3c2a883910096 0x145c5268af5042e) (w 0x69c00640c98b9e 0x321d4c1d3061f 0x74c1d485519182 0x31c06485570753)) (q (w 0x69c2a840c98a2e 0xea42aa4551801a 0x14d21d4c0c70a2e 0x18bc0d282af08a6) (w 0xb7c4be8689067e 0x74c2ab804b0f06 0x31c14785170aa2 0xd7400642af8752))) (q (q (w 0xea415780c90ed6 0x1542064c0c70a2e 0x3332063c517018e 0x145c06480c7071a) (w 0x16ac19f864e818f 0x3261d9830d0b5e 0x69c1db83630871 0xe7c483850e855f)) (q (w 0x35e44bc43638806 0xe7e1478a2105c6 0x347c16f804b1a75 0xea614781a7034a) (w 0x10e6063855d0f89 0xd54000801b0381 0x1c0437f86e10e22 0xea61d485368383)))) (q (q (q (w 0x101c0e0852f0b12 0x22141a588dd081e 0x1eec3de87c900d6 0x1dd43e3878b0412) (w 0x14ec28d82bd0872 0x158c2af85610a2e 0x31c2a6839f06d2 0x7c251887a8383)) (q (w 0x3241d4439f8e96 0x2da416f856706be 0x18bc1cf800d0226 0xe341c3844510ba) (w 0xa3c28b854d0382 0x13bc32740c9818e 0x11141af845d0986 0x11dc2548aa70952))) (q (q (w 0x3240898b690b06 0x145c14784450c5e 0x19841ea8b328383 0x1d2c0d3801f0572) (w 0xff43438388873f 0x74c23b855b05be 0x3a41cf43a98236 0x3407181c0873f)) (q (w 0x111431783a9073e 0x31c2ae828f0a2e 0xca415c41c18192 0x73c3b7439f834a) (w 0x3241478217059e 0x1eec4c78766839f 0x143405b81270f8a 0x13c434986af0a16))))) (q (q (q (q (w 0xd2c50b83470bb2 0x8ac11b80870a6e 0xae4171864f0472 0x73c0d2890f073e) (w 0xa3c5b485830952 0x158c2af855d0ac2 0x38c0058009018e 0xb3a004c517129e)) (q (w 0x2e1848217136e 0x25ba004c10f0011 0x45459e422b8c96 0x8e400f800d03a6) (w 0xa3c28b81a50572 0xed42f142378012 0x19245fa43a98c9e 0x340e9855b0752))) (q (q (w 0xae411c8581003e 0x145c1088213034a 0x324063855d051e 0x15e469f42398012) (w 0x240e7864f0766 0x157c28b828f0c5e 0x69c69f43a9818e 0xc3415c82df0767)) (q (w 0x32411583a90612 0x145c147862f0012 0xc2418782b88457 0x8ac2a581d3059e) (w 0x2406480c70472 0xb8c28b828f0c5e 0xedc261845c8457 0xb3c10b85dd142e)))) (q (q (q (w 0x8ac3228647073e 0x145c147862f0192 0x243c00582b48457 0xa3c28b862f0456) (w 0x2c7c1db400b8192 0x8ae22382ab065e 0xae211cc4c30cdd 0x26dc2ee822b0766)) (q (w 0x145c16781cf042e 0x2c00480c9051e 0x31c2af87c68457 0x1f2463487ca8557) (w 0xec4157816909ca 0xc1c18a8589088e 0xb4044817d0572 0x12442b181a707b2))) (q (q (w 0x7c0e0855f0ac2 0x2414781b7001a 0x31c1af85170016 0x51c0a28ad88017) (w 0x34096812b003e 0x347c66d81b701da 0xa3c10982150bc6 0x156c1d880090aba)) (q (w 0x1eec03580c90a2e 0x31c2b1878b0ac2 0x8dc2f140898eea 0x1f24044822b0422) (w 0x704063855d0412 0x32428b855b0762 0x5a60d28b768113 0x84e2f1833f036d)))))) (q (q (q (q (q (w 0x157414781d30ab6 0x8541d880c9018e 0x145c1af81690456 0x2c1688088846f) (w 0x28844da82ab1a3e 0xa3c1158237001a 0x145c1af81690012 0xa3c10a82128017)) (q (w 0x22408a81ce8113 0x3a400681d30ab6 0x324063855d0016 0xd7c0b483b10012) (w 0x2c641db400b8a2e 0x273c3e585d90d12 0x16dc3e382090f92 0x156c005828f0666))) (q (q (w 0x704064851703a6 0xa3c0db80c70abe 0x16b4193822a8113 0x69c00f85790572) (w 0x22400680e91442 0x157c14785170016 0x8e2004c009018e 0xcfc3b08b1f1b0e)) (q (w 0x74c004851705be 0x2c7a005c5ab0c86 0x190c11c401f8a2e 0x361c1188bb28113) (w 0x2428b801f0112 0xedc00582950b56 0x15845a384908017 0x42c08d855712da)))) (q (q (q (w 0x145c2d5800b0096 0x25ca005c3b703a6 0xf6c2858b3d068e 0xbdc16e401f897e) (w 0x124422284770d16 0x155c2b0896d003e 0x14dc11981d30ab6 0x7e5b080090a2e)) (q (w 0x1e7415083210f91 0x18bc34482de8113 0x31c1408088818f 0x2260e9855b089e) (w 0x2241ed87130115 0x604119801f090a 0xedc0048a170a6e 0x145c2ab856116c2))) (q (q (w 0x34005811503a6 0xcfc14a81b68017 0x176c00585af042e 0xedc0e985170ab6) (w 0x285c298400b801a 0x48c10b401f8b5e 0x158c5978d270336 0x22417b883a8113)) (q (w 0x74c0258009142e 0x226006800b0906 0x285c1f78b1715f9 0x2404484910d36) (w 0x2c0258385071a 0xf4c57e400b801a 0xa3c17b408987b2 0x1c12063c2df05ba))))) (q (q (q (q (w 0xc441640c986b6 0x3645cd40318066 0x14945e686b68217 0x5a630f8d108247) (w 0x6de4e08b45104d 0x18dc30a8b250d29 0x26ac1df8b8e8383 0x9344c441cf877a)) (q (w 0xa640664213901a 0x8ae0be8822819b 0x4e2118c0e9071d 0xdac2f041398d2e) (w 0x8e60698dca846f 0x1a214cc06b0601 0xd64362406983b6 0x1a843248c708557))) (q (q (w 0xb3e19f89d0855f 0x188c46b82510aa9 0xebc26985a68603 0x22ea184ccd30eba) (w 0xc3618f8c690446 0xc3e1d786390b19 0x195a193c2111365 0x7921afc63b092a)) (q (w 0xf8c504438f94fe 0x13fc4bf824d0bd2 0xb121d4c80d1312 0x11aa17ec2fd05f6) (w 0xece07b89190c22 0x21fa1dac3e51975 0x26221dec145028e 0x151a1ecc3e307c2)))) (q (q (q (w 0xe8a1edc245049a 0x1db21f1c3a50cca 0x14fc42343ef82f2 0x3dc18584cf0873) (w 0x3dc2678bc688a7 0x1a742e6869e8953 0x192427486908987 0x156402382608a17)) (q (w 0xc2023c55d03a2 0xa4c5864031805e 0x2174577800d0946 0x111c1ad851706ba) (w 0x19342238b0c83a3 0x34cc10b83b7052a 0xaac0648517149a 0x120439c87ec84c3))) (q (q (w 0x11ec3f184890f0a 0x335c40282610f6e 0x74449e87a4852b 0xedc07b84810fda) (w 0x98415587850f6e 0xdfc1c287e30912 0x77a0e8c2950706 0x1adc36081df983e)) (q (w 0xa560c586bc84c3 0xdbc2678af118a9 0xe0e14782da86ff 0x4ba1c2ca2918f5) (w 0x1692156c129055a 0x133426483af1406 0x314c634450d9922 0x50443f450f8b2e))))))) (q (q (q (q (q (q (w 0x133c25781610a06 0x58626782128283 0xe9229bc1b10a89 0x1d5438086e51776) (w 0xe9a2a5c5c90ea6 0xb122a6c34d051a 0x9ec0b242c5923a 0x156e30e8a2482cb)) (q (w 0x306060847316c1 0x2c3a2b3c6e50259 0x235c46445798972 0x190c3574581842e) (w 0x16360f783ae8b07 0x13fa2cbc3e117b1 0x7aa2d2c4b51516 0x1a9200ac0150036))) (q (q (w 0x114c5a841eb8b26 0x16ae2658c3888a7 0x102620484cd09fd 0x300a2d7c0f31349) (w 0x29f430f803100c2 0x11b441588dd074a 0x173e07b836b196a 0x17c42fa821f0955)) (q (w 0x2ae07b80aa843f 0xe3a1fdc3fb18ed 0xf04478438f835e 0x12ae64587448783) (w 0x2bd22ebc01906a5 0x1a422eec5170aba 0x5a407d45e18c92 0x35c50088f881f7)))) (q (q (q (w 0x1ac0ba84ab126a 0x12ae17188c682d3 0xfac42b8d4113c1 0x1e722f1c80d0cfa) (w 0x2804551461193ba 0x92c09081e68c8b 0xcd407780f31026 0x191e0da889d1876)) (q (w 0x17140dc8903049d 0x93a0dcc337048e 0xc6451f424f945e 0x19361da846e8b8b) (w 0x35fa027c04f0d29 0xa0c40f82c7048a 0x19860688d128c9f 0x24cc19084b91111))) (q (q (w 0x1b52343c7ff0ccb 0x2ec689468989da 0x2ac45c28bcd0a06 0x1a1a345c1790d72) (w 0xfc16e4687803a 0x1c1c19c469f8082 0x1b1611182a68d4b 0x1662370c31f18d2)) (q (w 0x10761df841d0e6a 0x5044d585a50751 0x18e443f83230636 0x743ee41418972) (w 0xea625a8c6e8647 0xeda352c6e90d49 0x2c2c57f401f803e 0x34c4b8470583a6))))) (q (q (q (q (w 0x2e7434d47078546 0x13a431985e08d37 0x10d22f0c3471076 0x30420943f587ea) (w 0xba40e58b610d36 0x1ef2060c55f0a2e 0x4d42db847d172e 0x1f2c0a187c90abe)) (q (w 0x79a0a1c5171752 0x155c1b281ad124a 0x253c3828391001a 0x145c34286830c66) (w 0xbc4004879d0abe 0x57c4f687668827 0x844928089138a 0x3422888b71182))) (q (q (w 0x349c4a78b0d0d22 0x155c16682cb0056 0x104c58182f10722 0x1e2c004879d00d6) (w 0x13d424387bb0182 0x157c28b81350f8a 0x235c324801e8057 0x2c02585e0803f)) (q (w 0xac00381d315fe 0xbc4693801f129e 0x2408e808108be 0x2e5c3e5855f0a2e) (w 0x157c28b81350b6e 0x2408e80810f92 0x7e24587748017 0x50c3d488d30016)))) (q (q (q (w 0x1f6404086aa8017 0x2e0058dd28057 0x18ac3b184730d35 0x35ac34282d70113) (w 0x15ac5de81cb05d2 0xb5c04482dc8183 0x2262b581cb05d2 0x2043ef8c0d0f99)) (q (w 0x3682015c6ab0056 0x214c15984570452 0x120c13186ab0056 0x16dc5de82e904a6) (w 0x18ac31183890762 0x22412e897d0ec6 0x15ac00584870182 0xfc69d402b88fa))) (q (q (w 0x72c0158c15040a 0x25f43b1862b1692 0x121c060808904ba 0x2d2408482e90ad6) (w 0x9744be87630c56 0x2242b582e90182 0x25943b3402b890e 0x14403e87c50f76)) (q (w 0xda4087819912f2 0x15ac17484870112 0xac4338b1b102a 0x1ea42b582e90396) (w 0x2261e783f48057 0x1dd2060c4b913e9 0xab4286410985d6 0x50e25c87c8826b)))))) (q (q (q (q (q (w 0x4aa0afc0350f39 0xf43de419980d6 0x1f242c580c08397 0xac23e81890396) (w 0x2c3e087c50016 0x123c01e40c1890e 0x2f9a01ec78d0102 0xf43cc83210b16)) (q (w 0x1e443e2847d0536 0xf6015800b0182 0x121c3dd88930f95 0x1f82060c48b1296) (w 0x1e2c0608631006a 0x13f43dd40358f3a 0x121c19580c18eea 0x1e7401a866b0f92))) (q (q (w 0x1ea4015800b007a 0x1ef2005cdd30f8a 0xbac2b283310102 0x1f243d4800b15ee) (w 0xd1c261402b88fa 0x1ea40848af6806b 0xac46986bf0016 0xd43e5402b9ba6)) (q (w 0x1ea46e9800b0aca 0x1ef2015c02b006b 0x1a8c3e4847d0d7e 0x7c005802b1ba6) (w 0xa4c361400b806a 0xd62648c068057 0x1f2201ec58b1209 0x314c60040819162)))) (q (q (q (w 0x72e0bd872c8213 0x1e720e9cb690f39 0x1a5c3a640e781ce 0x1f1406087c884bb) (w 0x2bc11680968183 0x3043df4097816a 0x2f0c00f40af823a 0xc2b340c18016)) (q (w 0x3dc6e981750a76 0x1c9c371800b003e 0x30411b80630f3e 0x7c0ba800b01ee) (w 0x20a423e87bd1ba6 0x18e0d68b568017 0x6bc37681f31861 0x30614180f7058e))) (q (q (w 0x3020f9c6ff16e9 0x1e72060c2830716 0x59456a422d85de 0x188422086b6846f) (w 0x25c42ca87268567 0x35406e8b7b0d6e 0x21e432c86170c76 0xa0c1908b790cae)) (q (w 0x195c1ef895c859b 0x35ba175c321059a 0x29f465442ef96f2 0xcae4f9879c85e3) (w 0xe2603080db0255 0x14a21c5c84b0f39 0xc3a1e7c80d16b2 0x12dc65084d5066e))))) (q (q (q (q (w 0x18e45f88989139e 0x170452385f487bf 0x104e2778a9e87eb 0x1e72220c9130f39) (w 0x29142fa42938526 0xdbc18544518b82 0xf0420783a68617 0x68e0d1879c88e7)) (q (w 0x1e720cbc1970f39 0xad43ce42b7856e 0xb96172879c856b 0x1e7215cc2b90f39) (w 0x3843ce42bb8576 0x38e071879c81c3 0x1e72072c0e50f39 0x6743ce40e981d2))) (q (q (w 0xb86170879c833b 0x1e72171c2e30f39 0xaa43ce428f851e 0xa46148879c8553) (w 0x1e720cfc19f0f39 0x69c3ce41a5834a 0xbde14d82f6834f 0x6a2179c29b05e5)) (q (w 0xa6c19641a98536 0xca6194879c865b 0x1e72247c8f50f39 0x231c3ce44c39222) (w 0xcc6198879c8a1b 0x1e72294c90f0f39 0x229c3ce455792be 0x15964dc879c8abf)))) (q (q (q (w 0x1e722b5c9a90f39 0x27243ce45e18dd6 0x18ce4c3879c8c2f 0x1e72335c29b1671) (w 0x22fc3ce4683969e 0x1aae42e879c8d37 0x1e72361cc250f39 0xa6c60d46eb9442)) (q (w 0x1c4e664879c8e0b 0x1e72396c97b0f39 0xd743ce47359a3a 0x10ae215879c86bb) (w 0x1e72118c2310f39 0x137c3ce41398272 0x1d2e42d879c89bf 0x1e72119c29b0465))) (q (q (w 0x15443ce40098012 0x1d5657a879c8aa3 0x3aa1cfc39f0f39 0x32c3ce40eb8536) (w 0xa6e1c1879c8197 0x1e721c1cb870f39 0x12ac3ce4761989a 0xae015879c8957)) (q (w 0xc422eec5dd0f39 0x18e433e880d07d6 0xf641da83a48ec7 0x1dbe033810a8ed7) (w 0x37023c1c3bd0259 0x291464a478981b6 0x290c2f98c8f05f6 0x32844c489cf18d2)))))))) (q (q (q (q (q (q (w 0x160c349478f8c72 0x12e416645838d2a 0x133417584fe859b 0x18ba166c4b9059a) (w 0x1af2175c64b0522 0x65227fc1571b72 0x6562c5859318b6 0x11ba325c321125d)) (q (w 0x303a3abcb510eae 0x1d5a055c1b50156 0x1d5e07b85ff0cf2 0x642161c55b0585) (w 0x27d401e8a410036 0x11e43f141918b16 0x11e4104455b8fda 0x1f222adc55b0f7e))) (q (q (w 0x156e2ad8791803a 0xb0a3c9c00902bd 0x34644c242c3836a 0x14c23cac2c30666) (w 0xd661ac85a10ae2 0x14e22ccc3c70b31 0x182a3cbc577033e 0x2272305c92904a6)) (q (w 0xad2126c249049a 0x6242cc42b58526 0x82e1058c7d1926 0x192a2ccc6190ca9) (w 0x106c5f1464b8972 0x1e76067864a8837 0x1e863f186650ef1 0xaae1d882ab0729)))) (q (q (q (w 0x19ac006842101bd 0x15c41ad8449076e 0x19ae244876481bf 0x1d0e24487430a0d) (w 0x1d0a335c1750cd5 0x1d0e21884030286 0x12f40bc8a491741 0xedc3b4862900ca)) (q (w 0x7429887790f1a 0x12241ad87430b3e 0x10a4218847b0ae2 0x19ac45840658842) (w 0x1e12210c4310806 0x5e43b443ef87de 0xfbe1f7801d0ef2 0x33743cb80fd0a61))) (q (q (w 0x1f242b8835b0b3e 0x1942018507095a 0x11ec218842107de 0x111c1db40658912) (w 0x120403287be81fb 0xfbe24087be80cb 0x762210c0791b45 0xeb41fb8c2305e6)) (q (w 0x247a0ecc5d30842 0xb7a210c50b0bf6 0x1061d68041007e 0x100448480a7042d) (w 0x96a053c5d309e2 0x69429c404b8096 0x1b1c3f1425b8b46 0x167c2c483ef08f6))))) (q (q (q (q (w 0x10c636583ee8853 0x239c423853f0ff1 0x1e1407b8739174e 0x167c21484cf0862) (w 0x10a61f785710912 0x2e9c47384390075 0x36c01dc4cf01ee 0x76c3de801d0f0a)) (q (w 0x1f746088aca8863 0xee14180db0076 0x10f464085a5079d 0xec3bc877f099e) (w 0xc3463e8621017e 0x92c15084310c72 0x12240ed87970506 0x144467e83ef08f6))) (q (q (w 0x10a429c81810a62 0x1e1201dc57106b6 0x35dc2a240bf8282 0x1f74186c1b503ce) (w 0x3dc05543cf8f1a 0x211c0d98dc88157 0x2d442d288e7006a 0x133c05587f90c72)) (q (w 0x741cb878b01ee 0xf3c00e84cf017e 0x14e428881810076 0xd6c214853119fa) (w 0x19423d85710912 0xc343bf403b87de 0x187c59d40ab8ee2 0x79c14582c700be)))) (q (q (q (w 0x8940ab40bf81ee 0x12d432b865305fa 0x20ac2a786b7183e 0x17c1d6836908de) (w 0xf3e0d980f700a2 0xf3c214c20f0259 0xe5c18687f9017e 0x1942b8848906b6)) (q (w 0x1e2c07b801d07de 0x12242b880650156 0x10b43fc40ab86b6 0xb1c01a853d0766) (w 0x185430e80f71232 0x2f1464a40bf8c36 0x19540f284b5095e 0x6d4404838f0ca6))) (q (q (w 0x2fc3b8877f0f0a 0x14445bd85310b12 0x2ac30e86150c36 0xfbc2b8835b072e) (w 0x292055c01d0912 0x187c66f891909f2 0x2fe07b8ba7058e 0x2b04186c5fb0d29)) (q (w 0xe3e3cd8d25106e 0xe3c1e781b50851 0x1f242c480bf01ee 0x14e431185a30eea) (w 0x2ac0c0807f1106 0x1942b8848906b6 0x2ae00e803b07de 0x30bc0d680bf0ee9)))))) (q (q (q (q (w 0x33f40e887cb0b12 0x1942b8835b0156 0x74244803b07de 0x18241fe88aa8157) (w 0x1ccc67086991686 0x2fe2b8835b0b3e 0x2ac0e8c47b0f79 0x174c2788a588157)) (q (w 0x2ac6858836871f 0xeda1c7c38f06b6 0x1fc29c838f0842 0x342c41b86230ae2) (w 0xa8203fc35b0156 0x67c141818105de 0x60406c824a85df 0xb343c2438f833e))) (q (q (w 0x67c0ed838f0767 0x2ac1f7848900fe 0x1f2a03fc1d1003a 0x37a03fc07f0076) (w 0x163c19d40df888e 0x12b417787f90376 0xbec0d68c2f1742 0x2cac47182a1048a)) (q (w 0x60400e824b019e 0x37c141803b0f96 0x53c2b88883033e 0x3dc03f83590156) (w 0x220c0cf83b303a2 0x76c0e8801d00fe 0xfbc2b884890156 0x1d7c19689268077)))) (q (q (q (w 0xcfc32484a1094a 0x2ae23d820880ff 0x7e413988750759 0x53e35486130c12) (w 0x6ee0fa81f705ad 0xf8453080531a25 0x141c09683450a06 0x1e840ba80350472)) (q (w 0x3b42e983b70772 0x1fc0dd80770c1a 0x6040a787a9067e 0x14c467e85390c56) (w 0x15c42f38489072e 0xec032848108f6 0x266c1ad8d0b095a 0x14e24383ef0156))) (q (q (w 0x18bc14080d90549 0x113c0c0887d0a56 0x266c05580530b42 0xeac053414f8902) (w 0x121c03f83b703b2 0x199440240a78c46 0x1e840ba8503099e 0x1ea4256847b014e)) (w 0x16840a789151106 0x342c4cd80ab00a6 0x1942b8848906b6 0x29c03b07de)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,3173083187703512612868),(4,127008962437172),(5,2040039),(10,37936372719621),(14,16979533911),(15,2039832),(21,103365100068916),(24,47832446869511),(26,53332421566486),(29,1085493417767542839),(30,563012082607030340),(32,4706034071859358485648418197094535),(33,77380660758732454326886425),(35,596759038545247553771170816135),(36,69520245219352135872135336),(37,896320791733747847),(38,71939646596776408280121521),(39,77077802691065268636467366),(41,72846230235973196660547637),(44,1842001386330562566),(45,18611017558423014092934916021231362054),(49,9408924972660920205351),(50,1085493418305069177),(52,74962256284648831390654481),(54,255041945181172799619350069264),(55,8855473093254566387799),(58,70126220870269782511984775),(59,8375677594009993519254),(63,631425591254505721291018174517),(64,138544975314976),(68,8855513638850856026253),(69,1080987069898621072),(71,1253496),(75,62871669612198455084646532),(76,22542538678277),(80,495452587550908438),(81,69825297080375),(82,4706034071859284243751928628248601),(84,76473265976266161054457892),(87,1135039062526722073),(89,633902377990552206066352316566),(94,16980574295),(95,9408979020804116840649),(96,309511306651407560689439809561),(98,4169419074803425943564),(99,74960411403106120388247702),(100,1085494519158874285),(101,1031425481684066356),(102,118210050556051),(111,72846230190938851801858101),(112,84122639949876),(113,10000425012),(114,84122639835188),(115,10268876852),(116,10000310324),(117,83572884037685),(124,1787976884513071108),(125,391853303446970375),(126,14161658060),(127,3172948079714691497988),(129,10268893316),(131,8892375605650314879142),(132,2190750330704319398414422465003566),(133,29138735996936),(139,999917328870793351),(145,14647106630235101274130),(146,66498852539084404294885397),(147,1843224),(154,309519165554809368008336810004),(156,9408979025199143247924),(157,38084963779533401053650969),(159,1085494519158989007),(160,572025878663118935),(161,16912228445),(165,1787958190802116614),(169,247720521641435143),(170,436889299586457625),(171,17531453724441157293981700),(172,980486292923918516938743005188),(173,7674638251220450508936),(175,8412152194057900466201),(176,572025878663061551),(178,132503634845841),(180,4685909884021946785817),(181,68726724763669),(194,14942191480071398768646),(199,454903698095767557),(200,309519165702405844644403707944),(202,309519165997400627436425879556),(203,95119098552372),(204,328785314464317460),(206,92919806599220),(207,125905424130100),(209,95118829854772),(210,125905692565556),(211,125905155432500),(212,774711505958502453),(219,110621361578704934185582662),(220,572013781216280623),(222,34155881069802362142638084),(223,3800421132488487018521),(224,9408839381171007447110),(229,936832844864520327),(231,572025877320769606),(232,1646678),(233,84672462872628),(238,13429734148748914237484),(239,123325043930958643830816800),(240,55530236583941),(241,2555860939762476901350322098241609),(245,563012081197359145),(246,8486403041664314974233),(247,56630687965263),(249,3689754181594427990020),(260,16980295801),(261,110016861775403971802210345),(262,14967038078),(263,1035911484024823841),(265,69827377741871),(271,34156213048129349400985616),(275,549710364953505967435875033096),(277,1013423728363749521),(278,136901614182452),(280,1044961019980455988),(281,92370050850869),(282,25994598616594405698773012),(283,72845455315073572302602373),(284,29139474259987),(285,83014805782536),(291,30239925592079),(293,30240126828564),(294,61026586763311),(295,38387453335714109019439118),(297,12819341489),(301,8892375604548789968948),(302,1148557009912316124),(303,13221855373),(304,279803768539697356875224891396),(306,56631425687559),(309,11953940563712092479558),(311,141295700902000),(314,3726571094802340061209),(319,3800421132488084480022),(325,47832447107091),(326,68726255394893),(327,12282388532),(328,12550823988),(329,12013690932),(330,14942317585809572773894),(331,77380144848943670346965168),(332,31133455808768451700531209),(333,828762947891413044),(334,222105442885678),(335,1044961022799544429),(340,103916265431092),(341,72846230204450200440332422),(342,15089828488004130512916),(343,1148550411634614491),(344,4685981960860659458085),(345,119990389043708725337047044),(346,846777894948724788),(347,828760198978109492),(348,846774597487591476),(349,846777896022474804),(353,463909248687333417),(354,391851654649405462),(358,4612122915423690072104),(359,9445881516150320717996),(368,101717107875892),(369,101717107744820),(370,136901614297140),(371,454903699236659205),(373,1148542163887808564),(374,463922444504342535),(376,4169324483266855952406),(377,1116994424628510773),(379,1116994423688986677),(380,4685981958108659130390),(382,33539064520726),(383,51682885181459),(384,77078282337941882249027756),(385,55617339782623201728381015),(386,77078245336349749439611014),(388,123315119578146137243762764),(389,4685936913317500477465),(390,77682892875749930246586558),(391,314474553079719074496963362862),(392,3542202753600629358668),(393,567522276753776686),(401,1139537163924217958),(402,4058747614811174461495),(403,16912982191),(404,139100905906228),(405,846777896961876020),(408,1153058409375260724),(415,140200551833772),(416,4685981958111276752969),(417,572019281593229374),(418,17593863946245),(423,309519165776233372579153764377),(425,3320765255824928448516),(427,247617327813474940895273492550),(428,1085493419445952713),(430,8560320698774203703348),(431,68725852823612),(433,5192853998656005970490258956165140),(440,76473708756679523212951740),(443,1148550411634647175),(445,807160482324201356930176049158),(446,98531217821736868141146180),(447,55617339782617703767531593),(448,486444289657118765),(449,950360687451996212),(450,14942110415278106107910),(452,328791911534084101),(453,101708315557912),(460,64987510945757365258231833),(463,9335083923479846879284),(468,314474553005990655443782287404),(471,224306412503116),(474,69827377619015),(478,69827377242133),(480,68727664648261),(482,69272856854552),(485,37480722248663321169739820),(486,508967237811183693),(492,69827377635407),(493,56629546967087),(495,4686036006805437079607),(497,11953940559863398596612),(500,38387453479846891496267846),(502,786504),(503,1646688),(505,4685981958111276490793),(506,572019281391910959),(509,126457260597391),(511,131957436235919),(516,508960090381541455),(517,120960709066900),(521,1153061708514386092),(524,37783101318063511000547374),(525,62128917282833),(526,277331515718223329419927584784),(528,9408965510005771690174),(530,633902378358951088808087969817),(533,6789226006446373806088),(539,463924642991120452),(544,1121500773102043188),(545,1751949738842415122),(549,1017933926738911410),(550,37480722248671019093557292),(552,572024230469304367),(553,314467903397433403022699077654),(554,1148557009375502524),(560,495452588758982663),(561,62128917159968),(562,1035942826683719814),(568,328789163828887577),(569,4612235519709502054408),(582,32988906012697),(583,846777897297674292),(587,53332421533776),(590,69826370846779),(591,3732416503301393357200823033716806),(595,32989308690452),(596,38387195238940656766623769),(597,824242854515867700),(603,69826370822199),(608,68726725288027),(609,1121499673590530100),(621,120960708673605),(622,38083487855341226057629716),(623,1126024165750923316),(625,3800421132487614603289),(627,1031446924644434117),(629,1148557009375387855),(633,589848),(635,572024229395554336),(638,563012082338439193),(639,8214556646256115929675977248096260),(640,572010484829118496),(644,68725651185689),(645,140754602909886),(646,828762946817654836),(647,572025878931587117),(650,213861857525859),(654,59380540940324),(657,4685981958111545188425),(658,22542136057861),(659,571983915489803958286568579094),(660,828760199582089268),(662,69827377897573),(663,563009333156831302),(667,463924642386927657),(676,4169401060405856100425),(677,20937612838337926415639070233078210578),(678,563005483926495240),(679,67625804152854),(680,8560320698770512724020),(683,9298019301845458124852),(685,8322490464),(687,139100905914420),(690,828762948495392820),(691,14647043574892045975570),(693,1022418281489924148),(694,69823804758733514997424190),(700,68725986951193),(704,9408857406568660320428),(705,77078171666487937311948990),(707,76171182117838041390915780),(710,15053007084392475664460),(711,1769943792292634630),(715,4649011904371877355596),(716,68726724984883),(717,628928550730809070446285496345),(718,4612140932571314167849),(722,563017030140936269),(723,110621398517234025747955790),(724,633898146676441616215547707565),(725,2576175538829759720132764454305838),(727,328793011045695495),(728,563003284903239712),(729,68723033800729),(738,68725651234869),(741,1819484489584590868),(743,2292164853695851285129792976248857),(746,8892262976621531725960),(747,3320765255824928448533),(750,1085494519158644788),(751,68725651185700),(752,1139542110049198132),(753,21104030036376312445122396702735024172),(758,3800358072196287201305),(764,549710364953505967436479070233),(767,70126220505415531538866201),(768,311994743623349224523654709292),(770,636374026570292702559656312968),(773,633902378470253133023191826621),(775,328793011515498503),(776,1148555906038005812),(779,1121500773101920308),(793,828760198978150452),(798,68726724984891),(802,314466089934835922396606816260),(803,4685936895723972141081),(805,68725986730004),(806,4686035996358533046294),(807,255033179546553311831286497284),(813,68727060791341),(815,309517956776496167366852493318),(816,240189082819655376915776192516),(817,4648854256392002174998),(818,68725986730009),(819,29140346839060),(820,77077913376038260135559344),(824,70126220951275744616964121),(826,1000293939306824141793743487026),(827,3320765255821773938694),(833,1031424931324395572),(835,72540013793400078612209689),(836,968389382498730167),(837,309514329667063468754072641540),(838,9445881521099398504670),(845,828762947757178932),(847,855785096552194183),(850,283758665985802284),(851,508967238280945737),(853,10000318516),(854,572010485164728345),(856,213856219611140),(857,53332622934041),(858,216055242866692),(859,218254266122244),(860,436871705521209361),(861,213858904293420),(862,222652312633348),(863,572025878663061529),(864,224851335888900),(865,990907379896852532),(866,490925348289355796),(868,463924644064911433),(869,130300651741281),(870,68726255132717),(871,8892402629997261094961),(872,626473224678613065226743316512),(873,3252503),(874,999917328870719671),(875,101715093651496),(876,968378385771675814),(878,3252517),(880,572025875709927444),(881,3252519),(882,1787969185918369801),(883,77077913371533560258347208),(884,216057927548972),(885,1031424930250530868),(886,217707194990636),(887,463924644199129120),(888,222105241501740),(889,224854020571180),(894,563009333827764284),(895,213861052039244),(896,216060075294796),(897,220458121805900),(898,12685008949),(899,247606143699950350403966803974),(901,436889297707253777),(902,3350847),(903,14647165198473687015494),(905,747680009971744820),(906,3252549),(907,3318085),(909,3187015),(911,3252551),(913,222657145061452),(914,1801492083522560018),(915,217709342736460),(916,495452588557590569),(917,216060880781411),(918,55616048501530842670792756),(919,33853465129440271045066768),(921,140204713058509),(922,1031427681043161140),(923,53327991848980),(926,3318111),(927,3505268729207736336405),(928,3285359),(930,14610393316862055751712),(931,1031448572636463213),(932,33853944789819433645621292),(933,103366442246196),(934,1153061709319749852),(936,1148557009375445212),(938,8892375604550803234868),(939,70126220505428727356121113),(940,18135842856281025699545094),(944,100616321048628),(945,38388006891177951707627582),(949,572025877454987272),(951,40135731388433),(961,4686035958421019336712),(964,238718270792998917),(967,572025879736991852),(968,8322490455),(969,69822218027972258880102425),(970,77380661294669605875671081),(974,81922005671989),(975,53331481927712),(976,9298122867039265275957),(1005,70125593482758460514418760),(1027,463922444504809545),(1030,69827377741886),(1032,463922444504735766),(1035,572025879736934462),(1038,51682885394454),(1039,34088551882774),(1043,60480052568134),(1044,2039880),(1045,47833453633555),(1047,990861195576475748),(1048,4649007398023202455628),(1051,17114325164),(1054,1148519072331612310),(1055,1253448),(1057,101708449775640),(1067,3320765255823988736044),(1074,100617327526020),(1077,1148557009912398008),(1078,463918595274121235),(1080,69825498669118),(1083,68727664812085),(1084,32989040254996),(1086,1135045109840847052),(1087,69827377725500),(1089,1044961022799585444),(1090,328801260268757017),(1094,105007051849766),(1095,572010484829143110),(1096,508960090515644448),(1099,33854018585810625662386222),(1101,14161068164),(1102,34088551882790),(1105,2140029502323630850052),(1106,76171182117838041390874820),(1109,139103053660364),(1111,70126220757660545743331415),(1113,391851654179504153),(1116,563012082606932016),(1117,32989040255012),(1118,743162665576996924),(1120,1044961022799282309),(1126,508960090381426720),(1127,1044961022799282285),(1128,9445818464106941382829),(1129,2039894),(1131,140204578291884),(1133,4169401049959085973529),(1134,360328107062009881),(1135,1148555359906676919),(1136,83015275585544),(1137,30240126844950),(1138,8892402627796626964589),(1139,4685909891719534927897),(1140,594266229667752448791673356313),(1141,563017031214399533),(1142,16980353230),(1145,77380144857964065217847501),(1147,571996610207115187458072174742),(1148,328785314934104086),(1152,508960089106333764),(1153,56628540219439),(1156,140203706269883),(1162,127008962584740),(1163,69825297104947),(1164,391858252256043033),(1168,140203706245310),(1173,631425893781112969947026628630),(1174,66498852845351173483995206),(1177,68723033915417),(1178,328785314934104084),(1179,68723168157721),(1180,4685981954812607651913),(1181,121502545084448),(1182,53329870921750),(1183,572010484829044787),(1184,69827377766453),(1186,436900845800595473),(1188,3726571094801937383449),(1189,10201341985),(1191,137454121574547),(1193,127005875298344),(1194,127004800630824),(1196,563017031214735452),(1200,60480052420678),(1201,495452589698629654),(1203,8892267488468502978696),(1204,572024230469492830),(1205,1044962122512515238),(1208,247606143699950350403966746630),(1210,283753167957860360),(1211,6789203529133858168855),(1215,38387490413869084560539692),(1218,495452588557656105),(1220,69827377872990),(1221,563017031214735420),(1223,508946894630887441),(1227,56630687752199),(1232,572025879736934494),(1237,69827377856604),(1238,1085494519158849702),(1240,495452589698654246),(1255,69827377872958),(1256,9445881516150320775340),(1258,9445881516150925017260),(1263,9408668240540568223894),(1264,33853944789827131569438764),(1267,824242854582960260),(1270,508929300297359377),(1274,563009333827960868),(1275,508960089106317320),(1276,508960090381459488),(1277,31131795439656287464644612),(1279,436889298781020182),(1280,1787959290313760772),(1284,33854018585804027250196524),(1289,34088551653395),(1290,69825498669088),(1291,125908712800453),(1295,14429642884),(1298,463924642386993193),(1299,454893802491289620),(1300,222652782518278),(1302,1761352),(1306,563012082607079492),(1307,572025879736918076),(1308,567488191557648428),(1309,567488191758975020),(1310,68727664902241),(1312,8389361723),(1314,69827176046639),(1319,37480832969667857997201452),(1321,360328106927792153),(1322,252556090025577527100190015492),(1324,1148548762098712766),(1326,4132331908230449299472),(1329,314470621930798349222781698064),(1335,122060220711062),(1338,118209782145156),(1340,167681563672652),(1341,80274080784516),(1345,56631627382820),(1346,59380540940356),(1350,14610393316863263711264),(1353,138553499295951),(1357,68725987065881),(1358,77380661366798129219485894),(1360,1824027674583752780),(1362,436900846203641888),(1365,122602056712224),(1368,563003284902903825),(1369,999917328870326343),(1370,999917328869679127),(1378,2048746225472978488259036617703428),(1379,563005485335814217),(1381,2089231806845254059076751080964100),(1389,88255311515560969450618884),(1390,68725651431484),(1393,1035950524204638342),(1397,508963389319012425),(1399,120960977502356),(1404,1085497268072390820),(1405,1153058409979617464),(1411,1842020078028251140),(1412,232759931426677612220204130308),(1414,1126026915805282482),(1418,9445881516150522241214),(1422,1062977070777835684),(1425,436896996301938696),(1427,1040453574143393927),(1428,9335137996365948010660),(1429,391847256133115929),(1433,1135039063399170237),(1438,1148518522240155798),(1441,1148557009375502556),(1452,38386715538020300621275180),(1455,118478530806414892184436742),(1457,4612235519709502054470),(1458,1646712),(1465,563017029805056045),(1468,563000534513369133),(1470,563012082607030308),(1481,1148554810352271544),(1482,1130525566690705558),(1483,572025879535558743),(1488,1031445275041407124),(1491,423386197419933721),(1493,34155954870289455863111705),(1494,138003474841748),(1498,14429642806),(1500,454892702778163205),(1504,3800484190580187258921),(1508,495452590436966473),(1510,391835709717291015),(1512,391843405828882440),(1516,4649011904371877331020),(1517,463918595878494230),(1520,88255274414892394825711620),(1522,68725986893841),(1523,68726725287996),(1524,1148555359436914863),(1525,1148557009912447198),(1526,62127776063527),(1534,124809335308436),(1535,53332622811168),(1540,8892402627796626940069),(1541,17531416839961858464342022),(1542,508967237542551600),(1545,454892702778335252),(1551,1783478785128718412),(1553,9408965508355497320620),(1555,1071983720074371111),(1556,454892702644117512),(1558,572025878663061566),(1559,1148550411634647206),(1560,3210062261837581459476),(1562,463904850171043881),(1563,463901001410486280),(1564,37783101318059662709833774),(1565,463901001746030614),(1566,3800452665381587591193),(1568,463918595744276548),(1569,69825095983126),(1571,3210048751038498021398),(1576,391851654649405465),(1580,3800452665382795665449),(1583,328789163828871193),(1584,38085258954455229361668140),(1587,77380144848951916751347888),(1588,69827377856572),(1589,38387564200843729929953305),(1593,2048766033420227623070914335358982),(1596,563003286044237904),(1599,83019436843090),(1600,572024229798355023),(1601,3689691126247949647876),(1602,572013783632502857),(1604,463926292795170823),(1605,436891499951816712),(1607,68726725271643),(1609,68726724976693),(1612,62129789599789),(1614,391843405828792327),(1615,30829748429675369062522886),(1618,67627347927078),(1622,508950742452011053),(1623,508960090515800137),(1624,62127776047141),(1626,62128782958640),(1628,123616465476733266517180420),(1630,1148550411634614455),(1632,2250741493062791380996),(1639,3579060203603099983897),(1640,463922444773285961),(1643,1148550411634647238),(1644,1783487578738401321),(1646,9335137994714801275044),(1647,68726725247027),(1650,123314603001751481291939888),(1651,37480722248671019093499948),(1655,29140078370836),(1659,247727119852232742),(1662,1085497268072390852),(1668,69827377356839),(1673,29319956398883712532529156),(1679,12819292332),(1683,9408884439714383716527),(1689,1085494518957596873),(1690,40133852315665),(1693,100615448477828),(1694,12282159236),(1696,572024230469156911),(1698,1139543212379906212),(1702,454896551404675113),(1704,391843406298685460),(1707,1148519072331514009),(1709,391843407708028953),(1710,463924093772226582),(1711,279805279438555332391464910852),(1713,436896996302168089),(1714,631424986754742959875395158166),(1722,1153061709319905463),(1725,17115798362061032546993464388738154519),(1728,30225285519868054475153412),(1732,72846340961463739788607638),(1733,436889300727177233),(1737,1153061709319626942),(1741,139104932995124),(1743,328791912607907865),(1746,436896996301938708),(1749,77380661434356521609183406),(1756,328789163828887559),(1758,508967235126427693),(1769,2039904),(1770,71334740861516989100040337),(1773,1843272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd4053c6650f91 0x12241f7835b19ba 0x12b42ef87848157 0x53e05581810912) (w 0x23da0ddc4811525 0x22bc58682cb05a6 0xe5425187a10a2e 0xfbc3e581bb076e)) (q (w 0xeb41558489089e 0x1942b8835b0042 0x2ac0d4800708f6 0x1ae43b641bb80a6) (w 0x3b40ad86530f32 0x14c416c85890c06 0x296417b86270c6e 0xfe41fb82cf0d2a))) (q (q (w 0x6ec19f807f076e 0x1c01083ad0556 0x11ec2b8835b0352 0x122425683ef00ca) (w 0x14c0558233090e 0xbdc024407f829e 0x2a4c2f240498d0a 0x184c3158049029f)) (q (w 0x168c1148c090a62 0xd6c03f82110192 0x122403284810ae2 0x82402980ab090e) (w 0x12601d87a908f6 0x1eb43b986ad0f71 0xec1f7847b0912 0x9540a74053895a)))) (q (q (q (w 0x26ac2c486130c12 0x1aa43e587c9095a 0x7942db86ce80ff 0x347c06381ad0a86) (w 0x69c3c685111a7a 0x7419185310302 0x1a0c03f859f19ba 0x11ec24480530012)) (q (w 0x115c0328481090e 0xd6c2b8804904b6 0x120443e84de80a7 0x14c05f8049089e) (w 0x131203fc5a100ca 0x120403f86230842 0x19405f825b067e 0xd6c2b8804900a6))) (q (q (w 0x2940e0407f8b42 0x1f0c0ba8a9b098e 0x12b432980a58eea 0x1bbc345841c8157) (w 0x8940ba85250a0e 0x1e2c3e180a50cae 0x179c1cb80ab0eea 0x14c43e48511095a)) (q (w 0xcfc28d87bd00fe 0x241ad857104b6 0x122422b868308f6 0x14c05f83ef0092) (w 0x12601d87a900ca 0xfba01dc03b0f51 0x146c41740538cca 0x14c33980490bce))))) (q (q (q (q (w 0x14c325878480a7 0x2fc06783ef0912 0x12c020405380ca 0x1fe49f82a48083) (w 0xb72052c7a106d2 0xeb40fd81f11a3e 0x19424480c3014a 0x167c0c0847b019e)) (q (w 0x6a41f780530f96 0xa41ad85310b46 0x342b8803b1106 0x2962b888830052) (w 0xeb41b4807f0f79 0x168c0d480a500f2 0x14c40c080290f96 0x1942b8835b1106))) (q (q (w 0x11ec02980cf07de 0x2a424487a080f3 0xd6c0c0847b07de 0x1fe03c852b0092) (w 0x3b460480770351 0x19fc40e85b70666 0x186403f84cf0cf6 0xec0328571054a)) (q (w 0xa40c08079019e 0xa61f780530f96 0xa466e879d0f09 0x1de24483ef06b6) (w 0x14045ff805b0a09 0xbfc0ba8a15025e 0x347c020405b899e 0x16a03fc00d0083)))) (q (q (q (w 0x20143fc84cf05da 0x199406783970fc6 0x145c0148cdd00ee 0x179c1ad805300f2) (w 0x1bca014c3ef08f6 0xc7c1d783a90e52 0x26ac63484af096a 0x1f8c3ee878d1926)) (q (w 0xfe461187cb111e 0x841d6836915c6 0x168c1ee8d33000e 0x37c0d085890b3e) (w 0xd64312843b01fa 0x2ff45d088830a62 0x11ec2b8835b0052 0xec02483ef00ca))) (q (q (w 0xd74224807e8053 0x1240328bfd1742 0xa3c1ad857104b6 0x102024c03b0052) (w 0xd6c2b8825b00ca 0x1aac014803b051e 0xa65b280490052 0xee09180d10559)) (q (w 0x16ec1ba896108d1 0xb9409c4041899a 0x14e26781408093 0xce202dc6a11629) (w 0x10f4386846b01ee 0x1b02032c8970612 0x93433e40778066 0x2514263822680f3)))))) (q (q (q (q (q (w 0x85c0d284c280ff 0x29617285650abe 0x3292054c71d06f9 0x2ae2dc845117da) (w 0x2fe522823f1949 0x30e44e8037103d 0x2a2063c61916f1 0x8941c040a98e02)) (q (w 0x1a0424d84d68193 0x13fc37840df8cfa 0x36ac382866c81fb 0xcdc03c41398c86) (w 0x1c9c397870e80f3 0x170c26a83e88283 0x1cd43c5414f87b2 0xe840088076834f))) (q (q (w 0x11d416f4077874e 0x3bc07986b08353 0x18450087448377 0x70609781290f3e) (w 0x76630b8d3b0881 0x1e2a0f2c5210be1 0x67c3c541f1840e 0x7d607082b4833f)) (q (w 0x12e432c84090831 0x7e61908be683ef 0x311a0fdc2030f15 0x154c2aa8369035a) (w 0xda4031420381ee 0xccc62882c900c7 0x173407b820314b2 0x84617d849c840f)))) (q (q (q (w 0x2a12114c3eb1411 0xeba119c5950782 0x1e2a11fcc1f0076 0x2c3e142458afa) (w 0x11e2e8804684ab 0x160a05fc243017d 0x1a6430542818016 0x53e1ba814e8557)) (q (w 0x1e2a156c57b0f15 0x9e43c5427784ee 0x65e0cb878a84f3 0x1e2a15ac5750f15) (w 0x158c3c542cb8ae6 0xb4e2bb878a859f 0x1e2a16cc5690f15 0x9f43c542e985d2))) (q (q (w 0x9ce139878a84fb 0x1e2a138c2710f15 0x2143c540838106 0x1f603e878a810b) (w 0x1e2a039c0730f15 0xb843c5419d833a 0x70e0e1878a85c3 0x1e2a0e2c1c50f15)) (q (w 0x7343c541c7838e 0x66e0cd878a839b 0x1e2a0d0c1a10f15 0x8b43c541c98392) (w 0x7fe0ff878a845b 0x1e2a0fec1fd0f15 0x8043c54205840a 0x7560ed81d48403))))) (q (q (q (q (w 0x6aa0ebc1db03ad 0x76c17a41ab83b6 0xbbe0ed858485db 0x1a2043c1db010d) (w 0x67c29a40698bce 0xbd612b81d483b7 0x20c217bc2cb03b5 0x1d7217dc4c11356)) (q (w 0x78c0db843d1972 0x34d20dbc86d06de 0xbfe39783af160e 0x192184cc8518e5) (w 0x239c2d280a307ce 0x133c6168161172e 0x12ec4d540658c72 0x802191c59502c3))) (q (q (w 0x9f4196c95305b2 0xd662d18af88677 0xd761a485db0501 0x85a1bac2cb0c19) (w 0x75a1c0c27904e6 0x1c641f1438f8136 0xe0e1c1845c872b 0x3dc48c853d11c5)) (q (w 0x743c243a78c36 0xccc315856c8753 0x149c07682dd05b6 0xdc52a42dd92a6) (w 0x63c095828713f6 0x252403581891826 0xcc01c812a8757 0x18744468694875b)))) (q (q (q (w 0x6d44c28a250b6e 0x145c0d088c08767 0x67415d41a1859e 0x9e40f840e581ca) (w 0xf3e0cf869a84f3 0xf6600d80190495 0x11aa1eec319094d 0x17c21f2c46d07ca)) (q (w 0x1a3a0f5c1eb18c2 0x2e4a1f3c5fd0c0e 0x94c0ff43e9855a 0xfc414b43ef85ae) (w 0xfde6338476852f 0x29ba20cc0290f75 0x131c62c43938726 0xfda20ec36f0f2a))) (q (q (w 0x71c0834297852e 0x7d4006410785b2 0x14e2072c6d701ca 0x6da0fac2cb033e) (w 0x2b1c17383a503de 0xfde289836f0532 0xc02210c55d11e5 0x10a62e6866911a2)) (q (w 0x2c2204ec09d071d 0x201c30f843d0f12 0xd660cd8358871f 0x98c05a80890159) (w 0x2262db83ff0bea 0x66e2d6819b0a65 0x14321ffc197091d 0xa6a070c10501c2))))))) (q (q (q (q (q (q (w 0x41617081c90236 0x46e170832907fd 0x13bc1a381190165 0xa6e10e8cac8167) (w 0x7f4102819f0afd 0x22403e8a1e8653 0x2263e286951aca 0x188c20988370619)) (q (w 0x13bc0ed81f504b6 0x6b44d8430d8596 0x16c28583b687ff 0x924605405b8d42) (w 0x4c008824a8827 0x1362008c3d913ee 0x4e31d846b07ca 0xb5c19581c30abd))) (q (q (w 0x46c4ef833f14ea 0x9e208dc28f05c2 0x144446741c3832e 0xb5412981fc84f3) (w 0xb56110865883fb 0x6a21ecc17508c5 0x66c19f85810c5a 0xb3c4b58d270a2e)) (q (w 0x10546af419b92a6 0x71c10241a98022 0x1ada216c2d904e6 0x16a2001c6e30006) (w 0x24244ea8a9d0702 0xabc16c85cd09ca 0xf4459944318d42 0xda45ca86908873)))) (q (q (q (w 0x30ec3ca833301da 0x9640eb443b986a 0x111e14d8a3a84b3 0x1ea4059c6af0165) (w 0xbae1758216889f 0x317c07e819505a9 0x656148844a81fb 0x2f8216ac4b513f1)) (q (w 0x2640dd81210db6 0xb1c1448a388133 0x11412c41bb8592 0x4e39d8012808b) (w 0x3fa091c0d10245 0x1eda07fc02f0242 0xddc17a4259868e 0x8943294289985e))) (q (q (w 0x10841db42258cae 0xabe2e686a1055e 0x326406c890309b9 0xccc34a85b7181a) (w 0x172a17ac4150ce6 0x284c0908bed0d7a 0x89c17a881f113a 0x4420a84450c1e)) (q (w 0x1f143df87c30f76 0x1efc3ba81750c86 0x19cc106847f0f52 0x1444154862e85eb) (w 0x20c42f08aeb0652 0x98c2c483c706e2 0x18c42db8c0d0be2 0xaa624a84ad082a))))) (q (q (q (q (w 0xda41ce88e114dd 0x1be4481826c8653 0x157c10c86e50da2 0xccc1a488371426) (w 0x14403382a90d2a 0x224446684c7044e 0x190c222845f0ce6 0x18c435787a905ea)) (q (w 0x1f143dd84150f86 0x5d423f87750f7e 0x86623f87bf0eea 0x1ce039807d0019) (w 0x131c256874d0285 0x1f1410c8891119a 0x1dd40ba87bf0f76 0x1dd20a1c47f0f7e))) (q (q (w 0x11ec0a142198cca 0xe4c07584da8287 0x237c1b483f91202 0x23342568bb50daa) (w 0x1f143dd82bd088a 0x222075c47f0f7e 0x5c40bc8767068e 0x1054321811b01d6)) (q (w 0x1dd43df87c50f76 0x18c4227814308fe 0x19cc1068143057a 0x22ac3a8408988f6) (w 0x1dd2075c73309d6 0x11e4044411b88fe 0xda4355892c8113 0x32d467b829c8287)))) (q (q (q (w 0x21e441881850352 0x24f406c846301de 0x2334448860f092a 0x1eec3e281750ce6) (w 0x1dd429d845f0f52 0x1efc044847b08fe 0x227406181a882e3 0x6b4027420d9426)) (q (w 0x3b440f88e30666 0x11142ec838708ee 0x5c623c8170809f 0x11dc16f838d10c9) (w 0x11141a3895314ea 0xfac0f282388553 0xda41d08831000a 0x12c402b80ed08ee))) (q (q (w 0x233444882270252 0x3c0ba80d908c6 0x1eec3e084150552 0xaf423d84450ce6) (w 0x5c40cd811b08be 0x1b941d1400f8112 0x2cc00787be8253 0x11e43e281710c62)) (q (w 0xac0cb8216801f 0x1d9a059c0e3019a 0x1c2c131843502b6 0x1b0c1b080270046) (w 0x162400680ed0bee 0x50c1b880b308ee 0x10541ae8b270abe 0x23b43dd87c50f7e)))))) (q (q (q (q (q (w 0x22423d84450c62 0x11ec057811b001e 0x9dc056400f8236 0x34045807d0122) (w 0x58c41b81110802 0x11dc2ec811702ba 0x3c2ec8281070e 0x11e4044847b088a)) (q (w 0x1efc053811a801f 0x1f22011c00f01d6 0x2804471402781d6 0xdd42e98a1680fb) (w 0x162430087c1061a 0x124c31d8c8f044a 0x1014194827d1062 0x2a6c52087670806))) (q (q (w 0x12e45f2879f0af2 0x1f0c3e487bb02ea 0x19cc22f87bf0236 0x3c23d80eb0bce) (w 0xe140c240238046 0x101447282fa8113 0x1e7c2bc8a9b0806 0x46c3dd81750972)) (q (w 0xe0423d845f0f92 0x8c16c85cd1212 0x3e3df800f01d6 0x145c2ee81c705d5) (w 0x11e40074023985e 0x30ec55a83b2801f 0x111432187a90f86 0x1f0a045c7c9001e)))) (q (q (q (w 0x1abc00787a90876 0x22e04586510c62 0x29e3d789370ef5 0xda4092823b08ed) (w 0x46c46d806b0bf2 0x13c4768445082a 0x1f243dd808b001e 0x1efc3e2847b0f52)) (q (w 0x29c23f8219009f 0x11da027c47f009e 0x22e46d8369176a 0xaf4222811b0f76) (w 0x11ec02787c5001e 0x46a027c0270f7e 0x13e3df804f0cca 0x1f1420a81750bf1))) (q (q (w 0x9c00784450236 0x320a013c47b0f76 0xca407788850a4a 0x17e447c8c8b02a6) (w 0x57c28d806b088a 0x1ea40ba800f08be 0x29e3dd804f0236 0x86c52e84b91481)) (q (w 0x362c0f481e7047a 0xda402581ad03ae 0x2ed423b8b3d068e 0x1ac14784450116) (w 0x3c22f82bd0f26 0x9c23d80a70236 0x1efc23d87bb009e 0x2242007c4ef08f2))))) (q (q (q (q (w 0x16e410640279542 0x8e2027c4b7066a 0x167c1ba408b8302 0x2b65008566814f) (w 0x18d2057c2cf0a65 0x13b427340b3856a 0x3ae00d8354819b 0x32092c47d0f8d)) (q (w 0x50e2228b270342 0xcdc1238bed049d 0xc6418f86ec82a7 0x18b402282de82b7) (w 0x5b4022c3fb0daa 0x2fc0f4415d8232 0x3cc1bc40bf8362 0x58e1078d9e81e7))) (q (q (w 0xdbc2dc83ff093d 0xa1c075812882e3 0x1c9c38a89330b66 0x2740b641298976) (w 0x3640cc409d85a2 0x2c1c0c385b282db 0x12ec1d7816d82da 0x13544c441858966)) (q (w 0xf7419c41878b7e 0x203458480db10f2 0x66638187090426 0x134c40682130d49) (w 0x2be28b80ae8337 0x36220d8c6991ae9 0x27c04b41c792a6 0x25604a80b6812f)))) (q (q (q (w 0x1f2a0f2c7471355 0x31ac3d7421980de 0x8643df42278fce 0x1f1c00581250f7a) (w 0x1be03787be8433 0x2aac20a893b04b9 0x356c3d9423b882a 0x1f1c3de823b0f02)) (q (w 0x364c476423b824a 0x8ec09cc3470272 0x1f1c10c86970016 0x4e43d5423b9296) (w 0x2c11d87771ac6 0x4943de82190d2e 0x4e63e3848b0f8e 0xdbc32186970849))) (q (q (w 0x4e609c87be8433 0x20211dc1250f79 0x5d400f4081882a 0x1f143e381390102) (w 0x77a040c7bf0f76 0x3d40788b070d6e 0x2d94040413988c6 0x18d2040c7c70906)) (q (w 0x1a8c3e441df85d2 0x1ea46b1823a847b 0x8f40efc1df0f7e 0x8f63e38081055a) (w 0x1f2c123c4cf08a5 0x1f1c241823c849f 0x20415681de847b 0x1afc3e541df8f8e)))))))) (q (q (q (q (q (q (q (w 0x77c34e87bf0476 0x120c11e80810f8e 0x174c45540818f8e 0x77e3998beb0e9a) (w 0x2020b1c11d02c5 0x20a43e38dd302aa 0x2c1c1ca40818f8e 0x8f612485448477)) (q (w 0x204124c01f0f8d 0x132426681e28103 0x86c05c897084bb 0x24042fb81430066) (w 0xd2c2c480cd13ee 0xb3c28b85350a66 0x1dfc3bd877d082a 0x18c424880d90f02))) (q (q (w 0x60414182a3072e 0x360205cc0811176 0xa0c2464143866e 0x6a407f88e284c7) (w 0x3544fb89010066 0x9b455086fa8067 0x12b42e0841b195e 0x148422e86a70bee)) (q (w 0x5c019834b069a 0x11140c68415019e 0x2e451b83a90ef2 0x98c3c0877b0f0e) (w 0x20414188bb0546 0x4402781428067 0x702027c7c5041a 0x88402740b982ea)))) (q (q (q (w 0x1f2c06c8283054a 0x327c03e404f8f7e 0x3fe06c80b880fb 0x111c12682411819) (w 0x3fc4008415041a 0x1f603e86ec8287 0x1f20c6c55b0101 0x63431c831900f2)) (q (w 0x16bc1528bb90442 0x50c3f780d90506 0xea41be404f809e 0x1a9c2e085bf02b6) (w 0x1b742c4834b0e36 0x64c29985350db6 0x20420a829b0302 0x1dfc3be8517059e))) (q (q (w 0x5440a2850680f3 0x1e1c03c824b00fb 0x1dec3c08011082a 0x9e3cf802680f3) (w 0x52465780c51541 0x54a062c027029a 0xa720a1c283049a 0x1e40a180c5818a)) (q (w 0x1e043bd8787082a 0x3032019c033009e 0x3302027c24d1206 0xa6c51d80c31426) (w 0x1054008804f04c6 0xac203cc0ff1002 0x5c0698acb0446 0x30e14188bb0546))))) (q (q (q (q (w 0x2ee4289863f0565 0x103c2f983cb10ae 0x1dbc10f826d080e 0x1aec37a86ed08c2) (w 0x16e425b82830372 0x6e4376814b126e 0x16e425b84610506 0x50c10e8dbc8287)) (q (w 0x16e40dc84b70186 0xa0c03c87e90fde 0x35415140798066 0x3140c940c38506) (w 0x1b740088283054a 0x3264061807d0dda 0x1bb435b84b7082a 0x13c64c8461096e))) (q (q (w 0x1e1c20a80110b72 0xcc03c87810ef6 0xe941d681008023 0x245c37284cf0256) (w 0x1b4c20a82a3050e 0x5e41368ce48067 0x34c3728c8b13ee 0x21c41a187230066)) (q (w 0x1bcc35d86a50dea 0x17da019c6ed0de2 0x14290870b04da 0x1c7437b841506fa) (w 0x1e44040404f8d6a 0x5c027870680f3 0x13e15180d30542 0x145431084970885)))) (q (q (q (w 0x29e203ec1930db6 0x17dc310826d092e 0x1c2c1a685210a3e 0x15c4fb83a50072) (w 0x5c069807d009e 0x190414282a10546 0x19ea01cc4150066 0x662027c5bf09a2)) (q (w 0x24e403c8c79096a 0x19040278039099e 0xeba01cc4150066 0x5c3608707079a) (w 0x5e15180d30542 0x15c4fb852119cd 0x186431c82a1002e 0x114435384cb09a2))) (q (q (w 0x105401c85c107ea 0x32c406c82a68073 0x9a01cc4150072 0x27da013c6f102ea) (w 0x9a03ec0610036 0x105401c829b062e 0x1c6c1be40c38b82 0x11340c983c30db6)) (q (w 0xf3429080a8818b 0x1864152807d018a 0xfd422884cb09a2 0x105414d8079004e) (w 0x1a92054c2110d4e 0x2a431c89cf08a2 0xe414d80c30422 0x443e280d9082a)))))) (q (q (q (q (q (w 0x15c1d240398f96 0x132c00b40a986e6 0x190414289691902 0x16e464c80ab0066) (w 0x9a00bc4150152 0x2ac64c80170422 0x1f2c3e284150b72 0x1dd43df80110072)) (q (w 0x3502008c7bf02aa 0x1dd200bc26712ea 0x3c10440118022 0x1dc39040278102) (w 0x18409c403386fa 0x5d406c893d025e 0x4400780270fc6 0x1f7a013c6650102))) (q (q (w 0x4400780270d0e 0x13342a540118102 0xe621e8bd8804f 0x2372008c0110f7d) (w 0x142203bc36b080e 0x12cc09440a9830a 0x443ba40c38a12 0x31625785488023)) (q (w 0x463de84790021 0x1ef2069c4790f79 0x1e440084101801e 0x7440241298102) (w 0x2a603b80a88273 0x16243e180af0f81 0x18640c0898b0caa 0x50e19082a3054e)))) (q (q (q (w 0x4a20a4c5990545 0x4405480d90286 0x48411d40a98252 0x162c57580c28243) (w 0x36449981490c3a 0x4a4008832106de 0x2c9c00640118152 0x203411489ce8153)) (q (w 0x443e240c38d4a 0x17143a7820a8023 0x30c407d80c100b2 0x215c1ed89ce80b3) (w 0x32140e786e112fe 0x3641ee836f029e 0x4600887748183 0x1fa094c0ff0fcd))) (q (q (w 0x1fe2228179082e 0x14409781750f7d 0x1dbc3b3827d03e2 0x50e16c824b0302) (w 0x19c3df807f0f79 0xbcc06c814280cf 0x20400886310252 0x11e43ee407f8f52)) (q (w 0x1fe069807e8253 0x50e3fd800f0fb9 0x1ef4040800f0f95 0xcea03fc07f0297) (w 0xbc02880050116 0x36449e81e1025e 0x71c1ac81750f82 0x1efc0338bb50ece))))) (q (q (q (q (w 0x443e182d9057a 0x1ef423c87bd00fe 0x58c017c0810f22 0x19c09487e680cf) (w 0x6b41b489ac80cf 0x6041a581e7110a 0x1ac2cf8d4519fa 0xbf410e88a280ff)) (q (w 0x6cc11c80db023e 0x289c13a8d4d1852 0x1f943d789490312 0xbc03581551b3e) (w 0x36467783aa8117 0x22c15e81550fca 0x19c017801100fe 0x2043c887c901a6))) (q (q (w 0x19e3d48937005f 0x22e01789410f7d 0x18e45228d0903d1 0x22e069808a823f) (w 0x30e37083dd0185 0x1efc4aa82d9115d 0x4404582bd0f86 0x63c562412980ce)) (q (w 0xcb44f0872f00a2 0xa1c0c084bb04fa 0x16cc43f8c690ece 0x179c190876f1266) (w 0x1b8415e83dd0336 0xaf4061821309aa 0x3642f387c309ea 0x22c01780670252)))) (q (q (q (w 0x36406140678022 0x19c02c806b023e 0x442f3808b005e 0x22e08087ca80cf) (w 0x1fba061c08100ce 0x1242080c7d9001e 0x117c04083970c62 0x10c43e1411f8186)) (q (w 0x19c00887cb023e 0x1f2c65e87a88253 0x179c02c811f0f86 0x4a4033802f0022) (w 0x3fc3df402f8186 0xe6c5278a8480b3 0x19e28988270dde 0x1b7c36e8aa11519))) (q (q (w 0x25fc11c80670326 0x18418e8317000a 0x2854097823500ae 0x5d406c893d0f3e) (w 0x16401780110bce 0x20404580d30f7e 0x16606987be800b 0x1fb2002c0050cca)) (q (w 0x30403c4067803a 0x30e10487c88183 0x1ac438b805707c5 0x104a02bc6db0dbe) (w 0x2f242a28bdb006e 0x64c152861d0c3e 0x884327403786de 0x3dc12588790712))))))) (q (q (q (q (q (q (w 0x151207fc3dd10da 0xc7c30e8bc90826 0xe8c00d82a7054a 0xf741b7800100c2) (w 0xc7c36281488003 0xfdc0008057006e 0x21b41b783dd01fe 0x606085e700f2)) (q (w 0xf6c21e86c90a95 0xe9c48c881112c6 0x21b41b780f71656 0xfac11e854a8037) (w 0x2f6c4b1861b087a 0xde436836f1022 0x3d4090858f16bd 0x406d801b006e))) (q (q (w 0x141b785e70182 0x317a000c02f0022 0x37a002c1830cce 0x1a9439e81e90a7e) (w 0x1dbc18b829d14ba 0xdcc3ac836d02aa 0x191c03580bf000a 0xa8c30e82648037)) (q (w 0x3ac62f40578eb2 0xc5c14e8a5d0e2e 0x4ac00280570ede 0x221446e83bb00d6) (w 0x1432380bf0756 0x179c045801b00d6 0x401780110102 0x15e39286208037)))) (q (q (q (w 0x1cba00dc0d90035 0x179c64284cf0216 0x6fc1dd838f00d6 0x1e61b788dd03de) (w 0x7425f825900b5 0x19c137813906c6 0x5b43a740678bce 0x179c033852f03ba)) (q (w 0xeac5ec80050102 0x138c49a800509f6 0x6fc1dd838f098e 0x1e41b788dd03de) (w 0x36c0db8120800b 0xeec03c8037000a 0xdbc0df88dd03de 0x179c01780010036))) (q (q (w 0x2a9439140018022 0x163cf8a151542 0x1962000c0010ee9 0x103425a83a10786) (w 0x9ac297858c8023 0x1bcc38c836f0e92 0x6c19080108037 0x1cac02b401b86de)) (q (w 0x1f7c0078800805f 0x15e00087ba806f 0x15a033cd1f0db1 0x20400e87bd08f6) (w 0x3c3eb40578f92 0x199402b40798f9a 0x3061698b1c80af 0xfb2063c0c716e5))))) (q (q (q (q (w 0x63ba800100ae 0x202bc4290d19 0x15a06cc7bf090a 0x1efa02bc42309c2) (w 0x15c15740db890a 0x1e440a540578d42 0xb3406c40df8102 0x1ea206fc0df0296)) (q (w 0x210c3e589551aae 0x37e000811d01be 0x36400e82cd0f91 0x250406f40eb8102) (w 0xb743db40ff81b2 0x133c075884301fe 0x364000811d003a 0x1ef206fc08101be))) (q (q (w 0x42e00080ff88fe 0x3ac3de40df81be 0x2f6c30a8d7a81d7 0x4456e8657100e) (w 0x1f0c1b783210972 0x3ac3dd80d901be 0x1224040801d0f92 0x1206cc7bd0002)) (q (w 0x3264378821f02ee 0x11fc0004005896e 0x11e43df40d981b2 0x3ae19081f681bf) (w 0x208fc6b702b1 0x14dc00d4129907e 0x1f1457c87c306de 0x16242e280c70252)))) (q (q (q (w 0x60443b861503f2 0x12e42ce87c10bbe 0x1f2406c83210f7e 0x6e040810b003a) (w 0x2fb41338db9023d 0x105407584090b22 0x7e406e80d50036 0x1f2419084b90c96)) (q (w 0x42c3df801d01b2 0x1fea00dc1290102 0x6a040c7f315f2 0x12aa000c001090a) (w 0x11fc061401b821a 0x40ca408f811e 0x41c17b8a17042e 0x428b85dd027e))) (q (q (w 0x68444d8022818f 0x482011c00106ee 0x24d41b7812d0032 0x1200cc06b037e) (w 0x1620a85b90156 0xf3a055c08f0ee9 0x35617081050d56 0x4337845b0571)) (q (w 0x1c4437283e281b3 0x11dc37f872706d2 0x28543cf80d701a2 0x2e40668a1f086e) (w 0x146c3e187bf02ea 0x14440638479088a 0xb2c59483650696 0x40cf859f03ea)))))) (q (q (q (q (q (w 0x100c2db80a681bb 0x11dc1b483a10a82 0x37404080cd143e 0xd9406c855f04e6) (w 0x188c31585110696 0x167c1658b2903ea 0x3c222819f0a36 0x7cc01940818002)) (q (w 0x224406b80d109a2 0xf6405c8005142a 0x743e2841502ea 0x1f2404080df0a36) (w 0x7404580ab145a 0x406a40058f92 0x82400287a90067 0xb4c1f740058f92))) (q (q (w 0x69c170828f033e 0x19141f940818002 0x33405440a785f2 0x5fa054c44506ca) (w 0x75c128825f0162 0x1140258465010e 0xd9406686d502ba 0x19c68f8119088a)) (q (w 0x253a022c001051e 0x144409e82970cba 0x15140b7821504a2 0x100c1b483fb03ae) (w 0x141c34484ed022e 0x102c25684bd11da 0x347c03381ad008a 0x167c1478445073e)))) (q (q (q (w 0x23e2022c0010232 0x5d400089350132 0x146c0b487fb036a 0x24d406780448097) (w 0xe5c3d487c302ea 0x3c03f804b09ea 0x28b400280ab011e 0xe643e240458f92)) (q (w 0x28b40558045088a 0x2aca002c0df000a 0x33405488850222 0x30a022c4450696) (w 0x12e0928005800a 0x7ea002c0050f8d 0x22cc1d281ad00a2 0x1fe22c825a80cf))) (q (q (w 0x411686a315f5 0xaac1fe88ec810f 0x15bc22a8b4303be 0xfba054c6970b3e) (w 0x69c0ec855f04ae 0xad4116819f051e 0xdbc47440b18002 0x1fd2061c4cf0682)) (q (w 0x133c0ba80c31122 0x30c11387e88187 0x8c424380b10f76 0x2c11682b5010e) (w 0x120c02587bd0156 0x30e00087c9000a 0x1eaa066c0011b35 0xc0c3e940d5890e))))) (q (q (q (q (w 0x133c06a82e5090e 0x1f4206ac0010952 0x35600580d5090e 0x120c06a84870f9d) (w 0xb940ba842a81ab 0x1ac1a084e30f66 0x141206cc001099e 0x3643fa8415041e)) (q (w 0x29206cc00b099e 0x32c69e8441067a 0x138c3d7828f05ca 0x33406a80d90fce) (w 0x2ac005808f0186 0x14241804b0f7a 0x1fea052c0010f92 0x2a43eb83310b36))) (q (q (w 0xa4351856f010e 0x19a043c0010016 0x21ac4008067882a 0x138c0cf822d056a) (w 0x2a6000836f010e 0x8c443580b10f71 0x2c6000822d056a 0x1eca061c8db1001)) (q (w 0x2c406180491756 0x20a41b780870152 0x1ef43e480ab014a 0x21e00080050096) (w 0x138c054c22d0165 0x1fbc34b80490f5e 0x2944148483010e 0x12c3de87c90156)))) (q (q (q (w 0x2a2043c001000a 0x83c07b88f90002 0x1f9c34b80490f62 0x29441480870ff6) (w 0x1ef43e484830156 0x23c02580050016 0x46c3de40058002 0xb2c3aa832e8097)) (q (w 0x14c00240878002 0x23e3ba80ff01b6 0xb3c05784390a69 0x40cf80050ca2) (w 0xa4404387c4814b 0x15ac15d86510c66 0x1436b80e7033e 0x1740f940a98002))) (q (q (w 0x31040368011074a 0x1f0c20a836f0082 0x146c41f80a9018a 0x12143df83150f7a) (w 0xa4404380a508fe 0xaec00286510c66 0x1b5c073819f0ad6 0xc4c00840418002)) (q (w 0xf6c2e487530e02 0x26c426684c90586 0x460da8c5906de 0xc0430685891479) (w 0x17341f883050c6e 0x1b9c66b83770512 0x443e185dd0aba 0x122415e85e70f96))))))))) (q (q (q (q (q (q (q (q (w 0x4002808b08be 0x17dc13381ea8023 0x119c17882c880bb 0x164461c8357035e) (w 0x29042048caf00ba 0x107420a80c50972 0x4435787cb0f8a 0x194428d84f5107e)) (q (w 0x23c020808b000a 0xb1461382c88023 0x1f1c00880da8083 0x11ec3e940118eea) (w 0x16aa02ec4190fbe 0x18e43e7878f009e 0x3042c4878e809f 0x268419a8337009e))) (q (q (w 0x67c00288170b72 0xb4c3ed404f8002 0x146c0278a2d0f9a 0x22c000805d033e) (w 0x183c33b81c0809f 0x140ba8a150b62 0xada02ec011009e 0x172043c29301c6)) (q (w 0x1efc00286391902 0x17410784f6811f 0x18e4008811d018e 0x1763e2808f000a) (w 0x1743f380c70fd1 0x1b2c057405d811e 0x23c02e87d90fba 0x22c0008005033e)))) (q (q (q (w 0x1efc27e800480bb 0x13e008805d009e 0x1efc07b824700c9 0x10643e2405d800a) (w 0xc941ed802680cb 0xdbc436827f1022 0x1f2c3e280230f86 0x19402e80f7006a)) (q (w 0x1f9a013c011009e 0xa43e780230276 0x17401387ef0fd2 0x982011c04f0022) (w 0x35c09680d1193a 0x3dc0ba83d91b4a 0x8c008804f004f 0x73c0a040238f7e))) (q (q (w 0x1760698022809f 0x23e20c84810fa5 0x11e1c08047042d 0xae4067814d1aa1) (w 0xac00680470522 0xccc4d58c69062a 0x6841ac85ff0b12 0x1418587c3015e)) (q (w 0x11e00082cb033e 0x15c35080430f85 0x23c16580470f96 0x8c008805d0f8a) (w 0x1f0c1678756808f 0x34c6ed830b07be 0x1cc3b34057800a 0x263c11781cd0402))))) (q (q (q (q (w 0xac1a585b50aa2 0x2bc05281db07a2 0x143288517059e 0xae00085e7033e) (w 0x2d8c21e85bb17b1 0x9fc5ed83250a9e 0x1f0c07b836f1022 0x34c02b87bb0056)) (q (w 0x8c27a80470902 0x21a011c011000a 0x8c3e3402b8002 0x20ac1f2837a8047) (w 0x1c7c35b843f0516 0x1d04017404781ee 0x273c40685c70ea6 0x50c017c6390ed6))) (q (q (w 0xb0415f81b5035e 0x24d409680bb0132 0x298a02bc00100d6 0x17b461b80bf0436) (w 0x1f0c045806b036a 0x1428d805702e6 0xbc3e5405780ca 0x6bc16082bf185e)) (q (w 0x4b405d8099035a 0x1ac002851b126a 0x402b853b00ca 0xbc0ba8058805f) (w 0x5a423c87e8805f 0x19401780370fbe 0x29045ac85e2805f 0xb1c38e80f2806f)))) (q (q (q (w 0x164c1da861d0dd2 0xcdc3c785470a86 0x6d440b85b9066a 0x140178a2d0fba) (w 0x196c01b40578116 0xb5425c8a151356 0xbc31c851b09ee 0x11e43e74037800a)) (q (w 0xde23d803700bb 0x15843ec86cb0a61 0x143e6835b0902 0x4401180570a2e) (w 0x1740ba801080e7 0x8c039847b006e 0x38c5d040378022 0x1da403a85510892))) (q (q (w 0x161c4f6800f07aa 0x6043e588a50a62 0x1e41ad89150ac2 0x194402b8517006e) (w 0x14008802f0bce 0x19d201bc0010046 0x203439f80578112 0x26416082bf139e)) (q (w 0x1dac3078935025a 0x4035863908e6 0x17b403e80a680bb 0x18e4239811d041e) (w 0x14017805d00d6 0x9e42a1405d8a36 0x17b42dc81810f1e 0x17406f4073836a)))))) (q (q (q (q (q (w 0x179c17780730fba 0xbc01b8005072e 0x323a02ec0110046 0x131c18885f90bd2) (w 0x26416089cf101a 0x11cc3b58935025a 0x1ce000806b0c72 0x29042f7801501f9)) (q (w 0x237420584ad1356 0x2c9c1b486ab110a 0x1ac31c801708ee 0x26aa03ac001088a) (w 0xc3c23884b30bd6 0x20344c480a30582 0x3bc0228075098e 0x1cc1de812b01da))) (q (q (w 0x1dac28d84450732 0x1ac31c8473002e 0x15a022c005005e 0x273c40687630932) (w 0x4b404c82c1057e 0x18e4239860f126a 0x294a02bc00100d6 0x17a42f580fd002a)) (q (w 0xd7c64784950636 0x5c4e7880d0ec6 0x4035863908e6 0x60450b81e4802b) (w 0xc3c0f384930966 0xccc19a82c10456 0x4ac07680ef002a 0x5a43ec8057077a)))) (q (q (q (w 0x17428b80450ed2 0x18e43b5801708e6 0x14034806b0a36 0x44011802f006e) (w 0x1e0c5e840158116 0xf04529401781ee 0x26ac11289e1077e 0x1ac00b402f8c72)) (q (w 0x1160028065006f 0x11c393859102c1 0x310c00b805500be 0x14022818701ee) (w 0x4400a8023006e 0x27fc0324037800a 0x4400a80f70046 0x195c56e8012808b))) (q (q (w 0x35c0a381450d6a 0x30c4096804501a2 0x8c032806b01f6 0x14008801501ee) (w 0x9c00a4013806e 0x6ea022c0130022 0x16f430c831311d6 0x6d405082c9058e)) (q (w 0x165c2f8405781ee 0xee42c485b7191e 0x19c445285310406 0x19443e7835b0ac2) (w 0x376c28b85e7000a 0x5402280570f86 0x4c01b80050022 0x55c5f040378046))))) (q (q (q (q (w 0x28a432d8a410dbe 0x4b406880d7028e 0xdc03580fb1862 0x146c00a80f70026) (w 0x40118011000a 0x39c00d40118f8e 0x1ea43ba80138002 0x1ea200ac0110f7a)) (q (w 0xdfc3e1401b8022 0x279a011c00105c6 0x8c3e589df01c2 0x1d8437582e3034a) (w 0x1dd4000828f0012 0x5400d87bf09e6 0x132c0174015824e 0x8e035876b0d66))) (q (q (w 0x14945e686610269 0xbe0ba8a9b07b2 0xdbc6428173009d 0xde035876b0032) (w 0xd2c3c78511053d 0x6fc2dc852305de 0x24d2022c3970a76 0x894352404f8246)) (q (w 0x94c34f40579482 0x72417081ff03f6 0xcc3de405d8002 0x408a87128067) (w 0xcc3e287c302e2 0x240e480810f76 0x3402e82cb000a 0xa3c17080cb0056)))) (q (q (q (w 0xce000819f034e 0x22a02ec1d10f75 0x13f428d84b90046 0xcc002805d00b2) (w 0x8e00880150036 0x1f14002802f0065 0x6c01187bf0832 0x1eec2408011002a)) (q (w 0x13c3cf8c1e80b3 0x164027ca9b02ea 0x5400d80330046 0x1f0a02ec0050022) (w 0x16846ea4037806e 0x1d9c20189d1097e 0x1a84272834700b6 0x1f2c0b988dd0696))) (q (q (w 0xdc00c836f037e 0x1428d80090f86 0x663e280010f7e 0x1f0a01bc05d0f7d) (w 0x17400c85e7008a 0xcc01180590012 0x1400a801b0022 0xe45ed40458002)) (q (w 0x27438940399022 0xeec01c80ed12ee 0x5f4272834711ba 0x1d9c3e5836f037e) (w 0x114000828f0f86 0x640348077006e 0x24011805900ba 0x4400a801b0066))))))) (q (q (q (q (q (q (w 0x234c004c7c70002 0x5600f80088023 0x8b41f4824f0f85 0x4400a80f70016) (w 0x1f0a00cc0010012 0x7b400c401b89c6 0x54004800b0052 0x20a400440198022)) (q (w 0xdbc03387c4803f 0x640088015003e 0x240cf82b5045a 0x6600482550002) (w 0x4400a84e3003d 0x2400587c30032 0x546e98008802b 0x185c00640158f52))) (q (q (w 0xa3c1a3883d021e 0x347a00cc00105ca 0x34f4220850d00fe 0xb9414780cb0ade) (w 0x8e00080150012 0x1400f81710f95 0x8c3e2801104aa 0x4004801505ca)) (q (w 0xa3c17280cb0032 0x160008009002a 0xada004c0010345 0x415d40118002) (w 0x6600080e2802b 0xa4a00fc00101d1 0x414740238002 0xce00082908053)))) (q (q (q (w 0x123a01bc0010715 0x428640398002 0x1660008528808b 0x184202dc0010aad) (w 0x40af405d8002 0x19e000861680cb 0x74a034c0010655 0x438940738002)) (q (w 0x1de000872c80eb 0x12203cc0010789 0x43a540498002 0x1fe0008ada80fb) (w 0x39a040c0010ec1 0x417240878002 0x23e00081908113 0x67204cc0010459))) (q (q (w 0x4170409d8002 0x28e00081968143 0x392052c0010385 0x41c140a78002) (w 0x600081048153 0x2ae13482670de1 0x1faa057c0230019 0x22c3e340b18202)) (q (w 0x2ee19381d68167 0x1e7c06b80ad0e89 0x1eec05c80d10172 0x1ea43de817508f6) (w 0x32056c7bf0096 0x32034c07d00d2 0x4203ec019003e 0x11200fc01f013a))))) (q (q (q (q (w 0x7c00680190226 0x601480a10002 0x4c00080650ee9 0x1405687bf0f7a) (w 0x4e00287c08003 0x663e480bd0001 0x64022c0530001 0x1f2406687c48033)) (q (w 0x1f22022c0450032 0x1640d54053817a 0x2b6296801280b3 0x179c000848700dd) (w 0x600c800b008a 0x1efa00cc2710409 0x21b418440018002 0x2022cc890a26))) (q (q (w 0x1214000406f81a6 0xc9464f40b98eea 0x186c33c82c70a1e 0x11bc19b83350c3e) (w 0x3dc0098c511232 0x12ec1e440bd80de 0x2dc393808d0b2a 0xc219827d02fa)) (q (w 0x1841cd839d0ece 0x12043dd830b1a6a 0x14401880bd076a 0xe07b8c43002e) (w 0x1bc00087a900a6 0xc605c80a10026 0x4c03780030001 0x1466ed80008007)))) (q (q (q (w 0x32141d282e705fd 0x53c028829906de 0x1bc27a85130466 0x400186390026) (w 0x16c08a807c80c3 0x1f0c4aa82d705b6 0xc3d4802900c2 0x1bc01880530ca2)) (q (w 0x14c03740038172 0x1c9c26a864c8063 0x1ac02a805f008e 0x3dc62180170646) (w 0x4a00bc06f0026 0x2372022c06f008a 0xef420f812b08ce 0xec39885a702e6))) (q (q (w 0x1c8c39387010eb6 0x18e400084f5075e 0x1ac2a6876b008a 0x15a01dc06f0026) (w 0x134c259880d0426 0x5c3d4403b8076 0xaf401d8050802f 0x2e40378639002e)) (q (w 0x42001c0030062 0xa008c00500b2 0x2001c0010906 0x2ec03440018906) (w 0xa4005806705ae 0xc3e240178112 0x1e440374003815a 0x600087c70006)))))) (q (q (q (q (q (w 0xe0f1825d19a1 0x1f4006805d129d 0x28c0fe80388063 0xb6c16b803f067e) (w 0xa400f80310392 0x18c237401f8142 0xb6410384c7174e 0x323c5ec403181ee)) (q (w 0x254c1a382d68073 0x340e280188077 0x8c051809d042e 0x43e540198066) (w 0x175c36e807e8047 0x35746a883450e4e 0x144c07b81791562 0x3441468d128067))) (q (q (w 0x1cdc2bc8a9b068a 0xc43e1899702ea 0x143e0803701ee 0x2a0c145865e807f) (w 0x6040d687370a3a 0x21413e81f1040a 0xd44cb80330ece 0x1dd407b80310f86)) (q (w 0x1eec122803f107e 0x8c3d487c100a6 0x8c00787bd000a 0xda019c7c70f8a) (w 0xd600787bd004e 0x1f0404384b900ed 0x9c3ba403f800a 0x1ea40298035007e)))) (q (q (q (w 0x8c00780330f7a 0x103412e40278f8e 0xc42bc8a9b0f86 0x1f043e280370067) (w 0xa01ac0050002 0x144c0368ac7080a 0x131c63f40038002 0xc1c34a8add00e6)) (q (w 0x29c006805b062a 0x85c0e6809d0032 0x1734052820503e2 0xc3e1842d05b2) (w 0x1dd4043808300ba 0x1f0400787bd003a 0x1f143b3827d0972 0x2f9401a8033000a))) (q (q (w 0x1f143d487c100a6 0x4011800f0f7a 0x23a001c7c7000a 0x17c412186cd0972) (w 0x1f04029858b1172 0x9c00184150f7a 0x1f1c0028023001e 0x1f0a00cc3ed0007)) (q (w 0x1ea43ba80430062 0x1efc3e286a1090a 0x64011800f0f7a 0x52013c7c70006) (w 0x1ef200ac3150302 0x1874331403180a6 0x162c37e8a350192 0x101c2e740338002))))) (q (q (q (q (w 0xd41a68038806b 0xd3c0198351037a 0x162c242877501ee 0x1ef43d487c100a6) (w 0x8c00780030f7e 0x1400080270032 0x6618d863c8007 0x12b40a888bd0151)) (q (w 0x5432c4027819e 0x33c2c5802713ea 0xe00187c6802b 0x9e05080290075) (w 0xc0138519003d 0x121c001c0050046 0x1ef410c8774804f 0x1f0c3e4847d0916))) (q (q (w 0x1eec00187cb0016 0x122c00140298002 0xd427e8774806b 0x9c3dd87a90052) (w 0x2643e583e90f8a 0x7c00087bf0006 0xc3e5800b0a32 0xc24180050002)) (q (w 0x7e00080b28007 0xa341f084c9047d 0x9e0ba85791536 0xa6001800500c9) (w 0x18c402980270f81 0x1400184f300ca 0xd1c00b40278f7e 0x1eec0138b64802f)))) (q (q (q (w 0xd60248016804f 0x9e3dd8481004d 0x1ec038802b0019 0x2bc008402b8262) (w 0xc098807b00e2 0x2ff41f3804c8023 0x26c1e980b5175a 0x10bc2e680870396)) (q (w 0x5941e980b6806f 0x1124039813708ba 0x40c0998037001a 0x1ca01bc42f010e) (w 0x2dc0068165026e 0x10bc01b83d70396 0x40c2e68921076e 0x9ec2178094801b))) (q (q (w 0x1cc53d8166806f 0xedc2748aef094a 0x3441b803706ce 0x360028103010e) (w 0x341d88427012d 0xb2015c02b001b 0x1562016c3610126 0x5940ea80910c0a)) (q (w 0x24245f4868d106e 0xedc27486491242 0xc00385cd0722 0x27c4848236806f) (w 0xb401b842709e2 0x1734043802b00f6 0x21c008800c8057 0x235c1f38558801b)))))))) (q (q (q (q (q (w 0x10bc4b380b703aa 0x1c2e68391006e 0x242ea8003106e 0xac0068021004a) (w 0x1dd43e1876702f6 0x743e48bc117ca 0xe5c00787bf0f7a 0x1400187c10f52)) (q (w 0x1e01180270492 0x13c0018ccf0f6d 0x1ef43df8003003a 0x2c8c3da4009801e) (w 0x6c3d4400d8052 0x3400580118006 0xc004806b0052 0x8c01380070f7e))) (q (q (w 0x1c15e8078800f 0x13c02940098002 0xc00787bd0c62 0x5c001400d8f7e) (w 0x2400681b10f8e 0x1f140138023000e 0x188c1998040800f 0x262e6868d0d26)) (q (w 0x22006c127000d 0x4427287a901ee 0x8c23c87bd0d42 0x260068007004e) (w 0x1f0402983f70f85 0x1ef465e80050002 0x1f1c24182bd001e 0x3400480230906)))) (q (q (q (w 0x1e3e28007004e 0x4004c0650161 0x22e2006c003000a 0x198c20880f919b2) (w 0x196466f818b06a6 0x2df4204803d0cb6 0x162c26084b90032 0x1ea40008003000e)) (q (w 0x1ef400e87c90f82 0x1efc3e38023001e 0x2043ba4011800a 0x4425c89f50302) (w 0x1efc00e87c90b16 0x3c3de87c1000e 0x4600287c70046 0x256420486150211))) (q (q (w 0x99c25c801903ee 0x130400884151172 0x743e4858b0f7e 0x1f1c011800f0f7a) (w 0x1400187c1000e 0x14c006400f824e 0x24007400d801e 0x2600180050002)) (q (w 0x3a008c02f0005 0x1efc0018007005e 0x22a004c009001a 0x22006c00100a6) (w 0xd2c00a40099bb6 0xbb407b8c310066 0x34003811d0f52 0x4c007801f0012))))) (q (q (q (w 0xa54055400d8006 0x1d40d6847103ce 0xaf407680f101ea 0x1f042c5801900d6) (w 0xc4003800f0012 0xc006801f08be 0x4aa006c0050002 0x162c006812d02d6)) (q (w 0x3c004806b0f82 0x7c22f8031000e 0x163e38003000a 0x12c00280291ba5) (w 0x3624580048013 0x1f22007cc3d0005 0x3c263892b0022 0x1ea4006877501ee))) (q (q (w 0x1efc00587c30f96 0xc0048005000e 0xd400240078002 0x400187cb000e) (w 0x424180048003 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4164,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,Z2009,Z2896⟩,⟨Z183,Z1235,(R u108 (R u106 Z2260 106) 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R u21 Z1461 21),(R (R Z2457 u44 44) u176 176),Z3557⟩,⟨Z883,Z1798,Z2696,Z3936⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1081 21),Z2043,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z336,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3298⟩,⟨Z567,(R u14 Z1519 14),Z2560,Z3651⟩,⟨Z925,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2791,Z4046⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨(R Z429 u137 137),Z1358,(R u106 Z2367 106),Z3327⟩,⟨(R u14 Z674 14),(R u79 Z1595 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3765⟩,⟨(R Z962 u17 17),(R u37 Z1910 37),Z2815,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨Z156,Z1180,Z2181,Z3192⟩,⟨Z488,Z1422,Z2416,Z3500⟩,⟨(R u79 Z761 79),(R u106 Z1756 106),Z2676,Z3866⟩,⟨Z995,(R u37 Z1960 37),(R Z2855 u117 117),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1044 21),Z2019,Z2906⟩,⟨Z192,(R u57 Z1248 57),(R u108 (R u106 Z2264 106) 108),Z3252⟩,⟨(R u79 Z544 79),(R u85 Z1482 85),(R u108 Z2467 108),Z3610⟩,⟨Z898,Z1809,Z2753,Z4018⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),Z2049,(R u121 Z2942 121)⟩,⟨Z370,Z1315,(R u101 Z2322 101),(R Z3313 u96 96)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1544,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3666⟩,⟨(R Z930 u81 81),(R u108 Z1846 108),Z2795,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R u121 (R u106 Z2100 106) 121),(R u121 Z3143 121)⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2383,Z3373⟩,⟨(R u14 Z685 14),(R u79 Z1599 79),Z2626,Z3810⟩,⟨Z970,(R Z1931 u166 166),(R Z2830 u53 53),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z160,Z1195,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R u106 Z505 106),Z1429,(R u79 Z2424 79),Z3517⟩,⟨(R u79 Z773 79),Z1765,Z2680,Z3908⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z2862,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),Z2025,Z2910⟩,⟨Z285,(R u121 Z1268 121),(R u108 Z2274 108),(R Z3260 u123 123)⟩,⟨(R u79 Z551 79),(R u85 Z1493 85),Z2488,Z3632⟩,⟨(R Z904 u17 17),(R Z1813 u97 97),Z2767,Z4026⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),Z2056,Z3052⟩,⟨Z402,Z1331,(R u14 Z2333 14),Z3317⟩,⟨(R u108 Z611 108),(R (R Z1552 u78 78) u96 96),(R Z2588 u122 122),Z3690⟩,⟨Z943,(R u101 Z1889 101),Z2799,Z4058⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R u108 (R u106 Z2145 106) 108),Z3158⟩,⟨(R u14 Z460 14),Z1375,Z2390,Z3424⟩,⟨(R u14 Z690 14),Z1728,Z2639,Z3818⟩,⟨Z981,(R u101 Z1937 101),Z2839,Z4107⟩⟩,⟨⟨Z172,Z1214,(R u108 Z2201 108),(R Z3210 u122 122)⟩,⟨Z516,Z1440,(R u79 Z2428 79),Z3524⟩,⟨Z777,Z1774,Z2685,Z3922⟩,⟨Z1018,(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1076,Z2030,(R u57 Z2925 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1280 121),(R u37 Z2287 37),Z3292⟩,⟨(R u79 Z557 79),Z1507,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩,⟨Z921,Z1819,(R Z2776 u53 53),Z4032⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1111 85),Z2063,(R u57 Z3106 57)⟩,⟨Z406,(R Z1339 u122 122),(R u14 Z2345 14),Z3322⟩,⟨(R u79 Z657 79),(R (R Z1574 u15 15) u32 32),(R Z2593 u122 122),Z3703⟩,⟨Z954,Z1905,Z2811,Z4064⟩⟩,⟨⟨Z151,(R u85 Z1167 85),(R u108 (R u106 Z2158 106) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z471 14),(R Z1390 u123 123),(R Z2406 u15 15),Z3430⟩,⟨(R (R u14 Z696 14) u142 142),Z1750,(R Z2645 u123 123),Z3823⟩,⟨(R Z988 u81 81),(R u101 Z1941 101),Z2849,Z4124⟩⟩,⟨⟨Z177,Z1221,(R u108 (R u106 Z2250 106) 108),Z3231⟩,⟨Z528,Z1447,Z2439,Z3547⟩,⟨Z795,(R Z1787 u33 33),Z2690,Z3930⟩,⟨Z1027,(R u101 Z1996 101),Z2886,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4166,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,Z2011,Z2900⟩,⟨Z184,(R u57 Z1239 57),(R u108 (R u106 Z2261 106) 108),Z3239⟩,⟨(R u79 Z539 79),(R u21 Z1462 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3559⟩,⟨Z894,Z1799,Z2697,Z3937⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1083 21),Z2045,(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3301⟩,⟨Z570,(R u14 Z1520 14),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661⟩,⟨Z926,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2792,Z4047⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R (R Z2086 u33 33) u42 42),(R u121 Z3132 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3328⟩,⟨(R u14 Z682 14),(R u79 Z1596 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3767⟩,⟨Z967,(R u37 Z1911 37),Z2823,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨Z157,Z1182,Z2183,Z3193⟩,⟨(R u106 Z495 106),Z1423,(R u79 Z2417 79),Z3501⟩,⟨(R u79 Z767 79),Z1757,Z2677,Z3868⟩,⟨Z1001,(R u37 Z1961 37),(R Z2856 u117 117),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1046 21),Z2020,Z2907⟩,⟨Z193,(R u57 Z1251 57),(R u108 (R u106 Z2265 106) 108),Z3257⟩,⟨Z546,(R u85 Z1487 85),(R u108 Z2478 108),Z3611⟩,⟨Z899,Z1810,Z2764,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1104 85),Z2051,(R u121 Z2943 121)⟩,⟨(R Z375 u136 136),Z1325,Z2325,(R Z3314 u96 96)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1547 u78 78) u96 96),Z2574,Z3668⟩,⟨(R Z932 u81 81),(R u108 Z1853 108),Z2796,Z4053⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1143 21),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨(R u65 Z450 65),Z1369,Z2385,Z3375⟩,⟨(R u14 Z686 14),Z1712,Z2627,Z3811⟩,⟨Z971,(R u101 Z1932 101),(R Z2832 u53 53),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z161,Z1201,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R Z506 u78 78),Z1430,Z2425,Z3519⟩,⟨(R u79 Z774 79),Z1770,Z2682,Z3914⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z2863,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),Z2026,Z2911⟩,⟨Z286,(R u121 Z1271 121),Z2276,(R Z3262 u123 123)⟩,⟨Z554,Z1496,(R u57 Z2490 57),Z3633⟩,⟨(R Z906 u17 17),(R Z1814 u97 97),Z2768,Z4027⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),Z2057,(R u108 Z3097 108)⟩,⟨Z403,(R Z1336 u122 122),(R u14 Z2339 14),Z3318⟩,⟨Z612,Z1553,(R Z2589 u122 122),Z3691⟩,⟨Z944,(R u101 Z1891 101),(R Z2802 u117 117),Z4061⟩⟩,⟨⟨Z146,(R u85 Z1157 85),(R u106 Z2152 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z462,Z1381,Z2394,Z3425⟩,⟨(R (R u14 Z693 14) u142 142),(R (R Z1734 u33 33) u42 42),(R Z2641 u123 123),Z3820⟩,⟨Z982,(R u101 Z1938 101),Z2840,Z4110⟩⟩,⟨⟨Z173,Z1215,(R u108 Z2205 108),Z3211⟩,⟨Z520,(R Z1443 u96 96),Z2429,Z3525⟩,⟨(R u14 Z788 14),Z1775,Z2686,Z3924⟩,⟨Z1020,(R u101 Z1986 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1077 21),Z2031,(R u57 Z2926 57)⟩,⟨(R u79 Z331 79),Z1288,(R u37 Z2290 37),Z3293⟩,⟨Z558,(R u14 Z1510 14),Z2541,Z3642⟩,⟨Z922,Z1822,(R Z2777 u53 53),Z4033⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1112 85),Z2064,(R u57 Z3111 57)⟩,⟨(R u1 Z408 1),(R Z1340 u122 122),(R u14 Z2349 14),Z3323⟩,⟨(R u79 Z660 79),(R (R Z1577 u15 15) u32 32),Z2594,Z3752⟩,⟨Z956,(R u37 Z1906 37),Z2812,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z152,(R u85 Z1168 85),(R u106 Z2161 106),Z3186⟩,⟨Z473,(R Z1391 u123 123),(R Z2408 u15 15),Z3488⟩,⟨(R u79 Z755 79),(R u106 Z1752 106),(R Z2646 u123 123),Z3824⟩,⟨Z989,Z1957,Z2850,Z4125⟩⟩,⟨⟨Z178,Z1224,(R u108 (R u106 Z2251 106) 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z532,(R u21 Z1449 21),Z2444,Z3550⟩,⟨(R u79 Z808 79),(R Z1788 u33 33),Z2691,Z3931⟩,⟨Z1029,(R u101 Z1997 101),Z2887,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4167,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1040,Z2016,Z2902⟩,⟨Z186,(R u57 Z1242 57),(R u108 (R u106 Z2262 106) 108),Z3246⟩,⟨Z541,(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z896,Z1801,Z2698,Z3938⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1085 21),Z2046,(R u121 Z2940 121)⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3302⟩,⟨Z576,(R Z1522 u32 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3663⟩,⟨Z927,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2793,Z4048⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3351⟩,⟨(R u14 Z683 14),Z1597,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3773⟩,⟨Z968,(R u37 Z1912 37),Z2824,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z158,Z1188,Z2185,Z3199⟩,⟨Z499,Z1424,(R u79 Z2418 79),Z3505⟩,⟨(R u79 Z771 79),(R u106 Z1758 106),Z2678,Z3895⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R Z2858 u117 117),Z4133⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1050 21),Z2022,Z2908⟩,⟨Z247,(R Z1256 u17 17),(R u108 Z2268 108),(R Z3258 u123 123)⟩,⟨Z548,(R u85 Z1488 85),(R u108 Z2480 108),Z3612⟩,⟨Z901,Z1811,Z2765,Z4024⟩⟩,⟨⟨Z87,(R u85 Z1105 85),Z2052,(R u121 Z2944 121)⟩,⟨Z400,Z1326,Z2329,(R Z3315 u96 96)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1549 u78 78) u96 96),Z2580,Z3670⟩,⟨Z936,Z1867,Z2797,Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1144 21),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨Z455,Z1372,Z2387,Z3384⟩,⟨(R u14 Z687 14),Z1724,Z2630,Z3816⟩,⟨Z972,(R u101 Z1934 101),Z2837,Z4104⟩⟩,⟨⟨Z162,(R Z1203 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨Z512,Z1434,(R u79 Z2426 79),Z3521⟩,⟨(R u79 Z775 79),Z1771,Z2683,Z3916⟩,⟨Z1016,(R u37 Z1974 37),Z2869,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),Z2028,(R u57 Z2923 57)⟩,⟨Z289,(R u121 Z1274 121),(R u37 Z2278 37),(R Z3263 u123 123)⟩,⟨(R u79 Z555 79),Z1500,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨(R Z908 u17 17),(R Z1817 u97 97),Z2770,Z4030⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1109 85),Z2058,(R (R Z3100 u122 122) u123 123)⟩,⟨Z404,(R Z1337 u122 122),Z2343,Z3319⟩,⟨Z618,Z1566,(R Z2591 u122 122),Z3694⟩,⟨Z945,(R u101 Z1895 101),(R Z2803 u117 117),Z4062⟩⟩,⟨⟨Z149,(R u85 Z1159 85),(R u108 (R u106 Z2154 106) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z465 14),Z1384,Z2399,Z3427⟩,⟨(R (R u14 Z694 14) u142 142),(R (R Z1737 u33 33) u42 42),(R Z2642 u123 123),Z3821⟩,⟨(R Z983 u81 81),(R u101 Z1939 101),Z2841,Z4111⟩⟩,⟨⟨Z174,Z1218,Z2211,Z3225⟩,⟨Z521,(R Z1445 u96 96),Z2435,Z3545⟩,⟨(R u14 Z790 14),Z1782,Z2688,(R (R Z3925 u32 32) u96 96)⟩,⟨Z1022,(R u101 Z1987 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4150⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u21 Z1078 21),Z2034,(R u57 Z2927 57)⟩,⟨(R u79 Z334 79),Z1293,(R u37 Z2291 37),Z3295⟩,⟨Z565,(R u14 Z1517 14),Z2548,Z3644⟩,⟨Z923,Z1825,(R Z2778 u53 53),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z115 65),Z1129,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨(R u1 Z414 1),Z1341,(R u106 Z2361 106),Z3325⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1591 79),Z2610,Z3755⟩,⟨(R Z957 u17 17),(R u37 Z1907 37),Z2813,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z154,(R u85 Z1170 85),(R (R u106 Z2168 106) u122 122),Z3187⟩,⟨(R u14 Z476 14),(R Z1392 u123 123),Z2411,Z3491⟩,⟨(R u79 Z756 79),Z1754,Z2674,Z3825⟩,⟨Z990,Z1958,Z2851,Z4126⟩⟩,⟨⟨Z179,Z1227,(R u108 (R u106 Z2252 106) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z533 u15 15),(R u21 Z1452 21),Z2450,Z3551⟩,⟨(R u79 Z812 79),(R Z1791 u33 33),Z2692,Z3932⟩,⟨Z1036,(R u101 Z1998 101),Z2892,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1041,Z2017,Z2903⟩,⟨Z191,(R u57 Z1245 57),(R u108 (R u106 Z2263 106) 108),Z3251⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z897,Z1808,Z2699,Z3939⟩⟩,⟨⟨(R u65 Z68 65),(R Z1102 u150 150),Z2047,(R u121 Z2941 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3304⟩,⟨(R (R Z587 u44 44) u140 140),Z1533,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3665⟩,⟨Z929,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2794,Z4049⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3138 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3352⟩,⟨(R u14 Z684 14),(R u79 Z1598 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3774⟩,⟨Z969,(R u37 Z1913 37),(R Z2829 u53 53),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z159,Z1189,Z2188,Z3200⟩,⟨(R u106 Z501 106),Z1428,(R u79 Z2421 79),Z3506⟩,⟨(R u79 Z772 79),(R Z1761 u97 97),Z2679,(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2859,Z4134⟩⟩⟩,⟨⟨⟨Z35,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2023,Z2909⟩,⟨(R Z270 u5 5),(R u121 Z1265 121),(R u108 Z2269 108),(R Z3259 u123 123)⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),Z2485,Z3613⟩,⟨Z903,(R Z1812 u97 97),Z2766,Z4025⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),Z2053,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z401,Z1328,Z2332,(R Z3316 u96 96)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1550 u78 78) u96 96),Z2586,Z3689⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798,Z4056⟩⟩,⟨⟨Z139,(R Z1154 u151 151),(R u108 (R u106 Z2144 106) 108),(R Z3155 u117 117)⟩,⟨Z459,Z1373,Z2388,Z3412⟩,⟨(R u14 Z689 14),Z1725,Z2636,Z3817⟩,⟨Z980,(R u101 Z1935 101),Z2838,Z4105⟩⟩,⟨⟨Z164,(R Z1206 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z515,Z1435,(R u79 Z2427 79),Z3522⟩,⟨(R u79 Z776 79),Z1773,Z2684,Z3917⟩,⟨Z1017,(R Z1983 u167 167),Z2875,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2029,(R u57 Z2924 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1277 121),(R u37 Z2281 37),Z3291⟩,⟨(R u79 Z556 79),(R u14 Z1506 14),(R u121 Z2516 121),Z3639⟩,⟨Z920,Z1818,Z2771,Z4031⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1110 85),Z2062,Z3105⟩,⟨Z405,(R Z1338 u122 122),(R u14 Z2344 14),Z3321⟩,⟨(R u79 Z656 79),Z1571,(R Z2592 u122 122),Z3697⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z4063⟩⟩,⟨⟨Z150,(R u85 Z1166 85),(R u108 (R u106 Z2156 106) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z470 14),(R Z1389 u123 123),(R Z2404 u15 15),Z3428⟩,⟨(R (R u14 Z695 14) u142 142),(R u106 Z1749 106),(R Z2644 u123 123),Z3822⟩,⟨(R Z985 u81 81),(R u101 Z1940 101),Z2842,Z4113⟩⟩,⟨⟨Z175,Z1220,(R Z2222 u123 123),Z3227⟩,⟨Z522,(R Z1446 u96 96),Z2437,Z3546⟩,⟨(R u14 Z792 14),Z1785,Z2689,Z3928⟩,⟨Z1026,(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1080 21),Z2035,(R u57 Z2928 57)⟩,⟨(R u79 Z335 79),Z1305,(R Z2299 u173 173),Z3296⟩,⟨Z566,Z1518,Z2551,Z3645⟩,⟨Z924,Z1831,Z2790,Z4041⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨(R u1 Z415 1),Z1355,(R u106 Z2366 106),Z3326⟩,⟨(R u14 Z672 14),Z1592,Z2613,Z3756⟩,⟨(R Z959 u17 17),(R u37 Z1908 37),Z2814,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z155,(R u85 Z1171 85),Z2170,Z3188⟩,⟨(R Z483 u42 42),(R Z1393 u123 123),(R u79 Z2412 79),Z3495⟩,⟨(R u79 Z759 79),(R u106 Z1755 106),Z2675,Z3854⟩,⟨Z992,(R u37 Z1959 37),Z2852,Z4129⟩⟩,⟨⟨Z181,(R Z1230 u96 96),(R u108 (R u106 Z2253 106) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z534 u15 15),(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3555⟩,⟨(R (R Z829 u78 78) u96 96),Z1797,Z2694,Z3933⟩,⟨Z1037,(R u101 Z2000 101),Z2895,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
