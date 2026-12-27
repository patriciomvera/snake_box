import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2755731 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 125908377215173) (lf 6376054863)) (node (node (lf 92918464454789) (lf 3375461) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 6241755205) (lf 128108608413863)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 14698569875) (lf 17114718383)) (node (node (lf 119307817394327) (lf 14228717652) (lf 119307817394327) (lf 119307817394327)) (lf 106115557138605) (lf 6376087579) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 113812943986823) (lf 193520556818524)) (node (node (lf 9887797121270329483268) (lf 3285391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 5436465223) (lf 15638257865)) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366241173668) (lf 990910679573217428) (lf 129757943038128)) (node (node (lf 120407060603027) (lf 16644735060) (lf 120407060603027) (lf 120407060603027)) (lf 4362592315) (lf 51133398294557) (lf 3195139))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (lf 26940786663433) (lf 128106595147913) (lf 1013430876934635680)) (node (node (lf 5301723143) (lf 3359103) (lf 5301723143) (lf 5301723143)) (lf 16040452239) (lf 16040714383) (lf 893035)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 999917878962077846) (lf 2040040)) (node (node (lf 103914654638229) (lf 139653010145376) (lf 103914654638229) (lf 103914654638229)) (lf 35738356260913) (lf 139103322218715) (lf 3293453))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915957384) (lf 12175328519692063703106) (lf 128108474179749)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 11879702673) (lf 15101206729) (lf 16980484301)) (node (node (lf 10268893319) (lf 14227767363) (lf 10268893319) (lf 10268893319)) (lf 35738221977629) (lf 119311307448473) (lf 9372081034554964132026)) (node (lf 88521223381137) (lf 565315) (lf 9298167940976811278492) (lf 3326235)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 125907840311429) (lf 140202833862875)) (node (node (lf 110512261111941) (lf 3506533) (lf 110512261111941) (lf 110512261111941)) (lf 90673421238059478307602444) (lf 7315496973) (lf 1071984270166999206)) (node (node (lf 15944596496389) (lf 116558702215196) (lf 15944596496389) (lf 15944596496389)) (lf 12550824083) (lf 1531274456545771588) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 15436677222) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472877) (lf 14832853203) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 127008023109831) (lf 123710025212121)) (node (node (lf 112709673787525) (lf 3391859) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 6375989319) (lf 128108608430249)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 1761367) (lf 811091)) (node (node (lf 119857237680274) (lf 125358687682646) (lf 119857237680274) (lf 119857237680274)) (lf 8523358271) (lf 53332555767837) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929636) (lf 128107668971721) (lf 1053968771944571074)) (node (node (lf 113261375774854) (lf 3506559) (lf 113261375774854) (lf 113261375774854)) (lf 26941189333009) (lf 1513262256791076940) (lf 1941739)) (node (node (lf 7822230220957683957892) (lf 116561118134336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685107355) (lf 136903762043093) (lf 2056315)) (node (node (lf 121508719763613) (lf 138553766936676) (lf 121508719763613) (lf 121508719763613)) (lf 1441187619047702576) (lf 139103053766813) (lf 3457297))) (node (node (node (lf 22541129293829) (lf 3359067) (lf 22541129293829) (lf 22541129293829)) (lf 876603) (lf 1925325) (lf 1044961022799544484)) (node (node (lf 10134659219) (lf 13423018008) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (lf 68723839311901) (lf 136904298930329) (lf 1711436586065690716)) (node (lf 123705863938193) (lf 1614019) (lf 69825498701915) (lf 3490077)))) (node (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 8412670170696942895236) (lf 140202699612375)) (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 14027432077) (lf 1908841)) (node (node (lf 46730922074117) (lf 16644276252) (lf 46730922074117) (lf 46730922074117)) (lf 29140480991253) (lf 12544200348022960848916) (lf 16040927409)) (node (node (lf 972865490711134344) (lf 16913072252) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100905971869) (lf 16846151899) (lf 140203773386943))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 11342766215) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 14027448519) (lf 136904835899593)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 12752142502) (lf 1540282755446259734) (lf 2056419)) (node (node (lf 51129237069845) (lf 16644751446) (lf 51129237069845) (lf 51129237069845)) (lf 140200686117051) (lf 68725718556749) (lf 3449251))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (lf 97318121824421) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 10035389073414974177288) (lf 116557896908816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 35737416605713) (lf 15101206735) (lf 1941613)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 9224227824150620029082) (lf 123709622509721) (lf 8523833435)) (node (node (lf 4228079639) (lf 138553901154406) (lf 4228079639) (lf 4228079639)) (lf 106115691421857) (lf 139103322218701) (lf 3375385))) (node (node (node (lf 9740061023700435124228) (lf 3342685) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925293) (lf 1794243) (lf 61029942616103)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 5704933395) (lf 69826438291535)) (node (node (lf 1261021641035644936) (lf 15435874371) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570745373) (lf 9150593986187843240088) (lf 1711436585126035516)) (node (lf 123708011454617) (lf 1613893) (lf 6510338135) (lf 3522847)))) (node (node (node (node (lf 4630585349) (lf 3473717) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 56630687883271) (lf 1144036915530088654)) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 14832738445) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 2031651) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 121510599237829) (lf 130857723297968)) (node (node (lf 3959660571) (lf 125358553464916) (lf 3959660571) (lf 3959660571)) (lf 9298023808194401632412) (lf 53332555817045) (lf 140203706269886))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (lf 15503515783) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 16040714439) (lf 16712016041)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 104465551376534) (lf 122609976533143) (lf 1859763)) (node (node (lf 10478164998020038557708) (lf 126458870415456) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 17114325179) (lf 105180088500219139439820828) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3490133) (lf 13355901063) (lf 13355901063)) (lf 128104447385737) (lf 8560262142083443753096) (lf 13134568224772871192612)) (node (node (lf 7674638256168252850316) (lf 16644177936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 114912724066449) (lf 13429788191944845393964)) (node (node (lf 5838659603) (lf 138551351017536) (lf 5838659603) (lf 5838659603)) (lf 68723839311931) (lf 123709622493385) (lf 16980598971)) (node (node (lf 1288081172219478030) (lf 17047576702) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 106115624304800) (lf 121510330736797) (lf 3490073))) (node (node (node (lf 92919001325703) (lf 3440993) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 5436448837) (lf 13208337187768711561254)) (node (node (lf 7748434236364146507923) (lf 16644243480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 14698586323) (lf 17114718439)) (node (node (lf 153933305774088) (lf 16912449603) (lf 153933305774088) (lf 153933305774088)) (lf 139101174472891) (lf 6376104027) (lf 139105000063164)) (node (lf 1008911880453062800) (lf 11953940561512599404548) (lf 69825364451415) (lf 3457321))))) (node (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 117111478853765) (lf 8523604055)) (node (node (lf 110510650499205) (lf 3391845) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 7315497029) (lf 131407143526599)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 8043744303020015894674) (lf 16040714415)) (node (node (lf 119307280507017) (lf 14362935382) (lf 119307280507017) (lf 119307280507017)) (lf 106115557138589) (lf 6107586587) (lf 1720444884832075870))) (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026919682362613892) (lf 127008023060679) (lf 1585320401457348688)) (node (node (lf 9887797121271134789636) (lf 3342703) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 6376005711) (lf 15638257833)) (node (node (lf 86321931657363) (lf 13423149096) (lf 86321931657363) (lf 86321931657363)) (lf 103366241173652) (lf 972894631594852500) (lf 1007715)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956091) (lf 68725718605853) (lf 3227907))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (lf 57727112224777) (lf 119311039013061) (lf 1859683)) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 1712209) (lf 909419)) (node (node (lf 6641530511650192507012) (lf 12885450816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341787) (lf 999917328870719638) (lf 2040024)) (node (node (lf 121506840682645) (lf 126459138850916) (lf 121506840682645) (lf 121506840682645)) (lf 1441187619047702576) (lf 123709890977949) (lf 3326221))) (node (node (node (lf 22541129293831) (lf 3473751) (lf 22541129293831) (lf 22541129293831)) (lf 1044931881915941000) (lf 1695949) (lf 130307497435301)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 123709085524113) (lf 16980484269)) (node (node (lf 118207768879239) (lf 14228676692) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311925) (lf 136903762026649) (lf 2072701)) (node (lf 106113677893785) (lf 581699) (lf 9298154428528259072156) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 125908377182341) (lf 123710025162959)) (node (node (lf 110511187435657) (lf 3539301) (lf 110511187435657) (lf 110511187435657)) (lf 11879686309) (lf 14027432133) (lf 1044962122311188646)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 12544200348022960848916) (lf 16040960233)) (node (node (lf 7969714099905612644488) (lf 1638507) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472861) (lf 16846135515) (lf 1720444884026638398))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 118211393151111) (lf 123710025212065)) (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 7449731143) (lf 16712016101)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 12819259559) (lf 1540282755446358086) (lf 811059)) (node (node (lf 119859250954395) (lf 126458199326806) (lf 119859250954395) (lf 119859250954395)) (lf 8523341883) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (lf 10920940888539839889416) (lf 119311039013001) (lf 1876069)) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (lf 35737416622097) (lf 1513254010252525584) (lf 1958123)) (node (node (lf 7822230220957885309060) (lf 117660629778496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16845873339) (lf 119311441764505) (lf 8523849851)) (node (node (lf 8117288054694580748428) (lf 139653278580836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 175926223028272) (lf 123709890928845) (lf 3522835))) (node (node (node (lf 22541666164741) (lf 3391835) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 1695939) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 1728595) (lf 139104127393965)) (node (node (lf 963853893275631750) (lf 15033983072) (lf 963853893275631750) (lf 963853893275631750)) (lf 33538661785629) (lf 136903761928345) (lf 1711436586065690684)) (node (lf 123708011454621) (lf 1630403) (lf 6510338139) (lf 3522845)))) (node (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 7379382255801213173892) (lf 3539303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 14832738501) (lf 57731273498665)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 15906709713)) (node (node (lf 972865490711117960) (lf 17047289982) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100905906333) (lf 14967070875) (lf 140204511707358))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (lf 15503532199) (lf 8486430125394151096454) (lf 123709890961569)) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 14966989007) (lf 136904835899561)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 12752142486) (lf 12617996332616565440534) (lf 2056403)) (node (node (lf 51131384569877) (lf 138552827412566) (lf 51131384569877) (lf 51131384569877)) (lf 12953575599) (lf 51132995575837) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (lf 92919941079177) (lf 8560226109437932765320) (lf 13134568226422340206660)) (node (node (lf 97317584773257) (lf 123154966773776) (lf 97317584773257) (lf 97317584773257)) (lf 35737416572945) (lf 14027448465) (lf 68726792429645)) (node (node (lf 1677910023) (lf 12885778496) (lf 1677910023) (lf 1677910023)) (lf 1548349) (lf 136903762043081) (lf 8523833403)) (node (node (lf 6375563287) (lf 139653412798566) (lf 6375563287) (lf 6375563287)) (lf 106115691323553) (lf 123709890863261) (lf 3408153))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 1925339) (lf 61029808365639)) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (lf 12953460881) (lf 6107619411) (lf 69826438291503)) (node (node (lf 153933305790484) (lf 15436636262) (lf 153933305790484) (lf 153933305790484)) (lf 95509714816837451367415836) (lf 9150562459341049888920) (lf 139105067180253)) (node (lf 123708011454609) (lf 55531042086981) (lf 69825498701903) (lf 3375401)))) (node (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 12027736546106338197510) (lf 1843297)) (node (node (lf 15944059559941) (lf 3309933) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 15906480269) (lf 128108608659657)) (node (node (lf 46732801122309) (lf 98967321215016) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 121510599237781) (lf 1071986469257216176)) (node (node (lf 6107144219) (lf 126458065109076) (lf 6107144219) (lf 6107144219)) (lf 9298010295745849426076) (lf 68725987057755) (lf 1148555359906676926))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (lf 1035923583082487942) (lf 110514274869385) (lf 1013431976714764448)) (node (node (lf 1140973575) (lf 3441021) (lf 1140973575) (lf 1140973575)) (lf 16040452263) (lf 13893165199) (lf 15638012073)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 999917878962176198) (lf 1728691)) (node (node (lf 88521223397525) (lf 15033262176) (lf 88521223397525) (lf 88521223397525)) (lf 17114325167) (lf 105181121531399715726917660) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 647245) (lf 13134568226422339960868)) (node (node (lf 7674638256168252850312) (lf 139647641436176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 15101206733) (lf 16980484325)) (node (node (lf 5838659591) (lf 139650862661696) (lf 5838659591) (lf 5838659591)) (lf 68723570860085) (lf 136904298930389) (lf 17114816731)) (node (node (lf 1288081174635429910) (lf 16913465468) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 869299194305052832) (lf 139103053717661) (lf 3522841))) (node (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 14295916691) (lf 16040911055)) (node (node (lf 88520954929301) (lf 16913031292) (lf 88520954929301) (lf 88520954929301)) (lf 103916399665309) (lf 6241869907) (lf 139104999932092)) (node (lf 417827) (lf 117111747322053) (lf 6376087639) (lf 3522857))))) (node (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 125907571875973) (lf 8523604047)) (node (node (lf 92919001325701) (lf 3424613) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 5167947789) (lf 131407143297191)) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (lf 1532083) (lf 1744981) (lf 140203773452495)) (node (node (lf 88520954912905) (lf 15034024032) (lf 88520954912905) (lf 88520954912905)) (lf 139101174472885) (lf 104576584825608357357961242) (lf 1720444884832075838))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 118210990497927) (lf 193520556818512)) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 7449747535) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 990909030104334484) (lf 1007699)) (node (node (lf 120409073868947) (lf 139652204838996) (lf 120409073868947) (lf 120409073868947)) (lf 4362592303) (lf 53332555767885) (lf 3252619))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (lf 57727649128457) (lf 128107668906181) (lf 6913040483)) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 53331750412305) (lf 876643)) (node (node (lf 7822122132367603810436) (lf 13087801408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819341499) (lf 123709622509781) (lf 16712007896)) (node (node (lf 103914654638221) (lf 15772450916) (lf 103914654638221) (lf 103914654638221)) (lf 1441187619047702576) (lf 139103053766869) (lf 3211535))) (node (node (node (lf 22541666164743) (lf 3490135) (lf 22541666164743) (lf 22541666164743)) (lf 385069) (lf 1679555) (lf 1062977070778040516)) (node (node (lf 5570224147) (lf 10201096216) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 14027399313) (lf 15906480301)) (node (node (lf 14429659287) (lf 14362001475) (lf 14429659287) (lf 14429659287)) (lf 35738221912093) (lf 136904298930377) (lf 68727732019293)) (node (lf 123705863938201) (lf 680003) (lf 1826911) (lf 3391773)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 7822338331541218279556) (lf 140202833862871)) (node (node (lf 110512261177481) (lf 3359079) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834789) (lf 1531274456545771540) (lf 16040960209)) (node (node (lf 972865490711134356) (lf 1925320) (lf 972865490711134356) (lf 972865490711134356)) (lf 103915996946589) (lf 14832853147) (lf 14093884496544365527102))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (lf 11745435815) (lf 127007486173319) (lf 123710025179345)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 7449468943) (lf 7449862223) (lf 15638241481)) (node (node (lf 117110136283283) (lf 11275165736) (lf 117110136283283) (lf 117110136283283)) (lf 12819259543) (lf 1540282755446358038) (lf 679987)) (node (node (lf 119859250946194) (lf 14362173526) (lf 119859250946194) (lf 119859250946194)) (lf 8523341871) (lf 53332555702301) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3293521) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929608) (lf 128107668906121) (lf 59930430971973)) (node (node (lf 44533509398541) (lf 85771570872336) (lf 44533509398541) (lf 44533509398541)) (lf 35737416605737) (lf 123709085573321) (lf 1925347)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 123709622509769) (lf 8389615707)) (node (node (lf 8117414155484147122316) (lf 15435915366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926223011888) (lf 139103322218709) (lf 3178773))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 1794255) (lf 1062977070777794724)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 9150593986187843240136) (lf 1711436586065559612)) (node (lf 106113677861009) (lf 1728707) (lf 53332690001999) (lf 3359007)))) (node (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 1630279) (lf 1008928926708973774)) (node (node (lf 7379454313395251101828) (lf 3211625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 15906480325) (lf 197919140266024)) (node (node (lf 29139004465157) (lf 139648446742556) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136125476) (lf 121510599237843) (lf 15906513073)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 9224371956933029675162) (lf 140204511707326))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419399) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 918820095555379332) (lf 3375485) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 16040730831) (lf 128108474212521)) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (lf 11946737814) (lf 122610110882003) (lf 2056371)) (node (node (lf 10478164998020038606868) (lf 139652339056726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 17114341567) (lf 68725718556701) (lf 3522821))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 8560262138234951729288) (lf 13134568226422340206628)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 5838675991) (lf 15772155968) (lf 5838675991) (lf 5838675991)) (lf 35738222026805) (lf 119311441666201) (lf 17114833147)) (node (node (lf 6375858203) (lf 2031723) (lf 6375858203) (lf 6375858203)) (lf 106115557105825) (lf 139103322218653) (lf 3424537))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (lf 128655344124076) (lf 1053962173398220994) (lf 13208364209916567371846)) (node (node (lf 14161207443) (lf 10201423896) (lf 14161207443) (lf 14161207443)) (lf 7084346957107568115856) (lf 5839151123) (lf 69826438094895)) (node (node (lf 1261021641035644936) (lf 2031683) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187765) (lf 9150593986187843141784) (lf 139104127525053)) (node (lf 864779649611399312) (lf 55531042021381) (lf 6510338127) (lf 3408169)))) (node (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 118211393167559) (lf 1585320401457348688)) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 128108608659625)) (node (node (lf 83417800140907063963435012) (lf 105564391079976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136010772) (lf 121510330671253) (lf 130857723101360)) (node (node (lf 10404369013426366930962) (lf 14227955796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298023808193998979228) (lf 53332555816989) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 119311039013063) (lf 1013431976714698912)) (node (node (lf 3154255887) (lf 3506557) (lf 3154255887) (lf 3154255887)) (lf 12819226767) (lf 16040845519) (lf 136904835670185)) (node (node (lf 117108525670533) (lf 126455917625396) (lf 117108525670533) (lf 117108525670533)) (lf 4228358203) (lf 999917878962176150) (lf 137454121795762)) (node (node (lf 103914654638235) (lf 16644833376) (lf 103914654638235) (lf 103914654638235)) (lf 1144019871287689390) (lf 105181121517887267174711324) (lf 3178765))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957412) (lf 745549) (lf 130307497681061)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 123709085556881) (lf 15906676941)) (node (node (lf 10268893331) (lf 1638467) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 123709622493337) (lf 17114816699)) (node (node (lf 1288081174635429902) (lf 17047683198) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 106115624206496) (lf 139103053652125) (lf 3244315))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (lf 3288702989) (lf 7315529805) (lf 128108608643271)) (node (node (lf 15944596496403) (lf 139648178307096) (lf 15944596496403) (lf 15944596496403)) (lf 11289668610479358230546) (lf 14698602707) (lf 16040911023)) (node (node (lf 119307280507029) (lf 17046683715) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021045) (lf 6241869851) (lf 1139548160517701820)) (node (lf 1351717) (lf 125907840344261) (lf 8523604059) (lf 3162411))))) (node (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 110511187370117) (lf 3457381) (lf 110511187370117) (lf 110511187370117)) (lf 7315234829) (lf 7315628109) (lf 1071984270166999238)) (node (node (lf 46732801122323) (lf 13423050780) (lf 46732801122323) (lf 46732801122323)) (lf 1466515) (lf 51132995510293) (lf 140203773452463)) (node (node (lf 119307817394325) (lf 15302459492) (lf 119307817394325) (lf 119307817394325)) (lf 106115557073053) (lf 14967087323) (lf 1720444884831944766))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 127007083520135) (lf 193520556802128)) (node (node (lf 95117487743109) (lf 3359091) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 5436465167) (lf 136904835915945)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 990910679573102740) (lf 1007667)) (node (node (lf 102265051635858) (lf 123159664394326) (lf 102265051635858) (lf 102265051635858)) (lf 69823350956079) (lf 68725987057749) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (lf 10920688686960707141640) (lf 119310502109321) (lf 15504023779)) (node (node (lf 113261375783055) (lf 3441023) (lf 113261375783055) (lf 113261375783055)) (lf 35737416622121) (lf 53331750395921) (lf 1007723)) (node (node (lf 7822230220957885309074) (lf 13423345728) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685107379) (lf 119311441764553) (lf 16712007896)) (node (node (lf 121506840682637) (lf 16644866148) (lf 121506840682637) (lf 121506840682637)) (lf 175926223028284) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 13745036271621) (lf 3539287) (lf 13745036271621) (lf 13745036271621)) (lf 876591) (lf 1794253) (lf 1062977070778040484)) (node (node (lf 82814444134824463330082835) (lf 13087473688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 15101206673) (lf 139104127590605)) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (lf 68723839311917) (lf 123709622395033) (lf 68726792364093)) (node (lf 106113677893777) (lf 811075) (lf 53332690034775) (lf 3440925)))) (node (node (node (node (lf 106662426886276) (lf 3227955) (lf 106662426886276) (lf 106662426886276)) (lf 95119098552453) (lf 8412634141899923931268) (lf 140202833862863)) (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 15906513101) (lf 1071983720075411622)) (node (node (lf 29138736029701) (lf 126454307012636) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834773) (lf 1531270608053633044) (lf 16040960177)) (node (node (lf 972861642219094152) (lf 2031816) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905971885) (lf 14967070931) (lf 140204578693311))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 127008023044231) (lf 123710025179297)) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 7449731087) (lf 15638241449)) (node (node (lf 86321931657349) (lf 16644374568) (lf 86321931657349) (lf 86321931657349)) (lf 12819161239) (lf 1540278906820018198) (lf 1666398938913718322)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 12953575611) (lf 68725987057693) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 57731139018789)) (node (node (lf 44533509398537) (lf 13422952464) (lf 44533509398537) (lf 44533509398537)) (lf 26941055115281) (lf 14027448521) (lf 2056427)) (node (node (lf 1677910035) (lf 125357211287616) (lf 1677910035) (lf 1677910035)) (lf 16845889723) (lf 136904298930391) (lf 8389615675)) (node (node (lf 8117414157133615890572) (lf 16644882534) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691421873) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532077) (lf 1925327) (lf 1892455)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 12953460905) (lf 6107603027) (lf 1957999)) (node (node (lf 1261021641035644936) (lf 15302418532) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570810909) (lf 8265118743802991411352) (lf 14020088513050138345532)) (node (lf 123705863905425) (lf 1859779) (lf 69825498701911) (lf 3408159)))) (node (node (node (node (lf 2483101701) (lf 3424565) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 56630687948871) (lf 1144037465621479630)) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 15906611405) (lf 15638257893)) (node (node (lf 46731190509573) (lf 1638435) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136125460) (lf 119311307530389) (lf 130857723298000)) (node (node (lf 1946378259) (lf 123159530176596) (lf 1946378259) (lf 1946378259)) (lf 9298023808194401697948) (lf 1810525) (lf 140204511576254))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (lf 15503581351) (lf 114912455614661) (lf 1013431976714764496)) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 14966972615) (lf 16712016073)) (node (node (lf 117108257235077) (lf 13423247412) (lf 117108257235077) (lf 117108257235077)) (lf 12752044182) (lf 122610110881943) (lf 1859795)) (node (node (lf 10478164998020038606860) (lf 125359358771296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 140200686117039) (lf 68725718491165) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (lf 97318121808009) (lf 8560262142083443769480) (lf 13134550210374361710628)) (node (node (lf 7674638247921714299016) (lf 9664552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215908654132681342992) (lf 14027432137) (lf 13429720636300764741676)) (node (node (lf 47830433718279) (lf 16644571200) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026781) (lf 136903762043033) (lf 16980599003)) (node (node (lf 6375858199) (lf 2031851) (lf 6375858199) (lf 6375858199)) (lf 106115624304816) (lf 139103053717709) (lf 3473689))) (node (node (node (lf 110510650499207) (lf 3408225) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 12013756563) (lf 15771828248) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 14430150867) (lf 13503516619794991923246)) (node (node (lf 153933305790472) (lf 2031811) (lf 153933305790472) (lf 153933305790472)) (lf 106115557187741) (lf 1794139) (lf 139105000063196)) (node (lf 1008894837687255184) (lf 11953868503918561476612) (lf 8523620447) (lf 3424553)))) (node (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 127007486189767) (lf 1585320401457348688)) (node (node (lf 42333143965709) (lf 3211631) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 1695823) (lf 16712016103)) (node (node (lf 83418980732527781374738436) (lf 11274838056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996881045) (lf 990910679573217476) (lf 130857454665904)) (node (node (lf 102814874558611) (lf 15772319828) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 68725718605909) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 114912455614601) (lf 1013431976446263456)) (node (node (lf 5301739535) (lf 3539325) (lf 5301739535) (lf 5301739535)) (lf 16040583343) (lf 14966972559) (lf 9150634525732254580904)) (node (node (lf 117110136348821) (lf 16644472884) (lf 117110136348821) (lf 117110136348821)) (lf 4094124059) (lf 972895731106496662) (lf 16712007896)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 1581121) (lf 123709890978005) (lf 3244301))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 745551) (lf 130307766132933)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 14027432081) (lf 15906676909)) (node (node (lf 118207768879251) (lf 1638595) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977645) (lf 136903762026697) (lf 16846119099)) (node (node (lf 1288081174635397134) (lf 139654889193596) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 106115489988768) (lf 8265136760400524181660) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 5436448781) (lf 131407277777063)) (node (node (lf 29138736029715) (lf 92369446043676) (lf 29138736029715) (lf 29138736029715)) (lf 1482931) (lf 14430134419) (lf 17114718415)) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021021) (lf 8255168603) (lf 139104060407996)) (node (lf 29140078370853) (lf 112713432342661) (lf 69825364418639) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x278620b85ed0a55 0xd843be85db1221 0x22bc43c49e386a6 0xbfc19949e58faa) (w 0x4ec109832893cf 0x27ae3a5878693d3 0x14224f6c4ed0a59 0x9d24f7c7690e4a)) (q (w 0x1e1a1d8c3b1076e 0x22e444149f18e4a 0x1ee442e853093e7 0x17c44fac1770fa2) (w 0x27e62f8853093ef 0x14ea4fdc113062d 0x230c42e49fd8c26 0x280645c88b693ff))) (q (q (w 0x18843b48a0390ee 0x281e36985ab140b 0x1e4a504c7390d11 0xc42074a0b8e66) (w 0x1ddc28f85210db6 0x69a506c4f90eae 0x6b2075c1bb01d6 0x6ee0e581cf0692)) (q (w 0x14b4507c9ff0fa1 0x284e396852c9423 0x1ddc50ac7330a41 0x28663aa8776942f) (w 0x230250dc4ed0a19 0x1e1c45a8a1d9186 0x287e3a586030eda 0x2886305841d0a81)))) (q (q (q (w 0x148a511c10d02dd 0x1ccc512c1410806 0xd840858316944f 0x5544fc4a298e5a) (w 0x28ae322867493f3 0x24fc49b855f1271 0x251c2af8948945b 0x15ac4c04a2f92ae)) (q (w 0x15844d04a318ac6 0x23aa519ca31131e 0x28cc47c88e90abe 0x15ac2b48984946b) (w 0x26f42b3898e946f 0x15944774a37946e 0x28e651b88f911d2 0x1dea3f2c8b90fc9))) (q (q (w 0x4e42904a3b8eaa 0x21744618850947b 0x13b4295850b147f 0x205c45787e69483) (w 0x2092189c3130372 0x22cc41f4a439172 0x29161c28a3a907f 0x2304523c8c310e9)) (q (w 0x1cba525c6251493 0x265a453c7b9114e 0x2602526c9850ac2 0x293652685670aba) (w 0x218a527c8af102d 0x1d1a528c891114a 0x22e44294a538d7a 0x142c52bc87714ab))))) (q (q (q (q (w 0x1992285c4ed0c3e 0x199252cc4010db6 0x291c42e4a5b8d6a 0x21ee43e887a948f) (w 0x290c40a4a5d9056 0x298643b862294bf 0x2152531c4230a7d 0x299e3f38a65915e)) (q (w 0x1e0a534c1b90a22 0x22f43b64a6b8e4a 0x29be1fd851e94db 0x1502538c7550ef1) (w 0x230c4114a73884a 0x209c527831c94eb 0x1adc3a34a778786 0x29ee106827494f3))) (q (q (w 0x29f648081391211 0x24fa53fc2e304e9 0x149a540c9370ad6 0xbbc1ef4a8387f6) (w 0x2a1e2708640950b 0x2a2649281391235 0x2a2e49f81391341 0x1de2546c6db0efd)) (q (w 0x1ecc3f44a8f8e6a 0x201443988448fd3 0x9d2548c26b08c2 0x2a563658a938e02) (w 0xcd254bc743131d 0xc0c1914a998462 0xf5a54ec12d1537 0x10940074a9f85de)))) (q (q (q (w 0x2a8e10683289543 0x201a552c3850ef5 0x1482403c26b0f5a 0xed41994aa789ee) (w 0x2aae11883369553 0x1dea556c72b0cad 0x1d6413a4aaf8722 0x4c409989389563)) (q (w 0x176c2904a7d94fa 0x2ad617f83229567 0x2ade22a848b08ad 0x205255cc28b04e9) (w 0x25dc0074abb9172 0x2af6370877e92ef 0x21f440d4abf8bba 0x2b0e18c8ac190b2))) (q (q (w 0x15ac4d84ac58a1e 0x155c4c14ac78aaa 0x215a563cac7131e 0x143c564c887114a) (w 0x4ac2934acb8cae 0xc8a566c3fb0bb2 0x8b419b4acf8722 0x2b4e1dc827495a3)) (q (w 0xf2c460ca751181 0x2b5e52f83cc95ab 0x2a8256cc87d10b1 0xbbc1314aa187d6) (w 0x2b76368877e95b7 0x223256fc60714e5 0x1d443c34ae19186 0x2b9636d871695c7)))))) (q (q (q (q (q (w 0x1652573c73b0669 0x174431b4ae98eae 0x2bb6396850e95d7 0x2aba402c80504d5) (w 0x12e43844aef8baa 0x161c249847495e3 0x2bce31f8641096e 0x2bd628081a10b29)) (q (w 0x2bde171820d04c5 0x1c8257cc2ef07b9 0x14b257dc6e305ce 0x4c40c94afd93e2) (w 0x16bc0dc4aff83c6 0x98c14a87189603 0xbfc5674b038d76 0x5840ae800e959f))) (q (q (w 0x1aec1778260960b 0x2c164bf8b04960f 0x2c260f1838b07bd 0x22ea585ca4f1175) (w 0x2c2c3b64b0d915e 0x1db2588c31d161f 0x17645414b138b5e 0x2c5e16283cc962b)) (q (w 0x1c6a58cc08b0321 0x290c45b4b1b8da2 0x64a58ec3c71487 0x10043344b1f825e) (w 0x2c8e3af873c9643 0xfec592c4d708b1 0x2ca62af8744964f 0x14aa595c72d062d)))) (q (q (q (w 0x20fc44f4b2d8be2 0xe9c41fc6f708c2 0x21864578860913f 0xea41e54b2f918e) (w 0x2cce3aa87929663 0x200459ac8ad0f45 0xe3c13a4b378002 0x1fde45787f69673)) (q (w 0x27aa59cc37d1671 0x2cd44204b3b8752 0x1db259ac4610002 0x1db259ec7af116e) (w 0x29ec1924b3f9406 0x2d06456884094f7 0xc925a1c7230ca9 0x17bc2954b4585fe))) (q (q (w 0xdfc1c98274968f 0x2d2e10286569693 0x18945a6ca490f0d 0x1eaa5a7c3a90bee) (w 0xc0c07c47ab8f5a 0x2d463ad873c8f5b 0x220c28487290ca5 0x1cf2441c7af10a6)) (q (w 0x21f44324b53860a 0x2a6e0948a9a90cb 0x9d25aac2050491 0x4ec5674b57860a) (w 0x1ee443a862096b3 0x2d6e29587b990ba 0x2cea5aec5a709da 0x4642864b3b8bca))))) (q (q (q (q (w 0x1a043a04b5f8b52 0x2d8e3a5876c96c3 0xf625b2ca030c4d 0x29741e34b67875e) (w 0x295c3104b698c42 0x2db636e866496d7 0xf1a5b7cb1d0ed9 0x11d25b8c31714be)) (q (w 0x1c7c38c84b10dca 0x2cfc3104b7387d6 0x1c7c1478716967f 0x2dde2a4873e96eb) (w 0x2de638b8b750dd9 0x1daa5bdc75d04e9 0xd8c1e68b7d9486 0x27de0aa89f696ff))) (q (q (w 0x24023edc7b70fb5 0x299445d4b81821a 0x2e16392850c9707 0x22ec42c8b878eda) (w 0x205c40d87b10f66 0x1e943d180008f67 0x1ec442a850c8f47 0x1db418b88bb0e5a)) (q (w 0x1f4c0bc47a58f66 0x143451f8b468f63 0xabc1eb481789da 0x1cb42864855856e) (w 0x1c7c24786ec90b3 0x17dc3104b898e32 0x2e3603681769717 0x1e92591c4fd1645)))) (q (q (q (w 0xcca5c7c11306c6 0x144a5c8c23716ae 0xbfc1904b9381f6 0x2e5e1a7873c972b) (w 0x20723fdc7b70ff5 0xfd44c347b78f6e 0x2cde59b826a903b 0x2e525ccc6d10ed1)) (q (w 0x1ecc18b4b9b8432 0x44c5cfc727173b 0x246c5c7cb8f06c6 0x20041354ba1923a) (w 0x2e8e5c1850c9003 0x11825d2c7230ca5 0xdd413a48419082 0xe341bd8274974f))) (q (q (w 0x25564aa89031753 0x1b3c39a834b14f5 0x2eae392876c94f7 0x1ebc42988b70a12) (w 0x2ebe02f8178975b 0x1f4a5d8c6db0ccd 0x241a5d9c8151172 0xbc1914bb5821a)) (q (w 0x2ee61488322976f 0x2e025ddc1130631 0x2ac14e4b818226 0x2efe05281ce977b) (w 0x2f063d788530a25 0x189a5e1c8270795 0x1ba43334bc593ca 0x2f263938786978f))))))) (q (q (q (q (q (q (w 0x143c5e5ca550fa5 0x1e7c3ce8000979b 0x1e7e45287f88f3b 0x5540b947f98fae) (w 0x2f46507852e979f 0x2d725e9c5a90c41 0x1b3c5bd4b5d8bde 0x2f565e5817296f7)) (q (w 0x2f2c2864bd78a1a 0x1f5645787d49797 0xc141a848af904e 0x17bc3dc8b4697b3) (w 0x2f6e2768bd68f73 0x1e525eec1fd048d 0x13b45a34bdf8eaa 0x5e45d9831897c3))) (q (q (w 0x217653a885c97c7 0x2d4253ac40b0cd1 0x43c0bc4b518a02 0x2f9e393876c97cb) (w 0x205445b8be9862e 0x20941e347af8f5e 0x14c45238624902b 0x2fae2058526916f)) (q (w 0x2fb627d83070e79 0x2fbe45e881b17d1 0x205a5f8c5630e89 0x1d125f9c1190b52) (w 0x15ac3a24bf58aae 0x2fe646187f297ef 0x2e761b781191739 0x14f25fdc36f167d)))) (q (q (q (w 0x23c0c94bfd89ee 0x300616983cc97ff 0xe625d3c381174d 0x9bc1ce4c038522) (w 0xfc42934397872e 0x30163fd8248873b 0xf32603c4f70a45 0x16d45ce4c0986d2)) (q (w 0x180c1d48786973b 0xc6439586549817 0x1c7c2478718981b 0xae615c80c8981f) (w 0x304633a87230f19 0x304e08685b51435 0xec260ac6ab0e81 0xe143bc83d90dd2))) (q (q (w 0x153c3a14c178eaa 0x1cd414583209833 0x5c260dc28f0ef2 0xb7c1ee4c1d941e) (w 0x30862da850c983f 0x2a42611c4e308a1 0x1d0a612c1990336 0x1a7c3a04c278ab6)) (q (w 0x9b413783bc9853 0x14001816a9857 0x22165868884985b 0x182c29d4b0d8ed6) (w 0x2ede5db8b94985f 0x181c29d4c3185fe 0x13fc29f4c3389fa 0x25da61bc167186b))))) (q (q (q (q (w 0x30ee02b8c3982ce 0x30f61da860d0f2d 0x30fe2a1862f0a7d 0x1432620c60313b9) (w 0x233a51fc9ed147e 0xe1c13a4c4380da 0xbac13a437786ee 0x311e17583de988b)) (q (w 0x1d125e5cbcb02e1 0x312e2b28c498d62 0x16d45d1cba30ed9 0xc041108320989b) (w 0x22e44474c4f84de 0x16402d833498a3 0x3a4017897698a7 0x315617f8323172a))) (q (q (w 0x315e37886f31521 0x29e262cc4e108b1 0x1a7c3a34c5b8aca 0x317e323868898bb) (w 0x2b9c19982b70475 0xa41924c618e76 0xdda631c1350326 0x31961ee83df0766)) (q (w 0xb7c13a837716cd 0x2e9a5b3cc6505d6 0xe046234c6785be 0x31a626a8640988f) (w 0x66c2c24c6b8ba2 0x31be5c1876e98db 0x8043b788850ca9 0x1adc4c648858daa)))) (q (q (q (w 0x2b26564865298e3 0x282639c19b0369 0x230c3f14c758036 0x66c63681b510d2) (w 0x229444847e389e6 0x214e62888529123 0x2212628c4d10c7d 0x182c31f488586e2)) (q (w 0x170c31d4c6d89a2 0x2fe44464c778c0e 0x2fe635b8980911b 0x2cda63cc087163d) (w 0x6640cb80bb017a 0x1a3a63dc1db03be 0xcc263ec6ef082a 0x19fe1da87950cfe))) (q (q (w 0x632443c8a5110d 0x300a63fc191004e 0x300e1928323068a 0xc8a640c2af07b9) (w 0xecc6224c838e6a 0x31161ec83df075e 0x9d2642c2370661 0xfc42284c87875e)) (q (w 0x322e1da83309913 0xca2646c6330a79 0x1de2647c0270052 0xac455c4c918db6) (w 0x324e028868a9573 0xc8c19483011571 0x4e42914c9587be 0x32661d88c1e992f)))))) (q (q (q (q (q (w 0xf7264dc6f90f25 0x13dc64b4c9d856a 0x1ab4270871e993f 0x1eae3d580009943) (w 0x6d40dc809d1849 0x328e3068540984b 0x32061d98c810661 0x2e9a652c2390669)) (q (w 0x329e1ef83dd0766 0x287a654c3450779 0xeec5694a1f8752 0x32ae139839895a7) (w 0xcc2656c21d0649 0xeec3ca8caf8576 0xadc19a4cb18eaa 0x9d4659c2ff13ce))) (q (q (w 0x191433b4cb58eb2 0x279c6598ca8996f 0x2ee65dc83249973 0x263a65dc60d0a79) (w 0x16d450f4c899912 0x20bc4164a1f86d2 0x32f656989e6905b 0x14b265fc4e701b9)) (q (w 0x2cbe3018c0b165e 0x32e41914cc18e96 0xed44f34cc385fe 0xbfc6588b38998b) (w 0x33265bd8794998f 0x148c665c4010441 0x1a8422b4ccd864a 0x15c1984ccf89c2)))) (q (q (q (w 0x334e2e6852099a3 0xde413a83b3183d 0xde413a4c1f8712 0x4646104cd58712) (w 0x9b4139839a99af 0x335415a8bde8737 0x336e39a879499b3 0x28fa66ec6470d0d)) (q (w 0xac2914a3f89da 0x1fc641787f099bf 0x333a670c74b0f09 0x1d2c6054ccf884e) (w 0x1e5c3808b7a99c7 0xda44834ce58f32 0x2d044194ce79322 0x2b525a0c3f908c2))) (q (q (w 0x3112674cce30752 0x19aa633cca718ce 0x329e3bb866b8e62 0x325439a86c90ef1) (w 0x32561c283d90646 0x882675c60313d5 0xae2676c02d0526 0x1b3c3b042b980aa)) (q (w 0x1c2636587088ec3 0x10ca21ac3eb0869 0xfbc324443387d6 0x10c61f584308c93) (w 0x104a281c3ed0a05 0xfa4206441387d2 0x103e1f4840e881b 0x2882208c3e90821))))) (q (q (q (q (w 0x1b243764a218a9a 0x2bc63658af08ddb 0x1b6264fc54b193d 0x1b0436b46d98d82) (w 0x7ee0fd82fc8daf 0x106a17ec3e107f1 0xf841fb43f987c6 0x106e36186f687ef)) (q (w 0x306a37bc5530e89 0xb9c5814c1b871e 0x2bce1f48af29607 0x2832138c27116e5) (w 0x16bc5fd4a0d88e2 0x1f8e2fd87e296e7 0x25fdc6c318ad 0x1e8400047a98f52))) (q (q (w 0x63d380008f43 0x39a011c7b50045 0x1ff413540e78f96 0x1ed63ff826a8f4f) (w 0xa22135c80304d5 0x203c0fd42899012 0x7ee40881fa8f97 0x11823fec83d08c1)) (q (w 0x211423047ff9086 0x118642384609007 0x1612404c8690b09 0x22a4397458590d6) (w 0x1cbe455872e901f 0x20223f6c8c30fd9 0x22e414448099186 0x161645c85848513)))) (q (q (q (w 0x1f22407c8b9101d 0x21f43ec47c9914a 0x1fae41787ea8fb3 0x39a011c82f0045) (w 0x22c43d340e7905e 0x1ff645887fc8f4f 0x1ed23d0c8b30f41 0x22b441947b59166)) (q (w 0x20be45688389023 0x23e5c8ad0f95 0x228413540019142 0x1ffe45087fe84d7) (w 0x20d23e0c8730f81 0x21cc426483390e6 0x1ea643987a8906b 0x1f82401c8731005))) (q (q (w 0x20843e147e19042 0x11ae235800e8f87 0x3a1f6c3ed001d 0xfac00743e987d2) (w 0xfbe1f7800e87d7 0x3a232c465001d 0x2484007447188e2 0x20e64b7800e9043)) (q (w 0x3a41ec95f001d 0x2514007484392c6 0x211e4bd800e908b 0x3a426c97f001d) (w 0x25cc007486992ce 0x21ce473800e90d7 0x3a43ec96b001d 0x3423a400f920a)))))))) (q (q (q (q (q (q (q (w 0x1e0038474801b 0xcda005c00b08e9 0x119c50644759722 0xf3e1e78cd89143) (w 0xfb2452c2051819 0x1bfc454c00b000e 0x2112455c4fb1416 0x196a456c16102ba)) (q (w 0x2ab418a48b1840a 0x183c45448b3840a 0x13e436486e11156 0x17342908a1709f6) (w 0x22ae03d8cce9153 0x149c27d840307d9 0x244a45cc5cd0a42 0x2cda461c36106c6))) (q (q (w 0x80c473c2fb05f2 0x1162482c31d062e 0x1384490c6ad0802 0x2ee40148220928b) (w 0x27cc459495f864a 0x344bb48b39576 0x258e4eb80070016 0x1ab4270840508b1)) (q (w 0x5840ae83e892cf 0x5840ae897692d7 0x25ce119868a92df 0x25ee36e84db0e2d) (w 0x1d745dc83990645 0xc0c19243998e6a 0x2b4c199497f842a 0x49c09b8820941b)))) (q (q (q (w 0x138435d8456955b 0x9fc2418a909723 0x303632a86570d82 0xbfc62bc2130649) (w 0x2b9c11883ec999f 0x33be268863699b3 0x13ec1f44cf18c1e 0xfd404d8a6899e7)) (q (w 0xcc41dc8ab899eb 0x1a8c504826104be 0x1a2267bc2330df2 0x195267cc6f90466) (w 0x1dfa67dc819110e 0xedc1ee4cfd8bb6 0xf3e66a83cf19ff 0xf6416e82e9190d))) (q (q (w 0xecc1ee42e987be 0xba466a82dd190f 0xba61e783d885bb 0x313c180802f0641) (w 0x306c1588275079f 0x313e64a83df07b2 0x1da2680c83107ed 0x27cc50086550e46)) (q (w 0x13c42778b349a07 0xe7c0a689e69a0b 0x20b43ed83cb02e6 0xaa419e8a909a0f) (w 0xf341e584ef0402 0x209c286824f049a 0x1f5c3ea8a550f3e 0x3412684c1790fa6))))) (q (q (q (q (w 0x2bb418b4d0b80ca 0x2ac2686cabb14aa 0x2ac63bf877b051e 0x1d0a3d2cb9f0f49) (w 0x8ac59b4b9f8a92 0x1d543cb4d0f8452 0x313e1c28c4e9a23 0xc8c01782950441)) (q (w 0x1dfc3bd87350642 0xc041e783229a27 0x2b8e2f48ae2879f 0x5e268ac7330a7d) (w 0x17ac3104d178212 0x14340358d0a9a33 0x346e0b48c549a17 0x2b8c68eca490c41))) (q (q (w 0x188268fc5990bd2 0x348e2cc8d218bd2 0x3462692c59715b9 0x53c0b94d278b32) (w 0x27c42864d298202 0x21dc43a8a55143a 0x34b62cb8d2b8c42 0x12f4697c61112c5)) (q (w 0x1dea698cbdf1a22 0x342c6844d338eb2 0x207a684c5a9021a 0x1f3a135c37304d6) (w 0x167469043738002 0x207e21084508f9f 0x1482685c49312c5 0x34d62ed8d21827e)))) (q (q (q (w 0x29c469884970ef5 0x10744fe4d318eaa 0x34e62eb8a6e9a6f 0x1ea269dc1410a41) (w 0x2c4264d3d81fa 0x372426c9d9000e 0x1e1a052c0a50106 0x54c0bb4d3f8756)) (q (w 0x28743e84d4180ca 0x35162d386269a87 0x14826a3c6c70ed1 0x352e09f8d498a8e) (w 0xd743a7c74f0ed9 0x171c2ec89629a9b 0x13dc2a385211a6e 0x5a461c4d4f827e))) (q (q (w 0xa8c15387849873 0xf941f08508854f 0x1ff444b86d89aa3 0x1e9c4054d538d82) (w 0x1ff442442d785ae 0x9fc36c480b8996 0xfdc3d588369aab 0x14f26abc3e1003e)) (q (w 0x19526acc4f70a8e 0x1f2c40046c58d8a 0xe0467243418682 0x351a6adc3b507ae) (w 0x9ec3b84d478d82 0x1b4c1f988829abb 0x1d3e1ac874e9107 0x1b4c23c8ba50ed1)))))) (q (q (q (q (q (w 0x4861b98120974b 0x5e21b9c0470cf1 0x34126afc06b0222 0x3544286851307e6) (w 0x12b625686749ac3 0xe0c4894d638952 0xe1455a4d65870a 0xdce02283729acf)) (q (w 0x194a6b4c6f90e3d 0x6740ee4d6b8c8a 0x5dc0a787a09adb 0xe145ca47a19a82) (w 0x117c22e84ca9adf 0x1204243865a88bb 0x40407e85bc8cb7 0x21043ff87a310de))) (q (q (w 0x352627b8d489ae3 0x35ce19387350ef5 0x1b046aa88071139 0x1b1c36187829aeb) (w 0xe8c3a987869aef 0x35ee24386529af3 0x1a1a6bec19d03b5 0x1be43508d7f8846)) (q (w 0xf1c19f81dc9b03 0x35043d188010742 0x360e3688776867f 0x17cc31284a50f05) (w 0x1b1636086c49b0b 0x9ee36a827b0ed5 0xfa26a5c4f71a95 0xe841e34d878066)))) (q (q (q (w 0xa946b64d8986b2 0x1b545a1827a9adb 0x2d0e11b833884f7 0x39608080e50a19) (w 0x20e26c5c1d5036d 0x20e6003800d0016 0x93a6aec27f1ab9 0x298a6c6c20700d6)) (q (w 0xf2a6c7c4f70a8e 0x1f640b94d91874a 0x5e43fc824e9b27 0x365e37c868c9b2b) (w 0x6b26ccc7231b09 0x33b411081cd000a 0x366e1cf8786835b 0x212a0ebc1d70c41))) (q (q (w 0x358426581010f46 0x212e6a8806500da 0x14242bf86510ed1 0x1143d18d051082) (w 0x5dc127824d01ca 0x35446af8d471096 0x1f0c427457f8946 0x212e23f80a10996)) (q (w 0x367629184930bc1 0x29c26cfc6ff1665 0x368e1c78da18dc6 0xfaa6d2c3cf04e9) (w 0x11f44f74da7801a 0x34a459a49ef88f2 0x36a66af8d271a82 0x36ae401889b0dad))))) (q (q (q (q (w 0x115a20dc8a30835 0x34a459b48a38986 0x1f6c6c48d5f1a82 0x36b616682c7105a) (w 0x1d3c4f784a31521 0x22fc31386211a4e 0xb1c6d6885b10fe 0x2cda6d6c5a7059a)) (q (w 0x350469483a506ce 0xf2c1e68d891abe 0x21fc41687db166f 0x2ce26d7c5a70c42) (w 0xb344024db18e02 0x8dc3444db3858e 0x4fc55a4db58dfa 0xbac6724db78706))) (q (q (w 0x21a26adc3b51ab6 0x26bc00680070016 0x36e61d983d6935f 0x36ee4118a1d0f0d) (w 0x4fc2908547131d 0x16bc4d0891109ee 0x36f64d885970b4e 0x24646a78dad1341)) (q (w 0x263c6dfc97513aa 0x1d342fa8a909b83 0xda43b8876d0da6 0x28043a78dc11222) (w 0x275448c862710ee 0xb3416389dd12ea 0x1d3c5218d889b87 0x17ac6e3ca911b8b)))) (q (q (q (w 0x27746e089b09b93 0x1fac6c583c69b97 0x11fc3b888bf105a 0x24446e483690da6) (w 0xb346e184a31b96 0x25d44ea8919058e 0x2a426c5c9c71362 0x220c2f585f5074a)) (q (w 0x275448c8d4f1342 0x1d3c1e589b112ea 0x24441b388771402 0x21fc41683cd06d2) (w 0x3726313898f1b87 0xf2c1b383a51b8d 0x36a43ea8827079a 0x150c39b86869b53))) (q (q (w 0x371e35084230df2 0x275448c85eb1b51 0x370c6e484a312ea 0x263c4ee8d4f1342) (w 0x1f4c59b4da99362 0x26846d48883104a 0x25d44ea89191a9e 0x2cde4c789dd1362)) (q (w 0x151c6ac8a251871 0x2e942bf89a109ee 0x27cc50087d50fee 0xf34412882714aa) (w 0x263c59b891106d2 0x37242f289b11232 0x15fe4e38d8b13ba 0x1c6c59bc6a1131d))))))) (q (q (q (q (q (q (w 0x1e6c308896309be 0x13dc39e86490df2 0x36b454889a1093e 0x1d341cf86d10da6) (w 0x2cfc1e387710e92 0x277417f897513ae 0x2364162887f105a 0x28043a782c705a6)) (q (w 0x27544e3862110ee 0x24425d2c2cd1232 0x26c45d283691b82 0x26826c5c57f13ba) (w 0x275448c8d4f1b5e 0xda448889b112ea 0x188443f882d079a 0x27742bf8d8b131e))) (q (q (w 0x362e1a98b628aff 0x287459883c113d5 0x2cfc43f8875105a 0x36a63a585f70c42) (w 0x15fe4ab8dbd0afe 0x16bc4d08d4b1221 0x1e6a6a5c5970b4e 0x371c343832f0e62)) (q (w 0x36f621186f91b2e 0x36f46e0c5f713b9 0xda44884dbd8bca 0x27746a58ba51b7e) (w 0x26846a78910974b 0x2e941e68daf06d2 0x25d44ea891913ba 0x352c310887f105a)))) (q (q (q (w 0x1c8427288d8974b 0x1b4459882c505a6 0x28045d2874b0ed2 0x188443f8877105a) (w 0x273c34889571b7a 0x271c4c78d4b0d26 0x14f22bfc9b10afe 0x2ee46664ba59872)) (q (w 0x33365128303025a 0x353e21281690a7d 0x148c2c9841d1a15 0x4b407c8c370a42) (w 0x2e946a7897702ce 0x342e27b8a2505fe 0x258c26b83fb08a1 0x14ec29f8611009a))) (q (q (w 0x36f621284f71a6e 0x1d546d18ad30f2d 0x370e41683c69b7f 0x2b4c5ef8db11a61) (w 0x34c64ed89d71b46 0xd5c6d8cdbb078d 0x371e113824a9b77 0x2a426e4c3a91785)) (q (w 0x2ce46d24d799af2 0x1f5441383c69b4b 0xc9c0228bdc9b97 0x5e46af80fb1ae2) (w 0x1163ea87f702ee 0x342a3fbc8af02f1 0x1d4c3c448af8a8e 0xcfc1e384af04d6))))) (q (q (q (q (w 0x1f6c41683a91a52 0x21d450e887f0fe2 0x246418582cd058e 0x2cc45eec97513aa) (w 0x22bc4d0887f105a 0x1fc419f4d0b80d6 0x1d4c3c488cb105a 0x1ac69487a31002)) (q (w 0xea416682c700ca 0x35c650e878a8f13 0x24641d487890fa2 0x1e2a3c4c97513aa) (w 0x1e246e6c3cb1182 0x342c31284a5094e 0x22bc4d085a90752 0xb1c1668d788f13))) (q (q (w 0x21d44168a1d0796 0x1e24405862510fe 0x24642cc85a50752 0x22bc4d0897513aa) (w 0xea4695478980da 0xb34061833e9b9f 0x1e8c3e389d5058e 0x342c598891912ea)) (q (w 0x1fc46e78101021a 0x188443f882d0fb6 0x1ac032806d0f12 0x15fc69889dd0bee) (w 0x263c45789a112ae 0x1f6c6af47899362 0xcfa3e3c87f17ba 0x1f6c3f88d5f1a52)))) (q (q (q (w 0xea43c588cb105a 0x1f1c31284a5094e 0x275448c82c7059a 0x80412347c792ea) (w 0x53419c826b044e 0x5dc1cf83a3074e 0x1f6c3fd83cb079a 0x1d643be4bdd905a)) (q (w 0x373e1d48dcc9a17 0x2f7443f8625094a 0x246418585a90f8e 0x22bc4d082ff13aa) (w 0x4343e38bdc9ba3 0x188443f87db02f2 0x275448c830b1ba2 0x1f1e45789a105fe))) (q (q (w 0xb344058a4b1af1 0x37226e8c2d3058e 0x24441c88dd1008a 0x24642cc85a50b52) (w 0xbfc4ed897513aa 0xcfc3e280c2808b 0xb1c1668d410f42 0x3940868bdd05a6)) (q (w 0x29540bb81791abe 0x21dc41687db0fe2 0x1f1c022862110fe 0x17dc45789a10f12) (w 0x275448c830b05fe 0x34c44ee89c712ea 0x263c4ab89b10afe 0x30e1d88ce4808b)))))) (q (q (q (q (q (w 0xbac16f83b11991 0x26846db8910867f 0x371a2bfc5a70b5e 0x534194833503fa) (w 0x1fec0bc817701f6 0x2cfc43f83530fb6 0x15fe17f857f0c42 0x92c1138d1b0669)) (q (w 0x7f40bc87d70f3e 0xbfc6b38d6f01f6 0x37023c4c9db070a 0x1e8602285e51ab6) (w 0x135c228802712bd 0x14e461d896307fe 0x322c30886130a6e 0x277417f8d5b198a))) (q (q (w 0x263c02289b1047a 0xc401983288f8b 0x125437e8413174e 0x108c22987210e3e) (w 0x2f764eb86a10f8f 0xcd42a184250475 0x187a61dc2ff1966 0x2b8443c86750942)) (q (w 0x2a664c7d10faa 0x13f413a871d0dca 0x30ec1d787090476 0x5344f38cb3066a) (w 0x127c3788cc902e6 0x139417982ff0f02 0x30ec5b58d609877 0x79c48885a9021a)))) (q (q (q (w 0x2f744e7864518ce 0x275c4ea8919047a 0x17c4e388af1342 0x1394179806500d6) (w 0x273a5b5c06d11b2 0x2dac34886930f8e 0x1b446c82f309ca 0x22bc4e389d700be)) (q (w 0x1e243a5857e8f8f 0x150c27585088aff 0x5dc3b4814d0c9a 0x21dc3ed8a551402) (w 0x1d2c6a5862110fe 0x130c2cb861e8f13 0x1f54390877f10f2 0x8840bc82eb0dc6))) (q (q (w 0x359c6b780fb005e 0x108c3c489db070a 0x15fc3488693139e 0x8f445789a10f8e) (w 0x352c3104789938e 0x1a1c15d82748f8f 0x1b8c39887590d16 0x258a5b5c77f0ef6)) (q (w 0x1e244d84bdd8df6 0x1f143d0898f008a 0xd4c1cf83d68f13 0x30ee3a58b3f1a56) (w 0x51425f80090191 0x36e4676802f01ae 0x276c1c28d671ade 0x24442d4810d1876))))) (q (q (q (q (w 0x275c0b68c6703ce 0x236427282f31342 0x22bc11e805f00da 0x14241cf89f09993) (w 0x1da40a6864d13ce 0x29545008a1d02ee 0x21fc43b88750fb6 0x26843a58d4b0f8e)) (q (w 0x118c30b47c7915e 0x2dac2c381c30bbe 0x1f1c4ed83851ace 0x1a4c4e78c670846) (w 0x22bc664857f0d22 0x1e044e389d70c36 0x133c26b89628aff 0x1e842bf87888f8f))) (q (q (w 0x1f144d88045131e 0x15fe6d68dae808b 0x341c42d47898bee 0x245c19180fb1ac2) (w 0x1e864c382ff1316 0x2ea41c683bb19c9 0x29544418d088f8b 0xf343e28825120e)) (q (w 0x264c2fa87a106a6 0x169c6d687891b5e 0x262c48b806500d6 0x1e864c3895d131a) (w 0xa5407d8d2d0efd 0x2e5461883230442 0x1f540b947c585fe 0x241c0a68827021a)))) (q (q (q (w 0xd4c1c88cb9078e 0x264c2fb83a90f8a 0x8f43d089911b7e 0x2e7c4c0898d128e) (w 0x261c61489890d26 0x36946d18c2a8f43 0x1d0c29b89e71966 0x245c4a3857f1322)) (q (w 0x26042f2895d1316 0x8f44c687a1173e 0x148c249840e8f43 0x220e002812d0a42) (w 0x1de2457cb1d16c5 0x34744f54b1d8eb2 0x341e25186209993 0x8ea3d0c7a10089))) (q (q (w 0x279c198870102d2 0x5e2684c2ff0f32 0x2ee441380fb0faa 0x34241cf8ad30796) (w 0x1d044c8869f1b5a 0x262c48b823d1b7e 0x342617f895d131a 0x53441387d51445)) (q (w 0xe4465c83c7120e 0x1e244c887c506a6 0x34244c985f70752 0x25744c58917128e) (w 0x1e2611e8b9f1302 0x32cc3aa87590779 0x14dc324873d13ce 0x1d043a1869f0a6a))))))))) (q (q (q (q (q (q (q (q (w 0x1e242f2857f1322 0x257417f8b9f1302 0x251c48b898b131a 0x2e5461882208aff) (w 0x1fde3fb83ca8f13 0x9d459c86e30ef1 0x34a46af87a29447 0x1d2c59f4cb99a82)) (q (w 0x15fa68dc5f71a13 0x1cf22bfc0450f42 0x14dc32489e70f1e 0x1d043a1869f0a6a) (w 0x14d439e47a185fe 0x1e843a186cf0d9a 0x2c6c346cf85fe 0x16bc1b48b6e8f43))) (q (q (w 0x2df65be83c696df 0x17a62f985e91005 0x34762d4810d1a55 0x2132696ca550a1d) (w 0x21d2426c9d9001a 0x152429049d99ae2 0x29743104d3189ee 0x1fe63fc817694bb)) (q (w 0x279c113814d049a 0xcd26a0c2ff0662 0x51400481670476 0xe146b38db91862) (w 0x16a40868c3b1322 0x79c4c989070bee 0x5b417f8c671ab6 0x1d045fc898d0d3e)))) (q (q (q (w 0x8f462182f3173e 0x352e2d386209877 0x1f541c288791322 0x534162817707ae) (w 0x34aa43cc9e71a82 0x3ec4c88d418b4e 0xe7c1e88ab50f8a 0x1d04348823d10f2)) (q (w 0x319c6ad89930bee 0x1d045cf8bf9131a 0x21e626386268f8b 0x1142bf8c3b0f89) (w 0x30ee2d786208f8b 0x35c617582df04e9 0xec2367c6cf1325 0x1cd41924da59b46))) (q (q (w 0x1f1436780449b5b 0x36be0e181448d9f 0x2ad437180090efe 0x8ec2c887611862) (w 0x1cf41d78ba704ea 0x279c659833518ce 0x1a7c4c6864905fe 0x2e7c11e816d0e82)) (q (w 0x1e043a185370a6a 0x1142bf87c50d9e 0x5e44f286248a6b 0x4fc0a0800e8aff) (w 0x1d8617983de8d9f 0x1f1620e84251b4d 0x1da24c6c4f71449 0x290c1e64da78e92))))) (q (q (q (q (w 0x2adc20984549487 0x1b3e09686ce956f 0x19225e1c7d51785 0xac22746498d9a) (w 0x104c22746cd88ae 0x370609685229b7f 0x188452bca570a19 0x37262a98a789b8f)) (q (w 0x114229ac0450a6a 0x374604183ff09b2 0x374e21281690a81 0x29263108a490f05) (w 0x2de26eac74b0f05 0x1c043ca4dd78dfe 0x1b842eb8a189bb3 0x368c66387889bb7))) (q (q (w 0x4fc5d483229bbb 0x14d629a89829bbf 0x14d46f0c6b70e81 0x1adc5944045808a) (w 0x373e2fb8dce8a6b 0x36426f1c6b70add 0x12542074d918596 0x358e6b186249bcb)) (q (w 0x1b5c17e88331135 0x222456c85089137 0x341e68386269bcf 0x358c25284a10ce9) (w 0x37a616883cc9ac7 0x1dc26f5c22d0661 0x19144874ded8da2 0x37c6308853a9bdf)))) (q (q (q (w 0x37ce37c86a10d0d 0x144a67cc6a319f1 0x1a226fac3f50222 0x1daa5b0c68716c2) (w 0x3d42814df786c6 0x37ee2ab87429bf3 0x18fa6fec4c70c45 0x14c0644dff899a)) (q (w 0x12dc21a44bf897e 0x380e315877a9c03 0x149a702c5690e85 0x1b6c3bb4e078b9a) (w 0xba61da82e89c13 0x1e2a60fcc1f1889 0x1be419f4e0b9192 0x324e0278c929c1b))) (q (q (w 0xc6a707c6dd0e41 0x280c3114e118f6e 0xcd4027818e9407 0x3856392852c9c27) (w 0x385e3108a470a59 0x29c270cc1650a79 0x1c0466a83d70e1e 0x1d2c5b9470f97be)) (q (w 0xcda70ec5f71c37 0x2cf44624e1f846a 0x16bc1b789eb0e96 0x388e24281b89c43) (w 0x8ea712c6e30efd 0x389e02d82bb0d0a 0x38a60b28ae70a7d 0x10ca715c07b07d9)))))) (q (q (q (q (q (w 0x14fc716c53d096e 0x1aac3a34e2f89fe 0x311c1d883d89c63 0x38d62cb8e169c67) (w 0x38de01986610441 0x38e60c6804d0325 0x2cfc71dc7251c2d 0x332e2018cca9c7b)) (q (w 0x20c63ce883105f9 0x8825b2cb650ee1 0x149271fc3251772 0x8643334e4189f2) (w 0x1c2c3c94e438dbe 0x391e2f886249c8b 0x1992724c9ff0a59 0x32ba725c6990c8e))) (q (q (w 0x13dc29f4caf857e 0x50409688209c9b 0xbfc66889e69c9f 0x21d43928e4899a3) (w 0x1c3a5a7c625169e 0x336c6454da59b4a 0x8ea724c2370e0e 0x89c19b4e5180ae)) (q (w 0x3a402b88209ca7 0x188272ac3330662 0x294433a4b4d969a 0x323c06b46758a62) (w 0x147a15ec2bd0442 0x1ac45944a5189ee 0x1e5c6578b7a991f 0xf5a72bcad30f32)))) (q (q (q (w 0x100428f4e5985be 0xabc11d4e5b8ab2 0x397e2e6877e9cbb 0x27b2730c4e10e41) (w 0x7cc16e4e638bca 0x399609d8cac85bb 0x385a733c1691c99 0x166c2f38e6989e6)) (q (w 0xd9c6ae83cc9cd7 0x39b6270863e9abb 0x191c39e4e6f8a9a 0x364e6c9881a9ce3) (w 0xc42904e73862e 0x21458f4e758a3e 0x39de2d38d50963f 0xca419183031b0d))) (q (q (w 0x39ee08581729cf3 0x2f4a73ec56b14f1 0x2b0418b4bd38bde 0x3a062f88e169cff) (w 0x18da741c55d1479 0x149a742c4e10a9a 0x18f2743c13d0806 0x21c4b34e8989ce)) (q (w 0xda42da88ae92cf 0x3a3620f86869d17 0x1e62059c0b30375 0xc5a747c6ff0c1e) (w 0xa5410f4e918232 0x3a561c5877e9d27 0x63a74bc2ef1611 0xe2c3bd4e99811e))))) (q (q (q (q (w 0x3a7620085229d37 0x3a7e21184e10d99 0x36fa750c5db0ef9 0x15343708dbf8d9a) (w 0x1de2751ce6109c2 0xf845a54ea58712 0x30144454ea787ce 0x3aa63db888a980b)) (q (w 0x3aae29e84b70a7d 0xc5a756c5490a79 0x185a757c8a71026 0x334a758c53f096e) (w 0x124c2914eb38ab6 0x36742904eb58a42 0x3ade16983ca9b3b 0x3ae629d80590a79))) (q (q (w 0x3ae2215c42b0a81 0x1cfa75dc4f70a92 0x15c29f4ebd8a9e 0x3b0626d86409d7f) (w 0xf841f281130a1d 0x381c32f873e9d87 0x1b842074ec5942e 0x1a443a04ec78db6)) (q (w 0x3b2e2b58a529d93 0x34e2766c07904c1 0x2aca767c4f70a8e 0x13dc2a58ed18266) (w 0x3b5626784589da7 0x2afa76bc7330ef5 0x1ccc75c4ed986a6 0x13541fe84509db7)))) (q (q (q (w 0x39be3068e6e9dbb 0x3b7e09c84010a4d 0x49418184ff01f1 0x2b7c0054ee182be) (w 0x183431b4adf9442 0x3b9627d85209dc7 0x1c7258ec6db1639 0x58c2154ee78562)) (q (w 0x109476e8ade8857 0x3a7256fc07b02c6 0x181c5744edd89f6 0x3ba673f850e95d3) (w 0x147c775c7330eed 0x1a32776c48b091e 0x1ae43a34eef8846 0x3bce27e8eb89de3))) (q (q (w 0x19e277ac28b178d 0x13fc5314ef795c2 0x292e525878a9df3 0x34c277dc08f12bd) (w 0x2b406e4efd8266 0x2a32780c4df1dff 0x133c38f4f038722 0x1c8425a87189e0b)) (q (w 0x1ab4200844e9e0f 0x19b2784c41d099e 0x1c0c38c4f0b83fa 0x1ec25984509e1b) (w 0x62a787c1630a82 0x17c43104f1180f6 0x3c56219853a9e27 0x2a9a76fc5611dbd))))))) (q (q (q (q (q (q (w 0x2942553c1390a96 0xe7c19c4a518802 0x3c6627e853c9e2f 0x282a78dc7370cc9) (w 0x3a4c3324f1d8df2 0x3c7e39b8e938cd2 0x97a790c9ff1659 0x49c76e4f238466)) (q (w 0x3c9603d81909dbb 0x632709c1611c25 0x1b7c3364f2783ca 0x3cae3aa8e089e53) (w 0x2cb61f283e31659 0x1d0a796cc1512e9 0x165c6c14f2f8ac6 0x25e43aa8d510ca6))) (q (q (w 0xf8479789611cee 0x360e440885107ce 0x24d43a48311101d 0x1b440fe8b450eee) (w 0x195c2cb80fb12f2 0x35442878e770ca6 0xf841f28f2f12c2 0x25f45a3885f07ce)) (q (w 0xf8c42888811b06 0xf941f18f2107ca 0x2574765891e8623 0x25c2188c3110d26) (w 0x25b44ba83111852 0xed419b43119e5a 0x25946fd897487cf 0x38144b443118622)))) (q (q (q (w 0x147a188c9750622 0x173450c46538b9a 0x25e61198334926b 0x63a4bec1390649) (w 0x38a26a8c02b0062 0x185a6c1c04f00a2 0x15ac6244e7788ce 0x85409283249d97)) (q (w 0x159c04781909e43 0x3bee77d818e9e5b 0x3e26cfc60f1b3d 0x199a0d0c5010342) (w 0x8545a245018dbe 0x3cce1b183c69e63 0x104a79ac08308a1 0x3cde22786cd092a))) (q (q (w 0x375e23184d11bad 0x2c003800d1085 0x1aac5fa499f933e 0x85418083209e73) (w 0x29fe16c8a7e9e77 0x116425c80510869 0x14742094f3d889e 0x156c39f451d8062)) (q (w 0x169c3a58a049e7f 0x3d0e019821e9e83 0x1cc433386650522 0x3d1636d8a8d0eee) (w 0xc927a3c64712e5 0x29227a4c2ff027e 0x342a7a5c5a70e96 0x1eaa685c2751692))))) (q (q (q (q (w 0x2eb27a6c1070236 0x344394f4f8b4e 0x23de47b80070016 0x3d4627d812d0f59) (w 0x2ba62e084fd15d1 0x9d27a9cad317bd 0x1dec3bb8299068a 0xb4012825a9eab)) (q (w 0x239e4738316804b 0x2c4a6f8c4fd1be1 0x1502589c74b06de 0x3d1a7abc1650aa2) (w 0x172c5374f478d3a 0x3d662d38e1694df 0xda459f4f5b89da 0x4d46564f5d8b5e))) (q (q (w 0x372e6e581729ebf 0x245e3a086b7122d 0x1d027b0c3b31bd5 0xb4c3fb4f638d72) (w 0x59429f47f780da 0x315e0a08c569ecb 0x24627b3c1691531 0x151c4c64917922e)) (q (w 0x26363068f569233 0x2b42667c135199d 0x3c40b54f698766 0x3dae19883510462) (w 0x34aa62fc23718bd 0x3dbe2d48f6d8bee 0x3dc627381ef01b5 0x5e2535ca6b0a59)))) (q (q (q (w 0x360c0c84f7380da 0x3dde3708a709eeb 0x2f1a7bcc73b0649 0x151c74e4f7b8432) (w 0x1be45ef4f7d89ee 0x3e0624a840c9eff 0x3e0e3a585ef0f05 0x333250dc5a71435)) (q (w 0xdd479d4ccd89f6 0x311c64c8ba69e77 0xed457c4c479c66 0x1a2425c843095f3) (w 0x58403c81889933 0x3e1620085249c67 0x3c4a64ccc9912e5 0x1bfc7824f8790f6))) (q (q (w 0x3e262b2873e9e0b 0x2b72543c567150d 0x159c5ff4add86a6 0x624047856c97ff) (w 0x17543bd4f8b831a 0x3e3e28c8e4a9f1b 0xe727c8c7330a49 0x23c0c5439d81f6)) (q (w 0x3e5625986409f27 0x19027cbc47b0b79 0x2d1a7ccc4e10ab2 0x3e6e6c284a10e4a) (w 0x1e9258bcb171cc1 0x5940c64f9d8b4e 0x3be60af8ef89f3f 0x1c6439084b50e11)))))) (q (q (q (q (q (w 0x1036019840c896b 0x3e8637084db0e41 0x18fa7d1c55514c5 0x334a7d2c1ef09ce) (w 0x2afa7d3c4f70a8a 0x1c045ef4fa98716 0xc4618888e49f57 0x3ab228ec4930a39)) (q (w 0x3b0c18848e589ee 0x29462a38a509d5b 0x3be2761c5611db9 0x15644a24edd8aaa) (w 0x22ae2b388aa928b 0x259a776c48d1dd9 0x151c78449678ace 0x22862e288a09df3))) (q (q (w 0xe6245cc5591171 0x2471743998eaa 0x2b7e2aa8ade9c5f 0x36f26ebc46f1bad) (w 0x45c67a4dbd8a8e 0x9ee13c827a99eb 0x52a5a7c5ef169d 0x3c820a3c147000a)) (q (w 0x13ec441414b8606 0x39261dd8e489107 0x27ba784c6ab1e89 0xc455b49ef8b62) (w 0x1f44bb4f2188aa 0x3a461a4f45925e 0x3eb61068d6e986b 0x36be00180091b5d)))) (q (q (q (w 0x3ebe2cc85a508c1 0x34f25a5c6451695 0x3c0a084c9170212 0x343d04d3d8baa) (w 0xe446418aae8f43 0x23a2641c5db027e 0x82c18c4f039886 0x8ac032824a9f63)) (q (w 0x20c648b88308457 0x1b8c7d9c2ed0e41 0x3ede560831c9f6b 0x1de42cb83530a1a) (w 0x1bec5b04fb98eee 0x1d5c2e48aae9f77 0x324439886669f7b 0x3f06324873c9f7f))) (q (q (w 0x1dfa7e1c6b7128d 0x3f0c3a04fc5892a 0x3f1e27186409f87 0x3f2633384930819) (w 0x3f2e18c8ea90cad 0x18ec31e84e10ae5 0x283e50789ec8ae7 0x4d44564fcd82e6)) (q (w 0x1db45c18c209f9f 0xfb25c1c7270e5a 0x1cec014895f00f2 0x20e64e288389fa3) (w 0x1dfa7e9c7550e79 0x20e27eac6e3071e 0x33927ebc5c10ba2 0x2ccc38082991eaa))))) (q (q (q (q (w 0x1ddc37088390c12 0x27146cf8fd71476 0x156431b48398eaa 0x15447d249c589c2) (w 0x37c6ab4fd78c1a 0x3f6648b817902ee 0x19027edc1510a59 0x13842ac85cf03d6)) (q (w 0x2400181489fbb 0x54420b8b349fbf 0x2cd648b89ed0a56 0x150a21cc4390a41) (w 0x1f3408e4fe189fa 0x63208ec9170f3a 0x315a7f1c15f024a 0x126405b4c5785fe))) (q (q (w 0x96a28cc519006a 0x1b2c5d38a7f0576 0xfa42f085248d97 0x14927f2c46508e2) (w 0x17c44da4fe7881e 0x346c4ee49b58bee 0x276c4888c470b5e 0xe0c1c2835313ae)) (q (w 0x2e9a7f4c1810ac6 0xf5412d822f13ae 0x1cec7f280790312 0x4e40a58215064a) (w 0xe0c1c2856318ae 0x13a438e414b9fd2 0x2e9c234846f0d92 0x7b41ea825b045e)))) (q (q (q (w 0x3f9403c81890d96 0x4e4192873b0606 0xdd41c2856118ae 0x158c4eb44698706) (w 0x3f94117833688df 0x2e9c1c1838519b2 0x6241e88c5708de 0x3f9a237c1391fd2)) (q (w 0x3d440d584670b1a 0x4e423786c989f6 0xe0c1ba856118ae 0x3f92237c14b1fd2) (w 0x1b24365c1391fa2 0x52c234846f00f2 0xe141ba83831fd2 0x52e2b08c570272))) (q (q (w 0x2ad2234ca470a61 0x96a0a5c1390296 0x52c4de446f845e 0x5840c7414b8ac6) (w 0x1b260a5813900f2 0x315c1308ecd0d95 0x1b2e10a8383070a 0x291e1ea82570325)) (q (w 0x984365808f1105 0x4e40a58a47042a 0x9d415d8b888d97 0x29fc2378274948f) (w 0x36747f2847300f2 0xdd41c1873b0606 0xca41928381070a 0x11be0a58c570272)))))))) (q (q (q (q (q (q (q (w 0x291a66cc3ed1fc9 0x336427d8d9d08e6 0x85462b838506ea 0x2bfc12a8251041a) (w 0x11bc129818f00ae 0x4e455a814b0272 0x103c03c8b0684a3 0xc0c75a852307d2)) (q (w 0x315c09c83230e76 0x94423782150296 0x3364583888284ab 0xe0c36582590d92) (w 0x8541288255070a 0x4e462b814b08de 0x94614186d88297 0x194a12acf950c75))) (q (q (w 0x27cc45242598a8a 0x11ce1b3876c88df 0x1b26096897f1105 0x1b2e02680510a81) (w 0x3cd2441c4231865 0x17ec296497f8806 0x20ec1fc4a4782aa 0x27ee17c89fa9077)) (q (w 0x5da57fc7370a49 0x11ec3104c5782aa 0x245c63d4cd98c4a 0x309648b8c2498f7) (w 0x24125fdc91717f5 0x245c6874905922e 0x303648b8c0c9a1f 0x23cec9170f39)))) (q (q (q (w 0x245c6824001922e 0x1eae48b87aa9a0b 0x1ea23d1c9170f45 0x245c40247a9922e) (w 0x201e48b8806900b 0x1e9a400c9171001 0x245c3da47a7922e 0x358648b8d608f6b)) (q (w 0x2a426bcc9171af1 0x245c1a04a91922e 0x36ce48b8db28683 0x9aa16bc91705ad) (w 0x245c65c426b922e 0x48648b81209973 0x35d26abc9171aad 0x245c4734d75922e))) (q (q (w 0x245e48b8f4c91cf 0x1c82766c5870c29 0xea41e34f358986 0x23e42a589b09e9b) (w 0x15242b188ec9f2b 0x8c41304f959f2a 0x155c4754fd180f2 0x4bc4bb4fe5932a)) (q (w 0x2f245b84fe78246 0x11827f4c3a90bee 0x1ffc4374feb99b2 0x1eaa7f7cf971fdb) (w 0x40c0ed81dd0082 0x7727f8c1150362 0x674020c1db0082 0x3fc47cb8107122e))))) (q (q (q (q (w 0x11843fe87e110da 0x18843128cd9094a 0x21ec41187ed0d86 0x161c30b4f979056) (w 0xf1c4ba8f969fe3 0x1d4c57189eb0f16 0x3fa41d485f70f0e 0x3fd63d488049fe7)) (q (w 0xb4640582d11521 0x3f927fbc15b0a59 0x165c6984fe59f2a 0x3ab4310896512c2) (w 0x27fc52a887b165a 0x208c412882b1f2e 0x3fa407d8ff3078e 0x27ac57187870ea6))) (q (q (w 0x25962fb83a90f16 0x1a22596ca090669 0x1a7632382330d3a 0xa4c38d84c101ad) (w 0x370c4654f978dc6 0x1b624b2c3a912ca 0x19145a586550906 0x8b419a4dc3840a)) (q (w 0x3fa63be8d0b0e6a 0x1d6419a822d04e9 0xa2c38d4ff38e6a 0x1e743dd4ff9852a) (w 0x35b2038c0710f77 0x1ea43d188050fba 0x3fee2f78d2a9adb 0x3ff62f385991b8d)))) (q (q (q (w 0x25bc4bb80790321 0x135c38b4fff963e 0x1eac23050018dc2 0x37c02384a12007) (w 0x27b430e801f07e6 0x21ec28685090a56 0x231c4648a5510c2 0x18762f784ed118a)) (q (w 0x40162ee85c911ed 0x19da803c1e707b5 0x59c29e50098e56 0x1b6c390500b89fe) (w 0x3f162498fc4a01b 0x1de43bf87570bbd 0x40461028318a01f 0x9c809c48d08a1))) (q (q (w 0x40561fd8eb51cea 0x405e130802904b9 0x242280cc7350eed 0x190280dc1130216) (w 0xcca80ec1f10aa2 0x2ff280fc73b02ca 0x21b42dc4bfd82ca 0x86c33645b98ffa)) (q (w 0x40860aa8fcc90db 0x408e13682730729 0x472812c1530f45 0x179c420411d81be) (w 0x8b45ab50278bda 0x2fa25abc337141a 0x280455d85b50232 0x40a6569879a97d3)))))) (q (q (q (q (q (w 0x3a4205bc29b016d 0x15842934e9186c2 0x1142815c403026e 0x40b62018527004e) (w 0x14b2817c1410a49 0x27aa818c60302aa 0x1442185033936a 0x210441783f8a06b)) (q (w 0x20be0b2833487f3 0x64a7bac1631ee9 0x1d0281bc19101d2 0x17f45fd4c7198e2) (w 0x275a81cc78513d6 0x8ec19849d798e2 0x40ee0b2819098e3 0xcca81ec2050639))) (q (q (w 0x1952728c3311ca2 0xbfc6384c05980a 0x4dc0c94c7199a2 0x20ee3d5883aa07f) (w 0x106a820c6a10ae9 0x3d0c332441b900e 0x13d440750438cce 0x57c093818ea08b)) (q (w 0x41264168b30a08f 0x62c097812307d5 0x13dc12c504b83c2 0x173427b8e7484b3) (w 0x2b9e573853ca09b 0x1952827c1590f55 0x2a42140c281050a 0xd7c40350518556)))) (q (q (q (w 0x297c1e2505386aa 0xbe417d8d0e94bf 0x2e3e2d38b8ea0ab 0x200282bc3671521) (w 0x1eec03750598de6 0x1eee0aa89f480df 0x3afa82dc165066d 0x16c2194ebf80b6)) (q (w 0x2d544468cb6a0bb 0x417e1fa8b34911b 0xc72830c36312c9 0x13b4284506383fa) (w 0x419e0898d0ca0cb 0xf32834c1330319 0x1cc0c84a5d94ba 0x41ae102831480e7))) (q (q (w 0xc52836cbfb0f05 0x1bc43c1506f85f2 0x1e9c44b50718be6 0x41d66878678a0e7) (w 0xf3283bc7a91b65 0xb3412750799b66 0xfd432b507b8402 0x1ac3d4507d840e)) (q (w 0x138c31c507f82f2 0x5440ab87aaa103 0x421602c8430a107 0x421e1d383a31009) (w 0x2faa844c5d51d29 0x10ec3364beb827a 0x23c5c8443b8882 0x2e46273871c8883))))) (q (q (q (q (w 0x21e2845c7230ced 0xaac33b48798b56 0x4dc0c742a98552 0x423e2aa8e98a11b) (w 0x42466c884c51521 0x41a2849c6af0449 0x1cb45af506983c6 0x42563db8a551d22)) (q (w 0x5d284bc11b0f45 0x14ba84cc06502ae 0x426e84187ab0832 0x35ee1f98d7b0a11) (w 0x1b1c13481fb114d 0x2cd420b84ac83f7 0x43d181fb1082 0x7ee57089ff09da))) (q (q (w 0x9a63ff886f0b75 0x512256c6d50ed5 0x1b1e6b38d6f005e 0x344a024c0490495) (w 0xb3440047ff870a 0x2cd61c18ab490df 0x427610283610639 0x427e18e82850db1)) (q (w 0x42861af82090639 0x113a851c3670959 0xf0a852c6a109c2 0x1a8422750a79b66) (w 0x42ae03d8846a153 0x42b636d86ad0e41 0x2a42857c131159d 0x32d2858c4170452)))) (q (q (q (w 0x8e43454cb593ae 0x1d246cd8332a167 0xebc1d982749b37 0xcd285ac9d70666) (w 0x1a846cb50b785fe 0x42ee1648800a173 0xc7285ec0fb1acd 0x34fa85fc1ff06be)) (q (w 0x1d442304d3f8ea6 0x43063c587870956 0x159c27086ad089d 0x81484f88a4a187) (w 0x307e4eb8c1ea13f 0x1e1a862cd6711c1 0x3372863c753067a 0x2a1a864c6970df2))) (q (q (w 0x275c7a950cb83ca 0x2b4e4eb8ad29ea7 0x43362d8859f1081 0x42ea867cad30671) (w 0x175448650bb859e 0x175448350d1936e 0x1ab433650d3930a 0x1bc12550d58db6)) (q (w 0x1e8c40090bb0542 0xd6c837406f8622 0xe841d28800a0df 0x343c0378248a1af) (w 0x1204418406f8622 0x427a86cc50d0a1e 0x418c653509f913a 0x329e36d8a8d06a6))))))) (q (q (q (q (q (q (w 0x339459983451525 0x1d5464890d50522 0x159c7364a9393ae 0x418e4da89c09cdb) (w 0x12286dc5d52195 0x1260ad852f007e 0x19da86ec3b51a21 0xc3445350df9a1e)) (q (w 0x7fc1b5831c861b 0x438e37c8794a1c3 0x16ee32d85790b75 0x211a32dc3b50f2d) (w 0x1992872c15d02c2 0x1a5c33250e78e62 0x275c1d850e98c8e 0x9d64eb82748763))) (q (q (w 0x11d2579c9d715e5 0x275c5c4447593ae 0x2d264eb8b489713 0x2e9a5d4c9d71751) (w 0x275c1bb4ba793ae 0x305e4eb8c1686ef 0x31925bcc9d716f1 0x275c6334c6593ae)) (q (w 0x2ae64eb8ab898cf 0x3352622c9d71889 0x275c59c4cd593ae 0x331e4eb8cc69673) (w 0x283265ec9d71979 0x275c67b4a0d93ae 0x1e4eb800699ef 0x2ac2627c9d7189d)))) (q (q (q (w 0x275c0054ab193ae 0x364eb800c8017 0xcfa5b5c9d716d5 0x275c511433f93ae) (w 0x30e4eb80c29447 0x36926efc9d71bbd 0x275c3874da593ae 0x35c64eb8d708e1f)) (q (w 0x311a6eec9d71bb9 0x275c7064c4793ae 0xba64eb82e89c1b 0x1f125b3c9d716cd) (w 0x275c72b47c593ae 0x2b7e4eb8ade9caf 0x3d5216ec9d705b9 0x275c53f4f5593ae))) (q (q (w 0x342e4eb8d0a94ff 0x3fa23d0c9d70f41 0x275c8144fe993ae 0x2d5e4eb8b56a053) (w 0xca24ebc9d71fe5 0xb141244ff3974e 0xc440ad811ca1d7 0x43b66579028823b)) (q (w 0x1c006800b10d5 0x39e0cb80e690d7 0x3162877c3b507b9 0x18da878c08f0d76) (w 0x1aec2708c590a3a 0x43d63808ca0a1e7 0x2e9a87bc05f1795 0x84428050f9845a))))) (q (q (q (q (w 0x84479445018d5e 0x2b4c6724f298d5e 0x43f62f290dca1f7 0x43fe003800d1041) (w 0xde466a8a7f190d 0x191432a4c87950a 0x9d41828f6aa203 0xd8c3b84f6b96ae)) (q (w 0x441601f852ea207 0x3e4a18ac7270629 0xd7c4024f938ace 0xda447f510786aa) (w 0x23bc089893aa213 0xc5618a876ca217 0x2ce2220c5670881 0x159c878510d8e02))) (q (q (w 0x443e3228656a1e3 0x1e8a879c56721e5 0x44462c08841032e 0x2382876c75521d9) (w 0x444e5c088dd0232 0x2ce288acb490efd 0xbfc55a8bb921da 0x25545698deaa1db)) (q (w 0x96a4aac2ff071a 0xcc4569820d05ce 0x2ea45515117809a 0x63a551c3bb15a6) (w 0x24ea88cc08f0ace 0x1054220511b8be2 0xeec5a48a3aa23b 0x2aaa88fc7550f2e)))) (q (q (q (w 0xb9c13a4aab82c2 0x55473d512185b6 0x449610a8b94a247 0xca4893c20d2169) (w 0x7ac1c58a84a253 0x44b60f88c86a257 0x43ce04790f32231 0x28fa897c14d147d)) (q (w 0xb8c7b5513182aa 0x3dae1da83d705b2 0x10d425b84b90f25 0x2f7c25e8614a267) (w 0x2b4c5ab51359a22 0x44de3718a1896af 0x445638687012229 0x1c006800b001d))) (q (q (w 0x44ee148877ea273 0x1aec17386e304c6 0x161289fcb57227b 0xfc487851418e9a) (w 0x138435d871ea287 0x451e01090d8a28b 0xf5a073c2fb01cd 0x13412d514999aa)) (q (w 0x7940f788cca297 0x1be41738718919b 0x2c87f514d8d46 0x453e1d78274a1ff) (w 0x25ca8a8c3f52005 0x454e4bc87390d46 0x14aa8aac2ff12f1 0x1ce44b9511da23a)))))) (q (q (q (q (q (w 0x23ea8abc6a912f2 0x1182862c8e3218a 0x348c66c90830942 0xf8c2f781110c4a) (w 0x456e0aa88e8a2b3 0xbbc35d8f3d2289 0x1ad453f8262a2bb 0x453a79dc2151e76)) (q (w 0x424c130514f8766 0x159c788509384b6 0x2ce4158825a9e23 0x29543228d7aa2bf) (w 0x134431e4d7b93e6 0xa9e15383c4a2c3 0x1abc873c6db21cd 0x44ac46e51639c12))) (q (q (w 0x89412e512b91f6 0x78c60f5165a02e 0x45a62678708a2cf 0x2d9a7c9c1e51f25) (w 0x175488f516b83d6 0x319416c8376a2db 0x45be0f18a85950a 0x335c2da836f18dd)) (q (w 0x45c635e8f8898df 0x45ce488810d11f1 0x2ad28bacf63127d 0x2a8c198822d1752) (w 0x264a551c2ff13ba 0x2ea411683310776 0xbfc551832322e2 0x45e6629868aa2ef)))) (q (q (q (w 0x45ee0f285690319 0x418a8bed17722e9 0x2ea411683310776 0x114a831c2ff0646) (w 0x1af43a0517f87e2 0x45f4831911aa303 0xa3456950638a52 0x26f28bec33104b6)) (q (w 0x43447e51838be2 0x3ec6618b05122a 0x2ee41098e57160b 0xefc07d82ff168a) (w 0x381449f51858bca 0x418c8c2911b2226 0x273a831c0fb0c06 0xfd400e89f3221e))) (q (q (w 0x55408e88c522aa 0x13b46608c0b029a 0x1d2c0d78f31138e 0x7607d8acf13b6) (w 0x263a667cccf12dd 0x430288dcccf2232 0x35ec50e87ab0752 0x21dc43a8b5b008e)) (q (w 0x26f45e985a91c2e 0x333c8aa89cf2236 0x24448b98117020a 0x13b44ba89c7003a) (w 0x3d8c07d8f3120c6 0x46160a68cc0803b 0x14aa00ec01d22e9 0x219443d89ed22b2))))) (q (q (q (q (w 0x3d644e0515989da 0x5341dd89df22ee 0x2ea41168cb30662 0xbfc2768acf0646) (w 0x13541ff84509eb3 0x461e5dc8b56a2ef 0xfb28c4c96f1979 0x462e324873d01ea)) (q (w 0x2b4c66883310466 0x84c5828399197a 0x3cc47ac8b451772 0x45d41df80fb05fe) (w 0x3bc200ed063003a 0x7c46334b058ad2 0x3d660a68e169de3 0x42d4659820d1fe5))) (q (q (w 0x3bc44de8f5905fe 0x2cd448891730b6a 0x13b44ab8d6713b6 0x1e1a778c60301f6) (w 0x27b41cf88651192 0x8b43a5814d0662 0xe0c5d489591986 0xbfc1918781159e)) (q (w 0x3c2d48d1a9eb3 0x5746b3887d108e 0x330a007c8ad02c2 0x3fce17f8bb9216a) (w 0x2d141098e05001d 0x3e17f832306a6 0xe7c48190f90661 0x1d2c3b689eb0b6a)))) (q (q (q (w 0x240a831c35305fe 0x418c862810d1aca 0x219450088c9001e 0x3fcc0a689ed10be) (w 0x180c77883231eb2 0x3e3c080fb05fe 0x45d2542c1eb1509 0x25544ad400f801e)) (q (w 0x238a4aac1af0706 0x240c65e810d115a 0x3d845d348ad92b6 0x84c4aa88ad1acb) (w 0xbfc5a283231772 0x74007917501f6 0x765ff898e801f 0xea47fd48ad83ca))) (q (q (w 0x276c45689bd0b4e 0x5546604bff959e 0x276c5ff88f91de3 0x2ffe00784ed159e) (w 0x15f4134c48104d1 0x76c287878b095e 0x1fc452a88c903be 0x217c4328cc10752)) (q (w 0x53451f89ed10ce 0x180c19a897509da 0x8c40d782ff0c36 0x130c644850e8afb) (w 0x27b442f8b4f14aa 0x13b40a6804d00b2 0x27cc8804c898bde 0x1b4442f89c703fa)))))))))) (q (q (q (q (q (q (w 0x3fa44f69125172a 0x276c2cb81550722 0xe7c6a08ffb1856 0x32248aa8337139e) (w 0x15f44de85710bde 0x4ec47c89770462 0x14145ff81310252 0x1e041df800f0a52)) (q (w 0x2f4c2d48a568afb 0x1c8c6064a5789da 0x302c69f878b095e 0x27cc46483c903be) (w 0x7f414f882d0fe2 0x219c42f886506a6 0xc8c1928b390b42 0x5544ed8a3f13da))) (q (q (w 0x23e430183a9143e 0xbfc79889c72236 0x244452b89bd12ea 0x322618f915e97ff) (w 0x2b2c660d143131d 0x2e544e381fd0c8a 0x287c4ed8c89224a 0x273c03c8aab0462)) (q (w 0x4d4092915512ee 0x295c4de84ed199e 0x1d2c1b48c4c9557 0x12bc01c9002989b) (w 0x143c3c58019032e 0x23240b881db03be 0x21943ed87f114aa 0x16cc2d0886710be)))) (q (q (q (w 0xea40aa8a3f13da 0x2ffc55588f90c06 0x3c276857d1222 0x445c19a457d92ea) (w 0x4a409d89770462 0x15f44ee82ff1546 0xbfc66791869547 0x2a6654c89769557)) (q (w 0x2aac09a812512de 0x10640fd4aab85fe 0x1dc40cb84890026 0x22f40da81b90a5e) (w 0x2b642fd87eb13fe 0x2f2c51f885b10a2 0x7ee27685b51842 0x1cf4876858f1bf1))) (q (q (w 0x192432281fb13b6 0xbfc2948505139e 0x53479889c712ea 0x45f42da90f697ff) (w 0x2b4c59c820d13b6 0x2ffc11983310776 0xd4c17f84ed029a 0xe6455a82ff230e)) (q (w 0x5125ffc911077e 0x1414644c0e9185a 0x1c8c5364ccf8a52 0x16d461081fb15b2) (w 0x13b41a98b3913b6 0x273c190815512ea 0x2d5c8aa8cb3041a 0x2aac47c8bff199e))))) (q (q (q (q (w 0x15f44ee8aa31222 0x5aa0fdc2ff001e 0x8b419882b12296 0x7ea2bec2ff1752) (w 0xc7c2be41fb9ec6 0x46044c9457d8252 0x1a9e35387408e47 0x462a391cad30e45)) (q (w 0x29b6116823314f6 0xcc20bec17d0e85 0x29b417f8bb90e46 0x84c17f83231e62) (w 0x1af44c94723968a 0xd145698ab904c2 0x1c8c6688231009a 0xbfc5a283231772))) (q (q (w 0x29b609a8c2c8e47 0x3a400181610289 0xc8c59c8c0294f7 0x134583898e9547) (w 0x2cd409489770462 0x44a2555c38313d2 0x8348a74b3585fe 0x2cd40948a9897ff)) (q (w 0x255c1c189e91556 0x180c7ac49e985fe 0x255617f832312aa 0x5aa54cd181128d) (w 0x14a454c914f19a2 0x14a42be8b95041a 0x21122bec1290262 0x2ea41188b9517fe)))) (q (q (q (w 0x15f44f38cb3066a 0x27a44aa81290276 0x27722bec1fb05fe 0x1db4116874b1916) (w 0x2ad417f8353174e 0x16d46108ad9117a 0x25da4aacd6713b6 0x14140748a7b14da)) (q (w 0x255c48889550a52 0x453c568495589da 0x2e524f4c381174e 0x25544f4c9e9224e) (w 0x251a4aac2ff12ae 0x28fc2d4894d22e2 0x240c0a687230c06 0x1c8c7e78c888e47))) (q (q (w 0x1c8e4aa85290a0a 0x2ee45d3914f1bd5 0x3592536c2ff0646 0x5f40a24a7b85fe) (w 0x29b40748a7b1862 0x5f64aa85050e46 0x251c8b88f131299 0x16d46108a5510ee)) (q (w 0x1c8e2768b3912b2 0x19240778b9704e9 0x2e548928845041a 0x240c55187231862) (w 0x8c465989e722aa 0x27a417f8955066a 0xbfc0fd857d02fa 0x169c51f400f801e)))))) (q (q (q (q (q (w 0x3e007917482fb 0x1ea20fdd03504c1 0x16a451f457d8022 0x240e1088bc68e47) (w 0x258a4aac6fd0d11 0x174c4b149598b86 0x30824f4c60f0c12 0x139c3204a6d97aa)) (q (w 0x2a66381871c94f7 0x2a8e47c917317ad 0x2aae36d86af0ccd 0x14ca59ac603147d) (w 0x1e44234b97882a 0x2ea41944bd5810a 0x379c32b4bff8262 0x199c0188f809843))) (q (q (w 0x2b242844c898cd2 0x2f0e5e181769593 0x3a22667c6ff12c5 0xafc7aa4d4183d2) (w 0x30426b2cd111666 0x218c43288911192 0x105c2ff86f10a56 0x2cd60aa8b349823)) (q (w 0x2bca6f3c23112ed 0x43c422081f109c2 0x25662e989589bf3 0x3d6636e83fd0cd9) (w 0x18247c0c60f12c5 0x3fa62b787429f9f 0xddc1c387011711 0x12e489081faa06b)))) (q (q (q (w 0x25e48a983051412 0x287c48841fb8466 0xa9a831cf2d03ca 0x428410588e7074e) (w 0x231442d87b7063a 0xa9e2878d0d104a 0x79458f896f0321 0x263c30d8a37011e)) (q (w 0x11642588434963f 0xc3442850c588aa 0x19d2186c50f1596 0x27722ffc5ff082e) (w 0x13544b146759de2 0x101479190c4a1db 0x1ad44b78161042e 0x3e4c4884f23811e))) (q (q (w 0x3a027c9c0fb0232 0x169c27690f7829a 0x98c047898ea1f3 0x1abc5ab82e70422) (w 0x446e6c9831ca22f 0x295a893cc5307d5 0x105440b51298232 0x17c48104f219e42)) (q (w 0x34b28a9c1132297 0x85c12d4d2d87e2 0x457e3598744a2ab 0x263a36bd0730dad) (w 0x276c276918520c6 0x375c21a5063937a 0x3c8c67b86bb0882 0x26f42948a39131e))))) (q (q (q (w 0x2140b0906313ba 0x3c8e4ab88f912de 0x33dc839cf050869 0x23c17386bb0882) (w 0x263c58f91191fbe 0x14a42828f2316ae 0x27744de800f0616 0x2c7e4ab88f920c6)) (q (w 0x276a791d06113b9 0x2d443e35063a1f2 0xa544bb8721060e 0x19241318fd1041e) (w 0x2d5c88b8cf705ce 0x418c4c786bb011e 0x255c47c8b1f1e46 0x3bc258fc00f13b6))) (q (q (w 0x13240684b5189da 0x2364021803f0146 0x1e8c3de88492142 0x43343fe8b4103d2) (w 0x1794300852f0ae6 0xc5c0108a1305f6 0x34344ff87c9063a 0x165c2d8859f1576)) (q (w 0x2f5c3e987d10fae 0x1414536891102e6 0xd8c4ba84ed0a52 0x5544de811302da) (w 0x255c58f89db001e 0x3c4ab8b1f171e 0x3f93b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,6235476935654773530676),(14,9150598463395567181972),(17,130868728892618215167950853),(18,792726454290980997),(31,623996740284958656480580132949),(32,1288081174635429895),(34,8412530502476195242009),(36,846840451219166216171825692679),(55,3300654586388159879863221498903696558469988356),(56,19948751844240868136501252),(57,7969714099905612619911),(82,62871559003799854209179781),(89,544759511306622050728527675525),(91,1067465272343003277),(97,140202632290476),(114,12544200348019135275027),(115,130869245478018421174206483),(117,102265387180181),(132,14942159953224739758086),(142,26296055164115835592810500),(144,207993875794555023565875363844),(163,954862087519273109),(165,8265100717857529208985),(190,37782510954693660795650068),(208,8080475631340185878675),(214,37887460549781589250162963966414004372),(221,66498963579883003948712076),(235,1585320401322893335),(253,8560329699376321863830),(277,89464348038143194538647559),(296,1639378441399271461),(298,1013430876934627488),(300,1139534415213011140),(308,2515281263158786803703399991230492),(309,307041168527758110209454997532),(312,8781695134059420057773),(314,12483674284),(317,114861087508177387602190381),(320,13134550210374361653293),(324,126034501461787381667758092),(339,11602029736067659083385934140875356967766721724422),(340,13208337187768711503919),(348,13825794191),(350,2542568099300901199494519804879232591740412044),(360,17614096561584327188230061121174118446),(363,32038895664264827462058000),(366,139103321989265),(372,140204712665248),(382,1459221259950268420),(390,20272836556412256590050347215369969684),(392,548888),(393,227799103071384261606796066828),(394,114859316620739711664037924),(415,140203706032305),(416,32038858743756181790359570),(441,13208337187768711176199),(443,106115557081245),(459,1135012671898681500),(460,9408969986663605567636),(461,1135011022027219100),(462,990910679572062229),(472,140200686117036),(487,1026924081684324520),(499,140200685912214),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(507,1459212463857246212),(508,262474119257666047147430658054),(518,954875284611965093),(519,1026932878649892996),(520,1026937276696404100),(521,1026937276964839556),(525,33551602663459632861003820),(533,8191327264457945718919),(536,963883583378350214),(537,1035941177416278150),(538,1035945575865442438),(540,66498779337646440900501652),(541,8707894637619850805385),(544,1013420430365892761),(558,184724061036560),(560,15053020595190753755202),(562,112709740839044),(564,1589822351347335190),(565,113809252466820),(567,1032535084037082625523725967380),(568,120406322233476),(569,14020088513049064382509),(570,127006345101462),(598,14020088513049668321325),(602,9372008966515296960686),(607,122607224676495),(640,125909249401001),(641,981902380739747986),(645,240188780772717486580787871764),(652,36724325193856739998499791847440842885),(654,125359158239381),(666,16711852233),(697,614086269754247217548077826200),(702,1824030971037630470),(703,3579091732646768836616),(706,126035018123768025208995866),(732,2150173130585465956269840052797468),(733,59157704398011392666285937046048768028),(756,122408425186410819356295234),(767,314470019275912684101796749334),(782,63639366426696328461942222926344003650),(804,15436906723),(809,9335065929974743187652),(813,140204511576257),(821,1130533264211607716),(826,76775939693587300212023321),(831,9408965505607322312882),(846,130857387729065),(851,16711999657),(866,1603340298196131876),(867,76472380379406792505098386),(868,7969952816526467080339),(869,999917878961578119),(870,8560262142083443769477),(871,959366236432547868),(875,32947139744644019507281964),(876,1639378441399271468),(886,1135037413527748780),(891,136904768676041),(900,1144045712428351662),(903,140204712665278),(913,29319919505400513654079508),(919,1927607717301207090),(935,1711436584052072507),(944,106115489857681),(964,1026924081281597608),(974,1751936540138848260),(975,3481897),(976,981897982156251301),(977,1787965337157812228),(978,4612100396326377136148),(979,1751958533056086060),(980,1823994134176776196),(981,1842008532686258180),(982,7748447747163028619411),(983,15385147558008749203476),(984,228700096462856),(985,11400650838089163833364),(986,1769972931565568044),(987,3547445),(988,4685909894469455069254),(989,423386198426460168),(992,3318029),(993,3350797),(994,8043748802220925706372),(995,136354073288905),(997,1787960941393371154),(999,1585336894333083677),(1002,3449113),(1004,3514649),(1005,3547417),(1008,3350811),(1009,36875632109031151259328532),(1010,3416349),(1012,3514653),(1013,3547421),(1014,3383583),(1016,3547423),(1019,2398355975300804935697),(1020,163279154626568),(1021,3547433),(1022,14352044320389790793794),(1023,9335079442971306139816),(1024,1783483730447679532),(1025,14942340130748496445506),(1026,1819512527466643500),(1027,1842030525603495980),(1028,124826092304153396034289690),(1029,32039854998555396720312336),(1031,1878068121400131634),(1032,3252549),(1034,228702781161532),(1035,38386973855493776128655380),(1038,1026930671908069381),(1039,65289669037080275546341511),(1040,756685010740740136),(1046,3547457),(1047,118209446723737),(1048,30225949706249592599789572),(1049,3318085),(1050,3318097),(1052,1148557008503054436),(1053,30830486412040401280090116),(1054,109960961769604),(1055,274854729019115366590001463342),(1056,14610298737421724516418),(1057,954843394345042004),(1058,864771401797632064),(1059,1134987379439861884),(1061,2988723844902211919876),(1062,1144034165945630846),(1065,2941269),(1066,106115489980583),(1068,1531274456545517588),(1070,2810177),(1072,3449175),(1074,3514711),(1076,963850593599782998),(1077,1035947774888738918),(1078,8707908163811694452869),(1079,119687567144357779625852969),(1081,684627416702812184),(1084,1585335794821341201),(1085,3514721),(1086,1008886589873487968),(1089,8523409192380991725769),(1090,2535603289261842429467073706270749),(1091,3481957),(1094,272378244514577812723161440294),(1096,3481959),(1101,4021840609817492029444),(1103,21103746043025664075431042373938323519),(1104,1139531116745236680),(1105,8560262138234951237713),(1106,881506399244266231986032812052),(1107,1860053722890649650),(1108,9408979012007151444116),(1109,1040455222470844551),(1110,9150598463395365855380),(1111,4686035995257544884284),(1112,107598382910851808959569961),(1113,126034354072493372836585513),(1115,3579091736498750930966),(1116,9335065928324669931654),(1120,3137857),(1121,1134992872366907445),(1126,1013398437112283152),(1138,1121518367436087446),(1139,51177427936563469212387987540404125700),(1147,981897982155882520),(1153,9335097462319832473769),(1154,51177427936563469212387987541813526534),(1163,15089819494550180372486),(1164,968391031363379333),(1168,8449581680390435315848),(1178,1148557009039925461),(1186,1031448024021803144),(1194,1044962122311000230),(1196,1117016417478754461),(1199,8412530547011919970441),(1201,136354073264332),(1202,572010483352567861),(1203,1031448023216103557),(1205,108312164229252),(1207,136349710737540),(1209,1044962122311188649),(1211,136349240836228),(1212,127005539770518),(1213,1071984270032773325),(1214,959366238378950809),(1215,65289853509024612403519621),(1222,1148541614467629209),(1231,981901280825409620),(1239,981902380337037398),(1242,139652338819167),(1250,1013431976714739913),(1259,1139548705978130582),(1260,1589840494832894014),(1264,12618036870511105556559),(1265,626473226892776360596723966005),(1266,2892057),(1267,12752167062),(1268,9408956494009484419229),(1269,1720444885033271358),(1270,1540282755446382614),(1271,14021056788617746849869),(1272,1720444882952806462),(1273,3416421),(1274,3468379737509561810952),(1275,436896997308571656),(1276,1540284404713701401),(1277,11363577188362718978073),(1278,9408812373322977894598),(1279,3383639),(1280,3416445),(1281,1715924790651093072),(1282,4612235516962065334364),(1283,4612235513113774637133),(1284,1071984270166614182),(1285,140203706269907),(1286,140199679328406),(1287,1265563178176782358),(1288,1265563178176757782),(1289,1540282755446104086),(1290,1130524467246309524),(1291,9335115471769868869780),(1292,140204713017564),(1293,12544348973408069525524),(1294,3383679),(1295,4686035992510108016669),(1296,1013428127551529110),(1297,1139548157161939118),(1298,7969952822025367494789),(1299,9261238419633185661061),(1300,11363568183911840456729),(1301,13208364209916567396422),(1302,119309091897396),(1303,119309897203776),(1304,136903761535060),(1305,14563876948),(1306,14563311640),(1307,14563876960),(1308,14563409944),(1309,140204712886460),(1310,8117540287063797440665),(1311,3468402264857574031380),(1312,28413151353713249686683668),(1313,209461327659056),(1314,1148557007965921461),(1315,1540281106178916377),(1316,4686022494356415168604),(1317,4685968444013859700798),(1318,119307280056404),(1319,3449141),(1320,1031445275377049801),(1321,136903694819497),(1322,3416405),(1323,4685909891720541347860),(1324,9335097462319832801481),(1325,8707894651363880632489),(1326,3579091739246523285552),(1327,1391648023146627120),(1328,1873550777609060432),(1329,8523368657784919367830),(1330,3449173),(1331,2793757),(1332,227806659927749087301724176396),(1333,115465033918161135642271766),(1334,37782068178760806374227988),(1335,8302007727800893153481),(1336,140204713017532),(1337,8191327264457543041159),(1338,8560320698775009263749),(1339,19647332235247981995261972),(1340,16711876809),(1341,1013430876934242449),(1342,689132662241525788),(1343,106115355779241),(1344,119309092462644),(1345,8117540287063462060180),(1346,123708011520157),(1347,1013430875927609497),(1348,6198795141428650868776),(1349,1116976830227316788),(1350,139103590645948),(1351,139104060145843),(1352,262470492037476332793191841836),(1353,9408979014206577254596),(1354,140203773083820),(1355,1769672),(1356,1062963875161702575),(1357,103366241001619),(1358,117110606307475),(1359,106115624304809),(1360,968384434159108228),(1361,74959156884855732812005398),(1362,1139548159443738805),(1363,990910129817165977),(1364,140200686010518),(1365,1139536614974103716),(1366,7859069664260307075112),(1367,1139548159443640477),(1368,1139531664621707438),(1369,9335025395928627650708),(1370,12617949332),(1371,574473094970082794893887996036),(1372,105015844151461),(1373,3416373),(1374,139102986543292),(1375,139101979771037),(1376,2793781),(1377,1535756613347213332),(1378,25692699239112873404039188),(1379,14563876950),(1380,267426484283635825972804730948),(1381,257522057164249056065618214932),(1382,7969952819276588228755),(1383,139100368904340),(1384,104465350074518),(1385,17114325164),(1386,210560839303216),(1387,169878909059120),(1388,3514709),(1389,1044941227764777096),(1390,139102985756733),(1391,8449622213886123122823),(1392,3383655),(1393,1720444883154198590),(1394,1139541563179573456),(1395,999917878961815702),(1396,1139534415481462938),(1397,9335065933273479381197),(1398,1531270607113969684),(1399,1139548159779184797),(1400,1144045712428294318),(1401,8302007725051375820960),(1402,9224371956933029240979),(1403,8560158544446727987336),(1404,140200685936800),(1405,1139538263033618601),(1406,115465033918152339079282710),(1407,1022438075987951764),(1408,85838345315539249942134796),(1409,1071967223843987592),(1410,136904298537113),(1411,905329639316308104),(1412,1139516820409262233),(1413,3121461),(1414,1607853794636169276),(1415,1391681012522254396),(1416,37783433282875301464145940),(1417,14020097521897922011165),(1418,7969952819276588228756),(1419,96722773477331946982350908),(1420,7969898751338826875025),(1421,1071984268623085677),(1422,139103590383803),(1424,8560320698775009566884),(1425,1017933926738911410),(1426,8560262140434176311432),(1427,8560262144832491298952),(1428,136904768659657),(1429,1387154318989631508),(1430,1071984270166507670),(1431,4686022481711024578582),(1432,175930383802416),(1433,140204713033950),(1434,4685887373722404462612),(1435,16644907239),(1436,139100905971886),(1437,1720497661725876289),(1438,1878069772278267964),(1439,4612235510914550038588),(1440,262473514794756239832709087236),(1441,1040435979474034838),(1442,12148048020),(1443,12618144956902162448454),(1444,139100905914525),(1445,107598235332395619655786537),(1446,4686022487209388245054),(1447,4685909891720206098454),(1448,4686035992510108016665),(1449,137454121795771),(1450,89464348029142593159110694),(1451,140199276650646),(1452,139100368904325),(1453,3579091739247999860806),(1454,4686035998007800537158),(1455,12544222866021097578525),(1456,1121527164670107874),(1457,1711437685778513980),(1458,4612172460519632535612),(1459,12953321629),(1460,3579091739246523301948),(1461,9335097463418941653180),(1462,1044961022799618244),(1463,4612235510912603635741),(1464,2398355985748044693524),(1465,4612235510914549719069),(1466,130857454665901),(1467,136904768676053),(1468,9298230997419579539660),(1469,140204578291884),(1470,4612235516959917588540),(1471,4612235516959917514800),(1472,810733700538114069),(1473,37782326446705681365180436),(1474,1531291499445788692),(1475,114860497212360430753120276),(1476,9298230997419579277484),(1477,193522570109020),(1478,1261030437330010129),(1479,4612122914324849532953),(1480,1071986468787191953),(1481,1531305793096949828),(1482,12617949348),(1483,12618469214426065682454),(1484,1711498158918287452),(1485,125906699329709),(1486,562996686222671901),(1487,16711868629),(1488,475423382946137693177195593753),(1489,37783433282889047305846804),(1490,9150584978438899777668),(1491,106115557138606),(1492,103915996954781),(1493,1711436584052219964),(1494,15385147558010427047996),(1495,153940822007828),(1496,1139538264443338916),(1497,2531609),(1498,900805693085523989),(1499,103366241173637),(1500,99517749108884),(1501,11363577184513824161817),(1502,71333560125763489279221905),(1503,66497856775238581375606917),(1504,1878051627853185044),(1505,2398355979149095649288),(1506,154487894016080),(1507,9335097462319832473764),(1508,1720444882952634419),(1509,27808430166937916458303496),(1510,1265558230038773780),(1511,153937466564628),(1512,1265559329550417942),(1513,12987079838376353505309),(1514,9297920205609078169724),(1515,3394583760612538630164),(1516,1126004373065261210),(1517,3394592769461060812820),(1518,1117024114731335884),(1519,140204713033918),(1520,12618144956902162473030),(1521,1955580071587468181512),(1522,1261037034399662085),(1523,1711436584052031539),(1524,15385147554160458506269),(1525,8449599696438547423365),(1526,137454121820307),(1527,15790975927630359339028),(1528,136904768659609),(1529,38386973832974677473402909),(1530,136904768675993),(1531,136904768561305),(1532,136904835760212),(1533,314470321470415540720478142508),(1534,999917878962200729),(1535,815247201072816281),(1536,1441187618913329169),(1537,76169411045732989051043988),(1538,267426484283635801780595769380),(1539,972895731307806868),(1540,1441220604597764125),(1541,1720444884831887425),(1542,484579372508127609298420768501293839138852),(1543,130857454641328),(1544,38387232159450403762200638),(1545,12544348967910376710169),(1546,2040037),(1547,9408979014204630933664),(1548,16711950551),(1549,139100369068205),(1550,1544748417559986184),(1551,16980123808),(1552,257522057164280582913217036324),(1553,68010047252095123510665352),(1554,386578382959305069783817540949021120692241),(1555,16711950549),(1556,2040039),(1557,139650863194285),(1558,117657945956485),(1559,8302007728900404797638),(1560,12617949317),(1561,1013430327178879174),(1562,972895730300788883),(1563,118761685827731),(1564,136353871487108),(1565,1585335794821480477),(1566,1148555359034204353),(1567,8302003222551192674454),(1568,139654620504151),(1569,900799093062967305),(1570,12953551008),(1571,140200686035104),(1572,136904567357641),(1573,136904567431369),(1574,38388006841633956350369812),(1575,9335079428127093751968),(1576,1013431976446255264),(1577,13356122247),(1578,1116996073828835462),(1579,153937466564616),(1580,8560302678878136598664),(1581,16711950537),(1582,16711999704),(1583,1071984270167023791),(1584,1035943924047462534),(1585,7969808689242353901701),(1586,106114684551325),(1587,12953493664),(1588,8302025743848334500000),(1589,9335065929974206242976),(1590,1013428677844263072),(1591,37783433354946641343717405),(1592,1035932380047982760),(1593,10478165015064549236756),(1594,9887797135016103903245),(1595,8302021240249377882269),(1596,7969898751339095335045),(1597,47522051017481406482645613344060481540),(1598,1040455769877504071),(1599,972865490711134341),(1600,106114818891936),(1601,139102516584605),(1602,127006345150639),(1603,139101174309024),(1604,70126147164364328548991125),(1605,140200686010534),(1606,68010268703105347361185942),(1607,136904567333065),(1608,139105000005820),(1609,1044962122310688903),(1610,1139516820744831124),(1611,7969952822025031950489),(1612,574474002033391393987513073798),(1613,140204511650014),(1614,1076466426565746848),(1615,968391031027835033),(1616,1071982620496699568),(1617,9408852906269715513494),(1618,127005539614855),(1619,93096623194273017586163732),(1620,1144019871287713966),(1621,9298023808193663434908),(1622,1031423832416747653),(1623,16040476847),(1624,140204712542383),(1625,12148138134),(1626,1139548706582134934),(1627,13208364209916567396390),(1628,14647975849154721423385),(1629,9408852906269715611798),(1630,140199880654998),(1631,8301827554674377588872),(1632,1117016413988659269),(1633,1144019870616305812),(1634,140200686035094),(1635,140204712632501),(1636,4686035998008270356542),(1637,7859218307238809895077),(1638,7969952817076222886035),(1639,1148554260462125260),(1640,12752167047),(1641,9335065929974743187604),(1642,139101174472878),(1643,12544348966810663952413),(1644,193520556818509),(1645,140203706007731),(1646,1071984270167023814),(1647,7969952822021810364549),(1648,1720444885033402430),(1649,1720444885033214017),(1650,140202632265900),(1651,1135017067729657917),(1652,572025877991792688),(1653,1720444885033214014),(1654,125355601207437),(1655,1013431976714764495),(1656,1148541614803321039),(1657,959382732328190084),(1658,250091696365813772688004620293),(1659,140203236073608),(1660,140203236540585),(1661,11400574283493642354724),(1662,1139540462392541341),(1663,1148524019664150688),(1664,1747442840008957956),(1665,126035128867289459990429732),(1666,262468981064678267941168398340),(1667,193520556802127),(1668,4686035998008270356540),(1669,9335115471767049961629),(1670,15384967400829514850324),(1671,2150190453584585897409895756611588),(1672,140204712902846),(1673,9335079442970970595496),(1674,1130522268155822230),(1675,1261023840260128773),(1676,193520556802139),(1677,572025878663102524),(1678,38386973864499874327928857),(1679,572010485097603134),(1680,8117540287063797440669),(1681,1585336894333083733),(1682,139100838273117),(1683,193520556793941),(1684,153937332346899),(1685,38386973864503724162400276),(1686,1878109352213757972),(1687,9408956492909435797708),(1688,1121517267924459668),(1689,139102986404027),(1690,9335025395928627847325),(1691,9408812373322977894601),(1692,9335025395928628043977),(1693,8117540287063797440645),(1694,1139536614907093149),(1695,210015244501051),(1696,1013431976714281105),(1697,3137817),(1698,1585335794821406800),(1699,208915598762076),(1700,990910129817329812),(1701,1585335794821480533),(1702,1711436584052023325),(1703,972895731106521223),(1704,972885831676248197),(1705,37480722203628425615786028),(1706,1639378441399271473),(1707,3099395315889445421062),(1708,999917329072070806),(1709,140202632290485),(1710,14020966716625669070893),(1711,1261054627659587589),(1712,6896281739058667973788143892611076),(1713,108211847831768195333365839),(1714,1148557009979424988),(1715,139101174407316),(1716,1148545463832150192),(1717,13134568226422474448964),(1718,26125523834746536901935366280785028203013233229828),(1719,139101174407332),(1720,12953534641),(1721,9335043396581295685780),(1722,37480722140567033904218156),(1723,210015244607582),(1724,519972560299795235629690440237428496515116),(1725,126034354081518715711144013),(1726,5801467373239612149856074912153618),(1727,8781695141208057897161),(1728,1148544913740849353),(1729,972895727280791687),(1730,14094897809210108289103),(1731,108312969494662),(1732,175930249584699),(1733,1711471770773463132),(1734,89464348029139843910148101),(1735,1040449725718405270),(1736,175926222905361),(1737,169876224393236),(1738,31433842382078812268691464),(1739,1148545463832068262),(1740,14094897809208564785231),(1741,14094442973687169671262),(1742,623989487689483388551901184148),(1743,140204712927439),(1744,140204712624301),(1745,140204712566957),(1746,140204712665269),(1747,1711505855499567196),(1748,572025878663102529),(1749,269902968788186869195566759980),(1750,138000857333908),(1751,8154415732221512163463),(1752,4686022485558174400572),(1753,14905446628855839596585),(1754,127558852821167),(1755,117110941851805),(1756,106115489988783),(1757,38387896201692564689477661),(1758,9408956488511255027847),(1759,574473094970082798742581878982),(1760,7969952822025031950483),(1761,7383678546517717019819654160678953),(1762,68725651284027),(1763,3579091739247865643028),(1764,16711868617),(1765,2398355985746165415956),(1766,4685968442362645954608),(1767,572017632325673008),(1768,7969916788280344584325),(1769,999917878962102407),(1770,1720444885033402462),(1771,9408974512256620175567),(1772,140204511314095),(1773,140204712829133),(1774,1148557008502694056),(1775,959366238379032733),(1776,2040009),(1777,75264229462674642682151064),(1778,1067478469435760772),(1779,1116985627528806532),(1780,1441187618913361937),(1781,104465551450281),(1782,1711498158918041660),(1783,1035913682980986908),(1784,1148538315999994054),(1785,1148544913740734662),(1786,12544240884268098854917),(1787,14020088513050138124341),(1788,8302007721202682241177),(1789,16711868569),(1790,12986944728738600427537),(1791,8302034751047723458720),(1792,1035950524204638342),(1793,9335178524913900683425),(1794,16711950489),(1795,9335065929974743072916),(1796,139105000005852),(1797,1927610466885681214),(1798,140203236270257),(1799,1044961021591658672),(1800,15975150612950527803412),(1801,972875386315767943),(1802,1540298698834763798),(1803,3579091739247999860758),(1804,999917878962176153),(1805,4686035998008270037021),(1806,572025878662783005),(1807,104465349918855),(1808,38388006895683748747452445),(1809,85837127740363342447091732),(1810,139102986404013),(1811,131404995559591),(1812,972895730300928153),(1813,7785431306752970793092),(1814,569517707998579934010404946054),(1815,8486475169636828758163),(1816,16711983320),(1817,761196308224704647),(1818,8153897781426362400790),(1819,1049447026616762533),(1820,972865490711117959),(1821,4538335942979625869334),(1822,37782510954696409709248534),(1823,8412530547011919970436),(1824,990912328840544404),(1825,1044961022799421613),(1826,1148555359839658206),(1827,193520556761168),(1828,140203236270255),(1829,1121526065091354820),(1830,972895731307823254),(1831,7859128219301800099880),(1832,1035932379846656168),(1833,12751912999),(1834,7010564481112278597672),(1835,140202632167596),(1836,106115624304815),(1837,8449622216635707965641),(1838,1035925232349929606),(1839,1139540463198052540),(1840,1062977070509400240),(1841,1540353673946374166),(1842,1031423832416821381),(1843,972895731307823239),(1844,3579091739248268337174),(1845,563003285842878486),(1846,1013431975439237273),(1847,1148541614467653792),(1848,1126026915805282482),(1849,2213848007114865426452),(1850,990910679573217413),(1851,1144037465621381325),(1852,887312492832915590),(1853,1261037034668236822),(1854,16711753881),(1855,1535760461839351828),(1856,436899747228958742),(1857,8302025742199402438809),(1858,1013431976714756297),(1859,8117540287063193264261),(1860,1013431976714305681),(1861,4686035991409254187037),(1862,8781695141208057831625),(1863,140202833731774),(1864,11363577191111095369757),(1865,70126147164355531113824388),(1866,1139540462862344349),(1867,1139516819939500185),(1868,7969898756286629200020),(1869,1139548159443738781),(1870,8449581680390569533588),(1871,70126220946839223790018693),(1872,9335178530960543547549),(1873,5132024102819174754963721633185968),(1874,1139548160517480621),(1875,13134550210372281212969),(1876,2924853),(1877,972895731106570390),(1878,186922681524277),(1879,36875853429412795251048468),(1880,628941248031101359237451366550),(1881,9335174021313602404500),(1882,972894631594926228),(1883,1441187619047546897),(1884,999917878962176135),(1885,1121518367436087431),(1886,136904768757975),(1887,972895731106242695),(1888,1013430876934611104),(1889,1031441426146336915),(1890,626472923960295646400991633556),(1891,1139541011276013700),(1892,2039913),(1893,136904567234713),(1894,1008928926910300366),(1895,1139528917520589001),(1896,9335025395928627650713),(1897,1139528917520195737),(1898,8560262141533687939208),(1899,139102986592444),(1900,139101979516989),(1901,1130525566757953671),(1902,1040449724912705683),(1903,8449599694788474871961),(1904,968373436022988947),(1905,9408852908468806017232),(1906,990910679572709523),(1907,1071986467646464175),(1908,25692699239116721896177684),(1909,139104060408019),(1910,1139529467276435661),(1911,8781695141207319584934),(1912,4686035992509906690073),(1913,999919528296767623),(1914,9335097462319832506541),(1915,15237479035876762239014),(1916,1031442526463713481),(1917,564565947324798962360032346260),(1918,9187469458837173674137),(1919,62871706577752443885592712),(1920,7563957791726800871560),(1921,900803498021822473),(1922,1148545462221480112),(1923,129757943029936),(1924,9335174023513095176360),(1925,1062977070777794597),(1926,1062977069301235887),(1927,534855084371945943980223701127),(1928,68009493665100585403318407),(1929,193520556802135),(1930,569519521424225367597751271558),(1931,97867676172351),(1932,999919528296767638),(1933,1062977070777917636),(1934,140203236507859),(1935,70126147096801536703266948),(1936,21194316320289918443703975423113372733546710081556),(1938,7969898751338826875015),(1939,8302007697010741919892),(1940,125907236135081),(1941,140204712960220),(1942,8301940149613870915734),(1943,16711852185),(1944,125906229469332),(1945,1441220604597878837),(1946,129757942775889),(1947,586853704731496090487578239174),(1948,136904567349401),(1949,8449514115399096279176),(1950,591805464962424588981524570308),(1951,136904768757973),(1952,4686036004055785652309),(1953,887308094182588581),(1954,9150490364358582894632),(1955,127008962560169),(1956,117110136406173),(1957,4686036005155297280085),(1958,175930383802428),(1959,15385147560759206117436),(1960,959366236768223379),(1961,140204713033900),(1962,1139548159443722414),(1963,1013431976379072665),(1964,1044961021390299300),(1965,4612122919274128515094),(1966,4612235510914549817373),(1967,1031423832416788613),(1968,106114818891945),(1969,2039977),(1970,972895731106496665),(1971,118209446748295),(1972,106114617516182),(1973,77078245336345900410544280),(1974,4685909894469320687636),(1975,4685909890619486216212),(1976,8301827550826086908040),(1977,1261030437329993745),(1978,972895727750684807),(1979,140204712763580),(1980,116010624778388),(1981,9335097462319832539309),(1982,1031442526463664276),(1983,140204712976574),(1984,9408956494009484394700),(1985,14093884498193632993367),(1986,8449599694789079015572),(1987,235851754471511),(1988,136904768757961),(1989,5030592243528567645568295047970964),(1990,1139548159779242141),(1991,75264340174670879870623957),(1992,1130524467044843668),(1993,5030594715478050810527864846721045),(1994,119311306506264),(1995,5132024096773881398442093855252616),(1996,1013430876733251744),(1997,945892588104301574292467490895),(1998,4612122914324513988628),(1999,972895727750684820),(2000,1139538264174731440),(2001,8523364151435908554902),(2002,1013431976445812881),(2003,1139534415213011092),(2004,139101979811997),(2005,140204712640687),(2006,1139516820744937641),(2007,123314344747336099095494722),(2008,11363649242107861958661),(2009,1062977069368320145),(2010,1139538263033618577),(2011,1535760461839237140),(2012,626473226449374387265144651796),(2013,1121523866068074703),(2014,139102919237789),(2015,9335115478367810846884),(2016,1126026365982359730),(2017,16711680064),(2018,139101979844796),(2019,8302025743848065728657),(2020,584377824689863859029543551173),(2021,257522057164172478927826354196),(2022,3468379745755899019284),(2023,1148554259522642124),(2025,1148557008368713906),(2026,139102986346669),(2027,1148541614467260561),(2028,84627906768339931943206918),(2029,12617996332616565071891),(2030,1013427027637182621),(2031,954862087519248519),(2032,999919528229519510),(2033,7969961813278951940243),(2034,1121515609998917656),(2035,1116979029519540358),(2036,9187487472685860585624),(2037,1010265461440143036158426333250),(2038,12876304794493026664514),(2039,20605184100368234344513846969725632540),(2040,1144037465621504206),(2041,139650124660884),(2042,262463237744553761983627837444),(2043,1540282755446358023),(2044,1071984268623061157),(2045,38386973855493776128589844),(2046,3579078225700204462100),(2047,74961370570743159851262098),(2048,1139541563179376841),(2049,262470492037476332790507159556),(2050,9335047910074916995096),(2051,7121298999746992775313),(2052,13208364209916566986790),(2053,122060287959187),(2054,1139538264443191472),(2055,76473265962750964663812252),(2056,11363649242107862130708),(2057,66801121450496542247518344),(2058,65289853518034010883276933),(2059,1044931881915957381),(2060,139104060407987),(2061,954848886466486293),(2062,8302025743298779947161),(2063,118211661512857),(2064,423386199433093140),(2065,864795044384989340),(2066,14647012045846229434372),(2067,119687567288493311217205314),(2068,1148555359906676908),(2069,990909029500002437),(2070,66498890031625530464845957),(2071,8117526774614708363397),(2072,1540300897388216345),(2073,115461787683026678271713342),(2074,631425590922495838868389363869),(2075,972865490711109768),(2076,63473212974271282552515532387802103852),(2077,972895727750684808),(2078,11363649245956354154516),(2079,7969952794534355206277),(2080,74961998039300031272108184),(2081,71335183677961894102401192),(2082,15385134050510213890067),(2083,7969961830870668173448),(2084,238052790771760),(2085,534850246823776878918754173062),(2086,9335065929974877429893),(2087,15089828501747421724676),(2088,2251609936497372893390938420232236),(2089,15089914069593136472110),(2090,2150190453584401461496005454520324),(2091,20771337592410081520240230993746149422),(2092,119688342114800850189107244),(2093,118210252030105),(2094,1035941177416278183),(2095,255924466300163609241788862052647153520837195420868614),(2096,572025878662881333),(2098,1531274456680013892),(2099,15384967400829514850329),(2100,7969952812676565639318),(2101,11363649245956354228265),(2102,63473212966837899587181743815665336364),(2103,1387177408666705956),(2104,14093884496543895789647),(2105,631419546219547743431612039302),(2106,3991977687542609296293890848450006720660520964),(2107,2150098845719447346883892655210500),(2108,122113314174702019414540329),(2109,89464348029149190027550728),(2110,107598235323386772274356229),(2111,1002816059063685925770140729350),(2112,68010268698602296885641361),(2113,15089828501747556081668),(2114,963883583378350231),(2115,14905541226988472623148),(2116,1139540463197888669),(2117,13208422760010325221414),(2118,7969952790685863182469),(2119,7933005268139210096788),(2120,435579043897361968613270922097335309008913),(2121,54408155911284314405404804),(2122,130881604994736979389620253),(2123,119989023840511190087385094),(2124,10330568516986596392967),(2125,8296352310013454361379438493581316),(2126,93091014645392451370721300),(2127,67797849085458154250345060816981925908),(2128,11363649248705133256724),(2129,14020088513049668362285),(2130,8523409190730717511876),(2131,1000352269719158944143560359977),(2132,8523368653936024666308),(2133,76169742915970285777748092),(2134,1139536613766406320),(2135,139100368904345),(2136,144296839210555928168030771995941166981159),(2137,1044962122311188615),(2138,106114818867350),(2139,12148064406),(2140,1148544912062988454),(2141,14610298719827592028177),(2142,139101174407189),(2143,11363487112520941248532),(2144,8276168942867201469388755357417534),(2145,8449622206189340754073),(2146,574473699433001609407595872390),(2147,1720444882952626235),(2148,140203236565190),(2149,1013430875927584921),(2150,119688268305299409180672066),(2151,1148515773058433174),(2152,9335079443514820132892),(2153,1139532215182163996),(2154,1139536613296603300),(2155,1783483730917580844),(2156,6896266878942124250284575321800708),(2157,1139534414273028249),(2158,140204712902849),(2159,3991983132392807325053001755931206494487461892),(2160,11363433064927097757716),(2161,140204511649982),(2162,1134991228871409788),(2163,1139548710005153988),(2164,129757876101316),(2165,10921269685947455553572),(2166,9150598490336890831049),(2167,140200685994144),(2168,1013420430231675033),(2169,68917073752776661793972374),(2170,9408870925615087616175),(2171,680096876221620306),(2173,17114579116),(2174,140204712665183),(2175,981897982156013608),(2176,13134568226422474448932),(2177,14020088505352482988085),(2178,12617964804666367746055),(2179,14905446628856040955950),(2180,6198808639032118452264),(2181,8264952076524132671509),(2182,1148557009240957109),(2183,13134550211474074664996),(2184,2150170650171398972028632365580292),(2185,810733705034899477),(2186,9408979019704001241245),(2189,2213847999418284032020),(2190,846818996364905741009292025938),(2191,1148557008100360349),(2192,12483698857),(2193,1261055727976554521),(2194,125906699329705),(2195,109413353537668),(2196,4685909891720541544477),(2197,68009198557727251195199512),(2198,1139534413736255641),(2199,5571340099208631459860),(2200,3468402264857574055956),(2201,9408965503956914069638),(2202,9408979011457529856190),(2203,140204712886445),(2204,981897982155915292),(2205,1139540462862180517),(2206,9335043403727584436360),(2207,77078356043836337203363976),(2208,126035128804232467466305562),(2209,1013420428419604549),(2210,1071980419862626473),(2211,56494218272293881969218881507607855110),(2212,1139516821348941998),(2213,436896998315204628),(2214,1148547662855119017),(2215,12953575596),(2216,17614319690375003757757909580850020358),(2217,436896998315434009),(2218,8449401512213265580165),(2219,1040442028130115734),(2220,8701468188776658409987367395074069),(2221,109961364037655),(2222,4665511347147453021144332090482857),(2223,136904567357609),(2224,1013431976714690720),(2225,1139536614571671721),(2226,70126110063690805182537894),(2227,139101174210713),(2228,9372022476213258363054),(2229,15101075613),(2230,1148557008301703325),(2231,106114214764697),(2233,1116978479696093205),(2235,68010047270111171421732997),(2236,8560329705971915210887),(2237,9187491944945446731924),(2238,77075994671426125643939976),(2239,8560226109437932273733),(2241,136354475008087),(2242,5571488736138276520001),(2244,9408956469816805499012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755731,get4 s2755731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e2021d16f1221 0x263c47c89bd1472 0x23e470e80428147 0x2d5c08c912e8087) (w 0xf5c0f182911222 0xbbc47c83b515f2 0x169c02189dd0be2 0x23c35d82630146)) (q (w 0x3c47c82ef131e 0x3f32021c03f13b6 0x2774068c1550c06 0x1ef653689108993) (w 0x23243c6839f07b9 0x55430189ed10ca 0x1d2c637891103d6 0x1b4417784ed13ba))) (q (q (w 0x15cc3c883da8f93 0x1ef4380895906ee 0x5b427685290a0a 0x15ce0aa82ef0226) (w 0x5542b981eb0f79 0x398437787c91e0a 0xbbc08984ed228a 0x135c39045738d76)) (q (w 0x105402f88a28f23 0x17c44fc8bcb0c3e 0x29544ff887702aa 0x15c42d3850d10a2) (w 0x263c35d8573137a 0x276c27685290a0a 0x10c089816d007e 0x18244b1403f801e)))) (q (q (q (w 0xfe7b1803e8087 0x3c4a2b9c39f0785 0xddc1ef47bd90ee 0x134438447c983c6) (w 0x106420b90029147 0x129c1568d78963f 0x1fc446481df0f16 0x27b423d886710ca)) (q (w 0x17bc2768b4f1d02 0x45fa5a7c3a91a3e 0x165c2e485090f8e 0x37e61f991508a13) (w 0x1cac393830d054d 0x5d2153c2fb1bf2 0x55c3e9885f220a 0xc361658dcc82eb))) (q (q (w 0x17542f2911f1881 0x3c6fcc1191222 0x3392791c9bd007e 0x180c12f89dd065e) (w 0x43c44b78afb0066 0x23c35d90f309c2 0xfc2f2864b131e 0x258a7e8c9bd11f2)) (q (w 0x263a801c5c10ba2 0x17c47e84f2d9e5a 0x79407d801c9fa3 0x26f400781191222) (w 0x3304287401d91f2 0x13b44f6885f14aa 0x23e47e889bd003a 0x263c51c8c6a803b))))) (q (q (q (q (w 0x3a5c4884c6b937a 0x3a5e7c9898e9983 0x23e44de801d029a 0x27fc88e401d801e) (w 0x450c276850f10a2 0x23e4831c98f1f27 0x7600e89bd1fa2 0x1dfc879c6e304e9)) (q (w 0x25941af8b4ea1f3 0x27740078975169f 0x1bbc58f8a2aa20b 0x44f467b8f53139e) (w 0x15dc89a511792ea 0x142489e911715a6 0x218c52a88911af6 0x13b429489ed10be))) (q (q (w 0x244408d8107007e 0x273c35d800f0232 0x33dc899911799ee 0x3ffc042856d2233) (w 0x3e2c719815d12de 0x1d5430d85290a0a 0x244407d9105007e 0x263a2b6c00f0232)) (q (w 0x1d5430d85292232 0x15b40bf9105007e 0x10f457d456d82c2 0x63c01f86bb222e) (w 0x3ec30d898f011e 0x10f6882856d16ae 0x44cc7a9911508a5 0x58435d8cf7227a)))) (q (q (q (w 0x44fc04787550a52 0x143c4c783f1011e 0x28fc42f859714aa 0xfc88284ed13da) (w 0x1c8c488456d887a 0x273a21ec43d0ada 0x2d7c660456d9efe 0x13b44f6885f14aa)) (q (w 0xfc007843d12ae 0x10f600e8fd111f2 0x67441187ed03b9 0x1f7405e8d910e47) (w 0x347c3d487a3100a 0xea40ad835f06aa 0x25d40f088d912ca 0x41c4ee91291222))) (q (q (w 0x3ec660cf8b0236 0x186c29485051c67 0xef27c5c00f029a 0x1d644eb833304da) (w 0x34ac2cb877b0e6a 0x3e2c4b283a906a6 0x53401f800f13ba 0xe4c6d04f8b877e)) (q (w 0x3c08c891116ae 0x3ffe7c5814d007e 0x89c2868853196d 0x2c0c13085970dde) (w 0x263c04786bb227a 0x1b8c173914d139e 0x53401f84ed16ae 0x273a429cfff1f16)))))) (q (q (q (q (q (w 0x89c11986ef196e 0xbbc58386bb0e3e 0x263c30f808f0986 0x214452a8ae110ee) (w 0x45bc4888b5f0b52 0x10f4429895709da 0x23e40078fd1003a 0x1ba48be8a70803b)) (q (w 0x3444569832d065e 0x21410b860313ba 0x10f64e385e512de 0x214e1f8859722c5) (w 0x14bc04d809f163d 0x39c4ff89cf0372 0x216c42887050fd6 0x17042e8850d12c6))) (q (q (w 0x34441368f550b2e 0x27743aa8b571666 0x23641b086030bf6 0x3cb40f281ef1222) (w 0x23e44ba800f09da 0x3c8c21e85e5007e 0x26f401f801d11f2 0x6d4533850c81cf)) (q (w 0x3d541b081d30b2e 0x45b4688826d1222 0x5342f2875516ae 0x39c2768df91882) (w 0x39e4de803f001e 0x10f670487311555 0x26f408c89110baa 0x28fc2cb843c94cf)))) (q (q (q (w 0x23e44b7821714ce 0x28fc429850e94cf 0x27b442f8a551d2e 0x23e44de8a6709da) (w 0x10f410889d690a7 0x263a21ec6db0eee 0x134438b84b90882 0x10f42e085d112c6)) (q (w 0x214c0a686af0db6 0x3c07389bd11f2 0x39e01f801d138e 0x26f4073912d12ad) (w 0x17c4073c8f9007e 0x3fec0a68e32887b 0xd4c54685971c2e 0x14143c089650752))) (q (q (w 0xfc00784ed0a52 0x39c30d801d138e 0x4552429c8f9087a 0x8b44b782b5010a) (w 0xe4c5a48b571ea6 0x299e569913493af 0x29c43bd86e90b92 0x2d5a4ebc75513ae)) (q (w 0x130c57d89ed029a 0x27fc43b861f0d5e 0x2d7c2d4885114aa 0x214c4ee89d71222) (w 0xfc00784ed0a52 0x186c00e89c711f2 0x403221ec43d01ce 0x187c26186af05de))))) (q (q (q (q (w 0x16a452a85f110ee 0x13b48b7891116be 0x39c21e895710a7 0x3c47c801d138e) (w 0x1804134401d807e 0x295428790210bf6 0x5540b98bd70fa6 0xfc3b184ed035e)) (q (w 0x3c00e811312ea 0x284c2f28d6481cf 0x1d5455d89ff1d22 0x27743e987d10b2e) (w 0x5540688e7b1546 0xfc27680e71222 0x3c00e811302da 0x9a64aa827481cf))) (q (q (w 0x74089914b01cd 0x451c18e40e7801e 0x10f655d8a551a1a 0x179430190dd13b9) (w 0x44c01f81551f9a 0x39c4ab800f003a 0x768a783d6801f 0x3daa01fc2ef0dc6)) (q (w 0xfc3bf49558eaa 0x187630e90c093af 0x2ac2551cb490ef5 0xf7c555c3d90562) (w 0x31061c58f8c9607 0x2d7a561cac30a19 0x2fda6fcc81b15b2 0x186c6f14bf78d4a)))) (q (q (q (w 0x2aac6324e338a0a 0x1d0a555c1eb0baa 0x319629487411c66 0x28e2719cc1511e1) (w 0x262274bc74318ca 0x1d043a1856b0d3e 0x20260cd88089e47 0x3cb634f86ab1385)) (q (w 0x241a7b5cf231d2d 0x3e2e3a1856b22ce 0x20227e8ce970232 0xfcc0ac8b1f0ea2) (w 0x248c5a5907d1013 0x215c44387430ad6 0x2d7c5f98a3f10a2 0x13b43228f8b0b52))) (q (q (w 0x261a7c5c5ef1ec6 0x3e2c3a1856b0d56 0x3dac74b83110e82 0x28e43a14e979fa2) (w 0x251a74bce971ed7 0x3e2e47187430ad6 0x37844744e979d2e 0x2c24388833e9fa3)) (q (w 0x1d042b58993120e 0x161c72247118e86 0x29c47bb8a3b0bbe 0xec43874e458eaa) (w 0x264c7228ffb8712 0x1d0c3a08e050ad6 0x3f4438881af0a0a 0x12f468847119d2e))))))) (q (q (q (q (q (q (w 0x3eaa688c7550f2a 0x39161c98b4915a6 0x2a02388c7111f15 0x313a74bc7431ace) (w 0x3a5c5408187182a 0x1c447b18fd10e86 0x313c3198d128e23 0x1c447e14a81870a)) (q (w 0x1d0c6f187408e23 0x3a5e07483349bc7 0x36bc13681450476 0x1e246188d130386) (w 0xe1417f8d67189e 0x1c440b68c649b5f 0x1cae3958aca98cb 0x3e2260ecc1d13d9))) (q (q (w 0xb746214f8b8d4a 0x3eae1a9831c9887 0x30727ffc1131f99 0x310e62181550c06) (w 0x14a42828de10ade 0x40363a1811302da 0x403449485651245 0x1a943a0500d8e86)) (q (w 0x44165408742a183 0x15bc86086b11b5d 0x36be3a087431276 0x359c480838b1555) (w 0x310a480c0fb021a 0x240648087430aca 0x30c472a8219229d 0xbfc6b38d6f1502)))) (q (q (q (w 0x24043a1891b070a 0x1414632900d1b5e 0x1c440b68f630a52 0x2aae08680d09203) (w 0x215c3db88871149 0x21547284c3190b6 0x37bc32a4c438662 0x2064618888716be)) (q (w 0x8147dc831d0da2 0x1c3e1da870e9bdf 0x39564e08c5b1325 0x30c43ed912321a1) (w 0x1b442cb850d10b6 0x44c2768a711476 0xcdc0a68ffea01b 0x3d4c2f28cd50576))) (q (q (w 0x40341c490dd076a 0x312c4c94e559caa 0x17948104fff9382 0x437431782e8a01b) (w 0x1d043588fe92183 0x141472a8fff0e86 0x2404388816d0a52 0x44144a046b198ca)) (q (w 0x3ffa72ac70f1382 0x1d0c6d78e552182 0x5b47b185290a0a 0x1ac463289010e22) (w 0xc5c17b8cb08d63 0x165c51d835319aa 0x295455d84ed0a1a 0x23fc08681730fa6))))) (q (q (q (q (w 0x24a43aa81551882 0x18cc60b8a809883 0x310448d8a450e86 0x319435889331252) (w 0x1ac63888f631202 0x1edc4f986d11149 0x165c433885f0efe 0x1c462768a3f0a5a)) (q (w 0xc72480cc310a19 0x27b41a988670f6e 0x2292522c2050e22 0x251a56ec31d15ba) (w 0x1ac47e14c1798b6 0x1d0c2b5898a8d63 0x1ac429485051bc6 0x15944c54c418c36))) (q (q (w 0x1ac462089bb0e86 0x26ee37d868c8d63 0xec2620cdf90639 0x3b243584c658dc6) (w 0x36be3ab877a8d63 0x248a6fcc6e315a5 0x1c7a72ac8df0ad6 0x1f1c6b88ec98df6)) (q (w 0x3ffe3ab875912c6 0x258c3e386fb0e2d 0x3d0c7ff8ea4a183 0x1b6c332866707fa) (w 0x258a752c69b0c8e 0x1a40114f438b0e 0x236441d83f50136 0x307c30f81ed0942)))) (q (q (q (w 0x28fc023887702b2 0x16a45f9885b14aa 0x459c488811916be 0x8e2f8820509da) (w 0x3dfa034c5a9225d 0x44164ee90d1876a 0x273c47c83110046 0x4456358800f125e)) (q (w 0x5ec19a823912ed 0x359c17f8135024a 0x3c88a893f189e 0x192c35889cf11f2) (w 0x445e86d8910a22b 0x26f488cc1f1183d 0x1ac488a911d91f2 0x3bd677a914ea22b))) (q (q (w 0x263c007830b1d49 0x1ac44e79115138e 0x78c0988c94a23f 0x306c58e8274992b) (w 0xe141ec83df0562 0x19941fe900ea25b 0xe1464a900f8db6 0x263c34d911f127e)) (q (w 0x271c32388f90a0a 0x186c35889cf222a 0xf6477a83dea23f 0x453c64e8c5e9deb) (w 0x191c77a838919aa 0x26f40f8898f0d36 0x271c88f8c5f91f2 0x327635889cf222a)))))) (q (q (q (q (q (w 0x20ec22d845f0c39 0x98222dc11b122e 0x24bc177808f0466 0x327434883110046) (w 0x1ac44c789cf11f2 0x271c4298ea48047 0xc2c4e788f90046 0x1ac488e86b1131e)) (q (w 0x3dfc63287188047 0x277422fce0d0df2 0x273c64e86910046 0x44b462740238d62) (w 0x61c0c28f208c3b 0x1414429cd6701f6 0x319664a89110b52 0x187277ac647201d))) (q (q (w 0x325430d8ef518ca 0x7230ec505070a 0x187404782ef15ee 0x317c627461d870a) (w 0x18744de80a303e2 0x1876348898f11f2 0x187630e8da513b9 0x19a262fc07b12ed)) (q (w 0x3272632c405043a 0x8c49f89cf0c3a 0x130c57d40238d62 0x1e8426787208c3b) (w 0x19943ab8d7107fa 0x29fc13047a18cce 0x2c7439887a0992b 0x2f7a3d0c6db1922)))) (q (q (q (w 0x18745ab4c9d8e0e 0x28fc43b814d0c3e 0x2754011461d94aa 0xfd440440238d62) (w 0x16a45658851147e 0x244408c8b5f17e6 0x81488e85ef22ce 0x24bc47c831109da)) (q (w 0x202632289d5001e 0x7c42cb88531379 0x202449f8c4f1a26 0x275400788f90a0a) (w 0x214e4c787a1138e 0x214c77ac70f13b9 0x271c4048ef490a7 0x20264c788530d5a))) (q (q (w 0x1d5c20a87c708a1 0x61428e8a23102e 0x359c6dc80fb030e 0x36942cb89bd13ba) (w 0x313c6898d7103e2 0x1ab4404893f079e 0x3c4c788f910a6 0x1e844e3480993aa)) (q (w 0x3cd240bc6910d26 0x295443b861f007e 0x16a42f884ed16be 0x214e1778b091222) (w 0x214c49f8af7229d 0x23c05182ef07ae 0x205c49788f9131e 0x263c01188090d22))))) (q (q (q (q (w 0x131c61240a38d62 0x307c0f6861f11b2 0x295420b87eb10ee 0x16a45af8bf310b6) (w 0xc44276911d0bde 0xa7c4ea811911f2 0x26f403483369013 0x3d4c2f281f10576)) (q (w 0x27741d890dd05d2 0xe241a980231012 0x244408c8cd511f2 0x28c1c2893f0716) (w 0x27c61240238d62 0x452c4de40698372 0x202608980d08147 0x1d645ec48178046))) (q (q (w 0x143469288a490a7 0x229655d8a5513e6 0x1ac44e788172209 0x2774350845e95ef) (w 0x2c264aa89dc88bf 0x2bbc20f85711e6d 0x1f1c7ff89630ef2 0x45cc7de86a11f52)) (q (w 0x3440b685290a0a 0x15c635880230c96 0x263c4e3869b0f41 0x273c4c785710d62) (w 0x15c63588af7127e 0x44c2577c15517ad 0x117a57bcd130b2e 0x1ac44e7898f0ae2)))) (q (q (q (w 0x15c68a7833088bf 0xe141c58b8101a1 0x3096011845f17e7 0x33541c483b11939) (w 0x327461289dc993b 0x117e35889cf08be 0x8c404c809127d 0x165c51d4c258d62)) (q (w 0x43742f28155147e 0x24fc61289dd0226 0x1e82612c6b10046 0x8f457b87a18d5a) (w 0x30943018023217a 0xed46588c7095ef 0x2774337823d05fe 0x2bde3588c2515ee))) (q (q (w 0x453a612c1132041 0xbbc1eb8c9d9f5a 0x24bc40b893f1acf 0x24bc58486b115ee) (w 0x8c0b6852915ee 0x117c358898f0d62 0x205e27090ac88bf 0x2bde22f8bf30045)) (q (w 0x2bdc4ee900d21b9 0xe141c580231702 0x4362011c6b108be 0x366a22fcead05f6) (w 0x1340494af78e6a 0x1c005883c9613 0x55470b4bf3801a 0x8b48b24f218b2e)))))))) (q (q (q (q (q (q (q (w 0x3ffe5d9831c9e6b 0xf5c807cb1d1ae1 0x35bc1c28219229e 0x26ee20f89baa043) (w 0x1edc686864f0639 0x4532327c86710be 0x1ac44ab50ad8dc6 0x133c76440238046)) (q (w 0x14ac20a8f368d63 0x2294162885f0e42 0xea408c836114ee 0x436c27089110c06) (w 0x24fc47c89bd040a 0x13b42828a390e8a 0x40146994ec98046 0x42f637e86fb04ea))) (q (q (w 0x1ac43fd822721d5 0x1954802888b1376 0x2d8439886430ef6 0x2fdc36886e3217a) (w 0x40143988fbaa1b3 0x43647ddc77f0ef2 0x2384102912911ba 0x107c5b5500597ee)) (q (w 0x2dae3ab877312c6 0x89c16286431809 0x26ec20f86b10d0e 0x1dec2e489630df6) (w 0x190e55f86d116d6 0x43063bf85c92181 0x44a44888abf0c86 0x3b24802893f040a)))) (q (q (q (w 0x1be43718f529d93 0x2fdc47e900594e2 0x190c7c085dea1b3 0x29c43bd85872002) (w 0x8143aa8c9b0df2 0x3b2486c893f13ba 0x56c22d46438a0a 0x385c3dc83a9020e)) (q (w 0x1cc43bd85971b8e 0x19bc27690bd16c2 0x23742f788f50622 0x3e2c47780232252) (w 0x1b8c7dd445b97ee 0x23bc89488dd08b6 0x116e5fb8f8b11c2 0x258c3ac85c90ef5))) (q (q (w 0x2afc37e86fb04ea 0x1424824885a91bb 0xb1415782f50116 0x258c38f89bb083e) (w 0x2dac3bd85c90f8e 0x2afc1df86e311ba 0x44a44888abf2182 0x1c82284c02309da)) (q (w 0x14ac16284151e6e 0x4641b0864f14ee 0x436c48886030752 0x142451c89bd09c2) (w 0x116c49f88f9040a 0x190c01184ed0a0a 0x436480289dc88b7 0x1bf413a445b88b6))))) (q (q (q (q (w 0x1b8c398875916c2 0x1424790877a8a13 0x1bbc524464389da 0x165c398874916c2) (w 0x17bc321877f0ef2 0x190c88580d08c87 0x193e404816d1f16 0x202637c86fb1099)) (q (w 0x2bba426c6f91ea5 0x23762cb84ed0226 0x1dec46e884d1281 0x236a426c6e30a12) (w 0x135c3ed8fb51ee6 0x1bf4404885b04ea 0x1d640898b610a1a 0x25042cb87310eae))) (q (q (w 0x2134538877f0ef2 0x165c577480989da 0x277408987550ef6 0x116c3278809127e) (w 0xd847db445b89da 0x193e2cb90d30a1a 0x1cc43ac8db521f1 0x1d044c748098ef6)) (q (w 0x2cda22dc45b109b 0x40144e548dd8d3e 0x3e2c47889b70c86 0x237422d89c717ee) (w 0x206c3ec8bce88b7 0x44c470c31d0c87 0xa3438c48f5840a 0x1be47a98aef8dc6)))) (q (q (q (w 0x2d864b28022966f 0x22c7b84b6b86a6 0xb4c35888d90192 0xea408c8a77058a) (w 0x436c45589112046 0xd4c46e83bf137a 0x27744b288f9127e 0x24fc10288f5166e)) (q (w 0xd4c46e80231852 0x23d43a089c691eb 0x237442688dd08b6 0x2cc4156872288b7) (w 0x36cc40287df1b9e 0x347c0ad87a90002 0x25945a7835f06aa 0x46c89485ef0752))) (q (q (w 0x21c62f42ad820e 0x21361a989648e47 0x1c6247ac6fb1d19 0x2f2418c4bf7855e) (w 0x1b8c3858f5298bf 0x264c746ca710e17 0x15944e04ec98d6e 0x15944dc49c19326)) (q (w 0x3b2676487409e43 0x14327b8c1131b8d 0xc444448ad9055a 0x222627685ef1ee2) (w 0x1edc443909b213d 0x2b0c42d885705f6 0x2b2c1f983f50a1a 0x44c27682050c8a)))))) (q (q (q (q (q (w 0xbe47fa4f818d26 0x1edc45390bf05f6 0x9d44458881053e 0x1b8c3a487590caa) (w 0x1dec0ba83f50da2 0x193c4528acb0efe 0x23140a68d9a8c9f 0x17bc27688a50e22)) (q (w 0x1b443bc82ad0e6a 0x25744c588890caa 0x8c4c48645040a 0x3ebc48b82a68e23) (w 0x27fc453804913c2 0x195444588810ff6 0x1dfc3bd86d10e92 0x13b438885970b32))) (q (q (w 0x8144ae898b0046 0x193a153c9890c8a 0x261470288e90226 0x26241028645054e) (w 0x1adc4c5895d130e 0x116c27687410d22 0x24da153c0231d92 0xa9e153864f9bc2)) (q (w 0x391448381191bdd 0x1adc4c389930eaa 0xd4c27687410d22 0x222634991008e23) (w 0x2222453cf211311 0x3ee440c86d1110e 0x26da48bc205063a 0x44c45389171072)))) (q (q (q (w 0x1d0c4e08a390eaa 0xd4c22d84ed0e22 0x1c0c38b4711854e 0x270615d8bf69073) (w 0x53419c839f14ed 0xe540d785bb148a 0x370c1248277044e 0x1ea4438889d1b66)) (q (w 0xbe47c0909b0d8a 0x1e7c443817505f6 0xf841fa8eaf13fe 0x1d6440988191576) (w 0xc7456587350e92 0x8143498645122e 0xd4c1df876309da 0x26da124c1130046))) (q (q (w 0x229c12489870aca 0x1c445b587431472 0x2f22124c2a708b6 0x16ee1e382a79182) (w 0x1e5a124c2490c9d 0x3d4c56986ff1e86 0x29c43bd86e30dc2 0x56403746c58eaa)) (q (w 0x1c464ea835f06aa 0x2b644448d250a19 0xc7440c881b110e 0xfd402489ed0e22) (w 0x229456587f510be 0x1a4c102802309da 0x92436247118c8a 0x244408c8c4090e3))))) (q (q (q (q (w 0x13b443883531c8a 0x92449f89c7040a 0x2f3c45287d290e3 0x6d2453c4ed0226) (w 0x18dc3f491110b2e 0x1794300881b0092 0x1fd442f83f507e6 0x22945658711063a)) (q (w 0x436c488811906c2 0x13b445388f91472 0x814011897513aa 0x263c27086450d26) (w 0x46448b4711937a 0x1c441a98e451222 0x13b44ee875510e2 0x271c22d89cf127e))) (q (q (w 0x217c82f47118492 0x2b2c7fe81570b4a 0x44c7e68f71114a 0x1914349820509da) (w 0x221c6a9888890e3 0xc6456188190b32 0xd7c1aa806f05f6 0x81456583f307ea)) (q (w 0x27845b086930c8a 0x1fd442f888f06e6 0x1d8c27688a5148a 0x8c43886450d26) (w 0x275401182ad0bde 0x36cc602406f92ea 0xd5417d87a91a1e 0x1edc18e90bf1776)))) (q (q (q (w 0x1dfc36888891116 0xfd43b18f810b2e 0x217c02486451596 0x8c45287f5040a) (w 0x1f8a024c69309da 0x56458f85a10ea2 0x180c1b08a450a56 0x12447c90db1222)) (q (w 0x2b2c42f83f507e6 0x25d44ea84ed114a 0x1a4c1028023131e 0x23e2024c9bd0c8a) (w 0xab60898119222e 0x263c03789bd0092 0x1be1698a768093 0x2a1c0f783a911b2))) (q (q (w 0x14342cb80d111f2 0x13b418e881b15b2 0xd4c1028023131e 0x1c440248b6b137a) (w 0x24fc4e3845b139e 0x2dac4de82ad0492 0x263c49f87110092 0x116c12489cf138e)) (q (w 0x92614587208093 0xab682186670886 0x3f2435586471c96 0x1aac3238e4b0e8a) (w 0x1aac156866486e7 0x110e60a8048855b 0x15dc17d847f163d 0x3ba45348a410a16))))))) (q (q (q (q (q (q (w 0x19b47ac83f10bbe 0x24440fe8203139e 0x3ee42cb8353166e 0x1d547958a711c8a) (w 0x275436d84ed0a0a 0x17c430d86ad12ea 0x410c124866688b7 0x1de42e487310f8e)) (q (w 0x92635686db0efe 0x27748948911109a 0x116e49f802308b6 0x142e821828b0ccd) (w 0xa341ca83451ca1 0x191c7048c910baa 0xad428587310e72 0x26f440b84e10e2e))) (q (q (w 0x1c464c786ad0db6 0xd4c722896513b9 0x116c08c89110492 0x24fc01183bf0e22) (w 0x1260248443131e 0x9263ab85c90ef9 0x1adc39f91531ca9 0x316c494891b1246)) (q (w 0x126024892f1246 0x1e1c3c183a317f5 0x116e6da82748887 0x1032388c7310eb2) (w 0x1cc433286671f8a 0x103635586db1922 0x1e1e7a987071691 0x1e1a383c7071ea5)))) (q (q (q (w 0x1b46ca47878726 0x1b9c2ee87768fc7 0x2296401908690e3 0x229e0ab80651839) (w 0x190248bc06502ed 0xe5248dc56903ca 0x44ec5e34a41868a 0x2b424e4a458dd2)) (q (w 0x1b9c1fe85dd09b2 0x10e021863a9587 0x2efa2b9c82d0ae5 0xa9c5b84b37825e) (w 0x2de24d80b6854f 0x3f82441c54d1105 0x152c5fe4b618c22 0x2efe17f8f5e96d7))) (q (q (w 0x3d625e3c5452099 0x1a844dd4bf78d5a 0x2d2e3498b4a9377 0x23d25fec54b208d) (w 0xf9468248f58d42 0x307613f8d74980b 0x20c2523c4f3148d 0xf8c41d483187c2)) (q (w 0x4760aa811c9077 0x2e0a284c69f0a11 0xf845a04b838b6a 0xfe61f183f89683) (w 0x3a8a58fc3e3163d 0x146c28c4c41902e 0x34162798ffc8a33 0x3e5a446c6931119))))) (q (q (q (q (w 0x1a8c0fd4d2585da 0x354e1f190b083f7 0x2fa254dc3911535 0x134c6924be986de) (w 0x35d60aa8e809a4b 0x264a6cdc38b2069 0x1ba45384dc39bc2 0x39446ee8cc715a6)) (q (w 0x1246e182ff1962 0x10542274cb19852 0x128441d4dc387e2 0x21ec6af8be10c4a) (w 0x231c46487db10c2 0x235a41dc5ef1196 0x189458f84c301ae 0x21ec6af8be119b2))) (q (q (w 0x232441d87db10c2 0x1cf457b88cb118e 0xa2c14a82490a06 0x14a4324878919da) (w 0x347c02a804f0bde 0x2ce45ca89e7073e 0x14140b68009028a 0x1e0401183bf1986)) (q (w 0xbfc19a823b0006 0xe7c3fb8c151966 0x3f340a6815113ce 0x51601185ef114e) (w 0x42bc6f08a57120d 0x344a0a2c1451fa2 0x3daa281c3910baa 0x124614814501a2)))) (q (q (q (w 0x39f446f41459962 0x32c40a2892301a2 0x1d6487941459ec6 0x2d243c4c77b0efe) (w 0x133c381871e9077 0x235e2ea883a914f 0x19e2658cef71025 0xe9c7054679963e)) (q (w 0x17bc5f087b510ca 0x277420a88950dde 0x33e44b986950d12 0x8f44ea866f0466) (w 0x28c47c46958d22 0x132447c40a3828a 0x34447c44c9828a 0x403467240d1828a))) (q (q (w 0x2bec06889dd15a6 0x8c073869109c2 0x23e402480a313aa 0x28e0a2898f028a) (w 0x455c34a86831659 0x3464c786910466 0x143c5a383f5163d 0x23144638a5510c2)) (q (w 0x3444e78bfb0f16 0x25d45a7814d02b2 0x34141d489d501ce 0x16944b2835506be) (w 0x277430184ed1b8e 0x514011893f137a 0x12405190630092 0x3460a289dd0c06)))))) (q (q (q (q (q (w 0x34ac1a985971519 0xea430189bd12ca 0x8c4ee80d1138e 0x4212068c145127e) (w 0x1a747a381fb0972 0x28c301906283f7 0x3440a289dd0092 0x1a0e72286c481a3)) (q (w 0x24442d4861d16bd 0x1a4449f84ed0d06 0x26f42f889d501ce 0x34402481450046) (w 0x10d402c8b568c3b 0x13842208cf715f6 0x1a444c78d9f011e 0x28c07380d10c3a))) (q (q (w 0x5144ea85290092 0x295c48840a38046 0x5144ee80a3215e 0x3460a289bd0992) (w 0x25dc20a807b08ad 0x27fc09281350a56 0x14340a688511df6 0x143a073c4ed147e)) (q (w 0x27fc52a852b1b86 0xb4c1e18823104a 0x344c0f7835311b2 0x13b40738597150e) (w 0x159c27080a30046 0x39e7c98145125e 0x2b24610847704a1 0x225c22883f10826)))) (q (q (q (w 0x25dc20a879d00f6 0x49409a852b20fa 0x215c77d89ff110e 0x5340ac815b10a2) (w 0x13b42828a3f0a1a 0x413a128c64b12ea 0x27cc7fb852d20fa 0xf0c411882513fe)) (q (w 0x7bc1a988d905a6 0x16845438d1308c2 0x304412885970b66 0x1a4435089cf0c8a) (w 0xea47c9892f01ce 0x42bc2b389110c06 0x13b43b1864b0992 0x2774011897513aa))) (q (q (w 0x1384051814505fe 0x1cc47bd40e781a2 0x2ce458e8c9104ea 0x1b6c3568717056a) (w 0x138407389c7102e 0x263c06880a3028a 0x86465a40d1828a 0x39e17f8c910642)) (q (w 0x94626a84cd000d 0x368c362910d1ea5 0x13262768dc68883 0x514051844101a1) (w 0x34655d8c5e8147 0x14ca0a2c2030631 0xb4c20a83c310ba 0x7bc01988d908a2))))) (q (q (q (q (w 0x2edc631832506a6 0xbfc4978087026a 0x209450e80d08b67 0x147422840d19046) (w 0x10a34ac1930c3b 0x183c6ff404384aa 0x263c63580432006 0xa9c1e34043937a)) (q (w 0x1a760278452854f 0x378a42bc06d1785 0x39f442ec5050a52 0x21d45e98906912b) (w 0x13b44c9852d13fe 0x8c1df8cc3029a 0x3ec8578529136a 0x22540518049130a))) (q (q (w 0x431c135485d90ba 0xf2c1e382c7059a 0x456441588c90752 0x1d8c47c8113021a) (w 0x17bc49789d50146 0x34fc853426b8046 0x287402387a90752 0x21d43dc8e17105a)) (q (w 0x2f4c2d4835310fe 0x24441918117020a 0x3ec27690af05fe 0x17bc4ba89d50146) (w 0x277413580490046 0x41642e89bd125e 0x5dc08bc05f08a5 0x21761be83ce84d7)))) (q (q (q (w 0x12444acc151bb9 0x11040244973820a 0x4622082c973020a 0x25ce17f8bbf1772) (w 0x88203fc07f0315 0x2d147f98bb9185a 0x28c07d852905fe 0xa540d64a578092)) (q (w 0x3ef43bf8d730eb2 0x2b265da88e8835b 0x30540828e0514ad 0x3d54158871e94af) (w 0x1a7c62e86290c5a 0x1d5464d8f7f0df2 0x12444a8a568c5b 0x241c08c893694af))) (q (q (w 0x17540d68aae95f7 0x41405180fb0722 0x377402441ad8092 0x41430d8a36955f) (w 0x295c05181ad22e6 0x8840a685b2963b 0xbfc1928bb91df6 0x263c27086030752)) (q (w 0x12408280fb09da 0x8c05181ad22e6 0x2c7452b8aaf13ba 0x16ce0aa8b2e835b) (w 0x45cc0898d3d127d 0x295c08280a311f2 0x2ce40734aaf835a 0x138438b896f056a))))))))) (q (q (q (q (q (q (q (q (w 0x263c356881712ce 0x2abc0d681050db6 0x3d8c024c04914ae 0x464341891081cf) (w 0x3302082c0e70146 0x3ec2828529029a 0x17bc08988f913aa 0x27745a789bd13ba)) (q (w 0x1240118975020a 0x28c49f89bd13aa 0x2b3c8b9402381ce 0x41607380a301f6) (w 0x2ce4890822d04c1 0x4140478ab506fa 0x3c34880a301f6 0x3e4c789d50092))) (q (q (w 0x1a011c02301ce 0x22b448841058dd6 0x3ec02480230232 0x39c051811311f2) (w 0x39c00780e7127e 0x8e1d4878a801f 0x2b4a024c7390665 0xfe2051cf7f215a)) (q (w 0xe7c3c540e78942 0x1a3439c86ef0672 0x14b420a814d0d16 0x17bc4ff8a1d168e) (w 0x2ce46998274835b 0x3400383ee86fb 0x1cc43bd43f98016 0x277459489a48d07)))) (q (q (q (w 0x26f459489968dd7 0x295e12283cc915b 0x3dcc66c880b0c49 0x28743ec887b1b0a) (w 0x2abe18c88131036 0x24bc4e38acf840a 0x249258ec9d5127e 0x157c4cc899d159e)) (q (w 0x1b12516c73f145a 0x1be4569874115de 0xd844b24acf9efe 0x2cbe1d482a695df) (w 0x20244e283530bca 0x3e2c4d0893f0b9a 0x23e451a873e969f 0x2f3c0aa8a10976b))) (q (q (w 0x1bac2f78bb51787 0x2f4e00786a1159e 0xf942798a2d1639 0x17bc5e9872d0e4a) (w 0x1a8456786eb176a 0x1b446c4a2d801e 0x28b45a788ac963b 0x3c3508acf0dd6)) (q (w 0xc740d688128dd7 0x202441d8353046e 0x1f3c07341ad8bb6 0x5d45a38cd90c4a) (w 0x206c55d89ff10f6 0x241c1b0831d1026 0x26042f7866f035a 0x2aba073c98b001e))))) (q (q (q (q (w 0x39c396872509e6 0x248c4c3898b040a 0x39e2f7893712ba 0x27c43c18d85113d) (w 0x21fc4658cd91aee 0x264a0bac3e50e4a 0x2612073cacf01ce 0x263c4c081ad9e7e)) (q (w 0x22b61028be2913f 0x39e073800f113d 0x81455d89f315b9 0x1bac46e80e6913f) (w 0x5ca073c6eb11d2 0x3441e546eb9422 0x5446c9831881a3 0x2b5c85f4a1185f6))) (q (q (w 0x1ea41d39087220e 0x1942f78a1101a2 0x54437540d180d6 0x421c15346eb89ea) (w 0x11be55d846e945b 0x2abe4d08f8b132d 0x191c62e86db0559 0x3c247c7856e855b)) (q (w 0xab456bcc5d0db6 0x2aba156c5290c36 0xdca557c6991652 0x1b6c7848ad71e7e) (w 0x14a41568aaf0d32 0x258a156c0e7001e 0x1a6c52c437389f2 0x263c00789a10c8e)))) (q (q (q (w 0x2aca073c0e7055a 0x3442156c12b09f6 0x227c3d84699876a 0x24e4613893a94b3) (w 0x18944f281729273 0x3a5249dc5f102aa 0x1bf438f49e58bb6 0xd4c2cb8808955f)) (q (w 0x2aec43f831d0c42 0x23745e787d30fb6 0x2f7256bc2050be2 0x142c38c88a1080e) (w 0x1a5c36d85750cca 0x271a285c6471d4a 0x2684294850b15ae 0x24bc47c893f001e))) (q (q (w 0xbc293450b8c36 0x2b762058a7515af 0x30a4073850b12ad 0x33541ea8aae8a17) (w 0x13847cc86a11012 0x26844c78aaf8b9a 0x255c28589bd001e 0x4142073c0e71852)) (q (w 0x15647e3450b8956 0x191c34d8b209653 0x39d40a185208d37 0x2d3e3ab84f917da) (w 0x17bc29684f302e9 0x27fc051895713ba 0x5540b987d10fb6 0x28e073866f1ec6)))))) (q (q (q (q (q (w 0x5d62e285d712c5 0x2ed618b872d1785 0x26f25e9c2b104e9 0x28e07380a31ec6) (w 0x27fc50e86ef14d5 0x189420a88750d1a 0x1dea346c5ef116e 0x34e44b145098a12)) (q (w 0x2ed25eec7330eae 0x2ed60b987d31576 0x27725f0c2331931 0x1dec51d87491816) (w 0x2f8e00789a10b9a 0x1d543cb85e51769 0x3d346e589dd073e 0x28744158be306a6))) (q (q (w 0x5545e787d10fb2 0x28c353893f12ae 0xfc39040a381ce 0x277434684c305de) (w 0x1a9c119852912aa 0x1d43238be08d1b 0x7dc64a8f35011a 0xe241bc8cd507aa)) (q (w 0x8cc643868d0716 0x1a8c29486a7137a 0x3cd466a468d82aa 0x202417781fb0712) (w 0x1a3435185cd155e 0x3c29486a71342 0x44e2051c0e70146 0x9d20fdc5c50bae)))) (q (q (q (w 0xd94402468d8522 0x122c207480986ae 0x1b847758d3892ab 0x302c3018e14955f) (w 0x2f8e17c831697c3 0xe7c34787390661 0x29ac4f884150dde 0x27fc50e852d0a62)) (q (w 0x28c7b188f89843 0x3a6c0a140a381ce 0x396c293873309f6 0x39e20085590b9a) (w 0xf3262ec12b12ed 0x317e1af831d04f2 0x1862551c5db1545 0x27144dd8ab309f2))) (q (q (w 0xfa2635c5cd0ab2 0x102c203800b001a 0x102e11b883a880f 0x20ec11b8c6b131d) (w 0x24442e687810a52 0x26f405180fb0216 0x3082635c00f1342 0x41042904c9582aa)) (q (w 0x1c7a64cc73b1412 0x326419882b111ba 0x325443a86250986 0x176c205883b0dfa) (w 0x42c07d85291222 0x31ac2f7861b0146 0x2c0a158c00f1342 0x55c48b440b83d6))))) (q (q (q (q (w 0xac6158893e922f 0x2d1a205c38b0815 0xfaa1f1c3e307ca 0x1484213840309f6) (w 0x1a942af845708b2 0x13ec64983ec87cb 0x1484293802b0e6e 0xf96352855f07ca)) (q (w 0x2792158cc290561 0x14262ed838b0a12 0x13ec21b90b307d9 0x14841f284030e6e) (w 0x36ca1f2c6a50a4e 0x10de1e683c70746 0x176c89b87071545 0x391455f46a58eaa))) (q (q (w 0x27961fd85248e0f 0xac44ee86a51221 0x3c4d080a30216 0x264c2af83e48d4b) (w 0x24542ed80fb0d4a 0xf96051810b0562 0x185234fc69f159d 0xf9230ac46308ce)) (q (w 0x265a1f2c6a50d3e 0x37e489a462d8c5a 0x1e1c538877b0b92 0x1d54294862d0c36) (w 0x2694051810b1212 0xf9400786a50562 0x250434f893f0147 0x14b2158c2b10146)))) (q (q (q (w 0x17e62fc83e589e6 0xc443ce87cd023d 0x30a415888f8823f 0x18b663e852a8563) (w 0x17234fc14d17c1 0x10b6216868f0982 0x18b64f8862d0f15 0x341f683e90ca5)) (q (w 0x228426d800b000e 0x1734543864104aa 0xe7418e46a58aba 0x453c23a439d9166) (w 0x1e1e01b890488eb 0x14823e6ca5f20d5 0xf4470f4905824e 0x3c6c74e494199aa))) (q (q (w 0x297e36d84010d5a 0x2b3e18e82fb1aad 0x2c0e2e284f90a3d 0x2f0c3e98abb1451) (w 0x1c72514c10b2246 0x5d437f8b330966 0x2b4c7aa86e3051a 0x1b161dd86c50eaa)) (q (w 0x2aec4ff8a13062d 0x42c73d87d30fa2 0xcc25f0c1551787 0x227c3e94c6b8e76) (w 0xe541a38fd298fb 0x13e479591370c92 0x110449f4c938b8a 0x3dfc64991348883))))))) (q (q (q (q (q (q (w 0x5542f88bb49927 0x17140fd88f70216 0x39148118c931eaa 0x376c797861b0a52) (w 0x299a0fdc3530eaa 0x29c43bd86e30b8a 0x1d5430d852903f6 0x1b8c146871c83f7)) (q (w 0x299c722839494cf 0x2ccc2598d11068a 0x324a0fdc1fb0dfe 0x1714380877b1546) (w 0xe563aa913517be 0x2c1f681430a49 0x1b9c203800d000e 0x39ec5d990108dcf))) (q (q (w 0x37844914aa38216 0x2a8c4ff8a129767 0x2a8e89181550fa2 0x26d45518535120d) (w 0x37844c34c938a52 0x2ece5d98fd11926 0x1b8c39a914f1885 0x14241c58e950ef6)) (q (w 0x3cbc60a8bb30bb6 0xa8615082d68a13 0x42c16bcfff02f1 0x176c74d4bb386c2) (w 0x458c3ab84069927 0x157c5294c959c12 0x1c4c15e81f69933 0x33b43bc8a230dc6)))) (q (q (q (w 0xf5c19183290e6a 0x344c3a08d710a36 0x3cbc6418c4f10ba 0x305415ec3850e86) (w 0xfc4458485d9f86 0x288e399851e9163 0x2a62660cea90639 0xde61bc8cd51ae2)) (q (w 0x5ba672c6091935 0x2edc1104ced80da 0x33de1c282ff1ade 0x1e22062c0c501ad) (w 0x133c22b478999aa 0x4484786827499f3 0x1b6c39887591206 0x2c2484949038d5e))) (q (q (w 0x8b456886bb185a 0xbbc16e914f1e6a 0x5545da4b0984da 0x3252699c0fb1a0b) (w 0x61c29249039206 0x18da64ac4f91606 0x34f62ac8d39899a 0xdca6afc0e90285)) (q (w 0x2eca1b9ce5b1a7a 0x42c0bc4bb3840a 0x35ce39986529a7b 0x3b12385c70b1269) (w 0x35ca49ac55b0b9a 0x173472f877b0cbe 0x1b9c77586528cbf 0xfb2373c5cd080e))))) (q (q (q (q (w 0x2fac39988710016 0x101c3738653055a 0x197c79f46538b9a 0x3f541be465f8ab6) (w 0x1b9e30187ba86fb 0x307a3ddcb7515a5 0xb1c1e5487183da 0x35de36888889ae7)) (q (w 0x361608486eb20fd 0x1ac26c9c403205d 0xe9c6b946b18d42 0xe241c290429ae7) (w 0x1b6c7048a8d0e62 0x370e17082749b47 0x11626eec08b08a1 0xf726f7c5610116))) (q (q (w 0x158428f4e0b83da 0x8e41984e158802 0x288e511877a9c3f 0x16f2725c5611d39) (w 0x2b3c45945bd9fda 0x420a459c20520d6 0x1ac68b4acf80d6 0x39560358be49a2f)) (q (w 0x28744ff8f9b0c49 0x3a8e6ab90109cf7 0x3a961b282cd0799 0x1e2a754c29704e9) (w 0x25ac0c74ec5875a 0x158474c4ec98a4e 0x43c07f87aa9d33 0x1ad420084529dd3)))) (q (q (q (w 0x359e1c28d669dd7 0x241277bc6b51641 0x122c332490589f6 0x3ec7d5448b891e) (w 0x3bee3988aff0efa 0x2abe2ac85cd155d 0x113a784c1371e3d 0x37aa786c45900a2)) (q (w 0x37ae39d8cd507a2 0xf1a584cb090f11 0x3fc3754f1b86c2 0x133c26b80069e43) (w 0x55c20c85309e6b 0x3d1e27a8fda9e87 0x38227aac1e92101 0x2f62481c5cd1206))) (q (q (w 0x2fc44c74f59875e 0x2fc479786be97e3 0x251c38785088d7f 0x142649b898f130a) (w 0x7ec1ca8df914e1 0x441c4b241fb8a52 0x3fc08787a9072b 0x296414f895d1316)) (q (w 0x2ecc48385db1076 0xa7c1ca4a598d26 0x241c3d485db1076 0x262c4c2810b01fe) (w 0x28b21cac99312ba 0xb1c16687a9220e 0x1ac1ca80d11422 0x8144ae898b14b2)))))) (q (q (q (q (q (w 0x26144c985ef11d2 0x19420c89f481a3 0x17bc068839582ae 0x263c1df81fb1326) (w 0x248c4c4898511d2 0x24dc28486bf130e 0x7ee613892e81a3 0x344284cc27131d)) (q (w 0x1afe28d837c81a3 0x1f3c66c83a31521 0x21fc57e907b1ae6 0x27fc50e879f1056) (w 0x1f443eb87d90fb6 0x1a4c4fa8177082e 0x1afc6614a2d8bde 0xe8c83c46bf9966))) (q (q (w 0x35cc6c28afd1012 0x20b43ed89ff143a 0x17fa404c87f10ea 0x189466c880b094a) (w 0x19403688090f9e 0x1d0c35f814d145a 0xaf444a89930bde 0x19144ae898b10ba)) (q (w 0x241c49189870d26 0x263c79788e91906 0x14244c480d1130a 0xaf61d489dc81a3) (w 0x3460688c29131d 0x9d22ffc1651f45 0x1d746da868704e2 0x38343ca87310eb6)))) (q (q (q (w 0x2df2138c3b50df2 0x21c84646bf86c6 0x1d0c2a9898a9013 0x1d046638e8c90bb) (w 0x26b442e89d4912b 0x13dc2a2853a90bb 0x28b6657871c935b 0x1afa52cc6fb19b9)) (q (w 0x1b341f446bf8752 0x2bf6595850c94e3 0x3fe25f8c11302e5 0x9b423184d70e12) (w 0x43342d1811e998f 0x47e18887a31082 0x33762938f090a3d 0x335a6c2c4890141))) (q (q (w 0x69a6fcc1191cfe 0x39fe0788349037a 0x1dea746c1651e31 0x1d5c31d8ae9037a) (w 0x1c541eb41bd8b82 0x39fc0d3877f075e 0x18dc5748f1901e2 0x7d42e0863b03d6)) (q (w 0x170431b863b09ce 0x1c4c3a341bd837a 0x1d5c2e087770e27 0x170431b81bd1362) (w 0x1d0c4d841bd801e 0x6f600781bd1d1a 0x334c2ca834901d5 0x3ae2e0875709f2))))) (q (q (q (q (w 0x26843bb87130c6d 0x18ec3ab877b01d6 0x10f2075c1bd0b82 0xce20dec72d05f6) (w 0xd243bd443d80b6 0x9d20d3c757034e 0x38921a4d14f1686 0x10cc1a485958712)) (q (w 0x3c40d280f70a86 0x7ac07bc1a70012 0x13f457485c108da 0x69630380eb0a9a) (w 0x2ba427e846d01ed 0x181c2e080eb0a9a 0x1b8c8a783da81ef 0xe2c84481a31ae2))) (q (q (w 0x3de0d28ae901ee 0x69672d8649169d 0x69e07b8c5b1361 0x26842ac84f90349) (w 0x2a940d3800f0562 0x316c0f887570b82 0x69e304865a834b 0x242207bc0f71305)) (q (w 0x23aa1a4c911184e 0x24fa389c8f9184e 0x1c4c5f089399272 0x1dec1a983490c06) (w 0x1d5c2e08aa50c36 0xd2607b800f03e2 0xd244ee8c271349 0x1d5c0d380f7001e)))) (q (q (q (w 0x170474d8c1f034a 0x321c62740f78eae 0x17346b38b08834b 0x309c2ac898e8693) (w 0x397c3318a228e27 0x198e2e68d6f070a 0x39c26684b72059 0x263c23185cd06e6)) (q (w 0x309c07b86630ca6 0x2f3c3498c7c81cf 0x273c0858349125e 0x173429482b11272) (w 0x39c4e381eb1222 0x307c47c861b0e26 0x29fc1eb4373984e 0xe1464e8759096f))) (q (q (w 0x39c1b98aa50ffe 0x2682073c5cd0e26 0x39c6b38a810e86 0x5bc3198c7c86e7) (w 0x268403686930e86 0x5540f988d1124a 0x42c158899b1332 0x242430d83731272)) (q (w 0x39c4758c1f03d6 0xdcc7b189a086e7 0x30544d0437381ce 0x39e07383730cc7) (w 0x18ac4ca900b0d8d 0x140c3ff8a810b9a 0x6960739021034a 0x96472f8d8f1bc9)))))))) (q (q (q (q (q (q (w 0x9b41c4823b1342 0x30640b390b5066a 0xdce1838009000a 0xdcc4ca8c271361) (w 0x107429d437381ce 0x265460c89a08a07 0x334a3ffc0e70e27 0x13dc2a28bc70286)) (q (w 0x309c20589b11273 0x39c1b987ff0b9a 0x182c69c4373834a 0x2e9430586529503) (w 0x26c427b8545178e 0xdcc3ff80f7184e 0x240c0d2c0e7034a 0xdcc1a481a486e7))) (q (q (w 0xf447e2800c8693 0x59c80583330c16 0x2a146438939060e 0xd242a282591ace) (w 0x42d20d2c1a501ee 0xbfc7d686c702ce 0x39c0d287128693 0x3e41d781aa81cf)) (q (w 0xc1c27f81670666 0xfac082877e834b 0x288429e853f0c56 0x18cc4eb41058a9a) (w 0x30fc82e860b0a7a 0x41664380f7020a 0x414399803f0ef1 0xccc85a833507a2)))) (q (q (q (w 0x6946438f6712f2 0x3352082c0f7150a 0x1dea1b9c3d115a2 0x1cec1b98e03191a) (w 0x41664381050e6a 0xcb6182832d096d 0xd461eb835114fd 0x14ec39e867d0c91)) (q (w 0x12dc2758bca896f 0xa5412e825b00be 0x453c1e9832f0dd2 0x1dec2cb863306a2) (w 0x6a464387791c06 0xcb40a680f7150a 0x83c012829c865b 0x18cc3b9853b07d6))) (q (q (w 0xcbc3c487330c56 0x29fc1eb83b3229e 0x2e04643832d0eb2 0x2a140d28169150a) (w 0xb0a196c10501ee 0xfac00384bb0972 0x174431586330a76 0x12c4247800686a3)) (q (w 0x1a25bc53b0c6e 0x12de25b860b0dc2 0x12dc235846512c5 0x263a25bc3511832) (w 0x406425b84bb8a9a 0x37ac116833106a2 0xcb41e883d519aa 0x51c0d2810502d2))))) (q (q (q (q (w 0x3dc5428c870692 0x41660c80e70a0a 0xf4c53f83d510a5 0x1dec3198ae6865b) (w 0x8c41b987351c06 0xd4664381691ece 0x83c012803f0539 0x150425c871c804b)) (q (w 0x18ac319863511ee 0xcb401f877f0ba2 0xd240a381a50352 0x44ac0d780e70a0a) (w 0x41464380f70ec6 0xf5c8a78025065e 0x21cc64381a9065a 0xd240a381a506a2))) (q (q (w 0x44ac0d780e70a0a 0x9607b8763020a 0x8b480b86bb11d1 0x6a4196802519aa) (w 0x6941a88873190e 0x39c2828349028e 0x1d8c082912b035e 0x3d8c4d8402581ee)) (q (w 0x9601280e7001e 0x3c01fcc5b1305 0x33ec808410581ce 0x3c08289b0834b) (w 0xecc3c4410581ce 0x35bc237893e8353 0x1b443748295138e 0x182c2a68502865b)))) (q (q (q (w 0x1ccc1a8c98f0693 0x6a4801832d0ef2 0x235c8b981790fa6 0x453c08280e71832) (w 0x6a603683b319aa 0x295428684eb06a1 0x165c80181790fa6 0x329a196c11300da)) (q (w 0x2154198435187e2 0x1dec1eb87351562 0x271c1a88d0c86e7 0x41460c80e7113e) (w 0x1b40bc87d31576 0xd441c2893e86a3 0x102c8b9837306a6 0x6a40828c1901ce))) (q (q (w 0x33dc60d83d686a3 0xcb449f83852042 0x6a401280e706a2 0xb740828c1911b2) (w 0x41460c8025125e 0x31041ea877e8353 0x108c2a686411e6e 0x1a4c4e7898f0f8e)) (q (w 0x24bc6d18691138e 0x1b341f642dd8d22 0x10741a48dd32016 0xcb6305854d099a) (w 0x1a4416e9003131e 0x141407b88f90352 0x41460c802501ce 0x15343058dfe804b)))))) (q (q (q (q (q (w 0xfa43e290a481cf 0x2c006800710d6 0x3c4cf40f78a9a 0x44640124105935e) (w 0x6a639b853a804b 0xb76258800b0865 0x3aa1a8c4db2039 0x163c30b43738c0e)) (q (w 0x19b2205c5410a7e 0x1a1a25bc4010d6a 0xfa2266c7050852 0x5ca281c16902ce) (w 0x37200ac177002a 0x3582315c4e505da 0x37d40b981790076 0x148c2c485e08c67))) (q (q (w 0x1cec75a45898a4e 0xec00c8c048c6b 0x5cc0bc85130a1a 0xb2e165880a8ca7) (w 0x13fc183816701f1 0xda453e83228cfb 0x3fca363c30b06a6 0x19fa0c3c181030e)) (q (w 0xa3413a8b7b068e 0xed472483dd07b2 0x1c160f18b668cff 0xf74389c3051ae1) (w 0x37844c047739ca2 0x214e074816a8fff 0x2b6a46bcc291335 0x3afc53848f78d72)))) (q (q (q (w 0x108c76e8555089e 0x24e63558e929207 0x32424bcc5510c7d 0x12a454849af8eaa) (w 0x275e08390968953 0x150a538cb0b1625 0x1e6439986ff0866 0x172c63445438f2e)) (q (w 0x25e6306897894fb 0x190253fc5cf0a4d 0x18ea542cfc50382 0x14ea552c6070b7e) (w 0x15242914ab18a9e 0x16bc367852495a3 0xbfc39e46cf8b2e 0x29fe2ae8a7e95d3))) (q (q (w 0x96a584c6071d71 0x4dc2914b438462 0x331402b8c8a969f 0x4e4191405785fe) (w 0x30160898d049703 0x306e4128a010ee1 0x2e8a18aca010629 0x1ecc18d87270e5a)) (q (w 0x28045f3906a8f67 0x2aec18a4ba39576 0x2f9e1b78df8862b 0x30fe32286931ac5) (w 0x313e07f82051421 0x264a634c55f1325 0x31a663487450d6e 0x1fe41274c7d93ba))))) (q (q (q (w 0x321e2148a588ff3 0x9b414582950969 0x32363558b76896b 0x2b5a64ecc7d1349) (w 0x100478f4ad78066 0x334e60a80d0994f 0x1162653cca71d39 0x13dc5684cf79e6a)) (q (w 0x42d4182827495a3 0x17642e3800699f7 0x30be2148c2e9a73 0x3b026b0c6451f95) (w 0xdbc18e4d6f8b96 0x13ec6e04deb8216 0x188425184ca9b83 0x26d431044cb8c4e))) (q (q (w 0xf3e1e78d709beb 0x3c626b0c2051ac1 0x108c8524df98c0e 0x2d3e2018b4e9bff) (w 0x29fa701c5c70a41 0x4b42904a7f8266 0x1cb46374e4989f6 0x425443b4e7f8e4e)) (w 0x12144184e8d90fe 0x6e428980e500ca 0x2b640b98d1702f2 0x43608687d90fd2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,16979255381),(10,153933305790469),(14,106115489988780),(17,1720444884026638401),(18,16980385985),(31,136904298905686),(32,1288081174635429895),(33,77078356169945372502523928),(34,8412530502476195242009),(36,15235268758),(43,140200686035079),(52,47189744013587044282383003896950980625),(55,160950945671151464656895377425),(56,19948751844240868136501252),(57,7969714099905612619911),(63,65287897906426778783719557),(81,76473081297118850762317849),(82,62871559003799854209179781),(89,544759511306622050728527675525),(91,130302598054029),(97,140202632290476),(98,62870636662084321626095751),(104,9335079439123485098071),(114,12544200348019135275027),(115,1013428127551529120),(117,1139534415682822360),(123,68010121102126211715899494),(130,9335034403677772824780),(132,14942159953224739758086),(134,1062182780246930390111800762393),(139,8560226109437932765193),(142,3209967671400791711748),(143,20771337599837721755763337266649415684),(144,207993875794555023565875363844),(162,11363433067675876753413),(163,954862087519273109),(165,8265100717857529208985),(186,1139547059999383758),(190,37782510954693660795650068),(195,1144033614511743129),(208,8080475631340185878675),(210,2190757759251544510709586683265044),(211,1148555359034237121),(212,1022439175701061830),(214,1121523864859902048),(221,66498963579883003948712076),(222,8458012418422712550114701357514758),(235,1585320401322893335),(253,123709353689128),(277,89464348038143194538647559),(292,1139540462795194525),(296,1013429776953188485),(298,1013430876934627488),(300,1139534415213011140),(308,8560329705972452130982),(309,693316547372101469488722157590),(312,140203303690433),(314,12483674284),(317,114861087508177387602190381),(320,13134550210374361653293),(324,126034501461787381667758092),(336,32038895664264827327799312),(339,38386863053418398359134228),(340,13208337187768711503919),(342,1139529467276009619),(344,1139537711398584407),(348,13825794191),(350,139654620258367),(357,2150158271677774314969489882882095),(360,17614096561584327188230061121174118446),(363,2213847999418284015624),(366,8486484173537817460935),(372,140204712665248),(382,1459221259950268420),(390,38387453479834795660140561),(392,548888),(393,227799103071384261606796066828),(394,15385147558008749203492),(406,1044958823038181577),(415,140203706032305),(416,32038858743756181790359570),(420,1013428127752904905),(424,8302025743298578620569),(441,1139534415481471191),(443,106115557081245),(444,9335115465172194959549),(446,139102986346670),(458,3800452665380647936007),(459,1135012671898681500),(460,9408969986663605567636),(461,1135011022027219100),(462,567642167764628043597491691458048284762148),(472,140200686117036),(487,8412584595705879208104),(497,1540300898059345987),(498,1540282755714834454),(499,140200685912214),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(507,1459212463857246212),(508,124809201172684),(515,1031444175731146949),(517,76775054659769705311027350),(518,9335174023512558469308),(519,1026932878649892996),(520,1026937276696404100),(521,1026937276964839556),(525,33551602663459632861003820),(533,8191327264457945718919),(534,69823804943402543954854023),(536,963883583378350214),(537,1035941177416278150),(538,1035945575865442438),(539,122113314269300151913250857),(540,66498779337646440900501652),(541,8707894637619850805385),(542,896320791397974151),(544,140204713115700),(545,63473212966837899587181743815665393708),(557,1044962122311090348),(558,184724061036560),(559,6896266878942124191754822730432516),(560,15053020595190753755202),(562,112709740839044),(564,1589822351347335190),(565,113809252466820),(567,126034501659974902867107860),(568,120406322233476),(569,14020088513049064382509),(570,127006546428054),(581,1044961022799651021),(596,2150170653798176453410861072367660),(598,14020088513049668321325),(602,1144041864137384101),(603,8707894644217054830756),(605,136354543116503),(607,122607224676495),(612,3579091739247999885332),(613,12988021090698809409552),(614,9408884439714182652111),(640,125909249401001),(641,118210721669252),(644,15101239496),(645,2251609936497299083896645445173292),(652,4482949852765715331848118853501061),(654,125359158239381),(666,16711852233),(673,631418941461494533986939224198),(694,1148557009844944998),(696,106114818867366),(697,1950163646374445104),(702,1824030971037630470),(703,3579091732646768836616),(706,126035018123768025208995866),(708,623989487615682896509439017108),(714,139102986444973),(729,4686022481711024578585),(732,2150173130585465956269840052797468),(733,4685896368825488080947),(734,2515281262251981731506388558430236),(756,122408425186410819356295234),(764,1540300897656692758),(767,1040449725517078681),(778,123160269340877),(782,564567459035597412695129890952),(789,7416370328337436999816),(790,7748727289405614060789395989651518),(793,6896712543703828633564471602913300),(794,972894631259168916),(801,169880385167380),(804,15436906723),(807,16711581748),(809,6896712543703496560642099014475796),(813,140204511576257),(815,9335174023513430991036),(817,15369666644),(821,1130533264211607716),(826,76775939693587300212023321),(828,487301963811353673864738312059618219671556),(830,118207835963539),(831,1148546013587841184),(833,139103456428220),(838,103916332499109),(842,4624936624419614004798504805015688),(844,140204712779969),(845,1040457422299799716),(846,70125372288515545213755527),(847,14094852786408309579841),(850,1139534415078359193),(851,16711999657),(856,127007486189744),(863,4686036011753105006645),(866,1148557009845133503),(867,54710461067571678857928765),(868,7969952816526467080339),(869,999917878961578119),(870,8560262142083443769477),(871,527425932573040667241065750621),(875,32947139744644019507281964),(876,1639378441399271468),(883,572004986129686536),(885,423386195406520339),(886,1135037413527748780),(891,136904768676041),(898,12953297049),(899,140204712763549),(900,1144045712428351662),(901,1148557008838598869),(903,17114833089),(904,1139548710005170348),(905,12953477297),(913,1117003218775326857),(917,257522056684620191652565516308),(919,1927607717301207090),(935,1711436584052072507),(944,106115489857681),(953,8486371573099759206560),(963,51178016225478991900676069276831260692),(964,139102986444974),(968,1062977069167222960),(974,1751936540138848260),(975,3481897),(976,1139536613296578748),(977,1787965337157812228),(978,4612100396326377136148),(979,1751958533056086060),(980,1823994134176776196),(981,1842008532686258180),(982,7748447747163028619411),(983,15385147558008749203476),(984,228700096462856),(985,37782326446705681499455508),(986,1769972931565568044),(987,3547445),(988,4685909894469455069254),(989,1148548762434142399),(990,228704928890967),(992,3318029),(993,3350797),(994,8043748802220925706372),(995,136354073288905),(996,869291496783978649),(997,1787960941393371154),(998,250083535267882063511752671273),(999,1585336894333083677),(1002,3449113),(1004,3514649),(1005,3547417),(1008,3350811),(1009,31433842382078812268691473),(1010,3416349),(1012,3514653),(1013,3547421),(1014,3383583),(1016,3547423),(1019,2398355975300804935697),(1020,31433842382078812268707848),(1021,3547433),(1022,14352044320389790793794),(1023,16711843924),(1024,1783483730447679532),(1025,14942340130748496445506),(1026,1819512527466643500),(1027,1842030525603495980),(1028,7969952817074343690373),(1029,32039854998555396720312336),(1031,1878068121400131634),(1032,3252549),(1034,228702781161532),(1035,1139536614907257008),(1038,1026930671908069381),(1039,65289669037080275546341511),(1040,756685010740740136),(1046,3547457),(1047,118209446723737),(1049,3318085),(1050,3318097),(1052,1062977069368598703),(1053,139102986289309),(1054,109960961769604),(1055,274854729019115366590001463342),(1056,14610298737421724516418),(1057,954843394345042004),(1058,864771401797632064),(1059,1134987379439861884),(1061,2988723844902211919876),(1062,851250155071479861),(1065,963853893275656326),(1066,106115489980583),(1067,19647332181198187853430801),(1068,1531274456545517588),(1070,876630),(1072,3449175),(1074,3514711),(1076,963850593599782998),(1077,1035947774888738918),(1078,8707908163811694452869),(1079,119687567144357779625852969),(1080,139101174177937),(1081,684627416702812184),(1084,1585335794821341201),(1085,3514721),(1086,1008886589873487968),(1089,1040455223679312073),(1090,2535603289261842429467073706270749),(1091,3481957),(1092,13134568225872583925796),(1094,33249260523574189116170278),(1096,3481959),(1098,140204713124021),(1101,4021840609817492029444),(1103,1032518465439133596883513319444),(1104,1139531116745236680),(1105,9372022476214332170414),(1106,2576128490155799620174094575067180),(1107,1044948926493753519),(1108,9408979012007151444116),(1109,1040455222470844551),(1110,30527332525343722908581896),(1111,4686035995257544884284),(1112,107601666449312979251273769),(1113,69292256519968721237301196279978991622),(1115,3579091736498750930966),(1116,9335065928324669931654),(1120,3137857),(1121,1134992872366907445),(1126,1013398437112283152),(1131,136903425572948),(1134,1908967),(1136,3210003713942578470932),(1138,1121518367436087446),(1139,51177427936563469212387987540404125700),(1146,127008761307337),(1147,1121502421430075528),(1152,2190757759251323293913483235893268),(1153,574474001627545014367587459225),(1154,990910679572750483),(1163,1261055727171215367),(1164,968391031363379333),(1165,9187491979583754051737),(1168,8449581680390435315848),(1178,9335174023513430990996),(1180,75264081897717705106325636),(1181,436896997979660308),(1184,9334921799939770204295),(1186,1031448024021803144),(1194,1026935627428962436),(1196,1117016417478754461),(1199,8412530547011919970441),(1201,136354073264332),(1202,572010483352567861),(1203,1031448023216103557),(1205,108312164229252),(1207,136349710737540),(1209,9408956496205688545428),(1211,136349240836228),(1212,9408852905719489626265),(1213,1071984270032773325),(1214,959366238378950809),(1215,65289853509024612403519621),(1222,1148541614467629209),(1231,981901280825409620),(1238,1013431976379195590),(1239,140204712960188),(1242,139652338819167),(1245,127007486189734),(1248,129757942767783),(1250,1013431976714739913),(1259,14647097636781151133702),(1260,1589840494832894014),(1264,12618036870511105556559),(1265,626473226892776360596723966005),(1266,8117526774615312507028),(1267,12752167062),(1268,9408956494009484419229),(1269,1720444885033271358),(1270,1540282755446382614),(1271,14021056788617746849869),(1272,1720444882952806462),(1273,3416421),(1274,3468379737509561810952),(1275,436896997308571656),(1276,1540284404713701401),(1277,11363577188362718978073),(1278,9408812373322977894598),(1279,3383639),(1280,3416445),(1281,1715924790651093072),(1282,4612235516962065334364),(1283,4612235513113774637133),(1284,1071984270166614182),(1285,140203706269907),(1286,140199679328406),(1287,1265563178176782358),(1288,3209972179398599802899),(1289,1540282755446104086),(1290,1130524467246309524),(1291,9335115471769868869780),(1292,140204713017564),(1293,12544348973408069525524),(1294,3383679),(1295,4686035992510108016669),(1296,1013428127551529110),(1297,9335043411976606220476),(1298,7969952822025367494789),(1299,9261238419633185661061),(1300,3468379734762661847065),(1301,13208364209916567396422),(1302,1062963873215545519),(1303,119309897203776),(1304,136903761535060),(1305,14563876948),(1306,14563311640),(1307,14563876960),(1308,14563409944),(1309,140204712886460),(1310,8117540287063797440665),(1311,3468402264857574031380),(1312,7084410015749225414812),(1313,209461327659056),(1314,9335097462319832858797),(1315,188022595969049),(1316,4686022494356415168604),(1317,4685968444013859700798),(1318,119307280056404),(1319,3449141),(1320,1031445275377049801),(1321,136903694819497),(1322,3416405),(1323,11806389120873141706761),(1324,1044962122512588998),(1325,8707894651363880632489),(1326,3579091739246523285552),(1327,9335083944373252595860),(1328,1873550777609060432),(1329,8523368657784919367830),(1330,3449173),(1331,1139541561568633005),(1332,227806659927749087301724176396),(1333,115465033918161135642271766),(1334,37782068178760806374227988),(1335,8302007727800893153481),(1336,11400659863431165681693),(1337,8191327264457543041159),(1338,8560320698775009263749),(1339,19647332235247981995261972),(1340,16711876809),(1341,1013430876934242449),(1342,8302007727800557576352),(1343,1013427027301343385),(1344,8302025743849005637833),(1345,8117540287063462060180),(1346,5132006769240441047488241973043349),(1347,1013430875927609497),(1348,6198795141428650868776),(1349,1116976830227316788),(1350,139103590645948),(1351,139104060145843),(1352,262470492037476332793191841836),(1353,9408979014206577254596),(1354,140203773083820),(1355,1769672),(1356,1062963875161702575),(1357,139100368904339),(1358,117110606307475),(1359,106115624304809),(1360,968384434159108228),(1361,30528845324997551448104985),(1362,8302021240249378316448),(1363,990910129817165977),(1364,140200686010518),(1365,572004987136352281),(1366,7859069664260307075112),(1367,1139534415078727881),(1368,9187491980683735875782),(1369,9335025395928627650708),(1370,12617949332),(1371,574473094970082794893887996036),(1372,105015844151461),(1373,3416373),(1374,139102986543292),(1375,139101979771037),(1376,2793781),(1377,9335083938325132976273),(1378,25692699239112873404039188),(1379,14563876950),(1380,900805697582309397),(1381,257522057164249056065618214932),(1382,7969952819276588228755),(1383,123615875086324775648419849),(1384,1121514519011033236),(1385,17114325164),(1386,210560839303216),(1387,990910679572848773),(1388,3514709),(1389,1044941227764777096),(1390,70126147164368727669645445),(1391,8449622213886123122823),(1392,3383655),(1393,1720444883154198590),(1394,1139541563179573456),(1395,999917878961815702),(1396,137454121795765),(1397,9335065933273479381197),(1398,1531270607113969684),(1399,572010483352510493),(1400,1144045712428294318),(1401,8302007725051375820960),(1402,9224371956933029240979),(1403,1720513056432185438),(1404,140200685936800),(1405,900818891990278165),(1406,102770058275970783923052564),(1407,1022438075987951764),(1408,85838345315539249942134796),(1409,1139531116745236676),(1410,136904298537113),(1411,905329639316308104),(1412,8302021240249378291847),(1413,3121461),(1414,1607853794636169276),(1415,1391681012522254396),(1416,37783433282875301464145940),(1417,14020097521897922011165),(1418,7969952819276588228756),(1419,96722773477331946982350908),(1420,7969898751338826875025),(1421,1071984268623085677),(1422,1116971875176751113),(1423,262474421489161483201370275844),(1424,8560320698775009566884),(1425,1017933926738911410),(1426,8560262140434176311432),(1427,8560262144832491298952),(1428,8302025742198798286993),(1429,1387154318989631508),(1430,1071984270166507670),(1431,4685896368825353805844),(1432,175930383802416),(1433,140204713033950),(1434,4685887373722404462612),(1435,66497856775238581711151237),(1436,139100905971886),(1437,1720497661725876289),(1438,1878069772278267964),(1439,4612235510914550038588),(1440,32040223973969267557703684),(1441,792726454156722311),(1442,12148048020),(1443,12618144956902162448454),(1444,139100905914525),(1445,13134545706772720951337),(1446,4686022487209388245054),(1447,7969952822025367265413),(1448,4686035992510108016665),(1449,137454121795771),(1450,89464348029142593159110694),(1451,140199276650646),(1452,139100368904325),(1453,3579091739247999860806),(1454,4686035998007800537158),(1455,12544222866021097578525),(1456,1148538315932745878),(1457,1711437685778513980),(1458,4612172460519632535612),(1459,12953321629),(1460,3579091739246523301948),(1461,122060220833945),(1462,1044961022799618244),(1463,4612235510912603635741),(1464,2398355985748044693524),(1465,4612235510914549719069),(1466,130857454665901),(1467,136904768676053),(1468,9298230997419579539660),(1469,140204578291884),(1470,4612235516959917588540),(1471,4612235516959917514800),(1472,959370086871089305),(1473,4612068857384486019092),(1474,1531291499445788692),(1475,114860497212360430753120276),(1476,9298230997419579277484),(1477,193522570109020),(1478,1261030437330010129),(1479,4612122914324849532953),(1480,1071986468787191953),(1481,1531305793096949828),(1482,12617949348),(1483,12618469214426065682454),(1484,1711498158918287452),(1485,125906699329709),(1486,562996686222671901),(1487,16711868629),(1488,475423382946137693177195593753),(1489,126035128835757662777286697),(1490,9150584978438899777668),(1491,106115557138606),(1492,103915996954781),(1493,1711436584052219964),(1494,15385147558010427047996),(1495,153940822007828),(1496,1139538264443338916),(1497,30527775260712291088408584),(1498,28412966764657727445843988),(1499,103366241173637),(1500,99517749108884),(1501,11363577184513824161817),(1502,71333560125763489279221905),(1503,125906229338245),(1504,1878051627853185044),(1505,28412966764657727714304022),(1506,154487894016080),(1507,1139534415213011077),(1508,1720444882952634419),(1509,27808430166937916458303496),(1510,1265558230038773780),(1511,153937466564628),(1512,1265559329550417942),(1513,105015844151468),(1514,9297920205609078169724),(1515,3394583760612538630164),(1516,1126004373065261210),(1517,3394592769461060812820),(1518,76473819473161766634635465),(1519,140204713033918),(1520,3468379732013882777625),(1521,1387141674538803220),(1522,1261037034399662085),(1523,4612068869479248314397),(1524,1878069769794920477),(1525,8449599696438547423365),(1526,137454121820307),(1527,15790975927630359339028),(1528,1261054628464893974),(1529,119860593524936),(1530,136904768675993),(1531,125907840344228),(1532,136904835760212),(1533,314470321470415540720478142508),(1534,968391028141875336),(1535,815247201072816281),(1536,1441187618913329169),(1537,76169411045732989051043988),(1538,3468379745758248083481),(1539,972895731307806868),(1540,1441220604597764125),(1541,1720444884831887425),(1542,484579372508127609298420768501293839138852),(1543,130857454641328),(1544,38387232159450403762200638),(1545,12544348967910376710169),(1546,2040037),(1547,136904298725440),(1548,16711950551),(1549,1445724207111176252),(1550,4575283464424686755886),(1551,16980123808),(1552,124830114018639879542071318),(1553,68010047252095123510665352),(1554,423386199433322521),(1555,16711950549),(1556,2040039),(1557,139650863194285),(1558,117657945956485),(1559,8523409190731657134287),(1560,103064911087296948547690516),(1561,1013430327178879174),(1562,972895730300788883),(1563,118761685827731),(1564,136353871487108),(1565,1585335794821480477),(1566,1148555359034204353),(1567,108211847827263496127111209),(1568,626467785877943291241995747504),(1569,8486371573100698812584),(1570,12953551008),(1571,140200686035104),(1572,136904567357641),(1573,136904567431369),(1574,38388006841633956350369812),(1575,3726634145196720463891),(1576,1013431976446255264),(1577,13356122247),(1578,1116996073828835462),(1579,153937466564616),(1580,8560302678878136598664),(1581,16711950537),(1582,9150544413602230616196),(1583,11807303351597028188180),(1584,1035943924047462534),(1585,7969808689242353901701),(1586,8560320698774204096645),(1587,12953493664),(1588,139654688579710),(1589,14161526950),(1590,1013428677844263072),(1591,37783433354946641343717405),(1592,1035932380047982760),(1593,10478165015064549236756),(1594,9887797135016103903245),(1595,8302021240249377882269),(1596,7969898751339095335045),(1597,47522051017481406482645613344060481540),(1598,17047396478),(1599,972865490711134341),(1600,106114818891936),(1601,139102516584605),(1602,127006345150639),(1603,1044962122512654543),(1604,70126147164364328548991125),(1605,140200686010534),(1606,136904567349461),(1607,136904567333065),(1608,139105000005820),(1609,1139548158973976733),(1610,76472675644423157040029849),(1611,7969952822025031950489),(1612,136903493492905),(1613,140204511650014),(1614,17046683732),(1615,968391031027835033),(1616,1071982620496699568),(1617,9408852906269715513494),(1618,127005539614855),(1619,4706086069875033720009534223843460),(1620,1144019871287713966),(1621,9298023808193663434908),(1622,1031423832416747653),(1623,16040476847),(1624,11400556268545175502886),(1625,12148138134),(1626,1139548706582134934),(1627,13208364209916567396390),(1628,14647975849154721423385),(1629,9408852906269715611798),(1630,140199880654998),(1631,8301827554674377588872),(1632,1607818055877165076),(1633,1144019870616305812),(1634,140200686035094),(1635,76775349870719781553152165),(1636,4686035998008270356542),(1637,7859218307238809895077),(1638,7969952817076222886035),(1639,1148554260462125260),(1640,12752167047),(1641,9335174014715659878487),(1642,139101174472878),(1643,12544348966810663952413),(1644,193520556818509),(1645,140203706007731),(1646,4706086071084070274140598082797721),(1647,7969952822021810364549),(1648,1720444885033402430),(1649,1720444885033214017),(1650,1148555359436939483),(1651,1135017067729657917),(1652,572025877991792688),(1653,1720444885033214014),(1654,10330361342607443001361),(1655,1013431976714764495),(1656,1148541614803321039),(1657,959382732328190084),(1658,250091696365813772688004620293),(1659,70125741290952663082532997),(1660,8560262141533687955592),(1661,106114550431894),(1662,1139540462392541341),(1663,1148524019664150688),(1664,1747442840008957956),(1665,126035128867289459990429732),(1666,3468379732013882744852),(1667,193520556802127),(1668,4686035998008270356540),(1669,9335115471767049961629),(1670,15384967400829514850324),(1671,2150190453584585897409895756611588),(1672,140204712779966),(1673,9335079442970970595496),(1674,1130522268155822230),(1675,1261030437598470149),(1676,193520556802139),(1677,572025878663102524),(1678,38386973864499874327928857),(1679,572010485097603134),(1680,8117540287063797440669),(1681,1585336894333083733),(1682,76473118312215738227761288),(1683,193520556793941),(1684,153937332346899),(1685,38386973864503724162400276),(1686,1878109352213757972),(1687,9408956492909435797708),(1688,1121517267924459668),(1689,5497553120163201982489),(1690,9335025395928627847325),(1691,9408812373322977894601),(1692,995412629462950021),(1693,8117540287063797440645),(1694,1261037034668236808),(1695,210015244501051),(1696,1013431976714281105),(1697,3137817),(1698,1585335794821406800),(1699,208915598762076),(1700,990910129817329812),(1701,1585335794821480533),(1702,1711436584052023325),(1703,972895731106521223),(1704,972885831676248197),(1705,17614360255194815450199064448174727207),(1706,1639378441399271473),(1707,3099395315889445421062),(1708,999917329072070806),(1709,140202632290485),(1710,14020966716625669070893),(1711,6641530511650326749316),(1712,257522661737762750684671057940),(1713,108211847831768195333365839),(1714,1148557009979424988),(1715,139101174407337),(1716,1148545463832150192),(1717,13134568226422474448964),(1718,26125523834746536901935366280785028203013233229828),(1719,1013428677710028960),(1720,12953534641),(1721,1441221704109383721),(1722,436899747228958745),(1723,13135149190224514719780),(1724,519972560299795235629690440237428496515116),(1725,126034354081518715711144013),(1726,5801467373239612149856074912153618),(1727,8781695141208057897161),(1728,1148544913740849353),(1729,972895727280791687),(1730,9887945740058032709636),(1731,108312969494662),(1732,175930249584699),(1733,1711471770773463132),(1734,89464348029139843910148101),(1735,1040449725718405270),(1736,175926222905361),(1737,8117526774615043907717),(1738,31433842382078812268691464),(1739,1148545463832068262),(1740,14094897809208564785231),(1741,77077581316609641717039261),(1742,623989487689483388551901184148),(1743,140204712927439),(1744,140204712624301),(1745,9335097462319429984424),(1746,140204712665269),(1747,1711505855499567196),(1748,572025878663102529),(1749,269902968788186869195566759980),(1750,138000857333908),(1751,139102986657980),(1752,4686022485558174400572),(1753,14905446628855839596585),(1754,127558852821167),(1755,117110941851805),(1756,106115489988783),(1757,38387896201692564689477661),(1758,9408956488511255027847),(1759,574473094970082798742581878982),(1760,972894630655205523),(1761,102266461061265),(1762,68725651284027),(1763,3579091739247865643028),(1764,16711868617),(1765,2398355985746165415956),(1766,4685968442362645954608),(1767,572017632325673008),(1768,7969916788280344584325),(1769,999917878962102407),(1770,1720444885033402462),(1771,9408974512256620175567),(1772,140204511314095),(1773,140204712829133),(1774,65289669010057028514816145),(1775,959366238379032733),(1776,2040009),(1777,1121519466880598168),(1778,1067478469435760772),(1779,1116985627528806532),(1780,1441187618913361937),(1781,11363757328497979400217),(1782,1711498158918041660),(1783,70125556787483128968192145),(1784,1148538315999994054),(1785,1148544913740734662),(1786,1585406721173233756),(1787,14020088513050138124341),(1788,1013430327178879126),(1789,16711868569),(1790,12986944728738600427537),(1791,8523409190731657060548),(1792,1035950524204638342),(1793,8080646798916378140820),(1794,16711950489),(1795,9335065929974743072916),(1796,139105000005852),(1797,869299193499558033),(1798,140203236270257),(1799,1044961021591658672),(1800,15975150612950527803412),(1801,972875386315767943),(1802,8449599694789079015577),(1803,3579091739247999860758),(1804,999917878962176153),(1805,4686035998008270037021),(1806,572025878662783005),(1807,127006345150599),(1808,38388006895683748747452445),(1809,85837127740363342447091732),(1810,139102986404013),(1811,131404995559591),(1812,972895730300928153),(1813,7785431306752970793092),(1814,569517707998579934010404946054),(1815,8486475169636828758163),(1816,16711983320),(1817,136899399024664),(1818,8153897781426362400790),(1819,1049447026616762533),(1820,972865490711117959),(1821,4538335942979625869334),(1822,37782510954696409709248534),(1823,8412530547011919970436),(1824,990912328840544404),(1825,1044961022799421613),(1826,140204712632477),(1827,193520556761168),(1828,990910679572979859),(1829,8449568167941815607444),(1830,972895731307823254),(1831,7859128219301800099880),(1832,1035932379846656168),(1833,12751912999),(1834,1261037035473543173),(1835,140202632167596),(1836,106115624304815),(1837,8449622216635707965641),(1838,1035925232349929606),(1839,1139540463198052540),(1840,1062977070509400240),(1841,1540353673946374166),(1842,1031423832416821381),(1843,972895731307823239),(1844,3579091739248268337174),(1845,563003285842878486),(1846,1013431975439237273),(1847,1148541614467653792),(1848,1126026915805282482),(1849,2213848007114865426452),(1850,990910679573217413),(1851,1144037465621381325),(1852,887312492832915590),(1853,124834577955048839111696463),(1854,16711753881),(1855,4612172453919945285661),(1856,436899747228958742),(1857,8302025742199402438809),(1858,1013431976714756297),(1859,8117540287063193264261),(1860,1013431976714305681),(1861,4686035991409254187037),(1862,13023838211936405069853),(1863,140202833731774),(1864,11363577191111095369757),(1866,1139540462862344349),(1867,97867676164243),(1868,7859218291844371890324),(1870,8449581680390569533588),(1871,70126220946839223790018693),(1872,9335178530960543547549),(1873,51177326569086128661915355073256505350),(1874,1441187617906696221),(1875,13134550210372281212969),(1876,103916332499085),(1877,972895731106570390),(1878,186922681524277),(1879,36875853429412795251048468),(1880,628941248031101359237451366550),(1881,9335174021313602404500),(1882,972894631594926228),(1883,1441187619047546897),(1884,999917878962176135),(1885,1121518367436087431),(1886,136904768757975),(1887,972895731106242695),(1889,1031441426146336915),(1890,1720444884026638383),(1891,1139541011276013700),(1892,66498890031595290337804420),(1893,136904567234713),(1894,1008928926910300366),(1895,1139528917520589001),(1896,9335025395928627650713),(1897,1139528917520195737),(1898,8560262141533687939208),(1899,139102986592444),(1900,139101979516989),(1901,1130525566757953671),(1902,1040449724912705683),(1903,8449599694788474871961),(1904,968373436022988947),(1905,9408852908468806017232),(1906,990910679572709523),(1907,1071986467646464175),(1908,15089733919008555704326),(1909,69218862422772157221511304),(1910,1139529467276435661),(1911,8781695141207319584934),(1912,4686035992509906690073),(1913,999919528296767623),(1914,139104865493118),(1915,8449626716386238996644),(1916,1031442526463713481),(1917,6247608626919592062976466960687140),(1918,9187469458837173674137),(1919,62871706577752443885592712),(1920,7563957791726800871560),(1921,900803498021822473),(1922,1148545462221480112),(1923,129757943029936),(1925,1062977070777794597),(1926,8560262142083443753095),(1927,534855084371945943980223701127),(1928,68009493665100585403318407),(1929,193520556802135),(1930,569519521424225367597751271558),(1931,97867676172351),(1932,999919528296767638),(1933,1441187619047645213),(1934,140203236507859),(1935,70126147096801536703266948),(1936,423386197285609491),(1937,16711360614),(1938,7969898751338826875015),(1939,8302007697010741919892),(1940,125907236135081),(1941,140204712960220),(1942,136904834859108),(1943,16711852185),(1944,125906229469332),(1945,1441220604597878837),(1946,119860794826885),(1948,136904567349401),(1949,8449514115399096279176),(1950,591805464962424588981524570308),(1951,136904768757973),(1952,4686036004055785652309),(1953,12618036868861837647879),(1954,9150490364358582894632),(1955,1540282755445891091),(1956,117110136406173),(1957,4686036005155297280085),(1958,175930383802428),(1959,15385147560759206117436),(1960,959366236768223379),(1961,140204713033900),(1962,68010268698602296885616785),(1963,1013431976379072665),(1964,1126006022332702874),(1965,4612122919274128515094),(1966,4612235510914549817373),(1968,106114818891945),(1969,2039977),(1970,972895731106496665),(1972,106114617516182),(1974,4685909894469320687636),(1975,4685909890619486216212),(1977,1261030437329993745),(1978,972895727750684807),(1979,140204712763580),(1980,116010624778388),(1982,1031442526463664276),(1983,140204712976574),(1985,14093884498193632993367),(1986,8449599694789079015572),(1987,235851754471511),(1988,136904768757961),(1990,1139548159779242141),(1992,1130524467044843668),(1994,119311306506264),(1998,4612122914324513988628),(1999,972895727750684820),(2000,1139538264174731440),(2002,1013431976445812881),(2003,1139534415213011092),(2004,139101979811997),(2005,1387212592636002324),(2007,123314344747336099095494722),(2008,11363649242107861958661),(2009,1062977069368320145),(2010,1139538263033618577),(2015,9335115478367810846884),(2016,1126026365982359730),(2017,16711680064),(2018,139101979844796),(2021,257522057164172478927826354196),(2022,3468379745755899019284),(2023,1148554259522642124),(2024,16711352344),(2026,139102986346669),(2027,1148541614467260561),(2028,84627906768339931943206918),(2030,1013427027637182621),(2031,954862087519248519),(2033,7969961813278951940243),(2034,1121515609998917656),(2035,1116979029519540358),(2036,9187487472685860585624),(2037,1010265461440143036158426333250),(2039,20605184100368234344513846969725632540),(2040,1144037465621504206),(2041,139650124660884),(2042,262463237744553761983627837444),(2044,1071984268623061157),(2045,140204712665277),(2049,1139547060267884750),(2051,7121298999746992775313),(2052,13208364209916566986790),(2053,122060287959187),(2055,1139536612759666865),(2056,11363649242107862130708),(2057,66801121450496542247518344),(2058,65289853518034010883276933),(2060,139104060407987),(2061,954848886466486293),(2063,118211661512857),(2065,864795044384989340),(2066,14647012045846229434372),(2067,119687567288493311217205314),(2068,1148555359906676908),(2069,990909029500002437),(2072,1540300897388216345),(2073,115461787683026678271713342),(2075,972865490711109768),(2076,63473212974271282552515532387802103852),(2077,972895727750684808),(2078,11363649245956354154516),(2079,7969952794534355206277),(2082,15385134050510213890067),(2085,534850246823776878918754173062),(2089,15089914069593136472110),(2090,2150190453584401461496005454520324),(2091,20771337592410081520240230993746149422),(2092,119688342114800850189107244),(2093,118210252030105),(2096,572025878662881333),(2098,1531274456680013892),(2099,15384967400829514850329),(2100,7969952812676565639318),(2101,11363649245956354228265),(2102,63473212966837899587181743815665336364),(2103,1387177408666705956),(2104,14093884496543895789647),(2105,631419546219547743431612039302),(2106,3991977687542609296293890848450006720660520964),(2107,2150098845719447346883892655210500),(2110,107598235323386772274356229),(2113,15089828501747556081668),(2115,14905541226988472623148),(2117,13208422760010325221414),(2119,7933005268139210096788),(2120,435579043897361968613270922097335309008913),(2124,10330568516986596392967),(2126,93091014645392451370721300),(2128,11363649248705133256724),(2129,14020088513049668362285),(2131,1000352269719158944143560359977),(2132,8523368653936024666308),(2133,76169742915970285777748092),(2135,139100368904345),(2137,1044962122311188615),(2138,106114818867350),(2139,12148064406),(2140,1148544912062988454),(2141,14610298719827592028177),(2143,11363487112520941248532),(2145,8449622206189340754073),(2146,574473699433001609407595872390),(2148,140203236565190),(2149,1013430875927584921),(2150,119688268305299409180672066),(2151,1148515773058433174),(2152,140204712976577),(2153,1139532215182163996),(2154,1139536613296603300),(2155,1783483730917580844),(2157,1139534414273028249),(2159,3991983132392807325053001755931206494487461892),(2160,11363433064927097757716),(2161,140204511649982),(2162,1134991228871409788),(2163,1139548710005153988),(2164,129757876101316),(2166,9150598490336890831049),(2167,140200685994144),(2168,1013420430231675033),(2170,9408870925615087616175),(2171,680096876221620306),(2173,17114579116),(2174,140204712665183),(2175,981897982156013608),(2177,14020088505352482988085),(2179,14905446628856040955950),(2180,6198808639032118452264),(2181,8264952076524132671509),(2183,13134550211474074664996),(2185,810733705034899477),(2189,2213847999418284032020),(2192,12483698857),(2193,1261055727976554521),(2194,125906699329705),(2195,109413353537668),(2201,9408965503956914069638),(2203,140204712886445),(2208,126035128804232467466305562),(2212,1139516821348941998),(2215,12953575596),(2217,436896998315434009),(2220,8701468188776658409987367395074069),(2221,109961364037655),(2222,4665511347147453021144332090482857),(2223,136904567357609),(2224,1013431976714690720),(2225,1139536614571671721),(2228,9372022476213258363054),(2229,15101075613),(2233,1116978479696093205),(2235,68010047270111171421732997),(2236,8560329705971915210887),(2237,9187491944945446731924),(2241,136354475008087),(2242,5571488736138276520001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121601780ed07d5 0x64c290802b19e5 0x7942e78a7f1c72 0x29fe86b83ca9063) (w 0x1782679c6e50f21 0x342271cc46308da 0x10740034d098bde 0x174c05947c58f8a)) (q (w 0xb0406440b388ce 0x3a4e60d8c0888cf 0xda474dc3a9115d 0x3c264168eb69d83) (w 0x33e279bc2d319d1 0x10d48094cf9883e 0xafe15f82749ebf 0x3d9e60a8f6301a1))) (q (q (w 0x36527b5c0030285 0x19027b8c2070222 0xd4c6214f7b83d2 0x1c7c14c82be9f03) (w 0x1c2215fc3450e42 0x399a7c5c71705be 0x169c2644e67885e 0x3e3e1bb83da8993)) (q (w 0x1f22389c71307ad 0x1c823e4c1e319fe 0x13b46ba4cff9f16 0x193e327893e9f17) (w 0x403a49fc4d71c1d 0x3e266ac2df19aa 0x164439e43098612 0x164607480ed0a7a)))) (q (q (q (w 0x43a2079c0f30e79 0x3bcc2194e0f8dba 0x13042334ef39be2 0x130610b8ef688cf) (w 0x27f277bc5551c31 0x13dc29d49fd9416 0x1b7c8744a0b8a92 0x3e5e4f08a909f27)) (q (w 0x1502011c5f70045 0x21c7154f998f8a 0x39de2318e769c57 0x2cca7cdc2f3200d) (w 0x321a599c6ff0c26 0x10bc29f4c878d2e 0xc1c0b383349f47 0x1f42108eea9f5b))) (q (q (w 0x13ec09585249dd7 0x169c7c54fb78802 0x2e461798b909f17 0x103a66fc13719bd) (w 0x3a41f54fb99cee 0x23965058ebb11ca 0x2bd2505c0091ed5 0xe9482b4f6b8eb6)) (q (w 0x3eee6c483cb079a 0x34c26b2c7551ac9 0x13dc2a48e7511ca 0x2a5654a902891cb) (w 0x1edc08c8b2b16bd 0x2cae43b8a5510fe 0x363a7decf950a41 0x44827e3c4030a06))))) (q (q (q (q (w 0x3f2638f87930eba 0x2f4a73dc5ef1cf5 0xfda5e9c345051a 0x53c8124fd38032) (w 0xe941d087a69fb7 0x7a42e78b289fc3 0x3fb621390b29653 0x3fde17f83450645)) (q (w 0x3bc7fb80f513cd 0x2ad407489e681eb 0x3d439e834b069e 0x9d207ac2ff0c8e) (w 0x3d432382371c86 0x3fdc17f8e969fef 0x199c14c83269d2f 0x3a5c1348ffd8432))) (q (q (w 0xbfc32380f51fee 0x31946448cac81eb 0x3fb41f44269843a 0x3ff433480311912) (w 0x3d417f86470432 0x191c11c91789913 0x1d044bb4e9785fe 0x9a407a8e971fef)) (q (w 0x2a134c2ff0c8e 0x1cf427c840716da 0x10c402c8339069e 0x390c13a82ff0d0a) (w 0x1bec13486471b6a 0x19a453a83e8869f 0x1a1610e8ff68863 0x1a2c11c8a758862)))) (q (q (q (w 0x9a432380f5069e 0xfac10e8430869f 0x191c34486870472 0x3fda134c26901ea) (w 0x9a41a78fed18ca 0x29d2134c0f50c8e 0x42ca1a7c64701ea 0x1bec003442f885e)) (q (w 0x19a2218c3e90812 0x9d459184310d0a 0x1a2c34382371912 0x10bc1a780f505fe) (w 0x116a11bc64704d2 0x19a420480071646 0xbfc64483eb043a 0x191c217834f01ea))) (q (q (w 0x1a5c13482370852 0x453c5d38b9a81eb 0x9a60b08ca4846f 0x330a1a7c1691949) (w 0x102617f8bb9141a 0x10a6475800f11d9 0x10c6492800f124d 0x116e5ce81191705)) (q (w 0x26c2323c4070cc9 0x7e2334c9a1001e 0x171c505468581ae 0x1a1e27c85230a3e) (w 0x1a2e277859f2281 0x302237dc3051571 0x15844044a7585a6 0x2ae62008f929013)))))) (q (q (q (q (q (w 0x1dc4151847d1521 0x35743a783cd078e 0x2c8e48b87a288fb 0x9fc3b54b6d9a2e) (w 0x375213fc367078a 0x258a3b5c9eb0556 0x36125c1c5bf0b96 0x18240754b9b850e)) (q (w 0x2cde0f08b36973b 0x29ba644c5c51929 0x7c44bc4a6f8ab2 0x69e3ad81a692f3) (w 0x2962540c54d1501 0x13f45844a598d2e 0x24fe356893e9613 0x8da64ac54d1bfd))) (q (q (w 0x1405942378766 0xafe5e982be8167 0x116a4fec61313f9 0x1b0c20d445b86de) (w 0x10e51c80428837 0x1f8a652c6931ac1 0xb4c42b47e385a6 0x284607f8a1090af)) (q (w 0xb2a23dc47b1fdd 0xda4749426784ce 0x330e0358f708597 0xb42459cabb1165) (w 0x351c23e426784ce 0x11f60958a8285a3 0x37406a82b30191 0xace2708d6881ab)))) (q (q (q (w 0x440c18a86d11e15 0xd8c50083f10a0e 0xddc0d18f589a8f 0x7c473641a38ebe) (w 0x35761fe8e0e8ebf 0x2f9a672c75b19c9 0xc1c0d04d619cfe 0x1d7c2c38a868343)) (q (w 0xd9c6f44d8583e2 0x45e1f881169bff 0x1a226b4ce0d1ad1 0x2dee3988b7b055e) (w 0x321c44183fd01ed 0x32aa07bc66f192a 0xfb47b24c8784da 0x2d2c4dc4c9587d6))) (q (q (w 0x15e43b64cab936e 0x3c4cc45798e9a 0x23047a64e0f9352 0x183475c4e4399c6) (w 0x3a4e0958ee49cff 0x2f6a74bc6ab1d79 0x23a40d785b51592 0x233a772c90717b7)) (q (w 0x2f5c3f185971a82 0x2ee419080fb03fa 0x3c2e17f90fb071a 0x2fcc07d80b31c7d) (w 0x18bc304860f1f9a 0xbfc3a18f0b0bca 0x248c60a89870d26 0x2604614898909da))))) (q (q (q (q (w 0x446a785c155184e 0x24dc0898363040a 0x261c5ed89071e16 0x309c4c0816d182a) (w 0x3b9249bc92302aa 0x55449b894722d6 0x2644613898102da 0x2f6e0f48a7a926f)) (q (w 0x153c4e74ee58baa 0x3b9600789ab1dca 0x266c4e7855b14f5 0x29ee2ea81e91dca) (w 0x25441a980fb165d 0x324c3bd89d31d66 0x17943ab8b9d0b1e 0x175412a863b10d6))) (q (q (w 0x273c641893d0ab6 0x163e4d5800f1336 0x18c407584d110d5 0x273c2ad8eed0b1e) (w 0x163e4d5800f1336 0x1a44462889f1255 0x274c79f8c0b1932 0x28ec3a489c3081e)) (q (w 0x3e34511865f1f8a 0x24f407d813d0382 0x19040f589511906 0x273c2ad85d50b1e) (w 0x163e4d5800f1336 0x14d406886b91e7d 0x266c4e7858f126a 0x2a122c7c9ab001e)))) (q (q (q (w 0x34c4305886b1dda 0xdcc2ea825911ca 0x2ac232fc58f0a9e 0x182c540863705ba) (w 0x1ccc37082dd90d6 0x17540e08f8d0efe 0x24d62c7854f06e6 0x190412a84db10d5)) (q (w 0x153c1b985d5126a 0x3c471749358b1e 0x153c31881bb0396 0x3b6c2198ab08397) (w 0x13543bb87330396 0xdcc2ea848f0922 0x1ba0e5c4630a9e 0x1ae44958f2d040a))) (q (q (w 0x183408989d30752 0x175448d863711e6 0x153c39f8a7b11aa 0xe2c4a883530b1e) (w 0x197c4cd8391127a 0x12463058cee80df 0x175403781cb10d6 0x24d42c7854f06e6)) (q (w 0x1b842a782dc80df 0x1bc7c6877f0e66 0x163c2ea854f06e6 0x72e1d48db080df) (w 0x9d2037c06f139d 0xb7639c83050a02 0x322a26ac6b71d79 0x58433f8c810476))))))) (q (q (q (q (q (q (w 0x113c2498dbe8a03 0x18c65798c588b1f 0x2b1232fcc5b1321 0x173c743467f8e56) (w 0x13e42df8e5a8e57 0xfd45e68be48eff 0x21fc73d486b80d6 0x18aa46ac7d10fb6)) (q (w 0x197c4ed48f38156 0x24f610b8262926b 0x42aa4d5c39b10a9 0x6042804a23810e) (w 0x1d043a182ff198a 0x276c73e89908a03 0x24d428285291bc6 0x1adc4c84a7b93b6))) (q (q (w 0x1a7411d4a858e82 0x34b43e9469d9c4e 0x268c79789da9563 0x1a8421a4b9d94f6) (w 0x337c39d8c62979b 0x6340c990e517cb 0x13e42df8e828327 0x64e09c81929903)) (q (w 0x114249ac935137d 0x33345114c939e6a 0x288e09c818f1d32 0x367404a85870d95) (w 0x2a9c64f84f70056 0x7b40f18b9d1366 0x63c0c989350c36 0x2f540c7402b8272)))) (q (q (q (w 0x102204ac1390d92 0x4e451180950056 0x5945ce89b28057 0x158c4ed402b8056) (w 0x494893402b8056 0x6aa04ac2ff026a 0x3c920c9c53d0b26 0x32ea364c1630aaa)) (q (w 0x1b2e2a8815f09fe 0x268c53d8dfb1365 0x1a52015c9db0056 0x2b3c0bc46958d5a) (w 0x306c1e64a2382e6 0x2b3e16683670daa 0xa6e14d849b0dd9 0x2c6224dc5ef0ed5))) (q (q (w 0x1ff46804b1983da 0x29fe65c8a7e8ffb 0x3f4a5ceccb921ad 0x355c7ec8a23106e) (w 0x32bc7284bd5922e 0x32661768dc29837 0x3e2666c4ed0b65 0x17dc5a64cdf832a)) (q (w 0x32e44004d018752 0x370e3698bfa9a5b 0x378e212808b2095 0x2c82713c7db1719) (w 0x38be39b8f1f0052 0xd9c1668a432145 0x396e4608d729487 0x208c415887b1cf5))))) (q (q (q (q (w 0x3a0e2d390649cf7 0x17c4234c4691e25 0x21dc3928b3c9d33 0x2cf62f88f1316b6) (w 0x2d6a680c5a71a01 0x3eca759c5e709e6 0x182c7ab4edb8dbe 0x3bb63a58d009dcb)) (q (w 0x2002785c5af0c4d 0x43c410f4f25858e 0x2fdc1fe8967198e 0x4bc03f4f2d8d5a) (w 0xda4168862680ff 0x5458f412f8b5e 0x3d664f7880a9eaf 0x27e40aa8f471ead))) (q (q (w 0xb741994f578be2 0x22449e42dd9ed2 0x35fe0d48d7e927b 0x35327b2cf3d12f5) (w 0x33541e74f699402 0x344a1e7c2ef070a 0x183c6284d13951a 0xde61bc877898a3)) (q (w 0x45823bccc470c9d 0x2e9c3274c478c1e 0x13843508d68974f 0x3dc6270915c9ad3) (w 0x804167809d0511 0xa064f986d50502 0x1442144c3850c9d 0x120c5ea42cf94aa)))) (q (q (q (w 0x1ff232bc6570caa 0x1514552401f803e 0x2a962d489a28ffb 0x2f56211854d1afd) (w 0x34ba1a5c34b04e9 0x58c7d14d2f8c26 0xe661cc864e9aff 0x60e0c1817f17c9)) (q (w 0x264a5f2c2ff12f9 0x6047f94f8d9cfa 0x2bec7b18c670a02 0x15ac3828a3101f6) (w 0x319c28081869f27 0xbdc5f341879ec6 0x17c44f6814d1552 0x61c3278b131f1a))) (q (q (w 0x214456c89ff117a 0x1c144838f930a1a 0x29ec2d3856b09da 0x28c451b8ac7001e) (w 0x11449145018e86 0x15bc2948f63182a 0x268a4f6c8e9130a 0x193a4d9c9b314f6)) (q (w 0x169c2864a3198ce 0x23dc15b868c946f 0xd1415f844b160e 0xbbc52983dd07be) (w 0xed44da468d8d6e 0x169c595861e91ef 0x2422485c9951216 0x23dc4858c0517c2)))))) (q (q (q (q (q (w 0x453c1c383891366 0xf7c1a982bf0986 0x154c29a86b707ba 0x44c7ce438794f2) (w 0xd1c6148e508713 0xb7c6b883af07b2 0x28da1a3c68d070e 0xd1c51843878e5a)) (q (w 0xed470e8992868f 0x241c1cd89910ee6 0x31147b18c1f1852 0x28c41a3830b16ce) (w 0xf662808e33068f 0xf7e4748a3514f1 0x1dca47bca7911d1 0xd4c3d947738736))) (q (q (w 0x169c5b38c452226 0x23dc2a984291366 0xf6410283df0a0a 0xd1c474868d11be) (w 0xd1e518830b0a02 0xf664748a3914f1 0x2bcc700805118b1 0x30a43b943df89c2)) (q (w 0x2d9c6228af9076a 0xc2c6f0899305d2 0x44c51f42e99462 0x1a361028dea8853) (w 0x228c38c47739246 0xbbc35c86a70e42 0x216c36887b70ee6 0x260c2768cd718de)))) (q (q (q (w 0x26043a587430a9e 0x26444c389070736 0x30545b38c45184e 0x1e046f08985004a) (w 0xc2c1a383d905d2 0x3032174c5011462 0x27cc4ff906f148e 0x1f4420b82c91576)) (q (w 0x2e344fb87f90fa6 0x79c4678f0302aa 0xb26102864512ba 0x206c44387d90cad) (w 0xb2448387731032 0x1a443228205189e 0x262460a8741130e 0x2e7c61489851306))) (q (q (w 0x248c4ae85050ab6 0x116c4c042c99ec6 0xe1c80843478592 0x1f4c4c38abb14aa) (w 0x26144678f73182a 0xd1c48381eb03ce 0x248c16489810226 0x140417487431ec6)) (q (w 0x165c3968bd68593 0x1f4c55d889f2022 0x24021a3c11317e2 0x1e2444c85970db2) (w 0xecc13b87a307e6 0xccc85a886b0cfe 0x44c10282f70e5a 0x89c8a78336870f))))) (q (q (q (q (w 0x355436c8b5504ee 0x221c3d188891132 0x206440e83f30f3e 0x54c1c38bbb1f96) (w 0x44c1a3814d029e 0x260a1a3c645040a 0x26021c3cb9f01a2 0x1a444c48387068e)) (q (w 0x30543a08c29130e 0x3d8c49182c91322 0x1322164cde112ba 0x45a438c43478bde) (w 0x11c7fa43878e42 0x2d341b6835b0556 0x3d2c70b81070236 0xd1c3dc874b1a12))) (q (q (w 0x11e2d384ed0bde 0xb2628082c91fa1 0x17bc70b87251699 0x2cfc1cf8f8087b3) (w 0x26443a585af169a 0x30547b1890701a2 0x26142f782ff1b6e 0x2cd232bcc290ab6)) (q (w 0x7ac4838ac90b6a 0x26042b7800f14f6 0x14a47e887430cae 0x5ac0968e3e8caf) (w 0xbfc6628057185a 0x3d8c49b856f182a 0x14a47e889931b4a 0xba46f086570e86)))) (q (q (q (w 0x5ae164864f0a02 0x2a5c60c8b9f13d9 0x193c0b58de11306 0x37aa0b5c5010592) (w 0x2bd455042c994e2 0x226a174c75b0c22 0x22c4293456f8906 0x3c6232bc5970ece)) (q (w 0x16d458746a78c22 0x172c541477386de 0x1ece2b381390b97 0x18ca3dcc421089d) (w 0x57c84746339a0e 0xbec822481d824a 0x16c027845090d7 0x226630690fa80b7))) (q (q (w 0x279c19b89ab19f5 0x1c4c621489ba29e 0x1a8421186cc8e27 0x2a044d685e29147) (w 0x1b469e48b18c16 0x11b420e88b091ef 0xbac67948b188c6 0x31645e691769203)) (q (w 0x118c0018567010e 0x161c320490b87fe 0x1ab473049378c7e 0x13c02683369357) (w 0x140c1f5844e935b 0x113a281c16902ce 0x1f14005800d07d2 0x153419685031bf2)))))))) (q (q (q (q (q (q (q (w 0x30dc6fc87c493db 0x3a124fbc54d02ce 0x15642e54a718c0e 0x2a066ad864e8b97) (w 0x193a541cebf07cd 0xe146894a979b6e 0xac47d4af39ace 0x169c2d7890895eb)) (q (w 0x2a7c7068e5c95f3 0x33642de4b0787ae 0x27ee1aa89fa8b7b 0x10de6b99107086d) (w 0x2c3e310831510ed 0x37da59ac54f06e5 0x197c4df4b678e4e 0x26fe00789a68cbf))) (q (q (w 0x1afa5f0c3631c85 0x2c2c6fb46bf8e96 0x11bc07d86569617 0x195e10289f31a06) (w 0x19025f3cf4716d9 0xd9c40344dd89ba 0x1c945858316980b 0xc5a585c3630e5a)) (q (w 0x2aec1ce4b6796ce 0x165c5d1439d840a 0x346c57a4c43873a 0x3d721c2c353070a) (w 0xecc6424c459c76 0x319e2ed8d30989f 0x241a022c0450c9d 0x13843184c8595de)))) (q (q (q (w 0x37dc3688b168c63 0x2aec3db8825117e 0x309258bc3630e96 0x17744cf4cd78bca) (w 0x23044f545dd8b92 0x140c53148c19e66 0x267e52a87bc8a07 0x286e0078a1b14f5)) (q (w 0x4ba531c5d51ef5 0xa64376412f8af2 0xc0c09683269a07 0xd0e1a18a909a0f) (w 0x147a1f2c5e707c9 0x265a689c4f70a92 0x13e470149bf937e 0x3556191864e9a7b))) (q (q (w 0xfb2128c2510d99 0x442449846cd800e 0x50456b8f789ab7 0x356c48e4d3b9a76) (w 0x13760f484dc9ab7 0x39a2366c00b0d99 0x2dba6b3c5e70b3a 0x154c4c84da58e96)) (q (w 0x27643104db79366 0x36dc2af899093b3 0x37de1aa8b709b6f 0x2dfa701c16b128d) (w 0x7942f14b7f8e96 0x11b423186370c7e 0x38ce2e78e929c1b 0x431226ec5d309b9))))) (q (q (q (q (w 0x176c7434e3b8806 0x21b6147886c9cd3 0xc821c1c3830c9d 0x2c5278cc2190702) (w 0xbcc77f4f7b8266 0x151c23e4eff83ce 0x1b3c327447d8bb2 0x3e061838aa88d9f)) (q (w 0x15d25dbcbb70c9d 0x148a4f2ceb513ca 0x1a2c5484f8d8e66 0x3bbe3508eee9f27) (w 0x2c6a787c41d1e1d 0x15e41684b1b8dde 0x15962b2892e8af3 0x33762b0840119b9))) (q (q (w 0x2082159c6a10565 0x13dc75a9015186a 0x147c0269012986b 0x43fc72683fb186a) (w 0x37c427b85471a6e 0x4fc3274c358a8e 0x1d8c6ad8363027f 0x419c3e94eb5923a)) (q (w 0x2bae26d8aea9f3b 0x3b9e3808ee70f29 0x2f3a7d1cdc91245 0x3ece49388270faa) (w 0x3ecc1e3839f19a1 0x3ad45448e4f11be 0x14140b5891d01f6 0x157c58a4e4f8c9e)))) (q (q (q (w 0x30b460a8e3e9f67 0x393c32782ff0812 0x10227e2c16b02da 0x14d44914fcb829a) (w 0x3e8c7e289309fa3 0x300c6438e509f8b 0x1d1471b85270bb2 0x18d45c0897d1772)) (q (w 0x30a47e288df0ac6 0x3e8c727864f02d6 0x3ecc49145639262 0x409c00987a28c6b) (w 0x30ec580815702a2 0x21dc3f4817302f2 0x42c3d78bef0fa6 0xa8c7cb497d8b5e))) (q (q (w 0x3ccc1e6872d05f2 0x20ac18b8c5f0b36 0x1f6455d87af13fe 0x38de1b187d30fa2) (w 0x23fc31a80fb179e 0x24ac496891f12fa 0x24741b184771852 0x9f41a1463582d6)) (q (w 0x6d415185e70bda 0xf1c1e68c3b1602 0x2fbc41288770fd2 0x9f61b185af0f5e) (w 0x249c31a8f2f11bd 0xd0e7d189310ac6 0x193c0b58fcb1d01 0x24c42d384ed0ac7)))))) (q (q (q (q (q (w 0x3e8c4938343124a 0x2cfc3a68b1e8c6b 0x41c08d85f1167a 0x24b431a83630f4a) (w 0x24ac23b816b123a 0x249449885a71852 0x41e7d189270686 0x249c2d3899f1435)) (q (w 0x25f6098864e8c6b 0x1e924cfc0fb0c69 0x267c08347a586c6 0x24c47d18343124a) (w 0x356c0978c3a820f 0x1e94327813111fe 0x27fc43b88bd13c2 0x214452a8ad9105a))) (q (q (w 0x13b42d38a1b10b6 0x30a44958931123e 0x4be07d816b123a 0x1fa4313847f0371) (w 0x9f43d78bef10ee 0x3ad409988ff0b5e 0x247c09789251512 0x5ac48e8931125a)) (q (w 0x4184499412f81f6 0x58c75590ff0c22 0x2a2427b8aad1d72 0x169c68d427d924a) (w 0x43fc309842a8687 0x58c1a189330d4e 0x4c40928d5b1042 0x169c3d2864f026a)))) (q (q (q (w 0x4bc493855704fa 0x41c0b5891d1262 0x279c327412f81f6 0x372c5da839f0263) (w 0x249c48e81550be2 0x3ec31a89251d6a 0x16ac3d7427d82d6 0x393c1a1c7d31c6e)) (q (w 0x30a4495892d123e 0x249475a8927123a 0x10ae0b580fb0c6a 0x10ac0b9814d04f9) (w 0x4bc46f8fa301f6 0x2ee487d412f9262 0x2e8429b827d85fe 0x24742d38da91266))) (q (q (w 0x2e843a1840902d6 0x237c492816b0b4e 0x10ae09789311bf6 0x1d6c35380f31041) (w 0x30d432490ff084a 0x13dc7be8d370806 0x11b43088ef281e7 0x2b4407989228c6b)) (q (w 0x41c097842b0a92 0x36a449840f39852 0x34c42cb816b123a 0x3cc499812f0856) (w 0x41e181864e81e7 0xc0e3a6859b167d 0x2974587827921ad 0x56c4eb836316d2))))) (q (q (q (q (w 0x169c3d284ed1d02 0x2474496891f04f3 0x169c2b185e502d6 0x24c47e8892509da) (w 0x10ae0798927025e 0xd4c721827d1265 0x247432782ff0646 0x3f44492427d82d6)) (q (w 0x247c49685f104f2 0x10ac13e816b123a 0x24c409780f3124e 0x1b4c2638b6481e7) (w 0x2dbc3938b70825f 0x22fc5c3427986c2 0x1fac0dc427d90b6 0x193a191c5b504fa))) (q (q (w 0x834327438d871a 0xc86190864e841b 0x193a192c3250c9d 0xe04327437586ea) (w 0x4e609c864e8703 0x193a193c3270c9d 0xc2c0a143298652 0x4ee09d864e8287)) (q (w 0x193a0a4c30b0291 0x49432741298252 0x4b6096864e824b 0x193a09ac1350c9d) (w 0x84c32741418282 0xbfe17f864e8427 0x193a180c3010c9d 0x854327437b86f6)))) (q (q (q (w 0x86610c864e842b 0x193a10ec21d0c9d 0xc2c10f442b944e 0x88e1858222843f) (w 0xe5a112c30b0449 0xc7c32743978616 0xe461c8864e863f 0x193a1c7c38f0c9d)) (q (w 0x2e5432744c7947a 0x20865ac864e8ac7 0x193a46fcba90c9d 0x331432748ff968a) (w 0x247e64b864e923b 0x193a492cc9f0c9d 0x300c327492b9772 0x24c659c864e925b))) (q (q (w 0x193a499cc550c9d 0x32cc327499f997a 0x279e631864e93af 0xe6a50dccad0c9d) (w 0x34d4327439b8616 0x257e4af864e944f 0x193a51ecab50c9d 0x377c3274a25944a)) (q (w 0x2ab6668864e9513 0x193a55acedf0c9d 0x3b843274ad19cf2 0x2cf6732864e9673) (w 0x193a3d6c7ad0c9d 0xc2c78f4b3f9ea2 0x246648c864e968b 0x193a5accf310c9d))))))) (q (q (q (q (q (q (w 0x3d243274aa7954e 0x2dbe7ea864e96cb 0x193a0a5c14b0c9d 0x320c3274b719fc6) (w 0x2e561858fde970f 0x193a0a3c30b028d 0x2efc3274ba198e2 0x2ee618590229753)) (q (w 0x193a5dfccb50c9d 0x42dc3274c03a15e 0x31567f9864e986b 0x193a631c30b2215) (w 0xc2c8894c719e76 0x325e892864e9907 0x193a5ffcbff0c9d 0x25cc3274a9b9536))) (q (q (w 0x2bee1858afa92e7 0x193a632cc650c9d 0xc2c0514b819702 0x29061858a408147) (w 0x193a1bec37d0c9d 0x225432746c78d8e 0x24e61858938912b 0x357a158c30b0561)) (q (w 0x39243274c9f8616 0x2ba6574864e995b 0x193a659ce3f0c9d 0x2a743274cb59b82) (w 0x15e02b864e953b 0x193a07ac0f50c9d 0x10243274237846e 0x1a1e18586868813)))) (q (q (q (w 0x193a505c30b1415 0xc2c7964c819902 0xae015864e997b 0x38ba662cdad0c9d) (w 0x3de43274cd18616 0x25604a864e9a6b 0x193a5f2cbe50c9d 0x341c3274af595ea)) (q (w 0x356e6c9864e9a0f 0x193a0c1c1830c9d 0x2bcc32743cf879e 0x329e1858ca695e7) (w 0x193a40ec81d0c9d 0x61c32747b38f66 0xe161c2864e830f 0x193a69dcd3b0c9d))) (q (q (w 0x3c643274d219a42 0xc2e1858cdc8c9f 0x2bb61fa8aed1f61 0x5c287872d1775) (w 0x235c4d0450f8032 0x2a1c34a845691af 0x127234ac1f109c2 0xc725ddc0ad07fa)) (q (w 0x439c6484cdd83fe 0x43c0a24d5f8d56 0x364e0f58910828b 0x19026d6c58d0355) (w 0x15344ac8c7721da 0x15744184dc181ce 0x30161ac8c049063 0x372e2c3848d12c5))))) (q (q (q (q (w 0x280e2d78a031625 0x350262ece8718b9 0x34da6efc6090b86 0x2292717c4f70a8e) (w 0x6cc7b987f711aa 0x6ce2d6859d06ca 0x209c4ff87d517cd 0x3a9484348a59046)) (q (w 0x200c42088a5078e 0x200e2d6859d0bde 0x245c3d181090dd5 0x345c1d190871002) (w 0x23541e38ea51ae6 0x4262f788031cf6 0x21fc3e78cd91af1 0x1f443ed88d5143a))) (q (q (w 0x1baa3e7cd731d4a 0x30fc2b640fd81fa 0x30041e3880b073e 0x3cac51d89c706a6) (w 0x165c2ce897513aa 0x276c310862519b2 0x2b8443f89dd1876 0x2db43e887db0f9e)) (q (w 0x3f44ba89d5114a 0x110462289da8adb 0x1a7a375ca2902aa 0x2d9a34fca1d13fe) (w 0x29ba3e7cabb1402 0x39d44bb480389ee 0x309c2a684f71a9e 0x229440189f6914b)))) (q (q (q (w 0x229659789dc9007 0x40e2240c48107ed 0x13dc1a44b678e96 0xd2640184d51706) (w 0x200e3ad86110f25 0x10ee21d84470a75 0x397c5e38ec704b1 0x3364420453b8692)) (q (w 0x2f9e08787a3178f 0x102253dc00f14f5 0xe144ee4c3f82ca 0xe160b68973147a) (w 0x3472622c1f11461 0x3f9c0c44d178bee 0x2aec52a8afc9af3 0x11b42f1825495fb))) (q (q (w 0x400c3204e3788c6 0x1ab43324e3f98da 0x2652724c3fd0dba 0x1ab467b4995991e) (w 0x26c45638742991f 0x61e0c3874299ef 0x26c4727cde11305 0x2f7c5e987189cbf)) (q (w 0x2136426840c9ccb 0x1e941b18d471e9d 0xd4c51e47a58b4e 0x1c4e54f87129a8f) (w 0x248254fc1331c95 0x24867618e2b0ac2 0xc2a725c48d0bc1 0x133c366430b8d5a)))))) (q (q (q (q (q (w 0x13e44908e79891a 0x16bc3d74eb59d86 0x3ad41854ec786de 0x123c25886cc8617) (w 0x100435a8a5b08aa 0x38ac27c87370ac2 0xc2e18589211d86 0x24841858e791569)) (q (w 0x2982185cec309f2 0x24444ed8ec70be2 0x1ec1f5448f937a 0x24e2258c459089e) (w 0x25dc1f78455011e 0x100448f8ec307d6 0x1ab42b0830b169e 0x33dc07d848e87df))) (q (q (w 0x11542e284251d96 0x247c1f7807b0016 0x130c2cb8e9d153e 0x133c2708e15091a) (w 0xc2c5a786ad0962 0xc2e2008ec30ac2 0x17841fc86db0c8d 0x24442f78e1a87df)) (q (w 0x1e4c29a89dd13b6 0x94c19a43f98e1a 0x26c2129c3f9096e 0x26f21fcc505132a) (w 0x13841fc825314a6 0x24464f80ed0a82 0x162c74e80270286 0xfbc27c85870b8a)))) (q (q (q (w 0x123427084e5099e 0xc2c2008455089e 0x327c16e40ed8d5a 0x1ab4185914f127a) (w 0x94e17784011e52 0x10047678b0307dd 0x87a16ecef90d5a 0x24fc480802f05de)) (q (w 0x2421fcc6ad17ee 0x33440f98e9d004e 0x10047008f710c7e 0x251427086ad0616) (w 0x18fc069871e891f 0x9c6688e9c81a7 0x87a258c4010112 0x17dc50144b784ae))) (q (q (w 0x276c4de891113ba 0x130c3868b771006 0xbc64784590cda 0x3df43568401004e) (w 0x402c1f546478692 0x7440b746478c8e 0x1f640da8279123f 0xfe440d87e712ae)) (q (w 0x165c53c8deb149e 0x2fdc0fe8f7d01f6 0x392c22c805f0bc2 0x1ab41a482dd0b0e) (w 0x24444de836f0802 0x191c62488f913b6 0x3b4185834905ba 0x118c6ae843485bb))))) (q (q (q (q (w 0x22fc368910287f3 0x37ac12b87b70e36 0x123c7fc8957043e 0x10fc2588e390972) (w 0x1ab420090c5086a 0x23e416e80ed0b2e 0x276c0fe89110616 0x3a742428e7084af)) (q (w 0x2e0c1f784f90b16 0xfe43568257083e 0x1c6a12bc2dd01da 0x12e48628ff9096e) (w 0x5d405187c7005e 0x95c5818a5f0db6 0x23e407686ad0802 0x28e16e89b10616))) (q (q (w 0xb145bf8fc913b9 0x1c7c06980910da2 0x38e425c848f12ae 0x10d44ed843f0962) (w 0x435433690c51c02 0xc2c20080a30d36 0x14d416e80ed0d5a 0x39244a285e08123)) (q (w 0x297c653873700fa 0xc50586871d3a 0x1ab418584010122 0x13ec56e81428123) (w 0x24428f85270e6e 0x246356830b0802 0x392403e8ed50015 0x1cdc27c8b4507da)))) (q (q (q (w 0x100428f8beb1d26 0x3baa051c0910d5a 0x1b345a283ed099e 0x34e356840109f6) (w 0x3b600584cf0f71 0x3a74095853512ed 0x17642e380ed01a6 0x100435680910146)) (q (w 0x95c2588c8e84af 0x100404880a30b8e 0x319423540918d5a 0x34f439b86cd01da) (w 0x1ab409f8b151d3a 0x28e2008091196a 0x113c28f84e107dd 0xfac232846b07da))) (q (q (w 0x10040488cb50d5a 0x135c78640a38146 0x1cdc51240ed81da 0x3b4051425798ca) (w 0x1ab404882570802 0x95c39c91268147 0x10040488cb50d5a 0xb762f7857e81db)) (q (w 0x23641f5cbc51ee5 0x11547a288f9137a 0x1dfc185874501da 0x147c2cb8e9d01f6) (w 0x3c3427284c309f2 0x32d412b80a308e2 0x3b620086ad0122 0x236449783eb11f1))))))))) (q (q (q (q (q (q (q (q (w 0x85429a83eb937a 0x130c27280ed1642 0x147c07d85971e1a 0x1dfc27c84711d3a) (w 0x24465a82570146 0x246356830b0802 0xfba051cad30f29 0x1b32076c5db0b8a)) (q (w 0x24fa12bc4fb09f2 0x13419c43ef85de 0x10f21fcc453009e 0x864336443d80b2) (w 0x4fc57f443f8dbe 0x1c5c25e80ec88ab 0x1b6c6ed8a931e56 0x2442ac86ad0802))) (q (q (w 0x34e27c80d281db 0x30c54a839717b1 0x1d6c2e385870b1a 0x2c6c502439795a6) (w 0xfe2242c74b1492 0x6cc08443f9887a 0x2b4c8198c9c8367 0x21847ab448f873e)) (q (w 0x231c2bd85ab0fb6 0x27ac7788da91196 0x453c4ee8a2f136a 0x28d41fc839f15a6) (w 0x15644de89d50a0a 0x1a6c4e78401087e 0x2442af85471362 0x12c63568b210e72)))) (q (q (q (w 0x1dc425bcf871179 0x25dc68384b986a6 0xc9a25ec7370d9e 0x26c425e81410972) (w 0x19b436887390a8e 0x157c4de84b10d9e 0x1cdc20080910ab2 0x1462258c6ad1642)) (q (w 0x4c225ccd5b1a72 0x27ac1cf8177029a 0x21fc43a87db143a 0x28d403685ef0c4a) (w 0x277425e8b43125e 0x1c3446c84b90146 0x1394267844b0e2a 0x1cdc36884b10986))) (q (q (w 0x1414590866d0e62 0x157c4d88559137a 0x1ab421f80910a8e 0xd4c71e444b8802) (w 0x163459f814d147a 0x1b3c4bb812d15fe 0x1f1c225821d0802 0x17bc26b84cf04ae)) (q (w 0x151c4d88559137a 0x15c2258c0910abe 0x12e617f8ba1046a 0xb4c1278671048d) (w 0x375425884b9145e 0x21d43fd8a1d091e 0x10fc2f7862510fe 0x273c0fe84010d5a))))) (q (q (q (q (w 0x130c2a389b101ea 0x23640368559137a 0x112c10a892f09ca 0x14140488a350abe) (w 0x11562e38454848f 0x1bac0fb877912ad 0x24442d790fb0bca 0xc2c12389dd08aa)) (q (w 0x15644de8505146a 0x26c420086ad087e 0x157c3e384e50a8e 0x16bc1f542478122) (w 0x26f407d813f1222 0x28046a3877087d7 0x3e142cb862710ee 0x91c33286d107d6))) (q (q (w 0x139426b84cf04ae 0x15644de830b0986 0x100435680910abe 0x2812123c44b042a) (w 0x2ba21f5c74b0bde 0x115643b8a011b4e 0x26f42cb85151e26 0x151c2af89b10ab2)) (q (w 0x151c78989b08963 0x2442ac855f137a 0x25dc27d8454897b 0x21d450e848f07f2) (w 0x1b4417f8505097a 0x8742a382470cca 0x1004356843f0896 0x2442ac855f137a)))) (q (q (q (w 0xfe4569867488ab 0x3e1427584fb12ee 0x11542d78911027e 0x15644de8505146a) (w 0x199436884b105fe 0x157c2a389b1048e 0x24421f844b043a 0xfaa22ac4010d5a)) (q (w 0xcfc38f448f8b5e 0x244424789dd1836 0x11544ab8a97046e 0x1ab420086650da2) (w 0x112c10a8559137a 0x151c4d880f505fe 0xcfe12380910abe 0x2e8460d82df0e35))) (q (q (w 0x115617f80f5046e 0x306c1988e5d0e35 0xbfc07a840107f2 0x854123833f0cba) (w 0x33a2247c6ad0896 0x2b4c4ee8721058a 0x197422a8a2f091e 0x26c42828247067e)) (q (w 0x1004356843f0a8e 0x2442af844b042a 0xcfe2f889b0848f 0x157c2ac89bd0a8e) (w 0x1f6c135444b8122 0x1884234887f082a 0x3e1418f877c84d7 0x324441c8930863f)))))) (q (q (q (q (q (w 0x1cdc18f8175099e 0x1b6c86a86650e62 0x1ab4200824713b6 0x3242123c0910abe) (w 0x188443f87b71f56 0x3b408589dd0bde 0x7f426789110e62 0x43540ba85db0cca)) (q (w 0x28d435684010db6 0x26c42ac89bd0a0a 0x91c04885470abe 0x12dc88140ed8b2e) (w 0x161c667431f8da2 0x11561d880c30f2a 0x255c22a83eb13b9 0x1cc436886df063e))) (q (q (w 0x10045fb8b210cda 0x26c42ac89bd0d5a 0x3b44ed85970a8e 0xfae12380910abe) (w 0x27fc7a18a110af9 0xaac20d8805043e 0xd6c1b682ef10ea 0x12143108b4d1492)) (q (w 0x7f44ea89751a12 0x127c3e385ef0e96 0xa2c242445592c6 0x171c2ec87c708aa) (w 0x1d2c2f78b731222 0x196a242c59713ba 0x1c8478287311b96 0x100436f828b0cca)))) (q (q (q (w 0x3b44ed83eb090a 0x26f42a389b1048e 0x157c2828a350ab2 0xb5a145c6ad0122) (w 0x24fc49782f3163a 0x17841b7810b07de 0x9aa1f7c9db1222 0x1bfc3cc85e502aa)) (q (w 0x1f1c1f785d912c6 0x121414583b1072e 0x141451a86ad0802 0x151c4d88559137a) (w 0x3b44ed8597048e 0xfac0fe80910abe 0xd8c2f88b0e84d7 0xfac0fe826b145e))) (q (q (w 0x14142cb80ed13b6 0x157c4d88559137a 0x3b612380910a8e 0x3e1457f8e4904ad) (w 0x3182135c0ed0802 0x34c00184c1185a 0x2bfc1358e4911ea 0x10042258d331f0a)) (q (w 0x3b42a389b10616 0x91c1b1855f146a 0xa2e0488505145e 0x1a7c1e3839f0091) (w 0x204c55d89e3104a 0x199477d89dd0e62 0xa2c4ed86db1e56 0x14143568401145e))))) (q (q (q (q (w 0x2442a3855f1362 0xe5e0fe80ed048e 0x27721f5d1631b45 0x244464f82c916ae) (w 0x453c1eb83dd0382 0xc2c49f80d31f0a 0x15644de8505146a 0x3b41f589db03fa)) (q (w 0x91c048855f0d5a 0xbbc10b84011e52 0x350c0b940d3872e 0xed44ee815519d6) (w 0x9b472843ef873e 0xfbc36f86650e72 0x3e1407d821f1572 0xfac4ed80d3168a))) (q (q (w 0xe5c20086ad01da 0x28d42a389b1048e 0xfbe048855f0a0a 0x21043ed8a111645) (w 0x2d1c2cd85ab10ce 0x380406189dd08aa 0x133c47a8453082a 0x13ac27c8e49093e)) (q (w 0xa47c28aff04d6 0xc008802f0436 0x276c069892f07de 0x10040fe839707d6) (w 0x25d42828a350d5a 0x26c42ac89bd13aa 0x91c04885470abe 0x1c341fc402f81da)))) (q (q (q (w 0x2c742bf40d38f2a 0x86e1fc84c309ca 0x1e5486787010d39 0xdbc68489dd0762) (w 0x4ac07489110b5e 0x114c89989dc84d7 0x16bc1b780271a12 0x26c44888a0b0286)) (q (w 0x34e1d880d2872f 0x27742f7914f0435 0xe5c09e897701a6 0x24bc07d89b104d6) (w 0x27741d8879481a7 0x1c3446c806d05ba 0x28d406984c309ca 0x26c42ac89bd0a0a))) (q (q (w 0x43544ed869b0a8e 0x19b436f87390e62 0xbc5908aff01f6 0xc2c07684010d5a) (w 0x2442af892f048e 0x2784511846081a7 0x166c2d5834310be 0xc7c1b187cf1616)) (q (w 0x28d449780d3145e 0x26f44ea89750a0a 0x91c2a389b10ab2 0x43544ed869b139e) (w 0x19b436880910abe 0xbc5908aff01f6 0x34e07684010d5a 0x157c86a828b13b5))))))) (q (q (q (q (q (q (w 0x86e200802f0122 0xcc449e8fb71bcd 0x2442af914f04a6 0x2c8457f8739048e) (w 0xbc33686df01da 0x34c17786ad0802 0x245c774402f8436 0x17bc53540919446)) (q (w 0xc62069ca1d13fe 0x24ba076c23f20aa 0x16e210dc92901e6 0xc5a11fc5fd0c0a) (w 0x864193424797ce 0x9ae2fb8d3e84a7 0x334a145cb9f125d 0x24bc07989270abe))) (q (q (w 0xb760fd89290516 0x14d439f86ab01a1 0xb7449780f3124e 0x3460fd89290516) (w 0x10ca079c5511c31 0x7ee2a78c331612 0x29ea145c2671f75 0x11b40fd42dd943e)) (q (w 0x11e432941fb9852 0xd8c2bc43198a26 0x2e4c193431f8946 0x3d3c3288314872f) (w 0x28042d383632206 0xfae6e4892e8763 0xfbe3e286ff13f9 0x248a1fcc11b15d9)))) (q (q (q (w 0x33c1e643eb87d6 0x24bc2b28a78819f 0xfac218821b1246 0x1dcc74840d181a2) (w 0x2b64288872d0e4a 0x174455e421b97de 0x1006352866887d7 0x23aa218c60712c5)) (q (w 0x1022225d01b1906 0x4e456b852712d6 0x1674759445597ca 0x263c5638a7288f3) (w 0x10da242c1630a52 0x1d0a247ce550f52 0x1a845ea44b1946a 0x12f62a68f54896f))) (q (q (w 0x244a260cc9701a1 0x3efa26bcaf9154a 0xb5a28ac6db0d56 0x123a28cc10f00d6) (w 0x20b43ed87fb0456 0x2fec65b82fc8acb 0x90441985a5158a 0x13c41d182cd048a)) (q (w 0x10dc69182fb01ca 0x146424783c7079a 0x204c57082d700ca 0x2aec412887b15b2) (w 0xc7440d87d902e6 0x118c23685de80cb 0x9067b180d081cb 0x86a122c1131ce5))))) (q (q (q (q (w 0x7bc543421b8232 0xdd46d68b3885fb 0x2a9c56883e90706 0x39321bac139124a) (w 0x4e40b1818f00a2 0x5940c740518a96 0x3422a5c13509e3 0xa447f426384c6)) (q (w 0x26f22a5c1350a96 0x152e67b854b0aae 0x152c0f885511f3d 0x25da2a5ccf7026a) (w 0x7c42a8857996e2 0x37ec4de457b9832 0x33dc2a5857b0afb 0x115c33084128a97))) (q (q (w 0x150400184b31e1e 0x31a259c07b02c6 0x174216868f0582 0x31e17780d080bb) (w 0x33da10ac21501a1 0x15447ba42ef8afa 0x33dc2a582ef03e2 0x494083832485df)) (q (w 0x10b60b2891c820f 0x4c22a0d14f0261 0x2a8455b454b846e 0x1aec56d8c710426) (w 0x15ee40e8555011e 0x15f64c085a9120d 0x33dc2bd8f63131d 0x15ee177861b0296)))) (q (q (q (w 0x15e22c3c1650a95 0x33da2bcc5550d92 0xdd22c3c9c70b0e 0x21c278405180a2) (w 0x5944eb43758aaa 0x33dc1ba898e89e3 0x2a8429f4375826a 0x25dc0b1898f158e)) (q (w 0x163439d83208b1b 0x163667b8329024a 0x2a8473b84b30815 0x58c4c78ac7090a) (w 0xbbc30d812512ee 0x1461ba8cf700a2 0x57e0af816312ed 0x57c0288ac7031d))) (q (q (w 0x1461ba858d19ee 0x25dc27f81931671 0x2b1c2bc807b03c6 0x8841378051131e) (w 0x33dc1ba815f0b1a 0x1462bd85870c96 0x57c02883810a81 0x33dc6fd8cf706ea)) (q (w 0x64e6628dd880a3 0x14667b842d00a1 0x443a039c1ed00e5 0x3a0c53d41ed93e6) (w 0x12ac1558f9285df 0x21dc14283ab03a2 0x385c5ad8d09140e 0x352c7a08b4d1492)))))) (q (q (q (q (q (w 0x13b42d3897513aa 0xa164ee85ef0e96 0x265a155c7351aa9 0x457c06843758be2) (w 0x268414289c6885b 0x332c69a4285937a 0x26f2242c5270a42 0x43dc0c444ab82d6)) (q (w 0x1f1a259c05109da 0xcc22880a30eb6 0x64c7008181195e 0x12cc1428e57123a) (w 0xc0c3898f010e 0x12ac57c80510a52 0x453c1c182890056 0x28f45d38c4f0702))) (q (q (w 0x28e17f8cb305fe 0xac2558af90709 0x61c51e83830512 0x1ffc4d040a38146) (w 0x64c7b080a28327 0x28e17f8a3d174e 0x257c25c8e391ebd 0xc2c2428ccb0b12)) (q (w 0x14a40b6898f146a 0x14141c1828900a2 0xe048a78be50296 0x28f40518ba7189e) (w 0x28e622818705fe 0x2474015834713b9 0x25bc4de86691516 0x4d407d80510a52)))) (q (q (q (w 0x311428080a30272 0x14603c80d08057 0x34203cc6b901a1 0x174c1a840a3960a) (w 0x61e09988308297 0xa161b785af0ee1 0xc2e64a81631505 0xf4c57886df0e39)) (q (w 0x64419b914f0766 0x3fc4274851f081e 0x39347558e771542 0x1cc1858eb91d7e) (w 0x32540b1819103e2 0x2ff464a8d7f17fa 0x58e12f80d080e7 0x184c26687311935))) (q (q (w 0x360421181a884bf 0xc2e0b2899e8353 0xf341d182cd100d 0xd466b99053078e) (w 0x1dea1c2c2eb0539 0x1caa242c17517ba 0x156471944ab8ab2 0x57409284088967)) (q (w 0x185c7f88dae8973 0x13a62ed85dc899b 0x3e6a2a0c4e51bb9 0x2d64068457b876a) (w 0x16266e489768b0f 0x258a2c6c04501a1 0x1194238846b02d6 0x11ac79789628b73))))) (q (q (q (q (w 0x3d9a2eec46508e2 0x11ac23889630abe 0x258c3a1884708ca 0x157e235847108ca) (w 0x148c28f85db0285 0x152435586b90b1a 0x96443e897716ee 0x1774439855f10d2)) (q (w 0x9661f4884707da 0x2fca1f4c6bb01a1 0x211c23881050b12 0x41612c846b08ca) (w 0x29ea12cc00d0d99 0x2d7453d43ed9826 0x1fe0f0807e88cb 0x10221a3c34714f5))) (q (q (w 0x156453e446b8056 0x148e26f8efe88e3 0x39622afc561169d 0xedc6ec4589876e) (w 0x16366a58a7a876f 0x29ea264c4c914f5 0xbfc2b845dd9f16 0x177e36086d68ae3)) (q (w 0x31022f0c02b187d 0xd8c36346078692 0x3be07785908c2f 0x36aa2c8c6c3107d) (w 0x15546f146478d82 0x7e1f0801e8ca3 0x45621f0c02b08a9 0x44c5eb44558bde)))) (q (q (q (w 0x11e0238a7a8ca7 0x86a088c1110a1d 0x195c621421b86de 0x24ac1a582aa8a1f) (w 0xb8c06842ab8e6a 0xb9617280d085c7 0x342173c2e701a1 0x834068420f841e)) (q (w 0xb6616c80d0841b 0x3421a5c6b301a1 0x1abc06846578d7a 0x198635a80d08cbb) (w 0x342338c6a301a1 0xbc406846758d52 0xb6e16d80d085e3 0x342046c08d01a1))) (q (q (w 0x214068408f811e 0x20604080d0810b 0x34203ac07501a1 0x84c068407d80fa) (w 0x8b611680d08427 0x342117c22f01a1 0x84406842338466 0x85e10b80d08423)) (q (w 0x342044c08901a1 0x97406842318462 0x96e12d80d084bb 0x8ea068c26101a1) (w 0x8f4110423b847a 0x87e11e821e8443 0xbd2111c23d0445 0x8f404b4261847a)))))))) (q (q (q (q (q (q (q (w 0x8f61b18342812f 0x210417ac59b1a31 0x1a1e06380d08687 0xcc2347c3b50e25) (w 0xbfc5c0469b99b6 0x1a7e03c87468d3b 0x15ae4bb856b1079 0x15ae2b5874512ed)) (q (w 0x25dc2b586b71079 0x2e3c75e887c8ad7 0x4140b586b7108a 0x25dc41e856b10e6) (w 0x1a8c5cf88428d47 0x92c13d82a08d47 0x14d441e427b849e 0x1f4c48b848e8543))) (q (q (w 0xa844bb46a5904a 0x21f462d883c8543 0x4140b58845171e 0x15ac43982a11086) (w 0x378441e410592ee 0x153465d42a192ee 0x1abe0f48cbe8d53 0xa82359c5591845)) (q (w 0x117a35ac0291f5a 0x23c0b1445f8e5a 0xcc4107914e8d73 0x8c415046bb82c6) (w 0x24448b98c728d7b 0xc4c3968a688d83 0x4e00b80190026 0x5e4ea816b12a5)))) (q (q (q (w 0x5ac4a58dc9128d 0x273c6bb83788033 0x271c2a38d8f1a2a 0x1342dc4313805e) (w 0x301c22880e9004e 0x276c1898b4b07e2 0x692074c2050a8e 0x30c4286872d0e52)) (q (w 0xb9c13141a5840a 0xb9c16d82748627 0x263c5638f988b73 0x1b0e23684630a52) (w 0x38a2363c5a72205 0x63c7f384250462 0x1b26047855502ca 0x1b3600185611c75))) (q (q (w 0x1b3e04783e908ad 0x3172218c60b0861 0x176c2a38ab31a9e 0x53c6b6460b89ee) (w 0xfe46918bf102a6 0x21ec598860b1342 0x1f6c3f887b714aa 0x232c46288c9105a)) (q (w 0x276c1d4897513aa 0x25941af835520c2 0xa821fccaef1222 0x1e006800b000e) (w 0x362005c54f0921 0x632006c0dd0096 0x584150404b824e 0x12a0c6d0370322))))) (q (q (q (q (w 0x26b4150404b82ba 0x1ce43164191831a 0x53419b8335073e 0x28744ff82331842) (w 0x3dd409182a08c5b 0x78c091cf9f18fe 0x5a419b46d782ca 0x34e474346eb8462)) (q (w 0x37c42e382e88e1b 0x8ea174ce2f0e1a 0xc1c7d683330776 0x23c03d82a11dba) (w 0x1c560b2818f010e 0x26da0cfc19f0611 0x5ec6ce43099c62 0x1ccc39a875b1552))) (q (q (w 0x1cae11d83308e2f 0x1a74709892d190e 0x1d1609c802b05fe 0x35a3b8c21317c9) (w 0xb94057877389be 0xbc4131477983f2 0x1ee67168e4c8eff 0x1ca3e7ce75193d)) (q (w 0x1ce27b80031b06 0x89413a83050d75 0x3440b182e305b2 0x16e2171c6750466) (w 0x19d641780d1060a 0x1aee1fe86ad1649 0xca23f3d03f0319 0x32c2403c1350426)))) (q (q (q (w 0x2b543c2481d882a 0x5a47588eba905f 0xa82418c8a109ee 0x4f663382ad027a) (w 0x8ea156c4f70f71 0x59c7d68333056e 0x1bec06842b7860e 0x9d237dc337066a)) (q (w 0x2b4c1828337045a 0x39f44c247b9941a 0x5840ae82a09067 0x20ce41989bc9073) (w 0x20f6119867101a1 0x3e0241fc35b17c5 0x1bec0b1484382ba 0x211e118807d108b))) (q (q (w 0x21a61988bd304b9 0x19e23bfc0810efd 0x1d9475782fb20aa 0x222428686d50b3e) (w 0x206c570888715b2 0xfcc1fa88131032 0x1a4c1028acb063a 0x19e653d84ed0c8a)) (q (w 0x55c20c8bd12131 0x375415484a88ecb 0x19145fd87851456 0x82432a42a98e96) (w 0xdb436a8b0d0daa 0x12a62f78f428413 0xe045d3822d0ae1 0x24c42468ee68ae3)))))) (q (q (q (q (q (w 0x1d543708f770eee 0x5942198b60891b 0x195630884fd1dee 0x1baa30fc4c50c3d) (w 0x8c43434785876a 0x8ea439c07d07d2 0x1cd41db87950df2 0xed482d81651552)) (q (w 0x2286106825c90fb 0x1a6e380822d0d35 0x1e421cdc39b0b11 0x1704003458987d2) (w 0x2542f045c18ba2 0x299c130871c8ba3 0x944a445e18e12 0x22f671290fa8f23))) (q (q (w 0x1c82490c033043d 0x248e32e86df05ce 0x3c52492c4d11c19 0xa82493c60d1cfe) (w 0x178a494c96715be 0x2a8462c83ff0caa 0xfa4367808f084a 0x79436584e10a9a)) (q (w 0x195634b897a87ff 0x24a34bcb7516f5 0x7ac7c74027804e 0x16fc304863c8127) (w 0x18f626880068b7f 0x1b9626d86e50e39 0x1caa496cd6f000d 0x31c6b88003060a)))) (q (q (q (w 0x1cae02583dd0322 0x151463687fd1259 0x158c106914e8ffb 0x24b6063857107ae) (w 0x31b463b814b000d 0x183c003414b83e2 0x11c427085bf0c7e 0x125c00344718ab2)) (q (w 0x153407389370c82 0x2ac172829c81cf 0x21408242e58422 0xa54131405180a2) (w 0x83c35e4105851e 0xc1c028428f8df6 0x1af61068562892f 0x1bee11881691869))) (q (q (w 0x1a2a1c7c38f0d79 0x2bac00345eb8bd6 0x1af637080068d17 0x98a497c5d3000d) (w 0xdda49bc7b9051e 0x1a6e1da868f0d36 0x3f6c0388d911001 0x4460888d2902a6)) (q (w 0x1c30885c91179 0x54e59987071c8a 0x317c4fd8ead0221 0x2ccc2e041118226) (w 0x18fc70683fe8b93 0x3a142e4854d09c2 0x31e40c643ff8c1a 0x159c0f2808f031b))))) (q (q (q (q (w 0xb9637482e48b93 0x2632189c20d0625 0x1ce41cb45d18ba2 0xe5e336866707e2) (w 0x174c2e183ef000d 0xfbe3068e850a9a 0x29545008bab146d 0x2f4c12d45d38b4e)) (q (w 0x10ec3364667865e 0x30c10886df04c6 0x24fc003861109fa 0x8461f480c71e0a) (w 0x23c4218165126d 0x35c14d87208877 0x3240fb84e5011a 0xfa40638f050422))) (q (q (w 0x7c431886948423 0x18c61f4808f0ace 0x20f234ac83311dd 0x5741dc80510b72) (w 0x8cc5048b2d0662 0x1a028c6f90ce2 0x97c003415d89b6 0x1a12fc6f91006)) (q (w 0x1236599848d1006 0x1be43388c0f04bd 0x16e4450425f818e 0x8cc19883b915a6) (w 0x3742383c67105fe 0xaec11d45398a72 0xaee21e879b0672 0x1a04bc09701a9)))) (q (q (q (w 0x10f6399875b185e 0xaea129c38d04a5 0x183465d8ca30e66 0x1e6e136823a8577) (w 0xe4410c86e91779 0x200e1da8e0a8dd3 0x4c2450c1531219 0x120c2ef48bd82ca)) (q (w 0x24e63ed8cb8926f 0x438c15986a10d2d 0x1a2a159c4e10df2 0x3ae3068d9f01d6) (w 0x24da345c6cb1251 0x169c3638f4f0e9e 0x272234bc3631402 0x141c18e46cb9142))) (q (q (w 0xd8c65582051746 0x24c2283c9b713e6 0x12364d7848d0e02 0x26aa2e1c5c3125d) (w 0x195400348a18dbe 0x353a32ac6f919ca 0x21f61da887d203e 0x2ccc6b285c5000d)) (q (w 0x85c13149299bb6 0x1a497c0890cc2 0x2b343e24937893e 0x151c38682e91542) (w 0x20406b493d9c5e 0x15ae09b856a928b 0x200a4a5c1e11e01 0x23c593480385e6))))))) (q (q (q (q (q (q (w 0x108c854495387d2 0x259e1198d9692bf 0x77c0ee80e30339 0x26361c58f9a92d7) (w 0x265617b8f171791 0x26d65fd8ec51521 0x37da4f0c1652169 0x195c37b49e385f2)) (q (w 0x29540888bf08caf 0x21dc41687db0f6e 0x44c312857f10fe 0x195c36488f88223) (w 0x860108b408aff 0xd7c55f89371521 0x1edc62f465786a6 0x36bc32b46f7905a))) (q (q (w 0x20ec14f835306aa 0x1fc44b5465792ca 0x26d46e688cb054a 0x342a132c2650de6) (w 0xa964e386db05ca 0x82172c241131d 0x2aec686831d2142 0x232c6cc8d628043)) (q (w 0xaf249bc87f1126 0x205215ec24102a6 0x3ebc54890530042 0x864f185a50b32) (w 0x129426282d51b9d 0xd7c3da880d0222 0x275401085f3054e 0x278c0a989dd12ea)))) (q (q (q (w 0xb942bf8113057a 0x1bbc77740218482 0x99c4e78dcf0466 0x1f842fb811104ca) (w 0x16942cc81af1f5e 0x54c4ee897513aa 0x4462bf811313c6 0x131446c83f90549)) (q (w 0x17cc37a8a4b0f16 0x8414f8b490222 0x2774172857f057a 0x862cb824102a6) (w 0x1cc4381848b000d 0x34ba088c7210e32 0x263a132cd651bb6 0x844d082a58c16))) (q (q (w 0x2bbc4ee40218482 0xb564888265057b 0x165c48885a91342 0x184435e40218042) (w 0xb965998a191aca 0x3ba010c2410041 0x2944077c0070c92 0x50c1568eab1d9e)) (q (w 0x122e27b8c9f1416 0xba462e8b1512c5 0x13dc2a38dbd1a6e 0x17ce4ee898f0aff) (w 0x24442d389a10b2e 0x418401089db0b5e 0x3932010c02113b6 0x25944ee893d1872))))) (q (q (q (q (w 0xd2c3a046118a8e 0x8612080208697 0x263c2a38e870c21 0x18461b189a11222) (w 0x1af61028cc11695 0x18d43098407130e 0xd8c83089891326 0x3ec1f885491852)) (q (w 0x26044728d131a62 0x842d385af0c22 0x16bc3088dc90b2e 0x276a203c5970b4e) (w 0x18464888407054a 0x35242a387cf1b1d 0x6bc27b816d131e 0x1c661f886bc8deb))) (q (q (w 0xbc2a389c70a3e 0x42c37a89cf131e 0x165c27b861106c2 0x45c45646118042) (w 0xfe44f88bc9158a 0x45e1d48113040a 0x1b6c6ae8249000d 0x139408b89c714b2)) (q (w 0xea41a987f711b2 0x1a84211811312ca 0x273c4c7815313ba 0x24440a989dd0bee) (w 0x276c30889a10b52 0x200208bc021080e 0x8c16388cb1272 0xd7c1aa8bfb1b9e)))) (q (q (q (w 0x840a989dd12ca 0x101c4ed897513aa 0x16a448885a50b32 0x8e08b86111342) (w 0x26844ed8ed305a9 0x8c47c84070b2e 0xd4c76b85fe822f 0x263c0a989dd12ca)) (q (w 0x23e420389db0b2e 0x45c2d489110046 0x54c4ee42d5939e 0x57c328840a87f3) (w 0x2a4446c849f166e 0x2fec6e782c705a6 0x25941a9835f06aa 0x27744ba89d50c36))) (q (q (w 0x14a44c78ac702a6 0x101c4ed80210b2e 0x16942cc802311f2 0xb5408b85a91222) (w 0x45e2ab81228047 0x39d45bb86ab1f71 0x13dc4728d130a92 0x243a0afc2e51b92)) (q (w 0x25c42cc85a90cae 0xb944e989cd0b4a 0x57c46b8c290b2e 0x101c30d859713a2) (w 0x45a0afc0231852 0x24dc548411782ca 0x223407682290f6e 0x1a4c1028cc31b2a)))))) (q (q (w 0x23143c5422997f6 0x30741e085e908de 0x2fec11482c71b66 0x814032835f06aa) (w 0xb944d240658d26 0x1e3c4ef42299346 0xbdc55f873d0672 0xb5635e8ca506a6)) (q (w 0x103c16a86cb1395 0x1aac0b48ebf0c92 0x2ddc1f880fb0d46 0x34c473a8e930a6a) (w 0x13dc4728d130a92 0x8a60d78c290452 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(3,14631420108),(5,1121520017039089871),(6,7674638256168252833927),(7,16979255381),(9,227806659116024777021059047429),(10,153933305790469),(11,876608),(12,16710811712),(14,106115489988780),(15,32039855012066195602448405),(16,7932536851990615334952),(17,9150553387812377862197),(18,16980385985),(19,7379382258550462029958),(21,12953264180),(23,15369674953),(31,136904298905686),(32,1288081174635429895),(33,9408979024647776108568),(34,8412152194057900466201),(35,38387305919405101037404213),(36,15235268758),(37,972894628239057043),(40,1148544908840575016),(43,140200685658164),(45,7969930299079092658311),(46,571996609764312246751929106567),(50,778600532259419377595662316661586114408076309577962037268),(52,47189744013587044282383003896950980625),(55,1139537164662710374),(56,19948751844240868136501252),(57,7969961830873352577159),(58,79723788034088),(60,16712015912),(62,110510113611816),(63,7969700589106730508421),(64,79723788017704),(66,84121834528808),(68,110510113595432),(70,110510650499112),(71,110511187370024),(72,123622995624126565484666905),(73,8301904132362797957277),(74,109411675840564),(75,34564106562010543295006309156171841577),(81,136904298405928),(82,62871559003799854209179781),(89,8301958159064376705157),(91,130302598054029),(97,140202632290476),(98,62870636662084321626095751),(99,12953460776),(103,11806281034482084618249),(104,1044931881714384936),(105,15237582622516415488022),(106,62871743399174749788635270),(114,1008927826794635420),(115,8744770119065946103968),(116,266413482112577029684839673137243283493012271045976105),(117,1148557008301654231),(118,419245490406791950403391823703690264518660),(119,569521334812954787342355439763),(121,1013431976379170969),(122,15504023604),(123,1040457423105220809),(126,423386195674996755),(130,1067480666646577192),(131,90170222338100),(132,172881056634404904272801227475779668123673),(134,1062182780246930390111800762393),(136,75868803088981793883685039),(139,1121514515453943961),(142,3209967671400791711748),(143,20771337599837721755763337266649415684),(144,207993875794555023565875363844),(145,7969961801733878522006),(146,84122639949876),(148,86321663205428),(150,117107988783156),(151,37782658542159797596684305),(152,12751913012),(154,84122639835188),(156,117108257234996),(157,86321663090740),(158,76473745542069733964357766),(159,117108525670452),(160,117107988668468),(161,5756068780064155664437),(162,11363433067675876794373),(163,954848893111279669),(164,7822122130718134927413),(165,8302007728899263537305),(169,140204712845469),(174,123709689569486),(175,7932559372189654589493),(177,1044926384022028328),(181,2040001),(186,1139547059999383758),(190,37782510954693660795650068),(193,7859002109165579575348),(195,123709353599129),(198,7969898751339095335048),(200,7969849211742925766788),(201,1736788),(207,7748474770410060284051),(208,986374640124461203),(209,986394433817002141),(210,267426484283608800524601991188),(211,140202833830081),(212,9408879931166081867977),(214,1121523864859902048),(217,172881056634404904272801227465333502320657),(221,66498963579883003948712076),(222,8458012418422712550114701357514758),(229,572024229194113084),(235,1585320401322893335),(246,15385052988466639962148),(253,1121520016971981000),(260,37783433336941040000999469),(262,95118829191208),(263,95118829854760),(264,2843688054661255854269637595526082991412527144),(265,90718635196456),(266,125905154768936),(267,125905155432488),(268,125905692565556),(269,37782326446710080351412253),(270,125905155432500),(271,774709854475821097),(272,1026915284114505769),(273,1026911433608568873),(274,1026915284114505781),(276,41376684031279981791895665107326640169),(277,89464348038143194538647559),(278,11745419304),(279,96218475716648),(280,11208286248),(281,15503515688),(283,125907034955828),(285,1035923583015108649),(286,46691668915620048241965111134101348372),(287,2576128491969815615465634470051868),(288,2039848),(290,3136216737648679788566),(291,263425806174914808112259227325391812529505440630980614),(292,1139540462795194525),(296,70125999554385140944257157),(297,8449410521610939695156),(298,1013430876934627488),(299,117112150016204),(300,119860929085644),(301,792724804889280552),(302,1044931881714614312),(303,1148544913002471464),(304,7084346957107567919145),(305,1044931881580167208),(306,9408979024651803615445),(307,2150158271677774314969489882955825),(308,127005539639431),(309,210015244525627),(312,140203303690433),(314,12483674284),(316,37782510824075525559132180),(317,34714633822169376530274928229000724087436835160072),(318,15938549880221713530900),(319,114859759342613973703311405),(320,8458074321168365905515481684746257),(322,14020088505352818434077),(324,139101174472756),(325,53171655395067583523121085750423593018),(327,70124080854274407325040680),(333,138554371768461),(336,9798992004),(338,1139547059596730525),(339,38386863053418398359134228),(340,34897343597550057887119129673395410492580658888748),(341,138000387440692),(342,69521204589672051367919750),(344,1139537709519003701),(345,1148544913673625790),(347,1035946121661300777),(348,13825794191),(349,5172583969359294548174121714499625),(350,9372062935482716561437),(351,127557309030589),(356,38388006895661207014055961),(357,4612172457769041264669),(359,15384998935374231797780),(360,63144820480369490933441471402446692412),(363,2213847999418284015624),(364,106114751782952),(365,11879702568),(366,572004987136647197),(369,69823878703372083495608360),(370,140204712886487),(371,11879686184),(372,77077101647232625978974365),(375,1531277205459083332),(376,11879456808),(378,193522435891291),(382,1013430875927552145),(383,1466420),(384,12550823988),(385,563003286044237884),(388,1121519467013898336),(389,1148536114023440436),(390,38387453479834795660140561),(392,548888),(393,1044930230432989224),(394,15385147558008749203492),(396,6896712543703496560643748416135188),(399,7708107968795214563182757821292597),(400,103366039732276),(401,4612068857383009550348),(402,97867541938228),(403,846774597487591476),(404,103365100077108),(406,1044958823038181577),(415,136353803935839),(416,32038858743756181790359570),(417,980554901198310718406918766658),(419,572010484829167636),(420,123709488275657),(421,16711983144),(423,127008022872199),(424,123624471543818438381576233),(441,1139534415481471191),(442,1008922871139590228),(443,106115557081245),(444,9335178530960208158913),(445,103916399468596),(446,139102986289204),(448,106115557072948),(449,106115556941876),(450,8707732500884695056524),(451,76775497453693314379677870),(452,4612122914324513988633),(454,103915459944500),(455,139099831173160),(456,139100905775156),(458,3800452665380647936007),(459,6896603643066257636832965005320244),(460,9408969986661927780404),(461,9408974490812586098741),(462,8458309563629885174702225714749481),(472,126035128835760413234176053),(475,140204511338671),(487,139101174374452),(492,4685909894469454905366),(495,4706088548475564387357162179453088),(496,990910679572750388),(497,1540300898059345987),(498,1540284404982276118),(499,140200685912214),(500,15638011944),(501,139103322087612),(502,1531271707766267929),(503,1148541614467653789),(507,1459212463857246212),(508,1139547059596271742),(511,631418941572175005027004522536),(512,9335169517714041733273),(515,7932662954981084110901),(516,105563183808564),(517,76775054659769705311027350),(518,9335174023512558469308),(519,1026932878649892996),(520,1026937276696404100),(521,1026937276964839556),(525,4095636594410358423596),(532,28413151353713248545480726),(533,9261238419633185267764),(534,136904567357480),(535,1044962122311327879),(536,1117016417613045964),(537,1035941177416278150),(538,1035945575865442438),(539,122113314269300151913193513),(540,66498779337646440900501652),(541,631419545666086870025579470888),(542,77078282306412835560415436),(543,1044961020786090036),(544,140204713115700),(545,63473212966837899587181743815665393708),(549,954848893110493205),(554,1062190941012775680964485652501),(557,68725181423645),(558,184724061036560),(559,841829452995734164010535272452),(560,15053020595190753755202),(562,572010484829167686),(563,16040190086),(564,3579091739247999762454),(565,84122707066932),(568,1148541614333436064),(569,14020088513049064382509),(570,127006546428054),(572,436899197473046557),(573,2515281262251981731508037960089628),(574,7933059331129169125523),(576,1459217412196442116),(578,76473708648580486564225212),(581,344403975091533509244241684627917357744181),(582,1148557008570081332),(583,435607955214782188190436114303638191620102),(584,1013430876934693071),(587,806228455133192232),(589,14093884498192760496175),(596,103367843513969610435272711),(597,1013427027636887685),(598,14020088513049668321325),(600,16710795288),(601,1013427027636887699),(602,1144041864137384101),(603,8781690634309627207881),(604,105563385126964),(605,136354543116503),(606,68010268698601747129802897),(607,122607224676495),(608,125906698272808),(611,8117540287063797211188),(612,436900846740611092),(613,12988021090698809409552),(614,9372085523310446231740),(618,136904298913993),(619,1135023664799686749),(622,1013428677172764817),(628,1139532215585316948),(632,118209245290548),(640,16711688345),(641,574474001664461021613125083268),(643,567642167967481853520271989511190972112937),(644,15101239496),(645,2251609936497299083896645445173292),(647,8458299659199629918008132288028713),(650,1139547610291863716),(652,2213848002167801323525),(654,125359158239381),(657,923344037020311688),(666,16711852233),(668,552186547448562092710214901893),(669,1139534415213011132),(672,7969898772232433508497),(673,631418941461494533986939224198),(677,125907034619956),(687,959382182840967301),(689,12617809972),(690,4828284216538656316666435257155900582643572754),(693,959350843269857414),(694,8052730660229118212312928069328921),(695,490947339595644932),(696,106115556081704),(697,1950163646374445104),(700,74961333821370200239407156),(701,1148524020469309585),(702,954873082635100253),(703,77078171576403299642450077),(706,126035018123768025208995866),(707,125904013918248),(708,1062962225491607592),(710,1585320401457307733),(711,574473095154568256077478568134),(712,33551455035463848864268334),(714,139102986444973),(729,4686022481711024578585),(732,12483698728),(733,4685896368825488080947),(734,479138177808791629520348145696749822427164),(735,9408852907918848819360),(736,139103322218702),(737,123709890871453),(740,1013420427614298152),(741,1013427027905683604),(744,1148541614467260468),(745,15385147560759206051860),(750,53332153114649),(751,4021840609816753848364),(752,345768926414258358594878222341092171448361),(757,15385147560759608909850),(761,9150575970689754570878),(764,1540300897656692758),(767,1040449725517078681),(771,76473118393303623680966832),(773,9335169512216416821405),(778,123160269340877),(779,6567730009708702474301),(782,564567459035597412695129890952),(783,12986944728738600443921),(789,7416370328337436999816),(790,15238051006223309529128),(792,1013420430030217256),(793,58492928527080002236423596970835386388),(794,9408875425917187055816),(798,123709689569484),(801,169880385167380),(803,32946918338680239438708780),(804,15436906723),(807,1031430429486719028),(808,64987179291706597158600849),(809,3394583760614417702934),(810,1148544913942257870),(813,140204511576257),(814,15638241320),(815,138555176222816),(816,128108474212392),(817,15369666644),(819,7047507506656709771304),(820,139104865665236),(821,1130533264211607716),(824,15638257704),(826,8560257615390850482216),(828,17614360282429496646496306924706144276),(830,118207835963539),(831,257522056684620191652699734036),(833,139103456428220),(834,4543774792309250213739999916032136),(835,1044941227563221032),(837,9408870925616027345049),(838,93091900251237576014536729),(839,140203169161404),(842,15033171992),(843,8458074319959292453412463599534124),(844,140204712779969),(845,1148544361769967656),(846,117110606078004),(847,16711876648),(849,9187446902900583858229),(850,69122431909304874053482025743905136658),(851,1148538315999994006),(852,9408852905719624179862),(855,8301827553025110147208),(856,127007486189744),(857,68009936571630681253355656),(858,968365190423847046),(860,8560194564996805632040),(861,1031443075682607240),(862,31133566403657354145243156),(863,572025879401078837),(864,703224901470980851875917242428),(865,9150584977888606625942),(866,1148557009845133503),(867,114852565035850290759737397),(868,9150553444991278194728),(870,574473699359210129510244614277),(871,7969930299079226761256),(875,972895729965310105),(876,1639378441399271468),(882,1071980420131061933),(883,572004986129686536),(884,76473007492139706985095220),(885,118210251776040),(886,1135037413527748780),(891,1950094376336465940),(893,118206560108584),(898,12953297049),(899,140203235115048),(900,1144045712428351662),(901,1148557008838598869),(902,7969952819826344042629),(903,17114833089),(904,1139548710005170348),(905,126456790761660),(906,9408812373322373472404),(907,42374254154377921206867814663738065049),(908,59543397100196222292271124),(913,1117003218775326857),(917,569517707924716391022665662617),(919,1927607717301207090),(930,623991301004412292062035476521),(935,1711436584052072507),(943,1013431975439507609),(944,106115489857681),(946,31133049957863237821300743),(949,1720444885033271343),(952,959350842195345448),(953,7563957783479456989320),(956,4543767364668903820993908263944232),(959,1044925283235307560),(962,1148536115432579112),(963,51178016225478991900676069276831260692),(964,139102986444974),(968,1139534415010627648),(973,1035923033259294761),(974,1751936540138848260),(975,3481897),(976,1139536613296578748),(977,1787965337157812228),(978,1032512118910716586802417246261),(979,1751958533056086060),(980,1823994134176776196),(981,1842008532686258180),(982,7748326147773932134452),(983,15385147558008749203476),(984,228700096462856),(985,8301994212603360124980),(987,3547445),(988,140199276494888),(989,1148548762434142399),(990,228704928890967),(992,3318029),(993,3350797),(994,981902929958609095),(995,136354073288905),(996,1148524019664003225),(997,1787960941393371154),(998,250083535267882063511752671273),(1002,3449113),(1004,3514649),(1005,3547417),(1009,31434469571377318393446417),(1010,3416349),(1011,972894628239057032),(1012,3514653),(1013,3547421),(1014,3383583),(1016,3547423),(1020,31433842382078812268707848),(1021,3547433),(1022,123709488275616),(1023,16711843924),(1024,1783483730447679532),(1025,140200685805713),(1026,1819512527466643500),(1027,846760851511083048),(1028,959377231817392261),(1029,32039854998555396720312336),(1031,1878068121400131634),(1032,3252549),(1035,1139536614907257008),(1038,11400984111059867287590),(1039,65289669037080275546341511),(1040,139098758094900),(1046,3547457),(1047,4686022494354267422768),(1048,5152358512251300075353120095928455),(1049,15033639008),(1050,3318097),(1052,10268893316),(1053,139102986289309),(1054,127005405282344),(1055,1387177408666705940),(1056,14610298737421724516418),(1057,140200685805715),(1058,1044926383082504232),(1059,1044945624535982120),(1061,2988723844902211919876),(1062,5132066193082262229850078413594677),(1065,963853893275656326),(1066,106115489980583),(1067,2398355975300804952081),(1068,1531274456545517588),(1070,876630),(1072,3449175),(1074,3514711),(1076,8560140528398481260584),(1077,15385134050510213914643),(1078,8560320682279919001733),(1079,119687567144357779625852969),(1080,139101174177937),(1081,110513871708200),(1084,1585335794821341201),(1085,3514721),(1086,77076990962256886170329129),(1089,1040455223679312073),(1090,2535603289261842429467073706270749),(1091,3481957),(1092,13134568225872583925796),(1096,3481959),(1098,140204713123892),(1100,140202833797292),(1101,1135013220513448086),(1103,1032518465439133596883513319444),(1104,1031448023216292013),(1105,8523368657784785150085),(1106,76775939553963615659139092),(1107,1044948926493753519),(1108,9408979012007151444116),(1109,1040455222470844551),(1111,4686035995257544884284),(1112,9298172441277165543580),(1113,8458022326779394266463513256206342),(1115,3579091736498750930966),(1116,9335065928324669931654),(1118,118210251923508),(1120,4686035996357056512053),(1121,1134992872366907445),(1126,1013398437112283152),(1130,1265581320789745743),(1131,14227914836),(1134,1908967),(1135,103915527053364),(1136,3210003713942578470932),(1138,1121518367771648213),(1139,51177427936563469212387987540404125700),(1145,7416370328338242347144),(1146,127008761307337),(1147,10330415394599534272529),(1151,11007066164),(1152,1044947826982265005),(1153,574474001627545014367587459225),(1154,990910679572750483),(1157,8301998716202987495557),(1163,1261055727171215367),(1164,968391031362986036),(1165,9187491979583754051737),(1166,140200685781044),(1167,10330460422898958106632),(1168,887303695665373225),(1169,125908041441320),(1170,76170628670472686065541273),(1171,631418941572179510276503748808),(1172,1148557008100319445),(1173,97868145918004),(1174,12952436776),(1175,1031434827398684712),(1176,139100905914420),(1177,1116996071815430196),(1178,16912449632),(1181,436896997979660308),(1183,125907840344240),(1184,9334921799939770204295),(1186,62870636526974683537514536),(1189,7563957790077264994440),(1193,7969952819276588195880),(1194,1026935627428962436),(1196,1117016417478754461),(1199,8523368657784785150148),(1201,136354073264332),(1202,572010483352567861),(1203,1148545463832068136),(1207,136349710737540),(1209,9408956496203809456180),(1211,136349240836228),(1212,9408852905719489896601),(1213,1071984270032773325),(1214,86321931657268),(1215,65289853509024612403519621),(1222,1139516821348786321),(1226,14094060152324136615987),(1231,140199276494900),(1237,1062975421241958576),(1238,12751806599),(1239,140204712960188),(1241,138552828133500),(1242,519972560299817519759766127567471764783148),(1245,127007486189734),(1247,1139533865390080096),(1248,129757942767783),(1250,1013431976714739913),(1259,11745280052),(1260,4685968444013859799102),(1264,968380034703523993),(1265,292768064599400468),(1266,5030592245342030360152408532910228),(1267,7969795168547397214260),(1268,9408956494009484419229),(1269,1720444885033271358),(1270,70125999540869944216985732),(1271,14021056788617746849869),(1273,3416421),(1274,3468379737509561810952),(1275,1013428127350202515),(1276,1540284404713701401),(1279,3383639),(1280,3416445),(1281,38388006895683749955411997),(1282,4612235516962065334364),(1283,4612235513113774637133),(1285,702645114753835061),(1287,1265563178176782358),(1288,391842307055493139),(1289,1540282755446104086),(1290,1130524467246309524),(1291,9335115471769868869780),(1293,1031422181135917108),(1294,3383679),(1296,1013428127551529110),(1298,7969952822025367101492),(1299,9335025395928627650612),(1300,3468379734762661847065),(1301,13208364209916567396422),(1302,1062963873215545519),(1304,12953321524),(1305,14563876948),(1306,14563311640),(1308,14563409944),(1309,140204712886460),(1311,3468402264857574031380),(1312,7084410015748688412725),(1313,4612235513111626752041),(1314,9335097462319832858797),(1315,188022595969049),(1316,4686022494356415168604),(1318,119307280056404),(1320,1031445275377049801),(1322,3416405),(1323,11806389120873141706761),(1326,3579091739246523285552),(1329,9335065929974407209105),(1330,3449173),(1334,37782068178760806374227988),(1335,1013427028241260745),(1336,1013430877136019657),(1338,11806479192864413949969),(1339,19647332235247981995261972),(1340,16711876809),(1341,8322211925),(1343,53174799168554637821301394886822797337),(1344,140202632290356),(1346,16913473660),(1347,1013430875927609497),(1348,959364588843016244),(1349,1116976830227316788),(1350,139103590645948),(1351,139104060145843),(1352,262470492037476332793191841836),(1355,117110941655092),(1356,1062963875161702575),(1357,139098758209588),(1358,117110606028852),(1360,968384434159108228),(1361,30528845324997551448104985),(1364,140200686010518),(1365,572004987136352281),(1366,12751790132),(1367,1139534415078727881),(1368,1265619802891370516),(1373,3416373),(1375,139101979771037),(1376,2793781),(1377,9335083938325132976273),(1379,14563876950),(1380,900805697582309397),(1383,4612140932571649646633),(1385,17114325164),(1392,3383655),(1393,1720444883154198590),(1394,1139541563179573456),(1395,999917878961815702),(1397,1139534415682797773),(1399,572010483352510493),(1401,139102986444852),(1402,138546787024920),(1403,1720513056432185438),(1405,900805693085753365),(1406,15384998935372755279892),(1407,1022438075987951764),(1408,85838345315539249942134796),(1411,9408708776786176303238),(1415,37782510954696407897251876),(1416,37783433282875301464145940),(1417,14020097521897922011165),(1419,765117070277842784901568929845),(1420,7969898769480768733329),(1423,262474421489161483201370275844),(1427,8560262144832491298952),(1428,1013427027636887697),(1429,13023838211936069525533),(1431,4685896368825353805844),(1432,175930383802416),(1433,140204712845519),(1434,1139547610023682263),(1436,968358592548855860),(1437,1720497661725876289),(1438,1031422181739896884),(1445,13134545706772720951337),(1446,4686022487209388245054),(1448,4686035992510108016665),(1449,137454121795771),(1450,89464348029142593159110694),(1453,3579091739247999860806),(1455,12544222866021097578525),(1456,1148538315932745878),(1457,1711437685778513980),(1458,117108995498036),(1459,7748194943147648823083879971110956),(1460,3579091739246523301948),(1461,122060220833945),(1462,983009019209995691254937231378),(1463,139102986281012),(1465,4612235510914549719069),(1467,136904768676053),(1468,9298230997419579539660),(1470,4612235516959917588540),(1473,1117016417478811854),(1474,1531291499445788692),(1475,139102516387892),(1476,9298230997419579277484),(1477,193522570109020),(1478,1261030437330010129),(1479,4612122914324849532953),(1480,1071986468787331217),(1482,954848892909838389),(1483,12618469214426065682454),(1484,1711498158918287452),(1485,1207024624592855044),(1486,5679337158002905149120721946222617),(1487,16711868629),(1489,126035128835757662777286697),(1490,9150584978438899777668),(1491,106115557081140),(1492,125904350126132),(1494,15385147558010427047996),(1495,153940822007828),(1496,1139538264443338916),(1497,30527775260712291088408584),(1498,28412966764657727445843988),(1499,103366039478324),(1500,864795044049289269),(1501,584376917663376681140766351505),(1503,1139548705977974836),(1504,1878051627853185044),(1505,28412966764657727714304022),(1507,980554900497293909560847351874),(1508,1720444882952634419),(1509,27808430166937916458303496),(1510,8597146621932096512134),(1511,153937466564628),(1513,12819341489),(1515,3394583760612538630164),(1516,1126004373065261210),(1517,1013430876934217873),(1519,140204713033918),(1520,572025877991792693),(1522,117108995465268),(1524,1878069769794920477),(1526,137454121820307),(1527,15790975927630359339028),(1528,1261054628464893974),(1530,136904768675993),(1531,125907840344228),(1532,136904835760212),(1533,314470321470415540720478142508),(1535,783716505653289012),(1536,1441187618913329169),(1537,139098758258740),(1538,15089999660526313381934),(1540,1441220604597764125),(1541,1720444884831887425),(1542,484579372508127609298420768501293839138852),(1544,38387232159450403762200638),(1546,2040037),(1547,136904298725440),(1548,16711950551),(1551,16980123808),(1554,423386199433322521),(1555,16711950549),(1556,2040039),(1557,139650863194285),(1558,117657945956485),(1562,11141300276),(1563,118761685827731),(1564,136353871487108),(1565,1585335794821480477),(1566,1148555359034204353),(1569,8458299659199629899992081759641641),(1571,1148541614803247264),(1573,136904567431369),(1574,38388006841633956350369812),(1575,127006546477231),(1576,1148541614534811808),(1577,13356122247),(1578,139648044269620),(1579,153937466564616),(1580,8560302678878136598664),(1581,16711950537),(1582,614084758375580238029186572422),(1585,8264825944947502260245),(1588,139654688579710),(1589,14161526950),(1590,1013428677844263072),(1591,37783433354946641343717405),(1594,9887797135016103903245),(1596,7969898751339095335045),(1597,47522051017481406482645613344060481540),(1598,17047396478),(1600,1013430326977044532),(1601,702645110458195989),(1602,7379400260851188899893),(1604,9335038906726570270873),(1605,140200686010534),(1606,136904567349461),(1609,65894427067769522454855813),(1612,12483698833),(1613,140204511650014),(1614,17046683732),(1615,5756068781163868618805),(1616,1071982620496699568),(1618,31133566403653505653219348),(1620,1144019871287713966),(1622,990910679572701236),(1623,16040476847),(1627,13208364209916567396390),(1628,14647975849154721423385),(1630,628943061641223229214865694773),(1635,76775349870719781553152165),(1636,4686035998008270356542),(1638,4686022481711225905177),(1642,139103590424753),(1643,1004350551364116505),(1644,193520556818509),(1646,11363464594522804396052),(1647,7748434234164989026331),(1648,1720444885033402430),(1649,1720444885033214017),(1650,140203236532443),(1651,1135017067729657917),(1654,10330361342607443001361),(1655,1013431976714764495),(1656,1148541614803321039),(1657,1044947826982125741),(1658,250091696365813772688004620293),(1659,14362550358),(1660,8560329700476303515784),(1661,106114550431894),(1662,1139540462392541341),(1663,76775497453693314849685697),(1664,4686036011752366972993),(1665,1135037413527748797),(1666,3468379732013882744852),(1668,4686035998008136097852),(1669,9335115471767049961629),(1671,2150190453584585897409895756611588),(1672,140204712779966),(1673,1121517267924459716),(1674,1130522268155822230),(1675,4685909890619486216217),(1677,572025878663102524),(1678,38386973864499874327928857),(1679,572010485097603134),(1680,8117540287063797243956),(1681,1585336894333083733),(1682,76473118312215738227761288),(1683,193520556793941),(1685,38386973864503724162400276),(1686,5679337158002905117586178705793049),(1687,1148554259388358860),(1688,1121517267924459668),(1690,116009483796532),(1693,990910679572586548),(1696,1013431976714281105),(1697,3137817),(1698,1585335794821406800),(1700,990910129817329812),(1701,1585335794821480533),(1702,1711436584052023325),(1703,972895731106521223),(1704,972885831676248197),(1705,17614360255194815450199064448174727207),(1706,103366039601204),(1707,3099395315889445421062),(1708,999917329072070806),(1709,8117526774615043514420),(1711,1139547610291929276),(1712,4612172453921891459101),(1715,436899197472710678),(1716,1148544913673625793),(1717,13134568226422474448964),(1719,1013428677710028960),(1720,12953534641),(1721,1441221704109383721),(1722,436899747228958745),(1724,74959304481359860092436614),(1725,126034354081518715711144013),(1726,5801467373239612149856074912153618),(1730,1013430326172065945),(1731,108312969494662),(1732,175930249584699),(1733,1711471770773463132),(1734,89464348029139843910148101),(1737,1117016415599337500),(1741,77077581316609641717039261),(1744,140204712624301),(1746,4686035998006323953693),(1750,121508518396059),(1752,4686022485558174400572),(1753,14905446628855839596585),(1754,127558852821167),(1755,138555176984700),(1756,106115489988783),(1757,38387896201692564689477661),(1758,9408956488511255027847),(1759,574473094970082798742581878982),(1760,9150598488687086141597),(1761,21104030009141631691574042389962506284),(1762,68725651284027),(1763,3579091739247865643028),(1764,16711868617),(1766,4685968442362645954608),(1767,572017632325673008),(1769,999917878962102407),(1770,1720444885033402462),(1771,9408974512256620175567),(1773,140204712829133),(1775,1148541614735728785),(1776,2040009),(1778,1067478469435760772),(1780,1441187618913361937),(1781,11363757328497979400217),(1782,1711498158918041660),(1783,70125556787483128968192145),(1784,1148538315999994054),(1785,1148544913740734662),(1786,1585406721173233756),(1788,1013430327178879126),(1789,16711868569),(1790,12986944728738600427537),(1791,1441220604597739537),(1793,16711745600),(1794,16711950489),(1795,9335065929974743072916),(1796,139105000005852),(1799,1139536064413335652),(1800,15975150612950527803412),(1801,972875386315767943),(1803,3579091739247999860758),(1806,572025878662783005),(1807,127006345150599),(1808,38388006895683748747452445),(1809,85837127740363342447091732),(1811,1950081180317696017),(1812,972895730300928153),(1815,1148536116775346377),(1816,16711983320),(1818,8153897781426362400790),(1819,76170628643448888942133404),(1820,1135030266232430748),(1822,37782510954696409709248534),(1823,76473708689114533082038432),(1824,990912328840544404),(1825,572025877991792700),(1826,140204712632477),(1827,193520556761168),(1831,16711860310),(1833,12751912999),(1834,1261037035473543173),(1835,140202632167596),(1837,1724948480633724969),(1839,1753174),(1840,1062977070509400240),(1841,1540353673946374166),(1842,9408979019155319357629),(1843,1040450275608535175),(1844,9335025395928023670917),(1845,563003285842878486),(1846,1013431975439237273),(1847,1148541614467653792),(1850,990910679573217413),(1851,139653010940109),(1853,1445725305884565583),(1854,16711753881),(1856,436899747228958742),(1858,1013431976714756297),(1859,8117540287063193264261),(1860,1013431976714305681),(1861,4686035991409254187037),(1862,13023838211936405069853),(1863,140202833731774),(1864,11363577191111095369757),(1865,990910679572783251),(1866,1139540462862344349),(1867,136904567431383),(1868,436899747228860438),(1869,572025878327337020),(1871,70126220946839223790018693),(1872,9335178530960543547549),(1873,51177326569086128661915355073256505350),(1874,1441187617906696221),(1875,13134550210372281212969),(1876,103916332499085),(1877,972895731106570390),(1883,1441187619047546897),(1886,136904768757975),(1887,972895731106242695),(1888,572025878327336989),(1891,15385147560757058314260),(1892,66498890031595290337804420),(1894,1008928926910300366),(1895,1139528917520589001),(1896,9335025395928627650713),(1899,139102986592444),(1900,139101979516989),(1901,1044961021591396497),(1902,1040449724912705683),(1905,9408852908468806017232),(1906,1013428127551504537),(1907,1148555359772344495),(1908,15089733919008555704326),(1910,572025878663045185),(1912,4686035992509906690073),(1914,139104865493118),(1915,999917328870744217),(1918,9187469458837173674137),(1921,900803498021822473),(1922,1148545462221480112),(1923,129757943029936),(1924,1950094376940412945),(1925,1585335794821365789),(1928,68009493665100585403318407),(1929,193520556802135),(1933,1441187619047645213),(1934,140203236507859),(1936,423386197285609491),(1937,16711360614),(1938,119687567144357779625836585),(1939,8302007697010741919892),(1941,140204712960220),(1943,16711852185),(1946,119860794826885),(1947,4686035992508765642769),(1948,136904567349401),(1950,591805464962424588981524570308),(1951,136904768757973),(1952,4686036004055785652309),(1953,12618036868861837647879),(1954,9150490364358582894632),(1955,1540282755445891091),(1957,4686036005155297280085),(1958,175930383802428),(1961,140204713033900),(1964,63145226128565795207236617598166122512),(1965,4612122919274128515094),(1966,4612235510914549817373),(1970,38552277399015948238422725936553730244),(1972,1878069770264731677),(1973,9408839397670124757139),(1974,4685909894469320687636),(1975,4685909890619486216212),(1977,1261030437329993745),(1981,7969952819276588228761),(1983,140204712976574),(1985,14093884498193632993367),(1988,136904768757961),(1989,563003285574426649),(1990,1130522268021588116),(1992,1130524467044843668),(1994,119311306506264),(1997,869299194304897169),(1998,10367453012780516810777),(2000,1139538264174731440),(2002,1013431976445812881),(2003,1139534415213011092),(2004,139101979811997),(2006,14429765779),(2010,1139538263033618577),(2014,8117526774611486359576),(2016,1126026365982359730),(2017,16711680064),(2019,1040449725718405317),(2022,3468379745755899019284),(2023,1148554259522642124),(2027,1148541614467260561),(2028,84627906768339931943206918),(2029,1787965337627713540),(2030,1013427027637182621),(2032,1751958533525987372),(2034,1121515609998917656),(2035,1116979029519540358),(2036,9187487472685860585624),(2037,1010265461440143036158426333250),(2040,1144037465621504206),(2045,140204712665277),(2049,1139547060267884750),(2052,13208364209916566986790),(2053,122060287959187),(2056,11363649242107862130708),(2060,139104060407987),(2061,954848886466486293),(2063,118211661512857),(2069,990909029500002437),(2072,1540300897388216345),(2077,972895727750684808),(2078,11363649245956354154516),(2092,119688342114800850189107244),(2093,118210252030105),(2096,572025878662881333),(2099,15384967400829514850329),(2100,7969952812676565639318),(2101,11363649245956354228265),(2102,63473212966837899587181743815665336364),(2103,1387177408666705956),(2104,14093884496543895789647),(2105,631419546219547743431612039302),(2106,3991977687542609296293890848450006720660520964),(2107,2150098845719447346883892655210500),(2110,107598235323386772274356229),(2113,15089828501747556081668),(2115,14905541226988472623148),(2117,13208422760010325221414),(2120,435579043897361968613270922097335309008913),(2126,93091014645392451370721300),(2131,1000352269719158944143560359977),(2138,106114818867350),(2140,1148544912062988454),(2141,14610298719827592028177),(2143,11363487112520941248532),(2145,8449622206189340754073),(2148,140203236565190),(2149,1013430875927584921),(2150,119688268305299409180672066),(2152,140204712976577),(2153,1139532215182163996),(2155,1783483730917580844),(2157,1139534414273028249),(2159,3991983132392807325053001755931206494487461892),(2160,11363433064927097757716),(2161,140204511649982),(2167,140200685994144),(2170,9408870925615087616175),(2173,17114579116),(2174,140204712665183),(2177,14020088505352482988085),(2193,1261055727976554521),(2195,109413353537668),(2201,9408965503956914069638),(2203,140204712886445),(2208,126035128804232467466305562),(2212,1139516821348941998),(2215,12953575596),(2217,436896998315434009),(2221,109961364037655),(2229,15101075613),(2233,1116978479696093205),(2237,9187491944945446731924),(2241,136354475008087),(2242,5571488736138276520001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec6988dc91301 0x248433242d58b2e 0xce670487311762 0x3afc4408a1d1329) (w 0x1a8c6528b4b02d2 0x39d474985e507e2 0x13dc4728d130a92 0x20c409e43c19346)) (q (w 0xbec2408ca4827b 0xd4441b848f1caa 0x1f4c41282050456 0x1a4c44f885d0fea) (w 0x8a429482d50782 0x84203802302be 0x4f447542fb8b2e 0xd466e485291fca))) (q (q (w 0x37241a8895d05f5 0x8a43c0861b0782 0x101c01182d50b2e 0x1ffa16ac15f0042) (w 0x8c2cb82d51dfa 0x2724017899085ab 0x152409e42fb9346 0x21344cc413d9b92)) (q (w 0x186c17d8dc9027a 0x8c0af82290f02 0xb542cb8021080e 0x34c473a848a8453) (w 0xb5661484f70a92 0x1cc43ac8a4504e9 0x10343558e091772 0xbee6e482d51332)))) (q (q (q (w 0xbc5058c9f0559 0x13dc2a48d311cea 0x30a417d89a31392 0xd461df8dfb05f7) (w 0x165c6e482d50af9 0x344c08587188783 0x268c48988c311f6 0x37ec2cb83510782)) (q (w 0x8c20380210452 0x1b6c19c422982be 0x9b44c383398d56 0xd462cb8dc91076) (w 0x27243558db70e7d 0x2574032435186a2 0x44c47443c191d2 0x16942cc885d0782))) (q (q (w 0x14a46e482e51326 0x1cb433f43c18b2e 0x11be3498205194a 0x37ec1a883c11509) (w 0xd446e4857c86a3 0x8c0af82290a0a 0x14ea010c021080e 0x8e7d387fd0382)) (q (w 0x1af20afc9b71332 0xfc420780fb1db2 0x344c2a48d311cea 0x9b419c8dc909ee) (w 0x57c6e489811076 0x57e41d826d0672 0x265a037c06f1371 0x70603c8b771d7a))))) (q (q (q (q (w 0x165c614806f02be 0xd8c597406f8042 0x18344e5415f8bca 0x15240af83091d2e) (w 0x26e426a898882bf 0xfc407d815f0d7a 0x30a44728d131a62 0x29c40fd415f86c6)) (q (w 0x1e7c4148b3083f7 0x3b8c036824f134a 0x136c26e88d105a6 0x81434981fb000e) (w 0x3a5c2a7800b1332 0x57c46b899711d6 0x8a60fd815c82bf 0x265c1a8c00b1236))) (q (q (w 0x57c0e043c19dfa 0x165c037865f0782 0x37244c2406f8042 0x44c7ce816e82bf) (w 0x10cc68a814d11d2 0x12741f884110006 0x246c3208f03038a 0x136c26e877706a6)) (q (w 0x1a7c00386e1157e 0x3a5c2a7800b166a 0x30a42828dc902be 0x70603780210b2e) (w 0x13943ec8baf08b1 0x2614469881b0d6e 0x1af43f1831d07e2 0xd8c18482050d26)))) (q (q (q (w 0x318c61489b90cbe 0x154c4c2430991de 0x1d1a184c3090783 0x70418480790782) (w 0x141a184c02100de 0x30044128f391576 0x7844698c2906c6 0x1e45fa4117822e)) (q (w 0x70432f8309022e 0x72a03cc06f0042 0x17941b181178e96 0x81408987e28397) (w 0x272c46d88fd0d26 0x3b8c31b81cb13a6 0x7ec00384db09ba 0x30a42cb8e970016))) (q (q (w 0x840e0865f0a9e 0x165c1a8807900de 0x153c34f406f80f2 0x1be03c806f0383) (w 0x2ee424e87591d51 0x136c1f583f10eee 0xbec00386bd0dc2 0x23ac80d8b350016)) (q (w 0x24241b083bf05aa 0x153c34f807985aa 0x197c16a88d7132e 0x29441fd80ee8397) (w 0x327c0a182ad1d56 0x15246988e751416 0x3be61484f71a26 0x18dc50e8b3b1349)))))) (q (q (q (q (q (w 0x427426d88131dc6 0x2c0fd8999000e 0x406c0e0854f1d2e 0x72c4cb890911d6) (w 0x326437240ef81de 0x17843ac82750e12 0x136c1f587771772 0x30a400580070dc2)) (q (w 0x165c32f8b3505ca 0x40f2005c15f077e 0x241c48686b7162e 0x50e2da83631d2e) (w 0x183431b8cef0451 0x50c48a41cb8a9e 0x72c641800b0b6a 0x57c0e0859702be))) (q (q (w 0x1bc010859701de 0x2c702815e8017 0x121c11f400b8042 0x27541d486bf1b62) (w 0x276c3a5836312ea 0x26f44d081af0046 0x326a037c00b0042 0x3b8c49384db087a)) (q (w 0x1bc4ee860d19e2 0x15141a484f70b2e 0x8400589bd1342 0xfc4833882480df) (w 0x714169849d0786 0x13741a98e3f11b2 0xea455f86e109b6 0x23e41b9849112c6)))) (q (q (q (w 0x16244c740ef8976 0x2afc370837f0b72 0x50e1b9849112c6 0x165c077c0ef0976) (w 0x2c0378021137a 0x273c25b898e8383 0xc74377828317f6 0x209450e8abb19c2)) (q (w 0x3d344f185e51046 0x26f445283a90d7e 0x23e408989750042 0x16c42cf83630f02) (w 0x2c0e089db00de 0x27741f7898e80df 0x2c01089bd00de 0x18ec26d843080df))) (q (q (w 0x45c4ee41c19c7e 0x276c1b185e50c1a 0x45e2a881e50382 0x136c4b184fd01e5) (w 0x79408b863909a2 0x844de806f0aa2 0x48a037c00b0b2e 0x30ac52040f382ca)) (q (w 0x179430688a4822f 0x244447c810b06c2 0x8425d89bc8247 0x124400341c18016) (w 0x263a0e2caeb06e6 0x276c2da89a10692 0x48c48881c1038a 0x2c01089bd00de))))) (q (q (q (q (w 0x406419941c18b2e 0xfac08b81650dc2 0x15441df81c50862 0x1bc2cb81178f02) (w 0x8400589bd0382 0x1e2c257811e838b 0x1fb450e81dd0082 0x40c08a81b11046)) (q (w 0x17941d482a71e36 0x7040b6836113aa 0x24440e289db0b6e 0x7045b5800b00de) (w 0x7144ed85b51342 0x106005806f1222 0x136c0038ce50c69 0x1be7718cf109c2))) (q (q (w 0x7042a8804113ba 0x165c010800b137a 0x6629480190017 0x8670486db0221) (w 0x1a3a020c36d19b9 0xbc4c741119b36 0x39d47e3848a823f 0x6c62a38d490a3e)) (q (w 0x13dc2cb82a5131e 0x13dc0d841c18032 0x71616c8db88363 0x382432e87570041) (w 0x3d12010c789018e 0x8cc1718fad0112 0xe2c063801c8397 0x68c4b1401d8b2a)))) (q (q (q (w 0x273c6da88f504ea 0x27cc44f88890d22 0x263446c8f730fa6 0x74102898f229e) (w 0x2a3434186d1138e 0x165c2ca8e951f52 0x24441c588f90226 0x26f40e089a10b52)) (q (w 0x76005801912ae 0x7064c785471d0d 0x24442d389a10b2e 0x263a0eec9db0b5e) (w 0x26840ee8c391ab2 0x744ed89bd0b4e 0x6843e241dd8032 0x353c62e8aa103f7))) (q (q (w 0x30e44c785470a7e 0x165c0ee8e770382 0x268427b85af1222 0x744ed87810b4e) (w 0x1ee20e0c019137a 0x7042f941dd9872 0x169c2d789a11222 0x644de801d13b6)) (q (w 0x16d46c940198b2e 0x153427089a10c82 0x944ed85970692 0x640058957131e) (w 0x251a0e0c16b003b 0x6400e81c109aa 0x1cc15040198016 0x3e547de8e75024e))))))) (q (q (q (q (q (q (w 0x165c29489a109ee 0x2c4ab801902da 0x14f42c98962803b 0x1c1448841c19d56) (w 0x6400e85a90453 0x764de800b12ae 0x7c42da87fd1341 0x255c00c802513b6)) (q (w 0x52a11fc01d0016 0x240dd414b8aa2 0x8fc0a589108013 0x640058957003a) (w 0x5d2005c0191bf6 0x8432e86db1e0e 0x453c8a44019818e 0x2343438fb5045a))) (q (q (w 0x7606383e909ca 0x8660f81f7131e 0xa8426f80c91289 0xc1c14b8d2f0c26) (w 0x23619987b90a86 0x12fc26f80a901ad 0x1dcc4b140a99a5e 0x1d6c14b86ff08ce)) (q (w 0x2a432d80c30f32 0x7dc0468c390102 0x1e141da839b0422 0x38744ee90ef0d1e) (w 0x26f401089db018e 0x1a440540219222 0x6e4838819b08fe 0x1fac50e83ad036a)))) (q (q (q (w 0x22fc45a8a031c42 0xdbc589874b0bee 0x7dc03a86b48103 0x8cc41e8c1f04ba) (w 0x1d60108671018e 0x1ad418d82f7069d 0x8cc41e825d03fa 0xdbc58988bf0f6e)) (q (w 0x19c44ee807513b6 0x2444085802104be 0x8606389bd11f2 0x30e415082310669) (w 0x2a3c14e867d041e 0x1b8c0e181c7037e 0x307c1eb914f0b2a 0x8403ac0c70716))) (q (q (w 0x17642e38006811b 0xd6c1b688008153 0xba42ec80068297 0x6fe2a3857f1c5e) (w 0xa84058820f0539 0xccc116830719f6 0x1a6a058c6eb066e 0x1f1c38d41c384be)) (q (w 0x29244da86ef0aee 0x72c50389cf20e2 0x31c4ba89d5138e 0x1b4468d836d06b6) (w 0x17dc005874b140a 0xe7c05841c787d2 0x24bc4d08c391a56 0x31c4c781c7005e))))) (q (q (q (q (w 0x1b445c58875143a 0xd4c2fb874b140a 0x2c0e189dd1a36 0x263c01781c68163) (w 0x287405881131342 0x27740058b8b10ea 0x1c345d240b18386 0x70e27b84631cee)) (q (w 0x100c236841d1925 0x276a0e3c70d0112 0x23e4010808d0162 0xea47b64021937a) (w 0x2ccc0ba8264811b 0x18842f289288163 0x1f6c763887f13b6 0x189a0e5c00b0fa6))) (q (q (w 0x20ac43f8621063e 0x1f4c3ec87db1402 0x35645938d2e841f 0x5cc0bc814d00be) (w 0x151c57789dd0396 0x239a0e5c10b12ae 0xec00987b70dee 0x2fc40bc885b0546)) (q (w 0x128c18c83c7079a 0x188431388250fa6 0x72c4d08b2b15fa 0xd844ba89d50016) (w 0xfa401dc10b12ae 0x4ac23e81fa8397 0x353c61c82a10a7e 0x244427b8547038e)))) (q (q (q (w 0x2344ee41c78396 0x2365c789db02a6 0x2c0e389a10226 0x263c0e5891112ae) (w 0x8601089bd11f2 0x2aec52a88592021 0x106c20e80e8838f 0x1e0c1d6848501d3)) (q (w 0x2f241a984c3098a 0xc74311872705f2 0x287443f90e12022 0x1f443ed8abb13e6) (w 0x8142a3800b0fa6 0x17dc3b1802f138e 0x5d20e5c0b113ba 0x13dc0a681b11d56))) (q (q (w 0x129407441fb8a8e 0xd4c3c183ad090a 0x139439382f91792 0x4384808831d0c46) (w 0x27cc50e887f11b2 0x1f443ed81cb1576 0x8142a3800b0fa6 0x17dc3b1802f138e)) (q (w 0x30e2074c0b113ba 0x5d43e28eab12fe 0x236427281b10b8a 0x7ec074816f00da) (w 0x26f427b802112ae 0x3b3c2a388f90216 0x27745778911131e 0x3a648889bd0162)))))) (q (q (q (q (q (w 0x3f6c0e9861f1081 0x6c6036809b02de 0x1c8402f869104f5 0x236427282f301ae) (w 0x255c1db80c90362 0x6c604c897513aa 0x1f045cd806b123d 0x9e453a8c091b66)) (q (w 0x1b443a4874d0362 0x3534142876d0912 0x221c45f81b50372 0x1edc3f48e2f1b7a) (w 0x1fd443b89dd1032 0x37ac5f788250fa6 0x276c1b78ec70592 0xbc4e3820501d2))) (q (q (w 0x2c488810b131e 0x844de88f913aa 0x3aac0088c3881d3 0x20445a5896307ee) (w 0x2a440a5841b0aee 0x1b4c1d684c51baa 0x40443b48bc90c46 0x27cc5008a1d10fe)) (q (w 0x1f4c3e887db1576 0x13dc282897513aa 0x2c441b6835b0bee 0x52e00582050e96) (w 0x1c3462e867d0541 0x356475581c11fe2 0x13dc2a38d4f0386 0x23640a5816e8363)))) (q (q (q (w 0x133c228897f00be 0x30e43868403083a 0x276c0e181b1029a 0x6fc4e389dd0c16) (w 0x23e44c7802f0a8e 0x52e0748021137a 0x2314125826b1a1d 0x1fb40ec41c18fea)) (q (w 0x92c05d85830fe6 0x343c00f8d57101e 0x41bc5a5830f0da6 0x2aec4f98ba30a1e) (w 0x236432282090382 0x25fc348805f139e 0x133c2278c9312be 0x100c236849f083a))) (q (q (w 0x6c40a68c390e1a 0x276c102874b0bee 0x6fc30589c713ba 0x2c4c7802f0a8e) (w 0x14144de897513aa 0x3a40a580ff021e 0x34b200fc02111f2 0xeac1d687db06d6)) (q (w 0x2e2c68e887f1656 0x43f431040bb8bee 0x26bc4e381c710ee 0x255c05d89dd1ff6) (w 0x44c4ba89d50016 0x23e44de845b13b6 0x2ee00f89a10042 0x271c3198ac12139))))) (q (q (q (q (w 0xec57e86ad0fa6 0x2ec1df83611d1a 0x844ea800b131e 0x7c4d08113137a) (w 0x5142b7403b91f2 0x143428987690e5a 0x44c55d8a551402 0x21dc5c583f88177)) (q (w 0xe2c3d089c7038e 0x2ea074c1130016 0x2e2c3a58877038e 0x5161c4836d0226) (w 0x44c52a8b850175 0x3dcc2bd88d88177 0x71c05d414b8226 0x5144ee814b0fa6))) (q (q (w 0x276c1c4836d06a6 0x2c4ab898f01d2 0x268408989bd0042 0xec48888f9003e) (w 0x44c01d8911011a 0x23e4005801f1342 0x1b7c061401f937a 0x1ab449f87211a5e)) (q (w 0x28846fc80068043 0x119c5c8403b8a9a 0xa5c14c800d01b2 0x7cc3b083dd229e) (w 0x361c62c400d89ce 0xfa4150808904c6 0x2ee480889a811b 0x21cc04689f702ce)))) (q (q (q (w 0xfa473080e703d6 0x31c4c7854d09c2 0x36600f8957004a 0x191c1d6860518f5) (w 0x66c04d809f0bbe 0x6e4020883f0ede 0x2aec50087ed036a 0x5bc3e987d10fca)) (q (w 0x1b43a5836f0216 0x7cc01d88d9029a 0x1e0467f80e70dba 0x13844ba89d50016) (w 0x36407b832d0c96 0x23e44ab802513b6 0x26e4c786ad003e 0x277444c82eb0041))) (q (q (w 0x7c4c784e10136 0x6c86f402192ae 0x2d2c349864517f6 0x36fc61c80ba8037) (w 0x273c21188dd1146 0x1dbc36a86d30036 0x25d44ea800b0e96 0xdbc270854d0692)) (q (w 0x271c01289db1222 0x14f40a68cec8137 0x30f40f9873311b2 0x26c4ee860d1cde) (w 0x6e43608199032e 0x1f643f488bf036a 0x206c3db8ae1110e 0x8146f588131032)))))))) (q (q (q (q (q (q (q (w 0x24441b78021138e 0x36401289db0016 0x268408989570a9a 0x23e400f898f0692) (w 0x26e0f58dc08043 0x7c4ab898f0042 0xd840058e9a8043 0x2da05dc0211222)) (q (w 0xd422c866d09c6 0x19840448405042e 0x3e843e28606816f 0x7d206cc54d06e6) (w 0xfa471f80d905e2 0x153401083bf09c2 0x27b206cc01f131e 0x1d2c58881fd17ee))) (q (q (w 0xd244d081130016 0x7c4c784e111f2 0x2774491889881cf 0x51c2a680b701ce) (w 0xfa427089db06c2 0x7c1a4891101b2 0x3a6a05bc98f0042 0x244406c89db06c2)) (q (w 0x23206cc00b0042 0x109444c900b05ce 0x2774306806f0b1e 0x13841f480b701b2) (w 0x7c4c783490a9a 0x15342ea814280df 0x2de037801f131e 0x276c06cc3631d35)))) (q (q (q (w 0xfbc4ee80b701cf 0x263c010800b00de 0xcb4384406f803e 0x1ab407b8ae5056a) (w 0x3ac05bc4e1102e 0x3a600f898f0a9a 0x1f0c0718ced0141 0x1b6444b889d0f3a)) (q (w 0x22241f983f5050e 0x1a844e78b4b0456 0x81408989750d22 0x400c0918e848143) (w 0x6d40dc80a1065a 0x1e7c44387d90fd2 0x271c84e88191036 0x44c005876301d2))) (q (q (w 0x7c4c783491342 0x24441b0806f11f2 0x2ec4ed40a18042 0x101443640bb8142) (w 0x374c80588a10542 0x263c2a686ad1132 0x7c05d89dd0c1a 0x3a617680d681c7)) (q (w 0x5bc0fa80c900be 0x8ec04c8ae7029a 0x22646e981b904da 0x427440d87d90fd2) (w 0x22c407181a9138e 0x2ec4ee860d1cde 0x24441b084e10142 0x2684089854d0016))))) (q (q (q (q (w 0x23e400f898f0692 0x1be01083bf00de 0x268401085d501dd 0x1bc1f789dd0692) (w 0x2774073801f131e 0x844c7806f07de 0x1b0a00fc00b003e 0x5d42ca40218c26)) (q (w 0x40ec3bc87b880df 0x400c08b409982ca 0x8b425a8cfa8143 0x31c068826302ca) (w 0x7c4c7808f07d2 0x263c1f480c70876 0x25da05dc957003e 0x15540398809056e))) (q (q (w 0x270482d407382ca 0x1b6c3d0838707a2 0x38e60f86ad19aa 0x66c0cc81970035) (w 0x22240da81b9050e 0xfcc57088870fd2 0x1af440988191036 0x6e1028119063a)) (q (w 0xbdc29f881d0635 0x9b41d989e1203e 0x3947f840e782ca 0x33ec11d85951ba6) (w 0x5942aa822701ce 0x10741e884cc81cb 0x1554714905b15ce 0x2e5470940e782ca)))) (q (q (q (w 0x1c4c42a832b0476 0x191407380e506a6 0x38c4e382050d26 0x4644e78555183e) (w 0x2ec03989a11222 0x38e00f898f12ae 0x464071808113b5 0x2c4ee80731342)) (q (w 0x263c48889d512ea 0x2ec4ab89cf003e 0x255c05d887d137a 0x1ce00f898f0aaa) (w 0x258a040c2bd1221 0x8435382b90132 0xfa404781650cea 0xefc00f898f0aaa))) (q (q (w 0x2664de80730102 0x17944ed8205161d 0xbc5b580b1138e 0xd844c7801f0016) (w 0xa4413040b19222 0x2fdc4d7893f0116 0xb1c5aa40bb8d76 0x65c44b8d0f0f4e)) (q (w 0x6e414386d90332 0x221c3f48889036a 0x206440d83f50f3e 0x814349909d0d7a) (w 0x1b8477380bb138e 0x27544ba87630eaa 0x46423b8361077e 0x6e43e08c748177)))))) (q (q (q (q (q (w 0x1fa46008ea5100a 0x2fbc41283a1074a 0x276c10d8be904f2 0x2c44d081190176) (w 0x1a9c3e3896308ee 0x20404c81650042 0x2c4e7807306c2 0x263c2aa891113aa)) (q (w 0x23d2039c9bd003e 0x5942ff840b0e6e 0x1cc040c4230aaa 0x240a04cc01f131e) (w 0x42e46f887370f8e 0x108c04c80b19be6 0x263c2aa80730d42 0x6c4e34073803e))) (q (q (w 0x18c44ed8cbd06de 0x36140128c6d12c6 0x27544ba800b03e2 0xd244d0801f0aaa) (w 0x273c488898f00e6 0x2884050409993ba 0x263c039801f02ca 0x31641f8821a8143)) (q (w 0x155400583e9011e 0xd244d08911003e 0x2844ed898f00e6 0xec65e89c68177) (w 0x22fc3db80bb213a 0x59405089db16c6 0x277404c895706c2 0x244408c801f0016)))) (q (q (q (w 0x263c03983491342 0xe7c39d82ba8077 0x81453b81651dee 0x255c4e3836305a6) (w 0x25e434589db11b2 0x3ac3068fd707fe 0x138400f85550076 0x1cc1a489a10232)) (q (w 0x25da01dc911131e 0xec76e88ab1146 0x263c2aa807309c2 0x1b5c4ab403b803e) (w 0x7c4c785550076 0x271c36d824880e7 0xec364801e8133 0x222c78488d88143))) (q (q (w 0x271c2098b4b00fe 0x115c22886ad07e2 0xec23184cf083a 0x26d203fc01f0aaa) (w 0x287443d8ae31bfa 0x373c411882b0de2 0xea42fb82d31d6e 0x194403f840a8177)) (q (w 0xd5405d88d90116 0x6c44b283a906be 0x25d400589dd02ca 0x15544de803b13aa) (w 0x273c4c780a1003e 0xb144a5407f80e6 0x209460083cd11b2 0xd8c35d89c71746))))) (q (q (q (q (w 0x7fc26286468177 0x21ec31185eb2206 0x6545008ba3062a 0x19f4412882b0bca) (w 0x25dc7f38c012016 0x22c043807b11b2 0x25d400584770176 0xd8c00f85550076)) (q (w 0x8435389628177 0x268405d816501c7 0x1fc0a981bf13b6 0x263c2aa80730142) (w 0x1ce01d801f137a 0x7c2a881e501e5 0x20401dc0730076 0x2c2039c01f131e))) (q (q (w 0x1fe35084230aaa 0x220c455825112ed 0x108c350807f00e6 0xec4c785551dba) (w 0x2bf43d8401f803e 0xcd201dc11306c2 0x192039d0b50f36 0x6a032c8771a46)) (q (w 0x5ac00f401b86c2 0x21344c8407f928e 0x2064c98981171e 0x202050c0d90cbd) (w 0x3a5c4c24081991a 0x2642040c8e90102 0x3212058c981171e 0x1fc00f861b027a)))) (q (q (q (w 0x1fd411587a88177 0xc5408780ff210e 0xd8c3a58b11115e 0x26441028693159e) (w 0x25744c58989130e 0x9040408c290176 0x264c03f800b003e 0x71c1f980648177)) (q (w 0x261c4c0811308de 0x1d8c4ae898b1312 0x7c12080811852 0x2c403f80bb0016) (w 0x1964c980bb00fe 0x1d8c01185cd00f1 0x26244c280a10a0a 0x2c00f82411852))) (q (q (w 0x8e4c9806500fe 0x139c531801b120d 0x30a44c4898b12ba 0x434a00dc54f130e) (w 0x1fd455d889f213a 0x3c0c46782d3049e 0x81434981130036 0x26244c289871302)) (q (w 0x28412080811852 0x7c03280231326 0x6e474807f0016 0x4022011cb9b0371) (w 0x42fc74880ed0486 0x241c086881b063a 0x39540bc895d1312 0x260457e87d3111e))))))) (q (q (q (q (q (q (w 0xd4c732844b0dde 0x30a420686db02a6 0x2174355864b173e 0x2e7c05885290482) (w 0x1efc3f4802280cb 0x69484e8cb91036 0x25744c489870d26 0x4c57e806d0fa6)) (q (w 0x260448383610076 0x2e7c61481530896 0x1fc00d80650482 0x2e7c058800b003e) (w 0x2612005c01f00fe 0x23a400f800b1832 0x7c6fd801f1b92 0x4e04f8b1e8017))) (q (q (w 0x2f0a00dc23d02e5 0xbcc006401f86c2 0x8e0d18274801b 0x26ac17988f711b1) (w 0x1b4433c87db138e 0xfb46b0836f10b6 0x944ed89d512ea 0x2c4d884ed0226)) (q (w 0x229c4b1403b91f2 0x19e44e386ad127e 0x25d41ed809306a6 0x19600589b113aa) (w 0xe2c2ed81c51075 0x307c00e81f680f3 0x255c4ed866900f2 0xf5c1da89dc803b)))) (q (q (q (w 0x1bbc18d8f8306a6 0x130c58f871f0416 0x26c44ea862519b2 0x2c4d885f10016) (w 0x3d1c66c8b1f021e 0x21fc4fc8a13148e 0x1f6c55d89ff143a 0x5544ea87d30fa2)) (q (w 0x31c1f485f111f2 0x744ab89b1139e 0x271c005861b131e 0x17c45b9891080f3) (w 0x2c30d801d1362 0xa4c315407f931e 0x98c46c822503ce 0x43c0b8805f00ce))) (q (q (w 0x1fc5038b1f0022 0x291c7a3852d0e4a 0x23e40aa89d513f2 0x273c06383e90be2) (w 0x186c00e89571362 0xbc03c89c70016 0x30ec4884079931e 0x263c00e89b10be2)) (q (w 0x12b203fc00b0c36 0x3e0c1358bfb06da 0x4444ee40818e96 0x1fc7358cd90102) (w 0x219450088751192 0x271c03c885f13fe 0x23e40aa8975005e 0x273c06383e90be2))))) (q (q (q (q (w 0x263c00e89571362 0x5f203cc00b0c36 0x7403c89a10226 0x17c447c861b02aa) (w 0x764c7800b1362 0x453c07882930399 0xcd409580a906ee 0x26844888c4f0662)) (q (w 0x3d140238e1d060e 0x26ec12e89dd0112 0x276c1198271107a 0xfa4063801d0562) (w 0x26c44ab89d512ea 0x2a8a00ec98f0016 0x389c46c40798be2 0x453c444898d1116))) (q (q (w 0x176c74a85950da2 0x284c3698ea280ff 0x27fc5a588891e86 0x1f4c3e88abb13e6) (w 0xb041bb4081840a 0x453c1798f9b0e3a 0x37406d80ab0536 0x236427282f303ce)) (q (w 0x2040bb8b8d00be 0x1e4488807f13b6 0xbc4e382051422 0x255c4e78c251342) (w 0x26c42f888f902aa 0x1e600e898f0016 0x2874069849b0b21 0x8a03fc7d111aa)))) (q (q (q (w 0x2ac14d871b0dfa 0x148c24f80dd12c6 0x118427282f303ce 0x2e34048805f11b2) (w 0x271c503807f02ee 0x39ac4d08911005e 0x27743a580471c3a 0xac446e89db04e2)) (q (w 0x263c00e80790cde 0x255c4ea89750be2 0x23e400589b102aa 0x8e2768c6e803b) (w 0xe7c0b88d430f19 0x340c08283d700be 0x156479e83fb0dda 0x180c01189a1005e))) (q (q (w 0x944ed81550e96 0x3984368800b1362 0x13841f4871f0dde 0x244408580c7131e) (w 0x744de895722d6 0x18bc227402391f2 0x258c14c84950186 0x3c14877868f086a)) (q (w 0x398401189dd034e 0x2c1f480c710e6 0x26f44c784e112ae 0x1a344e34023803a) (w 0x26843e9802f1576 0x2c4d8803b2246 0x26f401289db11f2 0x273c4c78957003a)))))) (q (q (q (q (q (w 0x20fc836403b8046 0x21943db88c90082 0x40c42d8859f10ce 0x5543a586030852) (w 0x30a020c11309da 0x69c03282eb19ae 0x44c02089dd076a 0x24447ee81eb1342)) (q (w 0x25d44e780230076 0x276c47c800b1362 0x255c00e89bd004a 0xdbc5da4023931e) (w 0x268201dc1550216 0xec4888fdd184a 0x8c6b489dd0c06 0x23e400589b1131e))) (q (q (w 0x744de802513b6 0x391451d401d92ae 0x16bc10781788047 0xe8c83b403b8216) (w 0x19a42e689c480cb 0x2c30189b080f3 0x20603c918280ff 0x17944c7800b1362)) (q (w 0x33c23f880a8127 0x21ec4128b011e16 0xec5f787af0fd2 0xd842f385ed0b5e) (w 0xfa46eb403b8216 0x27144e38b831766 0x29541f689a1005e 0x2c4d881790fa6)))) (q (q (q (w 0x23e4085898f003a 0xb9c0828e608143 0x4272054d0fb07d2 0x22844e380ab8c86) (w 0x2a403688d905da 0x26c487d80a100be 0x42c00e898f0016 0x276c01d89bd11f2)) (q (w 0x244403f89dd0126 0x2c4d889d512ea 0x24e2f288f9003a 0x17944d8808113b5) (w 0x11842d5812e8103 0xcfa050c0611dd2 0x3dac7a240b18016 0x33cc044895912c6))) (q (q (w 0x2a449182e71bae 0x2ee87d84e107d2 0x26844e7876508bd 0x80c4e3802f2192) (w 0x14bc20a80bb040a 0x27fc18b81550e5a 0x1f4c3e88abb14aa 0x23e44d8817905ae)) (q (w 0x2041b187630bca 0x74005898f0126 0x2c44de807f13ba 0x33e2e789c48187) (w 0x194c0f485971d11 0x2ec036815511b2 0x44c04087630186 0x33c4d084ed11f2))))) (q (q (q (q (w 0x1fc4ee80b1137a 0x26c44c785e50126 0x2444514807f8016 0x23e400589b1003a) (w 0x11ec4ff85f88103 0x2f3c1ec87d111aa 0x29ec0aa893b0752 0x421c379830c8127)) (q (w 0x19c3d187a91002 0x27544ba809280cf 0x23e400e8081035e 0x2772049c00b1362) (w 0x19a42ed80930046 0x24e040800b13b6 0x1f6c435806702dd 0x1d2460588cb118a))) (q (q (w 0xd4c1af83550ef6 0x277401b8155165e 0x2ca47e782a111b2 0x1e455784ab0966) (w 0x271c3228093137a 0x19a42ed89cf005e 0x27544ba89db0562 0x23e400e800b1362)) (q (w 0x24e040807f131e 0x26c205dc6dd1775 0x1fc47c800b1a0a 0x24e00e809306c6) (w 0x21fc77483e51fd5 0x1f6c46a841913fe 0x30e0bb89f50fa2 0x34e1e38de9210d)))) (q (q (q (w 0x2d2a030c06100cd 0x222c2548cd91aae 0x1a4c2b2886710fe 0x19e07f8113040a) (w 0xe443387f103bd 0xd5403080711e86 0xea44b280c306be 0xac44e7806702aa)) (q (w 0x43c03f89d512ea 0x268401789c701fe 0x27744c780930226 0x7447c800b1362) (w 0x22dc26280a08073 0x2865f089da80c3 0x26c400e89dd0072 0x1d4c6be40398016))) (q (q (w 0x208c6d887ed0ea2 0x1f7406981550752 0x1e8c3d488d906a6 0x22e401b8b290ef6) (w 0x6bc4d889d512ea 0x26842e78559142a 0x277401c89bd0142 0x263c00e800b1362)) (q (w 0x43c07d808100fe 0x23e4049811301fe 0x8e2ed80228073 0x24c08989a10102) (w 0x2bfa050c03911f2 0x42e434487370872 0x30e1f486f90466 0x186181806113e9))))))))) (q (q (q (q (q (q (q (w 0x273c58f85ab1c79 0xc0c4ea841512ce 0x273c322867a81a7 0x129401e88910186) (w 0x218c2cb85ab1016 0x3a6445b806100e2 0xfa406989f50a62 0x43c07d89d512ea)) (q (w 0x1fc181803901fe 0x44c4d0802f138e 0x23e40aa898f0126 0x7405089db06c6) (w 0x41aa01ec00b1362 0x1f4455d89ff1426 0x295c45940618fa6 0x21fc43b80c3905a))) (q (q (w 0x219c061885e81a7 0x30c25089f88187 0x24423080d30c4a 0x16ac0308c57122e) (w 0x55401e8205161e 0x26c44ea89750606 0xbc4e3807f0016 0x23e404981131342)) (q (w 0x2844ed8363131e 0x3f3c067401d803a 0xe400e89bd0b96 0x24c07d81131342) (w 0x7647c898f0102 0x109c11c873900b9 0x25bc093897704d2 0xe62b0902b1d92)))) (q (q (q (w 0x20f436684b50449 0x263c04783e904c6 0x6400e80c70f02 0xf6005866912ae) (w 0x98c366806f0449 0x263c04783e91e0a 0x6401e89dd21a2 0x19a44ab801d018e)) (q (w 0x2e5c64940198016 0x157c20184eb09f2 0x133c40f403d8ac2 0x25043bd84850a3a) (w 0x63c57b81270542 0x27fc50e803d12de 0xf660f8561005e 0x4dc21a8f8d06f1))) (q (q (w 0x1084242405d8006 0x63c09382a11282 0x1f1c228805d12de 0x22241f886d11912) (w 0x26c401e88811696 0xbc4e382050ac2 0x7460f800b0cd2 0x8ec19b403d939e)) (q (w 0x14846d68273075e 0x25dc18384fb01f2 0x21c03d818502fe 0x2c3348561007a) (w 0xf600e8c1f03c6 0x158401c8cf902e9 0x36b42ca403991ba 0xc1c27d80f904de))))) (q (q (q (q (w 0x6140bf897708ea 0xf401c808700f6 0x263c60f887103c6 0x19a400e89b10bde) (w 0x276c00c8ef50016 0x3874488405d92ae 0x41a4488406193ba 0x8a2037c9a11466)) (q (w 0x2c4d88e3d0b5e 0x224a03fc0b1003a 0x3b2465b80fb1c22 0xf9c03d82f7044e) (w 0x40ac4b789771552 0x1e5c37786ff1d9a 0x1c5c10286930f2a 0x28cc017872b138e))) (q (q (w 0xed400589cf1342 0x2061cd801d1086 0x1764ab807f00b9 0x63c093887312ed) (w 0x29ec3348a331012 0x53400589b113b6 0x35e203fc01d011e 0xa3c3dc408783c6)) (q (w 0x21cc04380611086 0x1fc06383e904c6 0x255c00e898f011e 0x25da030c05d029a) (w 0x16bc037407f920a 0x8d403f406f8b4e 0x16543c4914f066e 0x2bdc368837880ff)))) (q (q (q (w 0x21d44f98a1d1112 0x1b8c1c2408790ee 0x37d2048d14f07a2 0x21e2f7814d010e) (w 0x12404388f5139d 0x175c26780b50122 0x307c03f859702ea 0x41a44e38223040a)) (q (w 0x28cc01788091632 0x744ed8a7b0cd2 0x2c4d889dd029a 0x5340378d0880ff) (w 0x2c4d889dd003a 0x18402e895700fe 0x1c3c4ed4087931e 0x14ac10180128123))) (q (q (w 0x1fac4ff831b0372 0x46442d88510f6e 0x2042bb84ed16be 0x273c3e489631222) (w 0x23646b886150dfe 0xc143cb879521c6 0xed440182f70e6a 0x1bc2f881591552)) (q (w 0x263c04380910ec6 0x275402e814d00c2 0x186c00e800b1362 0xdbc114401392ae) (w 0x6600c89da80bb 0x23d41e9817f0091 0x1fc01e86b10072 0x27742f78c1f10e2)))))) (q (q (q (q (q (w 0x640098353090a 0x263c4d88a7b1466 0x255c4ed800b0cd2 0x28cc2428699003a) (w 0x26c44ed8a7b0cd2 0xd4c4ab801d0016 0x1f9a00cc98f0026 0xe62b0804b0e46)) (q (w 0x255c009805d0031 0x125c4224013803a 0x663388233066a 0x3b4201ec1270ad5) (w 0x268451985db1dae 0x11c4ed891106a6 0x25d48308aef12ca 0x7400589b113aa))) (q (q (w 0x9d2024c9dd0026 0x3cac89b864916a6 0x2f7c0ba82570e02 0x376c3aa8f7f1a22) (w 0xb3410286968097 0x297458788770546 0xd8c2d3858d16d2 0x1862f8805d94f6)) (q (w 0x25bc0c788470079 0x23c02883e90d9a 0x263c2b080490016 0x1b14025406f803a) (w 0x744250853280ff 0x1c9445f81b505a2 0x2fbc58887b70fd2 0xc5442f8825213a)))) (q (q (q (w 0x37ba040c361040a 0x100c4bf8e39179a 0x21e27285612056 0x212c45f87eb036d) (w 0x2460ec80c105a2 0xc1c048896f19bd 0x56c04382a109f6 0x40c08a87a3006e)) (q (w 0x212422e808101f6 0x17c486b8fe10c46 0x21dc53a83c711b2 0x2b3c18a88250fde) (w 0x25d448883610b5e 0x2c4d8861b13aa 0x1bc1028013003a 0x276c4c7802f138e))) (q (q (w 0xa82040c04900fe 0x107c21389630342 0x37cc39b85208123 0x40ac4e7896f0122) (w 0x2e8c62185970d26 0xd8c037802f138e 0x4c024807f13b6 0x15840408f7b0266)) (q (w 0x62a048c98f003a 0x22c27280a512de 0xf3446c82c503c2 0x4cc04888251802) (w 0x1fc4ed808106c6 0x12400e856100de 0x1b1a037c98f0026 0x2c7c5008bad0906))))) (q (q (q (q (w 0x2d6c43b81590236 0x352c74084c90606 0x275402889cf0be2 0x169c2768049003a) (w 0x1bc4d08a7b06c6 0x184009800b1362 0x26c4009806f1342 0x66c8a040138016)) (q (w 0x30ac11240498bf6 0xf411886b9066e 0x277416e89a1005e 0x1724488800b1362) (w 0x35440c7863112ae 0x74047856718b2 0x263c1f48013137a 0x211c1739072807b))) (q (q (w 0x2c00c803d0f72 0x159c27086cf07d2 0x4c4de801d131e 0x277474784348033) (w 0x58c16e8233065e 0x58420180331342 0x18c44ab801912de 0x172462c86cf1222)) (q (w 0x159c270808f07d2 0x7400589b1131e 0x255a00cc013137a 0x19a2006c00d1c86) (w 0x1fc334403d8b9a 0x35bc7e78fa480a3 0x276a030c1ef0aba 0x1d7c03c89571e6e)))) (q (q (q (w 0x16ec3e6406f9362 0x271c1b082d30752 0x19a4012802f12ae 0x263c00989bd0032) (w 0x2c4d889dd0c06 0x38da03cc8d91222 0x7c46c286190072 0x1e44ed8f3712ae)) (q (w 0x263c2b3801900de 0x277400989bd003a 0xe646c800b1362 0x276c79b916b12ad) (w 0x7446c803921b6 0x263c00989bd0032 0xe600589b113ba 0x26c4488836f0019))) (q (q (w 0xe40f7840113b6 0x2c00e8013137a 0x1e1c7f3400d93ba 0x2944b7818b01f6) (w 0xf1413f82c5058e 0x231441687b71402 0xd8c67183a91196 0x1d2c006916b12ae)) (q (w 0x22c0f7840113b6 0x25d44ee803909c6 0x6400589b113aa 0x26f400e898f0ace) (w 0x195421a400d8026 0x1ab44928b9508ae 0xe62708567005e 0xe7c3cf8e5316a9))))))) (q (q (q (q (q (q (w 0x316453b88190d22 0x271c28e8205213a 0x6407d817b0072 0x24440f8895706c2) (w 0x3431b800b00a2 0x744c7856709c2 0x216a01cc013137a 0x162c28887970ae6)) (q (w 0x178c276811907e2 0x1ab435d89a118b2 0xd8400589b1005e 0x3431b85971222) (w 0x744c7856709c2 0x7b2037c013137a 0x3e344e7882507e2 0x1e4c34886a10786))) (q (q (w 0x3a3c37f8dd7073e 0x271c27086371706 0x105c3498a2a80f3 0x1e6403489cf0dde) (w 0xe9457087e90566 0x29dc409881b073e 0x1e44d08119213a 0xe403789c7040a)) (q (w 0xd844d889d512ea 0x7c44ab82d300a2 0x165c00589110032 0x159c270800d0c6e) (w 0x4c4de801d131e 0x3e478e823a8073 0x5fc0c28307066a 0x36b401c807b0e46)))) (q (q (q (w 0x43ec31b826d04de 0x263c00c84e10ace 0x3400989bd003a 0xc1c53781488073) (w 0x29dc1cf83330e76 0x1a4c83a406f81f6 0x27420b81970c8a 0x6e403481b5139e)) (q (w 0xe9457087e90566 0x204c40d839f0742 0x16d467a909d14ee 0x172c4d084ed0232) (w 0x27544ba820500de 0x1444ed83611362 0xe47e7890b12de 0x7c44ab82d30016))) (q (q (w 0x26f44c7800d0032 0x14600e89110026 0x1ab41fe86551ec9 0x3f3c3078051138e) (w 0x742b3800b0072 0x26f4006898f09c2 0xf7c86140398026 0x183c2b386ad0caa)) (q (w 0xed40c840519cda 0x1a4c12740699086 0x1e8c1598063139e 0xb4c1e190d7073e) (w 0x2740cb806912ae 0x1fa441281b9036a 0x206440d8abb0f3e 0x271c1028cf5063a))))) (q (q (q (q (w 0x124c276811900a2 0x165c4d0836f1216 0x2a1c23889db1f9e 0x25d401c80431cda) (w 0x5b400589b113aa 0x263c00685670032 0x244400989bd003a 0x2e5402c8f108033)) (q (w 0x126424980d50a82 0x3e940218e371f9e 0x22c0f7806105fa 0x159c0b6801911b2) (w 0x3400e898f09c2 0x39b200cc013137a 0xe60f290cb13d2 0x26f44c7800d0032))) (q (q (w 0x1ffa006c01d0026 0x80c28c40139e5e 0x29740ab80648033 0x33dc476401d96d2) (w 0x1462de86208087 0x166044807d0541 0x1864748501128d 0x393a031c2410019)) (q (w 0x99a032c00d0016 0x20b446483cd20e2 0x22dc298886710ca 0x6c08780ff163e) (w 0x34242d583030e96 0x17bc46083a306c6 0x1be29a898480d3 0x39ec21b4079984e)))) (q (q (q (w 0x262203dc4610f52 0x34614807f8a6a 0x33f41c983388103 0x24636d800d0bb6) (w 0x251a049c4df000d 0x340b580a18a6a 0x42400c801c814b 0x17bc1b0801f01fa)) (q (w 0x261c0488906803b 0x24600680630a6a 0x55c2d5908300f5 0x3424181801902a2) (w 0x1a62f7836300d2 0x176c508889f0d49 0x241c102869300ce 0x20400685350122))) (q (q (w 0x18c052801d0bde 0x340348a8500ca 0x294032808100c6 0x27cc3498ea680f7) (w 0xf8c017885f12da 0x14d44c5409192ba 0x194031809100f6 0x3203dc00d0102)) (q (w 0x6b203cc07b00f2 0x261a017c02f0d56 0x2522017c02f0a6a 0x1e400b8943008e) (w 0x5e006816b00ca 0x9dc52e85970671 0x1a44d190871b66 0x30a44cd899d12c2)))))) (q (q (q (q (q (w 0x17bc02e8079001a 0x5c1d1806500c6 0x1c9c3a88246808f 0x39ec6d88abb10f6) (w 0x10dc02388251056 0x25844ce80190f52 0x1744cd83951e42 0x5c03c800d1852)) (q (w 0x11e03280630bde 0x145420284b5043d 0x1e0402383531abe 0x1a44d18bf91302) (w 0x30a44cd899d12c2 0x18c2f7805d00f2 0x11e0068065002e 0x1b4439082e11075))) (q (q (w 0x188444484e50b2e 0x1f8c43f888b11a2 0x81434980670aca 0x268c79080471c1e) (w 0x258400e80691212 0x266c4ce898117f2 0x2c2f7801700ba 0x194031800d1852)) (q (w 0x1e444df401780f2 0x1044a4400f801e 0x30a40b589511286 0x3c4d9800d00c6) (w 0x1e40058065002e 0x765a88a7a801f 0x26045fc8f89132d 0x5c03c800d0083)))) (q (q (q (w 0x3e0078065003a 0x5ac4a385351291 0x5e0329153001a 0x251c00b8c5b1299) (w 0x1eea00bc00d02d6 0x266a023ce8f0dfe 0x269202ecc2900fe 0x19e006800f18d2)) (q (w 0xec76388771875 0x179c181403b8216 0x7646c4819c80d3 0x219c253882d0fe2) (w 0x11843ef89f9116e 0x62d58001163e 0x38f400c80691dd2 0x8c4c883630036))) (q (q (w 0x7c1ca8f21120e 0x262c4ae915b0be2 0x174031816d0a6a 0x34033801700ca) (w 0x13a437f8f528037 0x24247228a3b1b42 0x19400b83751452 0x7e00d80670c36)) (q (w 0x3c8471e87ab0001 0xec1ba8155072a 0x26cc1b180690032 0x6c4ce8961003e) (w 0x5c031800b0c36 0x6032800d00ba 0x233a00cc10b0155 0xe743e98b8d17b6))))) (q (q (q (q (w 0x456c00c89070b9e 0x3cfc385865f06c6 0x31a429a89850ab6 0x1940b6802f0d26) (w 0x3c02e801700c6 0x40208001001a 0x6f43e94001801a 0x19e4007cbcf048a)) (q (w 0x262c4ae915b0eca 0x44c276816d1312 0x270a00cca7b06c6 0x26e462588e1040a) (w 0x554007401b9852 0xd8c0898969001f 0x3a00fca7b171e 0x44c00f8c4b12da))) (q (q (w 0x2382007ca7b06c6 0x6c3b2800f040a 0x44c1b18b8f0032 0x30a40008a7b09da) (w 0x5c006806300ca 0x429a88e88003 0x1ffc0068013001a 0x9540ae400f801a)) (q (w 0x18ec30485691236 0x31442e181e50ad2 0x312c006401383ca 0x1ef200bc00111d2) (w 0x5c34a85a70f4a 0x238c47486b711e2 0x3c53d800d02d6 0x5e00580010086)))) (q (w 0x29ec2d383b10f79 0x5ac47180170033 0x4021800f001a 0x316c00086950016) (w 0x5e000800d11d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434201),(3,14631420108),(4,66498963579883003948662919),(5,1761333),(6,2031669),(7,688181),(9,9408960997608641503385),(10,153933305790469),(11,1245237),(12,3726679199887644958773),(14,572004987136647193),(16,9408956488510851981462),(18,16980385985),(19,7379382258550462029958),(21,12953264180),(28,9408956494008007499929),(30,1139547060267884758),(31,136904298905686),(33,14362001432),(34,8412152194057900466201),(35,1148545463429497039),(36,126035128795224718187315229),(37,1148557009845133502),(40,58488547095799759462919609156178034716),(43,140200685658164),(44,110510717607976),(45,7969930299079092658311),(48,136902619955224),(55,136904231788640),(56,19948751844240868136501252),(57,8486371566501078548521),(58,9335169512215074283560),(62,110510113611816),(66,84121834528808),(67,41875225656878787500975886538978148485),(68,110510113595432),(70,68010047252083025527226408),(71,110511187370024),(73,119860794867857),(74,109411675840564),(75,34564106562010543295006309156171841577),(76,9335169514413761994852),(77,9150598488687086411933),(80,136903493419072),(81,136904298405928),(84,9408852909567310364712),(89,8301958159064376705157),(91,9372085526059359592649),(93,69219120677191388379717777),(98,62870636662084321626095751),(99,12953460776),(104,1044931881714384936),(113,77078171558388900528595094),(116,7674624737122832187528),(122,15504023604),(126,423386195674996755),(131,90170222338100),(132,172881056634404904272801227475779668123673),(142,3209967671400791711748),(143,16644874453),(144,207993875794555023565875363844),(146,84122639949876),(148,86321663205428),(150,117107988783156),(152,12751913012),(154,84122639835188),(156,117108257234996),(157,86321663090740),(159,117108525670452),(160,117107988668468),(175,136904231805024),(177,1044926384022028328),(181,2040001),(193,7859002109165579575348),(195,123709353599129),(198,7969898751339095335048),(201,1736788),(207,7748474770410060284051),(217,172881056634404904272801227465333502320657),(221,66498963579883003948712076),(226,106115489980456),(235,1585320401322893335),(238,9408956488508502999080),(262,95118829191208),(265,90718635196456),(266,125905154768936),(268,125905692565556),(270,125905155432500),(272,1026915284114505769),(278,11745419304),(279,96218475716648),(280,11208286248),(281,15503515688),(283,125907034955828),(285,1035923583015108649),(288,2039848),(292,1139540462795194525),(297,8449410521610939695156),(299,117112150016204),(300,119860929085644),(301,792724804889280552),(302,1044931881714614312),(304,7084346957107567919145),(305,1044931881580167208),(307,2150158271677774314969489882955825),(314,12483674284),(318,15938549880221713530900),(320,8458074321168365905515481684746257),(324,139101174472756),(325,53171655395067583523121085750423593018),(336,9798992004),(340,34897343597550057887119129673395410492580658888748),(341,138000387440692),(345,1148544913673625790),(348,13825794191),(351,127557309030589),(357,4612172457769041264669),(359,15384998935374231797780),(365,11879702568),(366,572004987136647197),(375,1531277205459083332),(378,193522435891291),(383,1466420),(384,12550823988),(389,1148536114023440436),(392,548888),(393,1044930230432989224),(400,103366039732276),(401,4612068857383009550348),(402,97867541938228),(403,846774597487591476),(404,103365100077108),(406,1044958823038181577),(416,32038858743756181790359570),(417,980554901198310718406918766658),(419,572010484829167636),(420,123709488275657),(421,16711983144),(423,127008022872199),(441,1139534415481471191),(445,103916399468596),(446,139102986289204),(448,106115557072948),(449,106115556941876),(454,103915459944500),(455,139099831173160),(456,139100905775156),(459,6896603643066257636832965005320244),(460,9408969986661927780404),(475,140204511338671),(487,139101174374452),(492,4685909894469454905366),(496,990910679572750388),(500,15638011944),(501,139103322087612),(502,1531271707766267929),(503,1148541614467653789),(516,105563183808564),(533,9261238419633185267764),(534,136904567357480),(535,1044962122311327879),(536,1117016417613045964),(543,1044961020786090036),(544,140204713115700),(545,63473212966837899587181743815665393708),(554,1062190941012775680964485652501),(557,68725181423645),(562,572010484829167686),(564,3579091739247999762454),(565,84122707066932),(568,1148541614333436064),(569,14020088513049064382509),(572,436899197473046557),(582,1148557008570081332),(600,16710795288),(604,105563385126964),(606,68010268698601747129802897),(608,125906698272808),(611,8117540287063797211188),(612,436900846740611092),(613,12988021090698809409552),(618,136904298913993),(619,1135023664799686749),(622,1013428677172764817),(632,118209245290548),(641,574474001664461021613125083268),(644,15101239496),(645,2251609936497299083896645445173292),(654,125359158239381),(666,16711852233),(668,552186547448562092710214901893),(677,125907034619956),(687,959382182840967301),(689,12617809972),(694,8052730660229118212312928069328921),(696,106115556081704),(700,74961333821370200239407156),(706,126035018123768025208995866),(707,125904013918248),(710,1585320401457307733),(729,4686022481711024578585),(732,12483698728),(735,9408852907918848819360),(736,139103322218702),(740,1013420427614298152),(741,1013427027905683604),(744,1148541614467260468),(745,15385147560759206051860),(750,53332153114649),(779,6567730009708702474301),(782,564567459035597412695129890952),(790,15238051006223309529128),(798,123709689569484),(804,15436906723),(807,1031430429486719028),(814,15638241320),(817,15369666644),(819,7047507506656709771304),(820,139104865665236),(821,1130533264211607716),(824,15638257704),(828,17614360282429496646496306924706144276),(834,4543774792309250213739999916032136),(835,1044941227563221032),(842,15033171992),(846,117110606078004),(852,9408852905719624179862),(855,8301827553025110147208),(857,68009936571630681253355656),(858,968365190423847046),(864,703224901470980851875917242428),(871,7969930299079226761256),(883,572004986129686536),(884,76473007492139706985095220),(893,118206560108584),(899,140203235115048),(900,1144045712428351662),(904,1139548710005170348),(906,9408812373322373472404),(913,1117003218775326857),(919,1927607717301207090),(930,623991301004412292062035476521),(935,1711436584052072507),(949,1720444885033271343),(952,959350842195345448),(959,1044925283235307560),(975,3481897),(977,1787965337157812228),(980,1823994134176776196),(982,7748326147773932134452),(985,8301994212603360124980),(989,1148548762434142399),(994,981902929958609095),(995,136354073288905),(997,1787960941393371154),(1002,3449113),(1004,3514649),(1005,3547417),(1013,3547421),(1014,3383583),(1016,3547423),(1020,31433842382078812268707848),(1021,3547433),(1023,16711843924),(1024,1783483730447679532),(1026,1819512527466643500),(1027,846760851511083048),(1028,959377231817392261),(1029,32039854998555396720312336),(1031,1878068121400131634),(1040,139098758094900),(1046,3547457),(1047,4686022494354267422768),(1049,15033639008),(1050,3318097),(1052,10268893316),(1056,14610298737421724516418),(1065,963853893275656326),(1067,2398355975300804952081),(1070,876630),(1072,3449175),(1076,8560140528398481260584),(1079,119687567144357779625852969),(1084,1585335794821341201),(1085,3514721),(1090,2535603289261842429467073706270749),(1098,140204713123892),(1100,140202833797292),(1104,1031448023216292013),(1108,9408979012007151444116),(1111,4686035995257544884284),(1112,9298172441277165543580),(1116,9335065928324669931654),(1118,118210251923508),(1126,1013398437112283152),(1135,103915527053364),(1145,7416370328338242347144),(1146,127008761307337),(1151,11007066164),(1157,8301998716202987495557),(1163,1261055727171215367),(1164,968391031362986036),(1166,140200685781044),(1169,125908041441320),(1173,97868145918004),(1174,12952436776),(1176,139100905914420),(1177,1116996071815430196),(1178,16912449632),(1183,125907840344240),(1193,7969952819276588195880),(1194,1026935627428962436),(1196,1117016417478754461),(1207,136349710737540),(1209,9408956496203809456180),(1213,1071984270032773325),(1214,86321931657268),(1231,140199276494900),(1238,12751806599),(1241,138552828133500),(1250,1013431976714739913),(1259,11745280052),(1260,4685968444013859799102),(1266,5030592245342030360152408532910228),(1267,7969795168547397214260),(1269,1720444885033271358),(1271,14021056788617746849869),(1273,3416421),(1276,1540284404713701401),(1279,3383639),(1280,3416445),(1282,4612235516962065334364),(1283,4612235513113774637133),(1287,1265563178176782358),(1290,1130524467246309524),(1291,9335115471769868869780),(1293,1031422181135917108),(1294,3383679),(1296,1013428127551529110),(1298,7969952822025367101492),(1299,9335025395928627650612),(1301,13208364209916567396422),(1302,1062963873215545519),(1304,12953321524),(1306,14563311640),(1308,14563409944),(1311,3468402264857574031380),(1313,4612235513111626752041),(1316,4686022494356415168604),(1318,119307280056404),(1322,3416405),(1326,3579091739246523285552),(1330,3449173),(1334,37782068178760806374227988),(1335,1013427028241260745),(1338,11806479192864413949969),(1340,16711876809),(1341,8322211925),(1343,53174799168554637821301394886822797337),(1344,140202632290356),(1348,959364588843016244),(1349,1116976830227316788),(1352,262470492037476332793191841836),(1355,117110941655092),(1356,1062963875161702575),(1357,139098758209588),(1358,117110606028852),(1365,572004987136352281),(1366,12751790132),(1367,1139534415078727881),(1368,1265619802891370516),(1375,139101979771037),(1377,9335083938325132976273),(1379,14563876950),(1380,900805697582309397),(1383,4612140932571649646633),(1385,17114325164),(1392,3383655),(1393,1720444883154198590),(1401,139102986444852),(1402,138546787024920),(1405,900805693085753365),(1407,1022438075987951764),(1411,9408708776786176303238),(1423,262474421489161483201370275844),(1432,175930383802416),(1436,968358592548855860),(1438,1031422181739896884),(1446,4686022487209388245054),(1448,4686035992510108016665),(1453,3579091739247999860806),(1456,1148538315932745878),(1457,1711437685778513980),(1458,117108995498036),(1459,7748194943147648823083879971110956),(1460,3579091739246523301948),(1462,983009019209995691254937231378),(1463,139102986281012),(1468,9298230997419579539660),(1470,4612235516959917588540),(1473,1117016417478811854),(1475,139102516387892),(1476,9298230997419579277484),(1478,1261030437330010129),(1484,1711498158918287452),(1486,5679337158002905149120721946222617),(1490,9150584978438899777668),(1491,106115557081140),(1492,125904350126132),(1499,103366039478324),(1503,1139548705977974836),(1504,1878051627853185044),(1507,980554900497293909560847351874),(1509,27808430166937916458303496),(1511,153937466564628),(1513,12819341489),(1515,3394583760612538630164),(1516,1126004373065261210),(1522,117108995465268),(1526,137454121820307),(1531,125907840344228),(1533,314470321470415540720478142508),(1535,783716505653289012),(1537,139098758258740),(1538,15089999660526313381934),(1542,484579372508127609298420768501293839138852),(1544,38387232159450403762200638),(1546,2040037),(1547,136904298725440),(1548,16711950551),(1555,16711950549),(1556,2040039),(1557,139650863194285),(1558,117657945956485),(1562,11141300276),(1563,118761685827731),(1564,136353871487108),(1571,1148541614803247264),(1574,38388006841633956350369812),(1576,1148541614534811808),(1577,13356122247),(1578,139648044269620),(1581,16711950537),(1589,14161526950),(1596,7969898751339095335045),(1598,17047396478),(1600,1013430326977044532),(1605,140200686010534),(1609,65894427067769522454855813),(1614,17046683732),(1616,1071982620496699568),(1620,1144019871287713966),(1622,990910679572701236),(1623,16040476847),(1628,14647975849154721423385),(1635,76775349870719781553152165),(1636,4686035998008270356542),(1638,4686022481711225905177),(1644,193520556818509),(1649,1720444885033214017),(1651,1135017067729657917),(1654,10330361342607443001361),(1656,1148541614803321039),(1659,14362550358),(1664,4686036011752366972993),(1668,4686035998008136097852),(1669,9335115471767049961629),(1671,2150190453584585897409895756611588),(1675,4685909890619486216217),(1677,572025878663102524),(1678,38386973864499874327928857),(1679,572010485097603134),(1680,8117540287063797243956),(1682,76473118312215738227761288),(1683,193520556793941),(1686,5679337158002905117586178705793049),(1687,1148554259388358860),(1690,116009483796532),(1693,990910679572586548),(1696,1013431976714281105),(1698,1585335794821406800),(1701,1585335794821480533),(1702,1711436584052023325),(1705,17614360255194815450199064448174727207),(1706,103366039601204),(1709,8117526774615043514420),(1715,436899197472710678),(1717,13134568226422474448964),(1719,1013428677710028960),(1720,12953534641),(1721,1441221704109383721),(1722,436899747228958745),(1725,126034354081518715711144013),(1732,175930249584699),(1733,1711471770773463132),(1734,89464348029139843910148101),(1746,4686035998006323953693),(1752,4686022485558174400572),(1753,14905446628855839596585),(1756,106115489988783),(1757,38387896201692564689477661),(1760,9150598488687086141597),(1761,21104030009141631691574042389962506284),(1762,68725651284027),(1763,3579091739247865643028),(1764,16711868617),(1766,4685968442362645954608),(1767,572017632325673008),(1769,999917878962102407),(1771,9408974512256620175567),(1775,1148541614735728785),(1776,2040009),(1778,1067478469435760772),(1782,1711498158918041660),(1789,16711868569),(1791,1441220604597739537),(1793,16711745600),(1794,16711950489),(1795,9335065929974743072916),(1799,1139536064413335652),(1801,972875386315767943),(1803,3579091739247999860758),(1807,127006345150599),(1809,85837127740363342447091732),(1816,16711983320),(1818,8153897781426362400790),(1822,37782510954696409709248534),(1823,76473708689114533082038432),(1824,990912328840544404),(1825,572025877991792700),(1827,193520556761168),(1831,16711860310),(1835,140202632167596),(1837,1724948480633724969),(1839,1753174),(1841,1540353673946374166),(1843,1040450275608535175),(1844,9335025395928023670917),(1845,563003285842878486),(1847,1148541614467653792),(1850,990910679573217413),(1853,1445725305884565583),(1854,16711753881),(1856,436899747228958742),(1858,1013431976714756297),(1861,4686035991409254187037),(1871,70126220946839223790018693),(1872,9335178530960543547549),(1883,1441187619047546897),(1886,136904768757975),(1888,572025878327336989),(1901,1044961021591396497),(1906,1013428127551504537),(1910,572025878663045185),(1912,4686035992509906690073),(1921,900803498021822473),(1925,1585335794821365789),(1929,193520556802135),(1937,16711360614),(1938,119687567144357779625836585),(1939,8302007697010741919892),(1943,16711852185),(1946,119860794826885),(1947,4686035992508765642769),(1952,4686036004055785652309),(1955,1540282755445891091),(1957,4686036005155297280085),(1964,63145226128565795207236617598166122512),(1965,4612122919274128515094),(1966,4612235510914549817373),(1972,1878069770264731677),(1975,4685909890619486216212),(1989,563003285574426649),(1992,1130524467044843668),(2002,1013431976445812881),(2006,14429765779),(2016,1126026365982359730),(2017,16711680064),(2022,3468379745755899019284),(2023,1148554259522642124),(2028,84627906768339931943206918),(2029,1787965337627713540),(2036,9187487472685860585624),(2053,122060287959187),(2069,990909029500002437),(2092,119688342114800850189107244),(2110,107598235323386772274356229),(2117,13208422760010325221414),(2120,435579043897361968613270922097335309008913),(2131,1000352269719158944143560359977),(2138,106114818867350),(2141,14610298719827592028177),(2150,119688268305299409180672066),(2170,9408870925615087616175),(2173,17114579116),(2195,109413353537668),(2201,9408965503956914069638),(2221,109961364037655),(2229,15101075613),(2233,1116978479696093205),(2237,9187491944945446731924),(2242,5571488736138276520001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755731 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3473e8c15130d 0x39f4030401b802e 0x7e00b8001001a 0x5c41980190035) (w 0x2c0008043001e 0x3c8c00b4019803e 0x46148bd401b801a 0x38c44c3867901f6)) (q (w 0x262c4c9845b120e 0x28c2b484ed0622 0xd8c00c800d002e 0x10c0078a7b003e) (w 0x39f400d800b0002 0x4a011c00d002e 0x2bec33c40138ad2 0x28c188898b130e))) (q (q (w 0x3c53d801f06c6 0x38c400580010086 0x8c009801b0ad2 0x39f400680170032) (w 0xcc2000c00d002e 0x2404b400b845a 0xd3a004c0ad0166 0x97435a842f0e72)) (q (w 0x8cc33880c70d0e 0x3e26d863c801b 0x42d2009c42f0541 0x1c7a00bc167060e) (w 0x16dc7114019818e 0xccc11683bc8037 0xc1c27f8fad033e 0x35bc2df8006803f)))) (q (q (q (w 0x59462a402398a2 0x41c88ea0805f 0x289c39d83268077 0x106000813f0722) (w 0xea02ec001152d 0x2102030c5db142a 0x25d44ea856d08f2 0x4fc03040638bde)) (q (w 0xda472140618002 0x13cc2d1804880cb 0x409c802e8093 0x58c5e989ac805f) (w 0x1974033c23104ba 0x42e78d2080d3 0x1ee60a811e80f3 0xe5a03fc55501c5))) (q (q (w 0x452a8a011732 0xe9c1a0872e8103 0x40422a83670ce6 0x34242328cc91e96) (w 0x13b43a585ef068e 0x29ec72740918002 0x1dc04182a0812f 0x296000838c8147)) (q (w 0xc92055c0010641 0x409840b18002 0x2d60008d548167 0xc9a060c0010701) (w 0x419440c38002 0x34e000813e819f 0x4b206ac0010249 0x409a40d98002))))) (q (q (q (q (w 0x376000814081b7 0xc02071c00105fd 0x41bd40e58002 0x3ae000821881cf) (w 0x10aa076c0010439 0x414440ef8002 0x3de000839081e7 0x2a2a07cc001098d)) (q (w 0x42b140ff8002 0x40e00088208203 0x23fa082c00111bd 0x45d3410b8002) (w 0x43e000891c821b 0x24aa088c0011461 0x449841138002 0x45e0008932822b))) (q (q (w 0x279a08cc00113ad 0x450d411b8002 0x48e0008398823f 0xd02092c0010f95) (w 0x454041278002 0x4b60008a248257 0x112090c0010241 0x454440458002)) (q (w 0x4c60008aac825f 0x2ce2099c001176d 0x459e41358002 0x4f600087ac826f) (w 0x2d9209fc0011231 0x45b741418002 0x5160008b868287 0x2efa0a3c0011751)))) (q (q (q (w 0x460141498002 0x5460008c348297 0x4720a9c00118a9 0x45ff411d8002) (w 0x576000844082af 0x25ca0b9c0011535 0x41be41758002 0x5ee000889482f3)) (q (w 0x2a720bec0011959 0x402b417f8002 0x616000823680af 0x3d20c5c0010811) (w 0x469a40f58002 0x25600080948323 0x2bd20cac00117c9 0x4235419d8002))) (q (q (w 0x6860008d5a833f 0xf3a0c1c0010305 0x457941a38002 0x69e00087b2834b) (w 0x4a20d4c0011901 0x432741298002 0x6c6000897c835b 0x34ea09cc0010271)) (q (w 0x41c141b78002 0x4ee000813a837b 0x8520dfc001087d 0x401541c18002) (w 0x70e000854a8057 0xaaa0e3c0010af1 0x410941cb8002 0x74600083e0839b)))))) (q (q (q (q (q (w 0xc2a0e9c001133d 0x410641e18002 0x79e00084f083c7 0x1302083c001020d) (w 0x42c341eb8002 0x7be000869c83db 0x12e20f8c001100d 0x41c741f78002)) (q (w 0x7fe000831283f7 0x24b2101c0010e89 0x437d42058002 0x82e00085708413) (w 0x1232106c0010ee1 0x4374420f8002 0x84e00082528423 0x1c1a10ac0010ba1))) (q (q (w 0x445e42178002 0x28046c580808003 0x4ec15040818e96 0x16e487a82748277) (w 0x10b210cc4e11246 0x38144c7421b8a9e 0x66c2c2421d91d2 0x1d442fe85a109de)) (q (w 0x87e60c88f88337 0x88e4d980970cd1 0x896488917314d9 0x26c4276822302da) (w 0x4541168868844f 0x70407189db0cba 0xa82114c34b03d6 0x1a40e08147020e)))) (q (q (q (w 0xd2c0f581c111f2 0x1ec1a589a080d3 0x66413383c8820f 0x128c23f858103aa) (w 0x1fac7858d4b036a 0xc8c13e882510ee 0x26f448885a70ba6 0x7b407d835312ea)) (q (w 0x14a442e8229020e 0x1974434822d020a 0x1d040f580e30382 0x27446c41d58cba) (w 0x30e43bf83a916ce 0x9d419d83450666 0x144c1f8801b037e 0x22ec46287eb14ca))) (q (q (w 0x2d8c040832304fa 0x25d40f680fb06a6 0x24442da80f5139e 0x1974434822d020a) (w 0x6e0f580e30382 0x7fc10c84e7004d 0x277444c826f1246 0x75410d865d0036)) (q (w 0x5b411481ed0412 0x26f200dc10700d2 0x30544d880279f16 0x1a4083801b0452) (w 0x4dc09482a080d3 0x1e5a040c1ed01c6 0x86415f8fcf0eba 0x7ac0e084e117ee))))) (q (q (q (q (w 0x31344ee898f0cba 0x197403380811222 0x7ac0e089b109da 0x1a411481ed01f6) (w 0x6e1a581070036 0x31c086822d04b9 0x70432e834b12ae 0x198a00dc01b03d6)) (q (w 0x1ec4d0406780f6 0xe7c07d8f6e80d3 0x52c000818b1222 0x26f4033814712de) (w 0x1c0c6854081877e 0x8444ec80070b2e 0x1c6c46c86ef1586 0x1b6c00d82c505a6))) (q (q (w 0x1f1c2fb83a90d5a 0x26632580f70132 0x1f5443d8cb9178d 0x373c413882b0de2) (w 0xea468f85f71662 0x26468e8910813b 0x6c1d485f7013a 0x25d4033852910ba)) (q (w 0x23e44de80f5139e 0x2064ed898f0102 0x2664ed820f13b9 0x2dc4c740818102) (w 0x26404089db0f02 0x362479283ca8103 0x244204ccb9d1972 0xe7c0d8809d9d16)))) (q (q (q (w 0x51c4b780010316 0x2de0408067077e 0x26f40338eed0101 0x12f405d8430820f) (w 0x165c2da89110297 0x25640a541c189c2 0x70445783691222 0xcb427080670102)) (q (w 0xb4c46c898f0d5a 0x4332083c1070036 0x1d3c696414b9972 0x28043ea814b08e6) (w 0x209441386f30de2 0x217408383cb105e 0x1d2c4ba80670a52 0x23e407a89cf0102))) (q (q (w 0x2de1d4801b016e 0x24e06b84d30125 0xb4c1e485d31049 0x2f4c14b809311b2) (w 0x13c488810106d2 0x6c40758b6100aa 0x449c0a882a101f6 0x40fb817503c2)) (q (w 0x6c071814712de 0x2dc4ee8067077e 0x132a027c081137a 0x280443f8d4513de) (w 0x1563e987db14aa 0x36cc40088351972 0xb4c16682c70b4e 0x6c049c5a71b8a))))))) (q (q (q (q (q (q (w 0x204033852910ba 0x32e41a140d792ea 0x351431084a313de 0x295450087d510f6) (w 0xf2c41288271056 0x6c02788f901ae 0x169c4ba852910ba 0x13e0338081137a)) (q (w 0x25d4294885d0125 0x23e400d8081137a 0x19c027839f0002 0xbd443c90908127) (w 0x2643ed887f1a8a 0x75c5c640999bfe 0x209c41587d510f6 0x2661d085a70132))) (q (q (w 0x301453f884f00a9 0x1562d383cd06ce 0x188417a84a31eb1 0x2954500887b1a8a) (w 0x26402a88251056 0x23e404985a7074a 0x26f4027839f0002 0x204294885d0036)) (q (w 0x7d2027c97500ce 0x1ab42708e6f1db6 0x15644c821507de 0x38c07d821322e5) (w 0x13c02a898e80cf 0x305405b89dd077e 0x1ec33489b2809f 0x16340c94055809e)))) (q (q (q (w 0x1ec67188c910f6 0x13c34a80430be2 0x277407d81748103 0x2044d088f90992) (w 0x1a542f8807b00aa 0x38f2040c04f0086 0x2d40c58353029a 0x13b42d38dc701f6)) (q (w 0x17c404087ff14f6 0xefc071807b0d2a 0x2d2040c04f0086 0x390c48883530362) (w 0x1a447c80e305ba 0x263a034c04f0086 0x3ac080828d1142 0x25bc03489dd03a6))) (q (q (w 0x20402a88f9028e 0x13c4d84069982a 0x1ec02a89a116a2 0x3f3c87d405580d2) (w 0x982040c8a1127e 0x3f3c4bd80bb0e02 0x11c4ac801b21f6 0x11e04086ad09c2)) (q (w 0x19c0df8ab1179d 0x89c4c786ad008e 0x13b44ee85dd137a 0x1544d089b102aa) (w 0x5b402783bf00f6 0x402023cc1500d2 0xac4ab404f83fa 0x23e202ac8f9008e))))) (q (q (q (q (w 0x135c68d40678056 0x4dc1a980f313b6 0x2cc0b48c39022e 0x255c4d889bd030a) (w 0x1a602380e300f6 0x32bc1578ca1131d 0x2cc19881690476 0x1a44ab89b1030a)) (q (w 0x11c00d80f501c6 0x2684013822280d3 0x1a4294805500f6 0x5548b58226804f) (w 0x14a401389571342 0x154023807b00d2 0x34bc36e866a804f 0x3d411d812b076e))) (q (q (w 0x3b40c283310036 0x5a4150811f0062 0x38c0d680170386 0x11c4d8895713ba) (w 0x6f4112401b804e 0x70c02b8155022e 0x277453d84ed12ae 0x1ec01389a10036)) (q (w 0x305402a816d008e 0x5fc09982a08037 0x36406e82a0804f 0x3740e680b0808f) (w 0xa8406c818a80ab 0x11410480551872 0x38c4d0802f11f2 0x26f44d8801b0f02)))) (q (q (q (w 0x35406d82a080d3 0x5942aa808f031e 0x78c13a407b8412 0x35409a80cf069a) (w 0x882040c1f10542 0x45406d81011856 0x6c00081e70316 0x5940d8819e8127)) (q (w 0x24e049819c8133 0x2de0b981030541 0x41048ca90101 0x23e2040c8f903ce) (w 0x1e0404940998132 0x2644888da502ca 0x23e4000839f0102 0x276a000c78112ae))) (q (q (w 0x20610480b71dda 0x20448883a91a2d 0x255c4de8001008a 0x64d8801b00d2) (w 0x1a607980c707ad 0x9a040c1cd019d 0x9e07182090416 0x20615080dd0101)) (q (w 0x78c0e680170541 0x5fc04040178412 0x24e01982208103 0x281443b864d1781) (w 0x4a409d40998c42 0xaa400689ce816f 0x66c5708a1d06ba 0x346c36a80991222)))))) (q (q (q (q (q (w 0x3ec05b887710ea 0x281c6a585a71e82 0x17dc10589a1019e 0x25d41048027002e) (w 0x276c4e3874b13aa 0x26f4022801b137a 0x401588f91362 0x1d44d8400d8036)) (q (w 0x268200bc00d0002 0xe7c2fb80271a3a 0xac47c89bd00d2 0x400689b11222) (w 0x26f447c8045002e 0x600d80010056 0x3724000400d8482 0x9e0b28152802f))) (q (q (w 0x5c0228dfb11d1 0x5e00d8001001a 0x2034ceed0ffd 0x23b2000c01702be) (w 0x269c0068cf7008a 0xa82000c01b0002 0x3e40be82570842 0x15844a9902b0d9e)) (q (w 0x20e408c8114801b 0x23e44d0820d03de 0x5e000819d14f6 0x83441c8139033d) (w 0x1b54093880e80eb 0x385c06f88770de6 0x16347a58f411992 0x268427685a7068e)))) (q (q (q (w 0x1d2c2f7864500ea 0x6c4e388f913aa 0x734042816280eb 0x8cc338833512de) (w 0x23e40718075139e 0x20200bc001002e 0x1d61168231022a 0x13ec0be84470a49)) (q (w 0x34403e8059008e 0x1661f4817905b6 0x5341ec8597131e 0x1d41988335073e) (w 0x14a44ed866901c6 0x32bc5c440758002 0x38c089876307d2 0x28b2040c01b05b6))) (q (q (w 0x15d42938de512aa 0xd4c68485970102 0x34c09780b505b6 0x38c000852900aa) (w 0x18b44e740818036 0x169c6a5809110ea 0x3d7448880811342 0x1d43a589d512ae)) (q (w 0x42f7801702da 0x1b8c11040178482 0x6c73480610082 0x149c371809280eb) (w 0x6c2ed80610082 0x13ac0a68e348083 0x263c2af88092056 0x38c0ca81130442))))) (q (q (q (q (w 0x5c2f788f901fe 0x18600d800114f6 0x29ec0288b6d1081 0xe8c437405199b2) (w 0x42414f8b6914ba 0x2062f78353022a 0x111c0d98d2511b1 0x3e4450a8b4d000e)) (q (w 0x331c3be87490eae 0x15b404087810dc6 0x2464ba89d50bde 0x105403185ad16b5) (w 0x13ac3e38c1108a6 0xcc01481a11c82 0x19bc2f780910442 0xa600d89c70d26))) (q (q (w 0x1dec7c884451429 0xd940848a5c80c7 0xa2048c5ef059a 0x17bc2b6808100c6) (w 0x4162014c97513aa 0x18e5b489d906ae 0x17bc2b680290b2e 0xa64ba89d50122)) (q (w 0x24e1d383a31001 0x20406180910052 0x17bc0a289110ada 0xa607189d512ea) (w 0x2fec40082c71b99 0x16b4084859d06ae 0x2442f780630bde 0x24442b680910126)))) (q (q (q (w 0x25d42f7802901a6 0x23d412c402993aa 0xec57f8e410dc2 0x88438880330342) (w 0x3dc06185db0d42 0x1a031c01b01c6 0x1cc439988f513ca 0x18c37182490076)) (q (w 0x36ea01dc0f70bb6 0x2b8c02840638ea6 0x39ec50e87d510f6 0x35cc41188271056) (w 0x17bc07e80631002 0x15b404880930122 0x1464ea89750bde 0x14a4014803b139d))) (q (q (w 0x14448880d302da 0x15d402040298002 0x14448880d30052 0x40b6852913b6) (w 0x268400b806112ae 0x6da014c00114f6 0x6ea01dcc790392 0x149c720819f0302)) (q (w 0x14019802d0b2e 0x44c30b82211a12 0x3d7448880e3032a 0x42f788f901fe) (w 0x255c00d85050e96 0x1962002c029002e 0x14ac03587291fb2 0x189425081fd0f46)))))))) (q (q (q (q (q (q (q (w 0x30c40089171e8e 0x27cc430887b1522 0xd4c1ac87670fb6 0x231446388c90b36) (w 0x27ac6648db11196 0x290c2f78a070a0a 0x27544ba83a90e96 0x3d7448880d301c6)) (q (w 0x6c3a585ef138e 0xb472d876a805b 0x144ab80010bde 0x2682002c029002e) (w 0x144ab874b1a02 0x44c11040058052 0x14d479788e88053 0x30b4110402d800a))) (q (q (w 0x42c020c1530226 0x38c0b685290f02 0xd4c08040518036 0xe7c3a482211b62) (w 0x146c098873d0286 0x1d0c06e80470a2e 0x19242f780e300a2 0x14d44c8801b1852)) (q (w 0x1400b8001005a 0x241a028c0051f86 0x1863a585ef1eba 0x18406980410281) (w 0xb40b6853501c6 0x5c00085290f02 0x28400d8051000a 0x25c3ff4017800a)))) (q (q (q (w 0x1400b80690a52 0x160028fc30002 0xf5c1cf815507b1 0x3cc0d281a30b2e) (w 0x1401588f913b6 0xdc428540178002 0x33245248469067a 0x16bc6b38e3d140e)) (q (w 0x24440aa874b0bde 0x25d44ea89c700ba 0x4002801700ce 0x17744d040178036) (w 0x14000801700ce 0x271a002c00502d6 0x13cc60640178036 0x4941038d8d101e))) (q (q (w 0x26f2016c9f30f52 0x2532020c00500de 0x13b434a874b0b66 0x4020899714f6) (w 0x144de816b000a 0x25477285c08003 0x1e040f3802702f2 0x30644e340058002)) (q (w 0x9e00d80011352 0x14a400b8c271c1d 0x6c00089c9004e 0x470288f0802f) (w 0x33344cc40418036 0x104000874b184e 0x6c00b8027138e 0x2aac8b5890c802f))))) (q (q (q (q (w 0x5c4a78c271332 0x271c00080270082 0x134454c40178036 0x9e08a85c10eea) (w 0x3c9a002c0050339 0xea44d0809d0362 0x15443c0802f02ca 0x160028dfb0002)) (q (w 0x9e08a82e1004d 0x40218005043d 0x13841f48018800b 0xac6fd89568033) (w 0x40028043043e 0x5241198fc0800b 0xa8427f81671f5a 0x38c10481fb0266))) (q (q (w 0x39c067402f8036 0x23415085b9039a 0x59c00f4041816e 0x4a00fc0b70082) (w 0x108c2818c370e6e 0x13842a686a11d3e 0x8243c0801e8027 0x22e200fc0010a9a)) (q (w 0x10c47424041808e 0x1462ea80f7157e 0x255a02ec2210155 0x4640bc40619f86) (w 0x30a031ca210b82 0x1f1422880330062 0x15341b984e107d6 0x3a1429c84308063)))) (q (q (q (w 0x30e40418031004e 0x38fc02881f500c6 0x24d426a854d09c2 0x263a013c0e30c36) (w 0x5b41df80271832 0x9403040278002 0x186c49a8005004e 0x2d9a013ce5f0002)) (q (w 0x280450e87690da6 0xc63a587d30fa2 0x48b5801f131d 0x1d3c6e18768803f) (w 0x17942fe86370b2e 0x209450e8a0113d6 0xb4c75b882f1046 0x25d46e081e911b2))) (q (q (w 0x1d2c52180010a9a 0x26c4ab40518752 0x138400989cf00a2 0x7a400440518002) (w 0x7c028898e8013 0x1c2200fc027002e 0xcb41058019038a 0x4009878107d2)) (q (w 0x343c85d824c8033 0x41f46a6814f1fb6 0x1fec4f98a0102de 0x16d446588c50fb6) (w 0xc2028c06d0c8a 0x53467687d31ed2 0x27ac2f28dd300e6 0xc6000854d01c6)))))) (q (q (q (q (q (w 0x1c741a98a011bd9 0xb7c6dc8caf0fa6 0x5340b4823b19da 0xc41cf80b30662) (w 0x4c27080e300a2 0x16d400c88850002 0x7cc46c86450e96 0x16d476089570222)) (q (w 0x4c4d089cf22e6 0x25d40b680010692 0x110c4e740319222 0x11c5d28e670bca) (w 0x13dc2a285211cea 0x1b5441189a1143a 0x165c2db85a30b6a 0xda47608b7d078e))) (q (q (w 0x25d43a580010752 0x7c018898e80a3 0x21740138005002e 0x273a002c0011832) (w 0x4e349898f0026 0x255c0098019131d 0x7c488800100a2 0x3af40028017004e)) (q (w 0x397c00080050d22 0x3794270800c800b 0xf47038a17036e 0x3600d81390aba) (w 0x244400680650339 0x255c2948001030e 0x872006c8f90056 0x416e89110b92)))) (q (q (q (w 0x1447c802b12ae 0x36002800d1342 0x5e4020822f00b1 0x24d401e8669131e) (w 0x4e29480010c36 0xda405a80d31221 0x38c00cce4306a6 0x268200fc0050026)) (q (w 0x4c3a5801f199a 0x255a006c005001a 0x360068013840a 0xf4334855d03a1) (w 0x255a00fc5290002 0x66071802b0032 0x263c51c808b0319 0x236448888cd11f2))) (q (q (w 0x430d8f3705ba 0x644d0802b12ae 0x7c0ce800511f2 0x66006800511f2) (w 0xf5407281b700b9 0x7e00d8d7105d6 0xb8405c80a30189 0x50c0be800303ea)) (q (w 0x2abc020864102f2 0x276a013c4e1007a 0x9e488802700ca 0x1e44ed84eb1de1) (w 0x9c000855900ea 0x14a4000898f0ab2 0x2682013c95702da 0x764ab8027003a))))) (q (q (q (q (w 0x9e00d80290161 0x19dc014cd531455 0xb0c6b586ef0da6 0x2b8428f805307e2) (w 0xcdc14089f30092 0x1a4c3e987d118d6 0x273c67682350c8a 0xf5c70f80fb021a)) (q (w 0x6dc00f82a1004e 0x55407189d502fa 0xb4402401f8222 0x2de434882811002) (w 0x66405f80bd0dde 0x27540ed81df0f1a 0x944ed874b12ea 0x1fb43e980fd002e))) (q (q (w 0x1ca43eb879f143a 0x11c01b8a6f09c2 0x13ac2ac812d004e 0x2e343e889ff0a5a) (w 0x180c08881f311b2 0x244455589a102aa 0x34071801d22d6 0x6c00280190002)) (q (w 0x26b430e801e805b 0x11c016839f0756 0x13842ac812d004e 0x268401289db002e) (w 0x10548b589111556 0x14b4275806d0dce 0x23645c687d113fe 0x74000811103e6)))) (q (q (q (w 0x554301800d01c6 0x263c00d80050032 0x5e5078176801b 0x3bc4000861b1471) (w 0x260453d84ed0e86 0x340008c2718b6 0x3462d8e03000a 0x33c412b40018002)) (q (w 0x173c06980790b96 0x48c5f640058ab2 0xeec005400d8542 0x11c006400b81c6) (w 0x78c3338100801b 0xcd4198804d15a6 0x154097800d0462 0xba006c00b01c6))) (q (q (w 0x1ec4c74019822a 0x7340ee401d91f2 0x7e00089dd03c6 0x9605b8105019d) (w 0x17d423f80cd1015 0xf246a58d271a8a 0x174c191882510ee 0x1aa44de402d86d2)) (q (w 0x13fc1cf898f005a 0x275461c82a10166 0x740b6917312ea 0x82400f80251222) (w 0x2c4d8801913b6 0x19244ee800d1342 0x6c00083bf0cde 0x26f430680a8805f))))))) (q (q (q (q (q (q (w 0x25d44ea8089005a 0x740b689a122e6 0x82400f80251222 0x344d8801913b6) (w 0x2c1df866f0c92 0x2774059839f005e 0xb64c7801b0002 0x21dc0b880cb1a89)) (q (w 0x26f42e983230fa6 0x1dfc0ff88d91132 0x26848b9808907d2 0x24441b4801d02da) (w 0x276c104801f004a 0x192400689b10032 0x277400583bf0cde 0x4016814d005e))) (q (q (w 0x1a1200cc98f0036 0x62413185670892 0x3244c7808f031e 0xa3414b81ab08da) (w 0x3540678191027a 0x8c40f182a102ae 0x2cc0a881d30772 0x44ee800b12de)) (q (w 0x98c2228034803b 0x74c0c78bd3052e 0x7c404280db0166 0x242c7e7401f839a) (w 0x404289dd0152 0x7c0a68e81137a 0x24442da84ed0a52 0x23e400e81f1020a)))) (q (q (q (w 0x268400c8a7b0016 0x19bc32489dd001a 0x263c00d8001077e 0x78c1188024803b) (w 0x2c07181d3066a 0x78c2dc825a803f 0x1f419883b915a6 0x27744c780e30462)) (q (w 0x2f6413a402d8002 0x72c07881e315a6 0xb442982a1004a 0x14a40058105003e) (w 0x6400e89dd02da 0x17c054401f8002 0x16d451f8bcb0bca 0x263c00f891122e6))) (q (q (w 0x29ec2ee8155137a 0x268400e816d09da 0x19bc32489dd001a 0x6c0008019077e) (w 0x106404f8070803f 0x65c5e5852f163e 0x25d44ea81550d82 0x6d442889ff09da)) (q (w 0xfb442d87eb0372 0x45cc53d89110b6a 0x29ec1b4801102da 0xc0e680251222) (w 0x344d0800b003e 0xefc337864913ba 0x6c000801d0032 0x2e2f88e3c8007))))) (q (q (q (q (w 0xc4ee8217139d 0x2772001c2410002 0xc009400d8002 0x464e40038482) (w 0x23ac73e89808023 0x1a0489940139342 0x13e479a8c9308b2 0xcc42b0855f01de)) (q (w 0x5940c18ad31306 0x9c089803302c2 0xac09c81950316 0x6647c800301c6) (w 0x7e200ec5610075 0x12c08d801d010e 0x5845698a35131e 0x7bc0c580270226))) (q (q (w 0x14a4071802b0272 0xc00880130032 0x8a00cc4b111f2 0x3e0d481e5001e) (w 0x22a46eb86a10405 0x3c10e81a7000e 0x186c09c8a4d0352 0x6c00180110032)) (q (w 0x156453c88f8801f 0x4c00c800f11d2 0x460008c7c801f 0x276a009c5351379) (w 0x202a00cc53502ba 0x21d40ec8e47094e 0x219c4ff85ab0fe2 0x554735852d1aea)))) (q (q (q (w 0x6c00180450be2 0x5409084f501c2 0x6448b8b8d179e 0x4429a897513aa) (w 0xc007804502aa 0x128414540158036 0x362472382f519b2 0x27fc415887f13f2)) (q (w 0x543e887d90fb6 0x6400780450be2 0x4429a897513aa 0x560d7801b0006) (w 0xda4005c1550015 0x14d400a89110b5e 0x4400c800f008a 0x30b200ac01b0006))) (q (q (w 0x15c0238027027e 0x38c29a8957021e 0x5400940198006 0x44007816d0032) (w 0x9c616818a8027 0x5600180e301a6 0x241c67385af0015 0x14a40bd8991002a)) (q (w 0x263c0b58e03008a 0x3c0b68013130a 0x2e00d80030022 0x1c7414a82990185) (w 0x43ec5c182ed0dfe 0x38c2e58fcf138a 0x2712009c4e1184e 0x6c1fd851d1f9e)))))) (q (q (q (q (q (w 0x5462986b2802b 0x7d4009804700ee 0x3c0b68471000a 0x2c0088c2701c6) (w 0x3c0b68019077e 0x64c00585090022 0x23f4015895a800b 0x1144de400b8002)) (q (w 0x46001800f8036 0x3a2009c5050009 0x1c8c0fc80af09b2 0x36c06a82b9038e) (w 0x54403f80210362 0x2b1c0b281e10e2a 0x263c4d8801111f2 0x3d6c53d4011801a))) (q (q (w 0x429a00ac0050be2 0x2cc1b487a9073e 0x5340ad811d02b2 0xbbc3a783f5002a) (w 0x21dc4168a551402 0x17c478984c910fe 0x169c4e3897513aa 0x6c002800314f6)) (q (w 0x464de801112ae 0x32405380a301d1 0x22c41368e6f03ea 0x13840ae83ef1132) (w 0x374c80582a1042a 0x442a6800d0c1a 0x3f3c31f4015931e 0x2a4200cc1e909ba)))) (q (q (q (w 0x18042fd82011af6 0x1fe43e983a1074a 0xb4c5c68857002e 0x1a4c0aa84ed00da) (w 0x375a00ec003000a 0x43ec4ac88f3089a 0x138400c81e91a82 0xb84082401f8036)) (q (w 0x17c07d86af039e 0x18a400b8fcd015a 0x6400f85e51f9e 0x275400e88d903d2) (w 0x13843348975138e 0xe447c89b102aa 0x6600d8013000a 0xacc37c86a10f75))) (q (q (w 0xa4845401d89c2 0x1db43a487930dde 0x2b8450080491a9a 0xb2c41188250da6) (w 0x3e9446c82d314ea 0xda434989b113aa 0x6448885b5159e 0x88c4c7801d139e)) (q (w 0x344ab89c7002a 0x6c00980030022 0xb3c412401f800a 0x384c1f883c701f6) (w 0x2cc11d805b073e 0x242c4b7811902a2 0x26c4276801f1f9e 0x16d41b484e101c6))))) (q (q (q (q (w 0x744e780191222 0x88c0088957131e 0xc002800d002a 0x554113401f8026) (w 0x8600980051362 0x8447c8a39003d 0x744e780190c36 0x255c008898f002a)) (q (w 0x2940274011801a 0x23a40228984802b 0x37246fd801b0006 0x4460c85290022) (w 0x766f080108033 0x371c0a680fb0315 0x13b42d385f11d02 0x6404b80430d2a))) (q (q (w 0x3fa200fc0050022 0x4400c801f02da 0xfa009c013003a 0x7e00980110032) (w 0x8e0098e050021 0x6e00d801d130d 0x9600e821d0025 0x456a000c0011325)) (q (w 0xa600f801d0046 0x1c7e680fb0011 0x139c6a08c470bca 0x140018ddf03d2) (w 0x395c07d8112800f 0x38c2cb862917ae 0x1400880130e86 0x1fe400a8e568013)))) (q (q (q (w 0x233c00b82d30bca 0x2407180071e06 0x7c2768013003a 0x29b2003c0050006) (w 0xa400389071592 0x7401180250002 0x6404b801b0d26 0x1400f84ed0022)) (q (w 0x316c4c440018006 0x4c0088c290002 0x60088013182e 0xac0004007877e) (w 0x30b442980268013 0x8ec1368e570a6e 0x43c02b87431916 0x2c47c8c2901c6))) (q (q (w 0x1c00080090006 0xed402b8b06800f 0x400680e31916 0x1a004c001037a) (w 0x4aa001c003001e 0xfb442889ff1cc6 0x2444087814d0006 0x4002800d0012)) (q (w 0x30408b4003800e 0x43c071860d1cae 0x4006800300ae 0xc8b58020800b) (w 0x5ac0008007000a 0x2 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h58 h59 h64 h81 h91 h92 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755731 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,Z1752,(R u15 Z2400 15)⟩,⟨⟨Z179,Z3775,Z179,Z179⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z2630⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u120 Z2841 120)⟩,⟨⟨Z598,(R Z4103 u36 36),Z598,Z598⟩,Z1537,(R u37 Z2291 37),Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),Z1798,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z270 u5 5),Z3823,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u120 Z2679 120)⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,(R (R Z1336 u92 92) u122 122),(R Z2166 u122 122),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z651,(R Z4121 u60 60),Z651,Z651⟩,(R u15 Z1556 15),Z2336,Z3319⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,Z995,Z1854,(R Z2487 u128 128)⟩,⟨⟨(R u15 Z318 15),Z3880,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z505,Z4049,Z505,Z505⟩,(R u21 Z1458 21),(R Z2221 u123 123),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z709,Z4140,Z709,Z709⟩,Z1608,Z2358,Z3378⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,(R Z1040 u92 92),(R u37 (R Z1888 u5 5) 37),Z2583⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1218 120),(R u120 Z2054 120),(R u120 Z2793 120)⟩,⟨⟨(R u91 Z546 91),Z4081,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1512,Z2264,Z3155⟩,⟨Z814,(R u37 (R u1 Z1666 1) 37),Z2379,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1757,Z2411⟩,⟨⟨Z183,Z3782,Z183,Z183⟩,Z1102,(R u37 Z1915 37),(R Z2642 u123 123)⟩,⟨⟨Z470,Z3950,Z470,Z470⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u58 58),Z2858⟩,⟨⟨(R Z612 u92 92),(R Z4107 u36 36),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1541,(R u101 Z2307 101),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1808,Z2462⟩,⟨⟨Z286,Z3835,Z286,Z286⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z2683⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,(R (R Z1340 u92 92) u122 122),Z2170,(R u57 Z2926 57)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4125,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u15 Z1563 15),Z2342,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1011 u28 28),Z1861,(R Z2537 u81 81)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3885,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1188,(R (R Z2032 u36 36) u56 56),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z510,Z4068,Z510,Z510⟩,(R u85 Z1481 85),Z2252,Z3105⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,(R (R Z1630 u16 16) u64 64),Z2365,Z3395⟩⟩,⟨⟨⟨Z153,Z3733,Z153,Z153⟩,(R u21 Z1057 21),(R u101 Z1892 101),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z434 65),(R Z3928 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,Z2059,Z2797⟩,⟨⟨(R u91 Z558 91),Z4085,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1516,Z2268,(R (R Z3179 u58 58) u64 64)⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),Z2385,Z3456⟩⟩⟩,⟨⟨⟨⟨Z35,Z3559,Z35,Z35⟩,Z922,Z1762,Z2420⟩,⟨⟨Z188,Z3789,Z188,Z188⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2647⟩,⟨⟨Z474,(R Z3958 u60 60),Z474,Z474⟩,Z1296,(R Z2142 u58 58),(R u120 Z2892 120)⟩,⟨⟨(R Z616 u92 92),(R Z4112 u36 36),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1545,(R u101 Z2316 101),Z3257⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z970 91),Z1813,Z2470⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,(R u85 Z1157 85),(R u101 Z1985 101),Z2687⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2195 u44 44) u59 59),(R u121 Z2939 121)⟩,⟨⟨Z678,(R Z4130 u60 60),Z678,Z678⟩,Z1583,Z2346,Z3333⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1016,Z1866,Z2560⟩,⟨⟨(R Z375 u16 16),Z3907,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1196,(R u120 Z2045 120),Z2753⟩,⟨⟨Z516,Z4072,Z516,Z516⟩,Z1496,Z2256,(R u57 Z3117 57)⟩,⟨⟨(R u15 Z736 15),Z4152,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1635,Z2369,Z3432⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3749,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1064 85),(R u101 Z1898 101),Z2601⟩,⟨⟨(R u65 Z443 65),Z3932,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1227 120),(R u57 Z2074 57),Z2823⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4089,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1520,Z2272,(R (R Z3184 u58 58) u64 64)⟩,⟨Z822,Z1712,(R u15 Z2389 15),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3568,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,Z1785,(R Z2434 u79 79)⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,(R u85 Z1111 85),(R u101 Z1940 101),Z2675⟩,⟨⟨Z478,(R Z4011 u60 60),Z478,Z478⟩,(R (R Z1312 u28 28) u58 58),Z2154,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u15 Z621 15),Z4116,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1550,Z2330,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z982 91),Z1846,Z2483⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u120 Z2691 120)⟩,⟨⟨Z501,Z4039,Z501,Z501⟩,(R (R u91 Z1393 91) u123 123),Z2214,(R u121 Z2943 121)⟩,⟨⟨(R Z697 u16 16),Z4134,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u91 Z1592 91),Z2351,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1031,Z1870,(R Z2566 u58 58)⟩,⟨⟨Z403,(R Z3915 u60 60),Z403,Z403⟩,Z1213,Z2050,(R Z2777 u56 56)⟩,⟨⟨(R u15 Z525 15),Z4077,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1504,Z2260,(R u121 Z3138 121)⟩,⟨⟨(R (R u15 Z746 15) u16 16),Z4161,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,(R (R Z1655 u92 92) u128 128),Z2373,Z3437⟩⟩,⟨⟨⟨Z175,Z3760,Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R Z2618 u59 59)⟩,⟨⟨Z455,(R Z3937 u60 60),Z455,Z455⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R u120 Z2837 120)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4099,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1530,(R u37 Z2278 37),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z827 u79 79),(R Z1735 u36 36),Z2394,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,Z1753,(R u15 Z2401 15)⟩,⟨⟨Z180,Z3776,Z180,Z180⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z2632⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,(R u121 Z1271 121),Z2112,(R u120 Z2842 120)⟩,⟨⟨Z600,(R Z4104 u36 36),Z600,Z600⟩,Z1538,(R u37 Z2294 37),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z61,Z3614,Z61,Z61⟩,(R Z933 u81 81),Z1799,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨(R Z272 u5 5),Z3825,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u120 Z2680 120)⟩,⟨⟨Z486,(R Z4022 u36 36),Z486,Z486⟩,(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z654,Z4122,Z654,Z654⟩,Z1557,Z2339,Z3321⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1005,Z1855,Z2488⟩,⟨⟨(R Z323 u5 5),Z3881,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,Z2011,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z506,Z4065,Z506,Z506⟩,(R u21 Z1461 21),(R Z2222 u123 123),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z710,Z4141,Z710,Z710⟩,(R (R Z1627 u16 16) u28 28),Z2359,Z3380⟩⟩,⟨⟨⟨Z147,Z3721,Z147,Z147⟩,(R Z1041 u92 92),(R u101 Z1889 101),Z2586⟩,⟨⟨(R u1 Z417 1),Z3925,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1219,Z2055,(R u120 Z2794 120)⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,Z1513,Z2265,Z3158⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),Z2380,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,Z1758,Z2413⟩,⟨⟨Z185,Z3783,Z185,Z185⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R Z2644 u123 123)⟩,⟨⟨Z471,Z3951,Z471,Z471⟩,Z1288,(R Z2139 u44 44),(R u120 Z2886 120)⟩,⟨⟨Z613,(R Z4108 u36 36),Z613,Z613⟩,Z1542,(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z1809,Z2465⟩,⟨⟨Z287,Z3840,Z287,Z287⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R u120 Z2684 120)⟩,⟨⟨Z492,Z4027,Z492,Z492⟩,(R u91 Z1378 91),(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4126,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u15 Z1569 15),Z2343,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1013 u28 28),Z1862,Z2541⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,Z1190,(R (R Z2034 u36 36) u56 56),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z511,Z4069,Z511,Z511⟩,(R u85 Z1482 85),Z2253,(R u57 Z3106 57)⟩,⟨⟨Z719,Z4147,Z719,Z719⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2366,Z3410⟩⟩,⟨⟨⟨Z155,Z3735,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z437 65),Z3929,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),Z2064,Z2799⟩,⟨⟨(R Z560 u79 79),Z4086,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1517,Z2269,(R (R Z3180 u58 58) u64 64)⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),(R u15 Z2386 15),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,Z923,Z1763,Z2425⟩,⟨⟨Z189,Z3792,Z189,Z189⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2651⟩,⟨⟨Z475,Z3959,Z475,Z475⟩,(R Z1309 u28 28),(R (R Z2143 u44 44) u58 58),(R u120 Z2897 120)⟩,⟨⟨(R Z617 u92 92),(R Z4113 u36 36),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1546,(R u101 Z2317 101),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z971 91),Z1814,Z2474⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,(R u85 Z1158 85),(R u101 Z1986 101),Z2688⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2196 u59 59),(R u121 Z2940 121)⟩,⟨⟨Z690,Z4131,Z690,Z690⟩,(R u91 Z1584 91),Z2347,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1018,Z1867,(R Z2562 u58 58)⟩,⟨⟨Z396,Z3909,Z396,Z396⟩,Z1199,(R u120 Z2047 120),Z2770⟩,⟨⟨(R u15 Z517 15),Z4073,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1500,Z2257,(R u57 Z3118 57)⟩,⟨⟨(R u15 Z737 15),Z4153,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1640,Z2370,Z3433⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,(R u85 Z1066 85),(R u101 Z1901 101),Z2606⟩,⟨⟨(R u65 Z446 65),Z3933,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1228 120),(R u57 Z2076 57),Z2824⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4090,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1525,Z2273,Z3192⟩,⟨Z823,Z1729,Z2390,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,Z928,(R Z1788 u36 36),Z2435⟩,⟨⟨Z258,Z3816,Z258,Z258⟩,(R u85 Z1112 85),(R u101 Z1941 101),Z2676⟩,⟨⟨Z479,Z4017,Z479,Z479⟩,(R Z1313 u58 58),Z2156,(R u120 Z2908 120)⟩,⟨⟨(R u15 Z622 15),Z4117,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1551,Z2332,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z985 u81 81),Z1848,(R Z2484 u128 128)⟩,⟨⟨(R u15 Z305 15),Z3876,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u120 Z2692 120)⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,Z1447,(R Z2217 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z698,Z4135,Z698,Z698⟩,(R u91 Z1597 91),Z2353,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1036 u92 92),(R u37 Z1873 37),(R Z2567 u58 58)⟩,⟨⟨Z404,Z3917,Z404,Z404⟩,(R u120 Z1215 120),(R u120 Z2051 120),(R u120 Z2790 120)⟩,⟨⟨(R u15 Z530 15),Z4078,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1507,Z2261,(R u121 Z3143 121)⟩,⟨⟨(R (R u15 Z747 15) u16 16),(R Z4165 u60 60),(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,(R Z1656 u128 128),Z2374,Z3439⟩⟩,⟨⟨⟨Z176,Z3762,Z176,Z176⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R Z2620 u59 59)⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R u120 Z2838 120)⟩,⟨⟨Z592,Z4100,Z592,Z592⟩,Z1532,(R u37 Z2281 37),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1749,(R u15 Z2395 15),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1754,(R u15 Z2402 15)⟩,⟨⟨Z181,Z3778,Z181,Z181⟩,(R u21 Z1085 21),(R u37 Z1912 37),Z2639⟩,⟨⟨Z466,Z3948,Z466,Z466⟩,(R u121 (R u91 Z1274 91) 121),Z2117,Z2849⟩,⟨⟨Z602,(R Z4105 u36 36),Z602,Z602⟩,Z1539,Z2299,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),Z1800,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,(R u21 Z1132 21),(R u37 Z1961 37),Z2681⟩,⟨⟨Z488,Z4023,Z488,Z488⟩,(R (R Z1338 u92 92) u122 122),(R Z2168 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z663,Z4123,Z663,Z663⟩,(R u15 Z1561 15),Z2340,Z3322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1008,Z1858,(R u57 Z2490 57)⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,Z1182,Z2020,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z507,Z4066,Z507,Z507⟩,(R u85 Z1475 85),Z2250,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z711,Z4143,Z711,Z711⟩,(R (R Z1628 u28 28) u64 64),Z2361,Z3384⟩⟩,⟨⟨⟨Z149,Z3722,Z149,Z149⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z421 1),Z3926,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,(R u120 Z2056 120),(R u120 Z2795 120)⟩,⟨⟨(R u91 Z548 91),Z4083,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1514,Z2266,Z3166⟩,⟨Z816,(R u37 (R u1 Z1677 1) 37),Z2382,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,Z1760,Z2414⟩,⟨⟨Z186,Z3784,Z186,Z186⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R Z2645 u123 123)⟩,⟨⟨Z472,Z3953,Z472,Z472⟩,Z1293,(R (R Z2140 u44 44) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R Z614 u92 92),(R Z4109 u36 36),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1543,(R u101 Z2311 101),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z967 91),Z1810,Z2466⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,(R u21 Z1145 21),(R u37 Z1972 37),(R u120 Z2685 120)⟩,⟨⟨Z495,Z4028,Z495,Z495⟩,(R u91 Z1379 91),(R (R Z2193 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4127,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u15 Z1573 15),Z2344,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1014 u28 28),Z1864,Z2553⟩,⟨⟨Z369,Z3896,Z369,Z369⟩,Z1193,Z2042,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,(R u85 Z1487 85),Z2254,(R u57 Z3111 57)⟩,⟨⟨Z722,Z4148,Z722,Z722⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2367,Z3412⟩⟩,⟨⟨⟨Z158,Z3742,Z158,Z158⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z440 65),Z3930,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1224 120),(R u57 Z2067 57),Z2804⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,Z1518,Z2270,(R (R Z3181 u58 58) u64 64)⟩,⟨Z820,(R u101 (R u65 Z1703 65) 101),Z2387,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,Z1765,(R Z2430 u79 79)⟩,⟨⟨Z190,Z3794,Z190,Z190⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R (R (R Z2672 u36 36) u56 56) u60 60)⟩,⟨⟨Z476,Z3960,Z476,Z476⟩,(R (R Z1310 u28 28) u58 58),Z2144,(R u120 Z2901 120)⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1547,Z2325,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,(R u91 Z979 91),Z1817,Z2476⟩,⟨⟨(R Z295 u69 69),Z3873,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z2689⟩,⟨⟨Z499,Z4036,Z499,Z499⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2197,(R u121 Z2941 121)⟩,⟨⟨(R Z694 u16 16),Z4132,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u91 Z1586 91),Z2348,Z3338⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,Z1868,(R Z2563 u58 58)⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,(R Z1205 u56 56),Z2048,Z2771⟩,⟨⟨(R u15 Z519 15),Z4074,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1501,Z2258,(R u121 Z3132 121)⟩,⟨⟨(R u15 Z740 15),(R Z4156 u60 60),(R u15 Z740 15),(R u15 Z740 15)⟩,Z1646,Z2371,Z3434⟩⟩,⟨⟨⟨Z173,Z3758,Z173,Z173⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z447 65),Z3934,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1229,(R u57 Z2080 57),Z2826⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4097 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1527,Z2274,Z3204⟩,⟨(R Z824 u79 79),Z1732,(R u15 Z2391 15),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,Z1796,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,Z1128,Z1957,Z2677⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,(R (R Z1314 u28 28) u58 58),Z2161,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4118,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1552,Z2333,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,Z1849,(R Z2485 u128 128)⟩,⟨⟨(R u15 Z308 15),Z3878,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z2693⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,(R u21 Z1449 21),(R Z2219 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z700,(R Z4138 u60 60),Z700,Z700⟩,(R Z1603 u79 79),Z2354,Z3372⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,(R Z1037 u92 92),(R u37 Z1875 37),Z2574⟩,⟨⟨Z405,Z3918,Z405,Z405⟩,Z1216,Z2052,(R u120 Z2791 120)⟩,⟨⟨(R u91 Z541 91),(R Z4079 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1510,Z2262,(R u121 Z3144 121)⟩,⟨⟨(R (R u15 Z748 15) u16 16),(R Z4166 u60 60),(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,(R (R Z1657 u92 92) u128 128),Z2375,Z3445⟩⟩,⟨⟨⟨Z177,Z3763,Z177,Z177⟩,(R u21 Z1079 21),(R u37 Z1908 37),Z2623⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,(R Z1256 u27 27),(R u121 Z2102 121),(R u120 Z2839 120)⟩,⟨⟨Z595,Z4101,Z595,Z595⟩,Z1533,(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨Z883,Z1750,(R u15 Z2398 15),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,Z1755,Z2409⟩,⟨⟨Z182,Z3780,Z182,Z182⟩,(R u21 Z1086 21),(R u37 Z1913 37),(R Z2641 u123 123)⟩,⟨⟨Z469,(R Z3949 u36 36),Z469,Z469⟩,(R u121 (R u91 Z1277 91) 121),Z2135,Z2850⟩,⟨⟨Z604,(R Z4106 u36 36),Z604,Z604⟩,Z1540,(R u101 Z2304 101),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z1801,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z285,Z3833,Z285,Z285⟩,(R u21 Z1133 21),(R u37 Z1962 37),Z2682⟩,⟨⟨Z489,Z4024,Z489,Z489⟩,(R Z1339 u122 122),(R Z2169 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4124,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1562,Z2341,Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1010 u28 28),Z1859,(R u121 Z2516 121)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3883,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1187,Z2026,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z508,(R Z4067 u36 36),Z508,Z508⟩,(R u85 Z1478 85),Z2251,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z712,(R Z4145 u60 60),Z712,Z712⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2362,Z3385⟩⟩,⟨⟨⟨Z152,Z3724,Z152,Z152⟩,(R u21 Z1052 21),(R u101 Z1891 101),(R Z2589 u122 122)⟩,⟨⟨Z429,Z3927,Z429,Z429⟩,(R u120 Z1221 120),(R u120 Z2057 120),Z2796⟩,⟨⟨(R u91 Z554 91),Z4084,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1515,Z2267,Z3178⟩,⟨Z817,(R u37 (R u1 Z1678 1) 37),Z2383,Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3557,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z921,Z1761,Z2416⟩,⟨⟨Z187,Z3786,Z187,Z187⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R Z2646 u123 123)⟩,⟨⟨Z473,Z3954,Z473,Z473⟩,Z1294,(R (R Z2141 u44 44) u58 58),(R u120 Z2889 120)⟩,⟨⟨(R Z615 u92 92),(R (R Z4111 u36 36) u60 60),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1544,(R u101 Z2313 101),Z3253⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,Z1811,Z2468⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R u120 Z2686 120)⟩,⟨⟨Z496,(R Z4031 u60 60),Z496,Z496⟩,(R u91 Z1384 91),(R (R Z2194 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R u91 Z1580 91),Z2345,Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1015 u28 28),Z1865,Z2557⟩,⟨⟨Z372,(R Z3906 u36 36),Z372,Z372⟩,Z1194,(R u120 Z2043 120),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z513 15),Z4071,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u85 Z1488 85),Z2255,(R u57 Z3112 57)⟩,⟨⟨Z723,(R Z4151 u60 60),Z723,Z723⟩,Z1634,Z2368,Z3417⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1062 85),(R u101 Z1896 101),Z2594⟩,⟨⟨(R u65 Z441 65),Z3931,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1226 120),(R u57 Z2070 57),Z2806⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4088,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1519,Z2271,(R Z3183 u58 58)⟩,⟨Z821,(R u101 (R u65 Z1704 65) 101),Z2388,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3566,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1782,(R Z2432 u79 79)⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u120 Z2674 120)⟩,⟨⟨Z477,(R Z3993 u36 36),Z477,Z477⟩,(R (R Z1311 u28 28) u58 58),Z2147,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u15 Z619 15),Z4115,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1549,Z2329,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,(R u91 Z980 91),Z1845,(R Z2482 u128 128)⟩,⟨⟨(R Z297 u69 69),Z3874,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u120 Z2690 120)⟩,⟨⟨Z500,(R Z4038 u36 36),Z500,Z500⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2203,(R u121 Z2942 121)⟩,⟨⟨(R Z695 u16 16),Z4133,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1588,Z2349,Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,Z1869,(R Z2565 u58 58)⟩,⟨⟨Z402,Z3912,Z402,Z402⟩,(R Z1206 u56 56),(R u120 Z2049 120),(R Z2776 u56 56)⟩,⟨⟨Z521,(R Z4076 u60 60),Z521,Z521⟩,Z1503,Z2259,(R u121 Z3137 121)⟩,⟨⟨(R u15 Z743 15),(R Z4157 u60 60),(R u15 Z743 15),(R u15 Z743 15)⟩,(R (R Z1654 u92 92) u128 128),Z2372,Z3436⟩⟩,⟨⟨⟨Z174,Z3759,Z174,Z174⟩,Z1076,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z449 65),Z3935,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R u121 Z2093 121),(R Z2829 u56 56)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4098 u60 60),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1529,Z2276,(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z825 u79 79),(R Z1734 u36 36),(R u15 Z2392 15),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),Z1797,(R (R Z2457 u16 16) u44 44)⟩,⟨⟨Z262,Z3820,Z262,Z262⟩,Z1129,Z1958,(R u120 Z2678 120)⟩,⟨⟨Z481,Z4020,Z481,Z481⟩,Z1331,(R Z2164 u122 122),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z650,Z4119,Z650,Z650⟩,Z1553,Z2335,Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,Z1851,(R Z2486 u128 128)⟩,⟨⟨(R u15 Z309 15),Z3879,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1170 85),(R u101 Z1999 101),Z2697⟩,⟨⟨Z504,(R Z4047 u60 60),Z504,Z504⟩,(R u21 Z1455 21),(R Z2220 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,Z1606,Z2356,Z3375⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,(R Z1039 u92 92),(R u37 Z1879 37),Z2579⟩,⟨⟨(R u1 Z408 1),Z3922,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R u120 Z2792 120)⟩,⟨⟨Z542,(R Z4080 u36 36),Z542,Z542⟩,Z1511,Z2263,(R u121 Z3150 121)⟩,⟨⟨(R (R u15 Z749 15) u16 16),Z4167,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,(R (R Z1658 u92 92) u128 128),Z2377,Z3446⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,(R u21 Z1080 21),(R u37 Z1909 37),Z2627⟩,⟨⟨Z462,Z3943,Z462,Z462⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2106 121),(R u120 Z2840 120)⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,Z1536,(R u37 Z2290 37),(R (R Z3210 u122 122) u128 128)⟩,⟨Z894,Z1751,Z2399,Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
