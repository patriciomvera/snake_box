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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561655005256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 121510330671253) (lf 1711436586065559612)) (node (lf 112710479126669) (lf 68723570860085) (lf 68725718556749) (lf 3490121)) (node (lf 14429642887) (lf 55531042054213) (lf 13134550210374361710628) (lf 3506557)) (node (lf 1026915284316102788) (lf 7315529805) (lf 16980484269) (lf 1925155))) (node (node (node (lf 13221601413) (lf 16644735060) (lf 13221601413) (lf 13221601413)) (lf 106114751766673) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 10134659219) (lf 106115557138589) (lf 139103322218653) (lf 3539285)) (node (lf 119859250946194) (lf 8412670170696942895236) (lf 128108608413863) (lf 117657408552976)) (node (lf 22542605918217) (lf 7449862223) (lf 140203773452463) (lf 16644374568))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 1466515) (lf 136904298930389) (lf 3375385)) (node (lf 83418980732527781374738436) (lf 4362592303) (lf 6376087639) (lf 3391845)) (node (lf 794649) (lf 127008023044231) (lf 16712016103) (lf 125354526933016)) (node (lf 1044931881915941000) (lf 15101206735) (lf 1007667) (lf 12885450816))) (node (node (node (lf 92919001325703) (lf 16913465468) (lf 92919001325703) (lf 92919001325703)) (lf 12819161239) (lf 14967087323) (lf 3178801)) (node (lf 117110136283269) (lf 12953567420) (lf 123710025212113) (lf 3244399)) (node (lf 811043) (lf 8560262142083443769480) (lf 893035) (lf 125354795368476)) (node (lf 12684992677) (lf 5839151123) (lf 16712007896) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 990909030104334484) (lf 139105000063164)) (node (lf 918828891648401540) (lf 68723839311917) (lf 105181121531399715726917660) (lf 3244363)) (node (lf 1261021641035644936) (lf 55531042021381) (lf 1062977070778040484) (lf 3408255)) (node (lf 56627600613383) (lf 14027432133) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879653521) (lf 999917328870719638) (lf 3227907)) (node (lf 12013723795) (lf 139101174472861) (lf 139103053652125) (lf 3473751)) (node (lf 990878240020267148) (lf 56630151028807) (lf 1044962122311188646) (lf 16644177936)) (node (lf 10920940892388331929608) (lf 14027448463) (lf 16040927409) (lf 12080144436))) (node (node (node (lf 1122313) (lf 16644866148) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 136903762026649) (lf 3227943)) (node (lf 99516339626131) (lf 12953575611) (lf 123710025195735) (lf 3539301)) (node (lf 1946361873) (lf 1646665) (lf 136904835915945) (lf 16644243480)) (node (lf 1532077) (lf 14027432137) (lf 1666398938913718322) (lf 117660629778496))) (node (node (lf 110510650499205) (lf 12752044182) (lf 14967070875) (lf 3424565)) (node (lf 1237015) (lf 1597507) (lf 123709958095064) (lf 3359091)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 1958123) (lf 138548935098396)) (node (lf 15906349229) (lf 14698602707) (lf 8523833403) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 106114751783081) (lf 52232641372183) (lf 2089087)) (node (lf 113261375774854) (lf 68723570810909) (lf 139103053766869) (lf 3457359)) (node (lf 84122707067016) (lf 117111478853765) (lf 1892455) (lf 3539327)) (node (lf 127005338443943) (lf 15906480325) (lf 13503516619794991923246) (lf 109962437656616))) (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 119311441764505) (lf 3350935)) (node (lf 46732801122323) (lf 139100905906333) (lf 1826911) (lf 3277149)) (node (lf 516119) (lf 56630687948871) (lf 57731273498697) (lf 98966247473176)) (node (lf 128104447402121) (lf 14966972559) (lf 130857723298000) (lf 117659824472116))) (node (node (node (lf 40134925950981) (lf 15772467302) (lf 40134925950981) (lf 40134925950981)) (lf 11363464594523139899412) (lf 136903761928345) (lf 3457321)) (node (lf 99516339658901) (lf 140200686117039) (lf 140202833862863) (lf 3457383)) (node (lf 6509797393) (lf 12101532530700077023240) (lf 136904835899593) (lf 92369446043676)) (node (lf 128655344124076) (lf 123709085524113) (lf 1859795) (lf 12885778496))) (node (node (lf 92919001391241) (lf 12819341499) (lf 68725718605909) (lf 3375425)) (node (lf 5838659603) (lf 811075) (lf 1859683) (lf 3252619)) (node (lf 99517413531813) (lf 1925325) (lf 68726792429645) (lf 12885426211)) (node (lf 7449468967) (lf 1744981) (lf 17114816731) (lf 15436636262)))) (node (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 11879702673) (lf 1540282755446259734) (lf 140204511707358)) (node (lf 936845489248256140) (lf 103916399665309) (lf 139103322218709) (lf 3391829)) (node (lf 118757524684936) (lf 125908377182341) (lf 13208364209916567371814) (lf 98965710602256)) (node (lf 15503581351) (lf 1695823) (lf 16040911023) (lf 125355600674856))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 1482931) (lf 136903762043081) (lf 3547567)) (node (lf 46732801155093) (lf 9298010295745849426076) (lf 6510338135) (lf 3440993)) (node (lf 532509) (lf 113812943986823) (lf 15638257893) (lf 109961363914776)) (node (lf 792726454291169416) (lf 53331750395977) (lf 130857454665904) (lf 15772057652))) (node (node (node (lf 40134926082057) (lf 2031723) (lf 40134926082057) (lf 40134926082057)) (lf 103366241173652) (lf 1794139) (lf 3195179)) (node (lf 117110136316053) (lf 1581121) (lf 1144037465621479630) (lf 3244397)) (node (lf 6510092313) (lf 8560262142083443769540) (lf 16712016041) (lf 109961632350236)) (node (lf 7315365933) (lf 5839167571) (lf 16712007896) (lf 139650862661696))) (node (node (lf 7379454313395251101828) (lf 16845889723) (lf 68725987057749) (lf 3375433)) (node (lf 10268893319) (lf 1859779) (lf 1876069) (lf 3375485)) (node (lf 125905424130181) (lf 1794243) (lf 16980484325) (lf 14362001443)) (node (lf 12819243183) (lf 1531274456545771540) (lf 68727732019293) (lf 16912449603))))) (node (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 990910679573217476) (lf 14020088513050138345532)) (node (lf 112711552868493) (lf 35738221977645) (lf 51132995575837) (lf 3539273)) (node (lf 963853893275631750) (lf 46734143692805) (lf 13134568226422339960868) (lf 3539325)) (node (lf 1026919682631049348) (lf 6241755205) (lf 15906480301) (lf 2031651))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 12953460909) (lf 999917878962176150) (lf 3162371)) (node (lf 12013707411) (lf 139101174472885) (lf 139103053717709) (lf 3359063)) (node (lf 1286173) (lf 8412670172895966150788) (lf 131407143297191) (lf 123154966773776)) (node (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 9372022478413690945710) (lf 138549740404776))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 123709622493337) (lf 3408153)) (node (lf 86321931657363) (lf 69823350956079) (lf 69825364418639) (lf 3424613)) (node (lf 532497) (lf 7896134315035445444742) (lf 15638257865) (lf 126454038577176)) (node (lf 385069) (lf 123709085573265) (lf 811091) (lf 13087801408))) (node (node (node (lf 110511187370119) (lf 17047683198) (lf 110511187370119) (lf 110511187370119)) (lf 12752142502) (lf 16846135515) (lf 3309875)) (node (lf 6641530511650192507012) (lf 106115624304816) (lf 123710025179345) (lf 3285391)) (node (lf 1351717) (lf 8560262142083443753096) (lf 909419) (lf 126454307012636)) (node (lf 11611185293) (lf 14430150867) (lf 2056315) (lf 14362001475)))) (node (node (node (node (lf 1597575) (lf 13422649416) (lf 1597575) (lf 1597575)) (lf 35737416605737) (lf 990910679573102740) (lf 139104999932092)) (node (lf 5301739535) (lf 68723839311901) (lf 123709890978005) (lf 3260747)) (node (lf 119307280507029) (lf 117111747322053) (lf 1044961022799544484) (lf 3441023)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 69826438291535) (lf 105564391079976))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 12953460881) (lf 123709622509781) (lf 3252619)) (node (lf 14161207443) (lf 103915996946589) (lf 9298167940976811344076) (lf 3490135)) (node (lf 990895282651873420) (lf 56630687899719) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 15906709713) (lf 13087703092))) (node (node (node (lf 40133852209159) (lf 138553766936676) (lf 40133852209159) (lf 40133852209159)) (lf 1387141674136125476) (lf 136904298930377) (lf 3309863)) (node (lf 117108525670547) (lf 140200686117051) (lf 140202833862875) (lf 3359079)) (node (lf 4362313753) (lf 40136939708425) (lf 16712016101) (lf 138548666662936)) (node (lf 1925293) (lf 15101206733) (lf 2056419) (lf 123158187999296))) (node (node (lf 92919001325701) (lf 104465551376534) (lf 1810525) (lf 3473717)) (node (lf 47830433718291) (lf 565315) (lf 123709958095056) (lf 3391859)) (node (lf 55528894308389) (lf 1695949) (lf 1925347) (lf 139648446742556)) (node (lf 15906218125) (lf 14430134419) (lf 17114833147) (lf 15301640259)))) (node (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 11879702697) (lf 1540282755446358086) (lf 1720444884832075870)) (node (lf 1187857) (lf 106115557187765) (lf 121510733455517) (lf 3293521)) (node (lf 972861642219094152) (lf 125907571875973) (lf 57731273252903) (lf 83572547584016)) (node (lf 11342766215) (lf 13758931085) (lf 13503584176538449985582) (lf 116559507521576))) (node (node (node (lf 4765048839) (lf 139652339056726) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 123709622509769) (lf 3416479)) (node (lf 29139004497941) (lf 7084401006900703232156) (lf 53332690034775) (lf 3342685)) (node (lf 778263) (lf 56630687883271) (lf 57731273498665) (lf 105563317338136)) (node (lf 97318121808009) (lf 16040714383) (lf 130857723297968) (lf 123157382692916))) (node (node (node (lf 22541666230281) (lf 16644882534) (lf 22541666230281) (lf 22541666230281)) (lf 1387141674136010772) (lf 9150593986187843240136) (lf 3506473)) (node (lf 117108525703317) (lf 17114325179) (lf 140202699612375) (lf 3506535)) (node (lf 6510092317) (lf 12101532530700077006856) (lf 136904835899561) (lf 98966515908636)) (node (lf 1417261) (lf 14027399313) (lf 1859763) (lf 15772155968))) (node (node (lf 110511187435657) (lf 12685107379) (lf 51133398294557) (lf 3408193)) (node (lf 5838659591) (lf 1614019) (lf 6913040483) (lf 3449251)) (node (lf 125905692598437) (lf 1695939) (lf 68726792429613) (lf 1597475)) (node (lf 7449600047) (lf 51132995510293) (lf 17114816699) (lf 1925315)))) (node (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 119311441748119) (lf 140204511707326)) (node (lf 936845489248256136) (lf 139100906021045) (lf 123709890928797) (lf 3424597)) (node (lf 118757524668552) (lf 8412670172896167502018) (lf 13208337187768711561254) (lf 105562780467216)) (node (lf 15503515783) (lf 5436465223) (lf 17114718415) (lf 126455112319016))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 119311441666201) (lf 3383707)) (node (lf 46732801187861) (lf 1564735) (lf 69825498701903) (lf 3490145)) (node (lf 794653) (lf 118210990497927) (lf 136904835916005) (lf 116558433779736)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 129757943038128) (lf 16644472884))) (node (node (node (lf 79790579942186610048679940) (lf 2031851) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517749035156) (lf 6376104027) (lf 3244331)) (node (lf 99516339626117) (lf 1441187619047702576) (lf 1144036915530088654) (lf 3309933)) (node (lf 303139) (lf 7969930299079227113608) (lf 15638012073) (lf 116558702215196)) (node (lf 11879686309) (lf 6107603027) (lf 2040040) (lf 13422362691))) (node (node (lf 7379454317793297612932) (lf 9224227824150620029082) (lf 53332555767837) (lf 3408201)) (node (lf 118207768879239) (lf 1613893) (lf 59930430971973) (lf 3391869)) (node (lf 125906229502117) (lf 1925339) (lf 15906676941) (lf 15033172003)) (node (lf 16040468655) (lf 1531270608053633044) (lf 68726792364093) (lf 16913031292))))) (node (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 990910679573217428) (lf 139105067049149)) (node (lf 112710479093893) (lf 35738221977629) (lf 68725718556701) (lf 3162443)) (node (lf 1253401) (lf 55530236715013) (lf 130307766132901) (lf 3359103)) (node (lf 1368103) (lf 7315497029) (lf 139104127590573) (lf 16912449571))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 11879686289) (lf 972895731106496662) (lf 3187075)) (node (lf 14161191059) (lf 106115557073053) (lf 121510330736797) (lf 3408215)) (node (lf 4093878293) (lf 1630279) (lf 1071984270166999238) (lf 125353990062096)) (node (lf 89464347790445215167578120) (lf 14027448519) (lf 16040960233) (lf 139649252048936))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 33538661834773) (lf 136903762026697) (lf 3522841)) (node (lf 99516071190675) (lf 8523358271) (lf 6376054863) (lf 3457381)) (node (lf 794641) (lf 8486430125394151096454) (lf 15638257833) (lf 10201423896)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 811059) (lf 109964048269376))) (node (node (lf 110512261111943) (lf 12752142486) (lf 14832853147) (lf 3375413)) (node (lf 7822122132367603810436) (lf 12953567408) (lf 1013431976714764496) (lf 3342703)) (node (lf 29140078370853) (lf 647245) (lf 876643) (lf 15771861020)) (node (lf 15906218149) (lf 14698586323) (lf 8523849851) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 15772221512) (lf 1597587) (lf 1597587)) (lf 35737416572945) (lf 1761367) (lf 1139548160517701820)) (node (lf 5301985295) (lf 33538661785629) (lf 139103322218715) (lf 3293515)) (node (lf 119307280507017) (lf 125907840344261) (lf 1062975421309026468) (lf 3473791)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 69826438291503) (lf 11274838056))) (node (node (node (lf 4764803079) (lf 15772336214) (lf 4764803079) (lf 4764803079)) (lf 7084346957107568115856) (lf 119311441764553) (lf 3293443)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 8265136760400524181660) (lf 3539287)) (node (lf 8117414155484147122316) (lf 47833655336967) (lf 1071983720075411622) (lf 10200834072)) (node (lf 92919941079177) (lf 16040714439) (lf 15906709681) (lf 109963242962996))) (node (node (node (lf 40134925950983) (lf 139653278580836) (lf 40134925950983) (lf 40134925950983)) (lf 1387141674136125460) (lf 123709622395033) (lf 3375401)) (node (lf 117110136283283) (lf 12953575599) (lf 123710025162959) (lf 3408231)) (node (lf 6509797401) (lf 12101532530700077023300) (lf 15638241481) (lf 139648178307096)) (node (lf 1532079) (lf 123709085556881) (lf 2056403) (lf 125357211287616))) (node (node (lf 110511187370117) (lf 4094124083) (lf 53332555817045) (lf 3506485)) (node (lf 5838675991) (lf 581699) (lf 123709958062288) (lf 3424627)) (node (lf 55528088969221) (lf 1679555) (lf 2056427) (lf 11274616867)) (node (lf 1433647) (lf 14698569875) (lf 16980599003) (lf 15302418532)))) (node (node (node (node (lf 2483200005) (lf 117661971955796) (lf 2483200005) (lf 2483200005)) (lf 106114751783057) (lf 1540282755446358038) (lf 1720444884831944766)) (node (lf 792713258540826760) (lf 106115557187741) (lf 139103053766813) (lf 3342673)) (node (lf 118757524684948) (lf 125908377247941) (lf 61029808136231) (lf 85771570872336)) (node (lf 15503532199) (lf 15906611405) (lf 17114718439) (lf 117659019165736))) (node (node (node (lf 9597689991) (lf 125359358771296) (lf 9597689991) (lf 9597689991)) (lf 3959840787) (lf 136904298930391) (lf 3449251)) (node (lf 46731190542357) (lf 9298023808194401697964) (lf 53332690001999) (lf 3318163)) (node (lf 237593) (lf 118211393167559) (lf 57731273269289) (lf 10201096216)) (node (lf 128104984289445) (lf 1712209) (lf 1071986469257216176) (lf 125356405981236))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 103915996881045) (lf 8265118743802991411352) (lf 3522857)) (node (lf 99516071190661) (lf 17114325167) (lf 140202699579599) (lf 3539303)) (node (lf 4362280977) (lf 119311039013061) (lf 128108474212521) (lf 105563585773596)) (node (lf 7315267629) (lf 15101206673) (lf 1728691) (lf 16644571200))) (node (node (lf 110512261243017) (lf 12685107355) (lf 68725718605853) (lf 3522881)) (node (lf 10268893331) (lf 1630403) (lf 15504023779) (lf 3187075)) (node (lf 99517145063557) (lf 1794255) (lf 13429720636300764741676) (lf 13422362659)) (node (lf 91277957943850287122137102) (lf 1531274456545771588) (lf 16846119099) (lf 2031683)))) (node (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 97318390276241) (lf 122610110881943) (lf 140204511576254)) (node (lf 936845489248239752) (lf 139100906021021) (lf 139103322218701) (lf 3473749)) (node (lf 120407060603027) (lf 7822338331541218279556) (lf 13208364209916567142438) (lf 13087408144)) (node (lf 1035923583082487942) (lf 7449747535) (lf 17114718383) (lf 11275165736))) (node (node (node (lf 10134610055) (lf 16644833376) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 136903762043033) (lf 3178761)) (node (lf 46732801122309) (lf 4362592315) (lf 8523620447) (lf 3514795)) (node (lf 204817) (lf 127007083520135) (lf 128108608659657) (lf 117657945423896)) (node (lf 1044928033423917192) (lf 12396644407632502292496) (lf 1007715) (lf 138550545711156))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 846776247694688404) (lf 6376087635) (lf 3309867)) (node (lf 117108525670533) (lf 106115691421873) (lf 1843297) (lf 3342701)) (node (lf 319523) (lf 8560226109437932765320) (lf 136904835670185) (lf 117658213859356)) (node (lf 12685025453) (lf 5704933395) (lf 2040024) (lf 13423370312))) (node (node (lf 86321394720901) (lf 1548349) (lf 68725987057741) (lf 3424585)) (node (lf 14429659287) (lf 46734412161093) (lf 13134568226422340206660) (lf 3416479)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 15906676909) (lf 15301640227)) (node (lf 12819226791) (lf 12544200348022960848916) (lf 1711436586065690716) (lf 17046683715))))) (node (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 972894631594852500) (lf 139105000063196)) (node (lf 112711552966797) (lf 68723839311925) (lf 68725718491165) (lf 3195211)) (node (lf 1677910025) (lf 55531042086981) (lf 1062977070778040516) (lf 3383707)) (node (lf 56628003282983) (lf 7315628109) (lf 9298226494919463764140) (lf 17046683683))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 12953460905) (lf 999917878962077846) (lf 3195139)) (node (lf 10403111059) (lf 139101174472877) (lf 139103053717661) (lf 3424599)) (node (lf 846763051944411276) (lf 47834058006599) (lf 1071984270166999206) (lf 15771762704)) (node (lf 10920940888539839889416) (lf 14966989007) (lf 16040960177) (lf 105565196386356))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 119311307448473) (lf 3211559)) (node (lf 117108257235091) (lf 8523341871) (lf 8523604055) (lf 3506533)) (node (lf 794689) (lf 8486466157489704943750) (lf 136904835915977) (lf 15771828248)) (node (lf 1433773) (lf 123709085556937) (lf 679987) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 11946737814) (lf 16846151899) (lf 3391797)) (node (lf 7822230220957683957892) (lf 12953551024) (lf 1013431976714764496) (lf 3482023)) (node (lf 55528357437477) (lf 745551) (lf 1941739) (lf 16644276252)) (node (lf 12684992653) (lf 14295916691) (lf 8389615707) (lf 15033172035)))) (node (node (node (node (lf 106662426886276) (lf 16644636744) (lf 106662426886276) (lf 106662426886276)) (lf 11215908654132681342992) (lf 52232641470535) (lf 139104060407996)) (node (lf 113811198713999) (lf 68723570810925) (lf 123709890977949) (lf 3342667)) (node (lf 119307280490633) (lf 125908377215173) (lf 1062977070777794724) (lf 3506559)) (node (lf 11745435815) (lf 14832738501) (lf 61029808201775) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 16644751446) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 136903762043093) (lf 3326211)) (node (lf 1220629) (lf 139100905971869) (lf 9298167940976811278492) (lf 3490139)) (node (lf 990895282651824268) (lf 56629748359175) (lf 1908841) (lf 92369177608216)) (node (lf 128104984289447) (lf 16040845519) (lf 15906513073) (lf 116560312827956))) (node (node (node (lf 40133852209157) (lf 15435915366) (lf 40133852209157) (lf 40133852209157)) (lf 1387137825643986964) (lf 136904298930329) (lf 3408169)) (node (lf 86321931657349) (lf 17114341567) (lf 140202833862871) (lf 3424615)) (node (lf 4362313745) (lf 12101532526851584983048) (lf 15638241449) (lf 10469269532)) (node (lf 1925295) (lf 15101206729) (lf 2056371) (lf 126456722931776))) (node (node (lf 110512261111941) (lf 4228341787) (lf 68725987057755) (lf 3522869)) (node (lf 47830433718279) (lf 680003) (lf 123709823844560) (lf 3506547)) (node (lf 55528894341157) (lf 1794253) (lf 1941613) (lf 12080021539)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 16980598971) (lf 15435874371)))) (node (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 12953460911) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (lf 936828446616682632) (lf 139101174472891) (lf 123709890928845) (lf 3375445)) (node (lf 972861642219094152) (lf 125907840311429) (lf 13208364209916567371846) (lf 92368640737296)) (node (lf 11745419399) (lf 8707854109071898083468) (lf 16040911055) (lf 123156577386536))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 11289668610479358230546) (lf 123709622509721) (lf 3514795)) (node (lf 29138736029701) (lf 9298023808194401632412) (lf 69825498701911) (lf 3375457)) (node (lf 237585) (lf 127007486189767) (lf 57731139051561) (lf 13087473688)) (node (lf 128104447385737) (lf 53331750412361) (lf 130857723101360) (lf 126455917625396))) (node (node (node (lf 40134926016521) (lf 139653412798566) (lf 40134926016521) (lf 40134926016521)) (lf 103366241173668) (lf 9150593986187843141784) (lf 3162411)) (node (lf 117108257235077) (lf 1144019871287689390) (lf 1008928926708973774) (lf 3178861)) (node (lf 6509764625) (lf 119311039013001) (lf 16712016073) (lf 13087506460)) (node (lf 7315234853) (lf 8265082710607389065360) (lf 137454121795762) (lf 138551351017536))) (node (node (lf 6198790635083801870468) (lf 16845873339) (lf 53332555767885) (lf 3547567)) (node (lf 118207768879251) (lf 1728707) (lf 1053968771944571074) (lf 3219847)) (node (lf 125906229469349) (lf 1925327) (lf 13429788191944845393964) (lf 14227767331)) (node (lf 11879702695) (lf 12544200348022960848916) (lf 2072701) (lf 2031811)))) (node (node (node (node (lf 11074117765) (lf 15772319828) (lf 11074117765) (lf 11074117765)) (lf 11879686313) (lf 122609976533143) (lf 140203706269886)) (node (lf 1543675923) (lf 106115557138605) (lf 123709890863261) (lf 3490133)) (node (lf 120409073885339) (lf 8412634141899923931268) (lf 131407277777063) (lf 109960827043856)) (node (lf 1384489) (lf 7449731143) (lf 16040714415) (lf 15771959336))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 1532083) (lf 123709622493385) (lf 3178773)) (node (lf 83417800140907063963435012) (lf 69823350956091) (lf 69825364451415) (lf 3375461)) (node (lf 532505) (lf 127008023109831) (lf 128108608659625) (lf 123155503644696)) (node (lf 1044931881915957384) (lf 14027448521) (lf 1007699) (lf 139650057355316))) (node (node (node (lf 92918464454791) (lf 17047576702) (lf 92918464454791) (lf 92918464454791)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 3440943)) (node (lf 117110136348821) (lf 106115624304816) (lf 1585320401457348688) (lf 3211631)) (node (lf 417827) (lf 8560262138234951729288) (lf 9150634525732254580904) (lf 123155772080156)) (node (lf 15906250925) (lf 6107619411) (lf 16712007896) (lf 14227767363))) (node (node (lf 95118293082253) (lf 35738222026805) (lf 68725987057693) (lf 3457353)) (node (lf 14429642899) (lf 55530505183301) (lf 13134568226422340206628) (lf 3441021)) (node (lf 810742502202318980) (lf 6241787981) (lf 16980484301) (lf 15435874339)) (node (lf 11745419407) (lf 1531274456545656852) (lf 1711436586065690684) (lf 17047249022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a432c32b0825 0x1d9a433c331096a 0x8e41324869894e 0x36c0ba825e90d7) (w 0x21be2f2861490db 0x49a438c3d90829 0x742439c1e103c6 0x1852165c2cb05a2)) (q (w 0x1bf436048758b7e 0x2261c980888d83 0x19e41c9c7070d45 0x21e637e86fa90ef) (w 0xc7a43dc5d30a4d 0x100c2028579004a 0x21f61f285ed0c0e 0x4a409782750241))) (q (q (w 0x22061c9864090ff 0x181a441c5c70829 0xf641fc48858bd6 0x1c163838704910f) (w 0x180430a88898df2 0x101a445c5e5098e 0x145a446c0e10622 0x1144400488f89e6)) (q (w 0x111c41048918892 0x1cea449c891101e 0x224c3a48739088a 0x11442278804912b) (w 0x20f4226880e912f 0x112c39f4897912e 0x226644b87490e72 0x101244dc5eb0c15)))) (q (q (q (w 0x1c1c34b489d81b2 0x104c1fb889f8d46 0x1bdc34343f787b2 0x228e151889a9143) (w 0x1722452c89f07f5 0x1aa231dc63b0dd2 0x1782374c6d10dce 0x170c28048a78aba)) (q (w 0x22ae37e86989153 0x1aea456c5550a0d 0x1bcc34d46bb8d7a 0x22c62df8612915f) (w 0x1822459c30b0805 0x155c2f048b58bd6 0x22e60b881d0916f 0x1eea45dc21b03a1))) (q (q (w 0x102a45ec7ad08a2 0x89c17348bf8616 0x230e1e784ee9183 0x183a462c0870255) (w 0x1ad434648c78af2 0x23260e283690cba 0x97a465c19304cd 0xaec13248cd82e2)) (q (w 0x23461678264919f 0x1402469c19304d1 0xabc30548d58b8a 0x23662f781d091af) (w 0x96246dc4a70809 0x76c0e848dd8472 0x238637e866691bf 0x183a3fbc7f7001d))))) (q (q (q (q (w 0x239625488e38afe 0x239e34f86bd0cd9 0x23ae1fd88e9849e 0x23b621d8451105d) (w 0x23b4407843d1005 0x1b14373869c91db 0x23c628083fb11df 0x9a2479c2af04b1)) (q (w 0xb4c0e848f5831e 0x9442e383fc91ef 0x23ee35e869e91f3 0x183a47ec2270381) (w 0x1c1c36548ff8ade 0x99a481c6bf1203 0x171c1fd49058baa 0x197632e81c4920f))) (q (q (w 0xdf2484c4a111ad 0x13bc1d58461071e 0x89c172490b89da 0x160410f85ba921b) (w 0x7040f285b2921f 0x8e447949118ab6 0x3e407a800e9227 0x156c11381be922b)) (q (w 0x1ffe3ff8914922f 0x1bfa48ac2a905cd 0x11fc30049198de6 0x22fe25288be9237) (w 0x17fa48ec0730231 0x1bf432748899112 0x33c08d46678cce 0x2486187850a923f)))) (q (q (q (w 0x177a2fac5f50bad 0x171c1264923888a 0x249e25c8412924b 0x16441b488a10dbd) (w 0x1a9e37986a69143 0x1bcc33e49298e16 0x24ae2f586188cfb 0x18a2496c0570e25)) (q (w 0x432d892f8de2 0xa6c15681d09263 0x21ba49ac2591267 0x24bc3444937858a) (w 0x96a497c3690002 0x8e412d48b99172 0x24ee25b84129273 0x24f634c86fd0cf5))) (q (q (w 0x74249fc081012d 0x140214ec29d0562 0x18c4317494182d6 0x18c61c986f88c5f) (w 0x68a355c6bd0d55 0x8fc0e8494382d6 0x251e06d8912928b 0xfe249bc4b1126d)) (q (w 0x176a4a4c47b0176 0xed42dc45218a42 0x25362f286009297 0x253e0b585370a01) (w 0x1f124a8c2c905c1 0x141a4a9c7cd0602 0xf6420949558af6 0xe942c1837c92af)))))) (q (q (q (q (q (w 0x256617a85b90b66 0x256e2dc81df0b61 0x161a4aec42f0bb1 0x7424adc5b112b6) (w 0x1af4340495f8be6 0x191631c86448d03 0x1d4a4b0c30107e9 0x22bc37f4963816a)) (q (w 0x18042df83f8915f 0x18d431b86ff0d3e 0x231bc6690cda 0xfe2314c62b0c52) (w 0x1bfc2e386350d36 0x18ae31b8601049a 0x16c231ac22b05cd 0x14dc1a7466987ae))) (q (q (w 0x17d61f485f48d37 0x1ed234dc0590d35 0x18aa37fc7ad0602 0x9924b2c0b9050e) (w 0x95a4b3c199128a 0x9e42eb49698472 0x195631c865492d7 0x19ba4b6c19103a1)) (q (w 0x24c40e246398c72 0x18de31b824c8cdf 0xa1c05c89318b82 0x196c0e2496592ca) (w 0x25be02c834e8cb7 0x742344c68906d1 0xa640e849718526 0x1f4c3aa82998556)))) (q (q (q (w 0x173c13b88b892e7 0x16fc30048b98ada 0x18cc34c86fb07ea 0x1bee2bc85088c67) (w 0x9624bac6c10c9d 0x78412c49778046 0x25ee05c824e92f3 0x258a33fc6e70cfd)) (q (w 0x24f41fd49638172 0x25fe2c2850892fb 0x26060ac814d0ea9 0x190a4c1c5c10c29) (w 0x188c00049859156 0x1b9c32846238c4a 0x194631c897a8c4b 0x25ea4afc56d12bd))) (q (q (w 0x186a4c3c15b02be 0xf6449d49898bd6 0x24d611c89349317 0x69a4c6c3190a15) (w 0x2624c7c16b0a6e 0xc64205499180fe 0x1e5425b87a49327 0x265e22485de932b)) (q (w 0x140a4ccc7070cf1 0x177a4cdc6bd0d8e 0x1c1c326499d88a2 0xa4405d8636933f) (w 0x26861f184228c6f 0x104a4d1c3b909bd 0x7fc04a49a58d4e 0x9d613a82b4934f))))) (q (q (q (q (w 0x25c24d4c0750235 0x78415b4971853e 0x26b605583ee9357 0x68a4d7c2fb0815) (w 0xf8c20341a38caa 0x18de24286369363 0x1852383c7070d7d 0x13fa4d9c4c7058a)) (q (w 0x18024dac24f0b8a 0x2ec2428887115e 0x7fc04849b78522 0x26ee02c81a89373) (w 0x36c4dec1db0301 0xa8412c825705ce 0x26b42eb49bf81ca 0x15b41bd856b0fe6))) (q (q (w 0xcac26384188fe7 0x105c2e18516935b 0x270e2a585da9383 0x95a4e2c4350bb9) (w 0x77c30485cf03b6 0x272610b82e4938f 0xfe24e5c22b05c9 0x11042ee49cd890a)) (q (w 0x27462a085da939f 0x274e0e381c905ad 0x275600280030205 0x1b0a49ec93d06a5) (w 0x19540d246c39232 0x25de4bb89689233 0x132421049d78472 0xfac21249d987d2)))) (q (q (q (w 0x127c46249db81fe 0x27762638862918b 0x277e438889f07f1 0x1c7e02c80530e3d) (w 0xa5614a82a503a1 0xfea4f0c22303a1 0x15442ef49e392a6 0x105a4f3c44b13cb)) (q (w 0x60412b49e98dd2 0x1b324f5c1c90476 0x11c13349ed8dfa 0x163446449ef808a) (w 0x170c28d48c98b16 0x27ce1e7836293e3 0x17824fac44b116d 0x21dc1a749f78a82))) (q (q (w 0x27ee01c811893f3 0xcac443889f082d 0x6c12d49fd87b2 0x23e24ffc0d50236) (w 0x23e605d8291090a 0xb9417382cd0529 0x74414a89509403 0x25465008223042e)) (q (w 0x13ba501c21712e1 0x22bc30143c7878e 0x2032502c3fd115f 0x1b9c3684a078aae) (w 0x1a664f686988da3 0x13b24f6c3c109d9 0x13a2504c3c1099a 0x1b2a505c4c9091e))))))) (q (q (q (q (q (q (w 0x155c400499f933e 0x7dc07c819c941b 0x247a507c26304ca 0xc942964a1180da) (w 0x186c28f82629427 0x266c34f451f859e 0x1a7433588f89337 0x614074826691f3)) (q (w 0x285e37386c4942b 0x286608c80190229 0x96c12c82711355 0x286e22789f69357) (w 0x96250ec1f705c9 0x2bc3058a1f8b9e 0x28861fa83fb08d6 0xb9c16482cd13c1))) (q (q (w 0x19b412849e185c2 0x1a7c4a786bd0b8a 0x2ec37383f50d8a 0x5ac18088f9090a) (w 0x1b160cc82628d3f 0x98a511c2c903a1 0x15e43044a25859e 0x28a621b8118944f)) (q (w 0x1404351c7070d45 0x13cc1958301082e 0x237e0fc88de8e0f 0xb9c12c825f0476) (w 0x28b606c84069457 0x28be29685cb0c35 0x1862518c5d304ad 0x7ec30d4a338b2a)))) (q (q (q (w 0x251ac2cb05ca 0x15c1a9462f8c5e 0xb3450e8262946f 0xb941668970943b) (w 0xcac28e4a3985ce 0x28f613882d69477 0x23da51fc2c51115 0x5f412d48f785aa)) (q (w 0x290e2c4861a9483 0x186c522c20104c5 0x99a523c5eb05aa 0x292611c886b03fa) (w 0x13cc28c4a4b83a2 0x21ac5248a3c8a33 0x25e64bc825a947b 0x28fa4bec97d069d))) (q (q (w 0x19d2145c28b090a 0x7dc13446758cee 0x293647b886a8cef 0x293e19584f30a35) (w 0x131c4d989290829 0x962528c5e51253 0x21aa51ec239147a 0x291c4994a53859e)) (q (w 0x257c30d4a558472 0xe401f809494af 0x296e05285d694b3 0x1b2e3658999069d) (w 0x98a4ccca4f0602 0x1bcc3674a5d8086 0x74416689c88d9f 0x257a4e4c2a7052e))))) (q (q (q (q (w 0xa5c0e84a5f83f6 0x2ec4e64a61854e 0x71c0e682b894c7 0x29840fd89888573) (w 0x299e2e7861a94cb 0xb92534c4f50a49 0x277a33bc2cd0cee 0xcac42949df87b2)) (q (w 0x29b600e840694d7 0x269638584c71349 0xfd2444c88910dd 0x17944d9499b9336) (w 0x18742ce895e94df 0x280c4f04a718c3e 0x172c2864a039472 0x159c3044a398c0e))) (q (q (w 0xb8412c8a2b0b9e 0xc044254a2b8546 0x131c4374a739022 0x7c0f1818094eb) (w 0x226010808883c7 0x168a4dcc03f1371 0xbd41a345a38ad2 0xd1617a8344868f)) (q (w 0xd0a27bc2f909ed 0xbcc18d434385ea 0xfbe17b83ee8637 0xc72191c2f30645) (w 0xbcc18f431d85e6 0xc861798320863f 0x15da2c3c5670b0d 0x15842ba45778ac2)))) (q (q (q (w 0x62e0ae818a8aeb 0x8da0c6c15d0319 0x158c2c9423782be 0x16462b185908b27) (w 0x26b2527c531149d 0xab44e349ad81da 0x244610f8910938f 0x2562485c2f31215)) (q (w 0xde443e49598396 0x23262b188c890fb 0x2316c62d0001 0x195c0e240018c4e) (w 0x71632c81c48c4f 0x8da0fac65f03e9 0x1a141b442378cc6 0x196634383688caf))) (q (q (w 0xda232fc68b06d1 0x1a3c1b446638d1a 0xe8e34883a286d3 0x172222fc6af08bd) (w 0x1bb42e446858dd6 0x172637785c88d0f 0xe8a342c6fd0d09 0x1bcc34343a38dce)) (q (w 0x117e35e845e8d0f 0x195a313c6f50c4d 0x1bdc00046578dea 0x71637b81c48003) (w 0x192232cc6f70cb1 0x1b8c32f46498de2 0x1a2e35a86928cbf 0x198a316c6b50c59)))))) (q (q (q (q (q (w 0xdcc00746638d6a 0xbde17b800e86e7 0x3a179c2f3001d 0xba4007468d8ee6) (w 0xbd617a800e85d3 0x3a17cc2f9001d 0xde4007436d86da 0x1a3e3c7800e86f3)) (q (w 0x3a348c7ed001d 0x1f8400746938fba 0x1ad63e1800e8d5f 0x3a35ec7fb001d) (w 0x1fc400746e38fca 0x1bae39b800e8dcf 0x3a376c7e9001d 0x1c7400746ef8f56))) (q (q (w 0x3e3ab800e8de3 0xdf2006c00d06f9 0x2c1be4007800e 0xdf64b382688017) (w 0x2992379c36f10f9 0xa4434f46f585ba 0x1bde29887068d3f 0x1ad237ec16b1369)) (q (w 0x140a383c0f901ea 0x2354125471d82d6 0x8c4337473782d6 0x9340b487578466) (w 0xc3c1b1477384a6 0x1eae1e7878f8a9a 0x1cde47086c10e6d 0x1c005800d0fed)))) (q (q (q (w 0x3d417947c390b6 0x3d43fb47dd81f2 0x65429447e181f2 0x15ec1e585b08fcb) (w 0x132c268800a8fd3 0x25e415b82588fdb 0x96a15bc5cf0be6 0x9923f8c177047a)) (q (w 0x156c1b047fb91ee 0xc04409487d879e 0x5d412d48d5909a 0xf0427249678472) (w 0x98c16988de936b 0x151443d81bf037a 0x297a532c1950b2a 0xb441724a5f83ba))) (q (q (w 0x288a37aca610dea 0xb9c17082150442 0x29de16682e49447 0x288e5118a61042a) (w 0xb8253cc2fb0811 0x296413346f58dea 0x8ec011825694b3 0x7e40e889eb93d6)) (q (w 0x28ac17382e1138e 0x97c0f1812e938f 0xf741ed892e94f7 0x29f605a83fe925f) (w 0x170c12f81630a01 0x1b041ff83f5015e 0x241c1264a7f9156 0x2362483c8e11156))))) (q (q (q (q (w 0x77e307860b03be 0x1772315c9310c55 0x62433748d9885e 0x17ac30e466f830e) (w 0x271e15189c69263 0x96401181e50301 0x183c30585cf04ae 0x8ec4f582589503)) (q (w 0x88410a81d093d7 0x162425886188443 0x216c11087289507 0x2a1e23588fe950b) (w 0x1ad2544c4a31165 0x2a2e003800b001a 0x2a3602c830106a5 0x1a603e80690139))) (q (q (w 0x1df2547c07f0129 0x2a460ad816109fe 0x2a4e17782eb07e9 0x158432b86d70aed) (w 0x15962b284fe952b 0x2a5e2b482011265 0x2a660ae815b034d 0x1da2018c0310a35)) (q (w 0xc254dc2a30542 0x13cc27e4031805e 0x2a7e02c81a6953b 0x140a550c2a312d1) (w 0x182a1c1c383070e 0x182a551c25d0b9e 0xe1c27e4aa594aa 0x2a9e2798030870f)))) (q (q (q (w 0xd42554c56f0c0d 0x15842b24aab80b2 0x3400586908acb 0x16543104aad800e) (w 0x2ac62ca852a955f 0x60409680050241 0x1f4c545412d83c6 0x101c1c784ae9517)) (q (w 0x2ad62cd892a9567 0xab455bc5811169 0x2aee4f581d09573 0x15d255ec00d05e9) (w 0x1972331c6630db6 0x149a55fc2090416 0x2372560c5990332 0x1b8a561c2a101be))) (q (q (w 0x20b400680070016 0xcec0808424958b 0x2aee4998aba958f 0x295a564c2cb14e1) (w 0x295e11182170596 0x2b2e1df83c90f85 0x1014203838f063d 0x17f2566c005019a)) (q (w 0x25a227dc3f509f6 0x17f64a382af0302 0x2b3e4b489d70301 0x58454c89750a01) (w 0x10bc2024a9982b6 0x6741334ad187c6 0x88c10b81d095a7 0x2b5e55c82ca95ab)))))))) (q (q (q (q (q (q (q (w 0x18ce53f827d0c65 0xcee19a833b1579 0x29fe12e81e3024d 0x13da55ec2190131) (w 0x33420344f78ad6 0x2b6e21c88b695b3 0x184a56ec3eb05ed 0x166c4ad4adf8bca)) (q (w 0x2b862ce861a92b7 0x2b8e55c8a55159d 0x2b9606f829904b1 0x248a573c5570bb5) (w 0x155c22a49238aae 0xbfc2b884fc95d3 0x2bae2c9851685ff 0x2bb61ce839b0a2d))) (q (q (w 0x98a577c6df0b25 0x14842934af1831e 0x107c1a145218a4a 0x48220fc0450756) (w 0x10f42ee4af3814e 0x614074826895eb 0x2be61d5834695ef 0x102a57dc44f0bb9)) (q (w 0x15e43034afd8932 0x2c0616786f495ff 0x28124e4c9c913c1 0xff2502c5bd0b86) (w 0x16fc36383fd91f6 0x2816502860309fa 0x295a581c3a50685 0x3f42114b058b2a)))) (q (q (q (w 0x2c262c0860e960f 0x1092585c0670235 0xa52586c0fd120a 0xbda51ac2a5146a) (w 0xeac1a24b0f80c6 0x1782589c4231623 0xdc08d4b158a96 0x2a0c28b4b17822a)) (q (w 0x602541c32b10ca 0x2c6e12d8b1992f2 0x14224f8c9f110c9 0x21c258ec57d02f6) (w 0xc044cd4b1f8726 0x2c862d286189337 0x2c8e432889f12c1 0x1402592c4f50a11))) (q (q (w 0x2912593c69d142e 0xf8c2124a458406 0x8e452e886a9653 0x2a962f58aa494bb) (w 0x16da595c901149d 0x1e52596c56f076a 0xc0453e4b2f91b2 0x2cc6195841894fb)) (q (w 0x6642d08a671449 0x2cce021819c94cf 0x98c05080430d1d 0x14ec2ed468f84ca) (w 0x75e0eb8a94966b 0x100a59bc6e90a35 0x29144af4b3987c6 0x291647b861f0c3a))))) (q (q (q (q (w 0x14c459dc30111e1 0xc3c2014b3d89e6 0x24044e04b3f887e 0x79452549c18726) (w 0x25a4305860f0bde 0x2d0616488de9497 0x25a25a1c1f70339 0x19e41a84b419682)) (q (w 0x2d1e24c860e968b 0xffa5a4c1011651 0xf3c2764b4b8602 0x116c22e83f8969b) (w 0x2d3e27a85d688bb 0x2d4620180250809 0x2a4a48fc06b123d 0x114445b4b5388f2))) (q (q (w 0x2d5e473824c96ab 0x139244ec4431139 0x13aa5acc3cf0866 0x21443f4b5b87aa) (w 0x166c268861e810b 0x2d7e05d824c96bb 0x183a5b0c1e502fd 0x89c48a4b638552)) (q (w 0x2d9e03a811696cb 0x18325b4c30f080d 0xa9c304460d894e 0x1b225b5c5850bd6) (w 0xf0c27641a38346 0x2dbe31c86c896db 0x2dc621183ab0849 0x2dce31d86650499)))) (q (q (q (w 0x1782559cab30809 0x1a0434d4b75889e 0x11421146d38da6 0x10d42ec4b778842) (w 0x2dee1e584ee96f3 0x229a5bec52f0bb5 0x10b45444b7f88a2 0x34c46d4a8987c6)) (q (w 0xd8a46dc3e30862 0xc3c2054b81877e 0x133c2724b8381b2 0x2e1e1f38404970b) (w 0xfea5c4c3e716d1 0x15642f04b8b96ae 0x2e3e143824a971b 0x231a4c2c9850211))) (q (q (w 0xefc2dc4b91855e 0x2e560cf855e9727 0x2ce25c1c4471705 0xfa42114b39861e) (w 0x2e662e88506972f 0x141a5cdc24104cd 0x2d862e8850b16c2 0x6f2493c393124d)) (q (w 0x31c5c44b9d832a 0x2e7e2be850e9713 0x2e8625883b509d5 0x2bfa5d1c4c70825) (w 0x270c3fa4ba58bd6 0x2ea622485dc974f 0x2aa627e846b1551 0x2d4c3fc85eb1526)))))) (q (q (q (q (q (w 0xbc41758ba90fbe 0x1a125d5c6bf0d2e 0x1ea42f18bad848e 0x15bc0b189390c0e) (w 0x140423580af0ff2 0x2a4c1fd8b5309fa 0xbac1778ba90fbe 0x1ff449d86a505e2)) (q (w 0xbb434b86bf1756 0xbbc176892705de 0x1f6c5bf878c85df 0xbbe17785310a66) (w 0x1fd417789d10fdd 0x9a2177cba70fd6 0x2bd43fa42f1859e 0x1f9a177c2ef0fc6))) (q (q (w 0xbbe3fa82ef15f6 0x99a3d4c4990805 0x36412d47e3832a 0xe401d8b0c8fd7) (w 0x1ff622889e48fdf 0x249e0bb80c504b5 0x279622680750231 0x2ad2549c4cf0c31)) (q (w 0x4740564ab589a2 0x24e208ec3ed015b 0xf044ad43ed82ee 0x34357495b86d6) (w 0x2c3640f800b000e 0x109c211834115b9 0x127c0408128884f 0x5dc11d825695bb)))) (q (q (q (w 0x22ee10888ba96a7 0xa742cc82130b65 0x84c0df4ba78c1e 0x100419141918322) (w 0x6841a74323804a 0x1e9a200ca4f0656 0x2d405c875511ae 0x2ebe013817e9757)) (q (w 0x1d525d8c50703c2 0x7c40c54bb3855e 0x1f920c5c5170a36 0x37c12d4bb589ea) (w 0x2f43174bb78472 0x343754bb98162 0x2eee3a380070016 0x7425dec8f71311))) (q (q (w 0x182c30381e904e2 0x8c00c81b8977f 0x1d5e3ab824c9783 0x246e2f282911235) (w 0x22ca5dac53f1769 0x173c50e48b3892e 0xb3c1708295146a 0x71c0e682b4943b)) (q (w 0x56c0af8b8e856b 0x1bde1ec86f6946b 0xcac52786e90831 0x964050868c971f) (w 0x63c4998bc393ae 0x1e044358a5d04c6 0x2f044b34bc58472 0x1dd45c7877e9783))))) (q (q (q (q (w 0x1524263877d178f 0x6fc3bc85530aba 0x3a40ae80370202 0x15742a48bc69793) (w 0x2f1e26385db02ba 0x2843f887790efa 0x2f045e4868d01fe 0x35452047f181d2)) (q (w 0x17f409c874e9783 0x1dc43c387f11386 0x29240fe81f905aa 0x27aa2fec1c7059a) (w 0x1df416c82d7178e 0x1a34080877901d2 0x275c11c82590142 0x18443c085fd1266))) (q (q (w 0x1dc45a082e685af 0x17f449982d70fe3 0x5c457142d78f02 0x17f4499825711ee) (w 0x296a5e3c2390f02 0x74434684f704f2 0x1e040b88193032a 0x27440ce4a5b8472)) (q (w 0x1e1c16b826714b6 0x9644eb8257178e 0x8e43c085fd1266 0x5044e7877a9797) (w 0x9644eb872d01ca 0x54c3bd4bcd8472 0x1dc43a78bcd15f6 0x76c5e5800905ce)))) (q (q (q (w 0xb5c1338a5b1576 0x9644eb82570f0e 0x8e43c085fd1266 0x12845254a5b978e) (w 0x34439681410ef6 0x2f1c3c382d714b6 0x1e042fe893304b2 0x1dea16bc9c30472)) (q (w 0x1144225872d0282 0x12f45c745fd8bba 0x2bec07e877b0ef2 0x1cb2525c0e902ba) (w 0x17f43ba8a4b0296 0x1dc40cc874f0efe 0x21ac51589351226 0x1e1c3be823904c6))) (q (q (w 0x2f143c089c315c6 0x52c3b845fd85ae 0x251c15189358e9e 0x42c346872d13ae) (w 0x29742ee85fd0142 0x1e1a16bc2d710d6 0x5c40da88f71792 0x6d60218a5d0f02)) (q (w 0x1df402c83011531 0x14bc2a4853b0eda 0xcac4f4851a8bfb 0x1dd41ec85fd0efe) (w 0x14bc22587790eee 0x176c2ee89c5139e 0x1dea2fec16102ba 0x17f607485fd02b2))))))) (q (q (q (q (q (q (w 0x1dc415081350e9d 0x8e40218bc30bfa 0x1dec4e789be8f0f 0x95c050817b0282) (w 0x25c40e889d704b2 0x1e1c13182cd0592 0x41411c8781033e 0x6fa3c3c5fd0ee2)) (q (w 0xdc02181b51682 0x95c050868d14ba 0x8e43c089d704b2 0x95e1668af0836b) (w 0x1e1c3b681b512e2 0x8e43c085fd0ee2 0x17f62ac85da836b 0x1e044b882991269))) (q (q (w 0x1fc2346c1b51492 0x6d4435868d027e 0x18cc35241b58f02 0x1dfc3be88650602) (w 0x11e429785411386 0x1de43ba84b907b2 0x2ea457a84510eee 0xb5c3c285db0bba)) (q (w 0x146a16bc1b50e5a 0x18ce0b0815d0656 0x1cb416b8afb0ef5 0x112451641b5836a) (w 0x1a3607e842485af 0x1dee0ad815d153d 0x1e0a3c3c1011195 0xc0428041b5836a)))) (q (q (q (w 0x24d60b0815b0fe3 0x6f24a3c0d512cd 0x4224dfc1750032 0x15bc27f49e981da) (w 0x292e1ea809a945b 0x462458c8b10829 0x15fc45a4a5b8fde 0x2aee2ca8988953f)) (q (w 0x184a5e1c3910639 0x24325e2c5e5096e 0x184088490d859e 0x2ea43c14bc781f2) (w 0x1e044a84bc98eee 0x56c12780b30e9e 0x57c0da876f11c2 0x6d451a876e8f03))) (q (q (w 0x28d43c08770946b 0x1dc65e4872d11c2 0x265a3c0c59b1725 0x27443bf4a358a82) (w 0x1b3449187750c66 0x18ce3bb87830ee2 0x18cc29785db0f05 0x293c48189348c67)) (q (w 0x15043ba877d0efe 0x14bc0ae85570a96 0x2e4e11f82628ee3 0x18cc3b8c7710bb5) (w 0x112c2ec46338f06 0x230e22688c29793 0x26a247fc27d11fd 0x1d422949a9889a))))) (q (q (q (q (w 0x25825e5c1150222 0x1dc43c148ef91de 0x2f36250860a8ee3 0x18345e7c5cd0811) (w 0x26ba306c74f094e 0x2ea43bb474f815e 0x267c52749af8ee2 0x15043ba877f0ef6)) (q (w 0x5744e1877d0aae 0x26bc39685db0a5e 0x15bc17d860c8ef7 0x140405780b304fa) (w 0x1b04127824b1522 0x293c36a86cd0c72 0x15243ba877d0efe 0x57c0ae855d0aa6))) (q (q (w 0x6d43b7816102b6 0x18cc3c287710eee 0x1db2306c5db0a5e 0x26bc396860d0ef6) (w 0x18ce1d384ee8c1b 0x13ba306c60d0f05 0xfe23b8c3cf087e 0x14dc49a477b91ce)) (q (w 0x24d657a872c8f0b 0x69c280834b0a35 0x19ac4808625142e 0x5840ad815d0cca) (w 0x6d44c3876e82bb 0x1e143648639126a 0x152c2ab877d0eea 0x1db430687790bb6)))) (q (q (q (w 0x2bc20341618bfa 0x57454c824f05f6 0x1df43ba877f00b2 0x152c2ab85410e5a) (w 0x10bc4ae8af50a5e 0x1db40b0877707c6 0x1dbc0ad815f0bfa 0x56e3068779036a)) (q (w 0xc720aec0fd0229 0x16744c4415f804e 0x56e0ad878282c3 0xc8a0dac2ef0e69) (w 0x10b459c42ef871e 0xd2e2238b888647 0x642216c43f0f55 0x124437941918a8a))) (q (q (w 0xade2f582b68c1b 0x2a32379c37712b5 0x15145d3472d8a6e 0x1db611e89268e6b) (w 0x299a3b7c3e71599 0x11dc1b4477585aa 0x13cc4a0477788da 0x1df62508b908ef3)) (q (w 0x37c1578a1f11ad 0x24b439c477f894e 0x2eb41fd47838e3e 0xc0449e83f48f0b) (w 0x239c12947ab87b2 0x11ac13e83f9124f 0x23ca496c6070c12 0x2d45d587550b9e)))))) (q (q (q (q (q (w 0x2bec3e548f3815e 0x25062508754926b 0x24d439980b511e6 0x125446b48f38f96) (w 0x17f454049358bda 0xffa4adc2af118e 0x25a40578163164e 0x1f344a984f31226)) (q (w 0x15042a585570f9e 0x1f1c2ed82af0a5e 0x256e4ad846b094e 0x15dc1de868b0db5) (w 0x140427e838102ce 0x19fc50b81490e5a 0x293a345ca7d0d3a 0x2bec39946db8d32))) (q (q (w 0xe6425684dd0d16 0x1d542fb836b06ea 0x15643c5852f12b6 0x15043e784f30f8a) (w 0x1f343e3855712a6 0x1402345c46b0a96 0x19fc50b89878802 0x258434b869d1202)) (q (w 0x1f2a4d7c4f307b2 0x1164545849d1302 0xe041cd8167152a 0x1cb434d850109fa) (w 0x29f434e867f142e 0x26bc3e48af50e66 0x17dc3e0846b0d16 0x1e2c297895b0eaa)))) (q (q (q (w 0x1f3c27987c50ab2 0x1f1c2ab89530a82 0x172222cc54b0f9a 0x188c0f68627046a) (w 0x183c36b85e31266 0x15bc2bb892f0c0e 0xe6c197816d02ce 0x1a6c28084fd0702)) (q (w 0x23ec33f8a170e5a 0x2bd43998a7d0d3a 0x1f443e989af0f92 0x56c27985f70f82) (w 0x1f642c58516846b 0x2a5430383290bd6 0x140427e81670ade 0x17dc3e08a170da2))) (q (q (w 0x27143e4432f89e6 0xcbc34e89e307b2 0x11ec24187cb11e6 0x254c22c823508e6) (w 0x14bc4ad87550f8e 0x15043e785590f16 0x155c3e2854b0f9a 0xcbe1c8860e846b)) (q (w 0x273c1c0c1410f95 0x8d45d48733046a 0xe462c4894a846b 0x1dda11ac2350bb5) (w 0x56c4b083fb1772 0xf8407584168737 0x81c59644598656 0x93c5b7850088e7))))) (q (q (q (q (w 0x120e06a8706849f 0x13cc2e4c32b0a2d 0x1a2e4238aac8c4f 0x183a36bc5eb0bad) (w 0x1a2a396c581055a 0x29c23bbc48d093a 0x24ac2ce81e9177e 0x181c2bf868b0996)) (q (w 0x211c55a87771136 0x64c0de47778bd6 0xc07348f380c2 0xcac20b40e78012) (w 0x188c31f80be925f 0x35458540bf82b6 0x36458c87ea9297 0x26060748b8e92b7))) (q (q (w 0x20ca50fc4430235 0x1d9a25ec4bd0972 0x51438a4a678276 0x343784a7d8276) (w 0x2a36393800b000e 0x1ea2319c63309d1 0x56c4644a918856 0x1dce0ad87729193)) (q (w 0x188a337c15b0cdd 0x56c000462382b6 0x18be0ad862e8003 0x18b2314c15b0c51) (w 0x56c32e462d82b6 0x196e0ad865a8cbb 0x2afa0e2c15b0389 0x56c3ab4a9582b6)))) (q (q (q (w 0x56e0ad8bb88eaf 0x16ea54cc46109ad 0x10c44174aad876a 0x112439e4abf8e92) (w 0x6fa55fcabf085e 0x60a566c0610326 0x10f439d49d393a6 0x33c3fb4b0b902a)) (q (w 0x1f841334b198186 0x6545ce887b00d6 0x136623084d8964f 0x1052596c62d0cb9) (w 0x2afc5854b3981e6 0x2e2643d82669617 0x13d40ca853f0a4d 0x13fc1c285768a7f))) (q (q (w 0xe160b584f30ef2 0x17bc133818f03a1 0x76c2da4b8f8b9e 0x13cc59d4b9183ca) (w 0x1c00586ec9677 0xda25d3c83b001a 0xc9c1a643698c5e 0xebc5dd4bab876e)) (q (w 0xe54564898908c2 0x2b5c15188b51146 0x2eea451cab90e8e 0xe3c1974ac989a2) (w 0x6fc00d81ba865f 0x2e4059875a871f 0x2ee621b84ee95af 0x17064db85c10c6d))))))))) (q (q (q (q (q (q (q (q (w 0x7ae0f581e9025d 0x268231bc96d0a55 0x734159496d81fa 0x27c05f41cd838e) (w 0x12d425986889343 0x1fec0c7894497a3 0x23dc310494584d2 0x2d7e1428b5e8c43)) (q (w 0x10525e9c2fd06d1 0x217c5eac4c701da 0x2f5e34b8393059e 0x14225ecc2270f3d) (w 0x159c1b8850702be 0x183c42e4bdb8ad6 0x2f762b3846b08f2 0x6aa5efc03b0685))) (q (q (w 0x274442d4be182d6 0x207c37b880c97c7 0x2f9e224845117cb 0x18225f4c0fd04cd) (w 0x216a5f5c5670ada 0x3ec52d4bed8bb6 0x464050811a94b7 0x2fc62ee885a97df)) (q (w 0xdc42b4822b0cd1 0x113c334c56706ee 0x2fce42d8bf108a2 0x1a2c5ee83bb0f55) (w 0x207c5d3882d00ae 0x113c21e8a070a96 0x2a343cf885b0892 0xddc1b8822b044e)))) (q (q (q (w 0x14bc5f882dd06f6 0x236440f468b97e6 0x1de44d68301158a 0x193c32686c10726) (w 0x1ee4503816b0356 0xb3c42f8acf0bb6 0xdec1bb83710396 0x2a343cf805309f2)) (q (w 0x2eec103822b044e 0xdc41bb837b0d16 0xb7442d8be310a2 0x14c2998bd880a7) (w 0x2f6a029cbe310a2 0xd541eb81cb8882 0x152c2d885e10a0e 0x216c02988470456))) (q (q (w 0x159c1bb83710ad2 0x72c33440538ad6 0x141c2d885e106aa 0x15ac2b385690a96) (w 0xd5605c81088397 0x4220e5c1cb10b5 0x72c42343d78c8a 0x19a60ce82628397)) (q (w 0x992345c16b04a5 0x13fa3d5c2631666 0x5045d341a38346 0x2b1457a89c51776) (w 0x216c1b8837706f6 0x297411c8668935b 0x19a62888053039e 0x2f9250fc0d7143d))))) (q (q (q (q (w 0x50441d89cf0896 0xdc407c8bbb02d6 0x2cce074837b06ee 0x3a45998be70205) (w 0x2462599c16b081a 0x293c54686d500ae 0xdc41038a070456 0x72c299837b06ee)) (q (w 0x6142ed89ad0f3e 0x9042ee8b3304d2 0x14c0e7885b0f56 0x1ee40b589ad0a22) (w 0x14e0e5879f0cd2 0x14a0e5c0d70235 0x15044284053844e 0x15ac2b4852100a6))) (q (q (w 0x14e42d805310a2 0x14862b3856d0c0d 0x19a62848baf0a0d 0x27ea48cc0cf0221) (w 0x31c08b49ad8086 0x8e44ad49fb81ee 0x2a361f18a9092b7 0x21fa548c23904c5)) (q (w 0x2a4a010c021004a 0x99a549c5690ada 0x21923f9c2390fe6 0x21d61c9870510ea) (w 0x19ba290c52110b9 0x2592599c2310466 0xc043bc4ba788f2 0x27c619589f0975f)))) (q (q (q (w 0x148623584790a41 0xdec1bb8af509ad 0x13742b4856d0c32 0x14c0ac87d297b3) (w 0x2f6c5ec874697b7 0x1a8c5d74bd990b6 0x1fcc1ec87b90826 0x20b419589cf103e)) (q (w 0x152c503884717b7 0x186425885590f3e 0x2f6441d8a9310b6 0x2f8c42885690ada) (w 0x2f6a549cbed0a5e 0x217c297840d098e 0x152c423879f1526 0x2f8c4288bed140e))) (q (q (w 0x14c0a387d29527 0x1d1a549ca931076 0x20b45ecc15915ea 0x2f6e02987d31526) (w 0x20ea5eec0fd04d1 0x20b45ed8be5938a 0x216c5f685591526 0x6740238b489527)) (q (w 0xe4c48089f0808f 0x2a4c0d78bec93e3 0x2ebc4ba8942835f 0x14bc2a58a07108e) (w 0x6145f18851040e 0x6bc3cf885b1526 0x2d2629a89ae92eb 0x25d642d89750bb5)))))) (q (q (q (q (q (w 0x27143a381591075 0xfbc02987d315ea 0x15ac2b682390bae 0x2442d89750f72) (w 0x2a4c0e781af033a 0x14e1f8837b17c6 0x1d1a023c42f008d 0x19544dd83ef9752)) (q (w 0x11c4168a4f0daa 0x14bc2a58a07108e 0x81c029881f17da 0x6bc3cf818510a2) (w 0x216c5f18a93039e 0x14e316864a808f 0xfbc40f41af8316 0xfbe05d80b3039f))) (q (q (w 0xdc45d4844f0959 0x5343b2437186f6 0x1b560b182528ad7 0xb941ec8bd7110d) (w 0x110421a881f105a 0xdc43a3856b1076 0x11ac02385dd07de 0x1d942b685670c0e)) (q (w 0x2fac15187b90552 0xfbe2a08bec86e3 0x2404541898b10bd 0xf644b086970726) (w 0x207c406832b0a42 0x2bd45d48451105a 0x13cc5f6852f0ada 0x5043a3456b8bba)))) (q (q (q (w 0x15ae1f788510ad6 0x1d9439b82a10f71 0xb9c242867b04fa 0x15643cf89af0d36) (w 0x1d1c5f6852f008e 0x273c40f8301089e 0x21741f788510656 0x20344e2882d06e2)) (q (w 0x15ac41d85dd0896 0x21942e185c886e3 0x2f1438586a70d9e 0x152c42343ef896e) (w 0x137a1b8cbed06e2 0x15643cf456b896e 0x135c30c469b97da 0xdec1bb85690ada))) (q (q (w 0x2aac0e7437789ba 0x1ae41c9867d1316 0x1a6c5f6852f0d6e 0x56429081ce86f7) (w 0x217c25b837b09be 0xed41b887d306ee 0x11c2b385690b6e 0x2144503882d0656)) (q (w 0x1ee20e7cbed0a82 0x6a45d781850fe6 0x1a0c33d86550d82 0x273c40f8301069a) (w 0xf543938057041a 0x20b419581cf1076 0x1a6c1b887d30a5e 0x211c2a08851140e))))) (q (q (q (q (w 0x16dc1da8bed0a96 0x11e02385670ad2 0x11c1b88bd90fa5 0x452023c04717ca) (w 0x5ac12541a981a6 0xdc618083fa839f 0x241a1bbc8c90c25 0x146a1bdc0b90602)) (q (w 0x82c0d545218cde 0x11c42d416782ce 0x159e1f08628808f 0x3ae07580ef0c5d) (w 0x19722b4c0450685 0x102a15fc2c3057e 0x3744c9401d803a 0xb0e03a887c81bb))) (q (q (w 0x24622b6c3d50b6d 0x58c0dc461380d6 0xc04454465d830a 0x1a6e05e86288d07) (w 0x3ac3178333082d 0xc1c1c383f481d7 0x197c3588488870f 0xd9e1b384888cbf)) (q (w 0x632358c2a31765 0x7be0d381ab03de 0x2a0235bc033034d 0xa8446e46b98546) (w 0x5ac14282528e4f 0x94c0ec85768e8f 0x8de316823683b3 0x1d962bc854d0b75)))) (q (q (q (w 0xda23cfc0d11225 0x1d323dcc303064e 0x1f4e398874b1146 0x7423f9c19b0a51) (w 0x11c13282c9059a 0x207e11c8266901b 0x94a323c64703dd 0x1bf2416c1650506)) (q (w 0x27220ecc16b03b2 0x28ac398483b808e 0x21460238bbc908f 0x1a2242dc04711ed) (w 0x1d6242ec48108e2 0x143a42fc8050942 0x1f2a43ec5790a9a 0xb0432d48a39282))) (q (q (w 0xd941b342bd857a 0x76636e81d886cb 0x231c13e86d51471 0xcb43dc43678af2) (w 0x11345a6465b85fa 0x12f625e88408dab 0x1ada3dcc4a11185 0x1ade0798417005a)) (q (w 0x94a454c0f3082d 0x186a146c165051a 0x116c24448c98b2a 0xb3c30e43838706) (w 0xcb4026834e88b7 0x22a619688a88913 0x23de07a80f90d79 0x141a48cc5cb0a0d))))))) (q (q (q (q (q (q (w 0xb2a4a0c4f50a72 0x11c0e842cb808e 0x242e023890a83a3 0xa721bec04706f9) (w 0x11c14c429d808e 0x25c602389708533 0x280214ac0470529 0x11c5014975808e)) (q (w 0x237e02388de9327 0x29824ddc04713c1 0x11c49949c9808e 0x27860238a549267) (w 0x1fea500c0471499 0x11c53247fb808e 0x1e02380069407 0x77a4e3c047138d))) (q (q (w 0x11c11041df808e 0x2e023800a8443 0x1fb2006c0470019 0x11c52b47ed808e) (w 0x29360238ae4940f 0x2b5237ac0470de9 0x11c5714a55808e 0x29860238aa494af)) (q (w 0x2c02532c0471609 0x11c4a84a83808e 0xcee023833a92a3 0x288a522c0471489) (w 0x11c5a04a23808e 0x28760238a1c9527 0x22ea552c047177d 0x11c39a48bb808e)))) (q (q (q (w 0x188602386208e6b 0x251231bc0470c6d 0x11c5c74945808e 0x1bbe00386ee808f) (w 0x26860da80f31341 0x24ba558c5451561 0xb3c172489f913e 0x1d42ad89f295ab)) (q (w 0x27cc17784e495c7 0x25c2572c55b079e 0x2c3774b01831e 0x86c16546ef801a) (w 0x2e7a582c2e105ce 0x29c25a0c54f02e6 0x22ec1724b4d90b6 0x2c1415382970596))) (q (q (w 0x272445d8a76960b 0x13fa14bc8c1052e 0xc40c548bb89e6 0xa603e80288063) (w 0x2d9a016c02d082d 0x1134161418b889a 0x105e2ce89328587 0x140253bc44d15c5)) (q (w 0x11345724ae389e6 0x1cac05d873095cb 0x216c5784b6792c6 0x25ce11c82ab12e6) (w 0x216c0b8821f0371 0x23325c7c03704c6 0x233616a885b0532 0x1eca5cfc1430e25))))) (q (q (q (q (w 0xc941614bb38972 0xb5414e889a977b 0x234a5dfc5eb0c3a 0x87c0e848d381f2) (w 0x5dc4b44bc58426 0x2f660b8880c97af 0x2b940c54bdb84be 0x173c4844ae580ea)) (q (w 0x1f4e3e987329213 0x24c44c483af09ad 0x251642d894489af 0x183a5f1c5811109) (w 0x16040e08be583c2 0x1cca5f3c55b043e 0x2fae0748a5301da 0x2fae5f580ed0e61))) (q (q (w 0x1baa5f6c0ed0e95 0x2fc639580c901b6 0x29da5f9c2391195 0x156c2dc4bf585f6) (w 0x5bc1254bf7879e 0xdc0dc416f8506 0x2fe61bf83bc8507 0x2fee25081eb1109)) (q (w 0x15142ca821f0b65 0x2ffe16481d097fb 0x1f8c2e985450fc9 0x230433b89c88fcb) (w 0x300e11c87e29803 0x1d2a5decbbd0825 0x962423c733108e 0xb345ff49099212)))) (q (q (q (w 0x2f4e1818bd297ff 0x301642a89130ec5 0x301e49981f90371 0x1b0445584f3070d) (w 0x24261578908870f 0x2172604c3c109d5 0xfd405880bd0c52 0x27e42094c0b87f6)) (q (w 0x15e448c49f98656 0x6ea48ccaff0a9e 0x2efa0c1c38f0306 0x84414a4c0d8942) (w 0x2512607c8c112ea 0xa444574bfb97f6 0x293a457ca63090a 0x2f22608c92f0dd2))) (q (q (w 0x19ec1a74c138aba 0x1d9c05a8748982b 0x30662fe87ba982f 0x98c0c7829911b9) (w 0x306e11c8863119a 0x204c37b89d110ad 0x98c07482d5109a 0x58c14c818f1492)) (q (w 0x306c49c82591826 0x14a260ec23907da 0x113c08a4c1f93de 0x308e60e8c189843) (w 0x63c13182d50979 0x12f611c82590532 0x2eca612c55d0bb5 0x12f62068c23097a)))))) (q (q (q (q (q (w 0x1ffc3b580b50e99 0x2914611c0af147a 0x8e449c897902ea 0x309e25882d9015e) (w 0x2ecc5b38afb0f75 0x2bc26384bd184e 0x1b045718852897b 0x1c246018309002a)) (q (w 0x26cc07480ed1342 0xfb442483d914a2 0x244c43085e50246 0x251c3f049a1815e) (w 0x27e40248110928f 0x214c0c5880f0602 0x21241ec89471806 0x251c5e58bb387da))) (q (q (w 0x10341f889a1182e 0x294225ec0af097a 0x17f425e49a187b2 0x309e0748a50897b) (w 0x210225ec4bd1831 0x1ffc60e874d02b2 0x63c524826305aa 0x24e412c81750532)) (q (w 0x25e44a247ff8472 0x30a63f08a00983b 0x13dc2eb80ab05ed 0x297413181951857) (w 0x308c15b8a0110b6 0x1ffc49c897902ea 0xb64057823907da 0x1ffe4e887b6856f)))) (q (q (q (w 0xade25e82b71831 0x1f5225ec44f1719 0x1c3c30a4c239326 0x98c43882bb0d56) (w 0x28f40c785e501d2 0x244c15082990fae 0x185611c82590c22 0x3d4376813b001d)) (q (w 0x203451e4c2d81f2 0x30b2617c23912f2 0x30b649c817515f6 0xaec3aa8b0104c5) (w 0x1794300886f090a 0x1d52580c27d0472 0x2c0442380b51536 0x1aac43c870f185a))) (q (q (w 0x30bc07488710d4a 0x131c61182590c2a 0x306430880af0472 0xa844b987d8908f) (w 0x1c1c39949738246 0x1f643aa8a01016a 0x95e12b89708e0f 0x25e40ba89730e0e)) (q (w 0x2bc11c893904b2 0xade15b88471832 0x131c024830113f1 0xf644d48111101e) (w 0x300c42983ed1092 0x10341f889471796 0x211e0768a508e0f 0x244c43087070e92))))) (q (q (q (q (w 0x4fc3a4470787b2 0x1c1e38380d11603 0x1d225d9c4c71765 0x20f45d98c238296) (w 0x301a5d9c76702a6 0x2fd44074c0784aa 0x58c2798b3b11e2 0x301c5eb89691092)) (q (w 0x234c0c9828b10c2 0x300c3fb885300c2 0xf644a380d5018a 0x2ecc6118153107a) (w 0xa2e15b87070ece 0x1fdc0c98b8f04cd 0x8e460d80c901b6 0x3072383c28b10c6))) (q (q (w 0x1fda4a3c239128e 0x3143f088cb9196 0x251e11c894701aa 0x2e3e05089d501c9) (w 0x1c1c3b389471845 0x40a145c28b10c6 0x63c13181f90506 0xa2a141c2390532)) (q (w 0x954141428b8bfa 0x309440942558192 0x15242ed42839676 0x213414188570e0f) (w 0x40c52e828390b6 0x25a45eb816302e2 0x3241ec840d04aa 0x65445c8c2a928f)))) (q (q (q (w 0x42c2ee48b9831e 0xf6414182629767 0x58c11c897907da 0x9641f688b91272) (w 0x5d649c81750472 0x157442b8b3b1025 0x237c42681bf0a92 0x64c01b827110b6)) (q (w 0x25e40b1817514ba 0xf641f6893904b2 0x3544ea41758472 0xc07c80e48507) (w 0x24cc4d545498142 0x245c407455d84b2 0x1a9445583fb0602 0x289443184c710e2))) (q (q (w 0x3243fb8193006e 0x8e41ec80e90e4e 0xa845eb884910da 0x22e611c8bda8e4f) (w 0x232a4d5c17117fd 0x21b439388b90192 0x1c9e11c87d50542 0x9644b984c70c29)) (q (w 0x30944f146158472 0x131c43886a51156 0x40a45cc0e907b2 0x103445c8bff14ba) (w 0x25a45eb894702e2 0x324068840d04aa 0x25a44d586b484ab 0x292413382990326)))))))) (q (q (q (q (q (q (q (w 0x32406d825510d6 0x8e415b87270c2a 0x289443140c98516 0x25c4300818f0bca) (w 0x1c0446e823904fa 0x218424289cd11f6 0xa0c3fb42559456 0x10341f880a10a92)) (q (w 0xf643ea876704aa 0x25c45ff88f484ab 0x2f644b44283853e 0x1f5412a82838506) (w 0x304c4f142558472 0x11ec35287cb1156 0x5d426389df10e2 0x1d5407483d907da))) (q (q (w 0x5d42418b8e82eb 0x5d612a840d07e2 0x25e44b88bff15e1 0x95a1f6c23904b2) (w 0x2ecc07242578472 0xfb4050825713ae 0x5d612a83f102ea 0x2dfc60983810e65)) (q (w 0x16f428d832b0f8a 0x23ec48087010c02 0x1f5c24289cd0d2e 0x95e1ec827d1266) (w 0x13dc052896b03a1 0x25a45eb86b502e2 0x1f3c2ae825713ae 0x29244358c030eaa)))) (q (q (q (w 0x9541338193030a 0x3240ba82830472 0x306415b82390516 0x5d65ef81be8193) (w 0x149a12ac9a514dd 0x123c3e142578b32 0xa2e4c283fa8507 0x1f0a15bc049069d)) (q (w 0xe0626884cb093e 0x30421f6c3d509dd 0x64442986f70cba 0x16e20c8c21307b2) (w 0x214c2cc86371606 0x96c0b181b70dee 0x1843fb823d018a 0xa6c109819100d6))) (q (q (w 0x646407840d1266 0x156c5fb8a97037d 0x24cc0c8821300ea 0xf6444f89608323) (w 0x15e42a78508836f 0x28c44bf81d0847b 0x7040fb893316a6 0xa6412f4483837a)) (q (w 0x5dc241455d81a2 0x185637486268907 0x2f0a1ebc3d70d59 0x18de2858509004a) (w 0x1e9a32ecaa907e9 0x2a92374c7530552 0x24c449587278406 0x22e62a985da913f))))) (q (q (q (q (w 0x29dc16183cf1215 0x288415681909197 0x131c43886a51156 0x18417c419187b2) (w 0x153c241823d00d6 0xa0a0bbc1770eda 0x13443e14283893e 0x11542ee42ad8996)) (q (w 0x1a9445587848907 0xc041ec892f0dee 0x91c280476d89e6 0x22ac360868507f6) (w 0xeb45e28174848f 0x1f8c3f2823f10f6 0x1f8408c4175832a 0x137444b8075123e))) (q (q (w 0xe941a34685901e 0x2e743c2c35f06c6 0x1f8407c81790626 0x62a47ac0750aaa) (w 0x293c429491f815e 0x21c24a3c185032a 0x18c625b894d0c62 0xbd230ac61510c9)) (q (w 0xf64591496b93de 0xc04452886492e7 0x104428d498587b2 0x26ae1ec8254934b) (w 0x1fda2a9c5530bbd 0x196c60549ef8482 0x22ac3538413064e 0x3cc384870b08e2)))) (q (q (q (w 0x29bc2638a3f01e2 0x2794407865b94a2 0xa1c3fa83d9184e 0x288641e80c910c2) (w 0x1db40db85f909f9 0x1a9436084f30602 0x290a27ec3d9125e 0x98410f851d12be)) (q (w 0x6f40e08185031e 0x13f4424854f02f2 0xcac49786a90da2 0x3a41ec8a0310a6) (w 0x13f63f0806b0192 0x156c16186f3068d 0x226440788f51406 0x20f4430840d09fa))) (q (q (w 0x1ac07c8a2110c6 0x13f63ea87490fc2 0x153c0b18b3b1091 0x1fdc0c98acd0372) (w 0x184c08880af0186 0x280c42981390ece 0x14764a2821f07b2 0x1b2e18086cb128d)) (q (w 0x2d042dd83cb0639 0xcac36588490afa 0x1f8c13388530362 0x1ac03087f70482) (w 0xfc410f851d0092 0x28844318349128a 0xd1a28ec83d0faa 0x156c1618a030f02)))))) (q (q (q (q (q (w 0x62c0738075043e 0x251428e880f0d0a 0x90c20683f109fa 0x2884431883d0192) (w 0x1f540a387d50e92 0x62e1ec884681cf 0x39e3ea813f01cd 0xc9419587e510a5)) (q (w 0x303c3b344fd8826 0x1a162f289b70a3b 0x1a16342890d10c5 0x1d2441e88991195) (w 0x4ec28e46cb901e 0x218434280c88a3b 0x4d43b340e781ce 0x1e060a0883c8d0b))) (q (q (w 0x39a3f2c49f1775 0xb4c46f40e78bfa 0x23d6242872a9197 0x2f42510c56f1559) (w 0xf042d146498c92 0xccc19883689463 0x184c4f787e28663 0x4e009834e86d3)) (q (w 0x1fdc46989d311e5 0x234e5e586130186 0x190c352802d0211 0x2efc4ee402d81de) (w 0x2ec3b384a10962 0x20f407380c901df 0x1ac501886291e7 0x15140ba87e1098e)))) (q (q (q (w 0x1a5c1c9892f10a6 0x1034407830107f6 0x98453849d387b2 0x9c26381bd10c6) (w 0xf3c53b87e1121e 0x274c03a855b15ca 0x942130c4b109f2 0x39a4e9c8f10b8a)) (q (w 0x23cc41e874904c2 0x123424e87c284c3 0x1f5458289dc91e7 0xfec47389d293df) (w 0x11c138860891cf 0x6f410f8bc50b5a 0xa144e981630372 0x12427584a10ece))) (q (q (w 0xd341a78269076a 0x18e4480867f128e 0xfec35086970d3a 0xf644f2880f0602) (w 0x3bc20880e90962 0x9843a4883d13de 0x3be25c80e70192 0x188c31e814300b5)) (q (w 0x19fc1a68353065a 0x1fd40cf88710d52 0xed405e80b101de 0x13a444c830109d6) (w 0x2ec3b380e70942 0x214a02dc83d0192 0x986024836913f2 0x26cc2f185bd0cb9))))) (q (q (q (q (w 0xf64407830101ce 0xe3c2d3852a865b 0x151439a87e1083e 0x26a4196436986d2) (w 0x1aac45586c10e1e 0x2bc43188710d4a 0x2143f0432d907a 0x1f0c2508bfb01ea)) (q (w 0x16c19684d10996 0x32405780bb0ece 0x20f4077874901ce 0xc0453b880e80b7) (w 0x1a9445583fb05f6 0x20f402d83d910e2 0x1d9a02dc74901de 0x104605d832d96ca))) (q (q (w 0x10441fd83010d95 0x1f5443886a51156 0x39c06483d900b6 0x984088405b81de) (w 0x3bc1ec8261978e 0xc0405d8767015e 0x16c074891f101e 0x10460648749107a)) (q (w 0xfec34b839309f9 0x2ef220fc3d90602 0xf641fd86970726 0x169e40784fd97ea) (w 0x3bc3a480e9083e 0x16e208805b107a 0x123424e8ab50f85 0x16f62c081d08823)))) (q (q (q (w 0x2524196463d8c1e 0xf6443886a51156 0x39c06481470faa 0x234a196c05b01de) (w 0xb6427c82430ab6 0x1fdc030811908a6 0x1d9c3098bcb0186 0x103426e80c902a6)) (q (w 0x2ada229c0e907e2 0x2ec3b389450562 0x114c07480e70192 0xfe434c85188c27) (w 0x6fc2358589030a 0x1d42ad8be71222 0x2ff44298985101e 0xf644a28581043e))) (q (q (w 0x184c22980e901ce 0x114c60087d488a7 0x3bc02d832d01d2 0x246202dc74901ce) (w 0xfe4077c2fb08d6 0xcb635288ab07f6 0x3034229c1390ecd 0x20f407389dd0962)) (q (w 0x2bfc2e5823c8a33 0x2ec3b384a1047b 0x11ac11e4613907a 0x1f840bc861313be) (w 0xbec48c46138e92 0x277c07783fa8d33 0x128434c826081df 0x2ec48f8767101e))))))) (q (q (q (q (q (q (w 0x22ac07783d9015e 0x184c1ec88710d4a 0x11a077c749107a 0x15e4303823d02e6) (w 0x104c195880e808f 0x165c1c982c310a6 0xfe42d88697075a 0x1d9c3e180bb0782)) (q (w 0x11ac250848d093a 0xf642a78579008e 0x20f43a480ef01d2 0x2ec3bd8b5e81df) (w 0x5ce23584a10ece 0x2124064851901dd 0x1f5202dc0e700b6 0x39c02d80ef852e))) (q (q (w 0x4fc07380ef028e 0x3be12b81d080b7 0x16c3ea829701cd 0x95e57d883681cf) (w 0x178c45586c10cb9 0xf64497876d0d4a 0x1972130c4f30602 0x22ac36082470bc6)) (q (w 0xa5e14e860a848f 0x189c25885891255 0x91c35286cd12ae 0xcac1ec84f30602) (w 0x19ec15b81108a33 0xc04130824701d2 0xade19583d909e6 0x91a309c1630a15)))) (q (q (q (w 0x1922123c4f30602 0xd3443280310772 0x91c33d86a50d9a 0xb840fc81de8c93) (w 0x11ac34cc2e70cbb 0x1b2e12683f904fa 0x1db60b5830111d5 0xfe23bdc2a91799)) (q (w 0x15bc38e48d391d2 0x11ac1f9860f11d3 0x247e2a3899c9223 0x251e2ed85410e85) (w 0x255e1f884dd15d1 0x1976250865d12e9 0x10342ed89570bb9 0x26160b58b3a92af))) (q (q (w 0x177422885411011 0xeec51b49d38bb6 0x15042a5884293bb 0x27be44c85dc93cb) (w 0x1b4436585c50a2d 0x1a9435486391156 0x152c3e646cb8d5a 0xf6443286a5048e)) (q (w 0x15043e749f9896e 0x177422887c513f2 0x1ccc57d87cb0bb6 0x2b9c39c49f99076) (w 0x28dc1a48482946f 0xfc45b382a9179a 0x290e2f58243081a 0x162425886cb0825))))) (q (q (q (q (w 0x2dac165861b1262 0x251c19589850e82 0x1d342f58a43146e 0x27e42fe83d90e5e) (w 0x16a62d48a068d97 0x11444098759122a 0x21324a3c5dd0bb6 0x215c15b8a079386)) (q (w 0x2ec4a380af0a82 0x23bc38e42b78bb6 0x226c2b7846b11df 0x186a521c301116a) (w 0x1d8c4e482cb0b42 0x29c62f582a70552 0x279253bc9d10f35 0x176c5388a771486))) (q (q (w 0x16b62d689149487 0xb2c17049158ec2 0x176c45a891516d6 0x29c64e18760922b) (w 0x290c28c89150552 0x2ec4a383d9056e 0x118459042b78bfa 0x22d454f889b095a)) (q (w 0xb2c37a44ad8bd6 0x204c2568519854e 0x17742ed8afb08a2 0x1bd64a3812307e2) (w 0x150442b8985140d 0x176c37a83d90f4a 0xc040b588e68deb 0x22d42d684ac91cf)))) (q (q (q (w 0xfc428c8afb0bb6 0x17f415b86f5095b 0x23ba15bc9f90d96 0x14663e287cd12a6) (w 0x17ac30d83af1261 0x11ac4e185188b5b 0x17ac45a860b0ade 0xf642fe878b16aa)) (q (w 0xa7442d81608a33 0x1d5428c81618562 0x23a445a45198176 0x239c34e827d142e) (w 0x1f143e6895313c6 0x14645aa89c30d97 0xadc399878b0fb2 0xade2fe83d913f2))) (q (q (w 0x22f428cc9c3138d 0xadc2fe8a370bba 0x19fc36889868deb 0x13cc35286a90d82) (w 0x1ecc3da86ff1276 0xcac1a483d90f12 0x1bfc2a087b68dff 0x239e28c87308dff)) (q (w 0x270c4e386ff0f7d 0x1bd44738afb0bb6 0x1f4a37ac2b70bfa 0x17dc37a8611095a) (w 0x8d43d344ad856e 0xade15b84ad0deb 0x12b62ee8ae90bb5 0x67437fc0a104cd)))))) (q (q (q (q (q (w 0xadc08289568fa7 0x23a62e288f091cf 0xf5c438476d8eda 0x151e2a38bc891df) (w 0x1db238fca230e3d 0x24ba3b6c16b0602 0x131c47743d787ae 0xbac5e9491581da)) (q (w 0x254e38f8914928f 0x24524abc0b915ce 0x112c38b879100aa 0x17744ab87971446) (w 0x16448a49578172 0x11542a889c6922b 0x15462ed85dd0f66 0x28ac3a982a90cb9))) (q (q (w 0x254a32ec0af016a 0x197632e85dd0896 0x275c347817b17fd 0x8e45158aa1138e) (w 0x154432e87890546 0x10341f888e712ae 0x154615b81050bfa 0x17ac3df82a304b1)) (q (w 0xa8c4b1465d8b9e 0x16b4377468f8552 0x1efc4b182cb092a 0x176c282825e8597) (w 0x18241ca85850596 0x1a3c057865d0c16 0x1db44fa88128597 0xf645418841109a)))) (q (q (q (w 0x3b41eb43958172 0x14ec409871f10ae 0x2a0c42085db13ce 0xf6405c83950a0b) (w 0xe564738551056e 0x14ee54189c70f7d 0xf6429d82cb0a09 0x239c2a882b70bfa)) (q (w 0x4d43a842cb872a 0x1e943cb85eb0ef6 0x17f42a888e70596 0x15bc37e42cb856e) (w 0x1a9430786390d82 0x277c20a846b0d5a 0x18e4129439587b2 0xe54438827d0d5a))) (q (q (w 0x23fc37e439582d6 0x27d43e2450584a6 0x2e43c583d90eda 0x239c3e585fd056e) (w 0x112c3e2453b8596 0x4241e1805909da 0x1a840a486450e36 0x228c24683f91516)) (q (w 0x5263e5846b093a 0x1f344f389150f89 0x1e2c47387cb0a76 0xb2c15b80b90bfa) (w 0x21c435184fe8a77 0x151c2b787cf09e6 0x13e40b586cb125a 0xadc05c878b07b2))))) (q (q (q (q (w 0x17ac47387cb0bfa 0x1546165853b0fb2 0x279c3e2805911dd 0x2e43c585510f9a) (w 0x239c3e585fd056e 0x52439345518596 0x154425889311256 0xadc05c878b07b2)) (q (w 0x1f642f588e70bfa 0xadc07682cb0a76 0x5265be82cb0dea 0xade39784510f21) (w 0x1d9a165c4610f85 0x5f4285453b8f72 0x2a1c37e43138626 0x238445586c107f2))) (q (q (w 0x16b61e787648aa3 0x1db20c1c18f0305 0x5243ea46098a6e 0x1ee422941499076) (w 0x52232ec83d0c8b 0x151c39f868f828e 0x1a3c32e4547923e 0x151e0a485470e92)) (q (w 0x52232ec1590291 0x4fc2a346a3827e 0xa1449345478292 0x1b2e235885f07f2) (w 0x172c2f78ac10c79 0x176c407463d8c16 0x150c40745478a8e 0x21422a1c5470a82)))) (q (q (q (w 0x151e45a85810b4a 0x762377c44b106d 0x8cc31c8a1701d6 0xfe446986a10d3a) (w 0x13cc47883070612 0x14cc05c83d902d6 0x8cc1188b2c83b3 0x7b431c863b105a)) (q (w 0x13fc0e886c90d7e 0x15bc2c085e30bde 0x183c305802d0612 0x2e4365855111e2) (w 0x1a3c4028afb0e72 0x201c404816b09e6 0x14bc2ab880b0fb6 0x5242a183d90bb6))) (q (q (w 0x18ee57387ac89ff 0x14cc45d44ff89fe 0x1bbe37788088d97 0x15bc37eca170d95) (w 0x5ac129892d0cd6 0xe0c08383948e3f 0x6ac0e982b30246 0x1acc36e8a95070a)) (q (w 0x76407585650c5a 0x285c01682330462 0xc245b983930c4a 0x199433588e105d6) (w 0x94c47885e30bde 0x5ac29984f30e3e 0x9f416c85f707b2 0x20d2016c0b90292)))))))))) (q (q (q (q (w 0x1bbc01688070896 0x150c34785dd1132 0x1872016c63b09fe 0x214442d859b0596) (w 0x22d430585810afe 0x19143a440eb8bd6 0x19bc54a81a2820f 0x25ec13f82330c5a)) (q (w 0x1b2431c8253105a 0x11ac307856f0d96 0x23c418485f703b2 0x5ac35286b709e6) (w 0xf640a485510c9e 0x1fd442c81070a66 0x41e41e8149101e 0x2e405d853b0e91))) (q (q (w 0x1a3c41e81070347 0x230c3a44107901e 0x23ec1fc846b0d46 0x203c1ec82530cda) (w 0x1a3c41e827d02d6 0x21242a18853020e 0x20f40d1802d0f76 0xb440787bb0d1e)) (q (w 0x1d9a083c9c3005b 0x10445d241a382a6 0x19a40ed850883b3 0xacc13887aa8597) (w 0x2bfc51384a103ba 0xb2c2e585d309ea 0x16b41e785b103f6 0x203c2a68579107a)))) (q (w 0x41c0a482d90d1e 0x50415b402d805a 0x1e5c3c885570bb2 0xb43d0879113ea) (w 0x8cc1188520805b 0x5ac4cd41078b8a 0x2d9c250889a83f7 0x15bcafb0e9a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,99135754459968184181366789),(14,8117540287059636330629),(16,8117549285463402102917),(20,59243416400319521383055493),(22,9334863241594775707720),(24,886453928013460644046087454743),(35,1139536614571450518),(41,1328598175166021636),(45,74959636293042663605313601),(52,7674750854955835465861),(66,66498963782544987180384389),(68,108313439240333),(86,66196437058138960729112723),(95,163423802254450952530827460612),(100,761165517469425716),(110,8449599696438547423365),(115,9150346227178059522133),(117,140204713115836),(119,8560329705972452130982),(131,487301963811353665401371977905545115148292),(142,8080475631340185878675),(150,37887460549781589250162963966414004372),(164,139094060081216),(173,15089819494550180372486),(174,118761685459092),(175,954875284611965093),(176,140204712632477),(179,89464348029149190027550728),(183,11363649248705133297709),(185,5132063715993589362929527905755186),(186,8560329699376321863830),(187,1139536611954204825),(193,70126110063690805383889065),(197,4686035992510108016665),(198,1324114368627269638),(200,2821381865110318314419023283853596668327395350),(209,136349911621697),(212,972894628037730454),(215,59485062437019034444379781391863300100),(218,548888),(219,31133566511758590756855830),(226,1769972931565568044),(229,972894627769155717),(230,864795044384989340),(231,11363649245956354228265),(232,12483674284),(235,37480722203628425615786021),(236,1148557009845264609),(239,1139531664621707438),(241,125355601207437),(245,1067474069576982676),(247,732949363142068955020605325318),(250,126941269622481847775969294),(253,2190757759251323293913484578168873),(272,106115355779217),(282,1139547607808778304),(283,19949416080169151068422148),(286,1139536614571450532),(291,8458391233818496763374942565244981),(295,257522057164172478927826354196),(298,4686035992509906731073),(299,1121522761320939616),(304,5131707152385610465595325896106006),(314,9298023808193998979227),(321,1117016417478754461),(325,25692699239097478362071048),(326,11363433064927097757716),(330,106115557081245),(331,1139548159443583133),(332,103915996954781),(334,139100905914525),(342,1148554259522642124),(346,1135012671898681519),(347,5132066191872450876447368071544853),(348,1135011022027219100),(350,1783483730917580844),(351,14905541226988472623148),(353,1013420430365892761),(363,9187437930889862357145),(372,80273342496835),(375,125359158239381),(376,140200685912214),(377,108311694327940),(378,109411205955716),(379,116008275722372),(380,124804368744580),(383,107599010100150317097787465),(393,8560320698774204096645),(397,1026937276964864197),(398,954875284611965060),(399,1026932878649892996),(400,1026937276696404100),(401,1031445275377049801),(406,103674724115872977869488148),(407,139101979844796),(408,2150190460839210870385628521054212),(413,8043748802220925706372),(417,963883583378350214),(418,1035941177416278150),(419,1035945575865442438),(421,1031441426146336915),(426,10330559516384411435016),(434,12839492374438441771036),(435,93096623194273017586163732),(436,344406966077647863616351805907933634699398),(438,112709740839044),(440,12544240880419607224340),(441,113809252466820),(443,63473212966837899587181743815665336364),(444,120406322233476),(445,126034243319974085320417305),(446,127006345101462),(448,9408956494009484419229),(451,126034354081518715711144013),(455,1044931881915957381),(456,127555160891473),(457,3383639),(461,3791270980257251462960290220463081835398078470),(465,128452427041132916653998094),(483,1013430876934611145),(491,255041945254959759420305866760),(502,123709823844497),(503,314474552969101674194794111049),(507,28413151353713249686683668),(510,15827720793143261036564),(512,59489605699247644798192750719882567717),(523,1148557009240957109),(527,5030456050777337624909517037314068),(531,8523395679932774531204),(534,1031448024021803144),(553,16644276289),(556,12618036865012607426579),(557,140204511576257),(558,1531276106215890964),(559,129661795582611912733114394),(569,130849199235121),(577,9187487472685860585624),(580,99135754523020228232028167),(598,1121519466880598168),(606,136904298537113),(619,9408979011457529856190),(620,1144037465621504206),(635,15436906723),(637,7708157486397782161131526119137362),(638,557133772436545358160336691220),(642,59156893421050835694568873673198174228),(652,1139547607875887272),(654,136352395239521),(655,9408965505607322312882),(656,3991977687542609296293890848450006720660520964),(671,130857387729065),(675,140204712992956),(676,954848893044170887),(681,136904567357609),(686,815247201072816281),(690,1603340298196131876),(691,14647106653327127003140),(692,963883583378350231),(693,12987079838376689066064),(694,1071986468787191953),(698,1639370194458083372),(699,1639378441399271468),(707,1135037413527748780),(712,1648378493358686254),(713,1648386740299874350),(721,1144045712428351662),(723,5030594705806053692053460112441364),(724,140203370487985),(734,139104127238318),(736,562997787881807901),(740,108202919607636519910301769),(762,1017933926738911410),(766,2039977),(772,30528513261097222461005844),(774,1139531116745236680),(777,1044961022799544357),(778,272378244514577835265767391305),(784,1148555359906676908),(785,1751936540138848260),(786,3481897),(787,108202919607636520111628361),(788,1787965337157812228),(789,4612100396326377136148),(790,1823994134176776196),(791,1842008532686258180),(792,314474552489432276285918773270),(793,123709823844559),(794,12953550993),(795,70126147164364328548991125),(796,3547445),(798,1139538264577507516),(803,970634455147771775115824529414),(804,104083486870433118048967535329618168039986727523380617507206660119),(808,15975263202941212065817),(810,3547433),(811,14352044320389790793794),(812,14499618272979467206722),(813,172884213733421723996520405304915589038133),(814,1139464037877850137),(815,2515281263158786803703400460992540),(817,269902968788186869195566759980),(819,2531625),(820,71335183677961894102401192),(823,2150190453584585897409895756611588),(826,3547457),(827,12953444502),(830,3449161),(831,3481929),(832,3514697),(833,107598235323379625314820132),(834,16644276249),(835,1896082519909613618),(836,14610298737421724516418),(837,11363649245956354154516),(838,972895731106496665),(839,139094731186261),(840,1026900988382969956),(841,900800198816596040),(844,139102986444988),(845,119989023840511190087385094),(847,309515538334606165947242061853),(849,139094060081177),(851,3449175),(853,3514711),(855,954843394345042004),(856,1139514621720789020),(858,864771401797632064),(859,846840451219166216171825692679),(860,9335079442971306139816),(861,3514721),(862,1134987379439861884),(864,3416421),(865,3121509),(866,127006345150639),(869,13134568225872583925796),(871,3449191),(872,3481959),(873,108504818881517118028062745),(874,123709957939353),(875,1148557008368713906),(877,12581143384562709635110),(881,963850593599782998),(883,1035908187637710950),(884,9334903780586948034588),(885,684627416702812184),(886,1008886589873487968),(888,657604719426961424),(889,9408974512256620175567),(890,1139547607807819828),(891,31133566489239492302766102),(893,1139538264443338916),(894,15680218908044502048804),(895,97867676164243),(898,3383679),(899,16711999657),(910,107598382910851808959569961),(918,139102986346669),(922,9335115477817450897565),(923,126034354072493372836585513),(931,93091014645392451370721300),(935,990910679572062229),(939,51177427936563469212387987540404125700),(950,257522056684620194401478844436),(951,8412688192242479177875),(952,123709823819977),(953,51177427936563469212387987541813526534),(954,140203236270255),(955,1148557008503054436),(956,107598235332395619655786537),(958,1139536614907093149),(959,139102516584605),(960,16644833305),(961,900803498021822473),(962,574473699433001609407595872390),(963,118209446748295),(967,8449581680390435315848),(975,139100368904345),(980,9335065929974743187652),(981,1035932379846656168),(993,136354073264332),(1001,69519802452450122285604998),(1006,108312164229252),(1008,136349710737540),(1009,127005539770518),(1010,68010231796101449700802584),(1012,1071984270032773325),(1013,959366238378950809),(1014,1148541615004549255),(1015,972895727280791687),(1016,107598235323386772274618404),(1017,1044962122311188615),(1019,136349240836228),(1021,140199679328406),(1022,136904567234713),(1023,136901278089268),(1030,106114818867350),(1039,12148064406),(1046,11363487112520941248532),(1053,2072769),(1059,4686035992509906690073),(1064,140204713033900),(1069,17114325164),(1070,119688268305299409180672066),(1074,12618036868861838114889),(1075,12618036870511105556559),(1076,1139547059999383580),(1077,12752167062),(1078,846776247090651269),(1079,1720444885033271358),(1080,1540282755446382614),(1081,779213455781740692),(1082,124826276812127629019258942),(1083,2810185),(1084,3416445),(1085,1071984270166614182),(1086,1139536613296603300),(1087,8117549263472565567628),(1088,2810137),(1089,1540282755446104086),(1090,140204713017564),(1091,1531274456680013844),(1092,38388007008281438160666684),(1093,4686035995259021279292),(1094,7969952822025367494789),(1095,13208364209916567396422),(1096,1121515614495211592),(1097,119307279958088),(1098,119302649348120),(1099,119307280056392),(1100,119303454654488),(1102,8302025742199402438809),(1103,1148557009979424988),(1104,274854729019115366590001463342),(1106,1544781406935744532),(1107,136903694819497),(1108,1540278906820042759),(1109,3416405),(1110,8707894651363880632489),(1111,37783433354946641343717405),(1112,115465033918161135642271766),(1113,8302007727800893153481),(1114,140204713017532),(1115,16711876809),(1116,16711983273),(1118,977380085454143540),(1119,7969952819276588228756),(1120,12953551017),(1121,123709823721625),(1122,8301958174458613309594),(1123,139103590645948),(1124,140204511649982),(1125,140200551784613),(1126,9408699764637844086932),(1127,11946606655),(1128,140200686010518),(1130,9371972920119111884869),(1131,1139548159443640477),(1132,16711868629),(1133,1139528917520195737),(1134,12617949332),(1135,105015844151461),(1136,3416373),(1137,139102986543292),(1138,139101979771037),(1140,257522056684620191652565516308),(1141,25692699239112873404039188),(1142,119307279974472),(1144,257522057164249056065618214932),(1145,1139547060267884750),(1146,5756068766866458976280),(1147,1134991228871409788),(1148,128150748948012475185659933),(1149,3514709),(1150,1044941227764777096),(1152,3383655),(1153,2941285),(1154,14161330326),(1155,15384967400829514850324),(1156,1139534412930850964),(1157,1013428677374435525),(1158,17114341545),(1159,1139538263033618601),(1160,59155777727555370786110820945139933205),(1161,139100368904340),(1163,905329639316308104),(1164,1139536614571671721),(1165,14020097521897922011165),(1166,972888030699503761),(1168,8560320698775009566884),(1169,16711852233),(1170,1387154318989631508),(1172,4686022481711024578582),(1173,140204713033950),(1174,626473226449374387265144651796),(1175,12618036865013211799574),(1177,139100905971886),(1178,139102919237789),(1179,1720497661725876289),(1180,12148048020),(1181,12618144956902162448454),(1182,12581147876616525348872),(1183,7674768858908179153032),(1184,129757876101316),(1185,89464348029142593159110694),(1186,140199276650646),(1187,262470492295739760873408970758),(1188,12544222866021097578525),(1189,972877035583185029),(1190,1711437685778513980),(1191,107598124629397786098835497),(1192,1581213),(1194,1044961022799618244),(1196,8781695134059420057773),(1197,8412674663849263308932),(1198,136904768676053),(1199,140204578291884),(1200,12544240884268099321929),(1202,4612100396326712680473),(1203,99517144924293),(1204,12617949348),(1205,109413353537668),(1206,999917878962200729),(1207,99135754459968184181399577),(1208,106115557138606),(1209,31133566520768538924982345),(1210,12953452701),(1211,103366241173637),(1212,99517749108884),(1214,257517220870620737397615394824),(1215,9335097462319832473764),(1216,45640750174646680762785830),(1217,1720444882952634419),(1220,140204713033918),(1221,12618144956902162473030),(1222,8560320698775009263749),(1223,89464237222577360865640456),(1224,7674638263315883761806),(1225,1581237),(1226,9371909852130196578344),(1227,136904768659609),(1228,2109625644956453574011460675485704),(1230,136904768561305),(1231,2941225),(1232,4686035992510108016662),(1233,12986944728738600427593),(1234,886396504000112941366606348311),(1235,6494042135699504857224),(1236,1013420428419604628),(1237,4686035992510108057665),(1238,118758464233607),(1239,2109625644956638050465994297081897),(1240,972895731307806868),(1241,1720444884831887425),(1242,1013431976714764495),(1243,4612235505416387600413),(1244,13825794191),(1245,1581244),(1246,1026918033095172228),(1247,8560104494653659848837),(1248,124825649627337670324174870),(1249,2040037),(1250,16711950551),(1252,139101174472878),(1253,12953567377),(1254,12544348966810663755796),(1255,16711950549),(1256,2040039),(1257,136899466149960),(1258,117657945956485),(1259,12617949317),(1260,1013430327178879174),(1261,118761685827731),(1262,99135754568056224505733137),(1263,3468402264857574031380),(1264,140204712632501),(1266,136904834859108),(1268,1261055726097432584),(1269,1026924081684324520),(1270,123709958062287),(1271,136895640698904),(1272,124825428261900238379884582),(1273,8560302678878136598664),(1274,16711950537),(1275,16711999704),(1277,7969961830870668173448),(1278,31133234447846165530722324),(1279,972877037260972165),(1280,140199880654998),(1281,140203236073608),(1282,63140865368410444705342629295335899156),(1284,123709555400911),(1285,1013430327178879133),(1286,1121524414547656776),(1287,8486358055704008655001),(1288,972888030967963781),(1289,1071983720075149383),(1290,11945697303),(1291,3481957),(1292,118757524684933),(1293,136904701649049),(1294,17114341533),(1295,1013427024415490181),(1296,127555160875089),(1298,140200686010534),(1299,139105000005820),(1300,1013428123927232648),(1302,13135149190774271000612),(1303,9408911461310067622054),(1304,9372022476214332170414),(1305,140204511650014),(1306,136904701550745),(1307,136899398795288),(1308,9335115476717939490980),(1309,108202919607636519171989542),(1310,1144019870616305812),(1311,4686035995259021303868),(1312,1031423832416747653),(1314,140202632167596),(1315,140204712542383),(1316,12148138134),(1317,1013406682913554568),(1318,959366238379032733),(1319,13208332683068834390054),(1320,4686035992509906690070),(1321,140200686035094),(1322,12953534641),(1323,1148557008502694056),(1324,6567833606248121598087),(1325,118761685459079),(1326,12752167047),(1327,1148555909729329329),(1328,140204712886453),(1329,12544348966810663952413),(1330,140203236270257),(1331,16644276321),(1332,1071984270167023814),(1333,1117019157264146503),(1334,7969952822021810364549),(1335,1720444885033214017),(1336,136899667460124),(1337,9298185943824139460677),(1338,1720444885033214014),(1340,990909030103941189),(1341,68916889132202542184505492),(1342,10470162529),(1343,564557484106178380711255556244),(1344,9335079442970970595496),(1345,17114833089),(1346,1116998822943662096),(1348,1139528917520589001),(1350,1139534415213011140),(1351,6494033123002691993736),(1352,12752167078),(1353,869299744060907697),(1354,14905446628855839596585),(1356,1008928926910300366),(1357,869298644079050780),(1358,13134568226422474448964),(1360,139101174407332),(1361,9335043396581295685780),(1362,1139548159443722414),(1363,13208337187768912502791),(1365,99135754491495030974652441),(1367,1148555359436914878),(1368,1148544911861424294),(1369,623989487689483388551901184148),(1370,140204712927439),(1372,140204712566957),(1373,140204712976574),(1374,936844939492442252),(1375,119311306506264),(1376,127558852821167),(1377,117110941851805),(1378,981902380337037398),(1379,972895731106521223),(1380,77077323039688356548247576),(1381,136354073288905),(1383,1026924081281597608),(1384,1121517267924459668),(1385,8486304010308852826246),(1386,17114341552),(1387,954848886466486293),(1388,7969952822025031950483),(1389,16711868617),(1390,8301958157414907936913),(1391,1720444885033402462),(1392,140204511314095),(1393,13134550211474074664996),(1395,2040009),(1397,7424248318089640411994315257593902),(1398,13208337187768711651407),(1399,1765480330611507246),(1401,119859250946199),(1402,16711868569),(1403,12751003671),(1404,1035950524204638342),(1405,16711950489),(1406,9335065929974743072916),(1407,139105000005852),(1408,16644243521),(1411,999917878962176153),(1412,139102986404013),(1413,1121515609998917656),(1414,981901280825409620),(1415,7785431306752970793092),(1416,1035950523265114246),(1417,569517707998579934010404946054),(1418,16711983320),(1419,118757524668551),(1420,1116979029519540358),(1421,8412530547011919970436),(1422,1044961022799421613),(1423,1860038328989687830),(1426,1062977070912282788),(1427,74962182511248213064056985),(1428,972895731307823254),(1429,15237474531176885067814),(1431,1121513416478605352),(1432,12618036868861838041110),(1433,2150190453584401461496005454520324),(1434,16711999717),(1435,12654934865557425012774),(1436,1540282755446358023),(1438,31133566480230643780583444),(1439,8449622216635707965641),(1441,1035925232349929606),(1442,15200585535083281694728),(1443,1139540463198052540),(1444,255046176864326375480163336233),(1445,12544240884268099248148),(1446,17114579116),(1447,1126026915805282482),(1448,990910679573217413),(1450,16711753881),(1451,1535760461839351828),(1452,1013431976714756297),(1453,123709958094993),(1454,140202833731774),(1456,70126147096801536703266948),(1457,1139540462862344349),(1459,810733705034899477),(1460,8449581680390569533588),(1462,1013431976446255249),(1463,2924853),(1464,972895731106570390),(1465,36875853429412795251048468),(1466,136904768757913),(1467,999917878962176135),(1468,136904768757975),(1469,123709823844557),(1470,2039913),(1472,8560262141533687939208),(1473,8449599694788474871961),(1474,9408852908468806017232),(1475,990910679572709523),(1476,1071984270166507670),(1477,25692699239116721896177684),(1478,16711876777),(1480,1071984268623061157),(1481,12752216230),(1482,9150634525732254580777),(1483,999919528296767638),(1484,1062977070777917636),(1485,11141300371),(1487,83572547919896),(1488,123709822853201),(1489,1540300897388216390),(1490,140204712960220),(1491,4612122914324849532953),(1492,16711852185),(1493,99135754568063921825587268),(1494,126035018141776923609833493),(1495,881444743842984925567394422825),(1496,584377824689863841435209760933),(1498,127008962560169),(1499,117110136406173),(1500,1013430876867526809),(1501,981897982155882520),(1504,1031423832416788613),(1506,12483698857),(1507,92919001415815),(1508,136904768757961),(1511,1130524467044843668),(1514,1540300897388216345),(1518,118210252030105),(1520,89464348029142593159110664),(1521,140204712886445),(1522,1139540462862180517),(1524,118209446723737),(1525,9408524072568282841111),(1526,1134990677303287831),(1527,118757524660360),(1528,6678405983748827086872),(1529,99517144940679),(1532,12396644414229773402128),(1535,12953575596),(1537,127005741097110),(1538,8486317506811130593308),(1540,123709958095055),(1546,15348159483824466067464),(1547,1116978479696093205),(1548,12080980020),(1551,8560329705971915210887),(1552,1121520012542263444),(1555,5571488736138276520001),(1556,9408956469816805499012),(1559,139650124660884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2e2ed85471081 0x213215bc0b9056d 0xb2c15b86090eee 0x1e0c1a742b787b2) (w 0xbae12b87428597 0xcac12386a51745 0x2e42ed854105d6 0x91e1ec85370eda)) (q (w 0x1d021c1cac103a1 0xe1641a8afb027e 0x91e0a482b7048e 0xade29583251745) (w 0xd341b2805717f1 0xbac19589af069e 0x1a5435985db0a82 0x19ec0da848902b6))) (q (q (w 0xc0439b80b90176 0x17dc1ec85370eda 0x524123838504fa 0x1cc2123c68f005a) (w 0x91c3d98afb0d46 0xcbc0af42478d1e 0x289c2e585070a12 0x21920afc54b0af2)) (q (w 0xc9634b83930972 0x1922123c9c3048d 0x1e6c195826109e6 0xf642ed852f0a82) (w 0x986180878d0f3a 0x1e5c57d86a30e5d 0x1e62130c78904c2 0x91c130832f9386)))) (q (q (q (w 0x12241cd4247805a 0xf6434088fb1756 0xd32130c3010a6e 0x250c1dc81851426) (w 0x18b436e8a950aee 0x19fc2cb86b702b6 0x1a5c34e87c30726 0x24443078961092a)) (q (w 0x2c405e85f711ca 0xf6430480bb0ece 0x2ebc42984f10ca6 0x5bc29b85030ade) (w 0x1714125827f04fa 0x19b418086c7129e 0x5ac42c87f504c2 0x1a9415b416f8292))) (q (q (w 0x1cdc0cc859910c6 0x18f413e829d02c2 0x66429642618942 0x13ac3e181d10756) (w 0x16942e585ed0bde 0x183c30585810b56 0x164213fc4a111ca 0x12c430b8413064e)) (q (w 0x2a545ad82bf0bd2 0x15c4a187290416 0x1b9432581ef031a 0x1c24244815b0c5a) (w 0x218c327867b0d4a 0xa740b0873703da 0x14dc3fa885904fa 0x2c405e830102d6))))) (q (q (q (q (w 0x1d9c0b7883d0942 0xf640a486090176 0xc0429b826104fe 0x2ec3b3816f107a) (w 0x63628883d90c12 0x1a042098ba10699 0x2ebc35f86c70726 0x12840c688530656)) (q (w 0x2ec3b3816f107a 0xf6429b83010c12 0x636347883c82df 0x16342e441ef848e) (w 0x14e424488530ee6 0x143428482fb0a5e 0x19fc146825302c6 0x1a5c34e86391202))) (q (q (w 0x2ec14283f90d42 0x128443185c50ece 0x22d42e5846b02e6 0x21641ec8a27118e) (w 0x21242bc81490fea 0x130c32f420b82de 0x23ec209888708ba 0xd9c332866d0726)) (q (w 0x17dc1ec82fb05fa 0x20b43b9426189ba 0x25f4350804d0c72 0x5241ec826107f6) (w 0x1400f887e84c3 0x17b42bc8a3902fe 0x2e8a00fc4a115fe 0xd941de427f8656)))) (q (q (q (w 0x15c1bf86950d66 0x12241a7834d02b6 0x1aa4455867f07ea 0x7c17d827f0d4a) (w 0x214c1958261015e 0x172c334852f0a72 0x2e9457f81ed10c6 0x48c25082b1053a)) (q (w 0x1fd442c85f707b2 0x13740b788490af2 0x1e840f7820b04fa 0x7e01682470f76) (w 0x14820adc5391649 0x56c42985350656 0x58c0b281691202 0x8cc118892d0d2e))) (q (q (w 0x5cc30283f90b8a 0x1fd442c83d908d6 0x5bc42485790292 0x14433741738416) (w 0x8cc118851b12fa 0x2e2c19586cd0b8a 0xbec429852f120e 0x78451c815b0a12)) (q (w 0x172c2f782b303a6 0xb641ec817315fe 0x15e40a487f510b2 0x82c13e816f1092) (w 0x7c3dd87670176 0xb412387a103de 0xb622784ee803f 0x1462c28be512fd)))))) (q (q (q (q (q (w 0x9320b7c4690241 0x19cc38288e11306 0x25b20b9c2db0ce2 0x8e45e041ed8862) (w 0x82e299877883df 0x2a4a123c43113f5 0x6d405f426185ba 0x9fe29b8bae817f)) (q (w 0x5d2146c2ed0661 0x14c420041758a8a 0xade29886268563 0x292215fc3011691) (w 0x2b9c40942dd81d2 0x216c2c288b485db 0x291c3d58a5713c2 0x68459543278472))) (q (q (w 0xdc459e897d0d2e 0xf6442688d50663 0x270c29a832b0692 0xc9c42b87a505da) (w 0xdc2176c9d1003e 0x1d62193c3d90db6 0x28dc3cf8ae702a6 0x2a021b2c65d0292)) (q (w 0x1f4a1b3c2af0942 0x2b3c07281c70012 0x39611c89d704b2 0x7c1b286a313dd) (w 0x20dc0a9876286cb 0x10341f8848286ff 0xa2a1c2c1050692 0x2794180893305ba)))) (q (q (q (w 0x2924499428b8bb6 0x39414583d701d2 0xfc44e889c306ce 0x1641c2810507b2) (w 0x2cf40d083268517 0x54c3b042dd87b2 0xc041984327906a 0x1e7c1bf832b064e)) (q (w 0x17742ed84550a5e 0x270c0a483d9081a 0xc9e4e883f10692 0xc0416e832b12f9) (w 0x270c4e8874105d6 0x2bec2ed852f07b2 0xa2e19384dd0516 0x22ac4e183710f31))) (q (q (w 0xf6425b88650d4a 0x2bec09f872e85bb 0x27443cd82dd0f2e 0xbb41b2828b0292) (w 0x16f2145c5fd003e 0xb76305860f0bde 0xc7428742eb853a 0xc7637e866a85db)) (q (w 0x1d22146c28d0a35 0x9aa193c28b0d46 0xa2c0c643318b9e 0x1a5c0748b1e86cb) (w 0x169c1ec8371083e 0x131c00f832706ca 0x15a21b3c28b10c6 0x14fc5da8175075a))))) (q (q (q (q (w 0x214c196886486ff 0x103427e880f06fe 0x7c19384c707b2 0xa2c43183671092) (w 0x1144a2432d86ca 0xb0c501890f068e 0xb0e55a8075079e 0x1f841c788cb164d)) (q (w 0x5d40ca85951576 0xb0c407853110a6 0x76629781d91092 0xc9c02d832d06ca) (w 0xa2c42c840d003e 0x1e7c0d1405b8292 0xc9c3cf84528587 0x16e02d828b0292))) (q (q (w 0x2ae4075841710a1 0xc9e58c81148517 0xbbe08d82ef06b5 0xcb60a981590e55) (w 0xd6e1f8840d0959 0x1bdc3b0436596aa 0x270c0a98759180a 0x24e40b185f713a2)) (q (w 0x52416c8a3d01d2 0x1d7a1b3c0af0f3e 0x1e7c1b383858272 0xd9402d8149003e) (w 0x5643a4435b86b6 0xb0c0a443658292 0xb0e41e8365003e 0x270c52b435b86b6)))) (q (q (q (w 0xb0c1ad801f06cb 0x7bc4bc8c288587 0x19c08941ef8472 0x25e44ea818086b7) (w 0x103411c8939185e 0xd9e00f805b015e 0x2a8c2f781e50259 0xd9a096c9350c1e)) (q (w 0xd944e182c315f6 0x2ec3d64365803e 0x4b446b43678eb2 0x16c05782af0942) (w 0x524229801f0586 0x3b4494412d86ca 0xb0c3be8452855f 0x52400f8365025a))) (q (q (w 0x634096c5fd003f 0x2f140c781be8293 0x1d446e829b1266 0xe3c2d784ea831b) (w 0x5d40ca87e106d2 0x1f8214dc4a10e6a 0x11c48c823d004e 0xa6c42985311092)) (q (w 0x203c250852f178e 0x2164073840d1352 0x7c0a480bb0ece 0x16c05c8749015e) (w 0x11e09687bb025a 0x52402d80af1211 0x634407423d808e 0x6440748c02831b))))))) (q (q (q (q (q (q (w 0x14c4429830110c6 0x2bc2978149031a 0x5dc424885901ce 0x16c11e8c17003e) (w 0x10340ec812d008e 0x52442c801f01ce 0x16c096823d182e 0x13d45d8815a803f)) (q (w 0x1cac5f88912808f 0x39e2658ac880b7 0x2c006800705f1 0x52624c8770825b) (w 0x5ac47086c10a09 0x6360a3873e82ef 0x14e42bc8047118d 0x6462538b62808f))) (q (q (w 0x102a0ecc1410e91 0x8f618c898d0046 0x77a0ecc9d103b1 0x27a20efc2e3042a) (w 0x16429b81770c86 0x11c0a48849101e 0x208424c87a10f76 0x1d240ec883d003e)) (q (w 0x88404c404793a2 0x123424e8b0c83b3 0x13d429e89208443 0x124425187c28537) (w 0xb8e0fc81d08587 0x1c1c1b2c13f0fa9 0x1c1c3c04369808e 0xa9c0c189c8871f)))) (q (q (q (w 0x52431e822706fe 0x20841c785450932 0xda400f840d0e0e 0x7840e84149808e) (w 0xc7e1c4831e8307 0x9321b4c23f04d5 0x17f43a442318462 0x93a023c0470292)) (q (w 0x129c14b4149860a 0x83610681aa852f 0xc54005800d05e5 0x432343158632) (w 0x2245ff81de8003 0x1024154812f03d6 0x129c0c8860b0b9a 0x7c41087670552))) (q (q (w 0xd9402380b3015e 0xaa434c40478f76 0x11e4e880468113 0x21020c8c44113ed) (w 0xf7c20a41df8282 0x18fc06041eb897e 0x1d22060c1b50c46 0x1ea21bfc9d1008e)) (q (w 0x1c00682f705e6 0x18cc30683cb0016 0x110c24c88c309de 0x29e21cac37f071f) (w 0xe6e0bb8737015e 0xef639b874f04a5 0x20f21becbff06f9 0x199c1294395872a))))) (q (q (q (q (w 0x45402480af0356 0x28d41ca43d78232 0xac3b9439586fe 0x7c1ca88208057) (w 0x7c1ca88171436 0x21a4305439586fe 0x73a1fdc27d050a 0x21242b7816b063a)) (q (w 0x2da218ecba5110a 0x15e4187854d1732 0x12441f284028803 0x24ac1d385b68823) (w 0x16040ee82c30b36 0x3ac2f5885b154a 0x105657b84188827 0x13dc15982730dad))) (q (q (w 0x12441f28ba517c6 0x21242e386148567 0x12442c48ba5063a 0x73420984d71312) (w 0x10343d0853502c2 0x1f541fd824309ba 0x58642984b90bd6 0x135a145c28b0f75)) (q (w 0x16da159cabb0566 0xaca18ec58103ba 0x12442ce860b052e 0xa5e2f584d71312) (w 0xe4c0e785c71275 0xace36486bf0c72 0x98c13281851301 0x105e09a87628827)))) (q (q (q (w 0x107e527899f131d 0x1c7211ac5190469 0x17342b7840905f6 0x171451686068813) (w 0x12641cd81cf0b9a 0x182a1cdc16b0d82 0xe6c13e8b470812 0x1b0424c8177015e)) (q (w 0xadc1c88aaa8737 0x10265b782528723 0x10345f1885b052d 0x112e2658a32852f) (w 0x6021cdc8e10735 0xa8c11c8aa112ee 0xf161e287228547 0x17544ad80270fd5))) (q (q (w 0x364221889d15fa 0xc14280445d8932 0x272416e416d82da 0x11a605080e285bb) (w 0x227a14bca61052d 0x181c2bf8b0d0996 0x8862f58ab50442 0x2f3a106c0570419)) (q (w 0x5de0bb8607015e 0xcc2241c13b0ea9 0xcc615d80e9030a 0x1ba210cc21903a1) (w 0x111c5b444918d62 0x128e0f381d08943 0x164a25fc1410e65 0x145c28d86e5030e)))))) (q (q (q (q (q (w 0x61e1f0840f0c5e 0xf862b182b7109d 0x293c32c81f115dd 0xd720f8c3e1056e) (w 0x25ba1aec555061e 0x16fc432440f8656 0x1c141c989b3098e 0x135e06b8b608987)) (q (w 0xee1b1803b06b1 0x1a018c0530061 0x6ba029c3bf0792 0x2a420d7c32b08b2) (w 0x20ec3ea4459832a 0x58407544fd9752 0xcc420c40eb85b2 0xe4c4f8887507f6))) (q (q (w 0xcac29986bf0566 0x1c244d941618972 0x14cc30381770bc6 0x5dc25381a282ef) (w 0x140436582fb0ade 0x13cc075886302c2 0x1e84429853302d6 0x58626186be81d7)) (q (w 0x203c42480eb0f75 0x3ae27e8997107a 0x3ae0758ba90abd 0xace075883b097d) (w 0xace159883b0f95 0x1cc4198c1410f65 0xe4c48081ae87f7 0x130e0a382b2835f)))) (q (q (q (w 0x52c3af84a7052d 0xb6407584c30e7e 0x56439742978566 0x54e0a9872a8987) (w 0x15bc17d8177094e 0x5ac0b086cb0a02 0x14d43a0874d09e6 0x5643a141618282)) (q (w 0x1cfa0b0c4c302c2 0xa5c0b08177827e 0x1ce20b0c0eb0566 0x584075880502b2) (w 0x3ae07583fb0566 0x3ac1c789cf0e91 0xa5e4e787a082c3 0x19ec36682170721))) (q (q (w 0x157c3ea839b05ba 0x14d419584991092 0x3ac14b89cf027e 0x273c429416182c2) (w 0x203a0b0c0eb02c2 0x3ac0b08297939e 0x5844e787ba82c3 0x1dfc0d140eb81d6)) (q (w 0x3ac41e89930faa 0x8d40a9873e82c3 0x3ac3bf81611752 0x20f40a6876682a7) (w 0x8d409f81528347 0x1d220a9c0eb02c2 0x5860a980eb08ba 0x1cb40b082a306c9))))) (q (q (q (q (w 0x273c07581530932 0x51c3ea40eb82a6 0x3ac4e8883d1076 0x54c0c880ea82a7) (w 0x6461b2874882c3 0x1ae40a98161071e 0x1264075838f06fe 0x25640e840eb82a6)) (q (w 0x17c42f98ac10a4a 0x1654532861b0b96 0x171c4784153859e 0x5ac29b8301049e) (w 0x93e20d8904846b 0xa8e2ed89e10a8d 0xfe2159c59714d1 0x240c2b242dd924a))) (q (q (w 0x158c299816b111e 0x217423a80c086cb 0x3060da86290d12 0xdfe20584d70805) (w 0x298a149c29314a9 0x13a21c8c0bb16ae 0x4f438d439b891a 0xa9c58443fb827e)) (q (w 0x1ebc00f87b0854f 0x108619a84208837 0x108222ec3011539 0x2c32210c4cd0866) (w 0x2db2246cac5003e 0xf2c5dc4499899a 0xe6e264839a8987 0x135e57d8147102d)))) (q (q (q (w 0x7444af82730a3d 0x1dd417282e103ba 0x4ec40b44fd859e 0x1f1c4a8875b15f6) (w 0x295226bc4d709ff 0x140e3d582e5047e 0xb3c4dd82b9121a 0x143657388008a0b)) (q (w 0x59c0e7816d1665 0x13cc32686650d7e 0x2dc0a441678a62 0x24bc1d085c7030e) (w 0xe4c48089c10832 0x5ac20f818902ce 0xa1c2fe879300b2 0x135c39d881d0fbe))) (q (q (w 0xcac29884f30c22 0x2de40c82211046 0x2dc3e389510a09 0x2de11085110486) (w 0x264c0a4c13f0f8d 0x135c39d80b70f5e 0x2de26b873b01da 0x206a0b3c29505c1)) (q (w 0x2de05b816d93a2 0x1cec05b8141102d 0x162423940b789ae 0xadc0d58aab0d96) (w 0x2404312867f142e 0xa4412986650cd6 0x14dc02c816b0166 0x131c20941878656)))))))) (q (q (q (q (q (q (q (w 0x8e4072829f17fe 0x20643ad81870f5e 0x67c05b88250e76 0x20ec41189d11036) (w 0x1cec0a4895109ae 0x17f43c940b789ae 0x10d45c640b7816e 0x61e2ac88fc8293)) (q (w 0x6ae11a85c306e1 0x3f40f68b110849 0xd32110c43107c6 0x1bc214fcaed0652) (w 0x2c434d43298286 0xf1e24b83c68743 0x102a0d5c0b90355 0x122c274441f8936))) (q (q (w 0x1641aa44738992 0x116c2e7826486ab 0x297c1704265859e 0x107a282c61f05ca) (w 0x13245bb441f8886 0x147e0c981b88a33 0x2892290c0d7080d 0x14ae11c8a530086)) (q (w 0xe4229dc0f917e5 0x1a0c1fa43918522 0x6ba29ec8ab0d82 0xaca025c04f0096) (w 0x152c4ae404f867e 0x14fe1878b60835f 0x77e3a689cf03bd 0xea604e83a90129)))) (q (q (q (w 0x218a10ac2150529 0x14fc5b441df83be 0x14e0298362852b 0x20944318ba903bd) (w 0x203411f81d083bf 0x11841d583148a7f 0x109e1f18427084a 0x49a2a1c49716f5)) (q (w 0x94a2a3c0a1014e 0x482059c0b30522 0x1546097846588ca 0x4ba2afc3e715b1) (w 0x2e5a094c12904ea 0x89c0dd42758992 0xc4618885208377 0x107a290c4930809))) (q (q (w 0x28c17a441f81a6 0xdd425745658046 0xcd4003456986d6 0xafc3db43358676) (w 0x113c58a433b8f6a 0xdbc24f80848aef 0x8161028090810b 0x155c3db82bf0f59)) (q (w 0x80c0e8436f8a82 0x16164e2841a8407 0x1d4c0a68af50e61 0xfc456d841a8b27) (w 0x1eb22ccc7ad0f7a 0x16662cc87af1246 0x5864e185fd02c1 0x103420d85990692))))) (q (q (q (q (w 0xc071441b8f7a 0x106c2c987b08b33 0x18d40ab87188b27 0x164c09187a70922) (w 0x1ec421e87310f7a 0x10f439881590836 0x146a20dc41b0f62 0x124627985350da6)) (q (w 0x161220dc41b0bb9 0x106c3d987bd07e2 0x16144e787ae8b0b 0xdba20dc41b0f66) (w 0x273c3a987af090a 0x152c3c487b512a2 0x27143d8841b0ab2 0x7a4101436f8bb6))) (q (q (w 0x80e13885bb0b72 0x1cc22c2c2cf1395 0x16a417245938282 0x14c43ff459d8bb6) (w 0x169645c80c90f6a 0xcee4e189d10675 0x169e2ed85a915a9 0x164a2d5c5dd0f75)) (q (w 0x11242c945ad917a 0x1d4a2c9c7bb0b56 0x1ffa2d7c14d12a2 0x1cc421e87b1057e) (w 0x11e44e187b50b5e 0x1eec20d85930f5e 0x16b460c87890b56 0xdbc3d945938b56)))) (q (q (q (w 0x18d21b7c7bb0b26 0xda210ac975042a 0x119c2eb43698592 0x28e05080a30846) (w 0x118c21380a90bad 0xf8c0518405080e 0x15ec4a040a989ea 0x2a2213c3150847)) (q (w 0xecc10240a9800a 0x1b60368b0e840b 0xece2cd84d51255 0x1fc422e838703ad) (w 0x14e402741d78d82 0x12ec1db84de809f 0xede1a08424870f 0x119e12080ff04cd))) (q (q (w 0xd76032833906b9 0x1a2225dc22b0ad9 0x12dc2c588650ace 0x137e06b8a6c89ab) (w 0x166200ec0d70039 0x17ac44f45678012 0x164e55f84048adb 0x166600280cf0109)) (q (w 0x16ae07c80f50d5d 0xb8e13881dd05c5 0x13520f8c51103e1 0x106418283df154e) (w 0x1b3c17f850110ca 0x1c2438586c10d4e 0xfbc19584f3096e 0xc1400945af8a62)))))) (q (q (q (q (q (w 0xbfc01783df09aa 0x293c43282b70832 0x12dc19585af0a62 0x19f435387090d82) (w 0x4e279870b0d9e 0x1454017c98b1129 0x9b411b42b78d4e 0x18041248015013e)) (q (w 0x11e419983f90d0e 0x225428b83d910e2 0x22ac25b85e5036a 0x1b3c353870910f2) (w 0xba00ac70b056e 0x91411b402f8a26 0x1804184809f04da 0xccc28083f90d0e))) (q (q (w 0x541ec887108f2 0xadc01788950a2e 0x22ac25b85e5036a 0x1a9c38488790d82) (w 0x56279870b0d9e 0x9141848125017d 0x1a1c1fa8601013e 0x21c423c833307f2)) (q (w 0x22ac44a851b07b2 0x1b3c353870910f2 0x13ea017c4f30e16 0xbc44a83d908f2) (w 0x22ac25b85e5002a 0x4a00ac70910f2 0x6d4288801507c2 0x1fca00ac70b0d9e)))) (q (q (q (w 0x9c412c402f867a 0x2ac435409f8472 0x21aa04fc0a5013e 0x9dc13c88dd0142) (w 0x8e427a809f0bae 0x66458e81d0813f 0x1bfa055c09f09ea 0x97205fc0ab0472)) (q (w 0x4960bd850903d2 0x27c05580bf01de 0x290204fc23909ea 0x2ae0be83130c6e) (w 0x9431b802f05e5 0x13d40bd81250a16 0x307a012c09f0472 0x2fe11c84f50336))) (q (q (w 0x2fc077c5db0fed 0x8e427a80ab013e 0xc544aa800a8157 0x9ac13c85d707ca) (w 0x8e42918343008a 0x13d45608b1d03a2 0xbca05fc5970156 0x3ba092c50b131a)) (q (w 0x8de092817b82fa 0x27c05f85290336 0x49205fc0ab09ea 0x14940cd82f502fa) (w 0x2ac04f84f50a4e 0xbc18980ee8157 0x27c27a80ab017e 0x13d404f8236805f))))) (q (q (q (q (w 0x2fe1a087f28157 0xbcc18b8597000d 0x3bc0bd850a81df 0x66401281d10bea) (w 0x27c11c85290a4a 0x13d401780bf0156 0x1c2fa838281df 0xbd40be850b062e)) (q (w 0x2ac04f8239004a 0x3bc19f84f5017e 0x28f2012c539005e 0xbe11c89790ff6) (w 0x27e3c9801f0f29 0x141a055c1430e45 0x7c41740bf862a 0x124c2b340ef9042))) (q (q (w 0x4961f284070806 0x10920bdc23f11bd 0x5f63c387e3068a 0xa2416d81d50bfd) (w 0x21bc0f98ade8333 0x122c24b87c28337 0x8de21f88b283e7 0x1462122c5390565)) (q (w 0x14042424987d2 0x9b629a840e810b 0x14f2101c2e30405 0x16402542778602) (w 0x9e618684228097 0x472144c5f10895 0x216c5c9411d8482 0xbd417b868c8567)))) (q (q (q (w 0x20a400f8818856f 0xbfe2c1839685c7 0xc16002800900f5 0x2de218ac0cb170d) (w 0xf5455e43178a96 0xcf626689b48667 0x24ba1a0c55716f1 0xdc21a1c3d9114a)) (q (w 0x17f43d1438387b2 0x101e29b8be087c3 0x103e11a85c511d5 0xba1fec5c307f9) (w 0x140018a9b0206 0x2bc05a8b1b04b2 0x108e20d82390e96 0x9b4212c9d110a9))) (q (q (w 0x108c1c1869d0cfe 0x20440cf884b14e6 0x20c457d874b07c2 0x108e2208823086a) (w 0x96454d813f0fad 0x190408480af016a 0x21545f6892f0726 0x106c11c8423004a)) (q (w 0x1d2c1f0881100b2 0x10d441883d915f6 0xd5202cc4411046 0x3b41ec892f1102) (w 0x20c41f08855016b 0x208c57d874b086a 0x1644088b350882 0x29cc0b5840e8213))))))) (q (q (q (q (q (q (w 0x16405c81091096 0x1104418882307b2 0x2bec3a583e1086a 0x171432840599022) (w 0x5ac0d582350d42 0x1642ee41098172 0x6ae48589f280b3 0x23aa02cc9f500b1)) (q (w 0x122c59f435591d2 0x16443043e187ca 0x108e5be8860881f 0x1da423d82bf0849) (w 0x20fc5aa89511022 0x270c42587a3081e 0x103425687d710c2 0x1096430840f07e2))) (q (q (w 0x24e407481630ded 0x11ec3b480d1005e 0x21544088455057e 0x17744e8884b0aae) (w 0xfc420689c30bb6 0xb643d1840f107e 0x112e430841b084a 0x1a942c5846d03ad)) (q (w 0x13cc4328615057e 0x15042a588551096 0x1e8c43083d90ff2 0x103c41f84b70846) (w 0x20fc0ac874a83af 0x155c4ce8425081e 0x176c430442390c2 0x1fc01c8094884b)))) (q (q (q (w 0x7c224bc03f044a 0x11dc1c9890110ce 0x9fc15f86bf08da 0x152c0eb88551096) (w 0x108c40884250a82 0x20fc1ec87f90896 0x17f43d18861081e 0x17544ff41d790c2)) (q (w 0x45408d88f709be 0xf94245889c881f 0x103e06c840e8847 0x103e207844910c1) (w 0xfe41ed83dd128d 0x2bd441843db87fe 0x2184207882303ae 0x27ac52a82e687bb))) (q (q (w 0x4fc3e484f90542 0xa860cf81090f62 0xa8615081350eb9 0x862177c54d05dd) (w 0xf641574219844a 0xdbc09f87a6855f 0x12aa1b7cafb0e62 0x2482207c36b06ea)) (q (w 0x10962e88b610036 0x106c23c833b0f59 0x11243d7836f0f66 0xcee2ee843d0f62) (w 0x1ebc19d85a50f11 0x177421e84490f62 0xdbc198433b8f5a 0x16b2198c33b0e62))))) (q (q (q (q (w 0x1ecc2ee83310692 0x33c1ad433186de 0xd6e04080988677 0x139a198c3310f75) (w 0xa4c172436f8936 0x13444f6429385c2 0x112e2688c088837 0x2052236c9710661)) (q (w 0x10ac23942a18542 0x11de23d882288e7 0xeda0fcc1f91495 0x2d5440943b781f6) (w 0x22444c983668957 0xe42256c45112a2 0x21c407488d1045e 0xcc448d84ab0972))) (q (q (w 0x23ec1c987011326 0x1d6425683f90d2e 0x11e422883d912a2 0x225c476801f03ae) (w 0x5443743919122 0xe442ee44ab896e 0x12b60a088048723 0x12e641881d71045)) (q (w 0x60a26ac9930661 0xd5c48b818703fa 0xb9417382710406 0x60e2ab8227114e) (w 0x29f20c3c5e51111 0x80c1e98bff054a 0x7f62ab82e505ce 0xb8413989d10f55)))) (q (q (q (w 0x7f410b8a550592 0x4ec3ac41838306 0x140a0c1c18312a2 0x226445b41fd8572) (w 0x27440fe42038e72 0x25444dd890d059e 0x90c57388131506 0x2e44ef41fd89aa)) (q (w 0x1e440b580b2842f 0x16ec51885b28167 0x2cc11385590e0e 0x22bc350856f0c72) (w 0x10d440183d914c6 0xae440085e50bba 0x273c40888070eb2 0x20ec4e189511376))) (q (q (w 0x7f43088ae7100a 0x135412181830406 0xce41ac40b38722 0x13b423084ee8307) (w 0xe401b826883fb 0x276c13a83348407 0x2d6207fc43301fe 0x7845ff42718992)) (q (w 0x23040ca82e50376 0x49a0ddc2270a8a 0xb2615282738aa2 0xcc20a9c4fd02a5) (w 0x90405643359586 0x11e423f875a815b 0xd5e26b873a8673 0x20fa1cdc4350735)))))) (q (q (q (q (q (w 0x2dc40044df80b2 0x13d61e684ee816f 0x1f120b9c2c502e5 0x13ee3e687c70212) (w 0xef60b588e10779 0x1d8227ec2d50d89 0xd52280c7590212 0x1caa11ac2350b86)) (q (w 0x13ec39945038a02 0x2de05b881489f7 0x285c33683fd129d 0xa4405d88f904a6) (w 0x6aa1fec48502d6 0x11ac27741ab879e 0xf3c31c8703129a 0x1f942774509850e))) (q (q (w 0x5ac11a41fd83fa 0x161a11ac3010a6e 0x17417b451183d2 0x100a19dc1130676) (w 0x19ea289c3e3085e 0x148213bc9dd04ee 0x964198451587ca 0x146600382f684b3)) (q (w 0x1f22150c2a11051 0x1462290c7cb086a 0x2cc3e245198016 0x149624d87548a47) (w 0x1e2a293c49b0629 0x14a63978951027e 0x2cba27ac49f09e9 0x272c38b40eb81d6)))) (q (q (q (w 0x4c43782bb02a2 0x1e743c68795132a 0x27443cd85a70f4a 0x50439740138166) (w 0x1e64009853d95ea 0x4e3a887971386 0x13e43d1834901d5 0x14f404f40eb8166)) (q (w 0xcbc3d1879701d6 0x27c4a88012813f 0x27e18f84028027 0x3ae09a89510ea1) (w 0x4c0758afb0e5d 0xdfa075c7a10027 0xcc218fc447061e 0x51c3c540df81be))) (q (q (w 0x34419840138026 0xcbe435833081a3 0xcc2155c2ab0661 0x96c198417182e2) (w 0x36606c833084b7 0xcc212ec25d0661 0x21b4198425f84be 0x38e12180e286ff)) (q (w 0xcc206dc0db0661 0x33419840c5818a 0x35606a8330819b 0xcc2070c0e10661) (w 0x8ec19842398472 0x5fe121817e8477 0xcc229ec9690661 0x294c19842998532))))) (q (q (q (q (w 0x15464bc83308a83 0xcc22c3ca3d0661 0x292419845a59402 0x16be4ff83308b5b) (w 0xcc215cc2430571 0x223419845bd8ede 0x170e52683308b7f 0xcc22e3ca5d0661)) (q (w 0x29fc19845c994f6 0x174e5c183308b9b 0xcc2130c2610661 0x1fac19845d5937e) (w 0xad612182b48baf 0xcc22ecc24316c1 0x252c19845e3976e 0x73612181cc8bd3))) (q (q (w 0xcc22f5c79f0661 0x30bc19845ed903e 0x17d61218b668be7 0xcc2302cbf10661) (w 0x15741984609919a 0x39607283308abb 0xd9a0f7c1ef0661 0xc4c19843678486)) (q (w 0x11e12180468627 0xe5202dc05b0661 0x116419843958486 0xa8e151833088b3) (w 0x4a2234c24308d1 0xb5c19841298486 0x14ee29d833085af 0xcc22afc55f0661)))) (q (q (q (w 0x94198452b8a56 0xbe0178330804b 0x159a092c2430249 0x108c19845678486) (w 0xf761ee83308847 0xcc2212c2430849 0xa4c198460b92ce 0xa5612182948527)) (q (w 0x2082121c243063d 0xbbc1b0416d82da 0x59a177c3cf1186 0x33c014431f8cee) (w 0x33e0b282528053 0x15ec2dd83890a1d 0xcc6304845882cb 0xa640fb81ff0135))) (q (q (w 0xd861c587c283ef 0x123c5ad438988c2 0x1b0c50244598996 0xf8c11b4461953a) (w 0x2b1c5a887f6846f 0x10ce4e7843307c6 0x3fe219823701fd 0xd040f983e30841)) (q (w 0x7c0eb40ff81fe 0x1624163861683af 0x88c3d085b30ee6 0x5d42b7853903a6) (w 0x179407488af06fa 0x103443189df1672 0x18e405d87f510b2 0x1a5c38283930d42))))))))) (q (q (q (q (q (q (q (q (w 0xa4424283d914c6 0x2194429815303ae 0x298c34b83930692 0x75c4a8876707b2) (w 0xb3c282845a82a7 0x12c4263886302eb 0x1e820a9c4d502a6 0x28743b3869f121a)) (q (w 0xfdc0dd8a6a846f 0x121434f80bb0f42 0x75c18089510ece 0x8dc43184c707b2) (w 0xf640a9884909aa 0x2544342415383ae 0x25443b341bb8e92 0xb1e41d8860846f))) (q (q (w 0x1e41e6808303b1 0x2dc4048817d0f86 0xfac21b82750232 0x90440681c9038e) (w 0x299a041c0fd0fee 0x20c41e81151632 0xd844c8417d81fa 0x26420ecc1c70122)) (q (w 0xcfc21483a70762 0x2b403f812f03b2 0xfac07e810f00f2 0x2c6408840ad8fee) (w 0x1d9c15280ad03b3 0x5f4041883d0276 0x20340e38467033a 0x88c07e87f70482)))) (q (q (q (w 0x1fdc1208349101a 0x20c41e851d01fa 0x51439440838692 0x10dc41e805d015b) (w 0x5bc1c4812a80bb 0x2741d480410852 0x1ca4542807f012a 0x2ffc152805d028a)) (q (w 0x3f41b4824f04d2 0x296c21b883d0012 0x2a1454740098106 0x14fc0a281c90e52) (w 0x2401f8039032e 0x10dc41e813b0ece 0x2607e808314b6 0xc7a020c1c90591))) (q (q (w 0x44400b804117fe 0x299c00180051632 0x3f450c8437107a 0x22ac16e40098012) (w 0x24417401791c2 0x23cc277400982a6 0x153428340419412 0x14a02ec30d0af6)) (q (w 0x2bec41740538a9a 0x25650b8ae28107 0x4ae0418147104d 0x54e4178ba91029) (w 0x1f24170826105cd 0xb34149416f8256 0x5be3e4816f08da 0xa44315417d8256))))) (q (q (q (q (w 0x20c2111c0bb08f6 0x5f40a982231076 0x4ac3e48083104e 0x4ac4a887c88107) (w 0x20ba041c0830eba 0x12820a9c7c90b4e 0x111c3c7417d81a6 0x90a111c34b00da)) (q (w 0xefc28c42438a9a 0xf94111824f8716 0x1462121c2430696 0x22b41af838d074a) (w 0x1744223830f0aaa 0x88c1a5806d07ca 0x93c2e9406d8486 0xd2c1f2822300da))) (q (q (w 0x88e533883c80db 0xd8c1ac806305e9 0x5f43fe822280c7 0xc442a68063079e) (w 0xc3c1a5844700da 0x4b42bc80be80c7 0x544394406d895e 0x2fe1e989230ece)) (q (w 0xf3c05f88a71079 0xf945b4801900ee 0xf3c1e983bf00da 0xc3c1af83590716) (w 0x13b203bc54d00c6 0x2da205fc3cf15f2 0xc3c0378019084a 0x4b60d9817e80df)))) (q (q (q (w 0x18c4ae81a30e91 0xd1a07fc0ff0a9a 0x15a20a8c36b04f2 0x1dc05fc347017e) (w 0x15945a7417d81fe 0x1b41f2846316d2 0x15340be833703e6 0x54607f807702a2)) (q (w 0x1e145c8812d0b69 0x11c5658023075a 0x104420085790586 0x1dc2a6830f02a2) (w 0x3fc41780630e92 0xa6c43e80be8047 0x3fc03b830f0046 0x10b425740239246))) (q (q (w 0xa542e8806500ba 0x159c0928b690802 0x18c18780230006 0x8f407140238a9a) (w 0x100c20585d107ce 0x1534031830f0046 0x1945c0800a8047 0xf942ec82f700ba)) (q (w 0x100c06e83150ba2 0x11e011854d061e 0x176417b83bf06b9 0x153418783e70a32) (w 0x2c1df818280bb 0x32c49187f680ef 0x124c03b805d16d2 0x15340118047094a)))))) (q (q (q (q (q (w 0x1bc029405d861e 0x8c023849300ba 0xdca011c54d061e 0x174428c80770626) (w 0x37c45f8b690a2a 0xc3c011855f0a9a 0x100c1e7806c808f 0xdb41b982f706b2)) (q (w 0x8c2af854d05ea 0xea029c047061e 0x16fa02ec0770792 0x14a036c3130ba2) (w 0x8c036830f00ba 0x29f439140538a9a 0x18c2ef8749027a 0xec1e983e1008e))) (q (q (w 0x157c036805306f2 0x8e187854d0046 0x146201dc85b0c35 0x2252023c3e707ca) (w 0x20f41f883490282 0x8e0118445087e 0x1c141c984b71161 0x1e5c00987a080a7)) (q (w 0x176075878a8027 0x2c1a031cafb0f41 0x9241a2406d886e 0xd32037c43513b2) (w 0x75a03bc2fd0772 0xdd403740bf8b82 0xe841ed406f93a2 0x3762fd83fe8197)))) (q (q (q (w 0x4c3d08afb0a51 0x4e031801281d7 0x1d44009814b0e5d 0x238a009c05d01d6) (w 0x2cc4417405d893a 0xe3c0774063901e 0x3fe26487c281d7 0x49656b85f50e75)) (q (w 0xc0429880950d39 0x182413140959696 0x22542ee412d8472 0x1cf4255873e827b) (w 0x23642ee89cf0e86 0x1d3415d874913a2 0x1d0441d874b059e 0x5f64e1874882a3))) (q (q (w 0xcac1fb415182a2 0x1d0c0a4873d098e 0xff4009414993a2 0x121418085f50292) (w 0x17f407241498e56 0x2cc4a8814908da 0x1d243a0873b13a2 0x4ec4a8872a81cb)) (q (w 0x5440be80e50e7e 0xb343a6883b0e96 0x7a409340e5859e 0x81409080190b6e) (w 0x27401a830500f6 0x11641ea807f1322 0x51c09c873f0e56 0x12640fe40198432))))) (q (q (q (q (w 0x1cea090c3d5086a 0x110444c886507b2 0x1c2c23586a707da 0x1cf42638a751116) (w 0x27443a1873f0242 0x14c422e41218e92 0xce423b87688293 0x20bc4d0882082a3)) (q (w 0x196a0bec4370886 0xa820c1c3d9050e 0x152c2ab8803139e 0x68e2fe80130bb6) (w 0x209a0d9c0830e7a 0x20c39e81b302b2 0x7f62fe801282b3 0x88e0ac86990f91))) (q (q (w 0xaa411ec14d0eb9 0x209c0ac87c90446 0x88e041873d0366 0x1cf40d9823d104d) (w 0x270c15041b38106 0x4c0d984a7047b 0x1f2405982230bfa 0x566041873d02b2)) (q (w 0x20ca019c033069d 0x704009415382a6 0x88e11380128367 0x1fda113c5e90e51) (w 0x9da07bc0f701f6 0x9ea121c5370602 0x173c12c423b8476 0x93e2a980128493)))) (q (q (q (w 0x4a130c3571041 0x1564009406180c2 0x274409d825684eb 0x9de2d48b7484af) (w 0x274412b89510ec5 0x9e64a8876084af 0x6dc25880e904c9 0x9ee4e1827912e6)) (q (w 0x9ec05d83251399 0x95c1ec84d508f2 0x12c4132427b8722 0x1a5c074839310ca) (w 0x2ec24289cd13fa 0xe4412b83d909aa 0x99625e801284af 0x2b52149c9510ebd))) (q (q (w 0x9ec12b829304ee 0x9de57d829284af 0x1dac25b897314e1 0x25444e887630eb2) (w 0x2d5413b847904ae 0x9ee57d884084ef 0x26da149c9c31069 0x135412b827b0bca)) (q (w 0x15c422e427b84ee 0x12cc426853103e2 0x6d41c888651386 0x1a7450b8901020a) (w 0x1c0448d885710ce 0xe4c12b89d111f6 0x135413b89490d2e 0x90a12bc27b07b2))))))) (q (q (q (q (q (q (w 0x127c261424382d6 0x9ee57a808284ef 0x75c13d425784ae 0x95e5d484d704ae) (w 0x46213dc57d0b6d 0x3ee12382b701f6 0xa620dec1bd0025 0x91e11c8263031e)) (q (w 0x13445dd83cd06b5 0x8040ff861f0996 0x8e41358b43033a 0x7fc16a8ad283ff) (w 0x29620ffc72b0472 0xaac03f853d03b6 0x2a0edc23910b6 0x47c5ae83d5127e))) (q (q (w 0x125c4af81d10476 0xe401f81970532 0x8e40ff81db04d6 0xb4c00c411f8e56) (w 0x1d242e389f510b6 0x51c39f81430e26 0x1fc2a382728033 0x7da0cbc1c90556)) (q (w 0x98c12c8a4509c6 0x1d2442d82390bba 0xd244f7874883b7 0xccc14c407b80f6) (w 0x1ec03e801b04ba 0x65c39f823903b6 0x257c0478bba8037 0x133c310807b8be2)))) (q (q (q (w 0x1882047c9d5010a 0x29c56e807b01ce 0x6c102808f0dd6 0x47c00c8605032e) (w 0x4e439581470e7e 0x8ea00cc1430e26 0x9240e886eb014e 0x91c0c7819706fe)) (q (w 0x1814304812d065e 0x5c428f401b8e56 0x17c131885b043a 0x1c4c00c801b0326) (w 0x6611c81390286 0x3243ae80fd1451 0x14bc09c875b0ebe 0x5c40e085d70aba))) (q (q (w 0x1c411c81c7043a 0x8a44dc8a4a8037 0x17e03886ed06e6 0x17c03dc0d50c15) (w 0x216c2d2826301ea 0x14ec0a382390036 0x314017401b8032 0xb6403d832901ea)) (q (w 0x6e00c801b0a76 0x16aa02fc2270fed 0x3e400787dd083e 0x177402f407b81ea) (w 0x20a047c0f501f2 0xa2073c01901fa 0x21437b831b02c6 0x214c0f788971092))))) (q (q (q (q (w 0x39c3fb87291042 0x434227844d0ece 0x50c04784430216 0x3e407481470272) (w 0x1eaa014c01901ea 0x216c5078263134e 0x34403e819700ce 0xa43af87230dda)) (q (w 0x50c11c80f901ea 0x51c00c801b0272 0x1d7c22787668053 0xe44d6811101a2) (w 0xa42d685ed033a 0x51c00c801b0272 0x6e25884128033 0xea00cc13f0031))) (q (q (w 0x49c1248af30392 0x13f42ae829903c6 0xa6012823901a2 0xee04383cb05fd) (w 0xaac57988c50fd9 0x172c42d82d30c32 0x10c022852d145e 0x165414480290206)) (q (w 0x175430540298032 0x8e4558854512d6 0xa600c8029032a 0x216c14c887304bd) (w 0xfec5cf404385aa 0x132c268800d15ba 0x173414c85a10c3e 0x3d405383310086)))) (q (q (q (w 0xb6411c80290142 0x1caa014c019004a 0x114a021c139027e 0xa400c804593a2) (w 0x644e88b008053 0xa601480fd00fb 0x3f4042c14702ed 0x23e0148084810f)) (q (w 0x49c55782d308c9 0x172420781e31532 0xa642e1855d0492 0x17ac06884fd0662) (w 0x9411c808f01ea 0x9601480870032 0x9401481470709 0xa60a380aa804b))) (q (q (w 0x114043c0d1005d 0xb6400c802500fa 0x31409c800e8033 0x113c229402581aa) (w 0x3c0338714808b 0x46c07a81390286 0x99a007c115162e 0x3640128549135a)) (q (w 0x3e11c8045001e 0x6416c80d10b0d 0x50c02f4025801e 0x3e407a810d15f6) (w 0x5f44314025804a 0x44408d80e9089e 0x17ac06883dd004a 0x205a007c019001e)))))) (q (q (q (q (q (w 0x137c2248a5107b2 0x1d7c41e88410bd6 0x3c00c8139028e 0x9607e812b01d2) (w 0x17a2022c1470dd9 0x3d40228029004a 0x17ca012c00f01f2 0x4e40a3875f01a2)) (q (w 0x3e00c800f004a 0x26840eb4025810a 0x96430281010e7a 0x48c09f874d04c2) (w 0xa6411c85c301d2 0x482014c00f0032 0x16c12c805904fa 0x137409182390c0a))) (q (q (w 0x7e40144045858a 0x11401e80370b8e 0x9409f874d1602 0x2e7a014c019001e) (w 0xa609f8029001e 0xde007813f173d 0xf5404d89c31379 0xe401f81930a7a)) (q (w 0x16b406d86050532 0x8e43a485f304ce 0x94091800f0032 0x10c09f80370052) (w 0x270c3fb400f801e 0xdcc5d487c28033 0x582012c36d06f2 0xdcc1bc87c3088a)))) (q (q (q (w 0x1f0c2ee86bd06da 0xa61b9837906da 0x2a3401bc1410dd9 0x9437580290dc6) (w 0x4a012c2f30d7a 0x271401b40298ab6 0x123457a86eb0073 0xdcc1b68379004a)) (q (w 0xdac21340258d7a 0xfe21f83c6807b 0x28a021c2d115c1 0x158c4504045814a) (w 0x16e2b0866280b3 0x2eb2002c0050041 0x13cc0db81490bf2 0x19fc15880130192))) (q (q (w 0x2b8c1a186a90da2 0xf6449786a50d82 0x8618081d70a62 0x4a02fc21b0025) (w 0x5c40094067843e 0x23e108801280fb 0x4a04dc54f0025 0x84c00940a18a8a)) (q (w 0x1c603880128147 0x4a03ac0750025 0x194009406b80d6 0x2960d8801280cb) (w 0x4a053c18f0025 0x5e400940ab832a 0x3260d68012818b 0x4a06ac1930025))))) (q (q (q (q (w 0x6fc00940db8372 0x39e0cf819c8027 0x5fa080c19f0301 0x67c116410b833e) (w 0x1e60cf8078821b 0x42a012c0250fed 0x47e283850b03ca 0x1fc2090c2230025)) (q (w 0x49e2798a4f1206 0x1782083c169020d 0x1dc0f8412d84ea 0x5860fe87f680ef) (w 0x11e415f89c30d21 0x1b8c37686930d5e 0x10f422784510892 0x1fdc4e886e7004a))) (q (q (w 0x177c3fb417182c2 0x2bd43fb417782e2 0x2bec23c86ec82f3 0x1abc0bc86e3057e) (w 0x1b9c179802505ae 0x1a440b089d105ee 0x5dc2ab86930a96 0x308437641798fee)) (q (w 0xd5423c80e9015e 0xc041ec82bf0042 0x27443738ba90d5e 0x942ab86930a5e) (w 0x1a440b0817902d6 0x5863fb81770a96 0x5c40b082b70255 0x4ae3fb82570d6a)))) (q (q (q (w 0x2e9c0b0cb790dd9 0x9405985570d6a 0x1fdc349812b0dd6 0x5c609586eb0212) (w 0x1a443fb854b023d 0x47e17c82f302e2 0xc040a480dd06f5 0x37636088ab0172)) (q (w 0x1240a48a2106a5 0x58c34e81b3142e 0x37404a8b4b0cf6 0x88c05985310602) (w 0x945d384790d6a 0x9d409586eb0172 0x1a440b089d10dce 0x1fdc08f82750032))) (q (q (w 0x6446c86ae8033 0x273c3fb40198fee 0x81c2038222823f 0x4ac0a086ea8293) (w 0x8208fc11f0dda 0x1bac4e1869101da 0x1abc00c86e30256 0x2cc4e886e7023e)) (q (w 0x1a5c0258c1482c3 0x13cc18080dd0656 0x1a4434985310706 0x2e9c37689c313ea) (w 0x274437381610d6a 0x1abc05c802505d2 0x1bac00c86e3023e 0x124200cc7f70256)))))))) (q (q (q (q (q (q (q (w 0x1a441808021142a 0x1bac00c82391386 0x27d4349832b0256 0x12e0fe89d10dce) (w 0x4ac1a484550259 0x37602583f1081a 0x37415f8b150d21 0x1b9c095834908aa)) (q (w 0x11e41f8840d13a2 0x96012804b0dda 0x960128ae70d25 0x9435789cf006d) (w 0x963fb812b0dd6 0x4ac37580390dc5 0x1f3a012c7f7004a 0xde4e8874304ae))) (q (q (w 0x74201cc0670365 0x69a025c0670146 0x19ec327804d0066 0x2945cd80248067) (w 0x1182026c06b00c2 0x3fa051c4850602 0x1c01240a5899a 0xcf2003c00d0016)) (q (w 0xd404c400b886a 0x31c08a400d813a 0x2760358a1e806b 0x2fbc08c80f90049) (w 0xd607a803481bb 0x3e606e82030049 0x3fe06e80610049 0x286452d80c30049)))) (q (q (q (w 0x45607e80c382ba 0x2ca208cc0e704c5 0xc644d8411f9626 0xc3f780fa8257) (w 0x4c11f804a81f7 0x72c06e415d97d2 0x47e1f1811e81bb 0x265c0c28999102d)) (q (w 0x3d4120804d04ce 0x124030806b0dda 0x274441b85310656 0x61413a81bc82c3) (w 0x58c34b8901149e 0x45c0578b3d06e2 0x20dc01083d901d2 0x93c41a816113a2))) (q (q (w 0x5de13a899682e3 0x5c64028171102e 0x20dc07480210525 0x112440b880513a2) (w 0x5ec009417982e2 0x7420bdc26904ce 0x216c11f8269014e 0x240401840a78ff6)) (q (w 0x1fc459e86bf017a 0x14c4279816300fa 0xc413a80388063 0x58401080f301e2) (w 0x210405389c3106a 0x95c3e587e704aa 0x274441b88050656 0x112440b83d903ae))))) (q (q (q (q (w 0xc65aa817902e2 0x1a0401cc29f0181 0x1b04019807d9202 0x2c424086bf0d8e) (w 0xafc13f8301017a 0x2ea440b823503ae 0x14d4082883902d6 0x13cc0188b55100a)) (q (w 0x1d7a0b0c9d1106e 0x8424280e9010e 0x2ea441f8817057e 0x274441b82570546) (w 0x5845aa88050062 0x62459b88a88063 0xa4a043c32b0a6a 0x26ac0eb40318062))) (q (q (w 0x95c3e58ba9102e 0x20dc5aa88050656 0xc6018884113a2 0x20f20b0c0350049) (w 0x28400940318062 0xa0411840138156 0x5e60bd81bc82e3 0x2dcc1198b330519)) (q (w 0xfe42b984710bf2 0x240450b88fb0d96 0xc24332866b0cda 0x5ac4788253060e) (w 0x75c1ec84f30a66 0xa406a812082f7 0x1074559406580ca 0x1654073412189a6)))) (q (q (q (w 0x23442e780430c36 0x10e1678bdd01fa 0x168c18e810d0b6d 0x43641d87c681cf) (w 0x2e52013c0270215 0xf042cd85b904f6 0x122c26584ea8217 0x5fe1e0800682fb)) (q (w 0x6061e585830b6d 0x1a0c7c44309d9 0x122c00341938a86 0x63c2a184e90782) (w 0x2824003418f8886 0xc11f8118832b 0xb9407c822314aa 0x27407f4003806a))) (q (q (w 0x64a04ec443006a 0x3e62158a0908e6 0x28245058277000d 0x13b4268800681ff) (w 0x10fc01f83cf02fa 0x1840358018807f 0x209a08cc2410033 0x15fc00341938062)) (q (w 0x67624f8006832f 0x59a0cfc57d05d9 0xbba047c2e5011e 0xa403a844d0356) (w 0x59e0c9873e8053 0xb4c00c804b0025 0x21ec5c4826301ea 0x4e2ca80a10156)))))) (q (q (q (q (q (w 0x1d5a025c3cb000d 0x64e16082bd0742 0x1f320d3c0af0251 0x123c0ce41ab89aa) (w 0x20fc46d875e833b 0x120a0d6c287050a 0x119c00c41b1828e 0x57605080ab02ba)) (q (w 0x6de38981090e49 0x22142b684d3032d 0x13dc02241978766 0x2a241918045800e) (w 0x159c071811f16e2 0x1f0a0dcc3e308d2 0x82a01ec04f007a 0x30a027c16b0812))) (q (q (w 0x141a061c0fd087a 0x2bfc2e586fb004e 0x2b445a881b8804f 0x6e64e883e3085e) (w 0x172c2f7805103a1 0x57c2a58aff039a 0x6f656d81b91032 0x8c2b38469023d)) (q (w 0xf8c2178ad116a2 0x27440de88231096 0x152c2bc80268047 0x6f6138806e804f) (w 0x2c01681bf8096 0x5ce14381728383 0x72601381091069 0x2120e5cb7b000d)))) (q (q (q (w 0x6f40e540858186 0x30e21a846b0016 0x72e1e183cd000d 0x4b2042c0c30109) (w 0x17bc25141db886a 0xbec30381cd072e 0x13c2bf83cb00ba 0xe6c0058023000e)) (q (w 0xb640dc873b15ae 0x4b40dc875b050a 0x6e40b68817086a 0xc2c022402389be) (w 0x38c08f8b710646 0x2b445a8856708d2 0x27441f18513085e 0x1c1449b8824808b))) (q (q (w 0xf2c3328b8509ca 0x6f440c80070e8e 0x76c21a83170016 0x205c3ad873b15ae) (w 0x142011c0450046 0x20d4303854b0b96 0x20140e481090b02 0x137c0fe804595b6)) (q (w 0x11ac3af873f090a 0x168c10c818080a3 0x73407385ef03a2 0x15fc1e5805d0c0e) (w 0x65c4e8800b000e 0xb6423584df0736 0x1424345400b80a2 0x10d418b85010ec2))))) (q (q (q (q (w 0x6fa02ec485050e 0x10d426784e5136a 0x1cac02e876a81c7 0x38c2fa800b090a) (w 0x1440ed846b00a2 0x2140a3846b0046 0x13c0d788348017 0xbec0d689d1106e)) (q (w 0x144c56880af02ee 0x20d2011c1c1102e 0x177c402854b046a 0x4b405d843d15b6) (w 0x8c57d843d0ebe 0x51c23580850016 0x1ca2011cb010017 0xf2c052404f8286))) (q (q (w 0x5ca020c04109d2 0xb641038225034e 0x144006832680a3 0x3dc02788610102) (w 0x29443185990796 0x10dc02084b1099e 0x1f0c1f4806c8083 0x10427383c10796)) (q (w 0x51c41e8023086e 0x2c229800b08d6 0x1f2c23c87d68017 0x7f401384fa8047) (w 0x11ec3aa82eb038e 0x10623587cb0f8e 0x1d6a027c47b0a05 0x2240278b0b029a)))) (q (q (q (w 0x103421c842f004e 0x205a013c46b054e 0x7f4013873f008a 0x10bc005846b0082) (w 0x1f1a013c5dd0872 0x25440a840418046 0x424149404f885e 0x2cc027873f102e)) (q (w 0x177421780270082 0x33a013c1fd0016 0x1e043a4404f851e 0x6ec3ea4027804e) (w 0x208202ec00b00a3 0x2ffa036c48501f2 0x1cea02fc97500be 0x30c02e408591ea))) (q (q (w 0x3ec0124027804e 0x2afc2c98b51018e 0x11ac206882107c6 0x8da02ec027020a) (w 0x2c3ea805d08f6 0x1b4430405d907a 0x17400587d51076 0x1b621b80fe8017)) (q (w 0x9c02e800b0ece 0x12ea005c02715ea 0x7a40068099040a 0x18d41728bff03ce) (w 0x2c04028402787aa 0x176054802480a3 0xf402e80d70255 0x10340828abf076e))))))) (q (q (q (q (w 0x3ec110403d87c6 0x176082840d157e 0x174044c0091041 0xa9a02ec051101e) (w 0x233c4c140998586 0x136400e40a5845e 0x9440578161022e 0x1be431c8705014a)) (q (w 0x20f4431891b0e06 0x41455f8b7101f6 0x12c407e83e3081a 0x10c148805103da) (w 0x21240b5809910c2 0x2afc07d803d16e2 0x1d9c082840d07c6 0x3f402e837d02ba))) (q (q (w 0x203c028808900a2 0x24028403d8faa 0x1f5401e80f91042 0x1ca201ec453101e) (w 0x10ec09b80fd123a 0xf63b3803d00a2 0x1f5440784310111 0xf4028811500a2)) (q (w 0xf2021c83d028e 0x144021843b022a 0xf403680508087 0x24f41ff403d8086) (w 0x17602f808e8087 0x206a02fc1fd0079 0xf2036c8430212 0x8542fa408f91b2)))) (q (q (q (w 0x2561218095036e 0x26641a8109102d 0x270c3a0816b0129 0x23c0a087430e76) (w 0x2cc02f89d10016 0x236404c408f807a 0x23c4e189c50e7e 0x23e02f803d0166)) (q (w 0x103458a81410a41 0x236427d40958e66 0xf402f808f012a 0x23e4b284de80bf) (w 0x167c0aa83c50b61 0xa742548495000e 0x152c0af8579008a 0xc5c40b814b0ebe))) (q (q (w 0x6bc0a38817011e 0xc5c0c681fd062e 0x23e09f805e808b 0x1cfa04ac14700bd) (w 0x256047809501f2 0x26609287470e55 0x1bc04c84f50329 0x1c4c0a3873f086a)) (q (w 0x1b2432a8639041a 0x5ac04a873b04fe 0x1d0c39c87410a6a 0x2c02281fd011e) (w 0x2b6c02f803d13a2 0x2e01e8af5007a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,49183545467200383874201322732220628996),(1,69521204580653856326008985),(2,990911778010669189),(3,14631420108),(4,1116998820728315977),(5,1761333),(6,936845489248239751),(7,532532),(9,1148544908840575016),(10,7768700182563646550120300613918744),(11,15384998935372755279892),(12,689131016530862120),(13,67404625007960951418970185),(14,8117540287059971874949),(15,16979255381),(16,3800484190580992712726),(17,9298167925025503092800),(18,9798992004),(19,123708011577489),(20,123708548259880),(21,51178016225478991900676069276831260692),(22,1121520017039032473),(23,105563183808564),(24,123155570753623),(25,125732122491488924701327367),(26,118761551241363),(27,136896043286552),(28,17979630097842858151111933999928537181339597799759201393754116),(29,8302025737800416338077),(31,140202833780937),(32,9298167936027263213632),(33,257519336601517054287587475464),(35,117112150016204),(37,123709689569486),(38,1049422835884302376),(39,11363757328498583478292),(40,2031768),(41,15237582622516415488022),(44,33551455035463848864268334),(45,32946918338680239438708780),(46,12953296936),(48,84121834545192),(49,103372308125991632708026390),(50,110513871708200),(51,11879686184),(52,7674750854955835465861),(53,84121834528808),(54,569521334664871854867128590361),(56,84122371432488),(58,110511187370024),(59,267917366304858986892813368242517855957049888458981442),(60,7379346223155702169641),(61,8301723966934272868380),(62,21545544932026387227182504230299722810808166063516315421818884),(65,14362550358),(66,7822122132365992763416),(67,31133455808773400778055687),(68,1117009268773691465),(77,15638241320),(78,123709353566248),(79,564567156804165031984514007172),(80,15638257704),(81,20771378191899166632367094494142898196),(83,140199276494888),(85,15503515688),(86,16644178017),(89,16711688264),(90,31133049971391630768676889),(91,9187505487084370067540),(95,47834460495901),(96,20771337599837721755763337266649415684),(98,125905155432488),(100,91820295004200),(101,65969835572562788519445135619644628998),(102,117107988783156),(104,86321931657268),(106,11208286248),(108,117108257234996),(109,792724804889280552),(110,118761551241352),(111,117108525670452),(112,117107988668468),(114,106115691118616),(117,1139547060267827353),(119,139104865665236),(128,1026915284114505769),(131,487301963811353665401371977905545115148325),(133,5172628536712198101752331728429097),(134,139102448681024),(140,806228455133192232),(142,986374640124461203),(144,42374254087528856817108897359985827988),(147,257522661737848336671320621092),(148,623988277804234892915739033653),(150,16711876648),(158,136894835392536),(164,89467631891887675096342536),(169,117656200593472),(172,139104932773974),(173,129757876101284),(178,1044961021390094500),(179,123159664394264),(183,963854438668697652),(184,1387177408666705940),(186,17114579137),(188,1044926383082504232),(189,17614360282429496646496306924706144276),(190,1148541614736187600),(191,123709689569484),(193,2576175536713327825012629216698421),(195,4686036004055584063548),(197,4686035992510108016665),(199,123709958037657),(200,16644571288),(201,419245490041708581165140276767419340472324),(204,114859759342613973703311405),(205,1720444885033271343),(206,123709890871453),(207,574473397053927716613052989572),(209,1121520016635379737),(212,972894628037730454),(213,125351036977204),(216,12886179937),(217,1044931881580167208),(218,548888),(226,1769972931565568044),(229,123709689569425),(231,11363649245956354228265),(235,8322211925),(236,9150292209824141738118),(239,17046683732),(245,1540300897656692758),(249,1117016417478811854),(250,126941269622481847775969294),(253,2190757759251323293913484578168873),(254,2039848),(257,12751806599),(266,12953297041),(267,28413151353713248545480726),(268,12483698833),(273,12953460776),(282,3726625148993387438100),(283,16644579356),(284,1466420),(286,75263528432284618715373593),(290,127008962633926),(298,4686035992509906731073),(299,16711688345),(301,97867541938228),(306,136904298405928),(310,99135717629532080812924953),(314,16712015912),(316,125357278396444),(319,107598198429891477224464425),(321,1117016417478754461),(325,140204713115700),(331,123709353951304),(335,886464203882927368394676707396),(337,140204713123892),(342,1148554259522642124),(343,4686022481711225905177),(345,140200283308198),(346,1135012671898640437),(348,1135011021691519029),(351,31133566511758590756855849),(355,16644579452),(357,6653125571957956327228293180325929),(369,1139536064413335652),(376,140200685912214),(400,1026937276696404100),(406,85772108308545),(407,12751913012),(410,117110941655092),(413,534853873601235722806479700113),(427,136903425425432),(434,3948067158065498464297),(435,7379400237759766896661),(439,8302034751048126169245),(443,63473212966837899587181743815665336364),(446,127006546428054),(448,9408956494009484419229),(449,12544240881519320178708),(451,12987079838376689000521),(455,139103322153113),(457,3383639),(458,1139537705760907317),(465,128452427041132916653998094),(478,8458309563629885174702225714749481),(491,4381379329379337566497768969936932),(502,123709823844497),(503,314474552969101674194794111049),(509,12886081561),(521,57430543936511419664228425),(522,12618428682029419249703),(523,126454307012633),(525,140202833805519),(527,1013427027301343385),(529,1013430326977044532),(549,140202833838287),(553,16644276289),(556,1148541614735728785),(559,129661795582611912733114394),(580,99135754523020228232028167),(598,123158724673561),(604,138552828133500),(607,105563317608512),(618,1581108),(619,136903425990740),(639,1121512865716142144),(646,136903425425480),(648,1135037413527748797),(650,986407079945412756),(657,136902620020800),(658,8302030245797820891164),(659,1013428677709635731),(661,140200685658164),(672,140200685781044),(673,123709555384525),(680,97868145918004),(693,12987079838376689066064),(698,1639370194458083372),(699,136904567431321),(706,17114341521),(712,1648378493358686254),(716,1013422626637553797),(718,140204444229822),(723,17114800321),(727,972875386315644980),(734,8412688192242478899252),(753,117108995498036),(761,139648044269620),(762,702645110458195989),(777,1044961022799544357),(788,1787965337157812228),(790,1823994134176776196),(792,314474552489432276285918773270),(793,123709823844559),(796,3547445),(811,14352044320389790793794),(826,3547457),(831,3481929),(834,16644276249),(836,14610298737421724516418),(853,3514711),(861,3514721),(871,3449191),(872,3481959),(874,123709957939353),(889,9408974512256620175567),(890,1139547607807819828),(898,3383679),(923,126034354072493372836585513),(953,51177427936563469212387987541813526534),(961,900803498021822473),(993,136354073264332),(1008,136349710737540),(1012,1071984270032773325),(1046,11363487112520941248532),(1059,4686035992509906690073),(1074,12618036868861838114889),(1079,1720444885033271358),(1083,2810185),(1084,3416445),(1089,1540282755446104086),(1091,1531274456680013844),(1093,4686035995259021279292),(1097,119307279958088),(1098,119302649348120),(1100,119303454654488),(1108,1540278906820042759),(1109,3416405),(1121,123709823721625),(1124,140204511649982),(1128,140200686010518),(1132,16711868629),(1136,3416373),(1152,3383655),(1155,15384967400829514850324),(1165,14020097521897922011165),(1166,972888030699503761),(1169,16711852233),(1175,12618036865013211799574),(1187,262470492295739760873408970758),(1192,1581213),(1200,12544240884268099321929),(1209,31133566520768538924982345),(1224,7674638263315883761806),(1233,12986944728738600427593),(1234,886396504000112941366606348311),(1244,13825794191),(1245,1581244),(1249,2040037),(1250,16711950551),(1255,16711950549),(1256,2040039),(1257,136899466149960),(1258,117657945956485),(1266,136904834859108),(1272,124825428261900238379884582),(1274,16711950537),(1286,1121524414547656776),(1288,972888030967963781),(1296,127555160875089),(1309,108202919607636519171989542),(1311,4686035995259021303868),(1320,4686035992509906690070),(1322,12953534641),(1331,16644276321),(1335,1720444885033214017),(1342,10470162529),(1354,14905446628855839596585),(1391,1720444885033402462),(1395,2040009),(1397,7424248318089640411994315257593902),(1398,13208337187768711651407),(1402,16711868569),(1405,16711950489),(1413,1121515609998917656),(1418,16711983320),(1420,1116979029519540358),(1433,2150190453584401461496005454520324),(1438,31133566480230643780583444),(1442,15200585535083281694728),(1446,17114579116),(1450,16711753881),(1453,123709958094993),(1492,16711852185),(1508,136904768757961),(1514,1540300897388216345),(1525,9408524072568282841111),(1535,12953575596),(1552,1121520012542263444),(1555,5571488736138276520001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdda01ec22b004d 0x18e4387804f02e2 0x120423886ad0d56 0x1794263821717aa) (w 0x11605c83d901da 0x23841c98883039d 0x17e16387d4809f 0x66c1cf89a300b1)) (q (w 0x1aec031841903d6 0x1c041c9870500a6 0x1fd423f891b0df2 0x20bc43184b7101e) (w 0x18c443140538016 0x6a43b3406388f2 0x8da037c8211126 0x1614394405380a6))) (q (q (w 0x14e029808f828a 0xcac29a89f11689 0x28443f081a8812b 0x4ec41088930ece) (w 0x144005882f00c6 0x17c029808f0692 0x1c405640538faa 0x4ec3b380d30222)) (q (w 0x144004882101d2 0x18e02987d5101e 0x1d403281d914cd 0x3a43ea805100c6) (w 0xeec04a406380a6 0x6940ea820e80cb 0x24c37c864d0bfe 0x80c0c2807913e2)))) (q (q (q (w 0x1c629a804904d2 0x61c0e9801500b5 0x1c415d8bff10de 0x18a4330801102d2) (w 0x162c2c686890cae 0x179425b853507de 0x4bc03f80ac8023 0x44429837d054a)) (q (w 0x6a408880f101e6 0x11fc410876701a6 0x11ac237847d08f2 0x218c08288590fea) (w 0x18c40787d500be 0x20bc028805301d2 0x14d44f840118016 0x74c13781c4802b))) (q (q (w 0xdf41ef845f0dbe 0x5442980590b22 0xaec1dc8269030a 0x2b7c0cd856b070e) (w 0x1c0438286bb10de 0x179400886010df2 0x1fd443184b700be 0x20bc40780e910b2)) (q (w 0x1f5402980630016 0x214c02b80648023 0x187446487290962 0xb3c2c285cf030a) (w 0x203c00888d105e2 0x3a43ea800b105e 0x1ba008c06300a6 0x29f202cc47908fe))))) (q (q (q (q (w 0x3bc449891d0352 0x3a4028886103ae 0x18e005882f0692 0x1be4382813110dd) (w 0x18c2f280590c02 0x2c4178863096e 0xd2402980e900a2 0x463ea808f0022)) (q (w 0x4402f8291046d 0x4640bc40118faa 0x14e05080ab04ce 0x222008c1470021) (w 0x4441e8051013a 0x20f422180dc80b3 0x6202fc0510022 0x20f4221805f006a))) (q (q (w 0x212201ac0510022 0x9543ea405f967a 0x20840eb83d900b2 0x14c429832b006a) (w 0x2c417805100c7 0x58c02f4065901e 0x3540bc80db0136 0x1d9c08880af1632)) (q (w 0x218c05380670272 0x144029885300ca 0x20841ec80590faa 0x2c417880f006a) (w 0xab40338b4c80a7 0x26c06285990366 0x8409c88490ece 0x2944431801310a6)))) (q (q (q (w 0x20f402980e90fc2 0x1643ea80510022 0xd441081d707b2 0x4e005882f101e) (w 0x4c00c80f500c5 0x203c005882f00a2 0x17e0b2819e80a7 0x1bcc141803b0f85)) (q (w 0x2c6408e805f0642 0x19c06481390ece 0x218c053804d04ce 0x1ac07a824100a6) (w 0x3bc009801900c2 0x203c02c87d5006a 0x144008883d0016 0x20f401480508027))) (q (q (w 0x63a009c0130022 0x662218543055a 0x14bc29c81fb1091 0x165c2db85b90ade) (w 0x2c41783d90026 0x132c0e540298216 0x1f5201ac4e909de 0x21643fa80090306)) (q (w 0x218c0eb880f00a2 0x242004c00b105e 0x77403f8991001a 0xee0978129056a) (w 0x20bc22180bf1041 0x4441e80510016 0x22c2c583a2809b 0x13bc2ff83b500b6)))))) (q (q (q (q (q (w 0x11d42438879077a 0x74c384870d08d6 0xaec5ff886f1116 0x26ec25882b90006) (w 0xcac02687f5031e 0x21842f282910a6a 0x4c05f8821071e 0x1d9c429800b105e)) (q (w 0x144008883d101e 0x53c3ea400390c6 0x1ca43b3800300a7 0x16622987d48007) (w 0x20f4001805b807a 0x56c04f40038022 0x1f841be81e103d2 0x18cc277801d008e))) (q (q (w 0x2244dd80dd0a86 0x4441e8051101e 0x1934074804e803b 0x81c0a483d70c9e) (w 0x14440b585370b6e 0xebc1d582451092 0x150c0f984b109c2 0x4c005882f031e)) (q (w 0x20f402889bb101e 0x2441040478022 0x13400e80470013 0x441ca88610522) (w 0x1ca402b800b105e 0x1ca4029880f0026 0xf409c87d4803b 0x4441e8003003a)))) (q (q (q (w 0x6404440038ece 0x4441e880f00a2 0x1f52001c00300b2 0xc00cc9510286) (w 0x149c19d8404803b 0x48c1ba800500f6 0x34c20f844307e2 0x1428a84da800b)) (q (w 0xc221836f01a6 0x20f41ea800b00a2 0x7439480090022 0x142358a3e800b) (w 0x3ac4308287105e 0xc4a887d50016 0x218c0288011107a 0x8644dc82b2800b))) (q (q (w 0x43c0068097044a 0x1f0c040803b1632 0x1ca41ea845907da 0x3ac4a8844b003a) (w 0xc002800b00a2 0xa2004c011107a 0x2d3400e8729044a 0xa0c41082ad0782)) (q (w 0x24235849b093e 0x20f44078003000a 0x1d9a001c0130022 0x1ca400c8729026e) (w 0x4441e805b000b 0x2bc0158b188013 0x82403487e10226 0x21e416d8199040e))))) (q (q (q (q (w 0x1c4438486750c72 0x1f541438a6f058a 0x21842f2800912a2 0x141e8807301d6) (w 0x20bc42c87f510c6 0xc22680130016 0x16008883d00a2 0x2446183810da9)) (q (w 0x4441e8003000a 0x2ea426b400380a2 0x1d1412b87d0800b 0x1f6412b874c8013) (w 0x1d0412b87cc801b 0x4e27f873a8023 0x20c200cc0830e79 0x95c3e2401d82b2))) (q (q (w 0x7f400140298e72 0x8540ab87208057 0x2c3e4814d0eba 0xec4e788268077) (w 0x4fc001800b102a 0x15451080428077 0x14c414880a3090a 0x20a43ae87210602)) (q (w 0x11544e1805d004e 0x2cc09682230692 0x274441581050f92 0x2e41f8800b003a) (w 0x4fc00182750076 0x1f2411e80b2804f 0xec1f8800b0006 0x2da013c13f004e)))) (q (q (q (w 0x4d43af403b9386 0xc0a089cf12a2 0x4d429283ec807b 0xf43e5844107f6) (w 0xf609f80030282 0xc4e889c300d9 0x7c08640438056 0x10c05a803a803f)) (q (w 0x9c01580030692 0x1f1a023c03d0016 0x2cc3e787c1008a 0xc01589d1008e) (w 0x2c013801f0972 0x62c0eb401f807a 0x28345e48816808b 0x50401e80031002))) (q (q (w 0x7c0138045008e 0x27444e78836803f 0x273c2d38840807b 0x1d52022c01f0006) (w 0xfec01a849b026a 0x1143ec87cb0882 0x2c1a4803b0282 0x1f1a00fc01f0006)) (q (w 0x7c05987c51246 0x2d4021401f8006 0x7c01383f10056 0x5044fa87ca803f) (w 0xc00f80b30f8a 0x105400a401f827e 0x9f40e786650726 0x8bc11f8a5505be))))))) (q (q (q (q (q (q (w 0x3944e180110826 0xc01b832b0e66 0x2ea4005801f0032 0x7c00c8003096e) (w 0xc009800d0016 0x360a3802b003e 0xc39980e50b39 0xc0068005003e)) (q (w 0x248c39c400d828e 0x340028003003e 0x7c00183570006 0x365d48732800b) (w 0x140b389cf0005 0xc1ab800b003e 0x19fc03b4005803e 0x1a7425984b51202))) (q (q (w 0x14c44b089730d2e 0x6d401b80110656 0x4e0eb847907b2 0x7c00189c30021) (w 0x25cc25b8012802b 0xc01b801509f2 0x7c00c81d708f2 0xa009c0050016)) (q (w 0x51c00940159386 0xb4319804a8027 0x62403e4027889e 0x2f409386bf0d8e) (w 0x9fc27984810162 0xafc11a830102d6 0xdc29a80150022 0x140eb80030012)))) (q (q (q (w 0x2c00f802b0032 0x240da81828013 0x1d14008c00503ae 0x5600f800b0032) (w 0x163c54a808d03e9 0x18b43b981930d9e 0x2ccc043851b128e 0x5c418185c50466)) (q (w 0x2384483824d105a 0x2414383d9036a 0xcac3a2800503ae 0x1d0c29a800b0032) (w 0xac00f800313a2 0x2d6c4a382ca805b 0x22a425884c501e2 0x19ec3528865125e))) (q (q (w 0x14d4195834907b2 0x22a443b8488806b 0x684125403b8a6a 0xa7c1ce85c51476) (w 0x19fc368834d069e 0x30426288650d52 0x2c405e83f30076 0x11c401a88e1005a)) (q (w 0x59c1ec846b0902 0x75c00482870026 0x641958745000a 0x27443a185350016) (w 0xb6015801f0006 0x934129882d020d 0x5c35086cd0c72 0x2414381b5110e))))) (q (q (q (q (w 0xcac3a2800503ae 0x1d0c29a800b0032 0xac00f800313a2 0x1b442788aea802f) (w 0x15d435485070386 0x130430188650ade 0x251c36c86e10bce 0x2414381b50196)) (q (w 0x14d4195874503ae 0x152c01589d10e86 0x5c05880030e82 0xfd417e82fb10f2) (w 0x2c00c83d91156 0x1400f8015005a 0x13c4309824a806b 0x1164003403b8b8a))) (q (q (w 0x16241a887e90f06 0x19fc368851715da 0xe6426288650d52 0xbec01d8087006a) (w 0xf6447088ab07ea 0x75c00482870692 0x1d0c29a80190656 0x1d042a5802b13a2)) (q (w 0xb400b85f50006 0x59c00a874d000a 0x5600f800b0026 0x1a944328133125d) (w 0x6400283d9002a 0xc4e887430016 0xb415f4015803e 0xc4e88743002a)))) (q (q (q (w 0x2c00f8019000a 0x12400040158056 0x1cdc019864f0236 0x5ac05780b1017a) (w 0x14bc4f282350602 0xa1c01581b50bc2 0x6400281d70012 0x59c0018015089e)) (q (w 0x6005801f0026 0x6200bc5771089 0x46005801f0022 0x5c00885771099) (w 0x7c0098167002a 0x9a008c0030016 0x67422784e90996 0x4e43b080178836))) (q (q (w 0x113c0048011162a 0x4c0b38003002a 0xe2008c00b003e 0xcc240867b0d9a) (w 0xd9405880bd0e6e 0xc040b584f3057e 0xcac29a8011046a 0xac00482870002)) (q (w 0x7c00c800503ae 0x51c39940018016 0x7c00180010166 0x27d4005801f02ce) (w 0x7c00180010e72 0x45aa80288013 0x46004801f0006 0x6400481470061)))))) (q (q (q (q (q (w 0x4e008800b003e 0xc004800113a5 0x2bc6138c20802b 0x204c58a880702f6) (w 0x41ec81b51016 0xc0048265089e 0x75c00882870026 0x2c00f8019000a)) (q (w 0xc0048b55002a 0x5e2278016804f 0x202c403836702f5 0xa1c1328001036a) (w 0x6400281d70022 0x113c58a800b003e 0x4c0138017002a 0x245aa80030012))) (q (q (w 0xf2c0bf40018006 0x150c0be80068007 0x419a40058836 0x135400787d4800f) (w 0x400740098002 0x3e4e180088017 0x46000816f0e79 0x96a009c1d70039)) (q (w 0x419740158002 0x6600080de802f 0x38200ec0010199 0x411c401f8002) (w 0xae0008540804f 0x1542016c00109a9 0x42d740318002 0xd600085bc8067)))) (q (q (q (w 0x1bd201cc0010bc5 0x42f9403b8002 0x1160008bea8087 0xa8a023c0010515) (w 0x429540498002 0xbe000802e8097 0x342026c0010845 0x406c404f8002)) (q (w 0x600081aa80a3 0x1f52029c9c50e91 0x7c0124055805a 0x2c3ea401d803a) (w 0x960fe8008803f 0x184402780fd0085 0x13c0a384be809f 0x2bd419684be809f))) (q (q (w 0x13e0168009009e 0x13c02bc00b0f95 0x50439e404f805a 0x13e02788270106) (w 0xa202cc1fd003d 0xdc2ef897308a2 0x11e40a387cd0e66 0xa600784b706ae)) (q (w 0x40202dc0310201 0xe4021803113aa 0x5343aa80270032 0x18440058ba90e66) (w 0x7c02c804f081a 0x5040144031801e 0x1f5c4b985230aae 0xec3e380410f9e))))) (q (q (q (q (w 0x274401881470f9a 0x3c02784b7003e 0x3c4244029805a 0x6144d2886e8063) (w 0x3a400b82670576 0x5e3828901004e 0xa6016802900ad 0xa441489c51091)) (q (w 0x273c1714039801e 0x212c01c840d0062 0x1d02018c00f0052 0xee007802915f6) (w 0x17944e782af1031 0xe4424803b0052 0x9e2018c00f0062 0xec01887cd026a))) (q (q (w 0x1f52018c00f1092 0x44029802d15ea 0x642008c0290016 0x1a14008810512a2) (w 0xe601489c50022 0x4401c81a3105d 0x16c00a40118052 0x2bc1c14015801e)) (q (w 0x3a400b802f0d2e 0x1d0c44c84f30042 0x2744018802909ba 0xe600881d705b2) (w 0x8413680170cf1 0xc0400881d709e6 0x211c01c40178062 0x17742ed852f15f6)))) (q (q (q (w 0x27d405b81d707b2 0x242068029139e 0x21201cc00f0022 0x1d0c39982bf12a2) (w 0x254420b403b83ae 0x148c01d80170f9e 0x273c29780b70072 0x942ed8afb13ea)) (q (w 0xc4014800913a2 0x260078011081a 0x2d54400401183be 0xca00bc8210e76) (w 0x9c0288015112a 0x4f43a48025002e 0xe0018004802f 0x24409892310c5))) (q (q (w 0xa6491883c800b 0xa60148141002d 0x6400a89d5005d 0x12b200cc025004e) (w 0x1200bc0170052 0x5c14b8017007e 0x142868820800b 0x5e0248046800b)) (q (w 0x6e167801b02e9 0xdc2ee800d1616 0x2c002800100aa 0x60078011004e) (w 0x12c0ba801d0241 0x361f180070056 0x5c00688d90fa9 0x12c01a8102801b)))))))) (q (q (q (q (w 0x343ea84570056 0x1c00c4017801e 0x275400e8014800f 0x4140d8802b0096) (w 0xf200cc025004e 0x6441a87cb0036 0x340a98017000e 0x2c0138001020a)) (q (w 0x3c00283490022 0x5041ab40018012 0x60008821102e 0x1e4108afb0e75) (w 0x1d2402684430005 0x40088007139e 0x20844e280b68007 0x133c4ea8014800f))) (q (q (w 0xac0258175003a 0x9c08289cf0faa 0x2c0088007004a 0x400283490006) (w 0x2bd43994001801e 0x2c3e5801f0282 0x1f12001c01f138a 0x17dc01182bf15ce)) (q (w 0x27443e787cd0026 0x2c00187c9003e 0x1600780250002 0x1144fa80210f89) (w 0x1f343e787c915f6 0xc002800b0fb2 0x3c000801f13a2 0x2d0012)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h64 h81 h91 h92 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),Z2161,(R (R Z3181 u58 58) u64 64)⟩,⟨Z288,Z1507,Z2346,Z3658⟩,⟨(R u91 Z558 91),Z1726,(R Z2565 u58 58),Z3878⟩,⟨(R Z932 u81 81),(R u37 Z1908 37),(R u120 Z2794 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4121 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1222,(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨(R u65 Z434 65),Z1538,Z2371,Z3715⟩,⟨(R (R Z670 u69 69) u79 79),Z1762,Z2630,Z3908⟩,⟨Z992,(R u37 Z1972 37),Z2850,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2261,Z3432⟩,⟨Z481,(R u15 Z1561 15),(R u15 Z2395 15),Z3776⟩,⟨(R u16 (R u15 Z784 15) 16),Z1811,(R u120 Z2678 120),Z3932⟩,⟨(R Z1041 u92 92),(R u120 Z2045 120),(R u57 Z2925 57),Z4065⟩⟩,⟨⟨⟨Z175,(R Z4165 u60 60),Z175,Z175⟩,(R u91 Z1384 91),(R u101 Z2304 101),Z3545⟩,⟨Z505,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2463,Z3821⟩,⟨(R u21 (R u1 Z849 1) 21),Z1869,(R u37 (R u21 Z2710 21) 37),Z3953⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,(R Z2168 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z296 u69 69),Z1515,Z2353,Z3665⟩,⟨(R (R Z589 u28 28) u44 44),Z1732,(R Z2589 u122 122),Z3882⟩,⟨Z946,(R u101 Z1932 101),Z2806,Z4017⟩⟩,⟨⟨⟨Z87,Z4125,Z87,Z87⟩,(R u120 Z1227 120),(R Z2222 u123 123),Z3321⟩,⟨(R u65 Z446 65),Z1542,Z2375,Z3721⟩,⟨(R Z719 u80 80),Z1771,(R Z2644 u123 123),(R Z3915 u60 60)⟩,⟨(R Z1014 u28 28),(R u101 Z1988 101),(R u120 Z2892 120),Z4036⟩⟩,⟨⟨⟨Z141,(R Z4145 u60 60),Z141,Z141⟩,Z1305,Z2265,Z3501⟩,⟨Z491,(R u91 Z1580 91),Z2409,Z3783⟩,⟨(R u16 Z788 16),Z1818,Z2682,(R Z3937 u60 60)⟩,⟨(R u85 Z1062 85),(R u120 Z2049 120),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4069⟩⟩,⟨⟨Z180,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u101 Z2317 101),Z3566⟩,⟨Z512,Z1659,(R (R Z2484 u80 80) u128 128),Z3833⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3959⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),(R u57 Z3118 57),Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4112,Z35,Z35⟩,Z1213,Z2188,Z3211⟩,⟨(R (R Z352 u69 69) u79 79),Z1519,Z2361,Z3684⟩,⟨(R (R Z612 u80 80) u92 92),Z1753,Z2594,Z3886⟩,⟨Z969,(R u101 Z1937 101),(R Z2829 u56 56),Z4022⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),Z2253,Z3328⟩,⟨Z469,Z1546,Z2382,Z3746⟩,⟨(R u16 (R u15 Z730 15) 16),Z1782,Z2650,Z3923⟩,⟨Z1025,(R u101 Z1999 101),(R (R u120 Z2906 120) u128 128),Z4040⟩⟩,⟨⟨⟨Z157,Z4149,Z157,Z157⟩,(R Z1313 u58 58),Z2269,Z3512⟩,⟨Z497,Z1588,Z2416,Z3789⟩,⟨(R u16 Z792 16),(R Z1843 u44 44),Z2687,Z3943⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2055,(R u121 Z2942 121),Z4073⟩⟩,⟨⟨Z184,(R u85 Z1475 85),Z2335,Z3614⟩,⟨(R u15 Z525 15),(R u37 (R u1 Z1678 1) 37),Z2488,Z3854⟩,⟨Z920,(R u101 Z1892 101),Z2770,Z3987⟩,⟨(R u21 Z1142 21),Z2117,(R u121 Z3143 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z403 u80 80),Z1532,Z2367,Z3708⟩,⟨(R (R Z616 u80 80) u92 92),Z1758,(R Z2616 u59 59),Z3901⟩,⟨(R u91 Z980 91),Z1958,(R u120 Z2839 120),Z4026⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2257,Z3339⟩,⟨Z475,Z1551,(R u15 Z2389 15),Z3760⟩,⟨(R u16 (R u15 Z780 15) 16),Z1798,(R u120 Z2674 120),Z3928⟩,⟨(R Z1036 u92 92),Z2022,(R (R u120 Z2910 120) u128 128),Z4045⟩⟩,⟨⟨⟨Z161,(R Z4156 u60 60),Z161,Z161⟩,(R (R Z1337 u92 92) u122 122),Z2276,Z3519⟩,⟨Z501,Z1606,(R Z2432 u79 79),Z3813⟩,⟨(R u16 Z796 16),Z1865,(R u120 Z2691 120),Z3949⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4078⟩⟩,⟨⟨Z190,(R u85 Z1488 85),Z2341,Z3652⟩,⟨(R u91 Z546 91),(R u101 (R u65 Z1704 65) 101),Z2541,Z3873⟩,⟨Z925,(R u101 Z1898 101),(R u120 Z2790 120),Z3997⟩,⟨(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),Z3166,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R Z2164 u122 122),(R Z3183 u58 58)⟩,⟨Z289,Z1511,Z2347,Z3660⟩,⟨(R Z560 u79 79),Z1727,(R Z2567 u58 58),Z3879⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),(R u120 Z2795 120),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1223 120),(R Z2219 u123 123),Z3317⟩,⟨(R u65 Z440 65),Z1539,Z2372,Z3716⟩,⟨Z671,Z1763,Z2639,Z3909⟩,⟨(R Z1011 u28 28),Z1983,Z2858,Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2262,Z3433⟩,⟨Z486,Z1562,Z2399,Z3778⟩,⟨(R u16 (R u15 Z785 15) 16),Z1813,(R u120 Z2679 120),Z3933⟩,⟨(R u21 Z1044 21),Z2046,(R u57 Z2926 57),Z4066⟩⟩,⟨⟨⟨Z176,(R Z4166 u60 60),Z176,Z176⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2310 101),Z3560⟩,⟨Z506,(R (R Z1656 u80 80) u128 128),Z2466,Z3823⟩,⟨Z883,Z1870,(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),Z3105,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R Z2169 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u15 Z309 15),Z1516,Z2356,Z3666⟩,⟨Z595,Z1749,(R Z2591 u122 122),Z3883⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),Z2823,Z4019⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u120 Z1228 120),Z2250,Z3322⟩,⟨(R u65 Z447 65),Z1543,Z2376,Z3722⟩,⟨(R Z721 u80 80),Z1773,(R Z2645 u123 123),Z3918⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),(R u120 Z2897 120),Z4037⟩⟩,⟨⟨⟨Z150,Z4146,Z150,Z150⟩,(R (R Z1310 u28 28) u58 58),Z2266,Z3505⟩,⟨Z492,Z1583,Z2411,Z3784⟩,⟨(R u16 Z789 16),Z1822,(R u120 Z2684 120),Z3938⟩,⟨(R u85 Z1064 85),(R u120 Z2051 120),(R u121 Z2939 121),Z4070⟩⟩,⟨⟨Z181,(R (R u91 Z1393 91) u123 123),Z2329,Z3568⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),(R (R Z2485 u80 80) u128 128),Z3835⟩,⟨Z898,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3960⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z3132 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u120 Z1215 120),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨Z353,Z1527,Z2362,Z3694⟩,⟨(R Z613 u80 80),Z1754,Z2604,Z3895⟩,⟨(R u91 Z970 91),(R u101 Z1938 101),(R Z2830 u56 56),Z4023⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),Z2254,Z3331⟩,⟨Z471,Z1547,Z2383,Z3749⟩,⟨(R u16 (R u15 Z731 15) 16),Z1785,Z2651,Z3925⟩,⟨Z1027,(R u101 Z2000 101),(R (R u120 Z2907 120) u128 128),Z4041⟩⟩,⟨⟨⟨Z158,(R Z4151 u60 60),Z158,Z158⟩,(R (R Z1314 u28 28) u58 58),Z2270,Z3514⟩,⟨Z498,(R u91 Z1592 91),Z2420,Z3791⟩,⟨(R u16 Z793 16),(R Z1844 u44 44),Z2688,Z3944⟩,⟨Z1076,(R u120 Z2056 120),(R u121 Z2943 121),Z4074⟩⟩,⟨⟨Z185,(R u85 Z1478 85),Z2336,Z3615⟩,⟨(R u15 Z530 15),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3861⟩,⟨Z922,(R u101 Z1894 101),Z2771,Z3990⟩,⟨(R u21 Z1144 21),Z2135,(R u121 Z3144 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1219,Z2200,(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z404 u80 80),Z1533,Z2368,Z3710⟩,⟨(R (R Z617 u80 80) u92 92),Z1759,(R Z2618 u59 59),Z3903⟩,⟨(R u91 Z982 91),(R u37 Z1959 37),(R u120 Z2840 120),Z4027⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),Z2258,Z3341⟩,⟨Z478,Z1553,Z2390,Z3762⟩,⟨(R u16 (R u15 Z781 15) 16),Z1800,Z2675,Z3929⟩,⟨(R Z1037 u92 92),Z2029,(R (R u120 Z2911 120) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z162,(R Z4157 u60 60),Z162,Z162⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2278 37),Z3521⟩,⟨Z502,(R (R Z1628 u28 28) u64 64),(R Z2434 u79 79),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),Z1866,(R u120 Z2692 120),Z3950⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4079⟩⟩,⟨⟨Z191,Z1496,Z2342,Z3653⟩,⟨Z547,Z1712,Z2553,Z3874⟩,⟨Z927,(R u101 Z1901 101),(R u120 Z2791 120),Z3999⟩,⟨(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),Z3178,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),(R Z2166 u122 122),Z3194⟩,⟨Z291,Z1512,Z2348,Z3661⟩,⟨Z565,Z1728,Z2580,Z3880⟩,⟨Z936,(R u37 Z1911 37),Z2797,Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4123,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1224 120),(R Z2220 u123 123),Z3318⟩,⟨(R u65 Z441 65),Z1540,Z2373,Z3718⟩,⟨(R u16 Z683 16),Z1765,(R Z2641 u123 123),Z3910⟩,⟨Z1012,(R u101 Z1985 101),(R u120 Z2886 120),Z4033⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1294,Z2263,Z3439⟩,⟨Z488,(R u15 Z1563 15),(R u15 Z2400 15),Z3780⟩,⟨(R u16 (R u15 Z786 15) 16),Z1814,(R u120 Z2680 120),Z3934⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2047 120),(R u57 Z2927 57),Z4067⟩⟩,⟨⟨Z177,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u101 Z2311 101),Z3563⟩,⟨Z507,(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z2482 u128 128),Z3825⟩,⟨Z894,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3956⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u57 Z3106 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1199,Z2170,(R Z3209 u122 122)⟩,⟨(R u15 Z320 15),Z1517,Z2358,Z3668⟩,⟨Z600,Z1750,(R Z2592 u122 122),Z3884⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),Z2824,Z4020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1229,Z2251,Z3325⟩,⟨Z455,Z1544,Z2377,Z3724⟩,⟨Z722,Z1774,(R Z2646 u123 123),Z3920⟩,⟨Z1018,(R u101 Z1996 101),(R u120 Z2898 120),Z4038⟩⟩,⟨⟨⟨Z151,Z4147,Z151,Z151⟩,(R (R Z1311 u28 28) u58 58),Z2267,Z3508⟩,⟨Z495,(R u91 Z1584 91),Z2413,Z3786⟩,⟨(R u16 Z790 16),(R Z1839 u44 44),(R u120 Z2685 120),Z3939⟩,⟨(R u85 Z1066 85),Z2052,(R u121 Z2940 121),Z4071⟩⟩,⟨⟨Z182,(R u21 Z1452 21),Z2330,Z3569⟩,⟨(R u15 Z519 15),(R u37 (R u1 Z1672 1) 37),(R (R Z2486 u80 80) u128 128),Z3837⟩,⟨Z899,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3981⟩,⟨Z1129,(R u121 Z2109 121),(R u121 Z3137 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1216,(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z400 u80 80),Z1529,Z2365,Z3696⟩,⟨(R (R Z614 u80 80) u92 92),Z1755,Z2613,Z3896⟩,⟨(R u91 Z971 91),(R u101 Z1939 101),(R u120 Z2837 120),Z4024⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1254 57),Z2255,Z3333⟩,⟨Z472,Z1548,Z2387,Z3756⟩,⟨(R u16 (R u15 Z778 15) 16),Z1796,Z2657,Z3926⟩,⟨Z1028,Z2011,(R u120 Z2908 120),Z4042⟩⟩,⟨⟨⟨Z159,Z4152,Z159,Z159⟩,Z1331,Z2271,Z3515⟩,⟨Z499,(R u91 Z1597 91),Z2425,Z3792⟩,⟨(R u16 Z794 16),Z1855,Z2689,Z3946⟩,⟨(R u21 Z1080 21),(R u120 Z2057 120),(R u121 Z2944 121),(R Z4076 u60 60)⟩⟩,⟨⟨Z187,(R u85 Z1481 85),Z2339,Z3619⟩,⟨(R u91 Z541 91),(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3866⟩,⟨Z923,(R u101 Z1895 101),(R Z2776 u56 56),Z3993⟩,⟨Z1154,(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1220,Z2203,(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z405 u80 80),Z1536,Z2369,Z3712⟩,⟨Z651,Z1760,(R Z2619 u59 59),Z3905⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R u120 Z2841 120),Z4028⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4138 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1271 121),Z2259,Z3351⟩,⟨Z479,(R u15 Z1556 15),(R u15 Z2392 15),Z3763⟩,⟨(R u16 (R u15 Z782 15) 16),Z1801,Z2676,Z3930⟩,⟨(R Z1039 u92 92),(R Z2035 u56 56),(R u57 Z2923 57),Z4048⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R Z1339 u122 122),(R u37 Z2287 37),Z3524⟩,⟨Z503,Z1634,Z2435,Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),Z1867,Z2693,Z3951⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4080⟩⟩,⟨⟨Z284,Z1500,Z2343,Z3654⟩,⟨(R u91 Z548 91),Z1723,(R Z2562 u58 58),Z3875⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120),Z4001⟩,⟨(R u85 Z1166 85),(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4106,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R Z2167 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z293,Z1513,Z2349,Z3663⟩,⟨(R u16 Z570 16),Z1729,(R Z2588 u122 122),Z3881⟩,⟨Z943,(R u37 Z1913 37),Z2804,Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1226 120),(R Z2221 u123 123),Z3319⟩,⟨(R u65 Z443 65),Z1541,Z2374,Z3719⟩,⟨(R Z718 u80 80),Z1770,(R Z2642 u123 123),Z3913⟩,⟨(R Z1013 u28 28),(R u101 Z1986 101),(R u120 Z2889 120),Z4035⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,Z2264,Z3500⟩,⟨Z489,(R u15 Z1573 15),(R u15 Z2401 15),Z3782⟩,⟨(R u16 (R u15 Z787 15) 16),Z1817,Z2681,Z3935⟩,⟨(R u85 Z1060 85),Z2048,(R u57 Z2928 57),Z4068⟩⟩,⟨⟨Z178,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u101 Z2316 101),Z3564⟩,⟨Z510,(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z2483 u80 80),Z3830⟩,⟨Z896,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),(R Z3958 u60 60)⟩,⟨(R u85 Z1110 85),(R u121 Z2100 121),(R u57 Z3111 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4111 u60 60),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1206 u56 56),Z2181,(R (R Z3210 u122 122) u128 128)⟩,⟨Z336,Z1518,Z2359,Z3670⟩,⟨Z606,Z1752,(R Z2593 u122 122),Z3885⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),Z2825,Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4130 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2252,Z3327⟩,⟨Z459,Z1545,Z2379,Z3739⟩,⟨(R Z723 u80 80),Z1775,Z2647,Z3922⟩,⟨Z1022,(R u101 Z1998 101),(R u120 Z2901 120),Z4039⟩⟩,⟨⟨⟨Z156,Z4148,Z156,Z156⟩,(R (R Z1312 u28 28) u58 58),Z2268,Z3509⟩,⟨Z496,(R u91 Z1586 91),Z2414,Z3787⟩,⟨(R u16 Z791 16),(R Z1842 u44 44),(R u120 Z2686 120),Z3941⟩,⟨(R u85 Z1068 85),(R u120 Z2054 120),(R u121 Z2941 121),Z4072⟩⟩,⟨⟨Z183,(R u21 Z1461 21),Z2332,Z3570⟩,⟨Z521,(R u37 (R u1 Z1677 1) 37),(R (R Z2487 u80 80) u128 128),Z3840⟩,⟨Z901,(R u101 Z1891 101),Z2753,Z3983⟩,⟨(R u21 Z1130 21),Z2112,(R u121 Z3138 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1217 120),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨(R Z401 u80 80),Z1530,Z2366,Z3707⟩,⟨(R Z615 u92 92),Z1757,(R Z2615 u59 59),Z3900⟩,⟨(R u91 Z979 91),Z1957,(R u120 Z2838 120),Z4025⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1256 u27 27),Z2256,Z3337⟩,⟨Z473,Z1550,Z2388,Z3758⟩,⟨(R u16 (R u15 Z779 15) 16),Z1797,Z2663,Z3927⟩,⟨Z1031,Z2016,(R (R u120 Z2909 120) u128 128),Z4043⟩⟩,⟨⟨⟨Z160,Z4153,Z160,Z160⟩,(R (R Z1336 u92 92) u122 122),Z2274,Z3517⟩,⟨Z500,(R Z1603 u79 79),(R Z2430 u79 79),Z3810⟩,⟨(R u16 Z795 16),Z1862,(R u120 Z2690 120),Z3948⟩,⟨(R u21 Z1083 21),Z2059,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4077⟩⟩,⟨⟨Z188,(R u85 Z1482 85),Z2340,Z3620⟩,⟨Z542,(R u101 (R u65 Z1703 65) 101),(R Z2537 u81 81),Z3868⟩,⟨Z924,(R u101 Z1896 101),(R Z2777 u56 56),Z3995⟩,⟨(R u85 Z1156 85),(R Z2139 u44 44),Z3158,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1221 120),Z2214,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u1 Z408 1),Z1537,Z2370,Z3713⟩,⟨Z654,Z1761,Z2627,Z3906⟩,⟨Z989,(R u37 Z1970 37),(R u120 Z2842 120),Z4029⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2260,Z3412⟩,⟨Z480,Z1557,Z2394,Z3775⟩,⟨(R u16 (R u15 Z783 15) 16),Z1808,Z2677,Z3931⟩,⟨(R Z1040 u92 92),(R u120 Z2043 120),(R u57 Z2924 57),Z4049⟩⟩,⟨⟨⟨Z173,Z4161,Z173,Z173⟩,(R (R Z1340 u92 92) u122 122),Z2299,Z3539⟩,⟨Z504,(R (R Z1654 u92 92) u128 128),(R (R Z2456 u44 44) u64 64),Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),Z1868,Z2697,Z3952⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4081⟩⟩,⟨⟨Z287,Z1501,Z2345,Z3656⟩,⟨(R u91 Z554 91),Z1724,(R Z2563 u58 58),Z3876⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R u120 Z2793 120),Z4003⟩,⟨(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
