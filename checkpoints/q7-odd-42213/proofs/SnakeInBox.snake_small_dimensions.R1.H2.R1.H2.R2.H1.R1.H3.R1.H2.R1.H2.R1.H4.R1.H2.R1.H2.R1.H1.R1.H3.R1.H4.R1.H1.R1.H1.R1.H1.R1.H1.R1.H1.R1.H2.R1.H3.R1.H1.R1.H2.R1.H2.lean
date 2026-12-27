import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 3984766962290204639244) (lf 44535120453701) (lf 16040911023)) (node (lf 918828892453707908) (lf 12282388627) (lf 14027432137) (lf 16980476092)) (node (lf 1270064576834273307) (lf 68723570860061) (lf 14967070875) (lf 3211559)) (node (lf 29140078338053) (lf 9371810785588751548590) (lf 6913040483) (lf 3178861))) (node (node (node (lf 9463472261) (lf 136352327729216) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 1679437) (lf 1007699)) (node (lf 7674638256168252833928) (lf 846777897163571348) (lf 14698586323) (lf 9408965512754617893054)) (node (lf 2213753419977885646860) (lf 106115557187765) (lf 8389304349) (lf 3309875)) (node (lf 30239724216359) (lf 869299194305118384) (lf 1062975421309026468) (lf 3309947))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 6376005711) (lf 16712130775)) (node (lf 29139004465171) (lf 9076626847213796245654) (lf 52232641372183) (lf 3178765)) (node (lf 14966513807) (lf 7084401006900703232156) (lf 123710025195735) (lf 3293509)) (node (lf 127005875364007) (lf 117111747322053) (lf 1892521) (lf 2064508))) (node (node (lf 9740205138888510980100) (lf 11879686289) (lf 16040714383) (lf 13946306041455445753914)) (node (lf 810733704834072708) (lf 4094124083) (lf 123709622509769) (lf 3277083)) (node (lf 10805813393) (lf 106115691405495) (lf 9371954918371161194702) (lf 3293521)) (node (lf 483373) (lf 56630687883271) (lf 1639378441399271468) (lf 105564391079976)))) (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 43985364631560) (lf 140203773452495)) (node (lf 13892722831) (lf 33538661834789) (lf 14027432081) (lf 69826438225983)) (node (lf 14698127515) (lf 35738221912093) (lf 6510305309) (lf 3326247)) (node (lf 10773348923201055662084) (lf 35738356162593) (lf 1876069) (lf 3342701))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 630853) (lf 679987)) (node (lf 5570207763) (lf 1499191) (lf 1744981) (lf 3219847)) (node (lf 720662262378037388) (lf 139100906021045) (lf 12839492371139302883356) (lf 3277117)) (node (lf 56628540153895) (lf 869298094524989600) (lf 56631493189671) (lf 1277980))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 5302181903) (lf 17114783927)) (node (lf 46731190509573) (lf 101717107974313) (lf 51682885550102) (lf 3178773)) (node (lf 999903581619568790) (lf 35738356244535) (lf 140202833862871) (lf 3227975)) (node (lf 1035923583082487942) (lf 117111747289221) (lf 1876169) (lf 100066027552796))) (node (node (lf 110512261111943) (lf 1466419) (lf 53331750412305) (lf 17114816731)) (node (lf 47832446984199) (lf 8254906427) (lf 136904298930389) (lf 3211553)) (node (lf 15100813457) (lf 12953575607) (lf 6510223393) (lf 3277149)) (node (lf 1532077) (lf 118211393167559) (lf 15906480301) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 647245) (lf 16040960177)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 1728595) (lf 69826371108926)) (node (lf 1286173) (lf 68723570810925) (lf 6510256205) (lf 3260715)) (node (lf 125906229469349) (lf 35738289143840) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 14027432133) (lf 2023603)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 46734747664404) (lf 3293443)) (node (lf 10805764239) (lf 139101174472885) (lf 53332690001999) (lf 3277119)) (node (lf 10846928735012546469894) (lf 55531042054213) (lf 56631426072614) (lf 1572928))) (node (node (node (lf 13356032135) (lf 138553766936676) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 4058707078566841466894) (lf 9372063017957162926262)) (node (lf 10182981046450943836164) (lf 106115288703145) (lf 8191327264458147414166) (lf 3326229)) (node (lf 1318945) (lf 69823350956079) (lf 17114603743) (lf 3195211)) (node (lf 26940786663433) (lf 1630279) (lf 2040009) (lf 117658213859356))) (node (node (lf 900812293645844612) (lf 3959873587) (lf 12396576851988690042896) (lf 8389615677)) (node (lf 12282159251) (lf 12819325083) (lf 1117015867454570696) (lf 3326241)) (node (lf 123708011454621) (lf 17114341567) (lf 123710025113761) (lf 3277151)) (node (lf 3288703013) (lf 127008023109831) (lf 1957999) (lf 138549740404776)))) (node (node (node (node (lf 4630618117) (lf 117660629778496) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 1695949) (lf 1941681)) (node (lf 7674566190327676371080) (lf 103916265447573) (lf 6107619411) (lf 1148555360443678910)) (node (lf 33537319477269) (lf 95509714830349899919687708) (lf 6510190621) (lf 3244337)) (node (lf 810742502202318980) (lf 106115557171377) (lf 59380406452260) (lf 3162491))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 15906480269) (lf 1859763)) (node (lf 14161191059) (lf 34088551759894) (lf 117112082825364) (lf 3178761)) (node (lf 12819062935) (lf 103915996946589) (lf 69825364418639) (lf 3178821)) (node (lf 96218610196615) (lf 55531042021381) (lf 1892581) (lf 1835104))) (node (node (node (lf 40134925950983) (lf 139653412798566) (lf 40134925950983) (lf 40134925950983)) (lf 97318390276241) (lf 14966972615) (lf 8523849851)) (node (lf 99516339626117) (lf 1116994424628740264) (lf 9076798001593970114710) (lf 3293463)) (node (lf 53330676293649) (lf 11732696719620923932726) (lf 140202699579599) (lf 3342667)) (node (lf 26391030841352) (lf 56630687899719) (lf 1941613) (lf 138548935098396))) (node (node (lf 95118293082253) (lf 12282405043) (lf 15101206735) (lf 16980590828)) (node (lf 14429642887) (lf 35738222026781) (lf 745499) (lf 3260709)) (node (lf 55528357437477) (lf 12819292335) (lf 123709957996704) (lf 3195235)) (node (lf 3020201997) (lf 963883583378350214) (lf 1648378493358686254) (lf 109963242962996))))) (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 11879686309) (lf 40136939708425) (lf 17114718415)) (node (lf 1216014783430647814) (lf 12550824083) (lf 114912724066449) (lf 2089087)) (node (lf 1270064576834265106) (lf 35738221977645) (lf 1126021967331868826) (lf 3227943)) (node (lf 55528894341157) (lf 1581121) (lf 194620404039779) (lf 3195245))) (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (lf 4228243471) (lf 5436448837) (lf 1007667)) (node (lf 1204243) (lf 828761849185206420) (lf 14295916691) (lf 3162371)) (node (lf 103914386186381) (lf 106115557187741) (lf 8389238813) (lf 3326259)) (node (lf 25841275035655) (lf 869299194305118368) (lf 1892455) (lf 3342715))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 7449747535) (lf 16712130743)) (node (lf 46731190509587) (lf 9076653869361651826838) (lf 51682885648454) (lf 3244301)) (node (lf 14966841495) (lf 9298023808194401632412) (lf 140202833862875) (lf 3342661)) (node (lf 127005338427527) (lf 125908377215173) (lf 16711999689) (lf 2080894))) (node (node (lf 9740205152082650513412) (lf 12953460905) (lf 8781650092566125265038) (lf 17114833147)) (node (lf 954848892909928580) (lf 8254890043) (lf 136904298930391) (lf 3293467)) (node (lf 12953329821) (lf 12953575611) (lf 1843297) (lf 3342673)) (node (lf 483375) (lf 12027664488512367419398) (lf 16980484325) (lf 109962437656616)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 43985364615176) (lf 140203773452463)) (node (lf 11745222791) (lf 29140480991253) (lf 15101206729) (lf 69827176546398)) (node (lf 12550627475) (lf 68723839311917) (lf 8389353557) (lf 3162411)) (node (lf 10773348927599370608644) (lf 35738221944865) (lf 59930162520133) (lf 3211631))) (node (node (node (lf 13221601413) (lf 136352864600136) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 7315497029) (lf 67076786634802)) (node (lf 1812127763) (lf 34638307680295) (lf 5704933445) (lf 3227907)) (node (lf 846764701413228692) (lf 139100906021021) (lf 1826911) (lf 3309885)) (node (lf 56627600613383) (lf 1613893) (lf 61029808136231) (lf 1376296))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 7449862223) (lf 16577781975)) (node (lf 46732801187861) (lf 136901614297269) (lf 119311441649815) (lf 3227925)) (node (lf 999903581619568782) (lf 69823350956091) (lf 15101321431) (lf 3293511)) (node (lf 1384489) (lf 125908377182341) (lf 1876137) (lf 105563585773596))) (node (node (lf 92918464454789) (lf 3691421747) (lf 53331750395977) (lf 17114816699)) (node (lf 1252030384766599174) (lf 4501284810151336230938) (lf 136904298930377) (lf 3244321)) (node (lf 15101075617) (lf 140200686117047) (lf 53332622835744) (lf 3293533)) (node (lf 1532079) (lf 113812943986823) (lf 139104127590605) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 139650191573046) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 745549) (lf 1958097)) (node (lf 2951695233922430500872) (lf 29140413874196) (lf 5839167571) (lf 572024230268092478)) (node (lf 2214830107) (lf 68723570810909) (lf 8389402709) (lf 3309867)) (node (lf 99517413499013) (lf 35738289045536) (lf 59380406698052) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 15906513101) (lf 2056419)) (node (lf 10134659219) (lf 34088551858214) (lf 118761551708356) (lf 3318163)) (node (lf 12819112087) (lf 106115557073053) (lf 69825498701911) (lf 3309887)) (node (lf 10847144907794660253702) (lf 46734143692805) (lf 60480052314150) (lf 1638472))) (node (node (node (lf 7305658333200028598407) (lf 139653278580836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460911) (lf 14027448519) (lf 2039929)) (node (lf 99516339626131) (lf 136902151184565) (lf 9076798002144061571222) (lf 3211543)) (node (lf 35736342732817) (lf 69823216705591) (lf 140202699612375) (lf 3244363)) (node (lf 26940786647049) (lf 47834058006599) (lf 2039977) (lf 123155772080156))) (node (node (lf 9887797121271134789636) (lf 3691405331) (lf 12396644407632502292496) (lf 8389500989)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 1117015867454554312) (lf 3178789)) (node (lf 1008911880453062800) (lf 12819325111) (lf 123709958062288) (lf 3318163)) (node (lf 4094042157) (lf 118211393151111) (lf 69826438291535) (lf 139649252048936)))) (node (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 1794253) (lf 15906513073)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 5839151123) (lf 1148555360443547838)) (node (lf 2214830101) (lf 95509714830349899919622172) (lf 8389402653) (lf 3309873)) (node (lf 1026915284316102788) (lf 106115557171361) (lf 15906676933) (lf 3187075))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 1062963875027648652) (lf 1728691)) (node (lf 10403111059) (lf 7010591510958326464662) (lf 118761551593620) (lf 3211529)) (node (lf 14966546583) (lf 139100905971885) (lf 12913153249393756520526) (lf 3195205)) (node (lf 100616656707719) (lf 11953868503918762827780) (lf 15504023721) (lf 1867876))) (node (node (node (lf 40134925950981) (lf 139654889193596) (lf 40134925950981) (lf 40134925950981)) (lf 11879686313) (lf 16040714439) (lf 8389615675)) (node (lf 117108525670533) (lf 1116998273120780456) (lf 123709622509781) (lf 3326231)) (node (lf 1297071879269613584) (lf 11732696719620923932718) (lf 14967038159) (lf 3178833)) (node (lf 26391030824968) (lf 47833655336967) (lf 68726792429645) (lf 139648446742556))) (node (node (lf 112710479126669) (lf 12550840499) (lf 123709085573265) (lf 139105000063164)) (node (lf 14429905047) (lf 68723839311931) (lf 8255168603) (lf 3309861)) (node (lf 29139809902597) (lf 140200551833775) (lf 1013431976446263456) (lf 3228003)) (node (lf 7315234853) (lf 1035941177416278150) (lf 1648386740299874350) (lf 125356405981236))))) (node (node (node (node (node (lf 155655) (lf 109963377180726) (lf 155655) (lf 155655)) (lf 12685025453) (lf 43985364631620) (lf 17114718383)) (node (lf 9731956871) (lf 837769598330101906) (lf 15101206733) (lf 69827243663455)) (node (lf 10537361555) (lf 35738221977629) (lf 6510305365) (lf 3260711)) (node (lf 55528894275589) (lf 35738356260913) (lf 15504023779) (lf 3244397))) (node (node (node (lf 11074084997) (lf 139650862661696) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 663629) (lf 811091)) (node (lf 1543675923) (lf 846776247694688404) (lf 14698602707) (lf 3187075)) (node (lf 103914654638229) (lf 139101174472891) (lf 12839366270349736509468) (lf 3178813)) (node (lf 56628003282983) (lf 869299194305052832) (lf 61029808365639) (lf 1179664))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 6375989319) (lf 17114783975)) (node (lf 46732801122323) (lf 9076653868811560468630) (lf 51682885648406) (lf 3211535)) (node (lf 855771900466610318) (lf 9298010295745849426076) (lf 15101321435) (lf 3162439)) (node (lf 127005875298439) (lf 117111478853765) (lf 15503794345) (lf 92369446043676))) (node (node (lf 92918464454791) (lf 11879653521) (lf 1712209) (lf 16980599003)) (node (lf 1237015) (lf 4228341811) (lf 136903762043081) (lf 3326235)) (node (lf 15100813469) (lf 140200686117051) (lf 6510338129) (lf 3178845)) (node (lf 163831125229612) (lf 12027736546106405347334) (lf 16980484301) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 125356540198966) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 119310502125765) (lf 131407143362735)) (node (lf 13892706439) (lf 33538661720085) (lf 14027399313) (lf 69827176546366)) (node (lf 14698373275) (lf 68723839311901) (lf 6107602973) (lf 3195179)) (node (lf 99517413531813) (lf 292768064666468384) (lf 59930162520101) (lf 3244399))) (node (node (node (lf 11074183301) (lf 139651399532616) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 893005) (lf 2056439)) (node (lf 3422740499) (lf 34638307680279) (lf 5704933397) (lf 3252619)) (node (lf 846764701413228684) (lf 106115557138605) (lf 53332690034775) (lf 3326269)) (node (lf 56628540203047) (lf 46734412161093) (lf 60480052543558) (lf 1474612))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 6375989263) (lf 16577781943)) (node (lf 46732801122309) (lf 106115288719529) (lf 135804250415255) (lf 3277077)) (node (lf 999903581619536014) (lf 35738356211759) (lf 140202833862863) (lf 3342663)) (node (lf 26940786663461) (lf 1026932878649892996) (lf 16711983305) (lf 109961632350236))) (node (node (lf 110510650499205) (lf 3959857203) (lf 53331750363153) (lf 2072701)) (node (lf 1252047976952643590) (lf 12819341499) (lf 1008925627905638600) (lf 3277089)) (node (lf 106113677893777) (lf 12953575599) (lf 123710025179345) (lf 3342685)) (node (lf 12483674284) (lf 127008023060679) (lf 139104127590573) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 745551) (lf 1958065)) (node (lf 2951695242168969052172) (lf 32988905898004) (lf 6107603027) (lf 140203773386943)) (node (lf 1946378261) (lf 68723570745373) (lf 6510256157) (lf 3326251)) (node (lf 125906229502117) (lf 35738154827808) (lf 59380406698020) (lf 3342703))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 15906480325) (lf 2056403)) (node (lf 10403094675) (lf 34088551858198) (lf 118761551708308) (lf 3326211)) (node (lf 14966595735) (lf 139101174472877) (lf 69825498701903) (lf 3326271)) (node (lf 10847144912193109417990) (lf 55530236715013) (lf 131407143297191) (lf 1736788))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 14966989007) (lf 136905708208312)) (node (lf 117108525670547) (lf 136902151184553) (lf 9076770979996205891734) (lf 3227927)) (node (lf 53328528777233) (lf 69823216672815) (lf 14967070935) (lf 3260747)) (node (lf 26391030841380) (lf 56630151028807) (lf 1646761) (lf 125354795368476))) (node (node (lf 86321394720901) (lf 3959840787) (lf 123709085573321) (lf 68727664902204)) (node (lf 118209782145171) (lf 1548349) (lf 778331) (lf 3195173)) (node (lf 1351717) (lf 140200551866551) (lf 1013431976446263456) (lf 3342687)) (node (lf 7315267629) (lf 127007486173319) (lf 69826438291503) (lf 100067638165556)))) (node (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 1794255) (lf 130857723101360)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 6107586579) (lf 1148555359906676926)) (node (lf 4093911069) (lf 95509714816837451367415836) (lf 8389304397) (lf 3326257)) (node (lf 1026919682362613892) (lf 106115557105825) (lf 15369543845) (lf 3219847))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 1695823) (lf 1126035161941164210)) (node (lf 7748434236364146507923) (lf 9076653869361651925158) (lf 1761367) (lf 3293449)) (node (lf 14966841499) (lf 139100905971869) (lf 12913288357932669026382) (lf 3227973)) (node (lf 127005875314855) (lf 11953940561512800755716) (lf 2040039) (lf 1884262))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 13893165199) (lf 8523833435)) (node (lf 117110136348821) (lf 1116998273120764072) (lf 119311441764553) (lf 3162395)) (node (lf 1297089471455658000) (lf 11732696719620923899950) (lf 17114587351) (lf 3211601)) (node (lf 12416524453) (lf 56629748359175) (lf 68726792429613) (lf 98967321215016))) (node (node (lf 112711552966797) (lf 12148170899) (lf 14027448465) (lf 16980590780)) (node (lf 118209782145159) (lf 33539064504349) (lf 6376087579) (lf 3326245)) (node (lf 55528894308389) (lf 17114325175) (lf 123709555343520) (lf 3309923)) (node (lf 4094009357) (lf 1035945575462789254) (lf 17114718439) (lf 126455917625396))))) (node (node (node (node (node (lf 141838207991812) (lf 116560447045686) (lf 141838207991812) (lf 141838207991812)) (lf 15906250925) (lf 40136872591368) (lf 16040714415)) (node (lf 11745239183) (lf 1482805) (lf 123709085556881) (lf 69827243532351)) (node (lf 12550643867) (lf 68723839311925) (lf 8389402715) (lf 3309863)) (node (lf 10773132750418941878276) (lf 35738356260897) (lf 15436906723) (lf 3309933))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 4058562945784431820814) (lf 7315529805) (lf 811059)) (node (lf 3422724115) (lf 846777897163456660) (lf 14430134419) (lf 3195139)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 12839492374438240419868) (lf 3244349)) (node (lf 30239321546759) (lf 869299194036617376) (lf 61029808365607) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 7449731143) (lf 17114783959)) (node (lf 29139004465157) (lf 106115288719541) (lf 47834259308566) (lf 3244303)) (node (lf 999887088542466190) (lf 1564735) (lf 123710025162959) (lf 3211591)) (node (lf 819750800968704134) (lf 125908377247941) (lf 2040037) (lf 98966515908636))) (node (node (lf 110510650499207) (lf 12953460881) (lf 53331750412361) (lf 16980598971)) (node (lf 47832446984211) (lf 4228341787) (lf 123709622493385) (lf 3178785)) (node (lf 12953329809) (lf 106115691372719) (lf 6510338081) (lf 3244381)) (node (lf 1433773) (lf 12027736550504854511622) (lf 16980484269) (lf 117659019165736)))) (node (node (node (node (lf 9798992004) (lf 126456051843126) (lf 9798992004) (lf 9798992004)) (lf 15906349229) (lf 14564270277) (lf 1144045712428351662)) (node (lf 927837190414786694) (lf 32988906012708) (lf 15101206673) (lf 69827176415294)) (node (lf 981886983818403986) (lf 33538661785629) (lf 8389353501) (lf 3244331)) (node (lf 99517145063557) (lf 35738289143856) (lf 55531981545509) (lf 3260783))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 630797) (lf 2023635)) (node (lf 5570224147) (lf 30239992635415) (lf 5704818709) (lf 3260675)) (node (lf 846764701413179532) (lf 106115557138589) (lf 69825498701915) (lf 3211583)) (node (lf 56628540137479) (lf 55530505183301) (lf 60480052543526) (lf 1490998))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 7449731087) (lf 16577650871)) (node (lf 10182836931262867980292) (lf 136902151184567) (lf 9076798002144061571270) (lf 3293461)) (node (lf 999903581216882830) (lf 69823350956087) (lf 15101321423) (lf 3162443)) (node (lf 22542605918217) (lf 1026937276696404100) (lf 15369576617) (lf 116558702215196))) (node (node (lf 110512261177481) (lf 3557187603) (lf 12396644407632502292552) (lf 8389615725)) (node (lf 1252047979033059334) (lf 12685107355) (lf 1117012018962530504) (lf 3293473)) (node (lf 123705863938193) (lf 140200686117039) (lf 123710025179297) (lf 3211615)) (node (lf 1417261) (lf 118210990497927) (lf 139104127393965) (lf 136350717116456)))) (node (node (node (node (lf 4630585349) (lf 116561118134336) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 181425459019852) (lf 1941713)) (node (lf 6493974569610265067656) (lf 103916265447589) (lf 5704933395) (lf 1148555360443678942)) (node (lf 4093878299) (lf 95507501207548606221221916) (lf 8389402701) (lf 3178801)) (node (lf 125906229436549) (lf 106115691389089) (lf 55531914428452) (lf 3252619))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 13758931085) (lf 2056371)) (node (lf 12013707411) (lf 30239925518358) (lf 972894631594852500) (lf 3350935)) (node (lf 10403111055) (lf 139101174472861) (lf 69825364451415) (lf 3350935)) (node (lf 100617059377319) (lf 55531042086981) (lf 9076870067985174806694) (lf 1753174))) (node (node (node (lf 22541129293831) (lf 138553901154406) (lf 22541129293831) (lf 22541129293831)) (lf 106114751766697) (lf 14027448463) (lf 2056315)) (node (lf 117110136283283) (lf 864792845495992488) (lf 9076798002144061472918) (lf 3277079)) (node (lf 53330676293661) (lf 11732417495893935570990) (lf 17114587355) (lf 3293515)) (node (lf 22542538801160) (lf 43435608825863) (lf 1117019166727536808) (lf 126454307012636))) (node (node (lf 95117487743109) (lf 11289668611578937106450) (lf 114912858284177) (lf 139105067180221)) (node (lf 12282159239) (lf 35738222026805) (lf 1007707) (lf 3227941)) (node (lf 29140078370853) (lf 17114325179) (lf 123709958062240) (lf 3162467)) (node (lf 4094009381) (lf 127008023044231) (lf 69826438094895) (lf 105565196386356)))) (node (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 14631420108) (lf 1007715)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 14430150867) (lf 1148553160883421374)) (node (lf 4093878293) (lf 95509714830349899516968988) (lf 5704884253) (lf 3227955)) (node (lf 1368103) (lf 7121298999747529801888) (lf 130307497435301) (lf 3277179))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 5436465223) (lf 17114800375)) (node (lf 1220629) (lf 9076653869361651925142) (lf 52232641470487) (lf 3326217)) (node (lf 12819030159) (lf 139100905906333) (lf 12913288357382577635406) (lf 3260741)) (node (lf 100617059360903) (lf 11953940565911115702276) (lf 1892553) (lf 2031736))) (node (node (lf 9740061023700435124228) (lf 12953460909) (lf 16040845519) (lf 8523833403)) (node (lf 117110136283269) (lf 4228358203) (lf 136903762043093) (lf 3195163)) (node (lf 1297089473536073756) (lf 11732696719070832541742) (lf 17114587343) (lf 3260753)) (node (lf 385069) (lf 56630687948871) (lf 1639370194458083372) (lf 100066832859176))) (node (node (lf 918828891648401540) (lf 12550856883) (lf 123709085556937) (lf 139105000063164)) (node (lf 1270064574820999186) (lf 68723570860085) (lf 16846151899) (lf 3162407)) (node (lf 55528088969221) (lf 17114325167) (lf 1859683) (lf 3342691)) (node (lf 7315365933) (lf 1646665) (lf 16040911055) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a42ec3d90985 0xb0a42fc3df0a62 0xa9a15dc2bb0c62 0xb0e06c81930672) (w 0x1a3a430c279057d 0x124c26248638cb2 0xd941b781ec90cb 0x219e310868e86cb)) (q (w 0x132203fc43700fd 0x684159486987b2 0x1c3c0c481e506aa 0x1aac35286ad0de6) (w 0x1a5a435c0070d46 0xf32436c62f0c6a 0x12cc25a85e3005e 0x21be25086650cf2))) (q (q (w 0x107a438c6230569 0x21d62a788738a8a 0x12d243bc6290989 0x21ee33c88798c6a) (w 0x19e243ec26b0569 0x191c269487f8cc6 0x41406981269103 0x134431784d69107)) (q (w 0x135e2a383e909a3 0x221606f83c5096d 0x221e140827f021d 0x1fea382c7910e09) (w 0x208a444c7ff0bc6 0x7b2445c84b02d6 0x16b21b6c36306da 0x13ac3dc488d8b02)))) (q (q (q (w 0x19f2447c7bf0f66 0x5ac41048918cc6 0x124c26148939092 0x225e2f1887e912b) (w 0x22664118825103a 0x1fcc3f888970fd5 0x1fc63ce87508fd7 0x404184170d8a)) (q (w 0x227619888909137 0x227e331833b0cf9 0xaea450c37f03d9 0x18942cb48a386fa) (w 0x19241be82be914b 0x1eec2e687be914f 0x173c3dd45cd8f66 0x1eac16687b09153))) (q (q (w 0xfb426a48ab8f5e 0x1ec416a87be87db 0x152c26942d58f56 0x22be310868a915b) (w 0xb443d848b18986 0xf0425948b38f56 0x22de331867a916b 0x1a3a45cc3ef09a1)) (q (w 0x1e7436f48bb869e 0x22f636980ea8dbf 0xa8245fc18d03d9 0x95c0f648c18c62) (w 0x88c10f82b29187 0x23161e084ba843f 0xa4a463c2630751 0x178c34048c984d6))))) (q (q (q (q (w 0x1ace35986d89197 0x105c38987730ead 0x18140f646d983ca 0x1952466c325066a) (w 0x6ec16048cf8c82 0x234e321865491a3 0x35c46ac27d0541 0x236606b800e91af)) (q (w 0x113e224844f1161 0x19f2458c2630741 0x1adc38a48db8662 0x127c25a471583ca) (w 0x237e32482be91bb 0x19f2470c6270b2d 0x199c0f648e3867a 0x1b563cb86d491cb))) (q (q (w 0x7b236dc6b70db5 0x179434048e78406 0x23ae1f784d491d3 0xaea476c33d0541) (w 0xdd40f648ef836e 0x23ce28987c091e3 0x12c247ac5d90d01 0x197434748f78926)) (q (w 0x18bc31d82c091f3 0x23f6332850291f7 0x79247fc6290961 0x18fc32a47138e26) (w 0x240e43384c49203 0x23b2482c64f0581 0xc1414848ed84f2 0x242606f88d8920f)))) (q (q (q (w 0x1eba485c26b0521 0xaca486c7ad0596 0xd1c159490f869e 0x244e29984c29223) (w 0x245620b87f10f15 0x5d40ea49178bf2 0x246e31188ba9233 0xe5248ec533121e)) (q (w 0x5642b5491f860a 0x248e33186969243 0x1aaa492c05d0f49 0x1c38789278f2e) (w 0xca419d81ec9253 0x1c49387529257 0x7c0eb4927882e 0x1a9c35488bc925b))) (q (q (w 0x18dc35046a9800e 0x24be135828e917b 0x1652498c7970ea5 0x9e415149338c3e) (w 0x24de0848502926b 0x7b249cc26b0565 0x165a195c32b067e 0xbc41c0493b82fa)) (q (w 0x1ad21c0c14d028e 0x8240f646b58d6e 0xa8c15083730d6f 0x3a49ec27910c2) (w 0x18f249fc0d901a6 0x34c46a494184fe 0xd1c32b868e91ab 0x25160be81d49287)))))) (q (q (q (q (q (w 0x23b24a3c27f03d9 0xd3c49c494981b2 0x253631182b29297 0x19944a7c5e5083d) (w 0x254e1b083a292a3 0x7b24aac55d0d2d 0xccc1b649578cd6 0x25660b183a9074e)) (q (w 0x1aae35686ab000d 0x1ab611682290749 0x5224adc369057d 0x39415c495d820e) (w 0x1fe41d887fa92bf 0x258e38a879492c3 0x259640683b11009 0x259e0e08947057d))) (q (q (w 0xa7a4b4c031079d 0x24a40f2496b84f2 0x25b60ca896a9253 0xa424b7c2cb1269) (w 0x1c3c0f249718c46 0x25ce31382b28e1f 0x105a4bac61f0b25 0xc840f647538ea6)) (q (w 0xce419381ec8643 0x19a42ab893692ef 0x25ee10482a092f3 0x25aa4bec0790425) (w 0xb2c430497f8596 0x260e311868e9303 0x1a8e35286a3000d 0x1a62352c0e50991)))) (q (q (q (w 0x124c26349858cc6 0x17e41a58962930f 0x2626345868f044a 0x75a4c5c26b056d) (w 0x1e404e498d82fa 0x1b763cd86dc931f 0xafa4c8c6291225 0x98404e499384d2)) (q (w 0x265e236856a932b 0x1fca490c46d1241 0x18f23f3c7e70a66 0x2f24ccc4a30502) (w 0x1a8206ac0d5020a 0x424095499b86ee 0xc4c0658290933b 0x268624f84d2933f))) (q (q (w 0x1dba4d1c2470729 0x14fc3f8c4170fe2 0x266e335899a8a7f 0x131a047c22f011d) (w 0xcb419049a581ca 0x269e10483428643 0xa524d4c1510af1 0xeac25d49ab82ea)) (q (w 0x26be24f84b6935b 0x16524d8c4a70c79 0x26d614989b38c4e 0x26de2d6861f0d25) (w 0x26e626386250b59 0xa7a4ddc4e3119d 0x81c33d86370406 0x26fe12983a6937b))))) (q (q (q (q (w 0x19524e0c087013d 0xd9c0f649c389d2 0x1e409749c586c2 0x12942a084ce938f) (w 0x3d425384d49393 0x229425849cb8c9e 0x3d400748a58762 0xc8c19981ec939b)) (q (w 0x273e12f81ec8647 0x1cea4e8c25f0751 0x66c14f473b8f3a 0xb024e9c1e904f6) (w 0x1b624eac04f00a2 0x16c24ebc5f30bea 0x8b40e449d98c4a 0x276e31d88fb057e))) (q (q (w 0xe9c1d483670645 0x7b4191895293bb 0x254e4ee825f04a6 0x27424eec2530641) (w 0x11fc2be49d1865a 0xea412f836c93bf 0x39416049e18746 0xbb44d349e3833e)) (q (w 0xe9a4d3c2a30542 0x9741b649e58452 0x8da4f3c3a30752 0xd9c4e749e9810e) (w 0x273e1d183a906c2 0x131a4f5c1c10579 0xf442d849ed93b2 0x27c608382f293df)))) (q (q (q (w 0x165a4d0c4db1341 0x9415349f38756 0x41c09549f58046 0x27e62f1867a93ef) (w 0x239a4fdc3d9098d 0xa9c13d88e78456 0x26fa4fec3a90542 0x17f434b49ff86ca)) (q (w 0x1ad635a80069403 0xaf2501c05d0815 0xb024f2c36713ca 0xd9c1904a05838a) (w 0x16ca503c3a9074e 0x21c0a64a0987b2 0x2836042809e9417 0xd0a478c37b11e1))) (q (q (w 0x65c1514a0f83d6 0x8c611882bc9423 0x9e4430822d0581 0x18b433381ed045b) (w 0x28562c085ae9427 0xa8a50bc64d10c1 0x1524440497b92f6 0xaec117814c9103)) (q (w 0xa40974a1986f2 0x28762c085b09437 0x8b449e4a1f87b2 0xdac3248860927b) (w 0x288e4ab86989443 0x28960228049012d 0x289e0b5836d074d 0x38a514c3d9130d))))))) (q (q (q (q (q (q (w 0xaf2515c00d0012 0xd9c4df4a2d809a 0x26fe19a832503da 0x28be19a832503d9) (w 0xd160f381eb0689 0x1a32518c6370d31 0xc343e44a338cb2 0x18144ab4a359022)) (q (w 0x1f5a51bc69f0d36 0x1cf251cc857061a 0x24c61de84171262 0x17f44cd88a1146d) (w 0x27744e7499b8c8a 0x18cc2d04a07940e 0xddc34d4a3b8cf2 0xe8a51ec95703da))) (q (q (w 0x1a7a4fec33113fa 0x66a34ec69d0c5a 0x1fa34fc0290416 0x124047407f8056) (w 0x135e27084d6811f 0x28824c0c6431301 0xcec4de4a21858e 0x259e3268966937b)) (q (w 0x276a51fc16713cd 0x14e422749db8c5e 0x1ac63588006889f 0x1a353c6a7000d) (w 0x1c2c0f240078d5e 0x1c2e38681e48d5f 0x9da0f2c71103c9 0x1c8413b470d8e3e)))) (q (q (q (w 0x9de39182768e23 0x105a38fc74f082d 0x1d5420b47218ea2 0x1d3e3ab84168e47) (w 0x160a20bc759082d 0x1dfc2c147518ef6 0x1d5e3bc85828eab 0x160a3acc77d0b05)) (q (w 0x1e7c33045838eee 0x1de63d186608eef 0x19823bdc7a10cc1 0x1e6c37f46618f32) (w 0x1d163cd87448dff 0x1c7a357c79b0d5d 0x1e6c2c1471f8f36 0x19863cd86608b07))) (q (q (w 0x1e0a37ac79d0de9 0x1e74353477d8f3a 0x1c2e3ce870a8d4f 0x1d5a390c79d0e41) (w 0x1e5c36547578f3a 0x1bde3cb86f68d97 0x1cf2381c7970e05 0x1e5c3a4473d8f2e)) (q (w 0x1c363cb870c8e93 0x1be23a8c7970ea1 0x1e443c746f98f22 0x1cfe3c8873e8eff) (w 0x1a3afc7910ebd 0x1e440f240078f22 0x1c8e3c8872283cb 0x1b3a35ec7730d79))))) (q (q (q (q (w 0x1dcc37146cf8ee6 0x1bbe3b986ee8dc7 0x1d2a3a0c7730e81 0x1dcc3b0474b8ee6) (w 0x1dae3b9876a8ec3 0x1d3a358c7730d61 0x1cdc39a474f8ee6 0x1bf639b86fc8e6b)) (q (w 0x1c22372c7370dc9 0x1cdc35f47098e6e 0x1b4639b86d08d7f 0x1bc2396c7370e59) (w 0x1cdc38e46f18e6e 0x9de39b82768e3b 0x21ba39bc9670575 0x5f44da47738836))) (q (q (w 0x21b4301841e8f07 0x1e460be85988f1f 0x1e5e0be88e1051d 0x17943c7854d083d) (w 0x1e3e25a887b0942 0x1e66137826d1251 0xa8c4bd80250335 0x25ec1a182a08f37)) (q (w 0x237a1a1c6370cd6 0x10ac36c479d91e2 0x16542cb81f50f3f 0x1fe41ec87fc8f43) (w 0x126c1ed86aa8f47 0xa8a437c4c50992 0x259e13c88e1831e 0x23ee47d81bb001d)))) (q (q (q (w 0x15344dac4790ae5 0xd9e1b383a69483 0xb02521c3ab0971 0x291632780fd144a) (w 0x195c2db85f10d19 0xb414f4a478c66 0x274e4e9827b1493 0xe8c4de822b03da)) (q (w 0x4ba4dec9fd0752 0x125449349fd8d3e 0x23fc1484a4b892e 0x19f410388e4949b) (w 0x6ac49442078d02 0x198c34d48e5834a 0x26f619889bc949f 0xa84016820d0335))) (q (q (w 0x1a0433e8637053e 0x294e0cf81d494a3 0x274e13d89d30541 0x97612e825103d9) (w 0x3fa47cc52f11f1 0x18d426a4a558156 0x29660d48a1494af 0x24da52dc27b13e1)) (q (w 0x29763328555094a 0x297e25380f30179 0x2986069810504fa 0xad2531c0070dad) (w 0x3ec4ad4a6584e6 0x256e3278279058e 0x12c2533c58b0c55 0x15745274a69817e)))))) (q (q (q (q (q (w 0x191c5274a6b8c8e 0xd640f1835c94db 0xda41b8881286b3 0x29be2a9841e86bb) (w 0x19f2538c6290569 0x7943944a738cce 0x29b253bc31d14eb 0x66a53cc55d06e2)) (q (w 0x10dc04042038406 0x10d401883cc94f7 0x29fe06e84b494fb 0x107a540c0df0969) (w 0x5e42ca4a838aaa 0x2a1e0d382b6950b 0x2a2603a806d0141 0xe92506c0671419))) (q (q (w 0x1e404b4a8b86e2 0xb1c15f4a8d810a 0x22e607c88b8951f 0x12e421b802b0799) (w 0x12d2548c0dd025e 0x2a5606e8a9389ba 0x18aa475c0f911d5 0x3e40074a9784e2)) (q (w 0x3f44e64a9981e6 0x86410d868c9537 0x86410d8690953b 0xa9413c82da953f) (w 0x58c5454aa1854e 0x1c7c3c085e09547 0x109e0fa8427154b 0x2a72553c1f51549)))) (q (q (q (w 0x253610c8217129a 0x92c38bc6af0e2d 0x2aae00e85989553 0x11c43adc71f0eb5) (w 0x2abe1a982b2955b 0x2aba558c1f50bc1 0x1ad43a14aaf84e2 0xa82559c01d0776)) (q (w 0x134a55ac279058e 0x27a255bc49f09ba 0xdf452749e986f2 0xb94386870e9573) (w 0x2af631385b09577 0x2afe10c82170571 0x18aa560c2190565 0x16043154ac38e1a))) (q (q (w 0x2b1e2c6862a958b 0x2852564c03f0b61 0x215a565c21b042e 0x1652566c69d0bfa) (w 0x112c2d64acf8b02 0x1f62569c44515a3 0x2ad23ecc331065e 0xf45644ad58662)) (q (w 0x191c2ae869a9593 0x200c56bc66306fa 0x216a56cc823104a 0x16042c94adb8aba) (w 0x2aae0bf8aaa95bb 0x2b7e163833112d5 0x11c620a841308e1 0x2b86214842d0b31))))) (q (q (q (q (w 0x2b8e32780fb0589 0xdb2549c49f1525 0x18dc33e4ae58bce 0x2a9a574c2a515cf) (w 0x1c543c44aeb885a 0x1a3a577cab115db 0x164a578c34b0cbe 0x17f434e4af3885a)) (q (w 0x2bde2c08ac895eb 0x19e257cc49f0971 0x17742cc4afb8bb2 0x2bfe221868a95fb) (w 0x19d2580c5350ad6 0xe42581c5dd03e6 0x127c54a4b058696 0x2b1e3378ac6952b))) (q (q (w 0x204a583c9750ce9 0x9e45474b098aba 0x2c2e018800e951f 0x2c0a586c6730b31) (w 0x66a581c5dd1266 0x2b5401686810bce 0x12b43154b0f95be 0x2c4e00d81d69623)) (q (w 0xfb258ac5fd0d41 0x12e21f6c49f09ba 0x2a8258bc49f01ba 0xd1c34749fd93fa) (w 0x2c6e0ba85989633 0x17e258ec6570d41 0x14d43474b1f8f1a 0x2c8e32f868c9643)))) (q (q (q (w 0x272592c6031245 0x118a593c08908fa 0x22423e85ff07e2 0x3fc17545ff8ab6) (w 0x3940cf82c49653 0x28dc12f83a49657 0x177a596c37102c6 0x17e2597c74f0f0e)) (q (w 0x28340074b318f2a 0x199c4f84a0d9512 0x2c1617d8b049667 0x2cd611d82410e25) (w 0x224259bc3510725 0xda41d04b39867a 0xd7c1c84b3b858e 0x2cfe398835e967b))) (q (q (w 0xe425a0c34d0725 0x13525a1c2fb0692 0xfbe32783ef01fa 0x198c44f88f10d35) (w 0x2d1e57886d8968b 0x28da48dc91b0569 0xd945114b4986ca 0x165a511c25f04a6)) (q (w 0x37455a4b4b8b02 0x1e4c2fc4b4d865e 0x99c0b383a4969f 0x296422385b096a3) (w 0x1a2a5a9c1a90b02 0x35c25a4b558be2 0x2d66333867a96af 0x29b449182331479)))))))) (q (q (q (q (q (q (q (w 0xd3c4314b5b913e 0x2d7e2f3867a96bb 0x2bf25b0c1ed1256 0x68c0ec4afd82f2) (w 0x2d961bf8a3696c7 0x1d3a4f7c9ef09b1 0x1a3c5b3c5350a5e 0x2dae11d8b4096d3)) (q (w 0x2db629a852f0ea5 0x15aa5b7c623121d 0x137c25a4b7188ce 0xcf44744b73893e) (w 0x2dde07d88a696eb 0x2de612f825303d9 0x107a5bdc5131021 0x95404e4b7d87d2))) (q (q (w 0x2e06186839096ff 0x133a442c49f1109 0x2df21f4c3e90ab6 0x2adc26a85010782) (w 0x35c07980bd096e 0x3a05ec49f04fa 0x190427280bd110a 0x12de1a7891a817b)) (q (w 0x1342280ca490541 0x129c007491b92be 0x292632c868a92bf 0x2f25c1c27916ed) (w 0x1394320849f11d6 0x139603d812e817b 0x272475c5e510fd 0x1a625c2c255010e)))) (q (q (q (w 0x27aa5c3c60506fe 0x25dc15049eb86f2 0x21404b4b8981ba 0x1a7c31d82a49717) (w 0x2e3e2e884ec971b 0x119c20284450ad5 0x2e4e18583949723 0x2b425cacacb0725)) (q (w 0x176c2c94ad187aa 0x10d41e64b97875e 0x2e6e2c08ad09733 0x15aa5cec3d50809) (w 0x1d043c34ad395a6 0xd340d682b2973f 0x2e8e0d782b69743 0x2e96221843f0b59))) (q (q (w 0x1e2c2fd4ad395a6 0x27c010809c974f 0x2eae12283949753 0x133a5d6c1b70579) (w 0x7ec0c34baf8aa6 0x2ec61838674830f 0x177a5d9c45b07f5 0x2ede3578bb58f02)) (q (w 0x27404f80210101 0x20623a857a8043 0x19244c24bb98a9e 0x2ef6295868e9777) (w 0x19e25dfc52b0985 0x26fc4e74bc18bc6 0x273e3268a04937f 0x281632285fd1445))))) (q (q (q (q (w 0xaea5e1c5d90b25 0x179c3404bc5837e 0x134c22c83fa978f 0x27441b283a29793) (w 0x1a8c39c83bc9797 0xa8c4bd819a979b 0x2f4603c80a0979f 0x67c5e9c9d910b9)) (q (w 0x21a41a380e50576 0x2f5e1ec886317ab 0x2f660438229012d 0x3a118c2330461) (w 0x2f760788bdb81ee 0x287a5efc49f09a9 0x28b44c04be1833e 0x722516c2790c86))) (q (q (w 0x67c15d4be3809a 0x2f9e0fd8aa497cb 0x12ca228c44f08a1 0x18fc5274be9893e) (w 0x2fb61d8859697d7 0x12ca5f7c2530741 0x23725f8c4e70786 0xce44b64bf389b6)) (q (w 0x2fd606c8a1092db 0x4a25fbc0fd17bd 0x15ea09ac1350276 0x231a09dc4e10916) (w 0x196431548c785a2 0x12cc01784b497f3 0x2ff60d482b697f7 0xa9c150827d1615)))) (q (q (q (w 0x181434e4bff8972 0x1a7411a814c9803 0x122c2708572846b 0x36c1e284ba9807) (w 0x301e2478578980b 0x280258ac6451629 0xb8c54b4a018c8a 0x302e2a6869c9813)) (q (w 0x32c4834c0d8c06 0x1a02607c26b120f 0xcdc33e4c11866e 0x30562cf84b89827) (w 0x1a7260bc5510d39 0x19ea60cc6030abe 0x306e2f68663066a 0xe3a60ec663170d))) (q (q (w 0x116426a4c1f869e 0x138c4564c2189a6 0x308e1a78390915b 0x15e2612c2470725) (w 0x5a42bd4c2782e2 0x220607c88808af7 0x30a6267804f09a5 0x30ae07c83f309a1)) (q (w 0x15f2616c0f909b1 0x5942bb4c2f890a 0x178c2f283cc9863 0x24760d4891c9867) (w 0x22d261ac53316b9 0x136261bc49f09ba 0xc4c1484c3987e6 0x22dc30883a49877)))))) (q (q (q (q (q (w 0x2340a646118d3a 0x18b431a8c28987b 0x31062a588b8987f 0x232a61dc26b1875) (w 0xcc44634c438662 0x31162a48572918f 0x2d62623c1530729 0x8ac30e4b598bc6)) (q (w 0x23f62a088fc9893 0x312e2a186690a05 0x19e2626cc29001d 0x31462598c4f8c6a) (w 0x267a629c4310866 0xd3c15a499f84d6 0x15ee2a8857a98ab 0x28262bc4a51851))) (q (q (w 0x232a62cc48900f6 0xcf44fc4c5b867a 0x55c1c849f98cc6 0x317e1fd84ce98bb) (w 0x134a5f4c3c317d1 0x193c1624c61894a 0x2bee57d859298c7 0x15d2632c1bd0581)) (q (w 0x192455c4c678a56 0x19242f889849573 0x2c962a68b2498d3 0xb12635c7030369) (w 0xa82636c64906fa 0x64449a4c6f8592 0x22f46364c718592 0x16c42d6819f0be2)))) (q (q (q (w 0x31ce1838390917b 0x255c4bb837714b5 0x98412a8a5b83da 0x134c1fb895e98eb) (w 0x24a24afc64b09a2 0x2e8415b8349014a 0x9344614c778566 0x31e632682bc9187)) (q (w 0x10b463dc4f5082d 0xfb632583ec98fb 0x1b624a0c64d1281 0x1f2a63fc35306aa) (w 0x8840d84c81867a 0xa8a641c5ad0b62 0x321613c82cb01ba 0x321e06280cd0d69))) (q (q (w 0x107a47ec4a511f9 0x2eea644c47508fe 0xbb40f64bbb91e2 0x322e33e8679041e) (w 0x2eba3ccc7990521 0x1aa25d7c647094a 0xa54135826f003e 0x2eda646c4af0522)) (q (w 0x19d42168ac703f6 0x3a45438188991f 0x1c4c38786b10dee 0xadc02084c69923) (w 0x10fc1f24c9381d2 0xd3c2998902992b 0x238606f88e0992f 0x221264cc0fd11a1))))) (q (q (q (q (w 0xde415d488589ba 0x27aa64ec1b71937 0x17642ca49eb8c9a 0x22be45784c4993f) (w 0xa8a650c5e5116d 0x19144c24ca38c76 0x1a72653c5fd194b 0x1362654c5f10a56)) (q (w 0x32b63508cab8c6a 0x32be32c85330d15 0xc82658c5df0ce9 0xc865e589d113fe) (w 0xe924ffc2f51545 0x9fc15e4bcb82da 0x32d617a88f49967 0xc6c1de873f0e51))) (q (q (w 0x32de31a84b88e53 0x15f24d6c0bf1359 0x19743154cb988aa 0x32f621285289977) (w 0x32fe24584e70af9 0x2c0421f86211225 0x330e13f89f09983 0x23a2662c5fd1775)) (q (w 0xb2c5164cc7866e 0x31062708c40945b 0x259a5f4c4dd17d1 0x19044564cc98592) (w 0x332e31f869a915b 0x32625fbc64f17ed 0x198c1a14c998c9e 0x281e1638a068687)))) (q (q (q (w 0x291a5a2c6491689 0x7c45814a478c5a 0x2d5e2518b569607 0x23225adc64716b5) (w 0x63456f4ccd82fa 0x14142888416999f 0x334e2c0893a99a3 0x1a0457486351829)) (q (w 0x305606e833d0cfa 0xa8401881dd0335 0x18d431b820d0972 0xcf44718ae90d02) (w 0x24943d941dd81ba 0x1e5c65a8790924b 0x294564892899ab 0xa4c147821905be))) (q (q (w 0x9ac49c82b703aa 0x7cc1474cd78352 0x6a41358cd703aa 0x2b2e56581d499af) (w 0x9ac66b80130525 0x5f42c081a903ae 0x33663c685fa99af 0x1ad466dc7550c55)) (q (w 0xf6c1ec80e7055a 0xab626184c510c6 0x4ba66ec1850525 0x238a34fc69f02ca) (w 0x10d43404cdf8cca 0x338e0d48a1e99c3 0x13ba469c2cb11a5 0x33962bb85790916))))))) (q (q (q (q (q (q (w 0x339e16f82e10565 0x8644b9c9730b5d 0xf642d64ce98436 0x290a676c58119d7) (w 0x130c2028cef8922 0x33ce3318b1499e3 0x33d633186490c79 0x33de2f3833b0d01)) (q (w 0x122c27381710af9 0x1c843b7853c99f3 0x12e420684b499f7 0x9cc15b440d9212) (w 0x1b240674cfd81ce 0x11042044cff8d46 0x62a680c3d3112a 0x90c2394d0383e2))) (q (q (w 0x341e29988689a0b 0x33fa65cccb90aed 0x1362684c0e701d2 0x15e2685c6470a92) (w 0x136c2594d0d890a 0x31be13c8c6e9a1f 0xad4159803d01d9 0x197429b868a9a23)) (q (w 0x21c6438868c9a27 0x1b6268ac74d07c9 0x107a68bc5370a72 0x15aa23dc48708f6) (w 0x119c36c4487884a 0x1efc26f87b69a33 0x347607284c49a37 0x32f468fc7230ed1)))) (q (q (q (w 0x2ab412286d8997b 0x194c68d87b4848b 0x348e35186b89a43 0x34960c486b10df5) (w 0x6c638787030361 0x1a42693c63f1245 0x14cc3484d298a72 0x34b631587771a57)) (q (w 0x2cd2697c58117d9 0x34c61c883950692 0x34ce0d683551271 0x129c32780f509a5) (w 0x34d60be8292894f 0x19e2466c8cd1309 0x83c0974d378c6e 0x1d9429242118422))) (q (q (w 0x6c6924d398e3e 0x24e2692c28f0522 0x31fc36c8a330442 0xc4417f851d0a16) (w 0x12c414685989a77 0xf4c2614d3d8762 0x321c3aa4d3f8a72 0xd026a0c3d907b6)) (q (w 0x2cfa6a1c1e703d6 0x60c1474b3f83ca 0x351e164896a9a8b 0x1d4a6a4c0a519fd) (w 0x17e26a5c5310a5a 0xeb44934d4d8436 0x31963268c649a9f 0x12e2470c2c911c1))))) (q (q (q (q (w 0x189c49d4d5181be 0x1d241f2493b8526 0xfdc6164d538ea6 0x35562d382b2985b) (w 0x7626abc1a90565 0x9ac6ab4d598352 0x356e07489269aaf 0x6a44a24d5d81ce)) (q (w 0xaf45f182be9abf 0x3586322869897c7 0x34526b1c16b0299 0x1c545984d158d6a) (w 0xb141e886a49acb 0x18aa6b3c64d0b6e 0x39c2624d698ea2 0xbc05a800e9ad7))) (q (q (w 0x2d635484c6805f 0x343a6b6c9830565 0x127c5fd4d0f893e 0x1c040fb870a9adf) (w 0x27ce4f984b89ae3 0xae26b9c2790579 0x35de50e8d758982 0x35e60fb81ff0b29)) (q (w 0x1c526bdc307071d 0x21726bec2f70606 0x9bc4724d7f90ce 0x5ec1474d8184da) (w 0x2af44874d83860e 0xc2c36c4d858352 0xec46694d8785f6 0x362e0bd81da9b13)))) (q (q (q (w 0x1825e9c3d917a5 0x3a44f64d239a46 0x6a45e949ed87c2 0x363e37b870e9b1b) (w 0x2af60d48abd0565 0x35b26c8c631053d 0x3143544d938a56 0x36146ba8d6c9b2b)) (q (w 0xfea6bac1a9069e 0x196433a4d9780a2 0x366e35887069b33 0xa3a6cec50713ad) (w 0x18946754d9f82fa 0xed42cb4ceb90ba 0x12c1fd4da182fe 0x368e1d884b08097))) (q (q (w 0x2f5a0ccc02d0331 0x9b41474bd78a66 0x14d42f9868a9b4b 0x152c26d85749b4f) (w 0x36ae57b86b09b53 0xf6424c85370985 0x36be2d581d69b5b 0x76a6d8c6b11669)) (q (w 0x11ca6d9c1790482 0x3c406a475b8eb6 0x165a06ac4a30502 0x28726dac17f0772) (w 0x2bca6dbc1ab07c2 0xd2c5914db9875e 0x36f616f8a329b77 0x36fe38781a70d55)))))) (q (q (q (q (q (w 0x370632d82ff0ce9 0xe9a6e1c2c910c1 0xb9c0804dc5859a 0x371e05f84b485cf) (w 0x37261a8834b0e25 0x130a6e2c3691b89 0x35326e5c6250d12 0x543554dcd922a)) (q (w 0x33f40ea81d901d2 0x374632682c49b9f 0xa3a6e9c447082d 0xec43cb4dd583e2) (w 0x376630f85ae9baf 0x2d026edc05d0811 0x3a43554b41847e 0x377e0e689389bbb))) (q (q (w 0x16ba6f0c1af13d9 0xa3a6f1c21d044a 0xe3c6f2c939039a 0x298c6884de784d6) (w 0x5f41d8893a94c7 0x37a60ac8c249277 0x1aaa6f5c04709b1 0x1040ec4ded819a)) (q (w 0x37226f7c3e50076 0x35226f8c3950612 0x124c43284c3007e 0x4c0bf81da9be7) (w 0x37de2a88ab89beb 0xe3a6fccd53098d 0x131a6fdc3930232 0xdc4c34dfd87c2)))) (q (q (q (w 0x261e0d583e103b2 0x534024822f0391 0x1d046e48d289bff 0x2bca700c3bd1262) (w 0x17ec2d74af3876e 0x380e27b862a8b5f 0x28540ea817913ad 0x381e2238a489c0b)) (q (w 0x149a704c5390986 0x149a705c7230ed2 0x15446034e0d882a 0x15441be869c9c1f) (w 0xdf46534e118bfa 0x38566a68b229c27 0x1c3a70bcdc90a72 0x1a323c6c78d1c2a))) (q (q (w 0x105c6a68af30c3e 0x2bcc3904e158f2a 0x17e4175878b0c4e 0x1c5407f8b230cbe) (w 0x385667d8e150dca 0x121c21f85050ea5 0x3866249856b0986 0x105a4fec33d13f9)) (q (w 0x5944fe4e1b8a16 0x387e2ee86749c3b 0x38860d48cfd124d 0x1f2a640c3311901) (w 0x1f2e3ed87c91442 0x2092510c8911049 0x388e40d88031bee 0x3222712c2e50e21))))) (q (q (q (q (w 0x15440a485790212 0x85c0da4c8982d6 0x38a713c1d703b6 0x38e56a8adf005a) (w 0x75a714c5391c45 0xcc45284e2b8082 0x38be0b88ce49c5b 0x149a679c37119e5)) (q (w 0x7843884e318eca 0x195c3454e338316 0x316c4294e358cfe 0x38de32d8cb098b7) (w 0x142c38f86d90f02 0x38ee13c8c6c9c73 0x6d271ec65b0ce9 0x340c0c581d903be))) (q (q (w 0x1c247134e3f9c4e 0x38c2721c4171c83 0xbaa718c71f1c72 0xbec71b4e4594aa) (w 0x197c2d5868c9c6f 0x39261a7868c9c8f 0x2f0419e86630fb5 0x1dec3154e4b9196)) (q (w 0x1c0437d8e3e9c9b 0x3452727c6a70d62 0xae40d38417075a 0x111429b834f1aea) (w 0x1f6a728c493098e 0x76262dc85b18b6 0x1842729c1d71a06 0x214c428816306e2)))) (q (q (q (w 0xd6a308c7d90faa 0x100c5e6435b844a 0x15446724e55802e 0x39662f18a3a9caf) (w 0x2cd46f8cdf10725 0xa5272ecaf11cb7 0xc6a72fc17d060a 0x7fc2f04a7594ea)) (q (w 0x1b62731c2951cc3 0x1c42732ca49088e 0xccc51b4e678d62 0x147420b4b2d965a) (w 0x107a734c5370a72 0x1994735c4ef08ea 0x19f42bc85770bd6 0x39b60b88c11066e))) (q (q (w 0x112c38085ad1c4d 0x76c10b86d90e16 0x60c14a4e6f83ae 0x13dc6e94e718606) (w 0x37246e9c68f0d22 0x1ab41624e738d62 0x19f41d2862d040e 0x218c1128e649ceb)) (q (w 0x7146b34e659492 0x15fc2c0800f0f7a 0x2b44fe862b01b2 0x1aa413c81650146) (w 0x22ec1a385f10f5e 0x1ea43e0868f1a26 0x194c3d687b10f72 0x27f62c484c3007e))))))))) (q (q (q (q (q (q (q (q (w 0x2d3e1f2874b169d 0x13dc286850b13f9 0x27f61dc88650926 0x111c345865711c5) (w 0x1ea429387650e3e 0x39de3e084c30852 0x1841c78db31b91 0x2cd472e8153023a)) (q (w 0x2bc420b874f0d7e 0x1a2c32b867c9cf3 0x70413c8dd09cf7 0x39ec1a7892b0f5e) (w 0xf7c69487bd068e 0x1f0473b8e79088e 0x130c01f842901ca 0x12c41d883b910ca))) (q (q (w 0xc2c70f4dd18926 0x374432c8e651c3f 0x130c3d687b115e2 0x374624984b10852) (w 0x1d240568ac507c9 0x111c20b87530d6a 0x2b1601f8a490cb2 0x124c25889fd1ba1)) (q (w 0x1ea459c87c093fb 0x1eb46e8c7c31673 0x39e6286850b1cef 0x39c73dcdf70f5d) (w 0x182c1bf89849cfb 0xf7c3de89858c8a 0x24ac73e86b5082e 0x124c261803f1122)))) (q (q (q (w 0x1ea40b28e569cfb 0x1f0c73e87c10a42 0x12a432987ad0f72 0xee42148865097a) (w 0x124c25889fd1cf2 0x17d4138871293fb 0x2b3c52c862b02f2 0x10f44a74e578b02)) (q (w 0x39c3588e571a2a 0x199416385d90f5e 0x38b43e186810cae 0x1f0444e833111b6) (w 0x21942c4803f0f5a 0xec41dc84930986 0x1f0c1b88c889caf 0x39e63d987b90f52))) (q (q (w 0x395c290850b158a 0x130c43280e513fa 0x12c41d883b90852 0x169431549fd8926) (w 0x105427b8d1307ca 0x38fc0a98060958b 0x24c429383df1cba 0x1bf435f8767158a)) (q (w 0x1d0439e86ff0e8a 0xef405687390e86 0x130c01f8429179a 0x394c37e87548e8b) (w 0x16dc056819f0c56 0x13dc68985f10d52 0x1bcc3818e3e8ecf 0x1d9c72bc71f0ea6))))) (q (q (q (q (w 0xf643de85850c9a 0x1ebc3a283d30806 0x130c01f83d10852 0x34043a945858f76) (w 0x1aac72a8bcd09ee 0x10a42c280e71176 0x219424984c3007e 0x1d162e487b28b0b)) (q (w 0x1eec2c287678766 0x7542d581b48b0b 0x19d420b81fb0e12 0x77c120830b088e) (w 0x39945248b5d0cb2 0x10a457885850a16 0x219424984c3007e 0x1eec44b87c08b0b))) (q (q (w 0x2c7272ec5850f86 0x15441be862b0bfa 0x1ebc2c187bd0c92 0x39c056873907be) (w 0xfc5e683bd1262 0x1ad40738e3e963b 0xf6420b86fd0e12 0xfc58e83d30806)) (q (w 0x39fe2a1841e963b 0x397428587671639 0x130c43285850f86 0x1ee424984b10852) (w 0xab471f45858f76 0x1964498840307b2 0xab620b87090dfa 0x5c00f8daf1aa5)))) (q (q (q (w 0x292422382ad0766 0x10a462187c10a16 0x219424984c3007e 0x15da156c7bb0f5a) (w 0xdc40b58c8909de 0x1f0429087a90aa2 0x1ec415687c3113a 0x194c3d687b90b0a)) (q (w 0x219407284bd0952 0x394a156c4930962 0x38fa277c62b055e 0x160c3aa86f30e12) (w 0x18ac27b8e568b0b 0x1d9e72780ad0b0a 0x1d5437d84f709dd 0x200444b87fa89df))) (q (q (w 0x39043aa4b1d8ffe 0x3aa644c1d70b52 0xbec7184daf8d66 0x38f2718c50b0db2) (w 0x38dc3854e4185f6 0x389c380877d8efa 0x85c1208e3107be 0x5c00f81db03ae)) (q (w 0x24b45e64e378852 0x24b672a83d90352 0x393e1d983d3124d 0x393c35a86b109dd) (w 0x24b472a84930766 0x13be214803f01ce 0x39ca156c9fd0559 0x238c3d449fd8d6a)))))) (q (q (q (q (q (w 0x144c3e088e38a2a 0x2cd42d58e049caf 0x1a2c223874f1aa6 0x14145788e570cae) (w 0x22443e14e058f62 0x1ea419e8e051cbb 0x130c01f87ad0f82 0x145428988650926)) (q (w 0xf7c0d286d89c0b 0x31ae635870e9ce7 0x28864118c811441 0x3812740c2e30c55) (w 0x3aa702c4290762 0x334449886db0006 0x1a2c45d84471d07 0xfc2148e570cae))) (q (q (w 0x1d9a72bc7b10a0a 0xecc1e9840309de 0xfc214849310ba 0x395c4fc87c289df) (w 0x1eb43dd87c10f52 0x130c27785150a26 0x34a23b3c8650926 0x7c22381d70562)) (q (w 0x24b472a8bcd1aa6 0x3a0a4fcc03f01ce 0x1d9a72bc5050852 0x162458747679c0a) (w 0x17645428712961f 0x38d41a983550c3e 0x33442238d290d16 0x1ebc07386b50d62)))) (q (q (q (w 0x1eb43e087d9161e 0x130c28a8513007e 0x1f0a542c8650926 0x22763d687c1113a) (w 0x1d9c28983b9150a 0x1ef41b48736950b 0x2c3e072893110be 0x75c0cf89c50575)) (q (w 0x25b40ba8b0f002e 0x1ea43d782c715be 0x3943d687bb0f82 0x13bc44e84c313f2) (w 0x130c4328767150a 0x144c28284290926 0x124c25882ad0a2a 0x13be44e87b0855b))) (q (q (w 0x1d9e33e89430745 0x18b432b8b19057d 0x27e64e282be9287 0x1a0457485d91635) (w 0x143428f8926950b 0x4c5894b0f8192 0x2c6e06486a89627 0x34a6009801b03b5)) (q (w 0x34a412089631a99 0x111c1108b0f1be6 0x35d41a786911ada 0x124c261803f014a) (w 0x2cd24b1caf110ca 0x2946948daf9b5e 0x2bc44b186a9007e 0xfc15680a50f62))))) (q (q (q (q (w 0x258e43284930986 0x1872702c66d1ced 0xb1434a88f10422 0x1924247816f180e) (w 0x1ebc3d487a504f2 0x91c0cf87b90f86 0x6c69481d70472 0x39405f8df30026)) (q (w 0xfc0528b1b10ca 0x1a5643284930986 0x1ea43d2816f1c1d 0x38d612387b90f86) (w 0x1f0a741cdf31a52 0x147c28687b91cfa 0x14843e088650192 0xab44b187b11d06))) (q (q (w 0x310c54287ba92c7 0xac47214e7d8662 0x292443184470b56 0xfc3e0851d0a16) (w 0x4c00d8e7d03ae 0xab425780bf1be6 0x130c143896310ca 0x2fc73e4e438926)) (q (w 0x390c29087c1095e 0x258e14382ad12c6 0x130c721c03f0d51 0x19742fc86929cfb) (w 0x124c73e4e83882a 0x2b543d74e7d90ca 0x3a1611e870e95ab 0x3a1e0bb83030529)))) (q (q (q (w 0xa540ed83851305 0x3a2600b801f0526 0xbd4745c8cb0f75 0xa4c148817d1d1b) (w 0x3a1c74489fd04de 0x130c01f84b10852 0x3a3e3d688650926 0x3a3c6cac0cd1b29)) (q (w 0x219424984c3007e 0x3a244fe4e8f8f5a 0x27f62588e870852 0x1c3c59a8303183d) (w 0x12c2748c6ab0d62 0x68474880cd1d12 0x2bc474780e71296 0xfc4b187ad0f62))) (q (q (w 0x3a2643284930986 0x3a3e0bb81f30529 0x76a748c65d082d 0x1c546e94e9383ea) (w 0x382a74ac23b070a 0x1a3c348865d088e 0xf640da81d89d2f 0x1d0438183bd0806)) (q (w 0x3a5c1a88dc90e1e 0x3a5657889071d2a 0x393c0f183531d05 0x1e545e6892d10d6) (w 0x232435a817d02ee 0x130c01f826b01ce 0x124c258842910ca 0x393c6a08cba925b))))))) (q (q (q (q (q (q (w 0x31424983b1075a 0x3a5e22385f89d07 0x197c15986930352 0x1a4e0f1835304e2) (w 0x1e0a4b1c9630f59 0x1ea2731c17d1cc6 0x232c72783370a1a 0x1e2473187bb077a)) (q (w 0x130c01f86b50e86 0x12c4214866d10ca 0x2b9c73a4e998926 0xbd41b4816b1ceb) (w 0x3a6e072826f0522 0x5ec1dc8e8d0529 0x21943d78e9b1d32 0x24b2746c4930962))) (q (q (w 0x3a34496c8c902f6 0x3a662df87bc9d1b 0x1eec0be84af0b31 0x30442ec83371196) (w 0x3a3674680cb0f52 0x3a6e20183d91c4d 0x76c74ec0951a45 0x335274fc1f303fa)) (q (w 0x3a7c1474cd58762 0xd4c387808302ee 0x108c68a8d5706aa 0x1d0c74183bd0822) (w 0x33435586c7190e 0x21aa741c26b018a 0x3a22750c26b02ee 0x39f2744c9631d1a)))) (q (q (q (w 0x5f41dc829304de 0x3a82746c4930962 0x3a243dc4ea182fa 0xfc74a88229d13) (w 0x12c421488650986 0x399274ac2910926 0x3a54751c50b05fe 0x5dc73e826f0522)) (q (w 0x10a4261817b02fa 0x399274ac4930962 0x27f4411850b0622 0xa4c14a826f04da) (w 0x2194261803f1d2a 0x399624984b10852 0x9bc1488ea30f81 0x124c25884290986))) (q (q (w 0x2924286831a9d2b 0x1c9471385ab1ce6 0x3a3c38786af0e06 0x75c0ed826d042e) (w 0x5ec00b8293052a 0x10a443284c3007e 0x3a52751c4930962 0x39f4137829302ee)) (q (w 0x365473283831d46 0x219424984c3007e 0xc441aa870e9ccb 0xa3c3e08e9590c6) (w 0x1aac3ca86931d42 0x39c49680cd190e 0x3a244b18e6504d6 0x124c43284c3007e))))) (q (q (q (q (w 0x2c6e0528b1a92c7 0x389a732cad50f59 0x1b5c390870510be 0x1c0c7134e898da6) (w 0x75c3878e731d4b 0x144474480ea9d4f 0x37cc009801b0a0a 0x124c261803f1636)) (q (w 0x352258dc865014a 0x124c261803f0a2a 0x111c6e64e8990ca 0xac40d485110d22) (w 0x6c69481d70a0a 0xab458d8e890026 0x258c24984c310ca 0x217c42e89309637))) (q (q (w 0x197c16f868e9b9b 0x372411086909d13 0x100c54f831b03b2 0x354c3a786d90e5a) (w 0x144c288850519a2 0x38043944ea99d12 0x3a24754844707a6 0x39f413782911b9a)) (q (w 0x130c01f817b02ee 0x1414258851510ca 0x124c2898e8d0a22 0x27f47518e7c8e53) (w 0xfc394829304de 0x365443284930986 0x219424984c3007e 0xc6c0f981d48e53)))) (q (q (q (w 0x3a5a4fec34f0562 0x355c49c86910342 0x3a841478e9513fa 0x1aac3ca87270d26) (w 0x39c49680cd190e 0x2c6c28a872904d6 0x219424984c3007e 0x225c4b2469392c6)) (q (w 0x384c42647279026 0xeac3938e5910a6 0x21146fb88528e4f 0x121420f4729901a) (w 0x1aa24b1c479125b 0x27f601f896582f6 0x390c00b8daf03b5 0xfc4fe829304da))) (q (q (w 0x142c39387c093fb 0x2f341ff83d91c9e 0x10a40ba817b02fa 0x35e433985e08e4f) (w 0x1c0474d8bcd0f06 0x10a435a86a70f12 0x124c261803f0962 0xa4c313829510ca)) (q (w 0x1434285831a9637 0x85c3578ea70e4a 0x5c0eb81db1d1e 0xa4c14a826d1636) (w 0x12c421489fd0e4e 0x219424984c3007e 0x1cfc1e983bc8e4f 0x149c3b287690e3e)))))) (q (q (q (q (q (w 0x1d3c3ac4b1b8852 0x38061e983d91b5f 0x24c439c83df0b05 0x19c43158e01077a) (w 0x252721c4291636 0x39660ec806108de 0x390c2858e5d0f81 0x393272ec2f50926)) (q (w 0x39361e98e010e9e 0xf7c33087590c55 0xef449887390e82 0x148428682fd1c9a) (w 0xa4c148817d1cba 0x10a4393800304de 0xab424984c30962 0x39843cb46618d26))) (q (q (w 0x397632482c48e4f 0x39f628e850b0ea5 0x75a121c2431d09 0x1c3c12182171a46) (w 0xbfc6d242438d56 0x38362088e0c9b4b 0x11bc048c0910495 0x11be74e81d88497)) (q (w 0x2396472824303a9 0x1e5c68a86731c19 0x32c257879119a6 0x3a16643876d019a) (w 0x130c01f8d950cc1 0x1aa2746c8650926 0x130c01f8e95814a 0x3a7643284931d2f)))) (q (q (q (w 0x198434986950f59 0x1c240da46959d1a 0x3a8e1e983d9082e 0x39dc28e850b1cf2) (w 0x34a40eb82170f62 0x3a7406480130036 0xfc07286610d26 0x3a3443284930986)) (q (w 0x1d6470146618d2a 0x12c40be84291c9e 0xf64249826b1192 0x380e0e7840a8d2b) (w 0x6843874e8d9272 0x2f32754c1d51d3b 0x31da755c4b10852 0xb8c3bc4ead8352))) (q (q (w 0x5ec4644eaf89ee 0x1a547554eb1819a 0x3ac43588493199a 0xbdc59a8ea89d67) (w 0x3ad6135828f0606 0x1de421282e91d19 0x1db425784f70a4e 0x3abc1474e8d8196)) (q (w 0x18ac73e826b1d1a 0xf4c249826b1a82 0x39f45708e609a83 0x5f41d88dd70f22) (w 0x1ad43c483d31a82 0x3a47598eb10d56 0x1db47064d4181ce 0x1cc72c4dd78d6a))))) (q (q (q (q (w 0x10bc212846e9cb3 0x1d8c10f8e599cb2 0x1aec35586c30d6a 0x20c72c4e618d4e) (w 0x1b0c35a87631cc2 0x1a9c35d86ab0d8e 0x92a72ccd150352 0x1094048424b80e6)) (q (w 0x74c041824b085e 0x1ad43b18e5919d2 0x6a438c86c70d86 0x1aac375815f1a2a) (w 0x88e11180828497 0x9ac0bb8ead0495 0x92e0658dd71a2a 0xa3c0f98ce70485))) (q (q (w 0x34540d4824b03aa 0x92e065826b1bae 0xe3c174834d0e1d 0x5743ac82470c56) (w 0xc1c0bb8d311d5a 0x1d8e375826b1d6a 0x1cc32d8e9d08dd 0x1d6420884490c56)) (q (w 0x1d343588d15192a 0x104635586c30d6a 0x1c3a64ac6ab1cf9 0x73432d89390432) (w 0xf7c3ac84110c56 0x124c1358177192a 0x396606586b10d56 0xc4412188e50821)))) (q (q (q (w 0x57c72c828f05fe 0x1ac4249826b0ec6 0x3a1406586ab0dd6 0x3ac47598d410496) (w 0x266a125c0e901ce 0x1046429884d0aa2 0x239615982e90c55 0x47c08d8d3109dd)) (q (w 0x92c1568df30d62 0x3a424984c30d26 0x1484330886501ce 0x130c12582ad1be6) (w 0x1a4c33088650926 0x13bc0648e7689df 0x2194261824b055a 0x350624986610d26))) (q (q (w 0x1d7432d8d050e29 0x1d4420b87210c56 0x10946a08e7d0a16 0x7469483d30816) (w 0x75c15781a90342 0xab4277801b0026 0x219434984c30496 0x1ec2682c4930cc2)) (q (w 0x34146a0ce351cf2 0x13bc69480c901ca 0x2194261824b055a 0x341624986610d26) (w 0xbac2398247063d 0x1e1c27c872d0ec2 0x178457784270f12 0x1b94722442783ea)))))))) (q (q (q (q (q (q (q (w 0x142c70d86730db2 0x7d41e9840b084e 0x2aac570861f1a82 0xac41578d051b6a) (w 0x34a406481d70342 0x13bc009801d0036 0x394261824b055a 0x1a4c249866110ca)) (q (w 0x393474082908497 0x124c7008e4f04de 0x334464384b1084f 0xf4c24985050a22) (w 0x2194261803f09df 0x34b227cc5130926 0x1cfc17b83870b06 0xef4148856b0e72))) (q (q (w 0x9bc42f843f088e 0xfc4fe8e570006 0x141443284930986 0x3aca330c4af0a22) (w 0x2194330803f01ce 0x12bc27c84930986 0x2f3472a8d8a8cc3 0x18ac6e687588e7f)) (q (w 0x5dc396831b05c6 0xa4414987430e82 0x1d86001826f077a 0x75c13682171d4d) (w 0x5ec7588e8f0526 0x1d845e68e550e7e 0xfc28a84af0cc2 0x13e443284930986)))) (q (q (q (w 0xe3a330c5110a0a 0x3ad40ec828d0562 0x38640ac86a91a46 0x29406686b10d56) (w 0x219424984c3007e 0xa3c6ef86a88e7f 0x386413682f70712 0x33435886ab166a)) (q (w 0x124c261803f014a 0x12c427c88650e7e 0x15aa1c4c4930cc2 0x1cc0e7809302b6) (w 0xba40f0828f1272 0x9ac31587791d5e 0x10fc22487591d2a 0x1bac36186b110be))) (q (q (w 0x130c01f80a50d56 0x3abc1748de48893 0x3a54135862b0ef2 0x334442f84490eb2) (w 0x33464386b10712 0x144433084b1014a 0x130c01f85150a0a 0x107a174c8650926)) (q (w 0xba412543898abe 0xba612585130d26 0x144c3498dd11639 0xba6174824b0a2a) (w 0x112658e88db1131 0x398a27cc7cb0f8d 0xee413786b50f12 0xa4c28885130cc3))))) (q (q (q (q (w 0x1e42349c17d0962 0x1e2428884af0e4e 0x219401f8693190e 0xba412584930986) (w 0x15aa349c24b0a26 0x2954175831f0716 0x1bfc39681b50562 0x10fc3c087890dba)) (q (w 0xfc5538ab115de 0x187c2c081f5042e 0x36d455581d70c4e 0x37cc009801b1bea) (w 0x92c28285110a2a 0x219434982ad05d2 0x92c28984930986 0xab61368b348497))) (q (q (w 0x2032174c3db084d 0x28ea18fc8971572 0x178c46582f51356 0xeb41ed8e4e884f) (w 0x1b0e01d8e2a8d27 0x1b762958ab90f5d 0x1f0237fc03703ad 0x1cfe12587278dba)) (q (w 0x1b0c263803d0dfd 0x1bfe39f87c28d87 0xc1448382ad071d 0x1c8c6e487690a4e) (w 0x12c474384290e9e 0xe44123815c855b 0x5dc1468dc9071e 0x1ea40b28ce48e7f)))) (q (q (q (w 0x12f425486530f72 0x1da606587618a56 0x14cc29b8539055a 0xab624986ff0496) (w 0x1eea3e3cae1082d 0x14ac18f47cb884e 0x1f0218fc7c30f82 0x1f2e25883ab0f96)) (q (w 0x1f4c4d5c5e31821 0x1eea4fec8451036 0x27f43d887a91cda 0x1f0406584bd0952) (w 0x124c18f85330f96 0x2b8433047cb8a56 0x19860be84b10526 0x1bfc29b85390f8d))) (q (q (w 0x5f43618661190e 0x124c32982ad0f96 0xdac52742ad8496 0x16420446618c92) (w 0x5dc18782948dff 0x31f413786b48f8f 0x12c43c182930772 0x111405a47cb82fa)) (q (w 0x1f2c1dc826f13fb 0x5f424984b10526 0x131c07386a28f97 0x10a42938b1b0eca) (w 0x295607380b08ecb 0x18ac22585b30eb1 0x1ddc34a84170342 0x3aac35a8ea11922)))))) (q (q (q (q (q (w 0x45c52a80070d62 0x13d46498eb105fa 0x12c4214826b0522 0x1a5646481770926) (w 0xba43bbc0e7098d 0x14cc6a589310d56 0x10a434a87650a62 0x324c75884b109ea)) (q (w 0x14f2174c49304d6 0x13ec34ac7751bae 0x3ab43aa862b0e7e 0x321c0658eb502ee) (w 0x1a8c37386ab0d62 0x9ac64982e9018a 0x31ea27dceb10926 0x32c34a84150826))) (q (q (w 0xbaa209c0c5190e 0xa3443583530cbe 0x16ca39fc26b02ee 0x1d960d48d570d12) (w 0xc6c0ef80831d3d 0x1d943aa862b05c6 0x108c39f828f0107 0x14e407f8417075a)) (q (w 0x57c2098e830a6e 0x321c065849304d6 0x1b8435187250dce 0x31435386c5000e) (w 0x321c065869485c7 0x1a1c66d43ad818a 0x104e15b82b50352 0x104c26084050105)))) (q (q (q (w 0x57c07f873f051e 0x149c7068425075a 0x32c27d82e309ea 0x1c943738c870eda) (w 0x1b1400386e10d46 0x92c17480c50d4e 0x124c1358c931d62 0x17f46b04083855a)) (q (w 0xb8e2988cd081ff 0x92c1748c870106 0xab4249826b1926 0x2b8427a85268107) (w 0x321c3b680cb02fa 0x5f44648c8705c6 0xab41358c930106 0x2ed2041c24b0926))) (q (q (w 0xa540bd8e870d46 0x2d8a156c29104de 0x1d3c36c8059166a 0x8ec35742e39262) (w 0xf42ef81d90f02 0xb8c22284c7006e 0x188c1368675055a 0x3a1c14a829102f6)) (q (w 0x393c05a42ad860e 0x2d6249826f179a 0x69429e89d70b65 0x1c8436c87510ede) (w 0x73c20442e38ea6 0x1d0c3aa83bd0b66 0x74c0e7822685d3 0x160c0d285b283a7))))) (q (q (q (q (w 0x74c20483bd0e72 0xba439a871506b2 0x1104226844b0a72 0x19c4721862b05c6) (w 0xa4c148817705fe 0xab42898521016a 0x124c25884f50a3a 0x76411e8472816b)) (q (w 0x1643ae81a30812 0x24c439086d907b6 0x1d043c38cb083a7 0x131c01b8409077a) (w 0xa240e984450882 0x1b0c0bb862304da 0xef43a08758847b 0xdc01e84090b66))) (q (q (w 0x18ac26384410896 0xbfc3388e4303a6 0x1b0c0bb823d0522 0x14742898521016a) (w 0x2d624984b109ea 0xc4410b8ea71cdd 0x75c0ed862704da 0x5ec00b8293052a)) (q (w 0x13d428e80b50002 0x39f205ac4930962 0x124c36186ab13fa 0xa2c0e9c0c5019a) (w 0x10ac2ef423d816a 0x19241b5869a8513 0x1a6c322880e855b 0xd663d8835d055a)))) (q (q (q (w 0xeb622280eb098d 0x321c00384170dae 0x1e06280cd0926 0x13ee1ed8059080d) (w 0x149e28e823b1c71 0x149c1c78dc90a79 0x144c3a787210ede 0x2cf2293c51d09ea)) (q (w 0x794377873102ba 0x1d443c245838e26 0x38f431586958bbe 0x91c11d85830cb6) (w 0xdc01e81d90b66 0x11142258539098e 0x147428984930a4e 0x14f432c8cb08d8b))) (q (q (w 0x1d3c39087870ede 0x1c9628e84f50a26 0x1a5631586950ce9 0x16cc34a865706b1) (w 0x14e4263803d0f86 0x1b1439284450896 0x74c0bb828d000e 0x2d411e84f50a3a)) (q (w 0x20c290824b0a56 0x74c3e540078926 0x124c003817d0d86 0xba2003c0830496) (w 0x39c220844b0d6a 0x390c31584c705c6 0x14740bb82ff0ce2 0x232427a82910a26))))))) (q (q (q (q (q (q (w 0x324c75885210962 0x16ca05ac49304d6 0x86423741d38352 0x1cc64881a11272) (w 0x1a8c360826b02ee 0x1cc338828e80e7 0x74c3aa862b0cb6 0x112c202876302be)) (q (w 0x39f42228441089a 0x148428984af0a3a 0x1b9c35586b1190e 0x324c05a80c50d46) (w 0x92c758849304d6 0x24e2039c0070106 0x1c4c0d089450432 0x31417f83110d62))) (q (q (w 0x1cc0be88c9051e 0x1c1358eb11926 0x38fa003c4930106 0x2b426389fb0806) (w 0x131a039c3bd0d6a 0x20e075853d1c8e 0x20a05acce50f71 0x389c390876f0da6)) (q (w 0x20e0eb874f0e0e 0x159c44d83910121 0x78c17080830aca 0x1c4471281db03c2) (w 0xc00f80170032 0x1c1c38d873900e6 0x1d3c38f84170df6 0x124c258842909ea)))) (q (q (q (w 0x20e3828e268033 0x1aa436b801f002e 0x131c2d680ad01d6 0x189c00c84450896) (w 0x38ca00cc4930962 0x110437f40918df6 0x1d043a783bd088a 0x1400086c30122)) (q (w 0x12c427a84290032 0x66003824b0926 0x1ca4048c8970f85 0x199c35b423d8f82) (w 0x1a0433c8a3b1a86 0x28ea146c7fb1112 0xba646585e3052e 0x5d45098e9b1349))) (q (q (w 0x178c67b8bc11476 0x1ebc1d582e90756 0xe0c1d5828d0f76 0x54c6f8428d8222) (w 0xa3449842e9848e 0x10a43a787071c16 0x16ac6e48b22851b 0x75c2638241166a)) (q (w 0x5c0758e2703b6 0xd663838003003e 0x1b4c1ac80070519 0x14e4249874f0e42) (w 0x8f43e084290496 0x124c258824b09ea 0xef43a086fa847b 0xdc01e84091ca6))))) (q (q (q (q (w 0x42228441098e 0x394c01e84c6851b 0x24c437d83db00b2 0xa36000828d0e9e) (w 0x200a071c0e30f61 0x1eb4071880d1886 0x44425486b50146 0x10a414684171c16)) (q (w 0x38e24984b109ea 0x1eb4315865711b5 0x3ac2638c890f62 0x38c001801f002e) (w 0x10a414687210da6 0x1f0424984b109ea 0x13d4214828d047a 0x92c00380190962))) (q (q (w 0x227471440198926 0x8f400c85390f82 0x12c427a8429051a 0x66003824b0926) (w 0x64071c533063d 0x1d143dd40198496 0xc7e0618b0e847b 0xbd41ca82470f49)) (q (w 0x3394465815102d2 0x12f425486530f76 0x1ec21acc52b0f72 0x2fc1ac87ad15aa) (w 0x64003824b0f82 0x200455c87f48033 0x92c071801886b3 0x38e343862a8033)))) (q (q (q (w 0x19e41078bc10821 0x2112107c6630cfa 0x83e331820f1782 0x83c42985b910b1) (w 0x1114208c44b03a6 0x39c532446f99f6 0x90470b8b348d6f 0x1ad400f801703b6)) (q (w 0xa343a784170f26 0xd3c6ba86b70a72 0x38c35b46c188de 0x178c40e40e384e6) (w 0x131a362c8db0cf2 0x5c0eb83e5055e 0x18ac35a801f0766 0x14e4249875901c6))) (q (q (w 0x7c00b81d68dcf 0x1b1237fccfd0d6a 0x1bfc0d486e70cae 0x1d3c39084170e8e) (w 0x11bc29c8493051a 0x10a427a87ad0d82 0x11be3e084930962 0x215a360c0130815)) (q (w 0x394a382c1a90b72 0x1c6e0d387118076 0x3a40d38711098d 0x1eb237ac6f50d4e) (w 0x244434e4711800e 0x74c2d885f10c4e 0xd342d747258352 0x6a415b82b90c4e)))))) (q (q (q (q (q (w 0x33ec28f8c5a8b5f 0x1dc43bf85af041e 0x13d422284c10a7a 0x1bd40648e04841f) (w 0x29427a853d0ede 0x11bc249820f098e 0x1c00c820f0822 0x1ad2107c7110496)) (q (w 0x1adc72882b9034e 0x9043854411869e 0x17e467f878b1a52 0x9c40d381a1063e) (w 0xd3c15a82b910e2 0x47c08d83908a7b 0x1bb40ae8390823f 0x18ac32f81e514ee))) (q (q (w 0x91c157878d0ea2 0x34a40eb823b0482 0x47c68480130036 0xd3c35b8d750a7a) (w 0x16be23784930a72 0x642d7820f0f81 0x1ef2107c24b000e 0x17f449145af8b72)) (q (w 0x198c22446ed8c8a 0x1c336820f0f86 0x109436044498396 0x2c3c6408e8a8d83) (w 0x131c05280e90f5a 0x14e4003846f041e 0x19b400c824b0892 0x33fa388c4930396)))) (q (q (q (w 0x13ec18f8e0b0d82 0x18ac155887089f7 0x1d5c3c986570bf2 0x2afc3a3874b0d8a) (w 0x6c69483e503ae 0x1c3a360c0010026 0x9c437b8abf03e2 0x324c361871b1bde)) (q (w 0x1b0437a8d150e8e 0x112429c853709f6 0x83c38884c10926 0x1c336801908de) (w 0x80227dc1cb0496 0xf9420581d1039e 0x1cb438a874b0632 0x1d64217842d084a))) (q (q (w 0x382c20981a106a6 0x29c67e86b701c6 0x83c27d80050186 0x14e429b800708de) (w 0x124c33680190892 0x72c12587110982 0x12bc0e580070f5a 0x19b4003801908de)) (q (w 0x33fa061c1cb0496 0x33f44f68b13063e 0x112429c80c30352 0x64003824b08de) (w 0x2392061c1cb0cda 0x33cc3fe420184e2 0x184218cc7f71002 0x104e3368a211c96))))) (q (q (q (q (w 0x112667e8b13019d 0x104e0d484130631 0x144438f86c90892 0x6429580070a2a) (w 0x14b429985310cda 0x11be0e5824b0186 0xa3466884130dfd 0x11bc25885150a22)) (q (w 0x6429580070926 0x14b429985310cda 0x104e0e5824b0186 0x1dec1c982ab0c55) (w 0x1124237cc09166a 0x1d3c36887591a62 0x14542b3851119a2 0x14b429880070926))) (q (q (w 0x6406185330826 0x13ee0e5824b0cda 0x1d64698846f0dfd 0x1444668874f051a) (w 0x124c27d84b10ace 0x14c43368019000e 0x72c125852d0a66 0x33fa209c0c30826)) (q (w 0x105a237cb130a2a 0x11bc25885110dfe 0x104c0d48cfd13da 0x6406185310a5a) (w 0x1c12584930cda 0xdc72940c38396 0x131a209c4c7007a 0xb1c3d7446f87ca)))) (q (q (q (w 0x1be4222841289f7 0x33c36486cd0e3e 0x33ea209c0050002 0x11146a98e0117f2) (w 0x3a5467f84c7014e 0x1c8435983ac8c23 0x6c71387010e0e 0x104c30880030026)) (q (w 0x34a46a6868c875b 0x38c3158cff0556 0x1d3c3a881a70f26 0x147473e86d10892) (w 0x124c73486590a42 0x72c12584f5000e 0x18462d787ba81c7 0x340a360c65b152d))) (q (q (w 0x1b3436189870df2 0x1c24980cf19fe 0x5ac3dc46c58396 0x1ea41978ab48df3) (w 0x14843d687b10f5e 0x1c4605f81cb000e 0x1bfc3a481a90dcd 0x1ea40b880b48dcf)) (w 0x194c25e84a90f72 0x1ec40e5824b0a56 0x1f0438dc5210a26 0x7298186)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6198650992155781668905),(12,415985334364858299505430675497),(16,515044718053547161499015979150),(23,108312298430598),(37,1035941177416278159),(57,2507405177298556351979281088434130066026224401669618188292),(63,108313439240333),(64,8302034751047723458720),(65,121198576795374533795184646),(71,113260906021007),(72,16980418686),(90,9150584977339186413664),(94,1121514519011074229),(97,9334597491833365504041),(106,117110270566547),(113,172884214037695010786130368117759759687701),(127,140204511649982),(143,35738288889877),(154,1004389038701052044),(157,1013431976379097248),(195,10773389459995748507652),(204,810742502202318997),(216,17531416839961858464342022),(233,495452588557656105),(238,1139536064345972893),(242,220455974060076),(256,441397847418920998),(257,1026918033095172228),(259,139100838830254),(263,3407751859116919230081986332205097),(264,1067448230181314708),(271,30239925592079),(273,1216014784571498502),(278,9076626847213997645974),(280,9076874545743393079471),(282,9408839381174497575062),(286,819272),(289,1460477107318442163061161361195012),(290,1825617434191872281639170223775790),(293,6198650996004206845993),(302,106115355779217),(315,15089697890763104739346),(324,1639370194458026028),(326,16617276999079299553541270505456476167),(342,1148555358832697527),(349,855785096552431766),(353,828761848849604741),(362,101712879157288),(369,136129397912169781481010586252958811652137),(371,1270064577169817627),(372,14905541204446873362449),(396,76472749255711231345950772),(399,382848851226304518),(400,1148524020201070752),(401,106115557081245),(405,139100905914525),(417,77078282130749907755303060),(418,1135011022027219100),(428,9335052399378812026932),(429,11732696745459514335290),(430,106115690905654),(434,140200686117036),(435,7121271975400449630368),(438,12953575596),(448,628940642424331266672850813070),(452,140202699604172),(470,93545422977283715412976257467963789221355861370437653),(500,9076770979996205965513),(502,1040449725718405270),(503,7969961829224622252167),(518,7859258841836291530886),(520,21103421477425145446304637160251375620),(521,136128733176457621942610011413457601208327),(523,224306412503116),(531,1139536612959887380),(548,683369197851482587760079110165),(551,69824827482127),(552,38387453479846891496267846),(567,807167736432570919158875865094),(568,1513259508011958288),(573,123709689569425),(579,53332622811168),(595,999917878961954963),(603,572008834085085206),(616,999917878962077846),(619,1013428127551529110),(626,7564011834922329342097),(631,20937856200020605323685555326614413318),(636,47153641555681391724101660),(637,106115288703030),(640,846777897163571333),(659,2535548817179440392704868848336937),(670,172880391776980951720368274269311676358674),(671,4649007398023202455628),(701,1148541614534819985),(705,20937288205884716693054847531952078864),(706,2069053397503233977329353310126084),(727,1876070),(742,8053882952),(767,127008023109777),(776,835684),(816,1148557008100139191),(841,27204041057644087159070738),(842,2535603288657342554105222575570988),(846,140203706269886),(847,68917073599636132253114516),(849,213856219611140),(850,83019436843078),(851,216055242866692),(852,243207025469734916),(853,218254266122244),(854,869298093920936096),(855,213858904293420),(856,222652312633348),(857,3318039),(858,224851335888900),(859,47832917008403),(862,3318025),(863,3350793),(864,563003834994483255),(865,391858250309730311),(866,20106662772050333829507577027915563012),(869,3252501),(871,3318037),(872,3350805),(874,3252503),(876,3320765255823988736044),(877,3350807),(878,140204711862326),(879,3219739),(881,3318043),(882,3350811),(883,37364140895190811672041237639281484134426865901574),(886,140204712976606),(887,3318049),(888,3350817),(890,7971234588540125643039092055883780),(891,3252517),(892,12953329760),(894,3350821),(895,123615875099843272185790470),(897,3252519),(898,9298190405637694103591),(900,3350823),(901,216057927548972),(902,14646976032994075500562),(903,217707194990636),(904,309521583037504721239100694549),(905,222105241501740),(906,224854020571180),(907,167679415926828),(909,4612231001816760320041),(910,3350833),(911,213861052039244),(912,216060075294796),(913,220458121805900),(914,9408839333338694475817),(915,140196054818870),(916,4464562473634909126697),(918,3350845),(922,3350847),(923,8523251547150365327510),(925,3219781),(926,3252549),(928,3318085),(930,1876040),(932,3252551),(933,3318087),(935,222657145061452),(937,217709342736460),(938,224307217989731),(940,222108194734179),(941,3542180230654153293840),(943,3285329),(944,4464544463634580545564),(946,38387195229924111663145001),(947,76471679380615642940956766),(948,36573548246094483829465109),(949,3318109),(953,1139531116745236680),(955,391858252256043027),(956,15053110685878018850874),(958,118781573913557492344143916),(961,486444288650321940),(967,9408979012007151444116),(968,486444289657053225),(971,454900949786730537),(972,18135842856281024290144260),(973,68915560935102388437680265),(974,9408668240540568223894),(975,32946549349750620708782124),(976,250093509938992619872183500836),(977,8486403092793753395252),(995,238715522013962260),(1004,869298644079050780),(1011,9371909852130196578344),(1013,756674014953111592),(1016,192970331111500),(1070,463922444504809545),(1071,463924093772251215),(1072,9076653869361651949718),(1073,69827377741886),(1074,51682885672982),(1075,69825297276990),(1076,463922444504735766),(1078,140203706269907),(1079,14647138180724011745284),(1080,572017629976780822),(1081,123710025089228),(1082,15101321420),(1083,51682885394454),(1084,138003206545556),(1085,1139540462594072724),(1086,34088551882774),(1087,17114833132),(1088,9408852906269715611783),(1089,6936791011218812985484),(1090,968391031363379333),(1091,981885336094474395),(1093,1134995625105686592),(1094,60480052568134),(1095,119305065463880),(1096,17114833084),(1097,1116981226327769152),(1098,51682885673030),(1099,17114833125),(1100,864760406010003520),(1102,106111328813108),(1103,140204712566957),(1104,140200551858348),(1105,1148519072331514006),(1106,454910296507842580),(1107,1148519072331612310),(1108,13490266212),(1109,101709120978984),(1110,1121520016703504534),(1111,572017632124526614),(1112,869299194305118377),(1113,101716972797992),(1114,972894631594926281),(1115,140204713017532),(1116,999917878962102407),(1117,572024229194113079),(1118,5172623582532897940802930366758982),(1119,837769048171552933),(1120,1112492474403037332),(1121,106115355779241),(1122,972894631259349140),(1123,1139516820744904864),(1124,30240126828564),(1125,16980418748),(1126,9408979023550479843517),(1127,136903694934200),(1128,74355727132375419045724295),(1129,136903694672053),(1130,846777897163399315),(1131,959370087072440467),(1132,959366236432547972),(1133,139104999710901),(1134,118761685950612),(1135,9408695262688423854230),(1136,7859137233649826865285),(1137,1139548156825706581),(1139,105015844151461),(1140,16980222140),(1141,17114833101),(1142,9334881264245931221140),(1143,7010591510958125162646),(1144,140200551833772),(1145,16912228437),(1146,16980082797),(1147,47834460618772),(1148,69825498669118),(1149,63777626210742464689619076),(1150,1139534415481462938),(1151,46733808001044),(1152,140204444418232),(1153,572008835561537558),(1154,7932928714643804045462),(1155,382841706011574301),(1156,117110136283270),(1157,32989040254996),(1158,136901613240372),(1159,571992890495352870),(1161,572010484829143110),(1162,201766424133708),(1163,4095636601008770613294),(1164,90712930852902),(1165,67103352950434537419497510),(1166,38387195238940657437827113),(1167,292763116058705949),(1168,436900845800923153),(1169,1148557009711120606),(1170,109960826789897),(1171,3320765255821304053764),(1172,2140029502323630850052),(1173,139100905971886),(1174,123709689569486),(1175,32989040255012),(1176,30226466255621554296102916),(1177,67627213692964),(1178,828762948898160788),(1179,1126021967331868829),(1180,34088551882790),(1181,3726625148993387438100),(1182,9076626847213997441172),(1183,99516339626118),(1184,9224412492627606724791),(1185,75866884406893704238850142),(1186,454892702644117542),(1187,100617327853740),(1188,9334881264245931221125),(1189,571992890495377446),(1190,69822679752751),(1191,139104127500494),(1192,139105067180238),(1193,869295895434494109),(1194,1148555360443678935),(1195,140204578291884),(1196,106115221553309),(1197,118210453495989),(1198,8191210155471317213334),(1199,8523395679932774531204),(1200,8412616116498780954676),(1201,15101280465),(1202,16322454104337234301960198),(1203,6789226077374068719749),(1204,1026937276696404133),(1205,846777897297813668),(1206,8449437548707872874653),(1207,1121496924677243028),(1208,67623992074260),(1209,495452588020785190),(1210,67627213692996),(1211,103915996954781),(1212,140202431103133),(1213,828761849185280148),(1214,71333560125763489279221905),(1215,1121499673590669476),(1216,1121500773102297238),(1217,69825297104947),(1218,140204712976559),(1220,38387896237737305700835372),(1221,30240126844950),(1222,454892702174330888),(1223,62870636653085369849487502),(1224,572010484829044787),(1225,9076653869361651695667),(1226,7674624745369370738828),(1227,436900845800652817),(1228,9224480046622218576019),(1229,140203236507820),(1230,986391683225854100),(1231,562996686356914205),(1232,9076811516241478590614),(1233,292766963879641105),(1235,623979815286658158755778363540),(1236,123709957996577),(1237,139103590424733),(1238,118761550553109),(1239,972895731307806868),(1240,9224480046622352752787),(1241,59380406312996),(1242,123709958062287),(1243,4685968447312394502206),(1244,495452589698629654),(1245,136904298913976),(1246,76472970675218802156044448),(1247,1139516820946346144),(1248,7674638264415596716168),(1249,1121531562246709432),(1250,106115691372716),(1251,6936754982421794029713),(1252,9076811514592278274246),(1253,972895730301067411),(1254,968374535333134468),(1255,8523224525002509566087),(1256,869295895300382880),(1257,8412562077158187901096),(1258,9076694401758298259591),(1259,38387490413869084560539692),(1260,56630419439654),(1261,69521019982603231002017926),(1262,106115557138609),(1263,1013428677173125280),(1264,106115490054304),(1265,9076626847213795205143),(1266,74356059178275094828277920),(1267,869298094524858513),(1268,8781474434586324025489),(1269,1040432681274720431),(1271,609133602644441497256705409062),(1272,9224227824150620029085),(1273,7859258812692656046116),(1274,846777897163235461),(1275,846779545021554836),(1276,74356059178275094828253334),(1277,463918595878494230),(1279,1148524019664003133),(1280,140204511650014),(1281,360328106927792145),(1282,140203236270257),(1283,106115154485408),(1284,495452589698654246),(1285,8191210148874247389329),(1286,62871559003799854209187985),(1287,9298023808193663434908),(1288,8449437547608159715461),(1289,76473819184913246393303190),(1290,60480052568102),(1291,8523251547150365401238),(1292,8191183131675536392342),(1293,6936718953624775065733),(1294,56631627399206),(1295,463926292795432998),(1296,7084364945114576453660),(1297,1148553160883183793),(1298,6494006103054195196039),(1299,1013416031379914924),(1300,463918596079820822),(1301,116558702747783),(1302,1121500773102297223),(1303,139101174472878),(1304,1148553160883159219),(1305,69827377872958),(1306,9297978754048064987190),(1307,1148553159809417388),(1308,9298194926832661831741),(1309,1139540463466348708),(1310,1148553159809286316),(1311,106115490054289),(1312,140202833805519),(1313,117112082432069),(1314,4361173682034490242070852326752391),(1315,9261305965378909757502),(1316,69827377872990),(1317,3136320334185749331972),(1318,382843355748802580),(1319,1148557009710989502),(1320,9335079425378516115624),(1321,91812442480676),(1322,26297162090371741957390355),(1323,9261373529272213880982),(1324,495452590638030889),(1325,1148517422460141725),(1326,139102919516317),(1327,968371786755506323),(1328,118209647976595),(1329,25994192765705135744663556),(1331,4501496501875354673202),(1332,81919321194564),(1333,140204712845502),(1334,1148557008100319422),(1335,1148540514956067020),(1336,45633893752854),(1337,16980082875),(1338,37479061866046405432672284),(1339,37478951172067865758367772),(1340,140204712845505),(1341,887303695062114436),(1342,1067478469435760805),(1343,972894631594729629),(1344,972894631594729605),(1345,122609976590540),(1346,9334899277542714024004),(1347,247725470047715335),(1348,62871559003799854209179781),(1349,1148524020469465248),(1350,53199119357155448965890183),(1351,9076667383459068944534),(1352,564565040962561218607280554141),(1353,118211795820692),(1354,968391031363379357),(1356,14429642884),(1357,118209782145156),(1358,69827176046639),(1359,69825296998447),(1360,74960485212607560323203220),(1361,1148524020469465245),(1362,4575283472122610548780),(1363,4575283472122610548785),(1364,2361444477154332344336),(1365,486444287844851717),(1366,3320778767723590647824),(1367,69822948237350),(1368,1639378441399271473),(1369,25390246441303524251942918),(1371,9076798001594171465878),(1372,140204712902839),(1373,19042574141505591390339090),(1374,463909248687333417),(1376,247725470584791078),(1377,982961267046021349965711179794),(1378,6612379995066695543833024111460358),(1379,4612176966317611827237),(1380,56631425687559),(1381,3800484168587807080484),(1382,9408974506756511072358),(1383,59380540940324),(1384,463924644064911433),(1385,463924644199129120),(1387,140204712845495),(1388,7932964712101116903478),(1389,1135029716073300092),(1390,59380540940356),(1391,1139516820879220900),(1392,6778626084),(1393,968378385771675814),(1394,139104127295679),(1395,16980082867),(1396,1139514071965794452),(1397,558506283218092081),(1398,200664764760108),(1399,37480722140567033904218156),(1400,69825297129531),(1401,55531914567757),(1402,140203236507838),(1403,56631627014151),(1404,118211795779732),(1405,1139548151457005636),(1406,563005483322286121),(1407,572024229194244175),(1408,572024229395554336),(1409,68726255132717),(1410,572025876515348512),(1411,563009333827764284),(1412,1004420926618452022),(1413,108312969494662),(1414,563005483322417188),(1416,549493036313624597),(1417,22542538678277),(1418,1148555359436914878),(1419,968391031027835037),(1420,105011884277854),(1423,1783486482179801134),(1424,572024229395554366),(1425,69826370846779),(1426,1148557009711014095),(1427,932341890627543180),(1428,5719941592802475300182913255178258),(1429,9076653868811559428119),(1430,9408947485158948716701),(1431,4021840617514677665836),(1432,1837529677708247086),(1433,9334908288592877338781),(1434,1819489987478298665),(1435,571992890025566240),(1436,140199880261660),(1437,869298094457921712),(1439,4648863265240792809516),(1440,292764215503224849),(1441,562985691509088288),(1442,1148557008100057269),(1443,314465183056012789434441646124),(1444,1148553159809441964),(1445,56631627382820),(1446,959372835784401053),(1447,33551454981417354465230854),(1448,106115624304785),(1449,463926292258414633),(1450,131400163344478),(1451,118761551470739),(1452,139103590383803),(1453,1148557008100319413),(1454,572025878461554743),(1455,139104999669933),(1456,1139548157161939118),(1458,1148553159809294508),(1459,1824027674583752780),(1460,14942434723934132338750),(1461,292764215503298592),(1462,1783495277937418316),(1463,572024777003687974),(1464,436900846203641888),(1465,136903627808916),(1466,139101979713693),(1467,1148536114828992690),(1468,12953534641),(1469,1135007168165748790),(1470,981902929958609095),(1471,7674633752568625479820),(1472,562985691710226461),(1473,1148536114828992693),(1474,936844940499099788),(1475,140204511772847),(1476,7859141737249454276765),(1477,6493974569610130817159),(1478,68916557090809215412502669),(1479,1121519467081941204),(1480,436892599463739424),(1481,562985690770808864),(1482,3800484178484821090336),(1483,563005485335814217),(1484,1067478469435760772),(1485,463926293332353097),(1486,463914747386470468),(1487,2990405),(1488,463906499438460975),(1489,463901001544548359),(1490,56631426162767),(1491,1765480330611507246),(1492,7674638256168252850309),(1493,292766964148076561),(1494,74355948497810652570968233),(1495,1148538315999994054),(1496,563017030878896181),(1497,1076486768202145926),(1499,4021840609816753848364),(1500,1013428677307343008),(1501,1148557009173799084),(1502,122604070322238),(1503,122601385640006),(1504,16980590821),(1505,130298906689604),(1506,7010591510958125006983),(1507,16980082861),(1508,4990042280206309504225034221305990),(1509,7121298999746992775313),(1511,68915560935102388437680260),(1512,62870636653085369849487496),(1513,463922444504735782),(1514,455617246613719975830416310335),(1515,455617247499303311754627047497),(1516,6457112614906776092808),(1517,100615448576132),(1518,12282159236),(1519,9076770979996407218326),(1520,752157769398411337),(1521,609136019573626447386241253544),(1522,855785096552300583),(1523,4575283472122610548773),(1524,125908511531209),(1525,1148557009912316094),(1526,454917444139032612),(1527,869299194305118383),(1528,1031448024021876937),(1529,123709488275604),(1530,8449437547608159789189),(1531,7969961830873688367239),(1533,118761551708293),(1534,463901001544704022),(1535,64383048373767858728108166),(1536,140202632265903),(1537,123709958054089),(1538,972894630990553221),(1539,123709957603473),(1541,1148548761964372158),(1542,140202833731774),(1543,382841706145816605),(1544,139104060186781),(1545,139104999710877),(1546,1139536614101786781),(1547,140203706294462),(1548,17114456254),(1549,1148557008569901229),(1550,140204713099439),(1551,571992890830938160),(1552,9076770979996205965462),(1553,571992890830938144),(1554,292768063391268881),(1555,1013431975909269661),(1556,9076798002144061571207),(1557,999917878962151559),(1558,9076838537839242788999),(1559,123709555318944),(1560,123709958062237),(1561,1139541011276013700),(1562,4686035998007800373303),(1563,118211795853513),(1564,74357129229057803783684231),(1565,562980193548083220),(1566,8191286718314249896071),(1567,1130525566757953671),(1568,123709488177287),(1570,1148541614534877392),(1571,292766964349378577),(1572,1071986467646464175),(1573,1148541614736162970),(1574,74357129233564152391417988),(1575,16980476115),(1576,1139540462594072772),(1577,1139529467276435661),(1578,571992890495352854),(1579,9076798003793396162695),(1580,7563957791726800871560),(1582,436884902144081949),(1583,4990042282019735149658621567631494),(1584,9076798003793396162710),(1585,7932955736241568268438),(1586,8523224525002509721750),(1587,1013428677374115935),(1588,1148557005952573551),(1589,30829748465705265861550086),(1590,1148518522240155798),(1591,846777347407683732),(1592,1031424932129874068),(1593,562985691710398496),(1594,1148517422661345425),(1595,2089249138005804045390101610545156),(1596,8523251547150365376678),(1598,224307687710798),(1599,38386715538020300621275180),(1601,88859848212345678522023942),(1602,9187437916045448609949),(1603,1842018980395655174),(1605,139104999694510),(1606,3136257273893818130438),(1607,309521885084379590869811314725),(1609,391858251249369095),(1610,4612068867277875888132),(1611,4685909891719199383574),(1612,7932928714643804070023),(1613,828762948495523990),(1614,828762948495548566),(1615,130298906689572),(1616,140204712763580),(1617,950360688592978068),(1618,1148557009174192318),(1619,140204712976574),(1620,140200484135007),(1621,9261373532570748764310),(1622,631423777755100336306609701014),(1623,572025879535558743),(1625,9076653871010986516646),(1626,16979435581),(1627,138003005079700),(1628,123709555335328),(1629,572011034853392434),(1630,37480021200333676290342940),(1631,123709353959584),(1632,4685909891720273322016),(1633,9224227824150620070045),(1634,1148557008704037036),(1635,139101979811997),(1636,824258248953725061),(1637,1148555360644874430),(1638,454893802491289620),(1639,9334921796642577686697),(1640,224306882322510),(1641,463926291520200745),(1642,9334507411593541099561),(1643,463926290647785513),(1644,1783494729120989230),(1646,454892702778163205),(1647,139102919237789),(1648,139101979844796),(1649,3800484190580187258921),(1650,9150598492536249680032),(1651,33539064520742),(1652,463901001477644326),(1653,495452590168531017),(1654,495452590638293065),(1655,117107921150021),(1656,64380760554111020678324294),(1658,9408979012556504359090),(1659,16980025517),(1660,1013427027637182621),(1661,4649011904371877331020),(1662,47832447107091),(1663,1918587496001439842308),(1664,391859902127611912),(1667,4685936918815998287894),(1668,26296165952668867930267652),(1669,9408852905719624155286),(1670,123709957972128),(1671,123709488275652),(1672,10256777048639016419346),(1673,69826371084375),(1675,38386900045993434027507756),(1676,240187571441019956135555612716),(1677,119311306784854),(1678,83019436843090),(1679,191870819483724),(1680,136903760986196),(1682,247606143699950350403966746630),(1683,1148557009912447198),(1684,26391030702085),(1685,572017632325853246),(1687,463926292661215268),(1688,14905261978522136944672),(1689,572013781216305199),(1690,454892702778335252),(1691,16980476083),(1692,3542180232303420735516),(1693,38388006841631757058891829),(1694,32644723754748930249170997),(1695,572004986935435337),(1698,454896551270432813),(1699,846777347407683748),(1700,1918587497101152796676),(1701,1783478785128718412),(1702,1648378493358686257),(1703,222854899623056136557652131844),(1704,959382182505652357),(1705,30830929165428868883472390),(1706,4095641109555126394930),(1707,463904850171043881),(1708,463901001410486280),(1709,222855504085979446974875844612),(1710,27204041026120537960800260),(1711,3800484172986658979881),(1713,8302034738402198470798),(1714,4095636594410358423596),(1715,4827785482278566801817606686490711),(1716,14647264289761727758386),(1717,423386199232012307),(1718,572008833883758630),(1719,118761685950597),(1720,1328595429071634469),(1721,9076653869361651949734),(1722,4685936913316963606569),(1723,31133566525269388095316006),(1724,55531914371117),(1725,562985691710398512),(1726,1842007985816510510),(1727,4685936917166730846270),(1728,31131795439656287464644612),(1729,4611978781543580901381),(1730,4685936903971114770473),(1731,37782252628212986168188974),(1732,3800484189480675614761),(1733,238717171281231877),(1734,3800452665382795665449),(1735,161082346160172),(1736,1112492474403037348),(1737,1004372540053184550),(1738,3136189716049103593478),(1739,1035941177416278183),(1740,69827377856572),(1741,162179173105668),(1742,314474553005990655442641436716),(1743,454896551270432809),(1744,454917443333464069),(1745,454910297112125460),(1746,68723436593188),(1747,572024229798355023),(1748,1013428127954239648),(1749,14942326625993236824068),(1750,572013783632502857),(1751,3763586205431351590988),(1752,19647184611749197334495236),(1753,454899299512557576),(1754,454917444138770437),(1755,463926292795170823),(1756,55531914502217),(1757,69826370871355),(1758,572025879535263803),(1759,143617668984422448746939432964),(1760,68726724976693),(1761,9076653868811761819798),(1762,869295345208991904),(1763,118761551708181),(1764,1819524072808636460),(1765,4685972948712528855103),(1767,119989097577945141587787799),(1768,99514259046428),(1769,15053115172981817532478),(1770,270245118056210477),(1772,67627347927078),(1773,360328107062009873),(1774,14647106637931078631428),(1776,56630687752199),(1777,56631426015279),(1779,2398355985748178935849),(1780,436884902143926289),(1781,74357129229057799958372487),(1782,14647097629632178044934),(1783,98531217785703672605704233),(1786,454889953395122181),(1787,140204712927415),(1788,2069028635076703945660931598630918),(1789,292768063861006357),(1790,463918595878076423),(1791,69521425837986203972141206),(1792,30226798351064124178899015),(1793,2951807851952473432101),(1795,572025878461669447),(1796,572025877991931983),(1797,4575224925327454732316),(1798,1567320846488952860),(1799,140202833346705),(1800,140203236532407),(1801,140204712976567),(1802,625333766616021541760036171057923803589773436934819119122),(1803,67133437463520789185177407016944410668),(1805,1837537373148790860),(1806,5132063716900431783532682330480788),(1807,563017030409134125),(1808,2089311044680208033113542966165508),(1809,9334917261701163778102),(1811,88859811120683203371794438),(1814,9335079428127295185064),(1815,74961702850856957379092637),(1816,20771215912809855775658588500188823580),(1819,11419096709590491555898520123902489998126099775493),(1821,1148518522441482390),(1822,68726724984891),(1824,68726725025851),(1828,572024230267854903),(1829,1139536611953852444),(1833,88255274414892394825711620),(1837,122106193546838133239447581),(1838,9408695262138332397718),(1839,3726535066004918345748),(1842,1139516818529370164),(1843,17531416866987303042596868),(1844,15053115190025522962517),(1845,614086269606659754159519703244),(1848,454899300049461268),(1849,2089311044680134223620899460161575),(1850,76471679389625042762727574),(1853,140204712927286),(1854,217711691604046),(1855,1148541615004565708),(1859,292763115857453076),(1860,69825297096763),(1864,1837538475210555468),(1865,490917101146767368),(1866,243207025671061508),(1867,28412966863737468869582852),(1868,1646694),(1872,2576009637333004807194080471728132),(1873,1825632288867770111421064421892102),(1874,119989650975759904620478470),(1876,119685796211885209341468708),(1877,247613700556333164107648778244),(1879,1837537925522219069),(1880,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a39fc0f70575 0x39a473e874f051a 0x14e429b80070926 0x147432c81cb0496) (w 0x131c2228cfa8dcf 0x1c2498d490ea3 0x72c12584f50a26 0x1df436947578a3a)) (q (w 0x1114263876381d6 0x34a411d82411c62 0x147420987570006 0x1c125849309ea) (w 0x148428987290396 0x124c68487508eaf 0x14843ab8513000e 0x14740e5824b09ea))) (q (q (w 0x19c46b4870e8edf 0x1bbc59a477185f6 0x1a541c8865b02ba 0x1dd615782b10ee2) (w 0x6a47188445098e 0x2c4c11d8241048e 0x148428e876f1a52 0x1ca40e5824b0926)) (q (w 0x7523abc7570a26 0x3724123830b191e 0x28cc03083510696 0x18ac2d485a51ca6) (w 0x352405384c713f6 0x14e43a784130d8a 0x148432c851d075a 0x124c00385370a26)))) (q (q (q (w 0x1d5c73486bf0dfa 0xeb60e587290496 0x34a411d82411c61 0x92c29c8513075a) (w 0x72c39487570a3a 0x35d407143ad8a42 0x92c3ab8539075a 0xe4a071c7290396)) (q (w 0x17410e83ad82ba 0x1d040c583bd03aa 0x1d6411d86fd0de2 0xc2c2c287710eaa) (w 0xeb2209c6710c56 0xd7c204805d03a2 0x1d0c3778731077a 0x69438a871303ca))) (q (q (w 0x1aa405684130b66 0x1114220844b098e 0xc2c17d828d19f6 0x8ec1238582875b) (w 0x57402e83bc8827 0x62c37d86ef0e82 0x31aa0c5c1d503b2 0xe3c1ca818b043a)) (q (w 0x62e34a865b0826 0x1740e8815d0729 0x1bc43a083bd0812 0x19d42ef87890f0e) (w 0x62c2d685b30c3e 0xef46ed815c8317 0x1cbc399873b0dde 0x9041c7839506be))))) (q (q (q (q (w 0x2b40c581e103be 0x110422584c70d52 0xeb41468cfb088a 0x92c27a84b1000e) (w 0x38c28e85210a26 0x62e0e587290926 0x131c11d82410ec5 0x7c00b8e3703b6)) (q (w 0xa3429085130006 0x38c27a851d0962 0x72c12580070e52 0xc2c171435f8926) (w 0x1740ae42e385f6 0x7ec1ca81db075b 0xb8c29386750482 0x1cf4039862b1c02))) (q (q (w 0x24c437e87090de2 0x14e432c8e690ea6 0x1c146835f0316 0x144c12584f50962) (w 0x124c071851d0a42 0x1c4a039c1cb0e52 0xe4c185818b869a 0x1b040ae8b351a62)) (q (w 0x3404374875900ba 0x148475586f50d62 0x112c0e98007051a 0x33ec22284c701ce) (w 0x144c27a84b10dce 0x1ca412580e30a3a 0xb8e03984930396 0x8ec12082470ee9)))) (q (q (q (w 0x7c00b81db03ae 0x112c26381d305c6 0x12c43738cfb088a 0x1474290851309ea) (w 0x38c39480730926 0x83a039c1cb0496 0x1ca40e580730a2a 0xb8e382885081c7)) (q (w 0x1124258828d0dfd 0x144466886d105c6 0x83c298852d01c6 0x30c39480730032) (w 0x72c003824b0926 0x76401b84c68033 0x30e6bc831680e7 0x33ea071ce731595))) (q (q (w 0x2943a8420f89ea 0x88410e8a32851b 0x196454e81d505c7 0x36d42c08e26862f) (w 0x33c00080130036 0x9d4071871286bf 0x165433785dd0c56 0x19bc53340e38b02)) (q (w 0x1be419783a28a4f 0x1eb43d884fb06ba 0x111426380e509f2 0x124c28e824b041e) (w 0x72c00385130a42 0x19d42c880e289f3 0x9d405680c3098e 0x1c4a061c5810c56)))))) (q (q (q (q (q (w 0x7545818d4d1b7a 0x19d42c78317036a 0x131c05685270c56 0x196400280c31aa6) (w 0x9da061c74f0f26 0x1644315867505c2 0x30c35a86c30b1e 0x196473487090e5a)) (q (w 0xee41d884f90a72 0x148428e87110962 0x1c125849309ea 0x1ca061c0190396) (w 0x1abc59a84450346 0x33fc36486cf0e3e 0x38ec3d74073819e 0x16fc3fe41a38f86))) (q (q (w 0x7540cf81a312c2 0x3a9213bcb350347 0x8ec123870f00c2 0xc2c13b86bd0346) (w 0x165430f867505f6 0x1861d883b90b12 0x104c1ca81510169 0x163c315865b0ce2)) (q (w 0x149c446806102f2 0x112c26380e5015a 0x12a4002820f088a 0x1c3298493097a) (w 0x72c28e824b0a56 0x18600c80c30a26 0x1c3a0d1ce3d0825 0x68c17d86711586)))) (q (q (q (w 0x7642c785910476 0xf401b86c31b66 0x33ec22284c70d52 0x1c24983b900c2) (w 0x13d428980190a3a 0x1860e5824b0186 0x16040718ac70b25 0xe3c10e8ea28347)) (q (w 0x13d4146420f83aa 0x1b2c381835e84ef 0x4c04186d6851b 0x20e3618cff01d6) (w 0x2b1c0ae8abb0721 0xbec0ec8b07048e 0x1cc01e803703c6 0x20c00d817919fe))) (q (q (w 0x111422584c7111a 0x9dc14686eb1cfa 0x1c24980610962 0x13d428980190a3a) (w 0x1860e5824b0186 0x143a780e31aa5 0x149c6c386748107 0xc5c04184c7015a)) (q (w 0x275c6fc40838cb2 0x18ac3468275015a 0x20c0bc858f1b92 0x1d3c32c84930762) (w 0x13d400c851d0a72 0x20e00281cb0496 0x19cc68b8e17041d 0x1e4c2cc83170bba))))) (q (q (q (q (w 0x13d429c8d530e9e 0x7641d6839281c7 0xbec36c8b350442 0x2b1c6e48b070d1a) (w 0x68c6a980e302f2 0x12c405280a7098e 0x144c24980050106 0x147429c874f0cb2)) (q (w 0x39a437884f50032 0x72c061824b00c2 0x19d417d870c8107 0x1b0c2c785910c56) (w 0xa3425883b90d56 0x14e432c87530106 0x92c24984f500c2 0x30c00c851d000e))) (q (q (w 0x33ea030c5210396 0xec457e808398fe 0x131c0d484451aa6 0x140738cfd0d6e) (w 0x64030851d0926 0x72c12584f50a26 0x1f0c4cd87bc8187 0x92c0418e1481c7)) (q (w 0x64030851d0396 0x68e1218ea88107 0x1aac2c585dd0d82 0x68e35581a2841f) (w 0x83e2c886c3041d 0x19d417d830b0345 0x68e36185950c3e 0x112c0d0834d044d)))) (q (q (q (w 0x39f43878b35089a 0x1d42121c6ab0d62 0x1b0412180e90822 0x83c0d181790b1e) (w 0x147424983b90762 0x144c38d801900c2 0x30c0e5824b09ea 0x1b7c594870a8347)) (q (w 0xac41c8815d0dd2 0x91c0418445098e 0x33fc6fa8b130476 0x165c36186270b02) (w 0x13d4289871b000e 0x30c29081cb0496 0x18424981a30962 0x19cc00c85dd0cde))) (q (q (w 0x2b1c13880728107 0x1c2ee80830036 0x92c27a871b0a3a 0x12c406185210396) (w 0x6403084930346 0xbec185807280c3 0x12c40308b071556 0x13d429080c30346)) (q (w 0x72c003824b0926 0x18638d80190a3a 0x140738e2108dd 0x37bc10c8712800b) (w 0x131c13882b902f2 0x324c0d386c31b6e 0x1d2400286ab01d2 0x14c42968d4b0e9e))))))) (q (q (q (q (q (q (w 0x1ce18c87fe800b 0x6a4100835b1aed 0x1f02041c58114b2 0x1ec43d684fb1c5a) (w 0x642c481cb000e 0x227451040c380c2 0x334439a808300e6 0x124c29885330a2a)) (q (w 0x92c030852b000e 0x1ce00c80c30396 0x3882041c31f0961 0x2d4c6db8af31b6a) (w 0x1f02061c0190b02 0x1cc3dc41a380c2 0x19942198e6a8403 0x236c2bc85770d02))) (q (q (w 0x12a40d183310402 0x1be42958653097a 0x1eb40e580730496 0x1ce3d881cb000e) (w 0x14ac3e18b450f5d 0x14ac00387c106b2 0x72c125853300c2 0xee41d880048403)) (q (w 0x640e5824b0926 0x2aaa107c5110402 0xc72121cdf51562 0x73c1a4859903fe) (w 0x14067840b0d6e 0x83c25884490486 0x1b4439687871a62 0x159c2888cd10e9e)))) (q (q (q (w 0x14b410085150aca 0x1c12584930a62 0x72c03980610032 0x33e73d87c2800b) (w 0x8060d180050f72 0x1ea41db8a691c39 0x83e3dc85891c16 0x1e94121c169180d)) (q (w 0x147c3a782e904eb 0x194c24987b9041e 0xe0c03080190a56 0x92c29c84f5000a) (w 0x68c03982010396 0x8060e580070f5a 0x19142f88a590f79 0x28f2107ca4f0d3a))) (q (q (w 0x227c322820f06fe 0x30c3d687c30f7a 0x6410081a309ea 0x72c003824b0a56) (w 0xedc6ad84108187 0x14e429b80190772 0x30c1a786b70496 0x68e10081cb00e6)) (q (w 0x382c684801b15c1 0x68c258853d023e 0x14e41a78d750d6e 0x1410080c30a6e) (w 0x1c125849300e6 0x1603080190396 0x98c6e240078f56 0x1861358c928033))))) (q (q (q (q (w 0x27445134073990e 0xccc1b240c384c6 0x68e13183a70752 0xe7a100c0370811) (w 0xd84461420f9186 0xd9a125c3a90746 0x92c1928a2f1186 0x9de1bf8c008497)) (q (w 0x124c039428d9256 0xba65648c8280e7 0x622019c0750065 0x188c14743178b22) (w 0xc7616480068633 0xe3a199c5bf0f65 0xd661478d2503e2 0x1c4a1adc5a90365))) (q (q (w 0x1eca1afc2f70606 0x175400343618baa 0xf6c26343678f66 0x18c41bf8a4e875b) (w 0x8d2208c2a31256 0x32c3d6423586fe 0x3a41d644138f52 0x23c41958bc6875b)) (q (w 0x2ce2219c37b0fa6 0x2242224c5150a26 0x59405a428d851a 0x11be29087c0889b) (w 0x14ac14644f98ec2 0x2eb2224c44909f2 0x39445344f991e2 0x112622487ac8a7b)))) (q (q (q (w 0x68a2c1c087012d 0x144c3dc41a3859a 0x1adc1738a548b0b 0xa4c258801f0d56) (w 0x124c030826b00e6 0x334439382e78dca 0x14542888d4b0a62 0x16143dc844909ea)) (q (w 0x1e408381ec8b17 0x18c6195812f0256 0x19c62b1852b0169 0x19c234ac6f30311) (w 0x12f425487a902ca 0x1f02338c58b0ca6 0x5c40d140cf819e 0x68e3d487af0f62))) (q (q (w 0x158c445816b1c45 0x33c2c546bd99ca 0x1ea2067c6710a42 0x7c4049444d889a) (w 0xd6c315458b83f2 0x18ac2c7818886b7 0x1ad435187790de6 0xbf408b830f14aa)) (q (w 0x232414884b1003e 0x9ac33880cb0a42 0x124c22480cf00c2 0x351a067c4f5000a) (w 0xdcc0f641178322 0x1604641444986f2 0x33e06787c28ce3 0x1eb2107c107041d)))))) (q (q (q (q (q (w 0x1afe28985151672 0x23dc1b083b109dd 0xfc0038d9509df 0x144c43284930986) (w 0x374235fc0cf0d7e 0x1b163d685130a2a 0xf4c3de85c50f65 0x124c0398cd110be)) (q (w 0x130c362851309de 0x1c35f886501d2 0x21fa277c0cf0926 0x3abc31545c58bce) (w 0xe222c7c6b50b1e 0x33742c743898aae 0x163e25882930522 0x14e0dc808b00a5))) (q (q (w 0x36520dcc3890519 0x1ee235fc4c3007e 0x24fc3d441a38346 0x12a4290844c8d8b) (w 0x1ee42a88653097a 0xf641b0444d89de 0x154444f80e30d97 0x11343e087ad000e)) (q (w 0x33c3dc84930986 0x154414640e389de 0xf4c3498082889b 0x3aaa041c50d0926) (w 0x13bc3dc450d803e 0x19d42c88eaa8d9f 0x188c137801f0d26 0x124c14882950962)))) (q (q (q (w 0x17bc33f46d18a16 0xa4c2c7850c8bdf 0xc0c6a2450d8962 0x349417b87128b1f) (w 0x13bc29081a28dbf 0x154435e41a3800e 0x194c25481a3097a 0x230c1d241a38d9e)) (q (w 0x143235ec323020e 0x1ea420985210106 0x15440a482350d7a 0x39c37c83710986) (w 0x1843d8886501ca 0x33c24981a304d6 0x1b3c071828709de 0x365436841a3800e))) (q (q (w 0x253a11ac03f060e 0x1f02286c54d0a86 0x1b3c3d786bd9bee 0x219424984c3046a) (w 0x33e07181a3019e 0x2d211ac2f51121 0x13bc32984bd0952 0x241c3d481650aa2)) (q (w 0x68c06786cf04d6 0x24c0ae40cf81c6 0x5761828c8c81c7 0x1f6a067c0cf0f85) (w 0x9e463241a38a2a 0x1f640b1876689df 0x1ec43e087a91166 0x14cc28985150f5a))))) (q (q (q (q (w 0x30a367c0cf000a 0x1b3c00387b90df2 0x6346c846cf8f62 0x1b3e36787ac8da3) (w 0x1b3c3d680051165 0x1b9e0dd873e8d9f 0xadc343835506b5 0x16943ac435b856a)) (q (w 0x38f417285270c56 0xb9632c868b1d12 0x149e495844911dd 0x5ac12546ef8676) (w 0x1bd6700862a8de3 0x2cc237dc2210365 0x104382c1b30e12 0x21c415c85ab0442))) (q (q (w 0xd3c29c8493098e 0x101a020c005019e 0x1c361d984b10026 0x1c12388c3b31a9d) (w 0x35b422385ab0442 0xfc002834f0d22 0x33c43284930986 0x25ec5ee85268e0b)) (q (w 0x1ee2293ccc918de 0x3a38dc0cf0a66 0x3c4003872792ce 0x1ebc18e87af01ee) (w 0x164c00d81868e53 0x1eec3de85810b2e 0x1bf400284af030f 0x13bc63880cf1cd2)))) (q (q (q (w 0x2342398c007063a 0x28c4bb87271182 0x5941f086b51432 0x1eec3d487bd0772) (w 0x14842778c7104f2 0x14ac00387310962 0x124c2638e690e36 0x1ebc18e8729019e)) (q (w 0x1ca6078800e8e4f 0x149e13c85270f81 0x149a398c1f10729 0x1c39387af063a) (w 0x1ef457b86708e4f 0x39a438486718f76 0x31c426080cf000a 0xc7439380e509de))) (q (q (w 0xc7429380070f5e 0x307a393c0070f5e 0x16642d186731a9a 0x307a0c3c7bb030e) (w 0x1964185867503ea 0x1cee2fa8e308e6b 0x9a410a89770549 0x1d64360862b1a2e)) (q (w 0x61c2c481910e76 0x74064801b0f52 0x14cc00380050926 0x39a435a86fd1466) (w 0x104074834f0d6e 0x196428e874f0f26 0x1c9c39a85390a6e 0x1eca064c0cf0d9e)))))))) (q (q (q (q (q (q (q (w 0x61e38883b91152 0x39a435a80c90962 0x14e429b80070926 0x3a4067834f0d6e) (w 0x32639386cf0082 0xedc39ac5c90f75 0x1c4435a87b3082e 0x14c1c0473b803a)) (q (w 0x3c04683eb00d2 0x42408287b3083e 0x1094008812b080a 0x34240b2833d0842) (w 0x1cec18f87a91c16 0x14ac00383830d06 0x1c6c29c85370a66 0x3941a786b70552))) (q (q (w 0x1f0406780e90982 0x1c9c36780410192 0x1ad41dc87348023 0x10a438884170f66) (w 0x10407480110962 0x124c393834f0d6e 0x33c29c85370d9e 0xb044bb86d08023)) (q (w 0x3dc0b28a190892 0x9e418e86e70376 0x1ee43d786c50f52 0x33c299852b0a42) (w 0x1a6377811680a7 0x2363de85bb0f75 0x124c1b089fb0762 0x319403486708193)))) (q (q (q (w 0xc7406480e50982 0x143d787c104f2 0x14e429b874f0e0e 0x12c42148053019e) (w 0x1ad2029c493017e 0x10435b80e9030e 0x10a420b8053069e 0x124c00880bf0962)) (q (w 0x14e429b80070d9e 0x8942fc4011819e 0x196428586f48083 0xc7427740538926) (w 0x32ea034c7af0f7a 0xf6403440c98eaa 0x124c26180e5000e 0x2bca034c01110ca))) (q (q (w 0x1a41b341878b02 0x1eb436780110e0a 0x1a60fd828e8023 0xc763468d4d071d) (w 0x33c00885330ed1 0x1ec21b3c4930962 0x15e21c0c7c10de2 0x7ec0c443eb88f2)) (q (w 0x16ee18382950cea 0x19c6224895d03d9 0x83e191820f0291 0xdc0a984730811) (w 0x40c0fc84c70242 0x9b40c487110d26 0xc14483829504de 0x14cc00880050926))))) (q (q (q (q (w 0x1b84390875d095e 0x10a420b86fd0e46 0xecc06785390a6e 0x2a741c741038762) (w 0x39c46e48d170243 0x1a4c137805283f3 0x286410740538762 0x1ea43d8816506d2)) (q (w 0x14c2dd84c701ca 0x14dc29583b30762 0x124c29086590a3a 0xd842578e690dfa) (w 0x83e00280cf0022 0xa540fd801f062d 0xd9a18bc3070cea 0x33c29987b9041e))) (q (q (w 0x16ee0b28952841f 0x4400283171155 0x33c32c8e690dfa 0xd9c257820f06ce) (w 0x7c0fc83bc841f 0x241c14a862304da 0x12bc0088103060a 0x10a438f87390e9e)) (q (w 0x40e06785370a72 0x40c3dc88ab0701 0x14cc00284291c16 0xd9c06785390a6e) (w 0x382a0fcc7af041e 0x14dc29984290206 0x1a081c0cf0a72 0x33464a41f983f2)))) (q (q (q (w 0xd5a107c4b1018a 0x1bdc39782e5062e 0x142c73e87210e9e 0x89432c851d095e) (w 0xfc5248447041e 0x218c43284930986 0x7e400880cf000a 0x219435f84b085cb)) (q (w 0xc5e0fc80110926 0x21d20aec03f02b9 0x59417a80b511d2 0x12a43e087a9191a) (w 0xfc2b18653097a 0x124c261801102ba 0x6205ac1f910ca 0xb3437885631116))) (q (q (w 0xc5c17280b50f62 0x37244eb86908033 0x2d41818c8c816b 0xfc1ef84290e9e) (w 0x130c1ec808c816b 0x3232046c3b10926 0x111c2b58691070e 0x141405a8d53087e)) (q (w 0xfc2148af10f72 0x2d643284930986 0xda44778a2f1161 0x394425881b059a) (w 0x98c166895882bb 0x14542ea87cd102a 0xb9405a886502ba 0xc5c00c80cf011a)))))) (q (q (q (q (q (w 0x663d7801103f2 0x1474107850b00a5 0x1a029c4931a7e 0x34f46a240078032) (w 0x1c2c63e862b0eaa 0x1c2410e868706a6 0xd6c15b82b50e02 0x9ac24984c107b2)) (q (w 0x109420240198a72 0x1ad43888417011b 0x64263870d01ce 0x1c2498061000a) (w 0x33c29c85370022 0x18ac2d483e48033 0xad438386870e96 0x14e4260835b056e))) (q (q (w 0x87c0718392816b 0x1b7a071c34f129a 0x6cc0c383590606 0x1ae4380806301c6) (w 0x1ac4212842f0dd6 0x382c35586a30d4e 0x252c258820f019a 0x38e1358907069e)) (q (w 0x38c0818d3b1919 0x131c07385390a6e 0x9ac0308019016a 0x124c0088005019e) (w 0x7c49340e3800e 0x40e25882930852 0x374c68983550bf1 0x1a420aec7951c16)))) (q (q (q (w 0x37520fcc9390df6 0x88c387809503e6 0x17c0fc835506a6 0x574212842f0816) (w 0x1bac35c870102be 0x1aac35186a70d8e 0x1425880cd00e6 0xf6469f870504d6)) (q (w 0x225404180cf00a6 0x2194073849300c2 0x322029c0070022 0xecc1d887110d6a) (w 0x33c69f83d900a6 0x2254249806104d6 0x1c008886501ce 0x1c3c1aa8dd280a7))) (q (q (w 0x7c0fb86b50d56 0x323414980959d12 0x104a064c4af0852 0x40c0aec4a91c5e) (w 0x131c07180e70f62 0x14dc29c8019016a 0x1432984bd0a56 0x1841358287019e)) (q (w 0x158c00880070926 0x2924223820e8033 0x5742108874816b 0x2b1405a8e0d1c16) (w 0x32c039874d0eda 0xa1c32984bd0962 0x158c249806104d6 0x1ec407380c9112a))))) (q (q (q (q (w 0x2254382886500a6 0x18413585630032 0x1c00880cf0926 0x1d4a05ac71b0033) (w 0x3344288850505ce 0x18469f808300a6 0x39c44a80cf0926 0x14e003801110ca)) (q (w 0xa4c14884290129 0x24a041c26b0962 0xa3a049c1fd03e6 0x1c3c0ad80930b16) (w 0x113c1aa83530ad6 0x14446688dd3087e 0x1ee4375889504d6 0x1aac35186b900c6))) (q (q (w 0x20c06580cd00e6 0x1c1443280e700a6 0x1400c80b5112a 0x44067849300c2) (w 0x2de41d24005800e 0xb440b580c2800f 0x6600287be8023 0x24ac4d340538ba6)) (q (w 0x153c1f540618542 0x1ce303861c80c7 0x1a72041c557083d 0x19454640938aae) (w 0x2d62f681ec812b 0x2172061c411054d 0x124c6d140c98a56 0xa9c13d88be819f)))) (q (q (q (w 0x96404a40e38542 0x40e1b88cca812b 0x28f20aec2330655 0x14e4261415f96ca) (w 0x2b9433d41f987be 0xa2c2cb41fd8742 0x3152107c62b0962 0xd44090422384d6)) (q (w 0x9661ed89268243 0x3a172c01f1499 0x13042d842e793aa 0x101c01c85b0862f) (w 0x147428586d886b3 0xd9e1bc82c486b7 0x1ea21c0c1090251 0x6bc49443bd8a42))) (q (q (w 0xa4c181818887cb 0x363c0c444118522 0x10be2328404884b 0x7b21fcc3f90b6d) (w 0xd240c5444f8bce 0x130616686f08317 0x10222c5c1f714e9 0x275c4db467b88da)) (q (w 0x83c32b8afa8d0f 0x19f2107c3b10b02 0x198c5c386938656 0x1afe6b881b28d73) (w 0x1732363c17b1d41 0x17363d58cd70ca6 0x1732367c0e91bf9 0x1d9426145cd8ba6))))))) (q (q (q (q (q (q (w 0x1b7e11582068da3 0x17341ec86d10f55 0x1ef22e6c5d30926 0x17362e686e18b7a) (w 0x1bbe34085d90f21 0x2e3a378c2f50f2d 0xb3c32a84a90ac6 0x1eea37ac4bd0c86)) (q (w 0x223c6c486fb8b8e 0xb3c32a86e10dea 0x194c3d587af0c86 0x1bf62368a028deb) (w 0x1ec42e685d30de9 0x16040be85948b9b 0x1c162e887b28deb 0x306c1b28bbf149d))) (q (q (w 0x1b841ec8d890f76 0x1eac3e1863f0e0a 0x17362e685d30926 0x293a30ac6151445) (w 0x1c1e331869908be 0x38b22e6c5cd0f61 0x1eb4386c2d30b8e 0x17363d885cd0ba6)) (q (w 0x1c6e14a8cb50f05 0x1c7e45b85e706c9 0xe922e6c5cd0031 0xcd41b64723945e) (w 0x182e3058ca48e4f 0x242a39cc3310f59 0x271463c473b8196 0xb4413c81bd199e)))) (q (q (q (w 0xcd41b2860a8e97 0x333c4e2460b945e 0x1d561b680068ea3 0x2de23abc3b11509) (w 0x27141d0875996b2 0xe245004761832a 0x1d961bb81ec8ec7 0x7b23b3c2551381)) (q (w 0x2b3c3de47699986 0x1dbe1a78d568edb 0xcfc3b8c6051775 0xe2455c47758656) (w 0x1dee06582948ef3 0x1df60ea844917c9 0x275a3bfc7050f7d 0x1e36347868b0696))) (q (q (w 0x101a3e5c3771141 0x83c3de47d3924a 0x1dfc3dd84930b7a 0x1f6647a8592841f) (w 0x532107c20f0f59 0x171c10747ff8892 0x21ae332841e841f 0x15f2107c20f0f7d)) (q (w 0x153c2b9487182ca 0x1cde22487369113 0xd7a234c4690ad5 0x199c05a488b8d62) (w 0x17b42248768816b 0x1b1c14747698cfe 0x6d66cd81b48d8f 0x1a0244ac26d0db1))))) (q (q (q (q (w 0x2d6195867d016a 0xd9a44dc2ed0681 0x8242d043678382 0x22860bb828e8413) (w 0x7621b3c64d06cd 0xac53d48a980b2 0x22fe13c88e08057 0x13ba460c4db1add)) (q (w 0x5a470744ef8592 0x23460b28da89187 0x2bba470c55d16b5 0xb3412548e583ea) (w 0x149e16485268497 0x250a47ac1ad19d1 0xdc459648f78c6e 0x249e1a98b229223))) (q (q (w 0x12d421a840f0799 0x12e42cf8bff0012 0xa8431b867f0c76 0x103e19e80dd054e) (w 0x166c5fd85d10799 0x13a431784b3086a 0x166e4e1862d0cf2 0x2520eecc1503b9)) (q (w 0xcac3b4409582c2 0x13ae27586548b3f 0x15ca1bbc37716c1 0x91c0ec47698a8a) (w 0x171c06787ba9263 0x1ee448e86e0819f 0x33e0678704927f 0x19f43408667089d)))) (q (q (q (w 0x1efa4a1c32b089f 0x18dc16240cf819e 0x9dc4a149538c5a 0x1124505867092bb) (w 0x26141bb8ca692c3 0x43417949678cc6 0x2616084814885e7 0x1eba4c3c1570f51)) (q (w 0x17343d587c3127e 0x12f425484ed11a6 0x13b63df85d1041e 0x13b4107866311c5) (w 0xca619489d289db 0x1eca276c4ed0f71 0x27ec32182cb09d6 0x3940f689eb0f7a))) (q (q (w 0x9e449e832912f6 0x2fc24986430596 0xca610784ed019e 0x13ae19e869f15d1) (w 0x1eea194c3290f5d 0x2fc2e187b30eae 0x123c0b487668b9b 0xf4c2038055124a)) (q (w 0x3a42e6892b063e 0x1ecc3d487bb0762 0x173605f84eb0b86 0xeb418f853910c9) (w 0x1ecc24987a90b9a 0x1eac05f84eb0b86 0x1b3c0fc831e8b87 0x1f0c2e187a90f7a)))))) (q (q (q (q (q (w 0x2fc24984eb0652 0x171c10784ed019e 0x33e276820f089a 0x1efa0fcc3090719) (w 0x38a067c053019e 0x1406740e39256 0x83e44f8cc4819f 0x107a18fc38712e1)) (q (w 0x15142bb43298ed2 0x1ea436288ec871b 0x24ac53981ec8927 0x13b6319867c89d7) (w 0x1e622e1c17d0e35 0x6167388295030a 0x14ac29986610f85 0x182e30588908b9b))) (q (q (w 0x81a016c02d0975 0x1eea103c3a504a2 0x94614a85b902fa 0x232c2ec87830f75) (w 0x198617a87ab0d02 0x26234fc23b166d 0x4de084813708f6 0x153c367c0890299)) (q (w 0xe8c36f83a88e37 0x1b7e2dc87ba8753 0x19843d582510f59 0x8ac0f642518f5a) (w 0x199445a841e8457 0x59409b46618c6a 0xe1c0c2413780ea 0xc24389418586a2)))) (q (q (q (w 0xc3c389475785f2 0x9bc058476985fa 0x238e21883cc90cb 0x22d2476c0170b2d) (w 0x1e9245ac5e5189e 0x1ea249fcc0702a6 0x17041284971860a 0x266e136829084a3)) (q (w 0x1cc618187310529 0x107a4d2c32516f1 0xe342be8cb918a6 0x27064ef841e936f) (w 0x277e2b186f9136d 0x359a4f6c2f50cf9 0x18cc31b865716aa 0x76a4fec6571632))) (q (q (w 0x185c69b4a03848e 0x28661e3841e9417 0x18c31c80f707f1 0x19340b289eb0e6e) (w 0xfe630081c103ce 0x102c20483af04b1 0x18e6677840684b3 0x22bc4378447163d)) (q (w 0x5c41d447378992 0x1fc4e282068753 0x1fe19b812f0422 0x32da103c2dd07f1) (w 0x5c4608867d00fe 0x7044fe407f866e 0x131411288668423 0x24da1fcc737115e))))) (q (q (q (q (w 0x21aa39bc6650942 0xea2435c8e900c6 0x170410343a9866e 0x1dd447442079286) (w 0x27ae0cf8c78915f 0x322a1e0c3c10971 0x19143318ca7170e 0xf6c31c84c293fb)) (q (w 0x1d4c35a886f006e 0x151420f8421082e 0x1c3a01bc52b0a9e 0x13121edc28f02ee) (w 0x54449f454f8932 0x21be2e087aa8c73 0x301c49fc7a5048e 0x28840b4893e9443))) (q (q (w 0x1ed401b8639072a 0x3a5c1fc493f819e 0x2bfa1fcc5370932 0xf4c69f8cf10c42) (w 0x1ed449f8a218a72 0x30418283f9019e 0xaa410387a9018e 0x94405f85a3097a)) (q (w 0x81e1c183ff0f5a 0xa3c4a681cd0365 0x1c0406883051bf6 0x9ac35186a70d92) (w 0x21aa380c94b069e 0x1ea417a89ed02ca 0x1c0400d80c7051e 0x9ac11180e901ce)))) (q (q (q (w 0x9442d182070f5e 0x962103c7ad019e 0x301c2bc892508ca 0xffc06787b5006e) (w 0x3043dd83f91442 0x1ea43d585b9018e 0x168c154807f0982 0x1ed43d68251017e)) (q (w 0xb6201bc16b019e 0x186c1b683a70b82 0x199433e8679066a 0x18c2bc8485083e) (w 0x180430e407f82d6 0x1a043338a2f16f2 0x15b420f85e50cf2 0x18c01b807f0a8a))) (q (q (w 0x81c3d8816b13be 0x1f0c19980cf0f6a 0x1b2406840378f72 0x6c147407f8d46) (w 0x126c6b5420780fe 0xfe60b0863084b3 0x17642f187910f75 0x1eac25d887b0756)) (q (w 0x12f41ff84f10b82 0x158c06787b5017e 0x1eb412880370666 0x3a5424d84c4806f) (w 0x1640eb425180fe 0xd540d089388adb 0xde2de80368c37 0xdc43f850d0dd9))))))))) (q (q (q (q (q (q (q (q (w 0x18c662e87a88a1b 0x329c35c89ed068e 0x14343dc860b0f62 0x143601b86450cc6) (w 0x2a1a04cc0850131 0x26cc6cf460b81d2 0x21142ec817d0d73 0x290a376cbc10cf2)) (q (w 0x1c062e18797017e 0x5f43cb89ad0529 0x199c2f3875490d7 0x1ac23aac67d0d02) (w 0x12ca49fc0c1018e 0x24fc3b449ad879a 0x26ce1358d9e927f 0x2aca4efc0c719b9))) (q (q (w 0x2ff2510c29504de 0x28bc4484a2384d6 0xe2434e4a3d8c0a 0x28f64758371147a) (w 0x171433e810d0681 0x1a6c20f862f0a06 0xe2413b86931832 0x130a349c66311d6)) (q (w 0x2fc2e14a558c4a 0x1e9c23e861c94cb 0x17ec37f87948f4f 0x124431289f28dff) (w 0x98c16883a093e7 0xb440c6829e94cf 0x299c0fe836d0c6e 0x7f6198826305a2)))) (q (q (q (w 0x6e2533ca3d0f85 0xd944664a6991d6 0x18fc38f8365866a 0x179c102861c8e3f) (w 0x20a539c455119b 0x198c6458beb1832 0x29d631f8c1d11d6 0xe2420f86031a4d)) (q (w 0x17ae2f5841e94f7 0x2a1e331837f1915 0xaf2546cb990965 0xcdc3aa4a9797c2) (w 0x29d43e14aab82c6 0x2ac667b844894eb 0x1bb2386c70d0f61 0x1e42376c7010c6a))) (q (q (w 0x176425c87918756 0xbd433e86810c6a 0x170c05f86ed156b 0x189c64f86788ddb) (w 0x5f43808d9f0c6a 0x1c062e180bf156a 0x109a4dbc39b136d 0x187255fc4b9017e)) (q (w 0x117e23c83eb08be 0x6662d081990971 0x18a2d0c16b08bd 0x1ca1cec5a1073a) (w 0x1ce1928a2f16f2 0x248a2d0c8eb0ef1 0x180c3248bbb14e6 0x29ce2a18a008ef3))))) (q (q (q (q (w 0x2c9427386450bad 0x157c13b4ac39482 0x2b2e0b58062958b 0x236c3328ad5883e) (w 0x2ba637c806295cb 0x18d41988a431509 0x17945724a4391b6 0x1f0a542c3310d02)) (q (w 0x1dc4275444d889a 0x1dc667b87c30f5e 0x150c25c8a7d0185 0x1e3c273841f0942) (w 0xb6c43f88eb1586 0x3941b388588187 0x29f60e687a08f1f 0x287a227ca2f089d))) (q (q (w 0x278e1ec84c913c6 0x3062561c49910b9 0x17043284ae586e2 0x2c2bf82850c7a) (w 0x12e41d583cd0b26 0x176417a8291017e 0x199425086790cfa 0x1872142c1eb0836)) (q (w 0x107c2f2857f890a 0xa1613185d5050a 0x19463de8ced0f65 0xa142f886010baa) (w 0x1a0c22784bd04d6 0x1ebc3d687bb0552 0x253c43d42858982 0x9dc0f6487b8ee6)))) (q (q (q (w 0x12842a18c4b05de 0x23ac44885c5083e 0x2a1c34e45438f86 0x253e3e186030a9a) (w 0xd024d6cbfb1359 0x19e433e82ef0bce 0xbbe33284a10a06 0x2bbe29585f119d5)) (q (w 0x43a579cca91371 0x2ee0a6814b0176 0x18340e183f50b6d 0xfd623a85728387) (w 0x15ca23ac0b301c1 0x38b223fc4e708fe 0xb3c32a460d858e 0x18d44d64afb8c86))) (q (q (w 0x2bf6340867d0bca 0x18d425949b7936e 0x37c340867d1732 0x17645674aff8532) (w 0x2c3e49281da960f 0x21ec444c4791111 0x28642f58c5090f7 0xebc6bc8aa48bd7)) (q (w 0x5f46698d9f159e 0x33dc2754b138b02 0xf644ec86d09633 0xd4c38946d18352) (w 0x336258dc6b113b3 0x287c42e822115a2 0x7455986ab19da 0x367c14a8629014e)))))) (q (q (q (q (q (w 0x168c2eb40a785ea 0x1d8c40f4b1d8ca6 0x28f44758663163a 0x30645628764963f) (w 0x176405388b68ecb 0x36dc6698acf0856 0x160434180cf02fa 0xdf46348cec814f)) (q (w 0x1fb44f68d9e958b 0x2ca633189fd1647 0x9ac59487631099 0x22da3b1c8eb0cc6) (w 0x12842ec841f0ef2 0x9a43138cf50b2a 0x1fb4591880f02fa 0x1fb647586630b0e))) (q (q (w 0x7459a86c30d61 0xa54314826d04de 0x22de0be8d9f0f2e 0xe3c45b8e130fbd) (w 0x1fb46538347046a 0x8d658f8b1d0ec6 0x8d44268e131019 0x207a11acb1d0ec6)) (q (w 0x1fb63fb8ce312ce 0x1fb440183891689 0x20743fb88150fc2 0x1f8611a8a3d11d6) (w 0x1e2c390852d1585 0x55c5698db90bf6 0x33b40ee81ad0f8a 0x16043f187dd143e)))) (q (q (q (w 0x1a7413b83768fdb 0x1fe41c485f106ef 0x1a0c3f68ce314b2 0x1ff23f6c8eb0cc6) (w 0x27f458ec8eb0372 0x1fea3f6c7ed163f 0x6e647587ed0372 0x1fb63fc8ac50fe9)) (q (w 0xdde331838906ed 0x201413f837505e5 0x33b45b0892b083e 0xddc2f886050c06) (w 0x6e447587ed0cc6 0x2c7c3f082350f72 0x1c1c20f42f3846a 0x227c27888f10ee6))) (q (q (w 0xbcc40687fb0c92 0x8d43dc87e10372 0x6e632984bd11d6 0x21a442e82b110cd) (w 0x17cc589423597a6 0x217467686290932 0x19b43e185330f66 0xdc3de42f38f56)) (q (w 0x1fa2179c2f3050e 0x1eec0dc82f30dda 0x367c05f8ab485e7 0xdd613587f3199a) (w 0x6c6314858f0361 0x55c18288b7123d 0x163e53388248713 0x860f382550041))))) (q (q (q (q (w 0x1a0431a80df1519 0x1ec419888db1486 0x194c25e87ad09e2 0x1d5c69846ed85e6) (w 0x1d3c72d470796d6 0x189448947738a12 0x7c42cc85950802 0x1b643ab839511ca)) (q (w 0x1d3c67b84eb042a 0x142428c856b08ce 0x1f9c3e28af102ae 0x100625e866d0fe6) (w 0x15ac23387730f51 0x261c29981dd090e 0x10043e1853315e2 0xbcc37687ad03ba))) (q (q (w 0x33043b944018372 0x1f340ab84870ad6 0x20b40ee853315e2 0x6e420087e30ff2) (w 0x36ca0dcc6ed05e6 0x1e2c353870b00b6 0x35b469f82210bf2 0x96407488670d22)) (q (w 0x2bc467184b7069e 0x100602e8a0285e7 0x6e63dd81b90f71 0x33c2438ab30ddd) (w 0x1bb651e881e896f 0x21fc17a85d90d71 0x1ae6331817d0cfa 0x29e05385bf0dd9)))) (q (q (q (w 0x29425b8ab30de1 0x2fc4f984c50d86 0x5f406784870b86 0x29e05387c2896f) (w 0x29c2c78a3d0fed 0x29a42c740a78f56 0x32da053c1b9014e 0x17642e18679017e)) (q (w 0x334c567858f8756 0xa1c34180370f7a 0x5e43b646ed82fa 0x3c20f8c7f0386) (w 0x17642f28b010d1e 0x199406b80df0a12 0x1a04276862d0cae 0x236c52184eb0f52))) (q (q (w 0x1eb40ee833119ee 0x1d52275c533090e 0x13ac0a887ad0662 0x13ae3d586ed0f62) (w 0x1eb419884fb14a1 0x1eb406e87a88ddf 0x1eac37686ee8de3 0x1eec05387b109d6)) (q (w 0x335c3d540a78f72 0x1f7a1bac3750ec6 0x1f0a275c7f30b42 0xdd61ba84eb0d72) (w 0x1ae63f98a690fb9 0x296420f85f10125 0x27f454387fd1832 0x164a049c80111d6))))))) (q (q (q (q (q (q (w 0x6a452c8b530dfe 0x329c58e85811b6e 0xbd43188347069a 0x77443f88910bb2) (w 0x24e35c87c30126 0x2ae2318c5bf10b1 0x20e3fa87790106 0x73450a85f106ed)) (q (w 0xd1c6538b1d159e 0x21fc2ec8391072a 0x198c33e808305ea 0x20c0ee898711d6) (w 0x20e47586630cfa 0x10fc446878f0991 0x1d5c4d143778886 0x14241bb874f155a))) (q (q (w 0x8540ab856b090e 0x7360e68a1486ef 0xe545538631159e 0x1d3c3c587570bf6) (w 0x14b428c82150e42 0x55c1ff83770a62 0x9e40ee87db1632 0x13ac04188131002)) (q (w 0x6e433683750126 0x111c5a74083814e 0xacc48985ab0442 0x3a443386911306) (w 0x24e2998c97069e 0x942074c38b116d 0x6144c143759a52 0x76c01c83751a6a)))) (q (q (q (w 0xe2425b80e9128a 0x14cc06787ab02fa 0x36ca01cc3ff0126 0x2aec733817911da) (w 0x1ff42c0862b015a 0xfc3d481dd0b7e 0x23e448984c506a2 0x1dcc65e84990cba)) (q (w 0x19b42b584871982 0x1eac2998af1019e 0x24e1ff80930072 0x55c3d481dd0f59) (w 0x6e404180390126 0xe63dc87bb014e 0xd2c34481cd0f41 0x20e2c083950722))) (q (q (w 0x10ba049c3c51aa1 0x2864416807307b2 0x66442c83ab0786 0x199419a83310b72) (w 0x2f0446586330c6a 0x16243368899112e 0xd4c36340a78bc6 0x3a6135860b04b2)) (q (w 0x11542b581510175 0x3044039846508ae 0x2f4c595886880e7 0x1cc401881f102a) (w 0x16e41e18a1901d2 0x18b42f18d37157e 0xbd433286670c6a 0x195c34783471196))))) (q (q (q (q (w 0x1ce05385331782 0x18743fc87a3085d 0x6645bc85c90756 0x178c19883350b72) (w 0x199c31a86331196 0x17c403987b11782 0x14cc5e086570d16 0x1ce01c87ab014e)) (q (w 0xe5423282390c39 0x11f43d240a78ad6 0x2d412a87a48177 0x2ec466861d0682) (w 0x1a2c2f880a702b2 0x2afc50c87c30a66 0x178c44b8383050e 0x199433386570c6a))) (q (q (w 0x2d646582f51782 0x2ee51d829d0971 0xe5411c82470f4d 0x55c05d8a190c0e) (w 0x1fac4008b191c96 0x225c2f185890cda 0xbd45e086650c6a 0x2d43d640e99196)) (q (w 0x17c44c380a6830b 0x6140ee85330d16 0x195c17a80b501d2 0x1cc2f18bc11196) (w 0x7b201cc7b90072 0x5543d2407384aa 0x71463c40a78f52 0x3a61a38a46816b)))) (q (q (q (w 0x4ba0aac5f119d9 0x14a20c2ca91171a 0x28843cb41b99a3e 0x15aa0e6c17d1b3e) (w 0x21c010429d9982 0xd062b180388043 0xdd618482410729 0x219c020c0410d15)) (q (w 0x9bc07543778c42 0x189417484c881d7 0x242a174c85d07b2 0x242a08ec11d0236) (w 0x226c3494207840e 0xa3c00d807f0222 0x171433e82f51216 0x198c1358287019e))) (q (q (w 0x1c0c6d387528713 0x217417486210932 0xe4410c824485d3 0xe2e2848305123e) (w 0x1d7c1af8bab08e1 0x1b4c36b86b30e16 0xc14063890a8787 0x10be0738ddc878b)) (q (w 0x287c3908221174d 0x5c1df445599da 0x1dda238c409080a 0x17c35d86a70936) (w 0x37842028409002e 0x18cc2db405f87b2 0x13ae51e87b0896f 0xd240f88de11251)))))) (q (q (q (q (q (w 0xa3c3de80c1069a 0xf14182890b0722 0xf161358157123e 0xe22294c52b12b9) (w 0x14343de8de10706 0x81a1c4c4eb050e 0x9641c4420784d6 0x14341e287a90a52)) (q (w 0x1eb21c4c4eb050e 0x1eb21c4c38914d2 0x8d41b041fd83fa 0xd0414380370f7a) (w 0x7f41c487c30a66 0x1ef20fec7b10682 0x130c2d582358b82 0xd3c6b688670d22))) (q (q (w 0xe241a087c30a66 0xba41b041fd83fa 0xa1c01b87bd090e 0x13ac3e187b10b9a) (w 0x7f43d783410396 0x3944348360806f 0x1ef400781bb0576 0x1d2c3a888bf01ae)) (q (w 0x1ec42e687ad1cca 0x1ebc1a081cb1156 0x5444df436183fa 0x22ac3d88361006e) (w 0x7f43d783410396 0x107c2ab8a4e806f 0x17143ba87791136 0xd8632488eb1122)))) (q (q (q (w 0xe261c181fd0f5e 0x18aa1e2c037050e 0x169401f83c301d6 0x344c26284c306a2) (w 0x32f424c84f711f2 0xa74243856b0716 0xf143e182e915e2 0xa1c28687bd090e)) (q (w 0xd040e580cf0cda 0x23ea075c03703fa 0x266467a84911a3a 0x192433183410b0e) (w 0x24aa14ec1fd0f5e 0x9e4164833b09f2 0x23c463c438b8c92 0x351c14e818d037a))) (q (q (w 0x22fc164838b022e 0x7f43d782790682 0xba628c82e8853b 0x23bc0dd88d901c5) (w 0x38e45f82c90576 0xb2407186e70e51 0x7e44eb40e3917e 0x17d42b58487048a)) (q (w 0x23e4433869110be 0x2bc417480e3068e 0x103c3d480370396 0x7f43d783410592) (w 0x3ac3d6829d0f86 0x1b72075c341046a 0x3ac29987c303fa 0xa3c00d825081d7))))) (q (q (q (q (w 0xe2401b41f98522 0x7e61c381f8846b 0x21dc264890307c2 0x219c56481f8848b) (w 0x7e612286290c4a 0x1f0c0fc86cb0985 0x14343d687bd046a 0x55c0fe8341019e)) (q (w 0x103a0fcc03701d6 0xd843e142358592 0x1ea411a81f90a66 0xdc1c180eb02ae) (w 0xde0fe83410f5e 0x1eac3dd87010f59 0x7e654287b081d7 0x1ebc3de8ce30f75))) (q (q (w 0x1ec20fec7b30f56 0xe465f823582d6 0x308c22641fd83fa 0xb6c52882f50f5e) (w 0x3ac1c18cbf02a2 0xe432985d703fa 0x1ef436887aa83fb 0x2fc404887ad0f66)) (q (w 0x7f42f186790c6a 0x28640cc42458072 0x200c19a8251873a 0x19943198681048a) (w 0x7f42f186790c6a 0xcc43d842458072 0x7f42f18681048a 0xa764968578848b)))) (q (q (q (w 0x22ec11c852b08be 0xd3c1c88151183e 0x199432b868105ea 0x2443d785e30cf2) (w 0xe6122803903fa 0x2174434849b0d51 0x2b244b2828e83fb 0x21a431486250936)) (q (w 0x91c6c5424590ba 0x1d7439e8473077e 0x102421187210ea6 0xba629c8537080e) (w 0x9421a0c0370f71 0xcd431986350cca 0x1ec42f188cb1782 0xd040fc834101d6))) (q (q (w 0xfac0b4892484a3 0xf6429582e91432 0x1ecc3de8245157e 0x162401b80cf0f5a) (w 0x199431a88cb05ea 0x8240cc42459782 0x24412287aa8413 0xd0401c82a901d6)) (q (w 0x18e4041409184a2 0x29f2041c52b0a6e 0x20c31c839305f2 0x7f429585370d12) (w 0x287c10a85f31b42 0x2c642c08db70ca2 0x1ef43dd87710f52 0x77412882a90f66)))))))) (q (q (q (q (q (q (w 0x1eac1a080390122 0x181c114861c8107 0x2f7458c844912a6 0xf2c50c847919ee) (w 0x2f0431a86650176 0x24404185e31196 0x22d201cc3410072 0x2224194408389ce)) (q (w 0x20e273848b0106 0x25e201cc3410072 0x3dc16240918942 0xdc473f869c8177) (w 0x3ae4a787c311d6 0x194c0758ae90509 0x33b42f88011006e 0x463dd87b10f66))) (q (q (w 0x4401bc16b197d 0x461a080390f62 0x3ae676868910d1 0x35fc34284bf0c55) (w 0x27ea0fec58119da 0xabc0fe424594e2 0x2e8a128ca1f048a 0x62c38786b1085e)) (q (w 0x253c2a142858692 0xba604187b2855f 0xabc1a7822303fa 0xba20fec7bb04d6) (w 0x1eb4226834f04a2 0x441a087bb03fa 0x21740d887ac83fb 0x3ac34480e315ee)))) (q (q (q (w 0x1ebc0e583470696 0xbba075c5f5143e 0x18c14e41b18e6e 0x5944b8839080c7) (w 0xa1c0d8806302a2 0x2ac407140638706 0x3ae0758cec81c7 0x3ac6bf852b00c5)) (q (w 0x38c3d680830f66 0xe415787bb0f5e 0x460fe83410022 0x18e4dc82b10b65) (w 0x1ef400885cb0071 0xd0201cc50d0023 0x18e2071c03903f2 0x1ecc3d482f30a56))) (q (q (w 0xd3c1c887ab0f76 0x294417a87c301d7 0x194c15480c305b6 0xe0c01c834103ba) (w 0x4c42bc40c381c6 0xd1c16282370282 0x54c01087a48263 0x1864098839102a2)) (q (w 0x863d485e50c2e 0xf441d582430fa5 0x8442db84b90a56 0x180432686330c6a) (w 0x82098c7b30382 0x4c433c867d05ea 0x9e432681dd0f56 0x2c6400881c10c02))))) (q (q (q (q (w 0x1dc43d780390682 0x30e01c80e30186 0xbd4075844d0681 0x194c15482db14a2) (w 0xe0c01c834103ba 0x3a433c40eb81c6 0xa6401080b513aa 0x71413c864d05ea)) (q (w 0x107a010cb190c02 0x13b433285e50386 0x2c64010867d0d02 0x1dc43d7864d001e) (w 0x35c06f80e301d6 0xe400881dd0186 0x20c1a040218682 0x71405d40218042))) (q (q (w 0x20e0f58b188073 0x8601085c10021 0x6f4164864d1ae5 0x2ee052807e816b) (w 0x4601085b90021 0x1c5c12440218f7e 0x2b3c2c785968187 0x1ef43dd858102fa)) (q (w 0x278a071c7ad0f56 0x24343d782790c86 0x1eec53a8533123a 0x1eac010870d0f72) (w 0x1ecc3de80e3050e 0x166c57f887a81d3 0x3a4071802109d2 0x3a601085bd01c7)))) (q (q (q (w 0x3ae32f83530d1d 0x133a098c0df1421 0x268a0a0c49f09b6 0x3ec4d041b182b2) (w 0x77607d82be8387 0x7520f5c49f09e5 0x6846df41f9802a 0x39f4287807e83fb)) (q (w 0x15d2108c6ab0ea6 0x110452a42378a8a 0x6b450a4251974a 0x27844ee8a26853b) (w 0xec456e42af93a2 0x199430b867885d3 0x443da42ef8ae6 0x1ed2194c7b705e7))) (q (q (w 0xca6177832909b6 0x6dc1178d6305b9 0xd061bc82c5057e 0x2f1a1b0c0510589) (w 0x9743914389866a 0x282c631438b810e 0x3ec0a6838b011e 0x23f420e810d06d2)) (q (w 0x23e0b585410af2 0xca2086c59b0f69 0x23c3db43298a8a 0x139c5e080e2811f) (w 0x5ac4df82cf106a 0x199446d850d019e 0x5ac1c681cb011e 0xe7612587ee8717)))))) (q (q (q (q (q (w 0x1954274824b0fc9 0xe2c1ce8643059e 0xca404780cf02d6 0x1eda047c08f019e) (w 0xb1c4de438b819e 0x32fc071439d8496 0x20d416789be8787 0x14341e183c585e6)) (q (w 0xf0e5e0824b073a 0xcc40ca89c50745 0x28621f0cadf058e 0x27940cc839908be) (w 0x23c19a8a2f0cee 0x18dc319862d0496 0x1ed4465863507c2 0x32e433041998786))) (q (q (w 0x14341e280e309ce 0x92c1e18199073a 0xcc43b040e382d6 0x38b40ccc2c715be) (w 0xfb45cc424b858e 0x7243da8d0f0d02 0x27e416081e7066a 0x34005864f01ea)) (q (w 0xe6607187b70502 0x136c46080e10969 0x1ed41d487b7093e 0x92e12580e30732) (w 0xfbc5be89cb001d 0x136c46089b7186e 0xe663db808f093e 0x1ed21cec54707d5)))) (q (q (q (w 0x92e071824b0732 0xfd21ccc39b0d01 0xb3c4dd439b8a8e 0x151c2538c4c8753) (w 0x127c26d88c10bd6 0x1ed404787b70c9e 0x38e26080e30496 0x1872125cdd90d19)) (q (w 0xe2c07143c388b6 0x1eec2e187ac878b 0x38c20983e18f56 0xf82071c4c10c1a) (w 0x107a1f0c4c10c1a 0x2fc0978439073a 0xcdc608817107c2 0x38e1e2808f01c6))) (q (q (w 0xf144e280fb1ce9 0xcdc60885ed02e2 0x221c1a08a2e873b 0xda407d81491cea) (w 0x23c1ce854b02d6 0x6641e283a90c9e 0x151c040408f81c6 0x191c491408189c2)) (q (w 0x6662a082ee81c7 0x4ee2a5816b0275 0xff21a0c62d14ad 0x9045c9439d8996) (w 0x191c2a48a4e8753 0xf8618888a0878b 0x18d432b8bbd09a5 0x7dc0ea43f58c5a))))) (q (q (q (q (w 0x10be283841687fb 0x35fa21cc0dd17e5 0xc1c6cf444d868e 0x154413b8be288bf) (w 0x11ce1b48a9684ef 0x13060678011105d 0x5e456781f503a9 0x132e568885c898b)) (q (w 0x130a275c307125d 0x23227cc49909ea 0x10b469c408d8852 0x14a63f8853a8a1b) (w 0x21a229dc54901c5 0x2e945ce45438562 0x170600e8d808b1f 0x298a2e6c5f30a51))) (q (q (w 0x17ae13580c5019a 0x32b22fdc4450db1 0x534323845d08c2 0x18060628dec88c3) (w 0x16ca306c3dd0d55 0x50230bc1af07ba 0xfec26c461987f6 0x1a6c34e86350c06)) (q (w 0x114c1fd46318c8e 0x19862a489a08ca3 0x186620e85410c31 0x368c17a86250fb1) (w 0x3ec1b482c48cef 0x3ec4b046858c9e 0x1ae603c81268d27 0x30a235dc4e91201)))) (q (q (w 0x188426346c78a82 0x241c06588fe898f 0x16046f18b948d97 0x1b5e03380988da3) (w 0x25a016c0310059 0x27e2050c0a108ae 0x1c2463e4457928e 0x7d41ca46dd9906)) (q (w 0x139c2ba46ed83fe 0x1bbe4e98b788aeb 0x311a211c423077d 0xeac21346ff861a) (w 0x150463047018962 0x1c362aa8a188e13 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,869299194305134752),(8,139102516093015),(12,16643711061),(16,139104865656919),(21,108313439338637),(22,118761551339653),(23,108312298430598),(25,59243416400319521383055493),(27,123709353959617),(28,9076838520244908998791),(32,110621398517228527652814911),(37,1035941177416278159),(41,11342110805),(47,31133049948873632766033936),(48,475426708082689692630238068884),(49,4058747614811174461495),(52,490925348289396781),(57,102266461061265),(63,3099179116718851145732),(64,1013428127551529120),(65,16980074677),(70,5167980614),(71,139103321989303),(72,140202431127709),(73,959382182841196677),(74,779215654804922503),(76,7674566190327542120583),(80,7637744768020833730696),(83,85771571437601),(90,1040435979809628329),(93,3099179117818564100100),(94,1121514519011074229),(97,2140043014223769698320),(100,1004359347591594057),(103,16979255381),(106,117110270566547),(113,1148557009174118615),(116,9335079439123485098071),(117,69825297080375),(127,140204511649982),(129,1148555360644874433),(134,1139547610023395412),(139,1031427681043259561),(142,30240126803997),(143,35738288889877),(144,572024227247915055),(152,8449568153646822473861),(154,1004389038701052044),(155,68007870329103000978653317),(157,123709488177345),(160,9076811516241478590662),(170,1076416942569087049),(174,1139542110183596189),(175,140204243140780),(194,4624916812542544200404156116344980),(195,56631627522125),(197,1819489987813892140),(204,1139534415481471191),(209,1144000075715584085),(216,436884902009708561),(218,30829600855720029130375172),(220,4575197900431155626012),(225,9076811516241478590647),(230,250089278182088114108220383238),(233,495452588557656105),(238,9076766462650938220722),(242,220455974060076),(245,9150593986187910340808),(252,216195324652363781),(254,17531453724441157293981700),(256,360328107061862407),(257,1026918033095172228),(259,25389656068923176257732614),(260,4787215711311954991283090314657960),(263,1148557008704037045),(264,37781809897317778159878148),(271,30239925592079),(273,571992890495377430),(277,105015844151468),(278,9076626847213997645974),(280,9076874545743393079471),(282,15100813376),(283,1013430327178821792),(286,819272),(289,15101313169),(290,3800421132488084480022),(293,572017632728301606),(296,463918595811434566),(300,51682885427219),(302,106115355779217),(314,15101313040),(315,5172623584952040883661242843414696),(322,17115575176317557277088818839498670084),(324,1639370194458026028),(326,140204712902837),(334,495452590638030895),(342,1148555358832697527),(343,1013416031379955872),(349,855785096552431766),(353,828761848849604741),(362,101712879157288),(369,69827377356839),(370,3136216737647807332357),(371,74356280539203979342659716),(372,486445391383535689),(375,1139534415682822360),(377,139096341798996),(395,3800470684180291043351),(396,67623992074276),(398,906210496653136089734894305340),(399,4538191810746502094868),(400,1148524020201070752),(401,106115557081245),(404,1139534415480692820),(405,139100905914525),(409,1892424),(416,1130522268155822230),(417,77078282130749907755303060),(418,1135011022027219100),(428,3800470672084522532871),(429,4612068867280560570412),(430,106115690905654),(431,1819489987679658030),(432,74356280566225577106915463),(434,1148557009710751933),(435,1040432131183337622),(438,12953575596),(442,292758717542432797),(443,13503588675189469765710),(448,986376289861664908),(452,16980123821),(453,16980295765),(454,123709756735648),(460,1139540461050339489),(461,1013428677844263113),(462,8486479664990051819654),(468,562985690569449504),(470,391858252457369607),(478,10470006869),(480,959382183109795988),(481,1062963875161890992),(482,1148557008301646014),(493,119685870012375052243550249),(496,562979093835259945),(498,255033179546521786635035754500),(500,9076770979996205965513),(501,123709957988512),(502,1040449725718405270),(503,7969961829224622252167),(506,9261238420729274294334),(508,1139506373773656209),(510,274745968568901670),(512,328798509677707281),(518,7859258841836291530886),(519,1139527816062607517),(520,722987208486467894123423760388),(521,98966516178965),(523,224306412503116),(529,11953940565911451246596),(530,30225285519868054475153412),(531,1139536612959887380),(535,1837537373954097228),(537,77078356061845239093788700),(540,1013428127954018461),(548,12819292332),(550,7047228249940882546761),(551,16980123822),(552,38387453479846891496267846),(554,311992023466418580665611681865),(555,74356059178275094559817878),(559,4612140917727437406249),(560,77077212323189069018562710),(564,436900846203306001),(567,16912130077),(568,97926681115946059326627910),(569,4989950662970815093378419910172745),(570,810733704968315012),(573,123709689569425),(575,1013431976244912329),(579,53332622811168),(585,9334881264245931032604),(595,999917878961954963),(603,9261373541367915528358),(608,1139533859148005463),(610,463926289976598566),(611,67625804152854),(613,3800470679781909323849),(616,999917878962077846),(619,1013428127551529110),(626,7564011834922329342097),(629,562985691240636452),(630,16980402364),(631,1040432131384615062),(636,6107619398),(637,106115288703030),(640,846777897163571333),(646,4021822603116570853404),(659,824258248953725052),(660,3542202753600629358668),(669,1148557009174143191),(670,1148519072331612183),(671,4649007398023202455628),(673,31133308234815862628343847),(679,51683154124822),(694,328785315336847367),(698,8302034749398523125920),(701,1148541614534819985),(703,1071986468787429552),(705,6494042131851214160008),(706,15033409621),(709,37479061866046405432614940),(711,463924642991120452),(717,1139547610023633080),(719,9335178527110239469725),(720,17114833079),(727,1876070),(733,1013416031379972253),(736,255036504018761268568699232277),(737,1139466234619043860),(738,17114833069),(742,314470321470442572765213671500),(757,25995041347460474903633926),(759,1139548158437064877),(765,28715308972093318854197292),(767,127008023109777),(768,1787975784867209222),(773,391843407506776071),(774,14647178705423942434820),(776,835684),(778,140204242903217),(779,495452588758982663),(780,609136020865056176127402901638),(781,571987392802971689),(792,631418941461494533986939224198),(796,1013431966311391261),(808,1035942826683719814),(816,9408947486809692741782),(824,67102135280663800793243798),(827,76468284715774289694400532),(829,436889300727111688),(834,968380035039117478),(835,2576121063724932449367042206154796),(841,67103315912816914850881681),(842,14315123785353289572356),(846,140203706269886),(847,571992889958408224),(849,213856219611140),(850,83019436843078),(851,216055242866692),(852,243207025469734916),(853,218254266122244),(854,869298093920936096),(855,213858904293420),(856,222652312633348),(857,3318039),(858,224851335888900),(859,47832917008403),(860,56825896815999337094086801),(861,1148554809278374072),(862,140202833535100),(863,252558206272996199300352745478),(864,563003834994483255),(865,391858250309730311),(866,99515802632220),(867,74357239927539943622721671),(869,382843356084346909),(871,8191286718314249896081),(872,463926291318824992),(874,3252503),(875,7674750846158937096327),(876,3320765255823988736044),(877,3350807),(878,2211037692068312677798556670951430),(879,1892452),(880,2039910),(881,3318043),(882,3350811),(883,855785096552456327),(886,59927746158624),(887,68915893008024212008738984),(888,117107988004892),(890,486445391383273513),(891,3252517),(892,12953329760),(893,2039908),(894,436889300593090577),(895,562985690770677777),(896,9335083872346448502804),(897,3252519),(898,2039880),(899,14905261975772418277405),(900,9076811514592278274198),(901,216057927548972),(902,8449613206687674122437),(903,217707194990636),(904,27203967239142594794635270),(905,222105241501740),(906,224854020571180),(909,8301967182756507205777),(910,3350833),(911,1148557009912078527),(912,216060075294796),(914,9408839333338694475817),(915,139101174489277),(918,3350845),(920,292763115857379348),(922,1646692),(924,139101174472756),(925,382838957366747165),(926,3252549),(927,855785096552431751),(928,3318085),(930,1876040),(932,3252551),(935,222657145061452),(937,217709342736460),(938,139101174464672),(939,1819489987679600669),(940,1139536612759666865),(941,3542180230654153293840),(946,17114456236),(947,936844940499099784),(948,1819487788119474205),(949,3318109),(951,4685936901221664596009),(957,382838957232390173),(958,55617339985305522233745444),(959,983112),(961,486444288650321940),(966,314473646016437503046470606892),(968,887268506998317097),(971,454900949786730537),(972,18135842856281024290144260),(973,68915560935102388437680265),(974,9408668240540568223894),(975,32946549349750620708782124),(995,238715522013962260),(997,17114325164),(1023,8191178622027588354190),(1070,463922444504809545),(1072,9076653869361651949718),(1073,69827377741886),(1074,3025504733163744821267),(1075,69825297276990),(1076,463922444504735766),(1077,7969952762092520382505),(1078,140203706269907),(1079,1892392),(1080,123709555343517),(1081,123710025089228),(1082,15101321420),(1084,138003206545556),(1086,34088551882774),(1088,9408852906269715611783),(1089,6936791011218812985484),(1090,968391031363379333),(1093,19647295310230786880356356),(1094,60480052568134),(1095,119305065463880),(1097,1116981226327769152),(1098,27203708975707367282163756),(1099,17114833125),(1102,106111328813108),(1105,1148519072331514006),(1106,454910296507842580),(1107,1148519072331612310),(1108,328789163828887559),(1109,101709120978984),(1110,1121520016703504534),(1111,1148557006959206557),(1112,869299194305118377),(1113,101716972797992),(1116,999917878962102407),(1117,572024229194113079),(1118,5172623582532897940802930366758982),(1119,959367338091946117),(1120,123709488275589),(1121,17114603665),(1122,972894631259349140),(1123,1139516820744904864),(1124,30240126828564),(1125,16980418748),(1127,136903694934200),(1128,1013428127954239645),(1129,136903694672053),(1130,846777897163399315),(1131,959370087072440467),(1133,139104999710901),(1134,118761685950612),(1135,9408695262688423854230),(1136,140204712845493),(1137,1026935627428962436),(1138,4575283464424686755886),(1139,105015844151461),(1140,16980222140),(1141,17114833101),(1144,140200551833772),(1145,16912228437),(1146,56628540219439),(1147,9261094287949012394078),(1148,69825498669118),(1149,63777626210742464689619076),(1150,1139534415481462938),(1151,46733808001044),(1152,140204444418232),(1154,7932928714643804045462),(1155,382841706011574301),(1156,117110136283270),(1157,32989040254996),(1158,136901613240372),(1159,571992890495352870),(1160,1148553159809441949),(1161,572010484829143110),(1162,201766424133708),(1163,4095636601008770613294),(1164,90712930852902),(1165,67103352950434537419497510),(1166,38387195238940657437827113),(1167,292763116058705949),(1168,436900845800923153),(1169,1148557009711120606),(1170,109960826789897),(1171,69826370822199),(1173,139100905971886),(1174,123709689569486),(1175,32989040255012),(1176,292756518317727752),(1177,67627213692964),(1178,828762948898160788),(1179,1126021967331868829),(1180,34088551882790),(1181,3726625148993387438100),(1182,9076626847213997441172),(1183,2250741493063529701382),(1184,9224412492627606724791),(1185,16979968157),(1186,454892702644117542),(1188,9334881264245931221125),(1189,571992890495377446),(1190,69822679752751),(1192,139105067180238),(1193,1130507972356915350),(1194,1148555360443678935),(1195,140204578291884),(1196,106115221553309),(1197,118210453495989),(1199,8523395679932774531204),(1200,67102135271650004267352209),(1201,15101280465),(1203,140204712976565),(1204,1026937276696404133),(1205,846777897297813668),(1206,8449437548707872874653),(1207,1121496924677243028),(1209,495452588020785190),(1210,67627213692996),(1211,103915996954781),(1213,828761849185280148),(1214,71333560125763489279221905),(1215,1121499673590669476),(1216,1121500773102297238),(1218,8191340761509778399382),(1219,85768417058849),(1220,38387896237737305700835372),(1221,30240126844950),(1222,454892702174330888),(1223,62870636653085369849487502),(1224,572010484829044787),(1225,9076653869361651695667),(1226,7674624745369370738828),(1227,436900845800652817),(1228,9224480046622218576019),(1229,32989308690452),(1230,986391683225854100),(1231,562996686356914205),(1232,9076811516241478590614),(1234,139101174472881),(1235,623979815286658158755778363540),(1236,123709957996577),(1237,139103590424733),(1238,8412688192243150454984),(1239,972895731307806868),(1240,9224480046622352752787),(1241,454896551404675113),(1242,123709958062287),(1244,495452589698629654),(1245,136904298913976),(1247,1139516820946346144),(1248,8302016736649146867872),(1249,1121531562246709432),(1250,106115691372716),(1251,6936754982421794029713),(1252,9076811514592278274246),(1253,972895730301067411),(1254,968374535333134468),(1255,8523224525002509566087),(1259,38387490413869084560539692),(1260,14905541203348301398060),(1261,69521019982603231002017926),(1263,454892702778236933),(1264,106115490054304),(1267,869298094524858513),(1268,8781474434586324025489),(1269,8523251547150365376551),(1270,16980590653),(1271,609133602644441497256705409062),(1272,9224227824150620029085),(1273,959348091269046308),(1274,846777897163235461),(1275,846779545021554836),(1277,463918595878494230),(1279,1148524019664003133),(1280,140204511650014),(1282,140203236270257),(1283,106115154485408),(1284,495452589698654246),(1286,62871559003799854209187985),(1287,9298023808193663434908),(1289,76473819184913246393303190),(1290,60480052568102),(1291,8523251547150365401238),(1292,1031444175731146949),(1293,6936718953624775065733),(1294,56631627399206),(1295,463926292795432998),(1297,463901001746030614),(1298,6494006103054195196039),(1300,463918596079820822),(1301,116558702747783),(1302,1121500773102297223),(1303,139101174472878),(1304,1148553160883159219),(1305,69827377872958),(1306,9297978754048064987190),(1307,1148553159809417388),(1308,9298194926832661831741),(1311,106115490054289),(1312,140202833805519),(1314,4361173682034490242070852326752391),(1315,9261305965378909757502),(1316,69827377872990),(1317,3136320334185749331972),(1318,382843355748802580),(1320,9335079425378516115624),(1321,91812442480676),(1324,495452590638030889),(1325,1148517422460141725),(1326,139102919516317),(1327,968371786755506323),(1328,118209647976595),(1329,25994192765705135744663556),(1330,1139492626119434281),(1333,140204712845502),(1334,1148557008100319422),(1335,1148540514956067020),(1337,1148555359436939483),(1339,37478951172067865758367772),(1340,140204712845505),(1341,1148557009912283340),(1343,972894631594729629),(1344,972894631594729605),(1345,122609976590540),(1348,62871559003799854209179781),(1349,1148524020469465248),(1351,9076667383459068944534),(1352,564565040962561218607280554141),(1353,118211795820692),(1354,968391031363379357),(1355,4989943235330579381096770515427401),(1356,14429642884),(1357,118209782145156),(1358,69827176046639),(1359,69825296998447),(1360,74960485212607560323203220),(1361,1148524020469465245),(1362,4575283472122610548780),(1364,2361444477154332344336),(1365,16980123805),(1367,69822948237350),(1371,9076798001594171465878),(1374,463909248687333417),(1376,247725470584791078),(1377,463922444773285961),(1379,4612176966317611827237),(1380,56631425687559),(1381,15101190337),(1382,9408974506756511072358),(1383,59380540940324),(1384,463924644064911433),(1385,463924644199129120),(1386,123709689528513),(1387,140204712845495),(1388,7932964712101116903478),(1389,1135029716073300092),(1390,59380540940356),(1392,6778626084),(1393,968378385771675814),(1394,17114456257),(1395,16980082867),(1397,558506283218092081),(1398,200664764760108),(1399,1076482913400971337),(1400,69825297129531),(1401,77076031227103613777657878),(1402,140203236507838),(1403,56631627014151),(1404,118211795779732),(1405,136903694753975),(1406,9335079440773625217212),(1408,572024229395554336),(1409,68726255132717),(1410,572025876515348512),(1411,130299040931876),(1412,1004420926618452022),(1413,108312969494662),(1414,563005483322417188),(1415,900799093532860452),(1416,549493036313624597),(1418,1148555359436914878),(1419,968391031027835037),(1420,16980025518),(1421,314455812589494558115252715524),(1424,572024229395554366),(1426,1148557009711014095),(1427,932341890627543180),(1431,4021840617514677665836),(1433,9334908288592877338781),(1434,1819489987478298665),(1435,571992890025566240),(1437,869298094457921712),(1439,4648863265240792809516),(1440,292764215503224849),(1441,562985691509088288),(1443,314465183056012789434441646124),(1444,1148553159809441964),(1445,56631627382820),(1446,959372835784401053),(1448,106115624304785),(1451,118761551470739),(1454,572025878461554743),(1455,139104999669933),(1459,1824027674583752780),(1460,14942434723934132338750),(1462,1783495277937418316),(1463,572024777003687974),(1464,436900846203641888),(1465,136903627808916),(1466,139101979713693),(1467,1148536114828992690),(1468,12953534641),(1469,1135007168165748790),(1470,981902929958609095),(1471,7674633752568625479820),(1472,562985691710226461),(1473,1148536114828992693),(1474,936844940499099788),(1476,7859141737249454276765),(1477,6493974569610130817159),(1480,436892599463739424),(1483,563005485335814217),(1484,1067478469435760772),(1485,463926293332353097),(1487,2990405),(1488,463906499438460975),(1489,463901001544548359),(1492,7674638256168252850309),(1493,292766964148076561),(1495,1148538315999994054),(1496,563017030878896181),(1497,1076486768202145926),(1499,4021840609816753848364),(1500,1013428677307343008),(1504,16980590821),(1505,130298906689604),(1506,7010591510958125006983),(1507,16980082861),(1508,4990042280206309504225034221305990),(1509,7121298999746992775313),(1511,68915560935102388437680260),(1512,62870636653085369849487496),(1513,463922444504735782),(1514,455617246613719975830416310335),(1515,455617247499303311754627047497),(1516,6457112614906776092808),(1517,100615448576132),(1518,12282159236),(1519,9076770979996407218326),(1521,609136019573626447386241253544),(1523,4575283472122610548773),(1524,125908511531209),(1526,454917444139032612),(1527,869299194305118383),(1529,123709488275604),(1530,8449437547608159789189),(1531,7969961830873688367239),(1533,118761551708293),(1536,140202632265903),(1537,123709958054089),(1538,972894630990553221),(1539,123709957603473),(1541,1148548761964372158),(1542,140202833731774),(1543,382841706145816605),(1544,139104060186781),(1545,139104999710877),(1547,140203706294462),(1548,17114456254),(1551,571992890830938160),(1552,9076770979996205965462),(1553,571992890830938144),(1554,292768063391268881),(1555,1013431975909269661),(1556,9076798002144061571207),(1557,999917878962151559),(1558,9076838537839242788999),(1559,123709555318944),(1560,123709958062237),(1561,1139541011276013700),(1562,4686035998007800373303),(1563,118211795853513),(1564,74357129229057803783684231),(1565,562980193548083220),(1566,8191286718314249896071),(1567,1130525566757953671),(1568,123709488177287),(1570,1148541614534877392),(1572,1071986467646464175),(1577,1139529467276435661),(1578,571992890495352854),(1579,9076798003793396162695),(1580,7563957791726800871560),(1582,436884902144081949),(1583,4990042282019735149658621567631494),(1584,9076798003793396162710),(1585,7932955736241568268438),(1586,8523224525002509721750),(1587,1013428677374115935),(1590,1148518522240155798),(1591,846777347407683732),(1592,1031424932129874068),(1593,562985691710398496),(1594,1148517422661345425),(1595,2089249138005804045390101610545156),(1598,224307687710798),(1599,38386715538020300621275180),(1602,9187437916045448609949),(1603,1842018980395655174),(1605,139104999694510),(1612,7932928714643804070023),(1613,828762948495523990),(1614,828762948495548566),(1616,140204712763580),(1617,950360688592978068),(1619,140204712976574),(1621,9261373532570748764310),(1622,631423777755100336306609701014),(1623,572025879535558743),(1625,9076653871010986516646),(1626,16979435581),(1627,138003005079700),(1628,123709555335328),(1631,123709353959584),(1633,9224227824150620070045),(1635,139101979811997),(1636,824258248953725061),(1637,1148555360644874430),(1638,454893802491289620),(1640,224306882322510),(1641,463926291520200745),(1642,9334507411593541099561),(1643,463926290647785513),(1646,454892702778163205),(1647,139102919237789),(1648,139101979844796),(1649,3800484190580187258921),(1651,33539064520742),(1654,495452590638293065),(1656,64380760554111020678324294),(1659,16980025517),(1660,1013427027637182621),(1661,4649011904371877331020),(1662,47832447107091),(1667,4685936918815998287894),(1669,9408852905719624155286),(1670,123709957972128),(1671,123709488275652),(1672,10256777048639016419346),(1675,38386900045993434027507756),(1676,240187571441019956135555612716),(1677,119311306784854),(1680,136903760986196),(1682,247606143699950350403966746630),(1684,26391030702085),(1685,572017632325853246),(1687,463926292661215268),(1689,572013781216305199),(1690,454892702778335252),(1691,16980476083),(1692,3542180232303420735516),(1695,572004986935435337),(1704,959382182505652357),(1706,4095641109555126394930),(1707,463904850171043881),(1708,463901001410486280),(1710,27204041026120537960800260),(1711,3800484172986658979881),(1714,4095636594410358423596),(1715,4827785482278566801817606686490711),(1718,572008833883758630),(1722,4685936913316963606569),(1724,55531914371117),(1725,562985691710398512),(1726,1842007985816510510),(1727,4685936917166730846270),(1728,31131795439656287464644612),(1729,4611978781543580901381),(1730,4685936903971114770473),(1732,3800484189480675614761),(1734,3800452665382795665449),(1737,1004372540053184550),(1739,1035941177416278183),(1740,69827377856572),(1742,314474553005990655442641436716),(1743,454896551270432809),(1745,454910297112125460),(1746,68723436593188),(1747,572024229798355023),(1749,14942326625993236824068),(1750,572013783632502857),(1751,3763586205431351590988),(1752,19647184611749197334495236),(1755,463926292795170823),(1757,69826370871355),(1760,68726724976693),(1761,9076653868811761819798),(1763,118761551708181),(1764,1819524072808636460),(1765,4685972948712528855103),(1767,119989097577945141587787799),(1769,15053115172981817532478),(1772,67627347927078),(1776,56630687752199),(1777,56631426015279),(1779,2398355985748178935849),(1780,436884902143926289),(1781,74357129229057799958372487),(1787,140204712927415),(1791,69521425837986203972141206),(1793,2951807851952473432101),(1795,572025878461669447),(1796,572025877991931983),(1800,140203236532407),(1805,1837537373148790860),(1807,563017030409134125),(1824,68726725025851),(1828,572024230267854903),(1838,9408695262138332397718),(1839,3726535066004918345748),(1854,217711691604046),(1859,292763115857453076),(1864,1837538475210555468),(1865,490917101146767368),(1868,1646694),(1880,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305a38bc30d1845 0x2df426a47238be2 0x127c61b8ab70aaa 0x12245c244d581f6) (w 0x1cde54c895e8e53 0x30423a5c00901c1 0x127c2598bfb1732 0x5b44f3475189be)) (q (w 0x70e32781c282db 0x24423aec167074d 0xf4448d475f8aba 0x278412983228ec3) (w 0x1d623b1c95902c6 0x49a3acc253145e 0x13fc31e476d820e 0x2de05980b709a6))) (q (q (w 0x134e5d78c5707f5 0x13fe07d864f09b1 0x2a942f085f715d9 0x18f62c9859703f6) (w 0x1a3a3b8cac91745 0x99c5e5477392ea 0x180c2ac80e28eeb 0x106020868e8ab3)) (q (w 0x119c34584470809 0xec1f347778a6a 0x1a4a1f3c4050816 0x191c5a4469382c2) (w 0x42e0858a5e8ef3 0x1a323c7c1f70b31 0x343a547a19bc6 0x12cc01785028e97)))) (q (q (q (w 0x372454f8392805f 0x1e8e0f983928a07 0x2723d3c4890139 0x191c3af409d810a) (w 0x1f161e58af88ebf 0x1a6c64582331245 0xd3c6f447d38cc6 0x1f7668d84b48fb3)) (q (w 0x8aa128c43f04a1 0x1b5a102c2ed040a 0x2e7c211422b8906 0x7c0fd85910512) (w 0x5e00b83ba8513 0xbb60ca833b0549 0x273a01cc64d0071 0xe2c3da43bb81fa))) (q (q (w 0x112c27a89168847 0xe3c347868d0436 0xc1c32c8bb1085a 0x164612386fe887f) (w 0x106620c841b0ac1 0x19d418e842d1229 0x218c22584f50cb2 0x18a41d6431d9466)) (q (w 0x5be0b78c06875b 0x34622b0c6470cc1 0x1986243856b0a0e 0x19d237fc08d13ad) (w 0x1f7e185838f03ea 0x12fc1388d550d81 0x218c12285370dfe 0x126437f424587b2))))) (q (q (q (q (w 0x9141a9868910ba 0xed4202424587b2 0x12fe3a784430bbe 0x12fc22182010d55) (w 0x130c24c849b0db2 0x345c3c48a490992 0x80638987150e1e 0x12fe43182251491)) (q (w 0x26ea1cec04f0739 0x152c0e144c385a6 0x42e141810a8387 0xe6a141c1690e35) (w 0x1294363439b89c2 0x11862af84608d13 0x612360c16112c1 0x33c3e0418581ba))) (q (q (w 0x1bfe3348a728d8f 0x32ca38dc8f1146d 0x192438d478991e2 0x1f866d7862a8e37) (w 0x1e540208537082d 0x7ec49747959d22 0x283a3f1c3111b32 0x334c42347e583ce)) (q (w 0x11e420f47e7908a 0x1fa6067883088f3 0x17a421d47eb907a 0x7c42ca47ed80fa) (w 0x1fc656081d48fdf 0xb8617082df0569 0x3092115c07b0455 0x152c2bb47f382a6)))) (q (q (q (w 0x1fde2478b7e8feb 0x1fe606780111065 0x1fee65c88730aed 0x20cc3fc885509d2) (w 0x11e23fec83f019e 0x314c3fe857105de 0x20cc3fc885509d2 0x13a4438883f019e)) (q (w 0x33c41987f910aa 0x151c4da42ef907e 0x15c61f5841e88f3 0x15e41778a5d090a) (w 0xbbe17781650a96 0x2922222c4451c0d 0x318a220c4430882 0x8942d9444381fa))) (q (q (w 0x2e841424579843a 0x19a42ab869a850b 0x24bc49f88c88ff3 0x14cc5ea8d7e8ffb) (w 0x111c204480187b2 0x205613c89049027 0x20b66d1842d1495 0x20be285851d0eb5)) (q (w 0x20c62ee8d791b31 0x2bd241fc533097d 0xf2425d485586e2 0x8c61188be290bf) (w 0x2d1a039c26100e5 0x14c45b8487196e2 0x21de3768d9890e7 0x21ee3a787930081)))))) (q (q (q (q (q (w 0x366243fc0791329 0x255c4a0450d8a1a 0x16d4350488783da 0x345c3c645b589b2) (w 0x3ec2ae8ab69113 0x94420b48918c92 0x85c10d85b29133 0x22f22d9c5790726)) (q (w 0x2d9c524489b8c92 0x22861a686ae913f 0x245c262c1a90989 0x150c5e948b598fe) (w 0x6a43b08d848a87 0x11740254761869e 0xcc43ac86ee8097 0x232c528445d84c6))) (q (q (w 0x1fc60d087f08ddf 0x175a2a6c54d07d5 0x8cc1f584590b6e 0x19943568007083e) (w 0x2c6404185e50c5a 0x32fc46d88cb09da 0x1e46383310d02 0xd3c0d48b6f0d19)) (q (w 0x9c41a982ea8107 0xeb430542338cbe 0x116600887e8875b 0x13b624485e50875) (w 0x3a1a1c3430f59 0x1574081460b97f6 0x15162a289368207 0x17d40d688f5044d)))) (q (q (q (w 0x12ea0d6c355043e 0x1a8210fc6730f22 0x8741f24227896e 0xf96135887d056e) (w 0x13fa25bc4dd09a9 0x152438d44d58ab6 0x1ab618987a88d43 0x1ed43c8c0050f6d)) (q (w 0x22de01b813b0fd3 0xaea45eca070f59 0x2df2021c0450086 0x138407a89cb0e12) (w 0x150460147098c9e 0x236627388c4919b 0x1eb245bc8b70f65 0x2d343d648ed92b6))) (q (q (w 0x240e19b8b5091df 0xd5a458c2cd1161 0x7ec14a472f8e5e 0x27da482c3111b32) (w 0x58c1298b790646 0x144ad87b684a7 0x1eb43d48b4d0f6a 0x146c3e749158a36)) (q (w 0x24543e047cf8a26 0x2cea48ac8b70f72 0xb1c48a833108ba 0x130441d42c78f5a) (w 0x117632784b68663 0x1eac3dd86f50f79 0x16fc34085d9096f 0xb1c3d988b10b92))))) (q (q (q (q (w 0x16fc25b44c186d2 0x23940d581d4896f 0x10ac13680cb039a 0x5f43cb8d9f052a) (w 0x1eac3dd87a90f7a 0x19b43d985bf096e 0x28bc10a833705ea 0x1ecc2e482c70982)) (q (w 0x3672215c7b30baa 0x1c2c39744b78a2e 0x1cbe2ab89848983 0x87a458c4e30331) (w 0x1ec210fc783017e 0xc2c38a42cf859e 0x23962748afa8f07 0x136248ac54b1861))) (q (q (w 0x1dea48dc3f10ab6 0x4ba3bdc17d0626 0xc1c435492992ee 0x250621187c0926f) (w 0x251e4c483d30401 0x19e0368067001d 0x153a4a7c3071215 0x137c259454f8a5a)) (q (w 0x217c20f4957893e 0x256661a87b090bf 0xa4c4adc03d0bd5 0x9ac1a782231296) (w 0x257e52e841e92bb 0x9ac15a895b0565 0x25862a2841e92b7 0x379a4b2c6091815)))) (q (q (q (w 0x13f41754971860e 0x13f62258d65122e 0x1ea24bac4a10969 0xd3c4b849798a36) (w 0x24ce4998bb092e3 0xdfe043837f0295 0xdfc52d89770d71 0x296a35cc0d3020a)) (q (w 0x260e1bf812700f2 0x2a0406f802d1945 0x206418687d0805b 0x261622585288fa3) (w 0x33c40c49959c92 0x5ac3fa49a3902e 0xc440348674936f 0x1c5c08d829080d3))) (q (q (w 0x228238bc30d04d6 0x19044e448a18692 0x27260398ba8937b 0x1eb2470c8e10f59) (w 0xb4c19049cf865e 0xb4e16987ac93a3 0x27c24e9ca190965 0xcbe197827b06c6)) (q (w 0x1eb20f5c1eb09a1 0xf0427843638a02 0x2de455143c1896a 0x157e2af86ce8a03) (w 0x257a367c8b9001d 0x26941d148b98bca 0x22cc3d643a3874e 0x25c02386509167))))))) (q (q (q (q (q (q (w 0x257e0258079131e 0x21ee233856510f5 0x107a43bc8771b91 0x1d457c83c90702) (w 0x10e43d6438182c2 0x263e06e87ac8873 0x1a624d2c4850ae5 0x57a4eac6051892)) (q (w 0x26043d6415f8aba 0x10742a984d29303 0x9f613e87ac89a7 0x86439888950521) (w 0x1a244ac391072a 0x390436c49dd8c52 0x52c102809693c7 0x37606e89288297))) (q (q (w 0x1fe2102c5510ae5 0x16ac489492986fa 0xc624f2cd2b10ce 0x1bb41ca8bb103e2) (w 0xce43d643198606 0x64e0c987ac8673 0x1eb20c6c18d0f59 0xa8c3d6429f853e)) (q (w 0xb0e16187ac8547 0x1eb2376c8610f59 0xb2c3d642a18542 0xcb619687ac8597) (w 0x1eb2152c2a50f59 0x220c3d642a7854e 0x38614380e090c3 0x1eb206cc0d90f59)))) (q (q (q (w 0x35c3d640d381a6 0xa6614c87ac81af 0x1eb206fc0df0f59 0xb443d6429b8536) (w 0x63e0c787ac85a3 0x1eb2164c2c90f59 0x9ec3d6427984f2 0xc9e19387ac84f7)) (q (w 0x1eb20c8c1910f59 0x65c3d64195832a 0xb7614382dc832f 0xb5a16cc28705b1) (w 0xa1c0ce42d7850e 0xa5e14b87ac833b 0x1eb219ec33d0f59 0x25ac3d6433b8676))) (q (q (w 0x25ae4bf87ac9107 0x1eb249ec93d0f59 0x25dc3d649499292 0x25be4b787ac92ef) (w 0x1eb24bfc9f50f59 0x269c3d6497b92f6 0x24ae49587ac934f 0xd12116c22d0f59)) (q (w 0x29fc3d64345850e 0x27c653087ac93cf 0x1eb23cdc79b0f59 0x2c5c3d649f5951e) (w 0x27e655087ac93ef 0x1eb24feca910f59 0x2d5c3d64a0396ea 0x282e5c487ac940f))))) (q (q (q (q (w 0x1eb2484c9090f59 0xc843d64a0f945a 0x28465c187ac8643 0x1eb2510ca950f59) (w 0x25b43d640bd817a 0x236e46d87ac92db 0x1eb2513cbf50f59 0x31c43d64885910a)) (q (w 0x24d649a87ac945b 0x1eb251dcc850f59 0x33dc3d64a3d98ea 0x103620687ac9487) (w 0x1eb2527cc6f0f59 0x22fc3d64a5199be 0x29566a887ac917f 0x1eb252bcdc30f59))) (q (q (w 0x13ec3d64a139426 0x285e50b87ac89f7 0x104a146c28d0f59 0x149c3d64413850e) (w 0x1b1636287ac8a4f 0x1eb2277c4ef0f59 0x1843d64a5b94b6 0x235646a87ac80c3)) (q (w 0x1eb208bc1170f59 0x103c3d648c7918e 0x259e4b387ac881f 0x1eb2107c20f0f59) (w 0x2d43d644938926 0x8261438208816b 0x1eb20c2c1850f59 0x234c3d642af855e)))) (q (q (q (w 0x11d6143847491a7 0x1eb2261c4c30f59 0x235c3d64a5f979e 0xbb617687ac91af) (w 0x1eb2143c2870e95 0x20543d641318262 0x205666487ac8e97 0x1eb2049c0930f59)) (q (w 0x1c3d646ef8dde 0x1ae635c87ac800f 0x1eb24c1c9830f59 0x27443d6402d805a) (w 0xcbe19787ac93a3 0x337206ec0dd0f59 0x218a1dcc3b911fe 0x1eb632c868d130a))) (q (q (w 0x1022157c16b055d 0xa5247fc441088a 0xa52172c0cd05ca 0x271c52d498582ee) (w 0x127c4e949c792ee 0xbec3c149d389b6 0x260c1bf89768f07 0x31741ba8dc886ff)) (q (w 0x11fa4c1c1570e9e 0xbc20f447f8a96 0x18b45fd847509ae 0x318423f849f09c2) (w 0x2cc26b841f0a82 0x11fc270800d140e 0x127c270860a805f 0x2342017c02f1882)))))) (q (q (q (q (q (w 0x138425a802f0916 0x143c2e6402f893e 0x2ce2918a3310c6 0x345a23fc1651a19) (w 0x135e32c88630fbe 0x28ca2e6c1f50fdd 0x154c34b47ef98fe 0x366234bc6470cd2)) (q (w 0x5dc18881d503ea 0x298639c88ca91a3 0x1a044608c331a1d 0x23c3d74a67805e) (w 0x29c60bb8e9294d3 0x29da539c3b11619 0xd3c1c8822305c2 0x177e21685de85c3))) (q (q (w 0x2d9c3304a759762 0xe8c39389e094fb 0x128e25184b48747 0x24e234ac8a10d29) (w 0x3b2393c221044a 0x243c15c803f04e6 0x359436a81a9157a 0x177a01fc34f0e1e)) (q (w 0x7846d28dc102fa 0x1f0400887b68bbf 0x1286250841e93c3 0x107a027c04f06c1) (w 0x122c2ba43618ff2 0x1fe643b83908aeb 0x1ad243bc659128d 0x24c278403b8076)))) (q (q (q (w 0xa9253fc635096a 0x6541524a818326 0x28f403a8b26950b 0x2a363c18baa950f) (w 0x4ba547c2f71335 0x24ba548c07501b2 0x1a241fd4a9583e2 0x1a2632084e3137a)) (q (w 0x1c023d1c7a30721 0x32e06589070c52 0x2cbc5db844b1b75 0x2a7410b8dd88e03) (w 0x16f420e8688842f 0x1a262fa8a32883b 0x21f2483cdc90e26 0x317249cc939007a))) (q (q (w 0x25343ab49bd9b92 0x27541954a998726 0x120624085e511d2 0x14ec1e2815d0d01) (w 0x33606683b882bb 0x195c30f8bc30cfd 0x1e3e0ff878e8773 0x165c552861f0eed)) (q (w 0x21ec1f345978b32 0xba42c987470c3e 0x21ee2888aa50e42 0xf5c2f086010f09) (w 0x119c30f84050b26 0x164e288887b0eee 0x12c418384951549 0x13dc5524495949a))))) (q (q (q (q (w 0xa2c2568ac70c56 0x1a0224ac1fb092a 0xa2c58844ad867a 0x1dfa145c58d0cde) (w 0xffc3db84230022 0x66404089c08963 0x158c25886f909c2 0x104c33b873a8103)) (q (w 0x1eea258c3b10f52 0x286410444f79b12 0x2f0431986350cca 0x108c07485e31196) (w 0x3a656580810f6e 0xe0c3df82d50219 0x1edc06780e90396 0x17941cc857c81d3))) (q (q (w 0x26ec458896315aa 0x3a607487bf09c6 0x242c086c4130f69 0x1794663868105ea) (w 0xb56194841e8413 0x2f043dd8c130961 0x2043d9841f0cca 0x2b2c10482d51596)) (q (w 0x136c4db408181d2 0x20400887b70413 0xb4c003408181d2 0x1ce40b588c70dde) (w 0x1eea003c7b50102 0x254446d40e98762 0x20604087390d02 0x2042a3816b07d5)))) (q (q (q (w 0x108a003c0070716 0x126c4fd40818022 0x922142c2850562 0x74a16ac71902a6) (w 0x191c0af41d387b2 0x23541b1800e82bf 0x1b9c13c8c9d12ee 0x36440a43298592)) (q (w 0xe02194c32917ba 0x284c4d8438181b6 0xd8c2c3818d001e 0x319449581171106) (w 0x193c11682791932 0xe6664c89cc8717 0xe1469f801703b5 0x27cc2cc84d70f2a))) (q (q (w 0xbec002867315c2 0x5d43d587830e86 0x9e417a82a5149e 0x124404987b287d7) (w 0x1114292891319e2 0x262400784150882 0x372468b80390ed6 0xc742ed83470696)) (q (w 0x3544c783eb1b32 0x1ed42d182790222 0x16e43dd8e1f000a 0x107a049c7b10cb2) (w 0x8de27388d9046e 0x5a411b88770f65 0x24242c887a5091e 0x2d401c843d0f56)))))))) (q (q (q (q (q (q (q (w 0x37243dc874f1a2e 0x143c29183470696 0xc346cc831d0a36 0x168c13c80930f52) (w 0x1eec70f80050f6a 0x24e3d886590b72 0x263c2ba8a4f0309 0xbd418681510f52)) (q (w 0x4843dc852b0726 0xd4441f84bf153a 0x1ec400287b50126 0x135a049c5b90cb2) (w 0x2d617d823b070a 0x5c0d287830e85 0x10a405a81db03aa 0x293c0ba87ab1696))) (q (q (w 0xc343d4898f054a 0x616254827905ea 0x122c4c78bb9046d 0x143c3dc87a909ce) (w 0x345c524878d096e 0xe541c781510696 0x8de32c87b10242 0xfae06a81611419)) (q (w 0x1e34273816918cd 0x1ea428d850f0f72 0xfae32c848d07d6 0x54c2878b051111) (w 0xde437344138cb2 0x1ea406a8a0b001e 0x1eac16488bf0826 0x8e41f587a5048e)))) (q (q (q (w 0x366409085db046e 0x1eec2c08831030a 0x9e43d883ff0b92 0x6163de87c10cb2) (w 0x17cc3c685331a71 0x8de32c8ced1c3e 0x76c2048289080d 0x28b43d58247124a)) (q (w 0x366427c82370f76 0x1ecc3d883d9011a 0xa263d280930f7a 0x5d43d580b5161d) (w 0xa2417a82a5149e 0x1ec41ec808d04f2 0x2d604987bd0f66 0x107c21e84f90e9d))) (q (q (w 0xc2c4ce84e5120e 0xf6404682f505f6 0xa263d88161131e 0x22423e8073013d) (w 0x1394095841f020e 0x1ee21f5c161133a 0x27a424785f1195e 0xfac4bb876704aa)) (q (w 0x76c0ea8055033e 0xe3c1a5820103f6 0x19640908161131e 0x806380878c83f7) (w 0x28b43d581fb0482 0x48427c82370f76 0x263c05a82891b32 0x23425486590222))))) (q (q (q (q (w 0x1ec404987bd07b2 0x74412440b58f66 0x1d6c50e871d0812 0x1e3429c870118fa) (w 0x11c20e8c3d903ea 0x7d63a9875b0e7a 0x11042f9853908a1 0xe3c70f8dc883f7)) (q (w 0x1fe40a981d103ea 0x13e428d81fb0e9e 0x1ea41868d990242 0x1ecc1ec808d016a) (w 0x19643d884a9030a 0x24e3e080930f7a 0x24c05ac0050f69 0x20625e80810f86))) (q (q (w 0xb2427788bf0731 0xeec484409384f2 0x6162dc827914be 0xfdc1a38a470cf9) (w 0x242414c81c50886 0x24ac5af41d184f2 0xd1c52383670892 0x71407e844307ee)) (q (w 0xeac57c41c584f2 0x142428c81750b2e 0x7b43d482a503de 0x42c1b380d51256) (w 0x1ecc25a84db0f72 0x74400780f507da 0x127c3368279030a 0x71404985b90f76)))) (q (q (q (w 0x6165858af88217 0x3ec1b3892b054a 0x71408589090016 0xbb42eb400b84f2) (w 0x26f2085c9090ca6 0x1ac43d481c58eae 0x16c0c280a301aa 0x75c10a824100b2)) (q (w 0x2b8c0cf81c903aa 0x5d4005810b0892 0x1ee422e87b30f56 0x1edc3d887c314ce) (w 0x24241528a4f0102 0x2dc420b40a384f2 0x1c54284851916ce 0xe541a582410e26))) (q (q (w 0x1ea43d889870722 0x1ecc29387ab0217 0x2fcc3dc88dd09ba 0xbd419e892b042a) (w 0x1edc33689090146 0x42a051c7c30102 0xbd419e892b042a 0x6fc1bc8c628217)) (q (w 0x16742eb418581fa 0x1ecc08582a515f2 0x2c13c865309ba 0x1eac5f987b90f86) (w 0x3f4327893d0592 0x12d404087b70146 0x42e04087b7093e 0xbe428485190d0d)))))) (q (q (q (q (q (w 0x1ee44c383910612 0x14ac14c834714ce 0x30a41e882e7009e 0x193c13c87b117ee) (w 0x1ea4004800d093e 0x195c34641d1931e 0x179c17c867f13ae 0xd1c22483910f46)) (q (w 0x14ac43842378a12 0x1eac26c869f06ea 0x24ac11b8a57009e 0x261c2848519030a) (w 0x137426d87b30f72 0x42c4c787a903a2 0x2c3de80a301fa 0x193c13c87b10f86))) (q (q (w 0x2e04087b7093e 0x1eb2051ca730f2d 0x144c28e850b000a 0x10e43dc410b868e) (w 0x1ea404084b70f6e 0x1ec4186830705f6 0x397c04041d18d06 0x54c08f80b30492)) (q (w 0x2cbc2b3871d1a72 0x36641c7842d18fa 0x17cc27a81d10722 0x218c51985f50fbe) (w 0x1a0c1b487b1068e 0x74608587b50cb2 0x24c4fc89190f55 0x1edc4c78a9d0442)))) (q (q (q (w 0xc2c04087a91aca 0x10fc17a830d05f6 0x218c519831d0896 0x196434187b10ca6) (w 0x42c3da81d10f7a 0x1eaa049c369068e 0xdf43e1410b822e 0x4c01d40938126)) (q (w 0x1ea201dc40b080a 0x3c416241178a2a 0xd543f189d883a3 0x20e40678842846f) (w 0x201c0028808819f 0x97612e875c8493 0xa26003808f1011 0x1fe43c18a9d166d))) (q (q (w 0x145c283874f082e 0xa9a17cc65902b2 0x98c3d542a7939e 0x6460c887aa84c7) (w 0xc2641385150f99 0x1d9c51e8bd114b5 0xe662918cfa8617 0xeee29c844119e1)) (q (w 0x1eaa1f5c5d30f55 0x5f449943ed8baa 0x198c323895487ef 0xd2c12087148827) (w 0x1a7c6be8391072a 0x10fe2258d64882b 0x24e405dc01b0175 0x2f62228c87d0887))))) (q (q (q (q (w 0x3c52d8075004a 0x1b14078896f12f6 0xb2c5078981057a 0x12c61be864904f2) (w 0x6dc114879b012d 0x289c03a8a5b010e 0x3c4362800f0586 0x9e445382bd01ee)) (q (w 0x72204bc37d0c92 0x1a4c0a681e7010a 0x1e9a26bc37d0aba 0x1ed406e80870452) (w 0x1ec26b87b7000a 0xb14397855f083e 0x1efc1be864904f2 0x1b414b803289af))) (q (q (w 0x107c278812f0792 0x244543807510be 0x1b1400780050f6a 0x3ec07b80f10f6e) (w 0x1efc04b82c909ae 0x5643d289870962 0xce0a8856302ae 0x1ed44fd849114a9)) (q (w 0x1b401380050f66 0xdfc25881370f7e 0x3ec3db80e50aa2 0x3dc00780d90222) (w 0x139c602402781e2 0x101c1d58a5480db 0x24944fd83d90922 0x22fc3d5806d0f66)))) (q (q (q (w 0x3c407b800f01ca 0x9da036c0fb0f6e 0x143df82cb102a 0x364013806d0f6a) (w 0xdf43de864904f2 0x3dc00780fb0f6e 0x14c118402781e2 0x143df82cb182e)) (q (w 0x14e1be864904f2 0x2f8a036c2cb0d75 0x25e13c83630fca 0x8c61c6847b0af5) (w 0x189424c8ad10731 0x139c3d989fb10d2 0x14c3da82310f72 0x9c3d481530f4a))) (q (q (w 0x54407280fb0f6e 0x37dc3e087bd0d06 0xb12013c0330f72 0xdf40138a571bfe) (w 0x19240a882790aa2 0x3844013c0330f72 0x4d453f8b148067 0x143d287b500ea)) (q (w 0x3c36287b902b2 0xe407887bf0f6e 0x9c2de827906fa 0x14e088803301f6) (w 0x14c118c9870f71 0x384411840538066 0x2a040074277804e 0x5643d2807910c2))))))) (q (q (q (q (q (q (w 0x54408887b90d8a 0xe41b3897714b6 0x9e413b803306fa 0x24f2013c02700a6) (w 0xe0c04040338c86 0x193c029c7b7004e 0x20604087b684ef 0x1d44bf8137024d)) (q (w 0x1160228098824f 0x82c522892503ad 0x220c3d5817511ce 0x134447d800f09c2) (w 0x25dc16182e709fe 0x8b40cf844906e6 0x152c4f8874b0dda 0x9e413b805301f6))) (q (q (w 0x5643dc405382a2 0x3c1308a44826f 0x1124161807904f2 0x193c07d89f10dda) (w 0x14c09b87a502a2 0x14e01383830102 0x254512820312d5 0x1b144bb896d00f2)) (q (w 0xb04116844901b2 0x1efc32189810066 0x14c088815104f2 0xaf204ac1370f4a) (w 0x11244bb802517b2 0x25ec15082a300ea 0x1efc362800f0c86 0x3dc078811104f2)))) (q (q (q (w 0x54409b87a5012a 0x1d43fb402580a6 0x49a04acbdd010e 0x2544bb8bdd01b2) (w 0x294a04ac151004a 0x5d43d582bd048e 0x25ec4b788150892 0x3dc07886c5001e)) (q (w 0x9e43df87a50c86 0x25604a80530222 0x1eac0ba824703a9 0x67c4bb81bb12d6) (w 0xcc160822d0d8a 0x9e43df87a50c86 0x14e04a80530222 0x10c43a807b0131))) (q (q (w 0x21443f84490d82 0x1ec20f4043891e 0x18bc0e48545170a 0xaec14183290c5a) (w 0x10c24786ed142e 0xb0c46a800e8133 0x2641bc844912ee 0x9404a80530086)) (q (w 0x28ac4bd402582a2 0xe0c13c80810386 0x942248231004e 0xcc4e18a2a8087) (w 0x8c402187bf0c86 0x1efa019c02501ee 0x1bb44c0864f0102 0x9c1c180f70066))))) (q (q (q (q (w 0x10e45287b28067 0x5d40ca84e10f76 0x220c0e480bf0e6e 0x24ac1c5806106c6) (w 0x1ed422480930f82 0x70c3a5822d0dda 0x20432780fb0a96 0x8c4013838304f2)) (q (w 0x276a029c033004a 0x16f407d88ad0ba6 0x8b42e981c8812b 0x16f432182790582) (w 0x166c4d380968133 0x190c2de82791212 0x1dc011814a824f 0x1840a18139027e))) (q (q (w 0x108c04b87e50892 0x3c1b185d3024e 0x1e9404a809901e2 0xe0c13c87a902a6) (w 0x16f4019823102a2 0x9402987bf0c86 0x176c2148adc8047 0xce2a58242804b)) (q (w 0x8c16587bf0102 0x1e941188383004e 0x19c2029c7a902a6 0x1b1400789771502) (w 0x152c0a68049045e 0x9e463189f10222 0x1b14097406181f6 0x1a4c024833900f2)))) (q (q (q (w 0x9e46318111029a 0x144c3da407781f6 0xe040c2800e812b 0x107c03d809501ba) (w 0x1e9403b85550ab6 0x24c03081370f72 0x2044f8815104f2 0x9c01182cb0f7e)) (q (w 0x17ba03bc0530706 0x13cc0f6804f0682 0x6141158107027a 0x2a4403d800f025a) (w 0x193c13c855b083e 0x297419e89f101f6 0x2661308212812f 0xcf41fc829b0bce))) (q (q (w 0x25c349807903ce 0x2040a881370f4a 0x1dc3e0800b00a6 0xb2c3df8383004e) (w 0x179c256400b8046 0x1f0400580610892 0xe0c3df808100ee 0x8c165802702a2)) (q (w 0x1e436b400b80a6 0x9e1e983ba8047 0x14e5808507168d 0x30aa030c82d05d1) (w 0x192449440778ab6 0x20609b87a480f3 0x134a04bc0db10bd 0xdbc5f740dd8c8e)))))) (q (q (q (q (q (w 0x49e017861881e3 0x2da096c5f50539 0x86c10b40b78172 0x4d606d81348173) (w 0x20ba09bc6450b69 0x196409041398a26 0x4f60b089c68243 0x21aa09fc3df03f5)) (q (w 0x95c3d54143843e 0x54e12d87aa8297 0x1eaa0c6c18d0f55 0x172c3d541fb849a) (w 0x85e2e787aa8407 0x1eaa10fc2cd0f55 0x9943d5422b85a2 0x93612787aa8487))) (q (q (w 0x1eaa037c06f0f55 0x1943d5406b80d6 0x63e0c787aa80cb 0x1eaa127c2c90f55) (w 0x6f43d541b7836e 0x6ee0dd87aa837b 0x7220e3c1cb038d 0x72c0cd41c98396)) (q (w 0x6760e5819c8337 0x1c212bc1cb05b5 0x72c16e40718396 0x9960e582d884b7) (w 0x18f20e5c1cb05ad 0x2bc4348861f0a22 0x9de1a783b11176 0xa0e1888a711b31)))) (q (q (q (w 0xaf214bc5f50f41 0x10214dc6491462 0x1646d8429d96ce 0x28e1d880a2858b) (w 0xaec1cf81b70645 0xb2610f80fb06d2 0xb36131821f074d 0xa3c0e686290d85)) (q (w 0x30e54e80c2839b 0x18cc2db81c710dd 0xe820e3ca010bfa 0xb144a242d18456) (w 0xc0c442c5931a 0x1acc35780ed0de6 0xa4c1af82f70606 0x256c15a81af0522))) (q (q (w 0x15da0d7c26b0566 0x263c153429189c6 0xb5e17987c0854f 0xb660dd80fd0575) (w 0x2f7a16dc3c70975 0xb4c48042dd9792 0xbce1e589ae85cf 0x75c0ff805d1551)) (q (w 0x5f44d98d5f0dea 0x12c0a643298352 0xd9e6c987608683 0xdbe46781cb07d5) (w 0xa1c4a18d370309 0x12cc25a83cd086a 0xdce2e3849f0012 0x7b216ec49f05b9))))) (q (q (q (q (w 0x23c413f82bb036e 0x9043be437f8f3a 0x24d21c5c1ef02ee 0xd3c18e41918322) (w 0x7c00e88c8871b 0xe6617f899a803f 0x1e22142c2ab0509 0x1945c542ab8c92)) (q (w 0xf1e1a886888777 0x22345248de30bf5 0x19642c089d70d1a 0x17740c185948793) (w 0xf0e22983c287a7 0x25140eb80571551 0xbf43fe80c103fa 0x5f469a87f1061e))) (q (q (w 0x15e13589df1366 0xb420fec64706c9 0x1340e442fd86e2 0x2de412f82ab08ae) (w 0xdac1d080f104c6 0x212c470833081e3 0x28542e08e5e8557 0x211c42287e71b3e)) (q (w 0x10cc0f78897060a 0x211c6ab880b0e36 0x29b450085f1068e 0x198c19885530d2e) (w 0xf7e475841e86cb 0xaac198855906ca 0x3c2155c84b1036 0x163c5f340f1843e)))) (q (q (q (w 0xd962c082e91696 0x104a1fcc2a915b1 0x14ac6c644298bfa 0x286457c44338e4a) (w 0x10ce1ec843288a7 0xa6a23dcadb10a9 0x1f6a14dc605036e 0x123e17a83370e76)) (q (w 0x1ce41158ae7053d 0x13460d489728963 0xeac20f89630875 0x1c04788068877) (w 0x220462f408f902e 0x1a7422d86470a92 0x152424f84db0282 0x116e0b88d0c8283))) (q (q (w 0x152461386130d2d 0x1a6c334841e89a7 0x135e3238549181a 0x17c4072886d1a15) (w 0x1c9426882b907a2 0x1eca272c5490352 0x342a0e9c7bd03a6 0x19140e385b7009a)) (q (w 0x280431985fd10da 0x17a430e41c78a92 0x99414c44ef890a 0x12cc2b783a7074a) (w 0x121430e84350972 0x18d4335841f16f2 0x1bfc57a80ff12ca 0x1ed2292c86f0bfa))))))))) (q (q (q (q (q (q (q (q (w 0x154e3e08527877a 0x220a2b7c4db0fe9 0x63c1514575831a 0x6e41e8808c8aef) (w 0x6ec07e874a8af7 0xcec2ba40fd849e 0x163c030433b849e 0x6bc2c083b1019a)) (q (w 0x1864ad826b1742 0xee06284af0075 0x133a0d7c34712b5 0x1a7431a8c3f1766) (w 0x1e122bac6470d36 0x107a0c4c1890dee 0x1cbc20f457d9832 0x1e42be446188c2))) (q (q (w 0xf7a2bec8af06fa 0x13cc3db855901ba 0xf7e47980050ca6 0x1eba2cac24f1421) (w 0x80c3dd45978016 0x19845cd86d88b37 0x145c28383490d2a 0x9ac5d08c730632)) (q (w 0x16764a784eb0036 0xe541c885cd0315 0x16d620b874f0f06 0x1ed22dbcb2f13c5) (w 0x36ac1f243df87be 0xe441a4818b0d2a 0xd2627583070632 0x5721efc3df0f71)))) (q (q (q (w 0x1f043d48b251172 0xf7c35e87af181e 0x23f20aec9410c8e 0x181420f81ed05e2) (w 0x14ec2ac88e9178e 0xbd43e082f1878a 0x2d2c1458a4c87cb 0x80c21d8bb10f76)) (q (w 0x106c2f4807d0cae 0x1ea460684d70d36 0x191c2a483070126 0x29d2145c6a10a42) (w 0xa2c3de41898312 0x135a145c3df02ba 0xd240a88d0d035e 0x1ebc48580c50f7a))) (q (q (w 0xc1c00282e50516 0x1edc0ae83df0a92 0x30341b0415d800a 0xb9647087c08517) (w 0x22420f434982ba 0x17a403e821286c3 0x1a6c0c68669083e 0x191c2a48c0d146e)) (q (w 0x5742ca87ae80fb 0xad40558d108427 0xd6c36a827105d6 0x23d42c7866f1cfa) (w 0xe3c1d8858105d2 0x1f410183470f76 0x54c0f780050672 0xba203ec15f077a))))) (q (q (q (q (w 0x1f410187bb0ce6 0x84c0ae83df0f7a 0x12942a2407d8692 0x153420f40ab8cd2) (w 0x2ae23f80ab02a7 0x1eca0aec54902ca 0x1f600287b700fa 0x84e32385490fa5)) (q (w 0x18a03ec07d0f69 0x1ec2031c3470e46 0x29e43e0407d80fa 0x1ebc0fe80f085d7) (w 0x15d21a4c6470f82 0xc8a1efc3710aba 0x1ea41b580f10536 0x3c61c188ab0f5e))) (q (q (w 0x1f432984f307bd 0xc8e53487c08537 0x191c1a4852101e1 0x106e0fe82f08693) (w 0x54a1a4c34900f9 0x1ea40b8845b09a6 0x106c2a487c1133e 0x54e03e829b0692)) (q (w 0x1f4131832d05f9 0xa6c2a4877902a6 0x1ed43c887b500fa 0x2974240841e80fb) (w 0x54e32386630ab2 0x1f214dc68307f1 0x11bc3d4407d87da 0xe64188842485fb)))) (q (q (q (w 0x208a1a4c90b1192 0x21bc03e43f98852 0x106e13d829e80fb 0x104e2fe84130f81) (w 0x34422888a10d91 0x32ac34d44258036 0x1c941a380e507a2 0x10a63238d571446)) (q (w 0x380a21dc22f0391 0x4da237c28f095e 0x3ec31b88a30c76 0x286c152413796ee) (w 0xce4542448181b2 0x6542f6897c8673 0x125c31544d3867a 0x1fc43fe449784e6))) (q (q (w 0x12421d453b84d6 0x7e60fc81d88877 0x1f02158c2b11b9d 0xd1c2a2c7b714d6) (w 0xa6c40145958d8e 0x1f2214dc6c70f6e 0x1a0c4018b091222 0x144c2ca45c18c8e)) (q (w 0x29ac42b45958f72 0x29ac17588228b97 0xd1c36387b70b9b 0x9cc05282b68b9f) (w 0x19d428e8bb68ba7 0x175e1e287c08bab 0x17b62ca85e7868e 0x142f686bd1011)))))) (q (q (q (q (q (w 0x26a41ca45ed8b2a 0x300c46189248bdf 0xbec59f821d03b2 0x17b403e86830bde) (w 0x1a6c334841f090a 0xd1c60685490c8e 0xba43d945fb8b2a 0x184e23f8a388c0b)) (q (w 0x11fc24287d10bdd 0x141a385510516 0x202432483830b2a 0xa2e00285ed0bf6) (w 0x17b63d8845b0f51 0x107c3d8845b0aa5 0x1524606869b0cd2 0xd1c22dc3c50c8e))) (q (q (w 0x165414580050f6e 0x25a43f687d48517 0x300c12b829f032a 0x184a0cac4850ca6) (w 0xc1c186819514b2 0xe0c15485ef05ea 0x19a420f87c1090a 0x1a6c2f885fd0c6e)) (q (w 0xf142a48a370d3a 0x1edc03e8c0d0c8e 0x14842f64195868e 0x303434d8669083e) (w 0x143db85490c8e 0x1edc1e287c10bdb 0x1654002828b032a 0x152451b4195868e)))) (q (q (q (w 0x6540f787b70c8e 0x6561a38595000a 0x1514145c3070b2d 0x140ca8393071e) (w 0xf142c285cc878b 0xf440728cac878b 0x134455e82b90be2 0x2b342cac6470352)) (q (w 0x2bd43de45ef94da 0x6541e2807d0b2a 0xbd45e343c58aba 0x20422cac195071e) (w 0x1f2c2ca85fb86fa 0xd7414d4595878a 0xf142ca829b8d06 0xe4c145838e8b2b))) (q (q (w 0x184e1be88028517 0x1654145868306ba 0x1ef2145c3c5032a 0x38c50085f109a2) (w 0x23cc2ae866300fa 0xa2e3dc828b032a 0x355c42b8a79103d 0x11ec1fc43c580fa)) (q (w 0x191c1e285fd1246 0x17c426843c58d06 0x22743e0881f01c6 0xf14209807d0d06) (w 0xa2c3db40e38aba 0xa6c2e6428b800a 0x1407187b68537 0xf1613583e081c7))))) (q (q (q (q (w 0xe3c17a82f10bf5 0xbc614581950bae 0x1eda1fcc00b0725 0x28d2178c00505e2) (w 0xe3c0a8800b0156 0x35ec2a4866d0726 0x2ae0ca828b05e2 0x35ec05583f90491)) (q (w 0xe3a055c19505e2 0x926145819507ca 0xbc62a48d0d09ad 0x8340e383c3083d) (w 0x239c0cd81e709de 0x19ac12b8363053e 0x1bfc2dc8a010c6e 0xbc43de85490bfa))) (q (q (w 0x194c27282491af6 0xe4c0a882a90706 0xa2c055838f05ea 0x2ae3c8819500fa) (w 0x2ac002845b0f6d 0x2ac30981c78516 0x71e0e3868306ba 0x1edc2a485ed0bdd)) (q (w 0x1ec2106c07d000a 0x71c10683710156 0x2ae0ca828b0156 0x1b1c3e0820f1011) (w 0x202c44b8b7a832b 0x8360028544838f 0x16140e38ad70f81 0x36240a98804838f)))) (q (q (q (w 0x203c40688110f92 0x54c1be820c82a7 0xaac172807d0a2a 0x16141c181c700fa) (w 0x54c2c2829a82a7 0x23ca0a9c0050f6e 0x157421441c7912e 0x172c0d78ccc841b)) (q (w 0x1f4002820d109a 0xaac3c881c705ca 0x6be03e81530706 0x6bc0a985cf01c5) (w 0x6be2dc81538b0a 0x20a20e3c41302a5 0x65441e8cd50b7e 0x1f40d781c70f82))) (q (q (w 0x256a0cac00502a6 0x259c4d98ccd070a 0x71c3e085b90fd6 0x65400281530156) (w 0x2b6c34e407d80fa 0x38c3db8347194e 0x54c2fe868300fa 0x1ee42898195000a)) (q (w 0x1edc3e0821300fb 0x5743db40ab800a 0x2aa03ec07d000a 0x1f63da807d077a) (w 0x11a2055c17d0399 0xac42a7874f0a62 0xbec1a6818b0e1e 0x91c0d88de90a2e))))))) (q (q (q (q (q (q (w 0x305a071c1590752 0x19fa0a9c5fd06e2 0x2fc21a890b05ea 0x13aa0aec4b50966) (w 0x3e461c418b88a2 0x62e0c5894e832b 0x1f4a0d7c74108e1 0x41400741c78c8e)) (q (w 0x1ec032806b0252 0x3a082c24318b2 0x22407c80f31752 0x41420f846108fa) (w 0x62c0488243068e 0x5440ab82310102 0x1f044a7859d017e 0x12a43d787b30f7a))) (q (q (w 0x16d2079c07d038e 0x16043688ad30a0e 0x1f0428b82030f76 0x1ec1dd4105838e) (w 0x4a61c0841f001e 0x2a1c23183f3001d 0x4a4301847d0112 0x20435c80910486)) (q (w 0x1ef408281510462 0x1ee403e80f30f5e 0x13426c40f38f62 0x58409441059b2e) (w 0x1ac03a80a08253 0xd1c0cf82268143 0x1364072887d1316 0x127c323860907e2)))) (q (q (q (w 0xfb4079418b80fa 0x53c006810e81e7 0x36025839d07f6 0x1ee43af897905d5) (w 0x71c3e040f381e6 0x3ce43780f2821f 0x53e614840d099d 0x3c206dc0db0f89)) (q (w 0x3c615487b10a36 0x7360f08b2f1b81 0x226c2c0820310a1 0xf441be81c710ae) (w 0x1f424f80fb09fe 0x163444d87bc841b 0x196c6e0801b0312 0xc6459f8da50732))) (q (q (w 0xc1c1ca83910432 0x5441be82a90d06 0x5341e8864701e2 0x1f424f84ff0096) (w 0x1ee410680fb06fa 0x3cc03e889101e6 0x242449e40f190de 0x3c06f85768313)) (q (w 0x93c07e818901ea 0x1f407980f104f2 0x4cc0a040f18c8e 0xbc2b0856f10de) (w 0x3c603e864701e2 0x1eec2e981a90b5d 0x253c28d89b3084a 0x1f4254830709d6))))) (q (q (q (q (w 0x10c457c40f3878a 0x17a4666861d017e 0x1a5c2dc841f0f76 0x97c3de85fd0316) (w 0x3cc3d88b490852 0x3c4323807d0f5e 0x5841a040f3821e 0x1ea43d280fb09fe)) (q (w 0x1ec4183851b0362 0x3c4087849f0126 0x4da07ac07d01e6 0x3cc12d80f506fa) (w 0x13fa078c65301e2 0x1d7c00640f592be 0x191c5a481e909fe 0x2bd42ba82ad0cd2))) (q (q (w 0x3c41b5869d0c06 0x3c6079807d093e 0x137461484a70c15 0x127c32380f301e2) (w 0x2e42078c7b900fa 0x141c4fb853f0756 0x1f434184bd0ad6 0x2a1c1c040f38a2e)) (q (w 0x3e46f5413382c2 0x5841858133001e 0x191c232846d0f4a 0x316209bc9f1093e) (w 0x65426c841f008e 0x28f4099800f01f2 0x4dc07981510102 0x146c3d489f10122)))) (q (q (q (w 0x1f424f86470f62 0x25e2023c10f01e2 0x1ecc08780470ebe 0x191c26e814e808f) (w 0x1f40788047093e 0x71c40840478f72 0x3c42f3887c81e3 0x1f4023856101ca)) (q (w 0x1ec46e3894e81e3 0x1f402384db093e 0x3cc292814081e7 0x3c43d7887d068e) (w 0x39401786470ca6 0x3c603e80470ac2 0x220407889090969 0x1f402384db093e))) (q (q (w 0x1574023807d0386 0x3c60d18838808f 0xe441c980b91af9 0x125a079c7311b92) (w 0x11c3e1410f8b4e 0x104431180c28267 0xecc1d88393047e 0xf9c6e482f706be)) (q (w 0xec0798731112a 0x30e2888505082e 0x344449c810f0365 0x78c32f8ce7124e) (w 0x242c0fb831b18fe 0x30a079c26b1192 0x2d9c29a84bd0aca 0x14445b687490dee)))))) (q (q (q (q (q (w 0xec28980f28187 0x15942888505082e 0x98c0b182c90f5e 0x1c0c39580c30f62) (w 0x14d45b68b670daa 0x4cc2888111097a 0x1d3c2818b468187 0x1041ee835881e7)) (q (w 0x7c414786230c4e 0x1cc41ca8c87095e 0x1e4c20b80f30606 0x14142b584670e9e) (w 0x162c48540f38a22 0xec43b9410f9192 0x1dd42ec87bb068e 0x1f0419b8c111196))) (q (q (w 0x4e407987b10f4a 0x30c2b5846d08ce 0x29420840c38266 0xd8404f41378d56) (w 0x30e06187b4813f 0x27e0b08c59013d 0x1ed408b80c30f65 0x4e623e841e8187)) (q (w 0x27e1218c59013e 0x18439386bf1215 0xd3c01e869112b6 0x9ac62a895d1296) (w 0xf444e5403d95e2 0x1940358409001e 0xf43d7809f00aa 0x12f40a885690ace)))) (q (q (q (w 0x144c3e08a5d0102 0x158c32984f30ac6 0xc6a01ec0c30266 0xec48588c903ee) (w 0x1c9c34840618e5a 0x3ec22b414186aa 0xda41cf814b03f6 0x54445587af0c9e)) (q (w 0x331c20f414b8f62 0x2fc21e812b0212 0x504030810f19a2 0x1f0419b814b01d6) (w 0x5442b485670a26 0x4cc01e87b10222 0x43a01ec7b30186 0x159c28980eb0282))) (q (q (w 0xf601e87b480c3 0x1a42095c1b7145d 0x1ec20a0c68b063e 0x22ac3d782fd137e) (w 0x30c01e8151130e 0x52c08e87a88297 0xf63da80c3007a 0x107a061c03b1d0d)) (q (w 0x5142ad81230e52 0xcfc1bc80870d26 0x29740b080fb0656 0x21fc2ad87fe823b) (w 0x58407d847d0112 0x72402884fe8247 0xafc160852b06f2 0x193c31a863711ee))))) (q (q (q (q (w 0x159c20a8cd080a3 0x30c668414b8a6a 0x144428285f313ae 0x188c2378dd88187) (w 0x1a443458141070e 0x3cc57885690186 0x3bc05840c38296 0x88431188a90e22)) (q (w 0x1041bb83e70db2 0x1d1c0808e870282 0x1b6c01d8793166a 0x33443a787210dca) (w 0x15a457885110a0a 0x2192058c14b01e6 0x1b8c35580ef0202 0xecc25580590d66))) (q (q (w 0x101420487130e1e 0x3a1c0a084470bee 0xe1c30083da81df 0x374c1eb862306a2) (w 0x12bc01d84050eee 0x2bc42b480b101de 0x1414288814b01e6 0xf5430f85ac8077)) (q (w 0x75a058cda70be6 0x1e5a077c0590356 0xec449d85930f1e 0x1ec2080c5050a26) (w 0x5063e087bb1356 0x5020a7c5130186 0x144c080814f0076 0xda4481403b8222)))) (q (q (q (w 0x53e3e087b10f4a 0x12f401e803b0265 0x204a01dc1170f66 0x73c07989170ad2) (w 0x52c4ae80c30d22 0x4cc30d834f1296 0x141401d803d097a 0x292c3f040c38a22)) (q (w 0xd4c5808d571272 0x9ac08780610cbe 0x144428285131d62 0x232c42940618c36) (w 0x216c4128cd5091e 0x1ad40d3856c81e7 0x141463f8cd102ee 0x1804375410f8a22))) (q (q (w 0x2e44205815b00b2 0x12bc37e810f08ce 0x40403080c512b6 0x30c07980619d62) (w 0xf402384bd0a26 0x222a061c1110076 0x186c1a78de71272 0x30e06187b281e7)) (q (w 0x9dc3eb85b90fa9 0x14141a7814b1aae 0x1f3c28a80610a2a 0xec02384bd01e2) (w 0x30c18480c3007a 0xf846cf8bb68077 0x1d041df8776807b 0x367c3c3817b165e)))))))) (q (q (q (q (q (q (q (w 0x370417f85df1b4a 0x145c32c81e104da 0x58404f40618a0e 0x30e1f587be813f) (w 0x35412181230251 0x40610d8d6481e3 0x2fa420f8587016d 0x38416e8c21186e)) (q (w 0x2de24f8475050e 0x18c431a810512a5 0xdf407d8c190d36 0x1c32070c6410b7a) (w 0x1b843df41058ab6 0x2dcc5fd80b6821f 0x19042de849f09be 0x3862ae80e08253))) (q (q (w 0x52e49688cd0839 0x12942aa80f50d25 0x26d40a540f582c2 0x52e27185490ae6) (w 0x2fcc53381250add 0x59423f8570824b 0x626332817b8a96 0x107a0c5c065001d)) (q (w 0x68e0b2854d08fe 0x26940cc8479083d 0x3720d3c54b0333 0x122c242841f0dfe) (w 0x160a06ecc451482 0x32d44d941b3849a 0x23cc3da41c78dea 0x78e1888984839f)))) (q (q (q (w 0x30b2106c1630591 0x151c4e9420f8c96 0x87c2dd42198a82 0xaec09583a08437) (w 0x87c07d83690257 0x4ae10f812a8443 0x3a078ca5d01e1 0x127c06a83ef180a)) (q (w 0x10ec631421f89ba 0x12e02584ff0c76 0x89e26d82190331 0x5320d3c4db034d) (w 0x31c53142318096 0x308a11fc26b0182 0x8c2124c157060a 0x2e40ec423181f6))) (q (q (w 0x16f41ef40b9834a 0x21443a88128849b 0x71c3e041298f7e 0xca2094c0c30252) (w 0x1f0c4d982ff025a 0x1c1437081290f76 0x4a606187bf0b8e 0x1eec0e3cd890f69)) (q (w 0x30c094825f8dc2 0x4a63df85c70e0a 0x1efc26f8afb0f5d 0x30c2e3825f0252) (w 0x1ee2094c7bf0e0a 0x17d4260425f8412 0x4a609487b084ef 0x1efc09484df0499))))) (q (q (q (q (w 0x332c6508a6e850f 0x156433181fd0e3e 0x19a400684d883fb 0x40c1b881e90c6a) (w 0x57c2ae8ae5049a 0x39432085bd0ebe 0x3613581a9056e 0x1704403877b1019)) (q (w 0x1b843e0800d01c2 0x30c14381fd0b8e 0x26ea006c7bf0252 0x15241488575072e) (w 0x1ec2070c5bd09c6 0x984360400d801a 0xb7207ac55501ea 0x16f41b7837301f6))) (q (q (w 0x1efc26f83830c82 0x371c14a4103801a 0x5f408187c1060e 0x342e387bb07d6) (w 0x363df84df093e 0x40e0868e5f0f51 0x1ecc3dd800d038d 0x16f42e383eb0f7a)) (q (w 0x363df85d10f7e 0x68a086c97110ad 0x245c52441298122 0x71e1298a8a8347) (w 0x24ba0d9c1b303d9 0x24fc14941e98176 0x11dc20f41fd851e 0x98647287ae849b)))) (q (q (q (w 0x1fea0c5c06b0315 0x1b82143c4e9185e 0x1edc29987bf1b1a 0x265c3d2428b801a) (w 0x2a5c13f825d014e 0x190c16783690ec6 0x14cc370828b0f5e 0x1efc3d8800d0f6e)) (q (w 0x30c3df87c30df6 0xa2e2e387be84ff 0x18a424d89df0d51 0x14cc48984c915ee) (w 0x343db891d07b2 0xa4e3df85bd0f7a 0x287c303819f13d1 0x51420c8109083e))) (q (q (w 0x21c43480e50d82 0x250c0f3837904aa 0x1eec14987a902c2 0x24743d785630516) (w 0x16f43de89210f4a 0x343db85330f7e 0x3468387b6810f 0x79e6c186a8828b)) (q (w 0x126c0f381ab17a5 0xf6448e85331226 0x26440a2800d0f6e 0x1ef41ec80870f82) (w 0x9fc06187bf0b7a 0x21e3e1800d0f6e 0x51600688690f6d 0x1edc2e38a1f0f75)))))) (q (q (q (q (q (w 0x1efc37081a9001a 0x249433d87a48357 0x59e1ec83ff02ce 0xb3c1b48615074e) (w 0x1edc3d881ab0f5e 0x1efc370863f001a 0x3a0d5c0c3010e 0x338c37d41e78946)) (q (w 0x343db82558f7e 0x23ac03c8a7a84ff 0x1efc13f87af0527 0x14b429884548537) (w 0x1a0c00687b7053f 0x31b402281c88557 0x514072845f04d2 0x12240b0807b170a))) (q (q (w 0x248428d87a50f52 0x306420f84210556 0x1efc2de837d00f2 0xa2c3dd827f0f5e) (w 0x6ac043829b0f82 0x1163bf810f0186 0x1efc2de810d10b1 0x21e43587ba80f3)) (q (w 0xffc2e38afd05ea 0x1ee43e087bf09d2 0x1efc11a8286821b 0x43c12a8078821f) (w 0x1e6336800d0f6e 0xc1c27485c7010d 0x1e43df82610f62 0x1143dc80c3021a)))) (q (q (q (w 0x43c1c181ca80f3 0x21e06187b90552 0xdf4086c155182d 0x171c3dd800d0f6e) (w 0x1ebc3df85bd0f7a 0x13a403c8901010e 0x1dfc3df80450f72 0xa2c27b400d8f6a)) (q (w 0x30c00687bf0dc2 0x2d9a006c7bf0e0a 0xdb412e4045811a 0x1e651f8325066a) (w 0x21e07d81eb09fd 0xee006803b0f69 0x21a2061c55b0329 0x2062087c3d915e6))) (q (q (w 0x23c41b41458512 0x5160a28840811f 0x28ca0aac4f91a71 0x6ae2608863087e) (w 0x275c36c85791465 0x4fc6d6808d120a 0x1f020e5c39907b2 0x5ea003c323000e)) (q (w 0x14bc3f7417b94ba 0x145c58080410bf2 0x17746cc40418cb2 0x36940d541eb8622) (w 0x2a7417181d8846b 0x271409542558cb2 0x97624e83c88257 0x8c2130c1710add))))) (q (q (q (q (w 0x2dc43a7427f8a96 0xa1e28c850916ce 0xa72144caab0f51 0x19ec2058445075e) (w 0x1ef214dc46d0cb2 0x7dc464429d90de 0x55c14341f79216 0xac61348ae28557)) (q (w 0x26f2053c0a7050d 0x256a15bc3050556 0x2a5460f42c9869e 0x345c4a342cf8606) (w 0x5443aa42dd8cb2 0x2aac3d48769050e 0xbd400680470f86 0x6b43dc87c11216))) (q (q (w 0x1f0c3d88007053a 0xb96135800d008e 0x3040638b1b047d 0x11c3e18aab0f52) (w 0x16043b8800d0f6e 0x9ac0d682e50b36 0x1f0c3d8829d0f82 0x6b600687b7008e)) (q (w 0x1f040d682210f5d 0x6b63d882630f6e 0x262c2d5846b113d 0x88607684070816) (w 0xc000801f002a 0x18ac12e86b0802b 0xd242c08771172e 0x1c2c38986d3002a)))) (q (q (q (w 0x34cc13588c90732 0x4c11040158cb2 0x2922009c003003e 0x18ac2d385a9008a) (w 0x9ac32c85d30152 0x3440008012803f 0x79438986cd003e 0xad2000c51b1a66)) (q (w 0x9ac1a98da50886 0x1c2c36980008027 0x146c25480150026 0x1f0c69983ff0076) (w 0x3414e87b7008e 0x28cc2f9835a8027 0x5c41d287b5068e 0x242c3d482f504c2))) (q (q (w 0x1f0c69983991876 0x386a00ac00d008e 0xf7430b808d0be6 0x1c5410487b50c02) (w 0x11c3e18d330e1e 0x17ac05d401f801a 0x8cc15a8939022a 0x7c1a982ff1b4a)) (q (w 0x1f0c00987b9002a 0x1ec413187b7008e 0x3414e826b035a 0x146c10687a88027) (w 0x563d787b104c6 0x11e420f860f0afd 0x366426d81270bb2 0xe8418987b5068a))))))) (q (q (q (q (q (w 0x1ee410d87a905fa 0x1f0c14e85a3002a 0x19b4131800d008e 0xda445582d90c9e) (w 0x6b400987b10f5e 0x195c4f640138f6e 0x1e6409b85810c56 0x344400180a5015e)) (q (w 0x1c2c38786d30dee 0x24e4111826b1742 0x11c3e1829d069e 0xe009800d0f6e) (w 0xc17b81e9151d 0xd3c49c82230492 0x4c3db80470f86 0x572001c4a9001a))) (q (q (w 0x89c26d89ad07ea 0x1ee200ac49f069e 0x3941ff80150006 0x1edc02387c30446) (w 0x20b2001c013001a 0x3341d8858f0592 0x80c3dd858105d2 0xd3c49c80030f6a)) (q (w 0x4c3db80470f86 0x21a001c00d053a 0x14ac29785350af6 0x1ea407887a51242) (w 0xffc32987b9056e 0x1f0400680470f86 0x136c05b40158952 0x7e5f981251182)))) (q (q (q (w 0x1f0414e85a3002a 0x32c07440158c9e 0x61c24a40458d96 0xba41d88bed0b1e) (w 0x1ed410187bb0b02 0x1f0400187af002a 0xe14e80130f6e 0x24bc49c82c90175)) (q (w 0xd3c1118717129e 0x159c5824015860e 0x369c2838b470db2 0x70c3dc40a58cb2) (w 0x2fb456884948153 0x1e3438085810762 0x29405487b50a16 0x2ec421680150f5e))) (q (q (w 0x4c00183c70cb2 0x1edc02387c3053a 0x60c2cd4003801a 0x80c56787ba8027) (w 0xc14e892f03fe 0x1ebc07d812a815f 0x1edc3e08013015e 0x1ec4131800303de)) (q (w 0x2be2c083d28027 0xc14e80130b36 0x1d4c30685b08027 0x189c5718da7033e) (w 0x7c414782690c46 0x146428480c1018e 0xc0c0ab8731123e 0x2eaa05bc1ef0892))))) (q (w 0x1ea407887a50102 0x168c00f87b9016e 0xb3c3d7864f0606 0x1f0c009829d0006) (w 0x4e3db800d008e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25395007216102844136880156641211485180421474713621),(1,387349703685406760),(2,8120885333),(3,15101075580),(5,100609676443681),(6,983093),(8,139102516093015),(9,9335011815301562409000),(10,4686035991959009943605),(11,11953868503918762827785),(12,16643711061),(15,76473634924661184183050293),(16,139104865656919),(17,62871558990289055327068295),(18,68726389776461),(19,64380760702750699572289609),(21,108313439338637),(22,972894629849505844),(23,123709488275657),(25,15101255825),(27,123709353959617),(28,1040435979809603719),(29,968390481539768373),(30,2535571094356827459098052686889001),(31,21103745993500808026670856378685685801),(32,7423676389489185297382120318402592),(33,900775456515850260),(34,9334435347401896534045),(35,17114521721),(37,4665503919204469264050269549879337),(39,9076694405056833142919),(40,621515420888817453818830643241),(41,21104030036372685446239567487525290016),(43,3726530563505608007709),(47,31133049948873632766033936),(48,314474552489396239790573527081),(49,77077322499184374258851895),(50,79723788034088),(51,110510717673609),(52,563017027187785773),(53,79723788017704),(54,9408960997608440389684),(55,110510650499112),(56,900795251014271017),(57,12483698833),(59,118761685901447),(60,139101174431889),(62,17114497145),(63,3099179116718851145732),(64,123154966519841),(65,4685968447310448222249),(67,74961665957369358910537911),(70,5167980614),(71,1013426472713093184),(72,140202431127709),(73,105015642398841),(74,14228103265),(75,8043753310768690602117),(76,8707709974639616860300),(78,7674638256168252833927),(79,981871040161447976),(80,62568405139633267327148072),(81,37782658488106155097006116),(82,314474552710815717119914000428),(83,122409495268720373158977565),(84,118211795673184),(85,250090185171618751255503347753),(87,563006585048571949),(88,572013784035090505),(89,38388006922706447633989661),(90,14228070487),(92,572013780679335944),(94,1121514519011074100),(97,1108003719927685255),(100,1004359347591594057),(102,55531041890309),(103,1144053407936053374),(105,86321663205428),(106,117110270566547),(107,117107988783156),(108,86321663090740),(109,1031442526463303813),(110,140202833805527),(111,117107988668468),(112,9408960997608574746817),(113,37782510923156366763040785),(117,69825297080375),(119,463910896545333255),(121,38385793097221177853755396),(122,569518614692899599637344862353),(126,968374534258720808),(127,140204511649982),(128,4095636594410358448172),(129,7822122104324419395625),(130,1031446924644491461),(133,1031427681042202664),(134,77077322891006340013678665),(135,9408695218151759618070),(139,10469777493),(142,9335020879133048807569),(143,35738288889877),(144,572025876515356719),(145,968387731620339857),(148,1148541614937514141),(150,572013784303329327),(152,8449568153646620778548),(153,14429438073),(154,8228207209916887302277),(156,119860794851473),(157,123709488177345),(158,9408623190248629870644),(159,572025879065714767),(160,86319985098816),(161,65289853135174709530763305),(162,1013427572224737344),(165,140204444491991),(167,824245051793604624),(169,140203236532417),(170,29017429782565180408381468),(175,17114521772),(179,58336611111921685927370793),(182,869298094524833937),(183,123709957578897),(189,139103322169501),(194,968374537145409671),(196,1139548709535277213),(197,80274080735272),(198,95118829191208),(199,90718635196456),(200,8449437548705657290792),(201,95118829854772),(202,9076798001593970188423),(203,125905155432500),(204,1139534415682797783),(205,1026915284114505769),(206,1026911433608568873),(209,314474552673908725871066841134),(211,139103322169557),(213,314474552673773600288448823340),(215,122407428963142300114427974),(216,436884902009708561),(217,56221397012697277078241320),(218,30829600855720029130375172),(219,100617059360808),(220,4575197900431155626012),(221,100616522227752),(222,127005875298344),(225,123709488275639),(226,122106193690957169941643293),(227,9408708775684785545364),(228,1035923583015108649),(229,38388006922701498959175700),(230,37782621617138756137476149),(231,16913170529),(232,9076653868811560468627),(233,8486403054310846292009),(238,9076766462650938220722),(241,562979093499682836),(243,972894627433595012),(245,572025878931218477),(250,2028478672056640181063602672287760),(251,30240126902292),(252,26391030841349),(253,106114751782952),(254,1955580077085764591622),(256,21103969156959247079961815770043105324),(257,1876008),(258,140202833805520),(259,25389656068923176257732614),(260,123709488275649),(263,1040453574143393927),(264,37781809897317778159878148),(265,140204712927447),(267,15369576488),(268,1031448024693006549),(271,968391031363395741),(275,1139536614907371733),(277,106115287646248),(278,9076626847213594787892),(280,569519521387264314459261501481),(281,571990141984759834),(282,2576175535503553315548024495505444),(283,14905541237433698803765),(286,819272),(289,11879456808),(290,314474553005990649944881946668),(293,572017632728301606),(294,981899631423725713),(295,101717106917416),(296,56630687965263),(297,106114751635604),(298,572025875307241480),(299,1116998273120780329),(300,51682885427219),(301,1116998273119723561),(303,118211795755104),(304,1013428127954116765),(305,12953460776),(306,1116994424627699753),(314,15101313040),(315,314470321470298439982804025388),(316,12282388532),(317,12550823988),(318,12013690932),(319,569520428081629025431142531113),(321,4686035973815725793288),(322,2089303612808252278287980057387012),(323,14942434710188626018333),(324,16980123676),(325,1876088),(326,140204712902708),(328,1121520017173307552),(329,140204713124023),(331,572024229798363183),(332,103916265185332),(333,67299590963000855251070652037076230152),(334,835624),(335,311992023466450110261653766217),(336,846777896961998900),(337,828760198978109492),(338,846774597487591476),(339,7859182271294428389428),(341,14942434710188626288669),(342,1148555358832697527),(343,123708011642932),(344,968378385771577395),(347,38386973769913286433013789),(349,855785096552431766),(353,828757449729155124),(354,2048704128861739008102404838277124),(355,869295341517209652),(357,136901614297140),(358,869299193969377320),(360,7121298999746991915048),(361,136902151184436),(362,980468157966578024442530897949),(363,68177841807444),(365,1031443076219510932),(366,172884213794306091612895526862884163665964),(368,2576173048440578835925082298351638),(369,69827377356839),(371,1148554808674230324),(374,9335083923479846879284),(375,1139537164662710374),(377,8449581681490282053765),(380,4686035998007196393489),(382,16912711765),(389,77076695566629534834950196),(395,3800470684180291043351),(396,562985691106353184),(398,4686036000755103023164),(400,1148524020200898612),(403,103916399468596),(406,106115557072948),(407,1126006022265348148),(408,1139533865389334624),(409,1892424),(412,8449410521610939695156),(413,1139511322648936488),(414,139100905775156),(417,77078282130749906077515828),(429,4612068867280560570412),(433,846777896961876020),(434,307040263309277058466369314884),(435,4381532826992848619902537696616486),(438,12953575596),(442,292758717542432797),(447,9408668240540165390376),(448,7933059331675972051077),(452,16980123821),(453,55617339886179601522991145),(454,4686036000755103006775),(461,123709488226505),(465,139101174431904),(468,562985690569449504),(470,391853303446970375),(476,1139514068072964164),(480,74961665921339463051092116),(481,129756265242800),(482,562980193548214313),(483,572025879065534511),(484,314474552710833739215743172652),(496,562979093835259945),(500,9076770979996205965513),(501,2039848),(502,1646632),(507,4612172462716843630633),(510,274745968568901670),(512,328798509677707281),(519,1139527816062410804),(523,224306412503116),(525,846779546632224820),(529,16980295892),(531,1139536612959887380),(533,1139516820878729288),(535,1837537373954097228),(537,9408303396187145691177),(540,1013428127953821748),(544,69827377635407),(546,69827377619015),(548,12819292332),(550,7047228249940882546761),(551,16980123822),(553,8449590688689537269908),(554,311992023466418580665611681865),(556,1139536058171293783),(558,118211795820727),(568,97926681115946059326627910),(569,4989950662970815093378419910172745),(576,6936777500419930759220),(579,53332622811168),(585,9334881264242776244252),(592,117112150016204),(598,139104059891764),(600,1139516819603095592),(603,38388006958739093681815596),(607,69827377741871),(608,2361467000100808409132),(609,1121520016703365172),(610,463926290647719977),(611,67625804152854),(613,3800470679781909323849),(617,76473007492139706985095220),(618,968389382498730167),(629,562985691240636452),(630,1139523418821107852),(631,1071980420131061933),(636,6107619398),(637,106115287662644),(638,20272978535754455203817894705942085676),(639,999917328870719671),(640,1148524020469547165),(646,314474552452529779289507725340),(658,631424381959769236288298270902),(659,14228357245),(660,3542202753600629358668),(669,2029380561430705840134),(670,1148519072331612183),(673,3800452665382795730999),(681,16913170588),(687,9408771827179080302737),(695,123709488275616),(700,56629546967087),(702,140204712583325),(706,15033409621),(712,562985690300915729),(715,35737752207393),(717,819240),(719,9335178527110239469725),(720,17114833079),(727,1876070),(729,463909248888594464),(731,309515236287600690278607208492),(733,1013416031379972253),(737,1139466234619043860),(738,17114833069),(746,309521885748574968614087933996),(751,1639378987799453737),(767,127008023109777),(770,900779306015039573),(776,835684),(781,571987392802971689),(796,1013431966311391261),(808,1035942826683719814),(834,968380035039117478),(846,140203706269886),(847,571992889958408224),(849,213856219611140),(850,83019436843078),(851,216055242866692),(852,243207025469734916),(853,218254266122244),(854,85770296074293),(855,213858904293420),(856,222652312633348),(857,3318039),(859,47832917008403),(864,8191178622027387027601),(867,8322211925),(871,8191327264457543008388),(872,463926291318824992),(875,7674750846158937096327),(876,3320765255823988736044),(877,3350807),(878,2211037692068312677798556670951430),(879,1892452),(880,2039910),(886,9076653869361651695668),(888,117107988004892),(892,12953329760),(894,436889300593090577),(895,140203236532443),(898,2039880),(899,14905261975772418277405),(900,8302003219252859297939),(901,216057927548972),(905,222105241501740),(906,224854020571180),(909,140202632208556),(922,1646692),(924,139101174472756),(927,855785096552431751),(930,1876040),(933,7932928714642998607924),(935,222657145061452),(939,1819489987679600669),(940,139103590424753),(944,549710667369639997507639894057),(945,12953518237),(946,17114456236),(948,1819487788119474205),(950,6936818032816577216652),(951,4685936901221664596009),(954,869299194304897169),(971,454900949786730537),(975,32946549349750620708782124),(977,35738289020960),(982,38388006891177951707627582),(994,1031442526463230085),(995,238715522013962260),(1004,4685909879623900274705),(1006,959382179283927126),(1007,563017027993190445),(1010,1135012671898640540),(1012,14363033721),(1015,314474552969038610054706028588),(1017,292768063391244305),(1018,123709555400864),(1024,55617339782617703767531593),(1048,572025878931587117),(1055,572025878663061551),(1070,463922444504809545),(1073,69827377741886),(1075,69825297276990),(1076,463922444504735766),(1077,7969952762092520382505),(1079,1892392),(1081,436896997912944672),(1084,138003206545556),(1089,846777897297674292),(1090,968391031362986036),(1091,77077544414123640489361580),(1095,119305065463880),(1097,1116981226327769152),(1100,15053007084392475664460),(1109,101709120978984),(1113,101709120962600),(1114,21103746030642636462387523621575049257),(1115,123708011126856),(1118,106115154313268),(1121,17114603665),(1122,972894631259349140),(1124,30240126828564),(1125,16980418748),(1128,4686035973815725793318),(1129,136903694671924),(1131,959370087072161844),(1132,1013427027905683604),(1133,139104999710772),(1134,118761685950612),(1135,9408695262688423854230),(1136,140204712845364),(1137,1026935627428962436),(1140,16980222140),(1141,17114833101),(1142,118210453495860),(1143,959372835784204340),(1145,16912228437),(1148,69825498669118),(1151,572025877454987272),(1156,117107988676660),(1157,32989040254996),(1158,136901613240372),(1159,571992890495352870),(1161,572010484829143110),(1162,123709555400861),(1163,4095636601008770613294),(1164,90712930852902),(1165,9076838533990616522902),(1166,38387195238940657437827113),(1170,109960826789897),(1171,69826370822199),(1173,139100905914420),(1175,32989040255012),(1176,292756518317727752),(1179,65289853135170858824146985),(1182,9076626847211917049908),(1186,454892702644117542),(1188,9334881264244320411700),(1190,69822679752751),(1191,562985691240636436),(1193,1130507972356915350),(1195,136903627808964),(1196,7084121750183130882103),(1200,9224385462233481183389),(1206,8449437548707335872564),(1208,4686035980413466746921),(1210,120411020501140),(1211,103915527053364),(1212,10470006881),(1213,828760199582089268),(1216,1121500773102043188),(1217,2576106207235092483328596299292701),(1219,85768417058849),(1223,117108525670452),(1225,9076653869361651695667),(1226,2576168106051072734124731871535159),(1228,9224480046622218576019),(1230,986391683225854100),(1232,9076811516241478590614),(1233,1139528367697559616),(1241,454896551404675113),(1244,495452589698629654),(1249,1121531562246709432),(1252,7674683292164526555269),(1255,106115556941876),(1256,1148554807130456116),(1262,563017029201076269),(1264,117662039375993),(1266,38387195238944507204976679),(1267,972894631594532916),(1269,8523251547150365376551),(1271,609133602644441497256705409062),(1272,118208037281844),(1274,9076667383459068690484),(1275,968391031027638324),(1277,463918595878494230),(1278,564565040962561218605871243316),(1279,1148524019664003133),(1281,139101979516980),(1282,140203236270257),(1283,118761551192116),(1284,495452589698654246),(1285,7859141735599918260276),(1287,1121500773101920308),(1291,8523251547150365147188),(1292,1031444175731146949),(1295,463926292795432998),(1296,968391031363182644),(1300,463918596079820822),(1301,116558702747783),(1305,69827377872958),(1309,9187437916044307701812),(1310,1148515222295814196),(1312,140202833805519),(1313,16979959860),(1316,69827377872990),(1320,139102919041076),(1321,91812442480676),(1326,139102919516317),(1328,139103590424628),(1330,1139492626119434281),(1339,37478951172067865758367772),(1342,67294743462145358904603691075447914528),(1345,122609976590540),(1347,77076658673141387415822388),(1348,62871559003799854209179781),(1350,123617277034373528068292625),(1352,6936696433976565342260),(1353,118211795820692),(1355,4989943235330579381096770515427401),(1356,1000293937535716012892723871773),(1357,118209782145156),(1358,69827176046639),(1362,4575283472122610548780),(1367,69822948237350),(1371,9076798001594171465878),(1374,463909248687333417),(1377,463922444773285961),(1380,56631425687559),(1383,59380540940324),(1385,463924644199129120),(1390,59380540940356),(1392,6778626084),(1393,968378385771675814),(1397,558506283218092081),(1399,1076482913400971337),(1400,69825297129531),(1404,118211795779732),(1409,68726255132717),(1410,572025876515348512),(1411,130299040931876),(1424,572024229395554366),(1431,4021840617514677665836),(1433,9334908288592877338781),(1434,1819489987478298665),(1439,4648863265240792809516),(1440,292764215503224849),(1441,562985691509088288),(1443,314465183056012789434441646124),(1445,56631627382820),(1454,572025878461554743),(1459,1824027674583752780),(1460,14942434723934132338750),(1472,562985691710226461),(1474,936844940499099788),(1480,436892599463739424),(1483,563005485335814217),(1488,463906499438460975),(1496,563017030878896181),(1499,4021840609816753848364),(1500,1013428677307343008),(1504,16980590821),(1506,7010591510958125006983),(1515,455617247499303311754627047497),(1517,100615448576132),(1529,123709488275604),(1533,118761551708293),(1536,140202632265903),(1542,140202833731774),(1544,139104060186781),(1562,4686035998007800373303),(1563,118211795853513),(1566,8191286718314249896071),(1580,7563957791726800871560),(1582,436884902144081949),(1585,7932955736241568268438),(1593,562985691710398496),(1595,2089249138005804045390101610545156),(1613,828762948495523990),(1623,572025879535558743),(1627,138003005079700),(1633,9224227824150620070045),(1641,463926291520200745),(1642,9334507411593541099561),(1643,463926290647785513),(1648,139101979844796),(1649,3800484190580187258921),(1654,495452590638293065),(1660,1013427027637182621),(1662,47832447107091),(1675,38386900045993434027507756),(1677,119311306784854),(1680,136903760986196),(1682,247606143699950350403966746630),(1684,26391030702085),(1687,463926292661215268),(1695,572004986935435337),(1707,463904850171043881),(1708,463901001410486280),(1710,27204041026120537960800260),(1714,4095636594410358423596),(1715,4827785482278566801817606686490711),(1718,572008833883758630),(1722,4685936913316963606569),(1728,31131795439656287464644612),(1730,4685936903971114770473),(1732,3800484189480675614761),(1740,69827377856572),(1743,454896551270432809),(1745,454910297112125460),(1746,68723436593188),(1747,572024229798355023),(1750,572013783632502857),(1755,463926292795170823),(1760,68726724976693),(1764,1819524072808636460),(1765,4685972948712528855103),(1772,67627347927078),(1776,56630687752199),(1780,436884902143926289),(1796,572025877991931983),(1807,563017030409134125),(1828,572024230267854903),(1838,9408695262138332397718),(1868,1646694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c3dd81831a5d 0xa7400180130f6a 0x2de0f5859a8027 0x1f0c00180130f82) (w 0xe00687b7008e 0x23409f82450fdd 0xb32009cdad07b2 0x22ac1b488010df2)) (q (w 0x1416b80130f5e 0x1ec4006829d0006 0x1ea44ff82068027 0x349408687b88177) (w 0x39c05d83130a36 0x9ac6f08371021e 0xa74001800505ae 0x282205dc263001a))) (q (q (w 0x18dc0cf86990be2 0x43c07288df0576 0x1ebc45583690c92 0xc00987c30176) (w 0x2dc009c7b1053a 0xc006800505ae 0x18842658210816f 0x1a40c0808d0c3e)) (q (w 0x37840fb892f01ce 0x2ee18883d904d6 0x2ec3d788ab06fd 0x1f0c1b8810f01ca) (w 0x1ec400981ef016e 0x3414e800505ae 0x1aac16a40138006 0x1adc639838f040e)))) (q (q (q (w 0x13ac00d8c77050a 0x9ac6f08ba1129e 0x6e183800d000a 0x2946e4811f0a19) (w 0x36b41e381cb0e9e 0x141ec813f011a 0x1a6205bc307001a 0x287c2f8819f12a6)) (q (w 0x39410187bb19da 0x2dc3e18649021e 0xb5c00d87af0126 0x3414e8003000a) (w 0x2774489401b8026 0x15a420440b78cb2 0x1f0c048809f00aa 0x158c4bc8081016e))) (q (q (w 0x6c18c87b507b2 0xc14e800505ae 0x143202ac00d0026 0x4fc6d681cb0236) (w 0x32e183800d000a 0x9ac05d84c700d1 0x188470f40bb87b2 0x14ac101885d0f76)) (q (w 0x1f0c05d87af0e36 0x7bc18c80550196 0x1416b80130036 0xe006829d0006) (w 0x4e00189b30dbd 0xa541d580bf15f1 0x16e43dd817d0f2e 0x6e1ff80030076))))) (q (q (q (q (w 0x46410a82870ed1 0x11c3e185c3089e 0xc00d85b90f76 0x1c3dc8289001a) (w 0xb1202ac7c10f62 0x9bc00e82c1033e 0x1e5c14a826904da 0x16e43dd817d1b3e)) (q (w 0x192c00987af01f6 0xc329838304b6 0x2e140f64013801a 0x19fc03d86670132) (w 0x107c0ce85e50912 0x1e942ff838102c2 0x16e43dd817d0802 0xbd418287a914ba))) (q (q (w 0xc1ff803b0026 0x1ed45328bf28027 0xc2dc87bb19aa 0x26400987b88133) (w 0x1aba02ac7c100aa 0x34402c86c904aa 0x1e5c137801d00fe 0x5f46d2828f052a)) (q (w 0x56c02e829a803b 0x1c4c374878b0082 0x369428d861b0e16 0xb8c4a2404182fa) (w 0x6ac03fc659153a 0x1eec0be8da50082 0xc02387c30b5e 0x10600687bd00aa)))) (q (q (q (w 0x741a58517176d 0xc1c18e8bb10242 0xec28d84a90082 0x15432c800307fe) (w 0x3402387c30f7a 0xaa41328762803b 0x19b400182fd0ca6 0x1ab44354041801a)) (q (w 0xc26d82610177 0x32c05187b48197 0x154001861102fa 0x7600e87b90f7a) (w 0x10b407d89930079 0x4841a3834b0f5e 0xc1c18e89711762 0x194c00e87b104b6))) (q (q (w 0x15432c864b0006 0x3402387c30f7a 0x1e40538712803b 0x355c30d826506a6) (w 0x11c3e186530552 0x1edc00e800d0006 0xf0c26a403d8f52 0x19942294055893e)) (q (w 0x286421340799782 0x2f0403c8665017e 0x304401e87af00aa 0xffc01d85e30eb2) (w 0x9bc0fe403d8f6e 0x19743d486a3052e 0x17845528c110f02 0x2b3c1d783b50bb2)))))) (q (q (q (q (q (w 0x5f4669858101de 0x1ee4058803d0f76 0xc02387c3000e 0x1f043db801d001a) (w 0x3c1bc8bc4807b 0x15606a80db0b3e 0x1e942ec811d0cfd 0x1eec0be8401159e)) (q (w 0x1ea407d805100aa 0x168c1ff803b056e 0x1f0c00e876f0f5e 0x146001800d008e) (w 0x1ea42f181890cf1 0x1ed46c480450f76 0x168c02887b9003e 0x743b787af0c9e))) (q (q (w 0xc00680470f86 0x1f0401e87b104b6 0x1edc00680030ca6 0x99c4928d58803f) (w 0x242c17a839f0472 0x8dc35981630002 0x355c132834706a6 0x741ff86530552)) (q (w 0xc00f851b0f52 0x343db80470f86 0x292413b88628003 0x1f0c0b182310a56) (w 0x1ebc1b485a3008e 0x1ea400080610f62 0x7400183ff0a36 0x1edc02387c3003e)))) (q (q (q (w 0x12a412f87b1001a 0x9fa000c7b10f6e 0x5c402087af06d2 0x1ed401d85530f72) (w 0xc1ff87b10002 0x19b43db801d0b46 0x142c1004001803e 0x29405487b51b12)) (q (w 0x545d887af085a 0x740018001078e 0x11c3e1801f0cb2 0x992000c00d0f6e) (w 0x174492816d029e 0x7cc18781db0f52 0x4c3d8801b05ea 0xffc32980990f72))) (q (q (w 0x40bb800d0f6e 0x27ba009c7c10006 0x1a14347819f0a56 0x193c3d880fb06ae) (w 0x189c35887330f5e 0x31c06082690c46 0x7843e3853b03fa 0x40bb80ef03be)) (q (w 0xec24f80470f86 0x1edc1ff800d0006 0x304458381408037 0x1c3dc801b0f52) (w 0xc00081770f62 0x6e00987bd0f82 0xa3c1a3819f0561 0xc0c3d7838f03aa))))) (q (q (q (q (w 0x11c3e1876f0482 0x40bb800d0f6e 0x4c3de801b0006 0x67c0498ae28027) (w 0xf8446887af04d2 0x1f0c0008013078a 0x3400187b7008e 0x1ea402b86de8003)) (q (w 0x194c15482650ec6 0x4e3d8800d0006 0x1b7c0be807f0469 0x1416b87bd0026) (w 0x4e0018001001a 0x13c40a1867310d5 0x12f41ff86530ac6 0x400282d70f6a))) (q (q (w 0x221a00dc00d0006 0x359c20f81c109de 0x6c3dc8525181a 0x18cc31a86370cd2) (w 0x1a7434c87bb0a56 0x17f42dc8371140a 0x143da86530c8a 0x6d200dc00d0002)) (q (w 0x2344137805900b6 0x1a40ef8283078a 0x6c3e186590026 0x400282d70f62) (w 0x4e3de800d0006 0x4841a5842d05b9 0x3fa00dc31d1b32 0xeac05f8093196e)))) (q (q (q (w 0x26cc3cb82950f5e 0x1ed42dc87bb02fa 0xb5c00983070f7a 0x40068003000a) (w 0x234413489ea803b 0x6c03483470f5e 0x1f0c32c831d12e2 0xe0c183825b003a)) (q (w 0xb5c32987bd0026 0x340018001000a 0x20fc03087128027 0x1b6200ec00d000a) (w 0x7d40e6805d0172 0x36941e4401f811a 0x1d3c00e801f02fa 0x146d6813f011a))) (q (q (w 0x226200ec3d9001a 0x34002847109f2 0x7e38a874307b2 0x2cbc3c38251035d) (w 0x370404684f90bbe 0xee1ec800d000a 0x17c431280c90d39 0xf61ec8a090b62)) (q (w 0x254c1568aef0d31 0x67c0d487af0c92 0xdc408780e5007a 0x10600980030002) (w 0xa0c05b805d03e9 0x4fc046801d015e 0xf6400680051b5a 0x8ec2bc838e803b))))))) (q (q (q (q (q (q (w 0xec046801e808b 0xed46c0401f87b2 0x7c6698a1f1b3e 0x34a435489fa803f) (w 0x904077862904de 0x5dc0f183c507c2 0x1ec41838045003e 0xf6400e87c30082)) (q (w 0x400282d70026 0x20ea000c00d0006 0x1bc04f4003828a 0x762248ae28027) (w 0x93200fc1630745 0x654007403b8906 0x127c50c87c5020a 0x11603e80ce8083))) (q (q (w 0xc0028011011d 0x376434540038662 0x20e2028c5f5034a 0x145c217405580fa) (w 0x21e4250896080af 0x59427388d91772 0x1762a8812880b3 0x1fc4318da50981)) (q (w 0x2adc3ea852b02fa 0x18632780fb043e 0x130438985db16d1 0x5f403f81431b4a) (w 0x137432c8061101a 0x2b3c47c879e80c3 0x6ac2608da719a6 0x5f403f81eb1b4a)))) (q (q (q (w 0x10b405540698cb2 0x2aa037c30707ee 0x330a03cc17d15c2 0x1eca03fc5010cd6) (w 0x266000808f87da 0x6f4049828103a1 0x1b1c16b40a38c9a 0x26448a8102814b)) (q (w 0x43d984e1005e 0x1ecc45b87b10e6a 0xbe3dc800d0002 0x2ea053ccd71d31) (w 0x8f449b87b119f2 0x139c3db80a50132 0x1ecc006802f0fd2 0x182017c7b90002))) (q (q (w 0x43d984dd126e 0x1eec0f5802f0a36 0x3402387c30132 0x18601780950552) (w 0x23144ce83e9083d 0x58c0e784dd093e 0x2fc17a87b10c96 0x232449780150f7a)) (q (w 0x1ea403087af19ae 0x43d9866d0a36 0x2643dd817d005e 0x343db80470f86) (w 0x422e87b2802b 0x25605387ae80c3 0x26400087b300c2 0x2bc402886ae80c3))))) (q (q (q (q (w 0x17843c0878716ce 0x1ef46698acf076e 0x96c07d838b0b7e 0x1ecc329842b0f62) (w 0x11c3e1817d0002 0xbc3e080610f6a 0x1ec2028c00d0132 0x232406280f3003e)) (q (w 0x1ea402887af04ca 0x1843da8515019a 0x1eec0be80150f82 0x1f0c01780990ca6) (w 0x172400687b7008e 0x1a200ac0010f66 0x264017800500de 0x3400a80a50002))) (q (q (w 0x7c03f87c2803f 0x1ec417a82a90126 0x1e418987a900de 0x2940008099000a) (w 0x1ecc04a800d002a 0x411e80990002 0x111422084048003 0x564f28d6c801b)) (q (w 0xd9a00fc05b11fd 0x260a017c34f0352 0x7e435340518eae 0x3b401f86d30482) (w 0xae41ee8271015a 0x6a46c285f5121e 0xfe1a780830be6 0x16e409180f508a5)))) (q (q (q (w 0x94c1d2405b81f6 0x642030c001139e 0x412780fd1212 0xac04d817280d3) (w 0x1c40e489f10452 0x12c0278651001e 0xf2c08284ff0462 0x112407d864f093e)) (q (w 0x2be40008279003a 0x76000827905da 0xfc015ca610f61 0x1f0c00885b90f7a) (w 0xe82025c001008e 0xda43ac873909f6 0x712027c0010f5e 0x1be3d482ab06ea))) (q (q (w 0x2c34f801d131e 0x1f0c1ff804f0f62 0x1ebc2dc8563008e 0x1d143e080010096) (w 0x89c3dc401d8406 0x16a00ec7c1003a 0x2782025c001131e 0x4258401d803a)) (q (w 0x16e06f82f2809f 0x246a00ec01d0515 0x415740798c96 0x141c013891680ff) (w 0x9a40ba82a4804f 0x35940d0890f03aa 0x1f7c17a82fb0202 0x19645198d75063a)))))) (q (q (q (q (q (w 0x3a04ac001069e 0x27c42ff820f0702 0x37a43d487bd0f4a 0x1edc24f851b007e) (w 0x41a788630a56 0x26e186831c8133 0x10e426d87a90ec2 0x218c29580990f72)) (q (w 0xd3c00e8589047a 0x252053c0010f6e 0xc7429c830d0de2 0xd3c00e8d7510c6) (w 0x80c3d88001014e 0x3c04581ec814f 0xdb40cb832f029a 0x136419c82a50c5a))) (q (q (w 0x14ac1e880e504d2 0x218c55e82b90566 0x273c4c7801d093e 0x40d489f102c6) (w 0x3c2668c3c8117 0x10425a8453020a 0x127c1a389f701b6 0x44c7899d13e2)) (q (w 0x10404585ae8083 0x25e400089cf02c6 0x82400e87b70f72 0x372c2d840418f6e) (w 0x74c1ec81a9157a 0x263c013408b8f7a 0x20fc65785170f52 0x182013c0010a36)))) (q (q (q (w 0x22a030c001131e 0x16242e4823d0b72 0x10610180a70082 0x1edc2dc84330f79) (w 0x1f0c02382030e8a 0xa9a020c0410f7e 0x16a045c0010456 0x8644d0405b8002)) (q (w 0x1a603487ae814f 0x2422054c2170f65 0x64404982bb0376 0x400e87af049e) (w 0x112c36e86748157 0xd44dc84c70c4a 0x242443483d913f6 0x64407287bd05ea))) (q (q (w 0x2ac2dc824f0216 0x1edc054801d0f5e 0x1e9201ac00100d2 0x146c17c87a90096) (w 0x1f0c3dc87b10162 0xffc00e84fb0f7a 0x16e43db8745008e 0x1bb2025c0010f5e)) (q (w 0x12c09880931536 0x743d782790c9e 0x29a025c0010f6e 0x16c3d7864f1536) (w 0x1043db804b09b6 0x16e02087ae8097 0xea42d985070b6d 0x107c2cb843d0a2e))))) (q (q (q (q (w 0x263c16d89750f62 0xf6400e858911de 0x1d142dc80350f7a 0xffc27889790002) (w 0x16c25e87b90e8a 0x1a600e804b0082 0x36b40468b050db1 0x2361ec85b3027e)) (q (w 0x1f0c72e819f0079 0x9e400583a9011a 0x22f201ec0010126 0xf43d880a78df2) (w 0x42dc87bd0ac6 0x101c0b78924807b 0xffc4c784b90756 0x7d2054c00107b2))) (q (q (w 0x1ea43d885910a46 0x124424c80a9014e 0x27ec4dc852b0896 0xf6401e80e510d2) (w 0x1a42b187450f7a 0x12a42c4805b0b72 0x12c0208035003a 0x3dc72e401d8002)) (q (w 0xd60008279037e 0x762e3801d0f7d 0xf6000849f13cd 0x1d32020c07d0f7d) (w 0x2b241f180ed0db6 0xae42f985a504e6 0x20c01f8d85121e 0x1c1a025c34f0352)))) (q (q (q (w 0x1a7c028405b8556 0x55c15585190a12 0x13cc01785ae80a3 0x1edc03e87c30b92) (w 0x158c00e87bf0f5e 0x740e740698406 0xae03480010056 0x1efc015801d0169)) (q (w 0x40b0830a8057 0x20e00e87b480d3 0x2a0a015c5c70055 0xc9c20d407780ee) (w 0x1b1c3db40a78002 0x2ae00081928153 0xb0a056c0010545 0x415040af8002))) (q (q (w 0x2e600082d2816f 0xa9205dc0010659 0x44c740c18002 0x31e00080d6818b) (w 0x37a064c0010531 0x413e40cb8002 0x33e0008278819b 0x1ce2068c00104f5)) (q (w 0x419e40d78002 0x37e00088b281b7 0x2602073c0011105 0x449e40e98002) (w 0x3be000890c81db 0x25da078c0011291 0x44bd40f38002 0x406000892a81eb)))))))) (q (q (q (q (q (q (q (w 0x27c2081c0010459 0x41a141058002 0x43e00089f48217 0x27da08ac00111c1) (w 0x44fe41198002 0x4760008a028237 0x29da091c001140d 0x450541258002)) (q (w 0x4a60008a0e824f 0xd8a095c0010641 0x451041318002 0x2f600080bc826f) (w 0x236a09fc00112d9 0x444241418002 0x5160008a3a8287 0x290a0a7c0011479))) (q (q (w 0x4528415b8002 0x5be00084fa82bb 0xa320b9c001142d 0x424941778002) (w 0x606000843882fb 0x130a0c1c00111a5 0x446b41878002 0x64600089088313)) (q (w 0xb1a0c9c0010e95 0x420741958002 0x34e00080d2832f 0xb2a0cec00111d9) (w 0x44e841a58002 0xb6000802c8357 0x3620d6c001139d 0x454340d98002)))) (q (q (q (w 0x6d60008a90835f 0x8aa09ec0010279 0x425641bf8002 0x63e000818e838b) (w 0x1b2005c0010015 0x4127406d8002 0x636000818c8397 0xb420e6c00105cd)) (q (w 0x419d41d18002 0x3f600080fc83a7 0x134a0efc0010b2d 0x424041e18002) (w 0x138401f87b28003 0x108c00387b1005e 0x1f04015801d0f72 0xbe10180830d8e))) (q (q (w 0x1ee421182130f85 0xbc3e0802b003a 0x1f7c138835a805f 0xd3c48783c7088a) (w 0xfe32c81a91b0a 0x78e3dc86f90fe9 0x79628e850b0f59 0xe94492823903b1)) (q (w 0x149c0b881ad0eea 0x78c27081e5068e 0x1f43e1803f0f62 0x7425e85c70f7e) (w 0x1ee40d48083005e 0xa2a015c2030056 0x20c01587b7000a 0x13d4347402b8b5e))))) (q (q (q (q (w 0x364007402f8cba 0x3660df807e807f 0x147428585290345 0xae01587ae82e3) (w 0x1ec20d1c1ad016d 0x20d20c3c7bf030e 0x1f43e1405580aa 0x24c0ee41e38f7e)) (q (w 0x78429586c083bb 0x37a411c8b470f4a 0x2c34f83930f46 0xe520f0c2030056) (w 0x2b8c59a819f07fa 0x7841a3834b1b92 0x1444028874f0f52 0x1ee43d985050162))) (q (q (w 0x2c06785c901f6 0x1f0404182030056 0x7b2028c5b90f7a 0x41400781851666) (w 0x740f140b1819e 0x9d2028c051030b 0x232a0f0c54b048e 0x2c0f0839505ea)) (q (w 0x1443e0802b0406 0x7862c2808280a3 0x1ea42e4816504fd 0x24c1d485d5061a) (w 0x2c2c48b050d3e 0x80c01585b90106 0x1440c281e10cb2 0x4fc22440518f7e)))) (q (q (q (w 0x724015801d1456 0x3a407681930206 0x193c10185b901f6 0x1edc0158051034a) (w 0x6600c8082803b 0x72200ec5c7003a 0x6743d840518fca 0x7401580190f6e)) (q (w 0x36c22480b08033 0x662e38018803b 0xae0a184dd0d9d 0x1940a38109013d) (w 0x1960b080f9010a 0x19400780a10701 0xbe43d2824302c2 0x4145ae8b210a56))) (q (q (w 0x19641a7851b0f52 0xaa041c2570f82 0x30dc063819100ee 0x3172015ca9309ba) (w 0x261c03bc2ab1532 0x1ef2042c34f0f52 0x108456e841f00f2 0xb840dc8aeb01ca)) (q (w 0x2e443d18393129a 0x46408d83ab02a2 0x21408880db14ba 0x1eec01587b311f2) (w 0xd3c24f80830cda 0x2143d940798032 0x6ca015c1970056 0x2bc0358075014e)))))) (q (q (q (q (q (w 0x584032800f031e 0x14ac29a82f90f4a 0x4dc3d988630132 0x1f0428d87a9020a) (w 0x1ebc1a780790056 0xd3c0ab80768057 0x1edc01587b480cb 0x29f4389402b8f62)) (q (w 0x36c08d406b8a2e 0xac3dc40778032 0x624098800e8057 0x3f40c880ec80f3) (w 0x1e92041c64f0396 0xeac0b080858dfa 0x1ecc24f811900ee 0x1a7c22e87b300de))) (q (q (w 0x87c3d9406f8016 0x387c58287a900d6 0x1bc3e086590a36 0x2c3dd80830d3e) (w 0x1ae3da801901f6 0x1be065818f0159 0x1ee43db806b0055 0x245c493402b8f62)) (q (w 0x2e444a68365024a 0xe4c1c887a30a22 0xec4032834f11f2 0x2040c5809e80cb) (w 0x29741f687b300ca 0x1ea408288f30cda 0x6401587bb0a2a 0x1b5c1e740658f5e)))) (q (q (q (w 0x1ec0da84ed001e 0x5842ff841f0912 0x1ef408280db14ba 0x144c3e081170f4a) (w 0xac25487d90096 0x12e3d7801900ca 0x368c310899510cd 0xd3c28f802f023e)) (q (w 0x1ec402587b8805f 0x5f40ee87c08097 0x3f40e5864f019e 0xafc0e9844880cb) (w 0x19428d80fb0f82 0x1960e5864f019e 0x494631817914a5 0x91c6f481b1068e))) (q (q (w 0x8c007406b819e 0x5840da801d0047 0x36c082806b0f4a 0x144c0e784650f76) (w 0x3ec2548af10ad6 0x64088800b0d3e 0x37a41a5806a803b 0x8a035c00b0d3e)) (q (w 0x5840da86c10076 0x41452e806b0f4a 0x144c3e080db0f76 0x8e00c811101f6) (w 0x8a01dc0190f75 0x7608b801d0a56 0xee41b289170d15 0x1ecc06d83b11722))))) (q (q (q (q (w 0x121c28981cf0f76 0x6400585050952 0xf442b284048047 0x1eec3d980870762) (w 0x2c34f80230a56 0x19408b8019003a 0x1ec43dc804b0056 0xe7a00ec7b70f7e)) (q (w 0x7ec0d6816306da 0x63405b80d103da 0x6fc062808b035a 0x35c13181d08047) (w 0xac0c6836c8057 0x1ea428d87c1009e 0x8e00e87b50046 0x1ee2015c0c50345))) (q (q (w 0x4dc08d40238046 0x127c3d481ad02c6 0x23a420f404b8032 0x50431686650186) (w 0x66a027c0d7093e 0x641c484b90062 0x35c0a086370182 0xc60278191093e)) (q (w 0xf3447184370139 0x3592004c0190012 0x13e4318a4906aa 0x12c018851b0f81) (w 0x1ee401187b5003a 0x1f0428a82888047 0x7600e80230a26 0x1ee2011c0d3007d)))) (q (q (q (w 0x13140b8401d803a 0x743db403186b6 0xfe4bc87c0803b 0x72025c3eb0039) (w 0xf2032c7b3017a 0xf3201ec01d09be 0x255c5fd80c919c2 0x137c24f86530fba)) (q (w 0xfc32a83ff0032 0x7426f8641007a 0x174400e403d80ca 0x1db44e4403f8f66) (w 0x584011800f00ea 0x156c044846307e6 0x57420f847d020a 0x92c2f880db023a))) (q (q (w 0xd3c0d48de90f4a 0x7402585bd0f7a 0x1ea44c3805a80cb 0x1ebc3d881cf00ca) (w 0xf4025801d034a 0x1940e7406b807e 0x39c0ad819a80cb 0x1ebc0e780db01e2)) (q (w 0xf4035804b00ca 0x722032c7b10032 0x64c07681031456 0x1ea402d87af01f6) (w 0x1ac03287b1130e 0x190402585bd007e 0x21201fc03d003a 0x1ed43dd816d0762))))))) (q (q (q (q (q (q (w 0x640d687050172 0x16c08b87b480b7 0x74025803d007e 0x1f0200ec7b70f72) (w 0x213c40e8459186a 0xd3c00a403d8032 0x7429984bd1346 0x5600e87c10042)) (q (w 0xd4c01fc831096d 0x7429988631492 0x7401e80150b02 0x844378832802b) (w 0x7436387c1002a 0x1efa00ac01d12b2 0xf600e8021814a 0x218c524834b007d))) (q (q (w 0x643dd85330b02 0x72c04982bc807f 0x1ebc0de864d019e 0x1efc3d8803f0f7a) (w 0x5600a801d007a 0xfe0e581b71935 0x12e0e581bb0e7d 0x1eba00ac3eb0029)) (q (w 0xea4029405b986a 0x14cc32c8517107e 0x14c005805a80a7 0xf400a87b1003a) (w 0x16e07a819a80a7 0x2a5a032c3ff0e09 0x1ebc0678643089a 0x1eec3de891d01de)))) (q (q (q (w 0x7429980650f66 0x6402985bd002a 0x150c43140158f62 0x14cc1f687b3004e) (w 0x19631d84b480a7 0x14e01e80530039 0x1ebc0ca8bd7004d 0x1ae0df80278f7e)) (q (w 0x6fc06280650055 0x54029806a8057 0x302029c03d003a 0x89445a40658416) (w 0x107c24883c080d7 0x141c035843d1c12 0x6b40628517133a 0x146c52487a902c6))) (q (q (w 0x14cc25e87bb10c6 0x14c01e801d002a 0x5bc01340538032 0x7400a803d00a6) (w 0x9c05a87be804f 0x338c1f54027803a 0xf600c87bb0dc2 0x1ebc067864308e5)) (q (w 0x2e437087bb007a 0x5401380190e0a 0x218a00ac7b9003a 0xb041a3819f062e) (w 0x69406780e501d2 0x70c00a401d8c86 0xf60628058804f 0x49c06a8bdb007d))))) (q (q (q (q (w 0x1eda01fc0cf00de 0x6043db4053834e 0x158c05987a900b3 0x1ea2035c34f002a) (w 0x1f0403580590136 0x14e00a834f00a6 0x14c3d780270f6d 0xe6c30282ee804f)) (q (w 0x23a42ec841f10de 0x14e06d81c502ba 0x1ea41f6802f0f65 0x542b187b500a6) (w 0xbe3e080270076 0x1ea4029c7f304e9 0xd3c017854b02f6 0xbe00a87b70f82))) (q (q (w 0x3c05f87090085 0x39c09880b702ea 0x10e06787b511d2 0x10c08080fb0205) (w 0x72c07e864f002a 0x52021c03b0f5e 0x2494498405380a6 0x67c01980598f4a)) (q (w 0x1384029834715c6 0x152c0bd87a90332 0xbc02187af019e 0x9c00a87c10f6e) (w 0x158c1a781e4805f 0x9c01787b5002a 0x3c05580c08067 0x1240f680f30046)))) (q (q (q (w 0x2b8c0a68107045e 0x152c0b281050292 0x1ebc067809301f6 0xbc3db85270066) (w 0x162011c015004e 0x17442a5829102d2 0x1ebc2de87bd0352 0x1efc27183eb0306)) (q (w 0x8e00a80230f6e 0xc2013c0d90029 0x794006835506a6 0x4ec3da87b30762) (w 0x158c01386f90ade 0x1ec4003803b0f6e 0x12d2006c0150046 0x1ed424f84db0322))) (q (q (w 0x1ea4087804d0a42 0x16ec3278093057a 0x343d7816f019e 0x1edc00a87b1000e) (w 0x8c3db81870046 0x18ec0324007802a 0x184097811b06da 0x640b580c5035a)) (q (w 0x8e122829c801b 0x72c3d7803d0f66 0x29400a80050f6a 0xbe0898232804f) (w 0x148c1c8831d0792 0x1f7c01387a9061a 0xec51988630a6e 0x37c0e587af069e)))))) (q (q (q (q (q (w 0x9e00380a50cb2 0x1ecc3d780231c91 0x1ed432c803d007e 0x8e0528015000a) (w 0x2d741c8802f1a2d 0xc340908523069e 0xf2405187bc805f 0x1bc582804b001e)) (q (w 0x1ebc067800b0126 0x1ea4291850f005e 0x1ed432c8e1f0046 0xec0138005014a) (w 0x3643d84023800e 0x8e3df80150046 0x12f42b180030f81 0x9e05280068007))) (q (q (w 0x1c5ae85390129 0xc61c18256805f 0xe417a8001001d 0x1ecc04687bd0036) (w 0x540b2803d01aa 0x2c06786591c3e 0x6003803b0126 0xf243de801b0665)) (q (w 0x1ea418685230a1e 0xc40058b050002 0x8c01386591c3e 0x1eba00dc03b000e) (w 0xe32017c0c5005e 0x1ebc3d48d75061a 0x5ca017c007005e 0x105c3de84450d4a)))) (q (q (q (w 0x148c2878d170792 0x2c1438a80010f52 0xbc00580930d3e 0x9c32c8e1f0036) (w 0x1ed4003803b0046 0x52000c007000a 0xe00080070006 0x5fc0eb80171695)) (q (w 0x1c5438987430d62 0x6a44188cfd155e 0x338c6db812d004a 0x1c01d80050b02) (w 0xf400687b0802f 0xdc3d9400d802a 0x7c358401b84ae 0x1c4c68b8259009e))) (q (q (w 0xc0427e401f800e 0xd4c13880eb124e 0x7e2918659003e 0x14e429b817f1ab9) (w 0x2a7425f82b903aa 0xeb400f83550342 0x1c29180170cb2 0x1fc3d840178076)) (q (w 0x5c3d4401b8036 0x34fc0aa400d801a 0x76c31283150806 0x20c46cc859915c2) (w 0x342ee81791606 0x142b187af0036 0x1c01d8023002a 0x1fa001c0010006))))) (q (q (q (q (w 0x3615487b102de 0x1ed400080150006 0x63df8007000a 0xe00c805b0159) (w 0x200bc3eb0001 0x338c3d7401b8ba2 0xec00d87b30f7a 0x5c00085bd000e)) (q (w 0x160400e8a28802f 0x542b187bd111e 0x1b1c32985bd0076 0x270c3da8183000e) (w 0x43218015034a 0x14403c4001802e 0x33c2de8129057a 0x1eda003c643034a))) (q (q (w 0x1efc00ac0010266 0x5da00dc021002f 0x17143b2841f0aae 0x29043e1401d91d6) (w 0x8e00087c2803f 0x141c02b8a8d0db1 0x1b445698517004b 0x204013c5811686)) (q (w 0x158c04880130f4a 0x7c20f40138046 0x1ee427388d912ea 0x154062801b0026) (w 0x400b803b000a 0x7e0ac80268027 0x2b0a009c0130f65 0x17c2338455053e)))) (q (q (q (w 0x42c08b97003e 0x1ee402e87c2803f 0x15400d8013003e 0x401d8017000a) (w 0x18c31c8b808027 0xf643e187a90aa2 0x25e43dc83ed0f66 0x400b801b0026)) (q (w 0x112009c7bf0f5e 0x1f0400a84bd0022 0x42c4cc401b8002 0x6ec0938191001e) (w 0x1f0c32482bd036e 0x33c0e5806f0126 0x1402a401f8002 0xe0c00d8015003e))) (q (q (w 0x6400985a30b0e 0x1eda002c7bf0002 0x1414e4013808e 0x2d0c5a08024800b) (w 0x1e94040851710e6 0x348446e401b8ac6 0x1200fc7b50f6e 0x24007400587d6)) (q (w 0x26091802d0976 0x25e2007c0050f61 0x3c3e084f10056 0x8c02387b70022) (w 0x742012c3ff0ac6 0x98c1b8815f0176 0x23c01287be804f 0x1ee2012c00100aa))))))))) (q (q (q (q (q (w 0x3e012800f01b2 0x2082012c8930255 0x12a403e8005004e 0x2122013c00f0046) (w 0x8c254807d0a26 0x3c01380a9001e 0x9c2b18024804f 0x1f40028821037e)) (q (w 0xfac011800f0952 0x8c00e87c0800b 0x11c09b882a801f 0x19c0668002804b) (w 0x12340b080691512 0x1edc07187a5029e 0x3143d882570f66 0x25e400287b5004a))) (q (q (w 0x963dc8023001e 0x6b40628163038d 0x3c0128979004f 0x1ebc3dc80230f6a) (w 0x87448c400f8e0a 0xb7c17a8b3f0182 0x141238de90362 0x19c03440258002)) (q (w 0x35401287a5091a 0xea428d87a9018a 0x840ca87b103be 0x1ee400b87bf0f66) (w 0x3c06782a90f6a 0x3e38280050046 0x1ecc273848b0409 0x3e3da800f0046)))) (q (q (q (w 0x25c09e803503cd 0x5e062897506fa 0x53c0348c590271 0x4d2010c09102c2) (w 0x3b41bd8c010052 0x51406281270006 0x140d280cf0c7e 0xc1be80068007)) (q (w 0x6c3e040038526 0x22003c0110f72 0x5840a7825709e2 0xe0c1ff80c5000e) (w 0x1ea400280470ca6 0x4c00887c10a36 0x1ebc00780230f72 0x1efc062801e800f))) (q (q (w 0x1efc2de87bd19c6 0x6400287bb0f5e 0x244bc87b88013 0x3c003801d0f82) (w 0x3dc03840078046 0x8400b81af0abe 0xea401287a502c2 0x3143e084f10126)) (q (w 0x2c06782a90afa 0x194c3dc83ff008e 0x25e416b4009800a 0x263dc8009002a) (w 0x1c00480030f7d 0x141c18023001e 0x25e401387b08007 0x1ee43db80110f82))))) (q (q (q (q (w 0x59c6904007808e 0x1ee43d881ab039a 0x3c00387bf0dc2 0x1ed400280030046) (w 0x1edc68d80dc8007 0x230c3d24007802a 0x1f0402e87a90b22 0x2600280070022)) (q (w 0x1efc2de8ce30f79 0x1c00487bb0f5e 0xc00780230f6a 0x762003c019000a) (w 0x13bc11c8073124a 0x359c0cf81c103da 0x107c319866b0a56 0x17f437f80ff0d3a))) (q (q (w 0x260028c0d019e 0x54004810d0f79 0x1f043dd87bf0126 0x8c3da85a100da) (w 0xc00783ff000e 0x3843df40078032 0x1ec401187b7002a 0x338c0a987bc8013)) (q (w 0x1ebc3d88009000a 0x6401187bb07fe 0xc0078007001a 0x8a003c4a90007) (w 0x1ee2004c0070082 0x8c08a8007039e 0x1e00480230296 0x1eda005c5d10011)))) (q (q (w 0x338c0024007800e 0x1400587b2800b 0x16f43de80070076 0x33c29e40058012) (w 0x3bc3d787c31452 0x1400580090f66 0x1ef40008003000e 0x90b7a)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h79 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1102 u150 150),Z1819,(R u120 Z2839 120)⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),(R u120 Z2049 120),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R (R Z642 u5 5) u15 15),Z1510,(R u101 Z2317 101),Z3500⟩,⟨Z900,Z1601,(R u57 Z2490 57),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),Z1905,(R u57 Z2924 57)⟩,⟨Z405,(R Z1337 u122 122),(R u121 Z2096 121),Z3263⟩,⟨(R Z692 u142 142),Z1527,(R u46 Z2348 46),Z3560⟩,⟨Z941,(R Z1654 u128 128),(R Z2592 u122 122),Z3871⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u37 Z1960 37),(R u121 Z3028 121)⟩,⟨Z465,Z1391,Z2188,Z3372⟩,⟨(R u79 Z768 79),Z1547,Z2409,Z3639⟩,⟨Z980,Z1749,(R u120 (R u116 Z2680 116) 120),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R Z163 u12 12),(R u120 Z1224 120),(R u101 Z2000 101),(R Z3129 u53 53)⟩,⟨(R Z506 u76 76),(R u21 Z1452 21),Z2254,Z3446⟩,⟨(R u79 Z805 79),Z1580,Z2429,Z3694⟩,⟨(R u21 Z1046 21),Z1785,(R (R Z2777 u53 53) u56 56),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2849⟩,⟨(R u79 Z335 79),Z1293,(R u120 Z2053 120),Z3231⟩,⟨(R u79 Z648 79),Z1514,(R u46 Z2333 46),Z3506⟩,⟨(R Z906 u17 17),Z1614,Z2541,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u46 (R u37 Z1910 37) 46),(R u57 Z2928 57)⟩,⟨(R u1 Z415 1),Z1341,Z2117,Z3320⟩,⟨(R Z719 u110 110),Z1533,(R u46 Z2354 46),Z3602⟩,⟨Z945,(R Z1658 u128 128),Z2610,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1205 u56 56),(R u37 Z1971 37),(R u121 Z3038 121)⟩,⟨Z477,Z1422,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u79 Z773 79),Z1554,Z2414,Z3645⟩,⟨(R Z985 u81 81),Z1756,(R u120 (R u116 Z2685 116) 120),Z3945⟩⟩,⟨⟨Z177,Z1235,Z2020,(R u121 Z3143 121)⟩,⟨Z532,(R u21 Z1462 21),Z2261,Z3470⟩,⟨(R u79 Z812 79),(R u79 Z1585 79),(R u46 Z2450 46),Z3746⟩,⟨(R u85 Z1062 85),Z1796,(R u120 Z2795 120),Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u120 Z2889 120)⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2064,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1518,(R u46 Z2340 46),Z3522⟩,⟨Z924,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2560,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u101 Z1932 101),(R u121 Z2938 121)⟩,⟨(R Z429 u137 137),Z1358,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u79 Z755 79),Z1539,Z2387,Z3610⟩,⟨(R Z957 u17 17),Z1726,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R Z1983 u167 167),Z3050⟩,⟨(R Z481 u12 12),Z1431,Z2218,Z3420⟩,⟨Z777,Z1562,(R u79 Z2418 79),Z3663⟩,⟨Z995,Z1765,(R u120 (R u116 Z2690 116) 120),Z3951⟩⟩,⟨⟨(R Z191 u76 76),(R u57 Z1248 57),(R Z2034 u56 56),(R u46 Z3168 46)⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R Z2274 u76 76),Z3475⟩,⟨Z819,(R u79 Z1589 79),Z2470,Z3754⟩,⟨(R u21 Z1077 21),Z1808,Z2806,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4069,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨Z401,Z1326,(R u57 Z2076 57),(R Z3259 u128 128)⟩,⟨Z683,Z1523,(R u46 Z2344 46),Z3547⟩,⟨(R Z930 u81 81),Z1643,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3865⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2168 u110 110) u122 122),Z3351⟩,⟨(R u79 Z762 79),Z1543,Z2399,Z3632⟩,⟨Z968,Z1732,(R u120 (R u116 Z2674 116) 120),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z151,Z4153,Z151,Z151⟩,Z1220,(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨Z502,(R Z1444 u76 76),Z2222,Z3428⟩,⟨Z797,(R Z1576 u15 15),Z2425,Z3670⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1773,Z2753,Z3959⟩⟩,⟨⟨Z287,(R u121 Z1265 121),(R u120 Z2045 120),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u79 Z556 79),Z1503,(R u46 (R u37 Z2285 37) 46),Z3493⟩,⟨Z896,(R u79 Z1596 79),(R (R Z2485 u110 110) u128 128),Z3767⟩,⟨(R u21 Z1082 21),(R Z1813 u97 97),(R (R Z2829 u53 53) u56 56),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4050,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),Z1822,(R u120 Z2840 120)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1280 121),Z2050,Z3211⟩,⟨(R (R Z644 u5 5) u15 15),Z1511,(R Z2325 u110 110),Z3501⟩,⟨Z901,Z1606,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4077,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨Z406,(R Z1338 u122 122),(R u121 Z2100 121),Z3317⟩,⟨Z705,Z1529,(R u46 Z2349 46),Z3561⟩,⟨Z942,(R Z1655 u128 128),Z2594,Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u37 Z1961 37),(R u121 Z3029 121)⟩,⟨Z466,Z1392,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u79 Z769 79),Z1550,Z2411,Z3641⟩,⟨Z981,Z1752,(R u116 Z2681 116),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨(R Z165 u12 12),(R u120 Z1226 120),Z2009,(R u121 Z3132 121)⟩,⟨(R Z507 u76 76),(R u21 Z1456 21),Z2255,Z3447⟩,⟨(R u79 Z806 79),(R u79 Z1582 79),Z2435,Z3696⟩,⟨(R u21 Z1050 21),(R Z1787 u33 33),(R u120 Z2790 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2850⟩,⟨(R u79 Z343 79),Z1296,(R u120 Z2054 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z656 79),Z1515,(R u46 Z2335 46),Z3517⟩,⟨(R Z908 u17 17),Z1620,Z2547,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4111,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z417 1),Z1352,(R u46 Z2122 46),Z3321⟩,⟨(R Z720 u110 110),Z1536,Z2382,Z3603⟩,⟨Z946,Z1712,Z2613,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1206 u56 56),(R u37 Z1972 37),(R u121 Z3039 121)⟩,⟨Z478,Z1424,Z2205,Z3415⟩,⟨(R u79 Z774 79),Z1557,(R u79 Z2415 79),Z3649⟩,⟨Z989,Z1758,(R u120 (R u116 Z2686 116) 120),Z3946⟩⟩,⟨⟨Z179,(R u57 Z1239 57),Z2022,(R u121 Z3144 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1470 u157 157),Z2266,Z3471⟩,⟨(R u79 Z813 79),Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3747⟩,⟨(R u85 Z1066 85),Z1798,Z2796,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u37 Z1875 37),(R u120 (R u116 Z2891 116) 120)⟩,⟨(R Z376 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u46 Z675 46),Z1519,(R u46 Z2341 46),Z3524⟩,⟨Z926,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,(R u85 Z1170 85),(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2164 u110 110) u122 122),Z3326⟩,⟨(R u79 Z756 79),Z1540,Z2388,Z3611⟩,⟨(R Z959 u17 17),Z1727,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,(R u120 Z1217 120),(R u101 Z1985 101),Z3052⟩,⟨Z491,Z1433,Z2219,Z3424⟩,⟨Z791,Z1566,Z2420,Z3665⟩,⟨Z1001,Z1770,(R u120 (R u116 Z2691 116) 120),Z3952⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1251 57),(R Z2035 u56 56),(R u46 Z3178 46)⟩,⟨(R u79 Z551 79),Z1496,(R Z2275 u76 76),Z3488⟩,⟨(R Z829 u76 76),(R u79 Z1591 79),(R (R Z2482 u110 110) u128 128),Z3756⟩,⟨(R u21 Z1078 21),Z1809,Z2823,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u120 Z2901 120)⟩,⟨Z402,Z1328,(R u57 Z2080 57),(R Z3260 u128 128)⟩,⟨(R u46 Z684 46),Z1524,(R u46 Z2345 46),Z3550⟩,⟨(R Z932 u81 81),Z1644,(R u116 Z2579 116),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,(R Z1957 u110 110),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),Z1388,(R (R Z2169 u110 110) u122 122),Z3352⟩,⟨(R u79 Z763 79),Z1544,(R Z2404 u15 15),Z3633⟩,⟨Z970,(R Z1734 u33 33),(R u116 Z2677 116),(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨⟨Z157,Z4167,Z157,Z157⟩,(R u120 Z1221 120),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨Z503,(R Z1445 u76 76),Z2250,Z3430⟩,⟨(R (R Z798 u12 12) u15 15),(R Z1577 u15 15),(R u79 Z2426 79),Z3689⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1774,Z2770,Z3960⟩⟩,⟨⟨Z288,(R u121 Z1268 121),Z2046,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z557 79),Z1504,(R u37 Z2290 37),Z3495⟩,⟨Z897,Z1597,(R Z2486 u128 128),Z3769⟩,⟨(R u21 Z1083 21),(R Z1814 u97 97),(R (R Z2830 u53 53) u56 56),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2841 120)⟩,⟨(R u79 Z331 79),(R Z1282 u81 81),(R u120 Z2051 120),Z3225⟩,⟨(R u79 Z645 79),Z1512,(R u46 Z2330 46),Z3503⟩,⟨Z903,Z1608,(R u121 Z2516 121),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57)⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),(R u121 Z2102 121),Z3318⟩,⟨Z709,Z1530,(R u46 Z2351 46),Z3598⟩,⟨Z943,(R Z1656 u128 128),Z2606,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u37 Z1969 37),(R u121 Z3036 121)⟩,⟨Z469,Z1393,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨(R u79 Z771 79),Z1551,(R u79 Z2412 79),Z3642⟩,⟨Z982,Z1753,(R u116 Z2683 116),Z3943⟩⟩,⟨⟨Z173,(R u120 Z1227 120),Z2011,(R u121 Z3137 121)⟩,⟨Z512,(R u21 Z1458 21),Z2257,Z3449⟩,⟨(R u79 Z807 79),Z1583,(R u46 Z2437 46),Z3742⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1788 u33 33),(R u120 Z2793 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),Z1846,Z2851⟩,⟨(R u79 Z344 79),Z1305,(R u120 Z2056 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z660 79),Z1516,(R u46 Z2336 46),Z3519⟩,⟨Z920,(R (R Z1627 u28 28) u160 160),Z2548,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4113,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u46 (R u37 Z1913 37) 46),(R u121 Z2935 121)⟩,⟨(R u1 Z420 1),Z1353,(R u46 Z2124 46),Z3322⟩,⟨(R Z721 u110 110),Z1537,Z2383,Z3604⟩,⟨Z954,Z1723,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,(R u37 Z1973 37),(R u121 Z3040 121)⟩,⟨Z479,Z1425,Z2206,Z3417⟩,⟨(R u79 Z775 79),Z1558,Z2416,Z3651⟩,⟨Z990,(R Z1761 u97 97),(R u116 Z2687 116),Z3949⟩⟩,⟨⟨Z180,(R u57 Z1242 57),Z2029,Z3158⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1475 85),(R Z2271 u76 76),Z3472⟩,⟨Z817,(R u79 Z1587 79),Z2466,Z3749⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1799,Z2797,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u37 Z1879 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨(R Z377 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2070 57),Z3257⟩,⟨(R u46 Z678 46),Z1520,(R u46 Z2342 46),Z3525⟩,⟨Z927,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2166 u110 110) u122 122),Z3327⟩,⟨(R u79 Z757 79),Z1541,Z2390,Z3612⟩,⟨(R Z962 u17 17),Z1728,Z2639,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R u120 Z1218 120),(R u101 Z1986 101),(R (R Z3101 u122 122) u128 128)⟩,⟨Z492,Z1438,Z2220,Z3425⟩,⟨Z792,Z1571,(R u79 Z2421 79),Z3666⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1771,(R u120 (R u116 Z2692 116) 120),Z3953⟩⟩,⟨⟨Z284,(R u57 Z1254 57),Z2042,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z554,Z1500,(R u46 (R u37 Z2278 37) 46),Z3489⟩,⟨Z883,Z1592,(R Z2483 u110 110),Z3757⟩,⟨(R u21 Z1080 21),Z1810,Z2824,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u101 Z1895 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z403,Z1331,(R u57 Z2083 57),(R Z3261 u128 128)⟩,⟨(R u46 Z687 46),Z1525,(R u46 Z2346 46),Z3551⟩,⟨(R Z933 u81 81),Z1646,(R u116 Z2583 116),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨Z455,Z1389,Z2170,Z3357⟩,⟨(R u79 Z766 79),Z1545,(R Z2406 u15 15),Z3635⟩,⟨Z971,(R Z1735 u33 33),(R u120 (R u116 Z2678 116) 120),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨Z160,Z1222,(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨Z504,(R Z1446 u76 76),Z2251,Z3441⟩,⟨(R (R Z799 u12 12) u15 15),(R Z1578 u15 15),(R u79 Z2427 79),Z3690⟩,⟨(R u116 Z1030 116),Z1775,Z2771,Z4017⟩⟩,⟨⟨Z293,(R u121 Z1271 121),(R u120 Z2047 120),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z558,Z1506,(R u37 Z2291 37),Z3496⟩,⟨Z898,(R u79 Z1598 79),(R (R Z2487 u110 110) u128 128),Z3773⟩,⟨(R u21 Z1084 21),(R Z1815 u97 97),(R u120 Z2837 120),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4054,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1106 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2842 120)⟩,⟨(R u79 Z334 79),Z1288,Z2052,Z3227⟩,⟨(R u79 Z647 79),Z1513,(R u46 Z2332 46),Z3505⟩,⟨(R Z904 u17 17),Z1609,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1154 u151 151),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨(R u1 Z414 1),(R Z1340 u122 122),(R u121 Z2106 121),Z3319⟩,⟨Z718,Z1532,(R u46 Z2353 46),Z3601⟩,⟨Z944,(R Z1657 u128 128),Z2607,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u37 Z1970 37),(R u121 Z3037 121)⟩,⟨Z476,Z1421,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨(R u79 Z772 79),Z1553,Z2413,Z3644⟩,⟨(R Z983 u81 81),Z1755,(R u120 (R u116 Z2684 116) 120),Z3944⟩⟩,⟨⟨Z174,(R u120 Z1228 120),Z2016,(R u121 Z3138 121)⟩,⟨Z528,(R u21 Z1461 21),Z2260,Z3469⟩,⟨(R u79 Z811 79),Z1584,(R u46 Z2439 46),Z3745⟩,⟨(R u85 Z1060 85),(R Z1791 u33 33),(R u120 Z2794 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4058,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1111 85),(R u116 Z1858 116),(R Z2858 u117 117)⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2057 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z669 u69 69),Z1517,(R u46 Z2339 46),Z3521⟩,⟨Z923,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2551,Z3822⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u46 (R u37 Z1914 37) 46),(R u121 Z2937 121)⟩,⟨(R u1 Z421 1),Z1355,(R u46 Z2135 46),Z3323⟩,⟨(R Z723 u110 110),Z1538,Z2385,Z3608⟩,⟨Z956,Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R u37 Z1974 37),(R u121 Z3041 121)⟩,⟨(R Z480 u12 12),Z1427,Z2217,Z3418⟩,⟨(R u79 Z776 79),Z1560,(R u79 Z2417 79),Z3661⟩,⟨Z992,(R Z1762 u97 97),(R u116 Z2689 116),Z3950⟩⟩,⟨⟨Z186,(R u57 Z1245 57),(R Z2032 u56 56),(R u46 Z3166 46)⟩,⟨(R (R Z537 u12 12) u15 15),(R u85 Z1481 85),(R Z2273 u76 76),Z3473⟩,⟨Z818,Z1588,Z2468,Z3752⟩,⟨Z1076,Z1800,Z2799,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 (R u116 Z2897 116) 120)⟩,⟨Z400,Z1325,(R u57 Z2074 57),(R Z3258 u128 128)⟩,⟨(R u46 Z681 46),Z1521,(R u46 Z2343 46),Z3545⟩,⟨Z929,Z1638,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2167 u122 122),Z3328⟩,⟨(R u79 Z761 79),Z1542,Z2394,Z3613⟩,⟨Z967,Z1729,Z2646,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,Z4152,Z147,Z147⟩,Z1219,(R u101 Z1988 101),Z3105⟩,⟨Z495,(R Z1441 u76 76),Z2221,Z3427⟩,⟨Z793,(R Z1574 u15 15),(R u79 Z2424 79),Z3668⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1772,(R u116 Z2697 116),Z3954⟩⟩,⟨⟨Z285,(R Z1256 u17 17),Z2044,Z3193⟩,⟨(R u79 Z555 79),Z1501,(R u46 (R u37 Z2284 37) 46),Z3491⟩,⟨Z894,(R u79 Z1595 79),(R (R Z2484 u110 110) u128 128),Z3765⟩,⟨(R u21 Z1081 21),Z1811,Z2826,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57)⟩,⟨Z404,(R Z1336 u122 122),(R u121 Z2093 121),(R Z3262 u128 128)⟩,⟨(R u46 Z690 46),Z1526,(R u46 Z2347 46),Z3557⟩,⟨Z936,Z1653,Z2586,Z3870⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u37 Z1959 37),(R u121 Z3026 121)⟩,⟨Z459,Z1390,Z2183,Z3359⟩,⟨(R u79 Z767 79),Z1546,(R Z2408 u15 15),Z3637⟩,⟨Z979,(R Z1737 u33 33),(R u120 (R u116 Z2679 116) 120),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨(R Z162 u12 12),(R u120 Z1223 120),(R u101 Z1998 101),(R u57 Z3118 57)⟩,⟨Z505,(R u21 Z1449 21),Z2252,Z3443⟩,⟨(R (R Z800 u12 12) u15 15),(R Z1579 u15 15),(R u79 Z2428 79),Z3692⟩,⟨(R u21 Z1044 21),Z1782,(R (R Z2776 u53 53) u56 56),Z4018⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1274 121),Z2048,(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R Z640 u5 5) u15 15),Z1507,(R u101 Z2316 101),Z3498⟩,⟨Z899,(R u79 Z1599 79),Z2488,Z3774⟩,⟨(R u21 Z1085 21),Z1818,(R u120 Z2838 120),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
