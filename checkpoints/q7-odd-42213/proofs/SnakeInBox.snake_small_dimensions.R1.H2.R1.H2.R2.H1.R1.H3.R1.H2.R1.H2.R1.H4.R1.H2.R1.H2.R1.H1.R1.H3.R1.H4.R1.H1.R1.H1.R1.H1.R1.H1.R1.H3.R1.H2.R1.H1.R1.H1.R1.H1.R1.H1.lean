import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2755763 : Store4 := (node (node (node (node (node (lf 57349) (lf 385069) (lf 6107619411) (lf 3178785)) (node (lf 87420906365063) (lf 12550856883) (lf 139103053766869) (lf 3244369)) (node (lf 118208171532423) (lf 12953575583) (lf 128108608659657) (lf 92369177608216)) (node (lf 10625612834976674545680) (lf 12101532530700077023240) (lf 2040040) (lf 10625612834976674545680))) (node (node (lf 10000343173) (lf 11611185293) (lf 990910679573217476) (lf 3522857)) (node (lf 10109185075051814354963) (lf 34638307680295) (lf 14967070879) (lf 3211615)) (node (lf 720660063086346376) (lf 106115624206496) (lf 1639378441399271468) (lf 1294366)) (node (lf 10773348923201055662084) (lf 745551) (lf 68727732019293) (lf 10773348923201055662084))) (node (node (lf 13355901063) (lf 11745419407) (lf 119311441764553) (lf 3473719)) (node (lf 29138736029701) (lf 3959840795) (lf 13134568226422340206628) (lf 3457383)) (node (lf 1286173) (lf 125908377215173) (lf 1958063) (lf 138550545711156)) (node (lf 25841275035655) (lf 15906480325) (lf 8389599297) (lf 25841275035655))) (node (node (lf 92919001325703) (lf 11879686313) (lf 6376087635) (lf 3342661)) (node (lf 117108257235077) (lf 95507501207548606221221916) (lf 1071984270166999238) (lf 3408249)) (node (lf 122606352326807) (lf 118211393167559) (lf 1007715) (lf 126457259802696)) (node (lf 1035923583082487942) (lf 16040845519) (lf 3326217) (lf 1035923583082487942)))) (node (node (node (lf 1106053) (lf 1532077) (lf 14295916691) (lf 3195173)) (node (lf 26940249612297) (lf 29140480991253) (lf 121510330736797) (lf 3473749)) (node (lf 7896026205551489900690) (lf 12819292335) (lf 128108608430249) (lf 136349643374616)) (node (lf 106113677893785) (lf 119311039013061) (lf 2056315) (lf 106113677893785))) (node (node (lf 13221666949) (lf 1433647) (lf 990910679573102740) (lf 3260715)) (node (lf 10403111059) (lf 170428463505446) (lf 1004422578034032798) (lf 3514795)) (node (lf 32437673631771) (lf 46734412161093) (lf 16980484301) (lf 105564391079976)) (node (lf 99517145063557) (lf 1794255) (lf 68726792364093) (lf 99517145063557))) (node (node (lf 22541666164743) (lf 16040452239) (lf 119311441666201) (lf 3244349)) (node (lf 46731190509573) (lf 35738222026805) (lf 128108474179749) (lf 3244397)) (node (lf 33537050976269) (lf 125908377182341) (lf 16040960209) (lf 125356540198966)) (node (lf 56627600613383) (lf 1695823) (lf 3195139) (lf 56627600613383))) (node (node (lf 110510650499205) (lf 12953460881) (lf 14832853147) (lf 3260743)) (node (lf 117110136348821) (lf 35738356211759) (lf 1908841) (lf 3187075)) (node (lf 8191210140627843104910) (lf 127007083520135) (lf 679987) (lf 136353669906516)) (node (lf 26940786663433) (lf 1513254010252525584) (lf 3490067) (lf 26940786663433)))) (node (node (node (lf 1089541) (lf 7315267629) (lf 51132995510293) (lf 3211559)) (node (lf 6493974569610265067656) (lf 1387137825643986964) (lf 1135028616763703452) (lf 3408215)) (node (lf 153933775577108) (lf 1581121) (lf 128108474212521) (lf 98966515908636)) (node (lf 1351717) (lf 8560262142083443769540) (lf 1702428837122097210) (lf 1351717))) (node (node (lf 2617319431) (lf 7449468967) (lf 188022797295686) (lf 3309875)) (node (lf 29138736029715) (lf 100617260679318) (lf 15504023779) (lf 3309923)) (node (lf 87421711769747) (lf 55530236715013) (lf 139104127393965) (lf 126455112319016)) (node (lf 125906229502117) (lf 7315529805) (lf 16980590812) (lf 125906229502117))) (node (node (lf 40133852209157) (lf 26941055115281) (lf 136903762026649) (lf 3326271)) (node (lf 99516071190675) (lf 68723570860061) (lf 1062975421309026468) (lf 3285391)) (node (lf 8117288054694580748428) (lf 1026937276964839556) (lf 16040730801) (lf 109964048269376)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 3293443) (lf 10847144912193109417990))) (node (node (lf 110512261177481) (lf 3959857203) (lf 1810525) (lf 3162443)) (node (lf 100615582834835) (lf 11732417495893935505438) (lf 66527500755017) (lf 3391869)) (node (lf 18144022437905) (lf 963883583378350214) (lf 2056371) (lf 2031736)) (node (lf 10920940892388331929608) (lf 114912724066449) (lf 3375385) (lf 10920940892388331929608)))) (node (node (node (lf 2483200005) (lf 4094009357) (lf 1531274456545656852) (lf 3375401)) (node (lf 7674638256168252850312) (lf 99517749035156) (lf 52232909938719) (lf 3178845)) (node (lf 88520954929301) (lf 11806208975238779502624) (lf 1941613) (lf 125354795368476)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 2056411) (lf 55528894308389))) (node (node (lf 11208302727) (lf 11879702695) (lf 999917878962176150) (lf 3506485)) (node (lf 46732801122323) (lf 4094124083) (lf 55531981545509) (lf 3457381)) (node (lf 120409073885339) (lf 11953868503918762827780) (lf 1958119) (lf 109963242962996)) (node (lf 1026915284316102788) (lf 7315628109) (lf 16779165886) (lf 1026915284316102788))) (node (node (lf 40134926082057) (lf 11879702697) (lf 1117012018962432152) (lf 3178821)) (node (lf 117110136283283) (lf 35738221912093) (lf 13208364209916567371846) (lf 3391859)) (node (lf 52229017165851) (lf 47833655336967) (lf 130857723297968) (lf 136352327729216)) (node (lf 127004935774343) (lf 16040730831) (lf 3547567) (lf 127004935774343))) (node (node (lf 95118293082253) (lf 11289668611578937106450) (lf 51132995575837) (lf 3293515)) (node (lf 118209782161559) (lf 106115691372719) (lf 66527500738601) (lf 100065222246416)) (node (lf 35736342732825) (lf 44535120453701) (lf 137454121795762) (lf 136354877866086)) (node (lf 792726454291169416) (lf 1728595) (lf 3522841) (lf 792726454291169416))))) (node (node (node (node (lf 155653) (lf 483373) (lf 6107586579) (lf 3211553)) (node (lf 96217938927759) (lf 12282388627) (lf 121510733455517) (lf 3342673)) (node (lf 118209782210711) (lf 12819325111) (lf 16712016103) (lf 105563317338136)) (node (lf 88521357631633) (lf 12101532530700077006856) (lf 2040024) (lf 88521357631633))) (node (node (lf 11074084997) (lf 15906218149) (lf 990910679573217428) (lf 3162411)) (node (lf 10134659219) (lf 1396149973036711974) (lf 14967038159) (lf 3277151)) (node (lf 972861642219094152) (lf 106115624206496) (lf 16980484325) (lf 138549069316126)) (node (lf 10773348927599370608644) (lf 181425459019852) (lf 68727731888189) (lf 10773348927599370608644))) (node (node (lf 13356032135) (lf 16040452263) (lf 136903762043093) (lf 3506487)) (node (lf 46730922074117) (lf 12819325083) (lf 13134550210374361710628) (lf 3506535)) (node (lf 33537051025429) (lf 117111478853765) (lf 16040911055) (lf 105565330604086)) (node (lf 56628003282983) (lf 15906611405) (lf 211114555015232) (lf 56628003282983))) (node (node (lf 110511187370119) (lf 12953460909) (lf 8255168603) (lf 3162439)) (node (lf 117110136316053) (lf 95509714830349899919622172) (lf 1071984270166999206) (lf 3473785)) (node (lf 87421577519247) (lf 127007486189767) (lf 1007667) (lf 136352864600136)) (node (lf 1035927981531652230) (lf 14966972559) (lf 3178765) (lf 1035927981531652230)))) (node (node (node (lf 1204357) (lf 12483674284) (lf 14698602707) (lf 3227941)) (node (lf 82209907356971112272592904) (lf 33538661720085) (lf 139103053717661) (lf 3490133)) (node (lf 7896026205551489900678) (lf 12819292319) (lf 16712016101) (lf 138548666662936)) (node (lf 106113677893777) (lf 128107132035269) (lf 8389615707) (lf 106113677893777))) (node (node (lf 13221798021) (lf 3288719399) (lf 1761367) (lf 3309867)) (node (lf 7748434236364146507923) (lf 1396149973036711974) (lf 1859683) (lf 3162467)) (node (lf 50029859676187) (lf 55530505183301) (lf 16980484269) (lf 109962437656616)) (node (lf 125906229469349) (lf 14631420108) (lf 14020088513050138345532) (lf 125906229469349))) (node (node (lf 40133852209159) (lf 35737416622121) (lf 136903762043033) (lf 3211583)) (node (lf 46732801187861) (lf 35738222026781) (lf 1062977070778040516) (lf 3342701)) (node (lf 85835946946058649289785356) (lf 954875284611965060) (lf 16040960177) (lf 126456051843126)) (node (lf 56628540203047) (lf 6376005711) (lf 3227907) (lf 56628540203047))) (node (node (lf 92919001325701) (lf 7084346957107568115856) (lf 14967070931) (lf 3342663)) (node (lf 117110136283269) (lf 35738356211743) (lf 66527500755045) (lf 3219847)) (node (lf 1318945) (lf 127008023109831) (lf 1666398938913718322) (lf 1753174)) (node (lf 26940786647049) (lf 14027448521) (lf 3522835) (lf 26940786647049)))) (node (node (node (lf 1409359877) (lf 4094009381) (lf 1531274456545771588) (lf 3227943)) (node (lf 7674566190327676371080) (lf 1387141674136010772) (lf 1135028616763637916) (lf 3473751)) (node (lf 153933305774088) (lf 35738356162593) (lf 16712016073) (lf 100066027552796)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 2072827) (lf 29140078370853))) (node (node (lf 4764803079) (lf 4228243471) (lf 122610110881943) (lf 3375413)) (node (lf 46730922074131) (lf 104465886920854) (lf 15436906723) (lf 3342691)) (node (lf 102815008792731) (lf 55531042086981) (lf 1135037413527748780) (lf 136350717116456)) (node (lf 125905692565637) (lf 6241755205) (lf 16980476124) (lf 125905692565637))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 136903761928345) (lf 3350935)) (node (lf 117108257235091) (lf 35738221977645) (lf 1062977070777794724) (lf 3342703)) (node (lf 990878240020267148) (lf 1630279) (lf 15906709713) (lf 1572928)) (node (lf 127005338443943) (lf 6375989263) (lf 3326211) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 3557187603) (lf 68725718605909) (lf 3195211)) (node (lf 100615985504407) (lf 106115691405495) (lf 66527500754985) (lf 3416479)) (node (lf 35736342749209) (lf 1035941177416278150) (lf 1859795) (lf 2064508)) (node (lf 10920940892388331913224) (lf 14027432081) (lf 3408153) (lf 10920940892388331913224)))) (node (node (node (lf 4630683653) (lf 7315365933) (lf 119311307530389) (lf 3408169)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 52232641437727) (lf 3244381)) (node (lf 119307817394327) (lf 106115691323553) (lf 68726792429645) (lf 98966650126366)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 2056379) (lf 55528088969221))) (node (node (lf 13355786375) (lf 12819243183) (lf 972895731106496662) (lf 3522869)) (node (lf 15944596496389) (lf 8254890043) (lf 57731139018789) (lf 3506533)) (node (lf 837756402579759250) (lf 11953940561512800755716) (lf 16040911055) (lf 1474612)) (node (lf 1026919682631049348) (lf 14832771277) (lf 16779034814) (lf 1026919682631049348))) (node (node (lf 79791760533807327459983364) (lf 12953460911) (lf 1794139) (lf 3227973)) (node (lf 99516339658901) (lf 68723570810925) (lf 13208364209916567371814) (lf 3539315)) (node (lf 52231030448159) (lf 56630687948871) (lf 130857723101360) (lf 116561655005256)) (node (lf 127005875364007) (lf 14966972615) (lf 3383707) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 12282405043) (lf 68725718556701) (lf 3342667)) (node (lf 100615985488019) (lf 12953575607) (lf 57731139051561) (lf 1179664)) (node (lf 35736342700049) (lf 40136939708425) (lf 2039929) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 5839167571) (lf 3326235) (lf 1044928033423917192))))) (node (node (node (node (lf 155655) (lf 483375) (lf 14430150867) (lf 3326241)) (node (lf 113810124972175) (lf 1482805) (lf 139103053766813) (lf 3375445)) (node (lf 118209782145159) (lf 12819325087) (lf 15638257865) (lf 1245208)) (node (lf 106113677910173) (lf 114912455614661) (lf 16712007896) (lf 106113677910173))) (node (node (lf 11074117765) (lf 15906218125) (lf 972894631594852500) (lf 3195179)) (node (lf 12013707411) (lf 170428463505458) (lf 14967038111) (lf 3318163)) (node (lf 972865490711117960) (lf 12953452704) (lf 15906676941) (lf 98967321215016)) (node (lf 99517413531813) (lf 1695949) (lf 8389501021) (lf 99517413531813))) (node (node (lf 7305658333200028598407) (lf 12819226767) (lf 119311441764505) (lf 3522871)) (node (lf 46732801155093) (lf 16845889723) (lf 13134568226422339960868) (lf 3539303)) (node (lf 51131384569883) (lf 125907571875973) (lf 16040911023) (lf 109963377180726)) (node (lf 30239321546759) (lf 15906480269) (lf 3162371) (lf 30239321546759))) (node (node (lf 110512261111943) (lf 11879686289) (lf 14967087323) (lf 3211591)) (node (lf 99516339626117) (lf 1564735) (lf 1071984270166769830) (lf 3506553)) (node (lf 122606218076311) (lf 113812943986823) (lf 811091) (lf 138551887888456)) (node (lf 1384489) (lf 16040714383) (lf 3211535) (lf 1384489)))) (node (node (node (lf 1204359) (lf 3288703013) (lf 14698569875) (lf 3309861)) (node (lf 82209907429028706310520840) (lf 1387141674136125476) (lf 139103053652125) (lf 3539285)) (node (lf 1253401) (lf 12819226783) (lf 15638241481) (lf 86871887822876)) (node (lf 106113677861009) (lf 114912455598217) (lf 8389615675) (lf 106113677861009))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 188022797295698) (lf 3522863)) (node (lf 1220629) (lf 104465887019174) (lf 6913040483) (lf 3195235)) (node (lf 10404369013426501156891) (lf 55531042054213) (lf 15906480301) (lf 1376296)) (node (lf 125905424130181) (lf 5436448837) (lf 139105000063196) (lf 125905424130181))) (node (node (lf 40134925950983) (lf 26941189333009) (lf 136903762026697) (lf 3244351)) (node (lf 46732801122309) (lf 33539064504349) (lf 1062977070778040484) (lf 3211631)) (node (lf 85837127663781805736280076) (lf 1026932878649892996) (lf 16040927441) (lf 136351656640566)) (node (lf 56628540137479) (lf 6375989319) (lf 3252619) (lf 56628540137479))) (node (node (lf 110511187370117) (lf 1466419) (lf 14967070875) (lf 3457353)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 57731273498697) (lf 3277179)) (node (lf 18144022470681) (lf 127007486173319) (lf 2056419) (lf 1867876)) (node (lf 10920940892388331929636) (lf 14027448465) (lf 3178773) (lf 10920940892388331929636)))) (node (node (node (lf 4630585349) (lf 3020201997) (lf 1531274456545771540) (lf 3309863)) (node (lf 7674638247921714299016) (lf 12148162724) (lf 1135028616360984732) (lf 3490135)) (node (lf 153933775577096) (lf 4362592305) (lf 16712016041) (lf 105563585773596)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 16980599003) (lf 55528357437477))) (node (node (lf 4764852231) (lf 7449600047) (lf 122609976533143) (lf 3391797)) (node (lf 29139004465171) (lf 855784546461073558) (lf 1876069) (lf 3375461)) (node (lf 120407194837147) (lf 46734412128261) (lf 1957999) (lf 138549740404776)) (node (lf 125906229436549) (lf 7315497029) (lf 16040845503) (lf 125906229436549))) (node (node (lf 40133852274697) (lf 11215908654132681342992) (lf 977398781112287384) (lf 3522881)) (node (lf 99516339626131) (lf 35738221977629) (lf 1892455) (lf 3482023)) (node (lf 990879889489035404) (lf 47834058006599) (lf 15906709681) (lf 125357211287616)) (node (lf 100616656707719) (lf 14027448519) (lf 3350935) (lf 100616656707719))) (node (node (lf 9887797121271134789636) (lf 3959873587) (lf 51133398294557) (lf 3244363)) (node (lf 100615582834823) (lf 106115691405471) (lf 57731273269289) (lf 3383707)) (node (lf 35736342749201) (lf 1035945575865442438) (lf 1859763) (lf 126459138850916)) (node (lf 97318121824421) (lf 14027399313) (lf 3473689) (lf 97318121824421)))) (node (node (node (lf 4630814725) (lf 11879686309) (lf 121510599237781) (lf 3457321)) (node (lf 1204243) (lf 12148048020) (lf 1576312102422429726) (lf 3277149)) (node (lf 119307817394325) (lf 12953567408) (lf 68726792429613) (lf 100066161770526)) (node (lf 55528894341157) (lf 647245) (lf 16846119099) (lf 55528894341157))) (node (node (lf 13355835527) (lf 16040468655) (lf 999917878962077846) (lf 3359031)) (node (lf 29139004497941) (lf 4228341787) (lf 59930162274341) (lf 3539301)) (node (lf 981871590655615122) (lf 117111747322053) (lf 16040911023) (lf 126455917625396)) (node (lf 1368103) (lf 15906513101) (lf 15973728446) (lf 1368103))) (node (node (lf 79791760605864921497911300) (lf 11879702673) (lf 6376104027) (lf 3260741)) (node (lf 117108525703317) (lf 68723570810909) (lf 13208337187768711561254) (lf 3252619)) (node (lf 52231030431759) (lf 56630687883271) (lf 130857454665904) (lf 1638472)) (node (lf 127005875298439) (lf 16040714439) (lf 3178761) (lf 127005875298439))) (node (node (lf 25840603750407) (lf 12550840499) (lf 12839492372788972978204) (lf 3178833)) (node (lf 118209782145171) (lf 106115691307167) (lf 66527500509225) (lf 85772107743256)) (node (lf 10625612834976808796184) (lf 12101532530700077023300) (lf 25233924200) (lf 10625612834976808796184)) (node (lf 1044931881915957384) (lf 6107603027) (lf 3522845) (lf 1044931881915957384))))) (node (node (node (node (lf 141838207991812) (lf 163831125229612) (lf 14698586323) (lf 3178789)) (node (lf 927837191354318991) (lf 33538661834773) (lf 139103053717709) (lf 3391829)) (node (lf 7895918115861830975622) (lf 105015642808479) (lf 15638257833) (lf 125354526933016)) (node (lf 106113677910169) (lf 119311039013063) (lf 16712007896) (lf 106113677910169))) (node (node (lf 11074183301) (lf 1062946280693858444) (lf 990909030104334484) (lf 3244331)) (node (lf 14161191059) (lf 170427993702438) (lf 14966972575) (lf 3342687)) (node (lf 17044376608787) (lf 1613893) (lf 15906676909) (lf 100066832859176)) (node (lf 125905692598437) (lf 1794253) (lf 8389500989) (lf 125905692598437))) (node (node (lf 1122313) (lf 16040583343) (lf 136903762043081) (lf 3178813)) (node (lf 29139004465157) (lf 1126004372998078618) (lf 130307497681093) (lf 3178861)) (node (lf 33537319477269) (lf 125908377247941) (lf 16040960233) (lf 1490998)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 3187075) (lf 56628540153895))) (node (node (lf 84122371432581) (lf 12953460905) (lf 16846135515) (lf 3227975)) (node (lf 117108525670533) (lf 35738356244535) (lf 1071983720075411622) (lf 3539321)) (node (lf 122608365592719) (lf 118210990497927) (lf 811059) (lf 1736788)) (node (lf 22542605918217) (lf 1513254010252525640) (lf 3522833) (lf 22542605918217)))) (node (node (node (lf 9798992004) (lf 4094042157) (lf 1744981) (lf 3326245)) (node (lf 82209907429036952849072140) (lf 1387141674136125460) (lf 995415378645057692) (lf 3359063)) (node (lf 1261025489527668744) (lf 7084410014100092207262) (lf 15638241449) (lf 92369446043676)) (node (lf 725166411895472272) (lf 119311039013001) (lf 8255135803) (lf 725166411895472272))) (node (node (lf 1105927) (lf 7449485359) (lf 188022327492678) (lf 3178801)) (node (lf 15944596496403) (lf 104465887019158) (lf 194620404039779) (lf 3228003)) (node (lf 10404369013426366930962) (lf 46734143692805) (lf 139104127590573) (lf 125355600674856)) (node (lf 99517413499013) (lf 6241787981) (lf 16980590828) (lf 99517413499013))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 119311307448473) (lf 3277119)) (node (lf 83417800140907063963435012) (lf 68723570860085) (lf 1044961022799544484) (lf 3244399)) (node (lf 720662262378037388) (lf 1026937276696404100) (lf 16040927409) (lf 138550679928886)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 3260675) (lf 10846928735012546469894))) (node (node (lf 110512261111941) (lf 3691421747) (lf 9224371956933029675162) (lf 3490121)) (node (lf 7822122132367603810436) (lf 34638307647519) (lf 57731273498665) (lf 3342715)) (node (lf 35736342749213) (lf 127008023044231) (lf 2056403) (lf 1884262)) (node (lf 10920940888539839889416) (lf 14027432137) (lf 3227925) (lf 10920940888539839889416)))) (node (node (node (lf 4630618117) (lf 7315234853) (lf 1531270608053633044) (lf 3326247)) (node (lf 7674638256168252850316) (lf 12148162708) (lf 1826911) (lf 3539287)) (node (lf 1261025489527668744) (lf 4362477601) (lf 15638012073) (lf 1277980)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 16980598971) (lf 29139809902597))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 999917878962176198) (lf 3473717)) (node (lf 46731190509587) (lf 4228358203) (lf 59930162520133) (lf 3391845)) (node (lf 120407060603027) (lf 55531042021381) (lf 201218077605934) (lf 105565196386356)) (node (lf 810742502202318980) (lf 5167947789) (lf 16779165918) (lf 810742502202318980))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 1117012018962530456) (lf 3547567)) (node (lf 117108525670547) (lf 68723839311925) (lf 57731273252903) (lf 3359091)) (node (lf 1302559) (lf 56630687899719) (lf 130857723298000) (lf 126456722931776)) (node (lf 127005875314855) (lf 14966989007) (lf 3416479) (lf 127005875314855))) (node (node (lf 86321394720901) (lf 3691405331) (lf 68725718556749) (lf 3260747)) (node (lf 118207768879239) (lf 12953575611) (lf 66527500738633) (lf 3211649)) (node (lf 18143888220177) (lf 1646665) (lf 1728691) (lf 136354743648356)) (node (lf 97318121808009) (lf 941365585509941392) (lf 3490073) (lf 97318121808009)))) (node (node (node (lf 9463472261) (lf 15906250925) (lf 121510330671253) (lf 3506473)) (node (lf 3422724115) (lf 1499191) (lf 14967070935) (lf 3342685)) (node (lf 119307817394313) (lf 12953567392) (lf 1639370194458083372) (lf 105563719991326)) (node (lf 55528894275589) (lf 745549) (lf 2072701) (lf 55528894275589))) (node (node (lf 11208417415) (lf 12819226791) (lf 999917328870719638) (lf 3408183)) (node (lf 46731190542357) (lf 8254906427) (lf 13134568226422340206660) (lf 3359079)) (node (lf 981886983952621714) (lf 125907840344261) (lf 1958095) (lf 136351522422836)) (node (lf 30239724216359) (lf 14832738501) (lf 137454927200446) (lf 30239724216359))) (node (node (lf 110510650499207) (lf 106114751766697) (lf 8255152219) (lf 3293509)) (node (lf 99516071190661) (lf 68723570745373) (lf 13208364209916567142438) (lf 3375481)) (node (lf 10551816850933027127310) (lf 12027736546106405347334) (lf 129757943038128) (lf 125357748158536)) (node (lf 819750800968704134) (lf 13893165199) (lf 3227913) (lf 819750800968704134))) (node (node (lf 9961593105864873598982) (lf 12148170899) (lf 105181121517887267174711324) (lf 3211601)) (node (lf 100615985488007) (lf 12953575599) (lf 15638257893) (lf 86871619387416)) (node (lf 10625612834976808796176) (lf 12101532526851584983048) (lf 16712007896) (lf 10625612834976808796176)) (node (lf 1044931881915941000) (lf 5704933395) (lf 3522847) (lf 1044931881915941000))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b23bdc27b055d 0xbfc105477d87f6 0x14241ca42f785ee 0x1e0637986b68eff) (w 0x17c42ed868f0861 0x128c21b4783822a 0x1e1e37a868e8f0b 0x1e2626e8567054d)) (q (w 0x17c43c5c6f50c79 0x1bc637986f08f1b 0x16da3c7c57509c5 0x1e1c2f847918ade) (w 0x1e562b4842c8f27 0x16b23cbc26f0549 0xfec20a47998b26 0x4c406a814e8f37))) (q (q (w 0x3ac1a184248263 0x1e7e05e828e8f3b 0xbd617a82fd0415 0x1d7217ec4ad09b1) (w 0x164c2d847a188a6 0x1a3c37a86848f47 0x1e9e29187988f4b 0x15aa3d4c1870e41)) (q (w 0x82a36bc5db0dae 0x113c3b347ab861a 0x11243b547ad8eba 0x1b5434947af8eba) (w 0x1e2c31946938d82 0x1ece2b284c28f63 0x1a1a3dac30b055d 0x144426547b78de6)))) (q (q (q (w 0x1eee19e84208f73 0x1db23dec5930b5d 0x144c2c347bf89d6 0x1f0612f820a8b0f) (w 0x10a23e1c5290f31 0x99c192433d867a 0x1f1e31e82a28f8b 0x19e23e4c26f0521)) (q (w 0x81c1d1862b0d4a 0x1f360ea82b08f97 0x3a3e7c2670639 0xc0419147d186ce) (w 0xbdc18e47d3830e 0x1f5e2b384c28fab 0x82a3ecc5970415 0x1bcc31a47db843a))) (q (q (w 0x1f0e24687c28fbb 0x1f7e34586a90c71 0x1a223f0c4170522 0x130c20b86b90daa) (w 0x1f8e24587a28d13 0x1a2a3f2c3030415 0x99c0ff47e78d52 0x1fae0c487528fd3)) (q (w 0x1b823f6c5190b65 0x1bd435f47ef8f6e 0x1fce23885b08fe3 0x81a3fac569082d) (w 0x7640fe462b8c56 0x4dc23745098a12 0x6940ff4137881a 0x99c191440d84be))))) (q (q (q (q (w 0x1fe613d82968fef 0x1fee28b826703f9 0xcf23fec1890649 0x1bcc30d433d8912) (w 0xd0426747ff8c6a 0x161622685849003 0x16da401c569051d 0x1b742e548058b26)) (q (w 0x20260038627100f 0xe8c00388070ce9 0x202e36e8674900f 0xa8a406c27b0531) (w 0x664261480f84de 0x174e2ea85d29023 0x12fa055c27f0155 0x1a1c35b84130aca))) (q (q (w 0x1aa434a45d58bae 0x7b2343c6430baf 0xa0410546b78332 0x20562ca85789027) (w 0x132a40bc2f3063d 0x166c10548198a4a 0x207634382a69037 0x54a337c6a90cdd)) (q (w 0x17642fc4153815a 0x207e19684128bf3 0x1a388c0bf0e21 0x1f1a2e5c5cd0b96) (w 0x8e418e45cd8bb6 0xef429947c7847e 0xd3a410c5590aba 0x9ec14a434f8056)))) (q (q (q (w 0x18862ec86209047 0x1f22322c5d90c89 0x176431d4825818a 0x18ee40482068bb3) (w 0x16fa313c627040d 0x19d41d1480985ca 0x128409a846e8ceb 0x1bcc2f948278b32)) (q (w 0x1e0430d46358c6a 0x20a606282908c37 0x17d4336c6d50cd9 0x1c4606287109057) (w 0x452416c52f0999 0x1edc2f9478d8f1a 0x171c2e28006905f 0x171e36a861c8b8b))) (q (q (w 0x125c2de461d8bea 0x20ce3c9842e9063 0x20a240ec81d085d 0xa0416348358bb2) (w 0x20e617582a8906f 0xa4241dc5930b71 0x20fe08b883d8c6a 0x133a420c26f054d)) (q (w 0x15a421748438692 0x66427d81ee908b 0x176c31e82a6908f 0x18f603c80968bb7) (w 0x10a2415c82b0229 0x16442348498692 0x213618285be9097 0x213e3a181d70e51)))))) (q (q (q (q (q (w 0x214635486bb0989 0x10e2429c6f50c31 0x9040484855880a 0x21362cd884c8483) (w 0xaae1558687085d 0x7b2343c7b1051d 0x1bd435a48578c42 0xa442b384c08deb)) (q (w 0x15741de855890b3 0x10bc2b284d890b7 0x217e23d879a90bb 0xa52430c50b0b01) (w 0x87c2d78571043a 0x219623d841490c7 0x4a6094812b0f95 0x1602087c82f021d))) (q (q (w 0x1ecc20b412b8a06 0x1e9420a482f865a 0x98c19248678efa 0x21ae349842e90d3) (w 0x6e414a486d89be 0xac2437c20904fa 0x1372438c0410086 0x1e9421748738aca)) (q (w 0x1e6e1fd83570f36 0x159c35486c309b9 0x205c10546958d2a 0x1b0e192826304b6) (w 0xaae21786950555 0x1b0234ac6a90d75 0x214c35f46bb8daa 0x1b06289875a8d7f)))) (q (q (q (w 0xabc11c80f503c1 0x2144345475b855a 0x1ae636a86b88d17 0xab236ac571052d) (w 0x21cc217481783b6 0x214e179820a90a3 0xab2099c133058d 0x8c14e487385f6)) (q (w 0x13cc3b048758042 0xfc0ef487789fa 0x21ee29185ae90f3 0x10bc26186f50d1d) (w 0x1a3e2568357065a 0x1f6a37ac0ad0539 0xa7413e87db8476 0x109243ec325052e))) (q (q (w 0x14e42db487f81c6 0x220e2ba82989103 0x16e2442c40510fd 0x174c003423d847a) (w 0x221e1ab84de8ba7 0xa623f2c3090fc9 0x14d42dc4889836a 0x223612182ac9117)) (q (w 0x223e2c983090b72 0x9ec3bd823f0561 0x224625684da847f 0x1dea32ac6570ca9) (w 0x12b426e48938fca 0x1dea44bc357112b 0x206c2dc489985f6 0x1a5634a85f69137))))) (q (q (q (q (w 0x422087c10f0831 0x2192084c10b001a 0x15c42dc410b8196 0x227e25884e0913b) (w 0x17fa433c3fb10cd 0x1a2c20945ff8cae 0x16ec2a0881a8d17 0xb942dd48a18b7a)) (q (w 0x158c2c482a51147 0xe8c405865a914b 0x3cc3da480b8676 0x1eac45040f384f6) (w 0x16ea3d5c539109a 0x1ed640d820b060a 0x6e2426c87d063d 0x221243ec0250442))) (q (q (w 0x1942844885888a 0x225e27688968a13 0x1a2e8c5d1000d 0x173c00345c98b92) (w 0x173e2f480a0800f 0x81a050c5eb0141 0x189410345e98c46 0x81e31482068bd7)) (q (w 0x9e211bc62d046d 0x19c41d142798c62 0x189633983a28c47 0xe8a314c6770745) (w 0x19ec1d1462d8cf2 0x18c635784ae8747 0x12ba338c6b3095d 0x1ac425746738d5a)))) (q (q (q (w 0x12be35584ae8cef 0x15aa33cc6d90ad5 0x1bb42c8456b8db6 0x164637785908cf7) (w 0x17da33cc6f30cf1 0x1aa42e745f78d52 0x17f632b85fc8b9f 0x2822f3c6570bcd)) (q (w 0x195c11b40a18cae 0x195e3748662846f 0x188a2f4c6e90bd1 0x1ba425746238dd2) (w 0x18263758608895f 0x17aa2e4c6eb0b91 0x1bac31245eb8dd6 0x198e37586728c4b))) (q (q (w 0x17ba2efc6dd0bbd 0x1b7430545ef8dba 0x184e36e86128c17 0x199a32dc6dd0cb5) (w 0x1b7431846678dba 0x1976368865c8c63 0x1a334c6d10cd1 0x1b4410340078da2)) (q (w 0x18a63688628840f 0x174232fc6a50cbd 0x1a9431645d18d4a 0x194632986508c5b) (w 0x17ea307c6530c1d 0x194c30b45fb8ca6 0x178632985e08c2f 0x1a3a302c6530c09))))))) (q (q (q (q (q (q (w 0x66442c465389da 0x3d4078800e8ce7 0x1a960cc84c48d1f 0x1aa628683410735) (w 0xa92355c2eb0549 0xed43e546ad8c8a 0x1abe26084c30422 0x1ac628385390ab1)) (q (w 0x20142dd8247061d 0x1264316430f8b26 0xc0c3ed46b38936 0x1e3c0fe81fb055a) (w 0xc0e0eb85390a0e 0x1a1e13786870f2d 0x138c29381d31035 0x12c429c86b10b72))) (q (q (w 0xc0418f46d18a1e 0x1b6e01382948db3 0x82c36ec86f04fa 0xc9418f88630476) (w 0x196419c46e9909a 0xa7443e81548dd7 0xffc1fe88068ddb 0x1edc3fa828e8ddf)) (q (w 0x87c3ec46f38fba 0x160a10fc5b30b62 0x72431d478f8886 0x164c2dd47d98386) (w 0x9c11181b88fb7 0x16c42b88295052e 0x1b7414b47f58b66 0x15bc21d46dd84fa)))) (q (q (q (w 0x218e0e3889090b3 0x18ea099c27d0265 0x17e408a463b84ea 0x1be40c5871290df) (w 0x1be605981108317 0x1fb2453c2770549 0xc0438e47ed88e2 0x127c1d5471d85f6)) (q (w 0x22ae2b482a49153 0x1e12456c5970b61 0x12041d5478586c2 0x1ef42d883c3115f) (w 0x121c3dd48b18b26 0x22ce05785d08f77 0x22d602c832d0705 0x45245bc1c5054d))) (q (q (w 0x81c32748b98092 0x22ee15b864f85e2 0x22f60d185d10c19 0xbdc45fc52b0f79) (w 0x230e17b87da9183 0x1482462c30b0fb5 0x18ba463c6230d8e 0x1482464c2550bd2)) (q (w 0x14e440248cb8422 0x233e17d831c919b 0xaa2468c56709b9 0x1752469c22d0456) (w 0x224246ac51b0666 0x1b8a117c22f0456 0x12b42be84c10d72 0x23661e884d891af))))) (q (q (q (q (w 0x21be2be886f0dcd 0x236e2fb86e50af9 0xbc246ec5391075 0x14e42ae48df857e) (w 0x238e13d82b091c3 0x7bc2e386e30af9 0xecc1dc84c491cb 0x2cc057847e898b)) (q (w 0x19d431485cb0d3a 0x11fe13d82ac815f 0xa6c473c5710b61 0x23ae1dc84be91d3) (w 0x52a476c5390b79 0x14642d648ef8596 0x23ce015800e91e3 0x16fa47ac01903dd))) (q (q (w 0x17dc08848f78a72 0x45c30e81f291f3 0x187c2fb81148c3b 0x23ee29c84e48c3f) (w 0x44247ec25b0415 0x23fe2be86e70bf2 0x175246dc8db022d 0xa721d8c3ad0762)) (q (w 0x124a2eac0ad0322 0x23ea480c425077e 0x14fc40248fb8a0a 0x1aec37149038946) (w 0xf0c3de46e38afa 0x241613682968787 0x9c0dc82230f79 0x25a483c8230ff2)))) (q (q (q (w 0x18aa484c08507da 0x2282125c24b049e 0x233e17d88cf04c6 0xc72485c2f71141) (w 0x1f942dd490d85f2 0x24462c988bf121f 0x226a489c3fd0825 0x226e131825b05ee)) (q (w 0x71c261861b03dd 0x3a43fc461b895a 0x1e363c682a881d3 0x13bc43183cf09b9) (w 0x216a48ac1c7095a 0x14e444d85050a72 0xfac1f783aa922f 0x10941df834c9233))) (q (q (w 0x2e00580d90846 0x1ed248dc5970b5d 0x24763ed8805048e 0x164c2bc491f917e) (w 0x1a5634a81169243 0x7c2491c53d09c9 0xc562fa85c7062a 0x2496105852b0b5d)) (q (w 0x249e2db856d09c1 0xa8c362c6450d89 0x24ae18688a09253 0x7c22e6c5cd0c31) (w 0xbac3c6461f8c3e 0x23f613188fc925b 0x1092497c781097d 0x1b6c14b493181b2)))))) (q (q (q (q (q (w 0x111e22385868db7 0x1e6629484870f31 0x24ce2a0830d0b71 0x115249ac5130b09) (w 0x146c25f49378a26 0x1b3429b432b8656 0x26400f80968a37 0x25e24f8436803f)) (q (w 0x106619b80c30831 0x124249cc44b0b05 0x16b2248c495074e 0x14e444d44958a46) (w 0x24f6292855e9277 0x20ec18e854b0f79 0x24fe29585b28a97 0x1ef24a0c063001d))) (q (q (w 0xbdc18f49438a46 0x13c4398486990d2 0x14e427049458e56 0x171432c833a928f) (w 0x149c0d884cc9293 0x1a2e196868a9297 0x22324a6c5470b6d 0x101421d4247848e)) (q (w 0x152e460854a911b 0x13624a7c03f03c1 0x16024a8c4310d26 0x21d404a49538a26) (w 0x1b6204ac2450372 0x91c40d41b9830a 0x91e3f285bd0b76 0x217212dc25b0639)))) (q (q (q (w 0x78242ec7870fe2 0x39444442398472 0x416082888c9113 0x5460b0816502a1) (w 0xa9445381cb0c75 0x118420a41658552 0x1e2c36f463b88ba 0x255e258857892ab)) (q (w 0x18e24acc26f051d 0x256e14788f991f2 0x23ca22ac4550b05 0x23ce14e829704fe) (w 0x161a4aec0bd0221 0x15042de445388a6 0x258636f857c92bf 0xd0c21449638f0e))) (q (q (w 0xd8c270496581ce 0x6ac14e49678a86 0x25ae065828e92d3 0x4f60c481870279) (w 0x10ba4b6c223036d 0xd04212496f92c6 0x14fc25385bc92e3 0x25ce17282a48b7b)) (q (w 0x1a5a297c52f0f79 0x164c49946ad8d5a 0x25de23887a292eb 0xa3a4bcc5d90d79) (w 0x10924bdc6d70c66 0x108a4bec423077e 0x11442c149019202 0x251e258894692ff))))) (q (q (q (q (w 0x1eea28ac5150b01 0xe6a3ddc4050882 0x13f42be498187d6 0x26161b483969307) (w 0x10a24c3c2670abd 0x15f24c4c0e30682 0x1024211498b89f2 0x246e291891a8847)) (q (w 0x25c211dc23b0ab5 0x1fbc2be498d8812 0xfcc03d809a8fdf 0x263e1f5855c8137) (w 0xf662af83d90ab1 0xfac28683410721 0x113c4c4436186c2 0x10e620584389313))) (q (q (w 0x132a4c8c5730995 0x25b62b984cf12da 0x134a4c6c0d31319 0x11c447849938a4e) (w 0xa2433c44bf897e 0x26563c3842e91e3 0x6da4cbc2fb0565 0x1e5415349998442)) (q (w 0x206c18281329337 0x99412e81338416 0x6ac13e8294933b 0x95e12b87c0933f) (w 0x1f060e9825903f9 0xe6c1ee803b06e9 0x107c1a849a18722 0x11741d1441f8052)))) (q (q (q (w 0xac0db43b98772 0x2e406685d29347 0x102406c80aa934b 0x269e3f2883a8157) (w 0x1e2c4d4c7950549 0x5b44ae49ab8f0e 0x25e205809692bb 0x174430588b70341)) (q (w 0x10ba0d0c62b0c4e 0x19143c382a7006e 0x1df245bc6e70dbe 0x26b63cb86430bae) (w 0x10c2329c3fb0ca5 0x1a4e1ab88970d26 0x1052435c86b09b9 0x14a43de49af8fde))) (q (q (w 0x15f44aa82a69363 0x20b60d8882c92ab 0x26ce202844112e1 0xd2a418c5351061) (w 0x191415349b58782 0x74e0e98922936f 0x45a491c5391041 0xd0421349b982ee)) (q (w 0x263e29f898e884f 0x26ee37385d90519 0x18ca4dec7df0829 0xefc20f49bf8bb6) (w 0x2636227898c883f 0x224244ac4eb1129 0x141c3e049c189d6 0xd8622083608f83)))))))) (q (q (q (q (q (q (q (w 0x235a0e9c50703a5 0x13ec45a48d789d6 0x270e0c486c2916b 0x218a30dc4ef0c35) (w 0x1024005486389de 0x235623b88d48017 0x20421d8c3af0761 0x2ec4594811895a)) (q (w 0x21de43b89448177 0x1a92459c8f1082d 0x9bc4db46a58fda 0x17340f647ed838e) (w 0x71c277822f046a 0x176c30c45cd90c6 0x15aa2edc1c704de 0x174419c858b07fe))) (q (q (w 0x541bd83b51196 0x1af426184c10d5e 0x7bc0f680330fda 0x17a432f86c70bb6) (w 0x13bc26e89150c56 0x9bc2e684ad038e 0x100c2b543ff8332 0x1bbc2b544038b1e)) (q (w 0x231c32d858d0672 0x1baa19cc3b50cea 0x100c2b585c507fa 0x8441ff83390b1e) (w 0x130c260837b076a 0x7b448a87ed0d7a 0x13bc26e81ef0066 0x14da19cc4ad038e)))) (q (q (q (w 0x67c14843fd8d9e 0x100e3ef829287ff 0x15ae2ca84850b61 0x173643d856d0999) (w 0x266a2edc3c10b65 0x130a2f4c78b0f0e 0x1df230cc29112f2 0xa8a32dc1110f26)) (q (w 0xd32363c2b70572 0xd364be802b0992 0x1326256835709b1 0x1c8a375c59311ed) (w 0x1d04385874f01e6 0x1e4e350849c8ddf 0xd5c21747df8c4a 0x231e205843e8fdb))) (q (q (w 0x25241d184730825 0x9dc15348cb8ba6 0x17142f680ce91e3 0x25e610681a2928b) (w 0x22f24bec25107d1 0x83406180c50166 0x1640f881ef0226 0x258e4b1877c917b)) (q (w 0x1dba4cdc0e3052d 0x95c3ea49b7895a 0xa5c14e827d034a 0x17643c08672938b) (w 0x3142be86e70dc2 0x10b624c842c938f 0x27262e9866b06bd 0x45408880330186))))) (q (q (q (q (w 0xcd420b49cb8df2 0x199431285c90186 0xaa4453803706be 0x1e1c21789cb02b6) (w 0x126432285f90f6e 0x258c37386e10dbe 0x45219ac3fb0afa 0x119425449cb82e6)) (q (w 0x17762e285dc939b 0x273e29483ef0aad 0x136a242c4850755 0x19143f882a70ace) (w 0x274e37386df13a3 0xa421dfc3bf0bb5 0x269433845db8332 0x16fa4eac35706b2))) (q (q (w 0xb544b549d78fca 0x27661fd89ae92d7 0xdc24edc1bd09cd 0x13fc27143718076) (w 0x277e0cc81f293bb 0xd7a4f0c57710fd 0x1b9a4f1c6750cce 0x203a42bc98b10ae)) (q (w 0x71c15449e5838e 0x27a60e381f093cf 0x253e156894f055d 0x132a422c845054d) (w 0x10ba4d1c4cd1346 0x1b9c32288ab9156 0x13024f5c6df0f0e 0x1f62109c2130436)))) (q (q (q (w 0x16a4f6c27104e6 0xd74428405b8bba 0x1fc446882a28bbb 0x15f437386df0c8a) (w 0x19144f34851838e 0x1ec414649ef8dce 0x27c60cc828c8f63 0x1ec24f9c03d06e5)) (q (w 0x105a3d8c26f0332 0x9c414649f5865a 0xcb4239891293ef 0x27ee059811293f3) (w 0x66e0cd83370985 0x72444ac35d1129 0x27fe02c838293fb 0x280631381c50b95))) (q (q (w 0xc601980311089 0x4b2422c0370ba5 0x39c424412d857a 0x1ece19687b29093) (w 0x7c2501c0490225 0xd7c0198a05806e 0x28260b988fe940f 0x104a505c3cd085d)) (q (w 0xd742174a0d9292 0x11744894a0f8ba6 0x244e33083a30676 0x23ae19988eb0825) (w 0x136a508c9110ee5 0x1b5a509c5670a6e 0xd6c46c4a1588be 0x1e1c2e586750efa)))))) (q (q (q (q (q (w 0x1a7423e48d98fe2 0x2041ba4a178c52 0x28661ca809907be 0x26561fd89950dbd) (w 0x11f250dc457072d 0x28443a34a1d8742 0x10bc0248a049423 0x125c5084a058ba6)) (q (w 0x2ba508c5c112c6 0x207c1ac83b108ba 0x1b843db83fb116a 0xf3406186e50cde) (w 0xe8c4fc835e815f 0x287e2e989f98cd6 0x28860e388f1100d 0xcb419b803113c6))) (q (q (w 0x105c089863b0766 0x1b9c2fc8645082a 0x10bc1e686e10f6e 0x1b7c3c3877d07f6) (w 0xba41fe4a238afa 0x27f44f788630b96 0x287a1fec6df0fe2 0x272445a80af0762)) (q (w 0x1b9433786e10f6e 0x2be05980c3079a 0x124154831303e1 0xff405788b9038a) (w 0x191451180c30166 0xf3437386210bf2 0x1e1c3be83fb085e 0x2844396857d0dbe)))) (q (q (q (w 0x1c4c44c87148627 0x7cc11581d08763 0x9c07743fd83de 0x5043a387f91046) (w 0x3be207859f08fa 0x41c01fc03f10e5 0x28413687471132 0x10ac0bf815702b2)) (q (w 0x1dca050c09d07f6 0x3bc3a980a110ca 0xe8c31186050d32 0x10bc47f8053079a) (w 0x18ec46c809d13f6 0x17e4189810d082a 0x27f44b187870dce 0x23ac0cd86df0fe2))) (q (q (w 0x1b843db8781095a 0x1d1a04ec3fb0afa 0x14dc44840a18ff2 0x1b7c3f88873037a) (w 0x9e410287530e8e 0x118c36686d704da 0x23642e485d10742 0x66c475809d0166)) (q (w 0xa141fd84ad13fa 0x1b843c087b70626 0x258c2be86df0fe2 0x1a641e68622813b) (w 0xecc31d847d132a 0x1edc1fd8415082e 0x280c2e940ef8dc2 0x10bc002835e82b3))))) (q (q (q (q (w 0xe8c31281590cca 0x1b7c3c38a0a8e27 0xcb419b871307f6 0x105420b863b0766) (w 0x1edc37385f907f6 0x15f436f87870dc2 0x22d601b81ee8e27 0x10ba46cc049085e)) (q (w 0x18841fd88d9015e 0x175436f87870dce 0x15f44b1809d0e26 0x192c21682f0813b) (w 0x172411a83a304ea 0x218c50788eb054e 0x12b40e389fd13de 0x1e043db86e70c8a))) (q (q (w 0x10bc1e687f10dc2 0x1b7c3c3877d07f6 0x288c05980c30afa 0xcd4116864e8bab) (w 0xaa413a81f1032a 0x22dc02488d906b2 0x19142ea80af038a 0xf3451186e70c42)) (q (w 0x1e1c3be83fb085e 0xc4c04e857d0dbe 0x2be09685ce813b 0x229c13b817702e2) (w 0x17ec2f085d300ba 0xcb419b80310746 0x444089863b0766 0x10bc1e68415082e)))) (q (q (q (w 0x1baa096c77d07f6 0x27439643138602 0x68c1018278813b 0x17864a187488bab) (w 0x68c0f8820103a1 0x202a0d1c3fd12f2 0x44c1e68059009e 0x105c31d83b3085e)) (q (w 0x17e404e83fb082a 0x1e1c37087b70dce 0x7464b1857d0dbe 0x12720c2c1850e41) (w 0x2362100c39f073a 0x183c50285d312f2 0x1bae353849c8c9f 0x10bc1e6845d0939))) (q (q (w 0x1db43d387728e27 0x2cc32783a308ee 0x188436f87870186 0xfec142857d0dce) (w 0x10bc1e6845d08e2 0x1b7c3c381d112c6 0x23661fd809d0afa 0x1744308860d0345)) (q (w 0x241436b49958b92 0x118c48983570ce2 0xf34056849d073e 0x193c3538963085e) (w 0x1e1c0e880c30166 0x27437386210dbe 0x15f437087b7050a 0x25e40f749ef87f6))))))) (q (q (q (q (q (q (w 0x272430681c713d2 0x143450d49e98ba2 0x1d14488876493f7 0x15ec2e0876d13f6) (w 0xd4c086842b081e 0x1edc2098047064e 0x1b7c3c3842f0dc2 0x17e44e5805907f6)) (q (w 0x20e23b2c57d0dce 0x1244e48765038e 0x27bc3a989cb00b2 0x17e4322809d11b2) (w 0x2cc06184970dce 0x1e1c21783cd03a2 0x258c1fd857d0dbe 0x193c35387128093))) (q (q (w 0x1b7c3c380c30166 0xa142be86e70c42 0xe7c24e471387f6 0x198421783cd0676) (w 0x1b7c3c3864f0d4e 0x104c14286e70c42 0xfec2be86e10f6e 0x7cc10a808c8ecb)) (q (w 0x1b5c13a862b04a2 0x6fc03f849d08c6 0x1844306817f0346 0x174445e85e50c06) (w 0xd6408a86710b92 0x1d9402c835706f2 0x179c2fc87130826 0xf3405f86e10f6e)))) (q (q (q (w 0x2cc32786a7085e 0x188436f87870186 0xfec142857d0dce 0x1e8c3a7408d8622) (w 0xa9c1778a1282ff 0x85619a81c713ce 0xe8c23b87f902fe 0x193c36987f10c8a)) (q (w 0x10b414286e70c42 0xfec2be86df0f0e 0xebc33a42ef88e2 0xbbc1ac89ff0b96) (w 0x2b4372866f0822 0x10b421780b30186 0xfec2be86df0f0e 0x7bc4bc81f085df))) (q (q (w 0x191410a80a086f3 0x1e1c32786d30fe2 0xa1437386210dbe 0xe8a10ac3fb0afa) (w 0x104c10a86038652 0x1edc046842d05de 0x10bc1e680ad0dc2 0x1e1c06180b30c9e)) (q (w 0x15f437386210dbe 0xbc2046c3fb050a 0x2340244215846a 0x1cb404e896303a2) (w 0x541bd89488093 0x541bd880a811b 0x2762178113079a 0x105c1d9877d0c76))))) (q (q (q (q (w 0xa4a0e8c3fb082a 0x1cec4e381990b52 0x16a6062873a85df 0x86e149821b0a41) (w 0xecc31d87870139 0x2761fd8415082e 0x84c0ac86cb0a41 0x12dc414829304e6)) (q (w 0x176439d89c70332 0x105420b83b30f02 0x1b843db809d07f6 0x15f436f86e70bf2) (w 0xfec20a809d05de 0x1edc37385d90bf2 0x1242be86df0dc2 0x174413c409d92c6))) (q (q (w 0x1242d4809c82b3 0x184426c83fc8093 0x8ac3e585eb07a2 0x44a04ec1ef03e6) (w 0x17e402480c3009e 0xa4a024c57d0dce 0x286a027c2d3033a 0x124396419d8a0a)) (q (w 0x13663d1877285df 0x14863a380f30e41 0x1bb2327c2351121 0x1bb638b87eb01b6) (w 0x68a389c0db0ff1 0x12bc33886070c2e 0xec438987428c2f 0xd5440343b18e6e)))) (q (q (q (w 0x1e8c377432f865e 0xd6c0e187ca8ecb 0x1c2e2a5870a9053 0x82a448c2fb055d) (w 0xabc45ec2f305f2 0x11d423c880691b3 0x4c47a44758192 0x4c00c81f291eb)) (q (w 0x279e1268626938f 0x2652108c21103e5 0x19ca4cac01b065a 0x104a10dc1990436) (w 0xd5c1fe46a58d4a 0x23c02d49ef86f6 0x8644fdc1f3011f 0x184c1fe4219841e))) (q (q (w 0x20a60f786271052 0xcea4a3c4ff128d 0x1a74311865d06aa 0x19761d9847d0d32) (w 0xd541ab862d0ced 0x19641ad84ae8d33 0x1b5c34c833b1016 0x1a661d9865d0b46)) (q (w 0x19d24ffc7a70ed9 0x279a502c47708e6 0x270c3aa425184a2 0x1c1e3a487070e32) (w 0x944115805b03dd 0x27da38cc5cb0c4e 0xdec4ca4749859e 0xb442d5499586ae)))))) (q (q (q (q (q (w 0xe7450e42d18b1a 0x22e045825493cf 0x23c0f8425587ce 0x1f6438c81ec811f) (w 0xcbc33b8a148fb3 0x105420b81990766 0xd5c1fd826f0f92 0x203c0f3838293ef)) (q (w 0x7b40df86269423 0x105c1d989489427 0x71c1534a15882a 0xe744f38a0c9437) (w 0x287615d8590941b 0x65c3e44a2388be 0x92c5094a25819a 0x9bc14682d30592))) (q (q (w 0xb4e0f3880e8593 0x16441d782bf1421 0x1a7c208845f08fa 0x8b40f843af8196) (w 0x163c0d081bf101e 0x104c1bd83290746 0x9bc1fd8193075e 0xdec0f943af86aa)) (q (w 0x288c1718413041e 0xfec1d7828d0576 0x104a15dc0cb04de 0xaec502858b0c06) (w 0xfec13789d50dae 0x283215dc3550c92 0x952171c5d30d3e 0x1b1c38c425580ea)))) (q (q (q (w 0x7a40454355841e 0x8b4313408b93f6 0xa8c15f86d6875f 0xa8c15e814c88bf) (w 0x22412882750d8e 0x27244f481c700b6 0x10444a4839d076e 0x1b2c10d405b8b96)) (q (w 0x22619b82730ba6 0x1dcc0a6c47113fd 0x1b843db83fb082a 0xd64197421b8afa) (w 0x126421782bd8652 0x1db22c5c0b907f6 0x180e3b9858f9286 0x19263a388c50e41))) (q (q (w 0x1b1e21780331169 0x126c24c83a3134a 0x125c199864907f6 0x1edc35246cb8332) (w 0x1b841fd86cb0f02 0x1b7c3c386e70c42 0x222352c7730afa 0x105420b8291098a)) (q (w 0x66436386a50332 0x1b7c31086030f0e 0x1b843db878112c6 0xfec2be86e70bb2) (w 0x180e01289988113 0xe02352c2fb0fb5 0x9cc2e946cb809a 0x19cc14883370772))))) (q (q (q (q (w 0x282c0cc8415082e 0x9c43ec43b987f6 0x197632e842e8ce7 0x1b5c1e884df0ced) (w 0x19ec4fb83a3037e 0x174450a85d30342 0xb340a285cf000e 0x28943f886450dca)) (q (w 0xa3c31d88b70dbe 0x105420b83b304de 0x64c37087b707f6 0x15f437385d90f92) (w 0x105420b863b0cba 0x28943c386e10f6e 0x15f436f86e70bb2 0xb4c1c0400787f6))) (q (q (w 0xf341e582e305ce 0x118c353849d0b22 0xb2450d86710dae 0x1edc31086450d56) (w 0x1b7c372866f0dc2 0x172c2e889a50196 0x9bc45b80070172 0x1b9c2ec8a2507f6)) (q (w 0x71c4e442cd8afa 0x162c21782a705a7 0x2e413783fb0936 0x137c11a85368cbb) (w 0x275433b81c713ca 0xe7c23189130dae 0xfec13787f10742 0xafc2c8467b8da6)))) (q (q (q (w 0x203c26f86710dae 0x1b5a15fc26f0fe2 0x79c338828d143a 0xb8c1c082bf038e) (w 0x12741e683cb07a2 0x32c33d86a704de 0x197405c85d1134a 0xb4a15fc78707f6)) (q (w 0xfec21782a70576 0x172c4d2826f0f0e 0xafc20989e70172 0x1edc3108645059a) (w 0x1b7c372866f0dc2 0x1c4d2869f0196 0x1b9c2ec8a2512c6 0xfec2be826f116e))) (q (q (w 0x7a412a40078112 0xf9c10c807513f6 0x1fc2e2862f0bc6 0x17242f28199037e) (w 0x18040be832d0666 0xd5435b407f8b8a 0x1a0c03f41e98332 0x22a03fc32d03d2)) (q (w 0xf2c1e9821900ea 0x5f40f481bf00fe 0x1e1c19683330cba 0x178c4d280cb0332) (w 0x2e42e2862f0c02 0x131422e847c80ff 0x22c03f84128117 0x1a7c065819907f6))))))))) (q (q (q (q (q (q (q (q (w 0x17442e582c9134a 0x6643e4828d0172 0x9bc51288b7000e 0x258c17783fb0112) (w 0x176431086450dbe 0x1e043db86e70bce 0x10ba003c57d0dc2 0xfec1398949065e)) (q (w 0xa3c34c842e80ff 0x11dc085807f0113 0x1edc20b863b082a 0x176437086df0f0e) (w 0x1fe1fd857d0dce 0xe040f8824d07d1 0xd64026867f0382 0x282c40586250f96))) (q (q (w 0x224363819304e2 0x42c372866f00fe 0x105c31d841508ee 0x1b8436f87870f6e) (w 0x15f437386210bb2 0x20a404e404d87f6 0x159c13882db0456 0xa4414981ef03e6)) (q (w 0x1340008197002a 0x105420b863b08ee 0x1fc437385d90c42 0x15f437087b70dbe) (w 0x27bc217404d87f6 0x10442d583b51292 0x172430882870ac6 0x3341fd82890d8e)))) (q (q (q (w 0x282c502407f8172 0x3341fd86c70b96 0x1fc209808b8172 0x1bc437386210512) (w 0x1b843db86df0f0e 0x1fe02683fb0afa 0xaf44ea84630dad 0xfec05c8787085e)) (q (w 0x12c429c89dc813b 0x70617d85ba832f 0x8663a981e98e8e 0x9562d5822b8b12) (w 0x10ba143c4970516 0xb6c3ec828986be 0xed4143828d059e 0x170404e833b073a))) (q (q (w 0x18844d286610cd6 0x1e1c37886e70bb2 0x1fc05c80cd0dc2 0x10441fd857d0dbe) (w 0x1464268409d809a 0x118c36b85ab0956 0x162c3c9428787f6 0x282c066880b0c4a)) (q (w 0x95215dc3fb0f0e 0x1c1c14382bb076a 0x1edc08586f1092e 0x17040c883270dc2) (w 0x18843c386c70516 0x1fc208809d0dce 0x1341fd857d0dbe 0x2761778963000e))))) (q (q (q (q (w 0xfec4d28a0b0745 0x8b40c0815e84ab 0x16343e5812f049a 0xd40f886310dae) (w 0x10bc019803706ba 0xe8c30285fb0f0e 0x281431286a1093a 0x1b7c37385ff0c42)) (q (w 0x11dc22e83fb0afa 0x64c12a85c11416 0x104c22e84770116 0x13405c807f013a) (w 0x1b9c310896305de 0x1c08586df0f0e 0xfec2be86e10f6e 0x1b5c28e8672806b))) (q (q (w 0x10bc4e484ad11ae 0x95440f83a108c6 0xee406680b90116 0xd40cc88d50d8e) (w 0x18844b182ef07f6 0x1e043db86e70bb2 0x15f436f87870dc2 0x18ec0444035800e)) (q (w 0x42c3c38415082e 0x176451286e10f6e 0x15f413786df0dce 0x71c26f404d87f6) (w 0x203c116808e80ff 0x64c03a81a1037e 0x1d62e285e304de 0x163403a85a30519)))) (q (q (q (w 0x5f403f86710dae 0xf4424d837d0b82 0x28141e683cb07a6 0x1884322841108ee) (w 0x1b9433787f10bce 0x1b7c37087b70216 0x171430085cb134a 0x9bc45b804d0172)) (q (w 0x1b9c2ec8a2507f6 0x191433d40758afa 0x289405c85d10f6e 0x1344d286e70bb2) (w 0xfec36f826f116e 0x8da044c57d0dc2 0x7ac0f381a11146 0x191424b828d0326))) (q (q (w 0xf441e9826f0bb2 0x203c11681ec8117 0xa2c16d862b037e 0x1b5c2c4858d0116) (w 0xcec1c0807f0ce2 0xe741e683cb07a2 0x104c32e80890dd6 0x26942e8866100ea)) (q (w 0x258c177804d0172 0x1fc43c386210c8a 0x1edc00386e50cde 0x1b9c2ec8a250dc2) (w 0x15f413788b70dbe 0x203a026c03507f6 0x18ac0df86b7045a 0x2e416782db0ba2)))))) (q (q (q (q (q (w 0x1340cc87c9051a 0xd41378a25116e 0x191431085d9000e 0x1e1fd857d0dce) (w 0x10bc3f6837b0345 0xac2026c33b006b 0x1d63a187030d1e 0x1d603a887302fd)) (q (w 0x11c423e814b062e 0x6f40f986290d3a 0x9e416082b903de 0xc00e8015002e) (w 0x185432c804d0022 0x9b431686230c1a 0x1b9c2fe86210f0e 0x105420b83b30c76))) (q (q (w 0xfec2be86e10f6e 0xe1fd87871416 0x1b2a026c60d0ba9 0x18b419d83cd0796) (w 0x4363804d0cbe 0x18ec1d98003000a 0x1edc3378415082e 0x1b9c37086e50c42)) (q (w 0xbbc3c383fb0afa 0xe4b0800712c6 0x23ba044c1270b9d 0x70c127824b0252) (w 0x5c1fe81ef03e6 0x2242e9801d002a 0x1854350849d02de 0x18b431283a3142e)))) (q (q (q (w 0x27fc37740178766 0xbbc23880170936 0x17f431086e5000e 0x258c31d80030dce) (w 0x1b843db8415082e 0x10ba00bc3fb0afa 0x282c405808b86b2 0x9ec3a7409d8002)) (q (w 0x6f403a88e70e82 0x4400e801503de 0x1a8424e80890ba6 0x11c431283a3142e) (w 0x10541d9809d002e 0x1b843db84170c76 0x1b7c3c380030dca 0x1c2be86e70c42))) (q (q (w 0xe1fd82ef12c6 0x11c4001849b0ec9 0x15f437087b7082a 0x1c4b182ef07f6) (w 0x1d043fc874e8007 0x126c04e88068023 0x185401a40178932 0x27440580358c1a)) (q (w 0x126424d801b0d66 0x22648885e080eb 0x22205cc3dd0aad 0x460568011092e) (w 0x2261fd8995085d 0xd2093c5210e09 0x6c194809d0c5a 0xd600d880b07f6))))) (q (q (q (q (w 0x258a094c56d0995 0xe00180070022 0x71c13b832f13c5 0x126c41c86ab085e) (w 0x13fc265401187f6 0x7400a81ee825f 0x272200ac8f10ba6 0x104a0a5c01b057a)) (q (w 0x7140e3814b12ee 0x19141758839114e 0x10bc37087b70dce 0xfec2be86df0f0e) (w 0x1d4c29788c282fb 0x86c24b817d0eda 0x5f63b984990936 0x7140bfc03306f1))) (q (q (w 0x7140bf842e8303 0xd7a0bfc6090b92 0x60400a8657038e 0x244c19d860f0cb2) (w 0x22fc3d541a1873e 0x1fb4390876f0387 0x191424b83fb0342 0x1b843db86e70c42)) (q (w 0x6c2be86df0f0e 0x7ae1fd896e83cf 0x79e003896303ce 0x71c3ef832906bd) (w 0x19a400288f1085e 0x127435086a302fe 0x1c4b183fb03ce 0x1e1c37386210c8a)))) (q (q (q (w 0x282c00d857d0dbe 0x15f436f878707f6 0x258c001817d0436 0x1edc0a6841283cf) (w 0x79c1fd857d0dc2 0x12c4097414d8ee6 0x94410688c8825f 0x281c13a860b11a6)) (q (w 0xaf445b86c70302 0xfec0bf86650296 0x1e1c37386210c8a 0x5320c0c01b0dbe) (w 0x1b5a0f3c1e50b3e 0x9d422f41ed84ea 0x1cdc189873c83df 0x237c36b41f38e36))) (q (q (w 0x159c11a82a2846f 0x71c03f84dd0a6e 0x23c447a80ce8497 0x27c11b88a6849b) (w 0x6c00a85d3037e 0x1e1c04540158ca2 0x12bc02686d68117 0x22c19d86590cbe)) (q (w 0x1e1c36380050036 0x1342318034809b 0x1c4b183fb1416 0x1e1c373862103ca) (w 0x185a026c57d0dbe 0x27c21786d706f6 0x79400383fb0112 0x1b7c3c386e70c42))))))) (q (q (q (q (q (q (w 0x1b5a044c01b0afa 0xcec04f8659095e 0xd423180891196 0xc003896307f6) (w 0x1edc373862103ca 0x15f436f87870dc2 0x258c505804d0036 0xfec2be86df0f0e)) (q (w 0x25e4503842e806b 0x19a4144804d8d8e 0x127435086a30c12 0xd41ce839f0652) (w 0x794003896307f6 0x1b7c3c386e70c42 0x57a01ac01b0afa 0x1cea044c143028e))) (q (q (w 0x1b1c0c8808b853a 0x8ac36b4143815a 0xd7c04f86650cc6 0xca40a1842f0296) (w 0xd424d849900ea 0x18844b1849707f6 0x15f436f87870dce 0x188a01ac1e5000e)) (q (w 0x406785ed1416 0x1f7a000c787000a 0x1e1c03ac42f079a 0xec4444868e8287) (w 0x1d0c381871504f6 0x233c0c588688297 0x15c39d87070296 0x1e1c0d1842f13c6)))) (q (q (q (w 0x4c00c83fc8297 0x281430586130296 0x11dc00081430936 0xd4209847b08ba) (w 0x1b8436f86210f6e 0xfec001857d0dce 0x258c24b8049000e 0xd640d0400183ca)) (q (w 0x258c1fd809d085e 0x188432281e5000e 0x1e1c37087b70dce 0x842001c57d0dbe) (w 0x18ac16f85ab042e 0x10bc0468379037e 0x181c23186d704ea 0x17142e886710746))) (q (q (w 0x1bc44b180030ba6 0x188436f87870dc2 0x794003857d0dce 0xfec05b8a0b07f6) (w 0x15f436f878712c6 0x6600d84110002 0x80c15b851f0b55 0x18c432886c905e2)) (q (w 0x1f7c23186d70ce2 0x27c47888a7037e 0x10bc1e68003128a 0x1c4b183fb0032) (w 0x1b9c32281e50092 0x1b7c3c386e10de2 0x6c20880010afa 0x52001c1e70ee6))))) (q (q (q (q (w 0x18243318669009a 0x127435086a30d4e 0xe7c194801b0f0e 0x258c1fd8003073a) (w 0x191436f81e5000e 0x42be86e70c42 0x27c45286d68007 0x1acc00b86770033)) (q (w 0x6c3738645092e 0x1b7c3c3800312c6 0x6e1fd80010afa 0x199445286630dad) (w 0x604002809f06be 0x126c3738645092e 0x258c00d83290932 0x1b7c3c38003085e))) (q (q (w 0x1c1fd80010afa 0x11dc3b9400383ca 0x79c4b1845d0fbe 0x1b843db80030826) (w 0x258c50583fb0afa 0xfec2be86df0f0e 0xd62c681ec8037 0x4c4e3897d0705)) (q (w 0x13400c80ce809b 0x6fc4f180350c56 0x18c433e824d038a 0x281435986230bde) (w 0x5f4217847b08ee 0x124003801b0936 0x1b9c3108645092e 0x1b9433786df0f0e)))) (q (q (q (w 0x1edc001841308ba 0xfec000857d0dc2 0x1c12000c1e512c6 0x1fe43a140038f52) (w 0x6e46787468033 0x125c003873b0032 0x6605681e512c6 0x1cea026c1890e2d)) (q (w 0xf44125408d8142 0x68424e407f80fe 0x1a8403f83cd06ae 0x104c4b1817f0d9a) (w 0x188447a894508f6 0x17740f280070092 0x23c436f87870fe2 0x1b9c3228001038e))) (q (q (w 0x15f437087b70032 0x16c047407f87f6 0xeb41db815b02ba 0x5c15487ed085e) (w 0x179c2fe896307f6 0x12431088f5128a 0x1fc42ee81e5000e 0x71c47886df0f0e)) (q (w 0x1fc2be86e70c8a 0x23d44a2847b0826 0x640e388f10bba 0x794024800707f6) (w 0x1b9c31086450002 0x1fc43c386e10f6e 0x79c3b9857d0dbe 0x5e093873a8003)))))) (q (q (q (q (q (w 0x217c3a9804d10d1 0x42be86e10f6e 0x86c0f280490e0a 0x7940a685c10002) (w 0x6600d87528003 0x224217822d140d 0x199c2e5807d13fa 0x6e33a87df0f96)) (q (w 0x16e4b184970031 0x1cea03ec21305c1 0x16a03fc7050dda 0xadc2d5405b8b82) (w 0x194400a82f1096e 0x278c4fc849908c6 0x23c445381bf038e 0x188432286df000a))) (q (q (w 0x105446a86f10dce 0x1b843db8413103e 0xfec000805b1316 0x7c200ac963079a) (w 0x9d41548195075e 0x22dc0e286c70066 0x5406789450bde 0x10542098337085e)) (q (w 0x794024800707f6 0x1edc37386210c8a 0x262c36f87870dc2 0x1f7a00ac00100b6) (w 0x1fa044c7cb05da 0x12400384b508e2 0x56000801503ca 0x1c6431381bf10ad)))) (q (q (q (w 0x12dc28e803500ff 0x262c37386210dbe 0x188403f409d8b96 0x1fe2e5898b0dce) (w 0x1fc2b082df0b55 0x1b1c04e82d10982 0x1bc43c086e70c42 0x262c36f87870dc2)) (q (w 0xaa4119808e80ff 0x5241f381bf11a6 0x19d423185ab028e 0x1b9c2f386210c8a) (w 0x235434086f1097a 0xd42e5862712c6 0x1fc0ca86df0972 0x104c43280b70192))) (q (q (w 0x262c37087b7103e 0x794024801508f6 0x282c02d800107f6 0xfec36f878712c6) (w 0x22ea047c0011316 0x7c4469801b0932 0x158c1e680330b56 0x22dc0e2842f0552)) (q (w 0x12e425e8035011e 0x2dc064807f032a 0x11ec432881f0826 0x1244b183fb002a) (w 0x17fc310864503ca 0x235437887b70dce 0x1b7c3f887870dc2 0x1704000805b1316))))) (q (q (q (q (w 0x794003808c802b 0x1b843db8415015a 0x1d0200dc3fb0afa 0xc18f403583e6) (w 0xf344f184990ea6 0x229c21781c705ca 0x161fd800511e2 0x71c0f782150551)) (q (w 0x16e3f884ad10c6 0xc37486d90e45 0xfec02d8753006a 0x1b7c25a849703ca) (w 0xd64c586e70c8a 0xd424d84990ce9 0xd202dc3330c9a 0x2242f584990c96))) (q (q (w 0x6541e68a07045a 0x27f421782750552 0x172c45b81c50d8e 0x1fc4310805b0cce) (w 0x104c1998337000a 0xfec37087b7103e 0x1b9c32286df0f0e 0x5400d80011316)) (q (w 0x7940248963000e 0x1423884d8800b 0x66c5104005802a 0x12b448a89fd11d6) (w 0x1edc373864507f6 0x1b7c3f886e10f02 0x1dca00dc0011316 0x24443a34035802a)))) (q (q (q (w 0x16e4b18497006a 0x1f7c4f181c51071 0x16c37386450036 0x1edc2098333103e) (w 0xfec002857d0dc2 0x1fe4b183cd0002 0xba417382070d45 0x159c35582a5093a)) (q (w 0x285c26288eb032a 0x191400a800107f6 0x1b843c087b70dce 0x117402d80050afa) (w 0x70c390401592c6 0x1e1c03f842e8113 0x1fe1fd857d0dbe 0x71c4fe88f11289))) (q (q (w 0x1dbc2a18804811b 0x1e8c24683ab011a 0xf0c247408d8e2e 0x116c04681410f46) (w 0x124003840f00fe 0x1b9c3228963092e 0xd402d86df0fe2 0x1edc2098337082a)) (q (w 0xfec0f2857d0dc2 0x125c04440018002 0x11d40088416800f 0x5445381c508f2) (w 0xfec24d82eb1072 0x1b843db86e70c8a 0x142be86df0f0e 0x258c000845d00b6)))))))) (q (q (q (q (q (q (q (w 0x14003876e800b 0xd4000845d0036 0x1c02000c96300b6 0xe8a002c00105de) (w 0x104c0598333141e 0x1e1fd8419082a 0x463a588cf0ead 0x1c0c37f80030db1)) (q (w 0x6e38e88ec802b 0xd613d830b0559 0x1e1c209833300e9 0x15f437086df0f6e) (w 0x8140e7404987f6 0xd742e881590c2a 0x16e25682fd09b6 0x814118889502b1))) (q (q (w 0x283c369805b0a6e 0x1fc420c8415013e 0x1b8436f87b70cf2 0x1e1c256800107f6) (w 0x16e142857d0dbe 0x1c7c3a1884f0069 0x118c02d80110036 0x125c00080490742)) (q (w 0xa843274011802a 0x16ac28e81650c56 0x174413a864700fa 0x12b41ae86790b8a) (w 0x1fda00dc6f10f02 0x454154816b05ca 0x6c50f8031006e 0x17e432282850ee6)))) (q (q (q (w 0x10bc20c87f10dce 0x2cc05f86df0f0e 0x1edc2098333082a 0x1d4c1fd857d0dc2) (w 0xccc1e687df08c6 0x1edc3c38413085e 0x542be86e10dbe 0x4600283fb0022)) (q (w 0x9ec12381a51045 0x207c0038334802b 0x1b8436f87b70f0e 0x64003c3fb0afa) (w 0x126424d84970e0a 0x6e438d40118022 0x16a44d7401b8e22 0x461fd80110e0a))) (q (q (w 0x44086800310d1 0xd613788b68007 0x2692001c0030ea5 0x43964049806a) (w 0x248c2a081e280b7 0xbc20687fb1042 0x1d742e980730a2e 0x1edc46a881f0746)) (q (w 0x1f52017c267096a 0x99c0398517081a 0x14e4283892680eb 0x1d43ae87ed0ede) (w 0x1a4403ac42f06a6 0x32405b8015005e 0x21a402d83fb009a 0x1e1c03a40158ee6))))) (q (q (q (q (w 0x541fd84150d0a 0xd4393401580b6 0xe8c38789a51386 0x1edc46a84150216) (w 0x1cd4392857d0dc2 0x42a017c00107f6 0xfec39d804d0fde 0x1f63d287ec80eb)) (q (w 0xbc3b980750f89 0x126c24c8497002a 0xe3a980110006 0x1db2008c1850e2d) (w 0xbe056801592d2 0xfec4d78003000a 0x1fe29382f680eb 0x1d4044c5a90e09))) (q (q (w 0x13203ac3fb135e 0x99c192873b0196 0x1d402d802f011b 0x69c4c940038006) (w 0xc4d7402f8a1e 0x2282001c75307f6 0x164c0f440758fca 0x44426801a811f)) (q (w 0x1a008c0bf015a 0x23c008849b0932 0x1e2cf84970e16 0x1c008c0c50e09) (w 0x16a2001c00313b2 0x26bc0568705002a 0xe001800507f6 0x232002c8c10f9d)))) (q (q (q (w 0x16c4d780ad138a 0x1ed2001c00307f6 0xc344af40079266 0x16e25684c08037) (w 0x2472046c27d061d 0xa5c14e808d034a 0xc3a9408f8ff2 0x1261fd80488007)) (q (w 0x272c2e98033085d 0x10ba04ec3fb0166 0xbac41c88a7108a 0x1dca04fc7df0746) (w 0x82a059c0030b82 0x1c39040b7860a 0x125c003c8bf0b26 0x126400340c98936))) (q (q (w 0x19143c380c9013e 0x2842be86e70dbe 0xc24b83fb015a 0x26bc19983370166) (w 0x12b4261409f87f6 0x27c3f784128143 0x250c397409f87f6 0x1edc20a80ad002a)) (q (w 0xfec04f857d0dc2 0x1dba00ac0b30002 0xf4417e809f919a 0x27a064c497079a) (w 0x1f7c2318679095a 0x2cc35584970192 0x1a9c10086df0fe2 0x1b843db84150092)))))) (q (q (q (q (q (w 0x1d1c13786ab07f6 0xc2be86e70c8a 0x21ec00a873b0eda 0x16ca001c0b30b26) (w 0x14fc29587c3090a 0x105406587170fca 0x1cec2be86e10f6e 0xc1fd88050fb6)) (q (w 0xe24b80b3002a 0xfec3ef83cd12dd 0x56001847708ba 0x1be406180310ba5) (w 0x74204fc111022a 0x172c06180b3825a 0x56c45382a9006e 0x17e43db8787013e))) (q (q (w 0x1b8436f86e50c8a 0x40f5857d0dce 0xe8c33a87470e0a 0xc22e84770936) (w 0xa00ac773002a 0x5600a85930fe6 0x136201bc47b09b1 0x27e23887eb0b82)) (q (w 0x1f14064c5c10ea5 0x1c5c04f87a30ee6 0xdc000872d08e2 0x5600a800308e2) (w 0x6f40eb886d0edd 0xc2c1e683d1055a 0x6201bc7210fbe 0x1e1c04e4019853e)))) (q (q (q (w 0x30c37386df0bf2 0xe8c00c8a090afa 0xfec23b80370936 0x9ec001845d092e) (w 0x1c14000872d002a 0x66001847109b2 0x6940d4868f1125 0x1cb400c80379046)) (q (w 0x5639d80150002 0xcb419b803300b9 0x744217811302e2 0x28143ef85df0222) (w 0xfec20b847708ba 0x17e43db87871416 0x15f437386e10dbe 0xa141fd87050112))) (q (q (w 0x660018001002a 0x1cb2019c5c10fd5 0x6401980010f8a 0x324001847b0e2e) (w 0x964130820a8033 0x172c05788a68067 0x1241488417003a 0x1b941fd803504de)) (q (w 0x1edc37385d90c8a 0x15f2024c5fb0dc2 0x125c324405d81de 0x2cc02e895d0ee6) (w 0x19142fc87b70f0e 0x1b9c37086df0dca 0x438280890afa 0x17600c8015050a))))) (q (q (q (q (w 0x27fc4758881136d 0x1b843c087b70b26 0x11c41fd8a170afa 0x192424d800308ba) (w 0x22624b80190ee6 0xc64138822f0f95 0xb944b5804f0ede 0x17643f8876d0a72)) (q (w 0x1e9c40287db0caa 0x5bc2be86e70dbe 0x11e4352875305aa 0x192424d80890196) (w 0x117423884970e8e 0x643b980150006 0x1a9c4d28416809f 0x11743ef849d0766))) (q (q (w 0x1a7c024869a8113 0xd422e808913ce 0x12637087b707f6 0x1aac3a987eb0f89) (w 0x191413787170092 0x126c33a40498dce 0x1f142e787a90b96 0x105c3a9801d028a)) (q (w 0x11e44b587c9051e 0x17643db80490196 0x9bc37386e10dca 0x1cb4027857d006a) (w 0x41fd801900ba 0x600a800308ba 0x1c0a001c1ab1045 0x44b140158e16)))) (q (q (q (w 0x6617d87ce8003 0xdd41ed83dd0b6d 0x20ec1f084a8806b 0x9ec3e640498fb6) (w 0x128425383aa809f 0x1c8400389b100bb 0x7600e8a14800f 0x1562044c5430755)) (q (w 0x276283853904c2 0x27e18e890d10a5 0x267c288825703fd 0x3fc00740af8356) (w 0x148c09440b381f6 0x1c12061c4950a1e 0x138a067c717017e 0x1f440f40ef8a7a))) (q (q (w 0x143c266407d87f6 0x36c14e40fb8a46 0x133401489b4824f 0x6941054029899e) (w 0x4a614b829d04fa 0x1ed2096c4bf0825 0x43b841419256 0x5162d2892e8287)) (q (w 0x51e292833f09a5 0x1a420a4c3db1009 0x12b403e87ed028a 0x1edc459407d87f6) (w 0xfec3f686530d22 0xdd20a2c4ad065a 0x52e1cb839b07aa 0x26b20a6c871001d))))))) (q (q (q (q (q (w 0xc1c15a415985d6 0x5760b9811082b7 0x1dba0afc5270abd 0x21843b641658256) (w 0xd741ad880682fb 0x606356877c82ff 0x20ea0c2c52b0415 0x219a0c4c545061a)) (q (w 0xcc1ec418b88e2 0x65628785231236 0xa4a077c0ef0415 0x1f743db86f3003a) (w 0x99c295809e803b 0x1c60388a18813f 0x4b20d0c5f10221 0x1a442c487b70f02))) (q (q (w 0xcb41fd87ed028a 0x14d4402412d895a 0x1fcc4334145892e 0x18843f883388347) (w 0x66426086bd0d6a 0x11520dcc26f095a 0x153c44d41c386ee 0x73e2aa87fc838b)) (q (w 0x1e8c24784651299 0x73c2c987bd1362 0x5420785810f7a 0x157a00ac7530b3e) (w 0x24dc2c041cf84c6 0x434215840f0b06 0x28c1584015802a 0x78e2b3868883a3)))) (q (q (q (w 0x79e15687c7129d 0x105a0f4c53b09c9 0x17643db88250976 0xfec3be86970d22) (w 0x14ac17a41eb818a 0x15720f6c5af063a 0x26f41ff41ef8a76 0x11941d541f1819a)) (q (w 0x8061df834a83e7 0x33419b81e303e1 0xd140da84ce819b 0x1cb427c876c83c7) (w 0x6b410084ca83e3 0x80625880fb0a46 0x171c35d819b0671 0x12b431f86410f02))) (q (q (w 0x71c153826f0332 0x13c4000419b84de 0x1a344e886848407 0x18d41494205882a) (w 0x15642ca8088840f 0x132c10e83bf10f6 0x148c25884cd1346 0x13e427987550eae)) (q (w 0x7a2044c4e903ca 0x8043ab41e986c6 0xddc27b84f10eaa 0x806044872909d2) (w 0xb944d683030e85 0x1cdc44088dd092e 0x1ca438180730b26 0x410087510112))))) (q (q (q (w 0x152c20780150eb2 0x84643d87548403 0x164c100875709d6 0x152c00a87590002) (w 0x276295809c8403 0x125c0f58743134e 0x13ac3ab88810a72 0x164c04487290e6e)) (q (w 0x152c00a87590002 0x152c2c982110402 0x87c20f877e8113 0x76428484e50aa2) (w 0x37c068800f06d2 0x1c0c03987c10252 0x7d437a41eb8e52 0xfac29d81e90aba))) (q (w 0x1c542b587c30756 0xfac0f741f5817e 0xfbc294855e83df 0x165c01981ef0756) (w 0x2018b2a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,125906363785385),(2,16980123817),(3,2072606),(5,8412688192242479177875),(8,83568588398613),(10,1139547600761561152),(11,29690303856664),(12,12953510057),(13,14899601567),(14,69288037731723697356571476103392280582),(15,7674638256168252850309),(20,70126147164364328548991125),(23,125907236135081),(24,12618969110134265028615),(25,12483698857),(26,1126026365042745478),(27,100617462030489),(31,869295345343062151),(36,1139530566855016606),(38,106113677860892),(39,824258248953741447),(45,13134568226422474448932),(46,14966947999),(56,315820256148460409418912161107197832716433),(58,14899667116),(62,309516445693139239664316129348),(63,130307497402559),(68,1139509667610402880),(69,11007066164),(70,76472749309785218502516894),(71,9335052405979573723284),(74,310372082434174708282176697775766365151372),(75,120411020517574),(77,7563957791726800871560),(78,139103724478633),(79,1139541010806137001),(80,13134550211474074664996),(85,959366236768223379),(87,8449514115399096279176),(89,100615985488004),(91,105015038804127),(92,1062977069368598727),(93,1823973793681547270),(97,1139536614571671721),(100,12885926009),(102,257522056942888127180096962565),(103,85772108210197),(116,117110270763165),(119,8560329705972452130982),(121,100617461948569),(125,1139536614974103716),(130,7969961830873688367239),(132,963870386419859607),(133,12544348966810663952413),(135,27808430103891370167140360),(147,99516809453721),(148,99517480640660),(149,2040039),(150,626429095750196590038491930677),(151,129757876101316),(152,6678442018044948668556),(153,815247201609703581),(155,9224371956933029240979),(158,8043649699386536173714),(160,14899576991),(161,136346421878869),(162,16979451999),(163,1044961021390299300),(164,139104194519239),(165,574473699433001609407595872390),(166,896316943107244164),(168,67405731727066671241920652),(169,990878240020201493),(172,28412966877254317213392927),(173,6752310067929776644246),(174,1261043631872221204),(175,1044961021591421101),(178,2039910),(190,2039908),(191,31133160660864922755940356),(192,3468379745758382317618),(194,139104127238318),(196,139103724495007),(197,995347200534552596),(202,139103590539433),(203,15504023718),(205,31435871794169838010015785),(206,5030609574689117785028225318191240),(208,226501543010324),(209,9335178452886761414676),(220,267426484357436292723412115460),(224,137453853221047),(225,1121513969187749961),(226,15637946545),(231,1062977069368484013),(232,824256599484965011),(233,127006881996969),(241,8560320698774204096645),(243,8486371573100363268264),(244,1044962121036144806),(245,42041541457723226006140883179810390040),(246,1139548157631660191),(247,1044962121036144816),(248,125355600846953),(249,122610379243724),(250,344404307621601815959695727939975863541781),(256,9335183032362355728553),(257,544992185599828041),(258,2231322579063089544568692460011540),(259,1265544484197007380),(268,137453852164150),(284,1035925232349929606),(285,1071986467646464175),(286,137451705606319),(287,100617462079638),(288,53199193175658590463164552),(301,12953567407),(341,257522661221316976362241056806),(379,12953575596),(391,9335052405979909374110),(394,84930876043463644256976904),(405,107599010100150317097787465),(414,7969952819276588228756),(422,576945348160505239364827390100),(423,1026937276696404133),(432,1031442526463713481),(440,963883583378350217),(511,11363649242107861958661),(513,1535760461839237140),(518,8560158544446727987336),(529,990910679572709523),(531,8449599694789079015572),(534,1540281106178916383),(540,999919528296767638),(547,16711868617),(553,16711753881),(554,1121513969188143256),(575,104465887043750),(584,138553297895580),(586,139105000005852),(612,108202919607636520111628361),(650,2039977),(653,215511728767022),(663,16980418733),(677,2072769),(693,16980336797),(706,136904768659657),(707,16711876809),(711,2072676),(734,13893091487),(739,3481897),(740,216055242866692),(741,218254266122244),(742,1139540463667945636),(747,3514711),(748,3547445),(749,11363649242107862130708),(756,1860038328989442086),(763,3514649),(764,3547417),(769,98967322140813),(780,257522057164172478927826354196),(781,31133566403654604560826376),(782,257506036793989633953746812936),(783,31433842382079912250122248),(784,3547433),(786,216060075294796),(789,222105241501740),(794,2531609),(798,62870636653085369849487502),(802,3547447),(810,3547457),(813,3468379745756368805908),(822,3481929),(835,279256165937225748),(836,257522057164249056065618214932),(837,267426484283608800526548410404),(839,100615582834820),(841,3800484194429417627686),(842,1607802660835196936),(852,8449581680390435315848),(853,1396151622304153631),(855,59152755433121046056936124568792580132),(856,129757875667113),(860,3481957),(863,2941225),(864,1121524414547656776),(865,12953510048),(866,2941239),(872,1040457420756091049),(874,16845807764),(877,12148162693),(878,125356876406952),(881,24093073512),(884,9335079428127093751968),(890,12148047893),(905,100617461932185),(932,1387177408666705956),(941,69520245214845787398537369),(957,104465887043734),(960,3416421),(961,3468379737510031597576),(962,972895731106570441),(963,3383639),(964,108210298305266001851637798),(965,3383607),(966,2287643984012358393864),(967,16711868629),(968,15973728467),(970,188022797295667),(971,170428463505461),(972,16980287693),(973,3800443658184346378260),(974,7969952822025367494789),(975,11363464594523139842073),(976,136903761535048),(977,2072796),(982,119307279958088),(983,119307279974472),(984,11474329710398745780265),(985,107598235323379625314820132),(987,3416405),(988,8707894651363880632489),(989,1139528917520589001),(990,2072812),(991,125352446599271),(992,127005338443912),(993,16980222109),(994,12953395360),(999,12953567401),(1000,968384434159108228),(1001,106114684543129),(1003,13134550210372348305444),(1005,16980361406),(1006,3416373),(1008,25692699239112873404039188),(1009,16980287645),(1010,12819292332),(1011,3514709),(1012,1044941227764777096),(1013,88521223381056),(1014,1540287703248683081),(1016,3383655),(1017,16980590685),(1018,1139536064815734952),(1019,106115624149152),(1020,12282405012),(1021,905329639316308104),(1022,106114684526745),(1023,2531625),(1024,8560320698775009566884),(1025,1387154318989631508),(1026,16980492510),(1028,137454927200319),(1030,100617461989524),(1031,1396149973036736550),(1032,107598235332395619655786537),(1033,100617327853740),(1034,1139534965237235890),(1035,1040435979809603759),(1036,1044961022799618244),(1037,16845750444),(1038,3210102802481504731174),(1041,12282405028),(1043,990912328638914717),(1045,180871810457608),(1046,9335097462319832539309),(1047,881516070503235676836121051156),(1048,12751593567),(1049,154487222845510),(1050,15975263202941212065817),(1051,1126004372998119578),(1053,16980492478),(1054,1265540635704983572),(1055,16020111946448387969286152),(1056,170427993727014),(1057,8560320698775009263749),(1059,89464237222577360865640456),(1060,8449599696438547423365),(1061,89464237222577360865640473),(1064,36573843430019112808931369),(1066,999917878962200726),(1068,1130522268155822230),(1069,130857454641328),(1070,15237506058024617959494),(1072,2040037),(1073,13208364209366676987945),(1075,423388948346871828),(1076,1581216),(1077,31435871780660140451610662),(1079,544992731664162824),(1081,106115154460838),(1082,12147826821),(1083,1035937876733272169),(1084,819750800968704151),(1085,16980590821),(1086,125355601207437),(1087,7969952822025031950489),(1088,16779108574),(1089,124806717800596),(1090,968391031027835033),(1091,108202919607636519171989542),(1093,16778772591),(1094,972895731307823254),(1095,139100503294127),(1096,106115154460822),(1097,100617462055062),(1099,13208332683068834390054),(1100,106115154485398),(1101,15973490865),(1102,15973466291),(1103,1071984270167023814),(1108,122609976590540),(1109,12618969110135272095799),(1110,16980345019),(1111,1139532216055480524),(1112,16980287694),(1116,1261030437799796743),(1118,106115691372716),(1119,2072749),(1122,139103120580767),(1123,999919528229519510),(1127,14899749047),(1128,13208337187766832357414),(1132,869295345343234198),(1133,4464580457792821952520),(1134,16980435134),(1136,127558852673712),(1137,100617462005910),(1138,4464580462741496823816),(1140,1139531664151838868),(1142,15503966398),(1145,108314043252870),(1146,10920940888539839766533),(1147,137454457438398),(1148,169876694179860),(1149,127007083511974),(1150,12953534641),(1151,544992731664162836),(1152,76170370389032406965518484),(1153,16980304079),(1154,12147916851),(1155,1139536062332706984),(1156,7637744768021773295756),(1157,14899749036),(1159,137453853139116),(1160,16980361399),(1163,127007351972033),(1164,14631444681),(1165,16980418747),(1167,16980361375),(1168,139103389237426),(1170,139104999653550),(1172,1616826354777866278),(1174,19647073881740212246355976),(1176,7969952822025031950483),(1178,16711852233),(1180,16711868569),(1181,15503728817),(1182,1044961021591658672),(1183,16980345005),(1184,905307647540011140),(1185,2072805),(1187,15504023750),(1189,1044961022799421613),(1191,8486358058452854882472),(1192,33249297426094277889024070),(1193,2040009),(1194,544992733207871526),(1195,1126026915805282482),(1196,1387141674270367764),(1197,2213848007115335213076),(1202,8117540287063193264261),(1203,1044962122311262409),(1204,125906229469332),(1205,11363577191111095369757),(1206,70126147096801536703266948),(1208,8449581680390569533588),(1209,170437120548914),(1210,16979976351),(1213,36875853429412795251048468),(1215,16711852185),(1216,8560262141533687939208),(1217,206716306792489),(1218,70126220906298579530875015),(1219,1062977069368484009),(1220,8449599694788474871961),(1221,206716307021865),(1222,1031441426146336915),(1223,127557242003632),(1224,1062977070777917636),(1225,1044961020786090148),(1227,106115154362518),(1229,117110136520857),(1230,815248850004713617),(1231,125906632220841),(1232,591805464962424588981524570308),(1235,139104194322604),(1236,12618969113984703643703),(1237,1860038328989499447),(1240,2072781),(1241,1031442526463664276),(1244,10330307299411780313096),(1245,1697890048424689700),(1247,169878237888550),(1248,13208413752811003355174),(1249,106115154288793),(1250,106115020169364),(1253,1261043631872221192),(1254,1004424227301474462),(1255,1139541563179376841),(1257,13909340484717529980966),(1259,1126030763625996460),(1261,1071983720075411495),(1263,89464348029142593159110664),(1264,7969952814327443906713),(1269,1697904892972613687),(1270,31131795439656287464644612),(1272,11363649245956354228265),(1273,1035941177416278159),(1274,12544240880419607224340),(1280,143617668984422448746939432964),(1281,1261030437329993735),(1284,4464580475935166504980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755763,get4 s2755763 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755763 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac2d881f50315 0x427487290402 0x1d5c1008881092e 0x13dc27587290ea2) (w 0x427484b509f2 0x22400a854b0eb2 0x14f41f585568317 0x246c2ca820b0756)) (q (w 0x132c19f852310f6 0x1d443ab84b1105a 0x148c27484fd09e6 0x7d62b6887a83d7) (w 0x7ac39481ab0b99 0x13a40c587550a46 0x542a587590002 0x16043b840158112))) (q (q (w 0x62429580b68113 0x1d8a05bc7bd11ba 0x22604485030a0a 0x269c06681b90e89) (w 0x1464295854708e2 0x6642c987bd0b62 0x13a4289875f0ec2 0x33604483fb0b02)) (q (w 0x33606689530e71 0x16ea02dc4ef00b5 0x269c3f2853f03e6 0x1ef42d8852b0a52) (w 0x66c3a641898b26 0x1ddc3bc84ef0312 0x22604480cd0e7e 0x222066c1790e2d)))) (q (q (q (w 0x254c39540899286 0x1a2a044c0890e66 0x146423884fb0332 0xfec2c987bd0b62) (w 0x218439d876d0112 0x140c09687308317 0x4b6392858109d2 0x62c09688610e5d)) (q (w 0x2312044c7710112 0x76c0ad412d80ba 0x62e0c9828c82b7 0x51a0c9c49f118d) (w 0x14140f441478a1a 0x7a627788108337 0x247a0f5c50512cd 0x100421641f3894a))) (q (q (w 0x23613d808c8403 0x13220dcc4ef0371 0x2714047421189da 0x84e02c8112811f) (w 0x253c483852f0fc9 0x4ac044827b111e 0x219c0a28204842b 0x13bc3f981c707f6)) (q (w 0x1d1c3b7858f0b26 0x51609582150e5a 0x512102c2eb0555 0x165c0c241458a2a) (w 0x13720c2c5b10b66 0x5143b8417f82fe 0x85636284dc828b 0x104c015847111d1))))) (q (q (q (q (w 0x85e207832706a2 0x86e43585671039 0x87e45f89750265 0x201424b89050301) (w 0xeac024853f05ca 0x33c2b587c3043e 0x33e3a380ad0856 0x25d40e382050e41)) (q (w 0x13a4492876f06ae 0x160436e812b0eba 0x164c1fd80cf08a6 0x241c3a380150e5a) (w 0x21840448771028a 0x2263b885150ee2 0x33e39684f30edd 0x250c04481f10001))) (q (q (w 0x237404e87e4828b 0x56402e8720813b 0x1d7424b8747139e 0x164c29c8881013a) (w 0x13a439d876d09ee 0x22400a81450002 0x6063df876e82b3 0x250c0ac80890002)) (q (w 0xf8423583aa82b3 0x22fc48889b1134e 0x9ec04e84b31242 0x220424b81a2813b) (w 0xd8c0ce41a38b26 0x45410b84a9008e 0x15ac3ae85f10d0a 0x1c5c27b89ab02e6)))) (q (q (q (w 0x2fc3b687470e42 0x15ec1fd840f0856 0x125c05681590002 0x563828089002a) (w 0x74c03983db06e1 0x2dc00a81290f82 0x5640a2842b1362 0xb942c98881015a)) (q (w 0x56404e81a311ba 0x2240008181028a 0x6ac0fa80fa802b 0x560a2801502b2) (w 0x1d82044c8ad0415 0x1dd204ec4f709d6 0x27604e875f09e2 0x3ee02c8199107d))) (q (q (w 0x51613988f90521 0xd2442180270851 0x12c4280880082b3 0x120424383aa833b) (w 0xb2c16c862a8347 0xffc19887d683a7 0x35c007419f833e 0x8161a383aa83eb)) (q (w 0x12a210bc3ad06fd 0x11210fc3a5074e 0x8ae1b684e707ca 0x34e06980e1001d) (w 0xa4a040c0810125 0x9bc4f840938ffe 0x14344c88970845b 0x1082117c5230682)))))) (q (q (q (q (q (w 0x2562119c481080e 0x255211bc1110c6a 0x91e13784f3038e 0xa3a125c0730ff5) (w 0x17c43ee87870f2a 0xab2126c1110be6 0x1e1c4d4424f8aee 0x15f437386df0c8a)) (q (w 0x94212ac2e504a3 0x1204044425789f2 0x1f944d380490a82 0x2264e9857c8093) (w 0x176a12cc1a50529 0x1af431085d911ea 0x13bc0cc81b900b6 0x1a4a0dcc1c704de))) (q (q (w 0x211a130c2ad037a 0x67a138c8970d7e 0x45a0cfc7dd0f02 0xb5405e8207840e) (w 0x6862f481a084f3 0x812143c82b0701 0x30e24a80c30b2a 0x207415385650429)) (q (w 0x45418a878c842b 0x86c2b482148513 0x154c04a818e8437 0x16bc0f689250a56) (w 0xa5c14e857110fa 0x160447e841d063a 0x1f8c37486dd0fea 0x1d4c430858312fe)))) (q (q (q (w 0x1e640968048812b 0x63e02c89ca8093 0x20ec402849704a9 0x22fc29f89a70e8e) (w 0x1e8c24083ab03e2 0x4520f6c7710f32 0x129c00d425582ee 0x7b64a181ec8037)) (q (w 0x13dc0c081ef0eb9 0x7b2145c76d09d2 0x8443ae4005800a 0x156436685170a6e) (w 0x7340e5852b0b92 0x203c019820b0ede 0x129c17283051102 0x2d4390801b0b7a))) (q (q (w 0x9bc4ac86ab018e 0xb5429f83c90b26 0x1fc437385d90c8a 0x22fc02440b58dbe) (w 0x1cc1f583988093 0x6043ae87ad06c6 0x31e3b684e909ee 0x1243a380b50af9)) (q (w 0x2d63a9842b0e76 0xbac1288497011d 0x38c01b80070e8e 0x1c5c1d580c7016a) (w 0x543d1848b0902 0x1e3cc87530eda 0xb5405e82370e8d 0x5e4215873b0092))))) (q (q (q (q (w 0x83431540378ea6 0xc642b382750d5e 0x1c8417586ab0402 0x5e4114801b03a6) (w 0xc405d81290792 0x17e43c08787022a 0x1b7c05686550c8a 0x15f447f86e70dc2)) (q (w 0x22fc4d3874702f2 0x1b6c007401b8a7e 0xb0c2ba81d90156 0x259c019819b0212) (w 0xa2c3ae80b711ba 0x6c27484f70302 0x14fc01b88bf134e 0x122c24087170756))) (q (q (w 0x1e6400387050f46 0x10ac3b680050ea6 0x30a002c77103da 0x7b400281950346) (w 0x71c1ab821a800b 0x6e05180ec800f 0x84a018c97f0009 0x9bc0cc80bd107a)) (q (w 0x145439680950e76 0xce3b6897f0e0a 0x7242f9819f0b91 0x2f40a28271022e) (w 0x16439d876f0332 0x254095816b0e0a 0x1454361897f0e5a 0x170c37b80330e8e)))) (q (q (q (w 0x142bd859f0ea6 0x52427240338eda 0x71c3b785030a76 0x1402c8289037a) (w 0x1cb201bc0310e0a 0x5e401b80498a2a 0x68c00280310e0a 0x9e2018c48b0e2e)) (q (w 0xa5a01bc1790332 0x1cec2c1827b083a 0x1cb43828059006e 0xc43a3851512fe) (w 0x1c5c3b680050066 0x21843ae87a30916 0xc60028935000a 0xc400284ed02c9))) (q (q (w 0x1612019c00502fa 0xc4019875d09d2 0x15a43f64005800a 0x1e1c1a988aa8063) (w 0x6f42f884e50f16 0x1a019c78d022a 0x1b042c0400789ea 0x1400a8766811f)) (q (w 0x25628281ee800b 0x2782055c25d0415 0x108205ac99b089e 0x25c205bc341089e) (w 0x8c428d40bb889e 0x30e10888970c4a 0x31e28883410729 0x10c2084c5111001))))))) (q (q (q (q (q (q (w 0x4a63c385e909ae 0x209a0a2c0e112d9 0xec1c84149880e 0x3fc15a41958736) (w 0x66e179883681ff 0x11fa07fc1dd01fd 0x6a4093419f83ae 0x18642b486888347)) (q (w 0x7260cc84fb065a 0x10520e5c53b113d 0xb1c47e41cd9006 0x6fc50041d3863a) (w 0x10a40a28420837f 0x3040df82a6828b 0x77a060c26f0162 0x6fe27184e10086))) (q (q (w 0x762b482730039 0x75e029817711b5 0x13820a4c4830291 0x4420efc54306d6) (w 0x21a009c1150026 0x65a0b3c16707c6 0x62a0cbc9470086 0xa0447e418b85b6)) (q (w 0x1fb423080c283db 0x1e043c387f10656 0xa1c2f985f10796 0x13b42568783022a) (w 0x15944fa40c386ae 0x13cc2be41158392 0x8061ea837283df 0x109208ac0c50229)))) (q (q (q (w 0x384212420d8886 0x9ec01f889881c3 0x13e07a804e807f 0x104a02fc05f0101) (w 0x2063db87810f66 0x10920e5c36b0395 0x71c4204211869a 0x86e28588188427)) (q (w 0x852114c9190735 0x83210ac1c706ae 0xae202802b004e 0xeaa106c81311b1) (w 0x53a12ec4890906 0xa4a054c0a30152 0x4fa138c0bd05ba 0x1024498413f88d2))) (q (q (w 0x3861a180e084eb 0x29601380a5001d 0x9e61d283a90925 0xc92140c00901d9) (w 0xc72143c269031a 0x25cc19041ed83da 0xa2e0e380888513 0x4ba148c3ef1279)) (q (w 0x12c2e5429d8a4a 0x6b4084404b80a2 0x426233888080a3 0x2502097c527025d) (w 0x128c402406d80da 0x72e27f81ca835b 0xa8621f811b086d 0xa8e14180fd0561))))) (q (q (q (q (w 0x31e0328365018d 0xab2140c00d0501 0x17a155c5bf0ae2 0x29c3fc405f87e2) (w 0x1fe4051877a814f 0x12c40538579058a 0x252c10540a784f6 0x76e05384b103b6)) (q (w 0x7460ed827b03a1 0x74407781b10535 0x9ec25880a703b6 0x78c014829a814f) (w 0x138c0ee800f036a 0x14e4053827b0962 0x6d4421800e81df 0x12c427181dd001e))) (q (q (w 0x29e29c80ef014e 0x29a077c40b1029 0x5cc38640a789fe 0x76e30183c683a3) (w 0x109421084830501 0xd0409741dd880e 0xa6e05e89b8825f 0x12c40d5802912d1)) (q (w 0x9140b340298a0e 0xa46286829082cf 0x852040c32d0101 0x76c0a3421589ea) (w 0x98c0af41db8a4a 0x167409c819a82bf 0xa7619f829c8337 0x17a158c2dd0f3d)))) (q (q (q (w 0x35c211405f80f6 0xad627d89de81af 0x187a15bc56d13b5 0x20d215cc05302f6) (w 0x4540e4868d0ace 0x20ba08ac0c50332 0x1e220e4c7b70f02 0x1b9c36f86450fe2)) (q (w 0xaee27981c703de 0x99c358807f0da1 0x166425085ba80ff 0xafe062865a857b) (w 0x1f3a160c9190725 0xf1429942c385ee 0x85c1c042c5844a 0x1b3436786250096))) (q (q (w 0x994055404b8a6e 0x25b401188008157 0x141c47042178ae6 0x5c443742c984ce) (w 0xf7c4f9405580aa 0x12c427f81be8597 0x267c39d41bf8a72 0xb3e1dd8492859b)) (q (w 0x1cea113c191044d 0x1e842c142d18daa 0xac431a829a85a7 0xac649a875c8537) (w 0x1f4216cc9530eb9 0x4de2cc849f026e 0xe4216dc49f0871 0x206c16342df86ca)))))) (q (q (q (q (q (w 0x2ba163c20b05ee 0x7b40f342e180e6 0x3a6074873a83cf 0xc743e7893b0471) (w 0x9ec17d803f10e6 0x143b541ed8e76 0xb8e2ec82708473 0x11ec05f8179021d)) (q (w 0x43e17c8816817f 0x1cea09fc13f029d 0xc340b44297852e 0x1e409940838106) (w 0x6b2041c083029e 0x17dc089414f8a86 0xb7434341698c86 0xd0c0a541ad817a))) (q (q (w 0x7e055801e8297 0x1cea055c1b10529 0xec10042e78dea 0xb2c03c863d0122) (w 0x113c1a081448123 0x150411d85b8828b 0x50625281408403 0x1cea06dc0db0e75)) (q (w 0x9fc39d423b8ef6 0xb2e18582bc84ff 0x1cea0d7c1af0e75 0xa5439d41a5834a) (w 0xa6614c873a852b 0x1cea071c0e30e75 0xa1407641318262 0x396072873a81db)))) (q (q (q (w 0x1cea06ac0d50e75 0x36439d40d181a2 0x37e06f873a81b3 0x1cea075c0eb0e75) (w 0x9ec39d41a98352 0x9f613e873a84f7 0x1cea0d5c1ab0e75 0x6d439d41b18362)) (q (w 0x6de14281b6836b 0x1cea0ddc2850375 0x208c39d42e9881a 0xbb6406873a85d7) (w 0x1cea177c8990e75 0x3cc39d42f190ea 0xbce43f873a81e7 0x1cea17ac8850e75))) (q (q (w 0x8fc39d42f99126 0xbf6441873a847f 0x1cea181c7f90e75 0x1e7439d400b8016) (w 0xc1e4c4873a860b 0x25b2186c8f30e75 0x267439d4313850a 0xc66389873a862b)) (q (w 0x1cea18fc8e30e75 0x2bc39d408d811a 0x4ce099873a815f 0x1cea001c0030e75) (w 0x78c39d4127824e 0x96612c873a83c7 0x1cea0cfc19f0e75 0x68c39d40b5816a))))) (q (q (q (q (w 0x6e142801a8347 0x1cea027c04f0e75 0xfc39d427584ea 0x29e053873a807f) (w 0x7720edc28503b5 0xa1414041dd850a 0x85e14282168503 0x1cea170c2e10e75)) (q (w 0x2ac39d40838106 0x51614281448157 0xa9a014c0290e75 0x24a4431416982d2) (w 0x9f42bc4285838e 0xbf426743258b36 0x1014220878485fb 0x166424f85b68653))) (q (q (w 0xcbe00a87728657 0x55219ac2831121 0x98c18e413f827e 0x90c44e426385f6) (w 0x22f410688d90566 0x1edc0e6420d84c6 0x143426541cd8fba 0xbba121c33f0a4a)) (q (w 0x143411442638d1e 0xace13f82968453 0x2ea177c7cf03cd 0x89401640bb81ba) (w 0x1aa2016c1b309a2 0x6ce4c6806d089e 0xeaa0a2c50d0289 0x6cc112c3bb07d6)))) (q (q (q (w 0xeaa0a2c145080e 0x1ee41cb83bd07aa 0x15cc22783410a22 0x6cc4c6806d080e) (w 0x894183406d828a 0x1b620381b300da 0xe6a0a2c5011309 0x113c2bf41b39282)) (q (w 0x26fc4ac42258a1a 0x1dc2183c26f038e 0x3243b94225844a 0xeac240824b0673) (w 0x3840d983eb0776 0x10c03680b7131a 0x113c031850d072e 0x1d1a19dc2250682))) (q (q (w 0x17043a98997060e 0x1dcc3b7871705ba 0x104021833b0e5a 0xeac0a283970902) (w 0x25c405680bb00c6 0x6cc1f580b70776 0x8944c680e10a1a 0xd04227806d05e6)) (q (w 0x113c03680e1001e 0x161c3b84041931a 0x1704137821880c7 0x1c5c37d87050536) (w 0x120423380630ee6 0xfd41f583ab08ca 0xe5c1c880470776 0x18e28680410682)))))))) (q (q (q (q (q (q (q (w 0x119c4b880a512ad 0x67414e8493080e 0xeaa036c27906ea 0xd841a087bb0466) (w 0x8e40368062814b 0x8410b897080c7 0x6da010c34100de 0x51c148821d03ee)) (q (w 0x6c42a84650926 0x2944d9850d0042 0x215200dc0630082 0xcaa036c9b30146) (w 0x3c01384d30a92 0xe6c167846500da 0x18c4d980a50036 0x124a00dc50d0682))) (q (q (w 0x25c411785730486 0xd0400d828103ba 0x564076401b8082 0x108421485730812) (w 0x143402083410036 0x1944c083aa8037 0x101c189800f0486 0x108442480d70ae6)) (q (w 0x18e00d850d0682 0xc4c00783eb018d 0x14341a084090756 0xeac1f582de80cb) (w 0x1940fa897080db 0x18c244848300da 0x1be1a0850d0036 0x120c03780210451)))) (q (q (q (w 0x14341a0801b00c6 0x6c13a800e8037 0xfbc0ca40218682 0x15cc182406380da) (w 0x18c010406d83c6 0x143400d806d0682 0x6c448583388043 0x1dc42db854909a6)) (q (w 0x119c23282330afe 0x3c0ca84070842 0x6c13a806d0042 0x75a00dc3410a1a) (w 0x1c5c37d872d019e 0x18e09485f08043 0x1c5a036c4070755 0x2b405e84270906))) (q (q (w 0x1d1a037c0410e0a 0x23fc2f880190252 0x17439081710222 0x2bc037890b092e) (w 0x17044a387530ede 0xe3c1c38341005e 0x1bec1d580410e0a 0x8e43b9876b07ea)) (q (w 0xfbc1f5806d0882 0x5c439040198036 0x14c01088db0292 0x8606786fb0e5a) (w 0x109c24182550e2d 0x1b9c2fc8021015a 0xe1c4a3876f03de 0x1bec39680530756))))) (q (q (q (q (w 0xfac036870507ea 0x64020801b07de 0x243c24b824c8033 0x82c16682370e8e) (w 0x1bec038872080a7 0x14c0b5817702da 0x1dac020870505ba 0x82c16682c90882)) (q (w 0x1434133855d0a82 0x6c3a98341005e 0x125c03188fe80a7 0x1d1c237816b0222) (w 0x120c0cd81390642 0xb3403780530e2e 0x15743b785410416 0x1d4c13382f70592))) (q (q (w 0x6428685c10b32 0x1dcc3b580410e0a 0xbc00d84410472 0x99c4c7402f8682) (w 0x1dcc28685c10ea6 0x14e00d84410472 0x17044c7889b0ea5 0x1dcc28680638a7e)) (q (w 0x1c600d84410472 0x14942e089870ea5 0x143401780530756 0x110411c87730032) (w 0x1940d5402f8036 0x101c400824300a2 0xbe286802f0ae6 0x1dbc12389d70e8d)))) (q (q (q (w 0xe540f583db07ba 0x85c12183ab005a 0x15cc203841b0626 0x6428683410ade) (w 0xb600d802f0e5a 0x1dbc12380750e8d 0x8c1ca83db06c6 0x14341a08527036e)) (q (w 0x146017872d0032 0xd0401180b90729 0x73c0db40238a1a 0x6428680510046) (w 0x1dcc01785c10ea6 0x8e00d84410472 0x7bc38b82e30dcd 0xa740ed876f0912))) (q (q (w 0x8e43b980190682 0x1c14017872d0882 0x6da028c0410036 0x120c21380e702be) (w 0x1b9c2ec82710e2e 0x64286876f03de 0xbc2e087530e5a 0x1dcc01680410e0a)) (q (w 0x1441d584410472 0x14e011801b0322 0x9c21384650211 0xeac029812f036e) (w 0xbc0c8802300a2 0xf401a4023805a 0x11c1348099072a 0x23fc089875302d6)))))) (q (q (q (q (q (w 0xaf439040279412 0x33c01087e5004e 0x1dbc0f786e70bf2 0xb400c806f0e5a) (w 0x134c29388010ada 0x91c3a3850d0682 0x1cb4011819d0ede 0x11040208705005e)) (q (w 0x1f942dc40198036 0x1d1c00c83ab0a7e 0x1dbc2b68527048e 0x6740a3880109a6) (w 0x1cb428683410046 0x90c1d54019805e 0x322010c56d0b32 0x110411c877303da))) (q (q (w 0xaa2011c0190036 0x191429a84971012 0x1b9c36f80890bd2 0x1dbc06781ef038e) (w 0x9fc2bc40278e5a 0x65c0f1806d001e 0x8401384b1053a 0x1434011874700e2)) (q (w 0xbc00d84410ed6 0x6c22687710032 0xc5403b89088033 0x860d4808a8037) (w 0xc32011c0c512b5 0xc3417a40278012 0xec446402d81c6 0x111407180f70246)))) (q (q (q (w 0x9a016c76b005a 0x204370402781be 0x127c160875d0afa 0x1db40f8890b086a) (w 0x22c0c881af0352 0x1dcc23d89390ee2 0x1343b380270a96 0x9e06f8123024a)) (q (w 0x22a017c1ff0e59 0xbc406f8027036a 0x204370898a804f 0x7c4434804d08f6) (w 0x6440da872d0eda 0x37c3b9808b0042 0x1ebc2a5844b0ee2 0xb43b58767004e))) (q (q (w 0x3c06882b28043 0x262c39640218042 0xbdc05582590eda 0x10543db86e103a6) (w 0x1dcc23d8297015a 0x15dc1fc83ab1362 0x10f442c843b0946 0x3dc16d813d009a)) (q (w 0x1d9c49c8771001a 0x87412d82c6804f 0x23f201ac571052a 0xc7401a81d304fa) (w 0xf62788850806b 0xf439681a503f1 0xd417282f70636 0xec021875d0ede))))) (q (q (q (q (w 0x9c1a9836706de 0x98c16d8747027a 0x1dc407b8009001a 0xb43b580211272) (w 0x22c0d282f6804f 0x15c0e388e4806b 0x1bec01a803b8e5a 0xd60458191031a)) (q (w 0xa8404385730455 0x3dc0228167048a 0x15c472403d86de 0x10e0de81d90e5a) (w 0x61c01a876f007a 0x22c0c8818d0df6 0x1db201ac9390ee2 0x13dc3b7872d0052))) (q (q (w 0x1d1a014c4f109fa 0x24014803504c6 0x8401689390ee2 0x4743d7876b0892) (w 0x1cb201ac027023e 0x1b844c5803d8f9e 0x13c419680a10f02 0xea028c08b0322)) (q (w 0x644028876d0356 0x1bec3b784f10116 0x3dc11d8747031a 0xa5a01dc9390ee2) (w 0x92404340518aea 0x10c022822b09ce 0x61c045819100a2 0xdbc014818d0df6)))) (q (q (q (w 0x47408f80350076 0x3dc01384490f5e 0xb43b389390ee2 0x1cb2010c76b0042) (w 0x6ac396402784ce 0x8601088688053 0xb0a016c11d10d1 0x1d9c00081f1034a)) (q (w 0x8f418e40358042 0xfda01dc2f70416 0x16dc2ad821f07ae 0x11bc1e383aa8087) (w 0x10c2da853f0a9a 0x124411182210276 0xd3c3e987fd063a 0xec430854b050e))) (q (q (w 0x160c28981c508a2 0x9f413f87710b02 0x8421582970aee 0x1dba022c08b05a2) (w 0x14d429c8747050a 0x23f418e82e504da 0x6c40d2872d0eda 0x9ec168827d0076)) (q (w 0x2d2028c08b052e 0x15642ad80430716 0x6c4111803500a2 0xa1c47e81870076) (w 0xb44010842b10d2 0x11414b827d0116 0x33c00181808077 0xb4c3b840038002))))))) (q (q (q (q (q (q (w 0x13cc000404386ee 0x1d9c39680210086 0x1d9a022c03b01c6 0x10a028c03b01c6) (w 0x38c28b87e9006a 0x11417080730076 0xb60168582806b 0x6ac3f440438076)) (q (w 0x13a404e887700c2 0x843b1800f0002 0x135401d80d101be 0xd60218051006a) (w 0x10c01a82030ee1 0x1dd201ac02100a2 0x1fa40fe81ab03b2 0x1cb4030803504ce))) (q (q (w 0x37c27b84fd001e 0x10e274803b01a2 0x92a01ac0350edd 0x251c0f8404583b2) (w 0xd601a8369008a 0x1d72022c0610e59 0x37c0078043006a 0x50c3b8803b01a2)) (q (w 0xec01680510042 0x9bc10a872c805b 0xb4c0b2802d0a2a 0x32c23d879a806b) (w 0xee1698165005a 0xd43a389c30e2d 0x24e43b540358076 0xea01ac0350077)))) (q (q (q (w 0xd63b38035065e 0xee0cc80930569 0x1cb201ac97f0069 0x1fdc396404383f6) (w 0xd601a87711306 0x72c27f885b0755 0x1c14026828880a3 0x6643a482dd0182)) (q (w 0x136116826f0bb6 0x14c449f83bb0ab5 0x20ec48182f70756 0x14e29c832b1276) (w 0x19142ec818b0099 0x1dc413789830dce 0x15b4440404d8256 0xef41d584a303be))) (q (q (w 0x24ec35882c90a0e 0x139a02bc5390656 0xbec2b6843f10f2 0x23b4440879105fe) (w 0x18629c84a306d6 0x8437d80550e09 0x862ad804d07e6 0xc0429687470e42)) (q (w 0x10ac476890b05f6 0x1db402987730e5a 0x1dc449d805103e2 0xeac48b875d0256) (w 0x14e4195805700c2 0x15649d831c809b 0xbec29680210e8d 0x1294390805505ee))))) (q (q (q (q (w 0xeac48b875d009a 0x1443b681f100c2 0x15c19587730e5a 0x1dc429c842b00a6) (w 0xaa2010c93b0256 0x19141a98881056e 0x94437389eb092e 0x1dc429c84f70afa)) (q (w 0x843b582e50256 0xca026c2fb0e8e 0x1f14382804702d6 0xbdc172802d05d2) (w 0x1c5a019c2fb0e8e 0x6b40b881a102a6 0x14611c87730ed6 0x14438280730fd1))) (q (q (w 0x10c41a988fb037a 0xcc3cb86430bae 0x1c8417282570e5a 0xb1417d87470ed6) (w 0x156411184b50472 0x4ac3b882f70a72 0x141447083f50df6 0x8418089cd092e)) (q (w 0xeac2cc888108da 0x1d7448b893b012a 0x1fc0df4021809a 0xbfc17d80210eda) (w 0x14a41d5402180aa 0x13617b83208067 0x27c45e810f03cd 0x542028c93f030a)))) (q (q (q (w 0x4fa029c4a704ba 0x15610480790152 0x1c5c02bc16f0e41 0x15a030c1a5024e) (w 0x1c5a02bc70501e6 0x3c402b800f0346 0x13c079806105f2 0x3cc390404f8e0a)) (q (w 0xab4120894e80c3 0x15403387e50eb6 0x1bec00780db00ee 0x9ec07a80f10e2e) (w 0x15c030817501e6 0x1560b58705009e 0xe409080db0e2d 0x15411f831f03c2))) (q (q (w 0x5ac382804f00ae 0x1c84185823a8073 0x982027c03902e6 0x3941814055892e) (w 0x13c38b87210166 0xe601c817302f2 0x13e0bc816f0dfd 0x13e02781d10df9)) (q (w 0x15e39081730e09 0xeaa030c0f90206 0x58c00d801f07e6 0x14c47b80830b36) (w 0x39400087670292 0x1dac059807703e2 0x5ac0bd86fb0ee2 0x67c03080a70256)))))) (q (q (q (q (q (w 0x5c01c80570616 0xc6414f805702ae 0x5c0b787168037 0x6c14f810d002f) (w 0x14e0668704803f 0xa6200dc01b003e 0x4c400780e5035e 0x1c140bd86fb00f2)) (q (w 0xc2c07f815b0266 0x5ac13d805300ae 0x5a00dc0390036 0x6c086829f0632) (w 0x6e01985ae802f 0x17a00fc5170e59 0x113c07040398306 0x17e0c1808280a7))) (q (q (w 0xcb419784ed00f9 0x19612f872c80c3 0x1cb2033c1a50e59 0x141c396406d8a1e) (w 0x1c6039872c80df 0x1cb2035c06b0e59 0x7543964073834e 0x1f60fc872c80ef)) (q (w 0x78203fc1fd0e59 0x7940db408183ca 0x21e0f2826a8107 0x264a044c02700fd) (w 0xbec177409380e6 0x27644e82ac812b 0x52a04fc161020d 0x2592004c009089e)))) (q (q (q (w 0x120c09b40a184ba 0x25e19480a1012e 0x25e04b83290755 0x2862e080210ea5) (w 0x1c42e087eb0249 0x28e11c877301ba 0x71c2d387b11081 0x1dbc36187470372)) (q (w 0x17043a987eb0142 0x1dcc020876d0146 0x37419e80970472 0xabc1848080812f) (w 0x160c3b840818546 0x224408c89008147 0x2962b785710b32 0x265a053c3bb0b65))) (q (q (w 0x6ea03bc0f500ee 0x2403f804300ca 0x3a021c041005a 0xbb2032c14d020a) (w 0x202015c0eb0056 0x1d7203fc28301fa 0x1843b340198032 0x1d74095876f12fe)) (q (w 0x1d72030c17d08a6 0x2704443876d0082 0x1843b880010ece 0x7c004868e8103) (w 0x34c038844f0246 0x222c040400980ee 0x22444cb8571037a 0x1b7c3f884f305f6))))) (q (q (q (q (w 0x1dc4010876f03de 0x46c05240a980c2 0x226c2dc83230ffa 0x43b380810a6a) (w 0xbec36f87f109e6 0x191410987470152 0x10ac11c81ef0dce 0x1dc401680210ede)) (q (w 0x14d4155408180c2 0xd5c218885d092e 0x6f412780530eba 0x3d4078800f0102) (w 0x84c3a382fb0152 0x1b7c3b386450f0e 0x13cc0f780010dce 0x1dbc01680610ee2))) (q (q (w 0x84403e40538042 0xd408d80270112 0x27429a885d0dbe 0x1d74007835700d6) (w 0x93c00480d301e2 0x10ac17d8077132e 0x1d9c02980210ede 0xd603087710002)) (q (w 0x10e038801f0085 0xb9442e88310861 0x1b9c322826f054a 0x1dc42be86df0f0e) (w 0x1dbc1ab802d00c2 0x10c3ae80778042 0x43b380350e8e 0x8403087710856)))) (q (q (q (w 0x22201ac1bd00a6 0x13a4278875d00e2 0x1843b881bd006a 0xd602980210ede) (w 0x42c16e80cb0805 0xbc1fd87170322 0x10401387670ffa 0x8e43b984e90302)) (q (w 0xb421580610ee2 0x10602980710042 0x15f416e81911375 0x1d1c38b802f04de) (w 0x2404b8027003e 0x10400087670f5a 0x8e43b9875d00e2 0xb403087710856))) (q (q (w 0xa32000c0530042 0x1b7c2ec87f111a2 0xbc0c8857d0dce 0x42788357006a) (w 0x1c5c16e80210ede 0x1dcc01680530ffa 0x10ac03087710472 0x1db437188968013)) (q (w 0x4278803500da 0x1dc402980210ede 0x3c419a401f80c2 0xd403b8746806b) (w 0x24022806b001e 0x42788053003e 0x1843b880210ede 0x1dcc0648053004e))))))))) (q (q (q (q (q (q (q (w 0x10ac03087710472 0x9cc4f6817e8003 0x147423985a112f6 0x1ae43f3805b082a) (w 0x18cc31b86390fe2 0x1a241498333066e 0xfec25684ef0332 0x20cc5014009865e)) (q (w 0x13c400c401f86ba 0x155a00cc76f0302 0x127c1d58529014e 0x53c2c988810a72) (w 0x2843b98239006b 0xe2421b404189d2 0x149c269855f070a 0x102c24f890b00e6))) (q (q (w 0x1d4c01382910756 0x250c3b985c100c6 0x1d74279818109d2 0x10e020876f09e2) (w 0xa413780110fc1 0xc9c1c6802f0322 0x242a008c00107f6 0x7043a380110126)) (q (w 0x263c14883ab0b32 0x149c485402f804e 0x1dac3b3802f0abe 0x5ac0264045804e) (w 0x125c2358325057e 0x131c3b380450416 0x60400c83ab0a4e 0x1c14050898f0a82)))) (q (q (q (w 0x10ac00280010ee6 0x1daa002c3c109d2 0x15743a980050086 0x8e2002c4e90abe) (w 0x1362e087730086 0x1343a98027000a 0x14e020876e800b 0x422b405b89e6)) (q (w 0x10c00c876b1342 0x9c002855d0082 0x1d4c274857b00b6 0xa417e4005809a) (w 0x5c432d82bf015a 0x125c02e87050e42 0x1dac3b380450002 0x10402181810032))) (q (q (w 0xfbc026875309d2 0x16c00283f50df6 0xc0b882be8053 0x125c02e87470e42) (w 0x401780110e0a 0x60400c876b0ece 0x16c01380410086 0xfbc1fa86fb0052)) (q (w 0x1343a984e9000a 0x1d7427880528007 0x240c45840038006 0x84c172803c800b) (w 0x15f437386450f2e 0x23fa008c0210ede 0xbdc0b5806705ce 0x1c14013831d10d2))))) (q (q (q (q (w 0x22e42e44019805a 0xc84366816b0026 0x9dc172889b0a6e 0xaa429a83cf046a) (w 0x191415d828b054e 0x71c2be86e70bf2 0x4401687050032 0x1d1a008c0210ede)) (q (w 0x840088013812a 0x164c00d40118006 0x1d1a00cc2391206 0xcac03a85350516) (w 0x22fc11c8019093e 0x6619580188037 0x8e400d876f0a72 0x246c259401b8ee6))) (q (q (w 0x9e03780348043 0x1c5c2b587c30755 0xa63b982391206 0x11c407780330b59) (w 0x25ac065826d039a 0x164c259802905aa 0x176400287671206 0x9c2be86e10dce)) (q (w 0x1d4c3b982390036 0x15e2002c7731286 0x2444046830f0042 0x26c41d5840b093e) (w 0x6c013800503e6 0x1dcc11c85931206 0xc00887530b82 0x127c21989008007)))) (q (q (q (w 0x6000876a800b 0x1c12008c0850755 0x4d402f40018002 0x26c4454401b8942) (w 0x262010c7db1206 0x460c1809b0022 0x26c00883ed0755 0x4ac006807e8023)) (q (w 0x15c402885b2801b 0x16434a40278b62 0x110c051402983d2 0xce0248770805f) (w 0x17d44f685c71095 0x45c07d8331041e 0x66401482070c3a 0x4543b3402980b2))) (q (q (w 0x2184382878f0eda 0x24e4019877105b2 0xc414740358ee2 0x17cc2f887dd0f0e) (w 0xd43b540318226 0x1e8c29f88ae807b 0x1dc2020c799100a 0x1c3a3404382ca)) (q (w 0x81410d40458086 0x11401e404d8756 0x1163b882d90066 0x2f438b848b004d) (w 0x1b0c3b6816b0052 0xcc27a804510c2 0x5ac06140278ee2 0x1dcc17d81c50646)))))) (q (q (q (q (q (w 0x1dc402280270b02 0x1d4c01e803300b2 0x1dc43b3816502fa 0x70a013c77105b2) (w 0x103c0868771006a 0xe52013c0270053 0x9941ba808300d2 0xa4401c8147067e)) (q (w 0xc2c2de82cb0756 0x114019812b006a 0xe61fa87710a26 0x9e3b8802705b1) (w 0x4b424b804f0f05 0x4343f187990082 0x125c29a8950809f 0x15b425585bb0b72))) (q (q (w 0xc2c16585bd009a 0xd5c27a876d0e42 0xf401980450086 0x8c426e404d8ee2) (w 0x19b43f6804b0aca 0x2c43c387f110ba 0x17c42fa849b0932 0x5cc0c787830062)) (q (w 0x13c3b982d7009a 0xcc27a8059004e 0x11401e804306ae 0x16406140318ece) (w 0x13605681548097 0x97402683170075 0x5ec37d871700f6 0x1dcc16b804b02d6)))) (q (q (q (w 0xb2c2de83ab0f32 0xdc02287670616 0x9c02c80430062 0x1dca01bc03d0066) (w 0x1e0c06184970082 0x1d9c01b872102e6 0xcc02c80270062 0xa401e804306ae)) (q (w 0x15b410080868053 0x51c1218525043a 0xc4401980390522 0x16f41d583ef004e) (w 0xc602282cb0616 0x1d9c3b880290561 0xe6014875c806f 0x8740418025078d))) (q (q (w 0xa440a3833f0922 0x243b685250062 0xeac01c83ef0ede 0x4ac18582cb0b7a) (w 0x5420780450066 0xf419782d7018a 0x563b88037004e 0x574011801d0be5)) (q (w 0x31408680570e42 0x7c004832f05ae 0x31416b801502ca 0xa401b832f07f6) (w 0x9c3b88033007a 0x2600180350002 0x1dc2006c00d00c9 0x110c00640158006))))) (q (q (q (q (w 0x1da2006c00904f6 0x2414a401d8006 0x8e0048296803f 0x362012c0090115) (w 0x2407540278012 0xc6004827a8053 0x2a019c00905d5 0x2418a400b8012)) (q (w 0xde004808c806b 0x3a201cc009007d 0x2406a403b8012 0xfe00480e4807b) (w 0x5a016c0090059 0x2401540178012 0x26004801a8057 0x6e00188610ee1))) (q (q (w 0x43439080571259 0xfe01f800e8083 0x3a019c1910065 0xfa007c0270052) (w 0xb43844027807a 0xdc07740298eb2 0x240c4d885b50756 0x660f980190042)) (q (w 0xae2010c0490029 0x1dc201bc02104a6 0x4201ec003126a 0x1d72008c183006a) (w 0x23c00e403d807a 0x25fc00a401d807a 0xbc3b5403d8e0a 0x1dc4095876f000e)))) (q (q (q (w 0x8400e80030e8e 0x1e3c061876a800f 0x1dc43b9812b0ede 0x62400b80590eda) (w 0x1c00180210036 0x1c12017c01d007a 0xbc001802912fe 0xbec02a88ce8053)) (q (w 0x233c0078004807b 0x101401d820d0072 0x84015800c800b 0x160c480050eb2) (w 0x233c361800b013d 0x1d6422c820d0072 0x592005c01b000a 0x2c3b68753007a))) (q (q (w 0x43400180050ed6 0xbc00380310052 0x1d9c00d801d06ee 0x186a002c40f0007) (w 0xeac023852d044e 0xd403c89090022 0x9a003c0210306 0x1c00481930202)) (q (w 0x5040c180350122 0x1c01b86fa800f 0x71c05f80410e2e 0x1d1c3b9832d09f6) (w 0x1c1402c876d0ede 0x111c49c875d0256 0x1e00d80210006 0x45c2f980330391))))))) (q (q (q (w 0x1c143b6875d00b2 0xc401180ad002e 0x13a400d80210006 0x6449c80070b02) (w 0x5409584b3088e 0x52003c7530036 0x1c000400992a6 0x408684548003)) (q (w 0x140048015000e 0x16382802d0003 0x7c056826d02d1 0x186c0c881c7004a) (w 0xb6402c876f065a 0x1400a876d0256 0xe010801b0006 0x4a002c12b0029))) (w 0x280010006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2755763 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1044 21),(R u57 Z2076 57),Z3469⟩,⟨Z331,(R u121 Z1274 121),Z2361,Z3691⟩,⟨Z556,(R u127 Z1589 127),Z2676,Z3922⟩,⟨(R Z803 u48 48),(R Z1843 u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z803 u48 48)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R Z2164 u122 122),Z3515⟩,⟨(R Z429 u11 11),Z1352,(R u127 Z2424 127),Z3752⟩,⟨(R Z612 u92 92),(R (R Z1656 u94 94) u128 128),(R (R Z2777 u53 53) u56 56),(R (R Z3972 u48 48) u112 112)⟩,⟨(R Z906 u17 17),(R u37 Z1879 37),Z3166,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1167 85),Z2251,Z3577⟩,⟨Z473,(R u21 Z1464 21),(R Z2563 u58 58),Z3789⟩,⟨Z671,Z1752,(R u127 (R u120 Z2841 120) 127),Z4048⟩,⟨Z942,(R u101 Z1937 101),(R u64 Z3277 64),Z942⟩⟩,⟨⟨Z175,(R u120 Z1221 120),(R u37 Z2287 37),Z3641⟩,⟨Z500,Z1521,(R Z2641 u123 123),Z3859⟩,⟨Z757,Z1796,(R u57 Z2923 57),Z4107⟩,⟨(R Z985 u81 81),(R u101 Z1998 101),Z3359,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1062 85),(R u121 Z2100 121),Z3489⟩,⟨Z370,Z1296,Z2373,Z3712⟩,⟨Z561,(R u127 Z1597 127),Z2683,Z3937⟩,⟨Z815,Z1855,Z3105,Z815⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R Z2169 u122 122),Z3522⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u11 11) u28 28) u59 59),(R Z2430 u112 112),Z3763⟩,⟨Z621,Z1723,(R u120 Z2793 120),Z4019⟩,⟨Z923,(R u101 Z1895 101),Z3178,Z923⟩⟩,⟨⟨Z149,(R u85 Z1171 85),Z2258,Z3601⟩,⟨Z477,Z1501,Z2583,Z3813⟩,⟨Z688,Z1758,(R u120 Z2888 120),Z4057⟩,⟨Z946,Z1958,Z3319,Z946⟩⟩,⟨⟨Z180,(R u120 Z1228 120),(R u101 Z2311 101),Z3647⟩,⟨Z504,Z1558,Z2647,Z3866⟩,⟨Z774,Z1801,(R u57 Z2928 57),Z4121⟩,⟨Z995,(R (R Z2035 u48 48) u56 56),Z3408,Z995⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1080 21),Z2135,Z3500⟩,⟨Z400,(R (R Z1312 u28 28) u58 58),(R Z2378 u112 112),Z3718⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1606,Z2689,Z3944⟩,⟨Z883,Z1865,(R (R Z3129 u53 53) u63 63),Z883⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3560⟩,⟨Z462,(R (R Z1391 u92 92) u123 123),(R u121 Z2516 121),Z3773⟩,⟨Z645,Z1728,Z2799,Z4027⟩,⟨Z927,(R u37 Z1908 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z927⟩⟩,⟨⟨Z156,Z1194,Z2265,Z3612⟩,⟨Z488,Z1510,(R Z2592 u122 122),Z3823⟩,⟨Z719,(R Z1763 u97 97),(R u120 Z2895 120),Z4067⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),Z3325,(R Z962 u17 17)⟩⟩,⟨⟨Z186,(R u57 Z1242 57),Z2329,Z3661⟩,⟨Z541,(R Z1577 u63 63),Z2655,Z3874⟩,⟨Z782,(R Z1813 u97 97),(R u121 Z2941 121),(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z1014 u28 28),Z2050,Z3432,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1084 21),(R (R Z2143 u44 44) u58 58),Z3508⟩,⟨Z404,(R (R Z1338 u92 92) u122 122),Z2395,Z3742⟩,⟨Z592,(R Z1627 u28 28),Z2753,Z3953⟩,⟨Z898,Z1869,(R u127 (R u121 Z3143 121) 127),Z898⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),(R Z2219 u123 123),Z3569⟩,⟨Z469,(R u21 Z1452 21),Z2551,Z3780⟩,⟨Z654,(R Z1734 u33 33),(R u127 (R u120 Z2837 120) 127),Z4038⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R Z932 u81 81)⟩⟩,⟨⟨Z161,(R u120 Z1215 120),(R Z2274 u112 112),Z3632⟩,⟨Z495,Z1514,(R Z2615 u59 59),Z3835⟩,⟨Z728,Z1774,(R (R u120 Z2907 120) u128 128),Z4076⟩,⟨Z972,(R u101 Z1987 101),Z3339,Z972⟩⟩,⟨⟨Z287,(R Z1256 u17 17),Z2347,Z3668⟩,⟨Z548,Z1584,Z2662,Z3902⟩,⟨Z789,Z1819,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4151⟩,⟨(R Z1036 u92 92),Z2064,Z3439,(R Z1036 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1046 21),(R u57 Z2083 57),Z3470⟩,⟨Z334,(R u121 Z1277 121),Z2362,Z3696⟩,⟨Z557,(R u127 Z1592 127),(R u120 Z2678 120),Z3925⟩,⟨Z805,(R Z1844 u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z805⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1109 85),(R Z2166 u122 122),Z3517⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),(R u127 Z2425 127),Z3754⟩,⟨(R Z615 u92 92),(R (R Z1657 u92 92) u128 128),(R u120 Z2790 120),Z3979⟩,⟨(R Z908 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3168,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1168 85),Z2252,Z3578⟩,⟨Z474,(R u85 Z1487 85),(R Z2565 u58 58),Z3791⟩,⟨Z677,Z1753,(R u127 Z2849 127),Z4050⟩,⟨Z943,(R u101 Z1939 101),(R u64 (R (R Z3290 u48 48) u56 56) 64),Z943⟩⟩,⟨⟨Z176,(R u120 Z1223 120),(R u37 Z2290 37),Z3642⟩,⟨Z501,Z1524,(R Z2642 u123 123),Z3862⟩,⟨Z761,Z1797,(R u57 Z2925 57),Z4111⟩,⟨(R Z988 u81 81),(R u101 Z1999 101),Z3372,(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2102 121),Z3491⟩,⟨Z375,Z1305,Z2374,Z3713⟩,⟨Z563,(R u127 Z1598 127),(R u120 Z2684 120),Z3938⟩,⟨Z817,Z1856,(R u57 Z3111 57),Z817⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),Z2170,Z3524⟩,⟨Z455,(R (R Z1367 u11 11) u59 59),Z2488,Z3765⟩,⟨Z622,Z1724,(R u120 Z2794 120),Z4022⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3183 u58 58),Z924⟩⟩,⟨⟨Z150,Z1187,Z2259,Z3608⟩,⟨Z478,Z1503,(R Z2588 u122 122),Z3817⟩,⟨Z692,(R Z1760 u97 97),(R u120 Z2889 120),Z4058⟩,⟨Z954,(R u37 Z1960 37),Z3321,Z954⟩⟩,⟨⟨Z181,Z1229,(R u101 Z2313 101),Z3651⟩,⟨Z505,Z1559,Z2649,Z3868⟩,⟨Z777,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4124 u48 48) u112 112)⟩,⟨Z1001,(R u120 Z2043 120),Z3410,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1081 21),(R (R Z2138 u44 44) u58 58),Z3501⟩,⟨Z401,(R (R Z1314 u28 28) u58 58),(R Z2379 u112 112),Z3721⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1614,(R u120 Z2690 120),Z3945⟩,⟨Z894,Z1866,(R u127 (R u121 Z3132 121) 127),Z894⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1143 21),Z2203,Z3563⟩,⟨Z463,(R (R Z1392 u92 92) u123 123),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3774⟩,⟨Z647,Z1729,(R Z2804 u117 117),Z4031⟩,⟨Z928,(R u37 Z1910 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z928⟩⟩,⟨⟨Z158,Z1199,Z2269,Z3613⟩,⟨Z489,Z1511,(R Z2593 u122 122),Z3825⟩,⟨(R Z722 u94 94),Z1765,(R u120 Z2897 120),(R (R Z4070 u48 48) u112 112)⟩,⟨Z969,(R u37 Z1973 37),Z3327,Z969⟩⟩,⟨⟨Z187,(R u57 Z1245 57),Z2335,Z3663⟩,⟨Z544,Z1580,Z2656,Z3875⟩,⟨Z783,(R Z1814 u97 97),(R u121 Z2942 121),(R (R Z4139 u48 48) u112 112)⟩,⟨(R Z1015 u28 28),(R u120 Z2053 120),Z3433,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1085 21),Z2147,Z3509⟩,⟨Z405,(R (R Z1339 u94 94) u122 122),Z2400,Z3745⟩,⟨Z598,Z1640,Z2770,Z3964⟩,⟨Z899,Z1870,(R u127 (R u121 Z3144 121) 127),Z899⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1157 85),(R Z2220 u123 123),Z3570⟩,⟨Z470,(R u21 Z1456 21),Z2557,Z3782⟩,⟨(R Z665 u69 69),(R Z1735 u33 33),(R u120 Z2838 120),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z934 u81 81),(R u101 Z1933 101),(R (R u127 (R Z3260 u123 123) 127) u128 128),(R Z934 u81 81)⟩⟩,⟨⟨Z163,(R u120 Z1217 120),Z2276,Z3635⟩,⟨Z497,Z1518,(R Z2616 u59 59),Z3841⟩,⟨Z734,Z1782,(R (R u120 Z2909 120) u128 128),Z4103⟩,⟨Z980,(R u101 Z1995 101),Z3341,Z980⟩⟩,⟨⟨Z288,(R u121 Z1265 121),Z2348,Z3670⟩,⟨Z550,(R u127 Z1586 127),Z2663,(R (R Z3909 u48 48) u112 112)⟩,⟨Z794,Z1822,Z3052,Z794⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),Z3449,(R Z1039 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1050 21),(R u121 Z2093 121),Z3475⟩,⟨Z335,Z1288,Z2365,Z3707⟩,⟨Z558,(R u127 Z1595 127),(R u120 Z2679 120),(R (R Z3931 u48 48) u112 112)⟩,⟨Z806,Z1845,(R (R (R Z3102 u92 92) u122 122) u123 123),Z806⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R Z2167 u122 122),Z3519⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u11 11) u28 28) u59 59),(R u127 Z2427 127),Z3756⟩,⟨(R Z617 u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u120 Z2791 120),Z4017⟩,⟨Z920,(R u101 Z1889 101),(R u64 Z3172 64),Z920⟩⟩,⟨⟨Z139,(R u85 Z1169 85),Z2253,Z3579⟩,⟨Z475,(R u85 Z1488 85),(R Z2567 u58 58),Z3792⟩,⟨Z681,Z1754,(R u127 Z2850 127),Z4053⟩,⟨Z944,(R u101 Z1941 101),Z3317,Z944⟩⟩,⟨⟨Z177,(R u120 Z1224 120),(R u101 Z2304 101),Z3644⟩,⟨Z502,Z1553,(R Z2645 u123 123),Z3863⟩,⟨Z763,Z1798,(R u57 Z2926 57),Z4112⟩,⟨Z989,(R u101 Z2000 101),Z3384,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1077 21),(R u121 Z2109 121),Z3495⟩,⟨Z376,(R (R Z1310 u28 28) u58 58),Z2375,Z3715⟩,⟨Z565,(R u127 Z1599 127),(R u120 Z2685 120),Z3940⟩,⟨Z820,Z1857,(R u57 Z3112 57),Z820⟩⟩,⟨⟨Z87,(R u21 Z1131 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3543⟩,⟨Z459,(R (R Z1389 u92 92) u123 123),(R u57 Z2490 57),Z3767⟩,⟨(R Z642 u5 5),Z1726,(R u120 Z2795 120),(R (R Z4025 u48 48) u112 112)⟩,⟨Z925,(R u37 Z1906 37),(R (R Z3205 u122 122) u128 128),Z925⟩⟩,⟨⟨Z151,Z1188,Z2263,Z3609⟩,⟨Z479,Z1506,(R Z2589 u122 122),Z3820⟩,⟨Z695,(R Z1761 u97 97),(R u120 Z2891 120),Z4062⟩,⟨Z956,(R u37 Z1969 37),Z3322,Z956⟩⟩,⟨⟨Z182,Z1235,(R u101 Z2317 101),Z3656⟩,⟨Z506,Z1565,Z2650,Z3870⟩,⟨Z778,Z1810,(R u121 Z2939 121),(R (R Z4133 u48 48) u112 112)⟩,⟨(R Z1011 u28 28),(R u120 Z2047 120),Z3412,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1082 21),(R (R Z2140 u44 44) u58 58),Z3505⟩,⟨Z402,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2381 u112 112),Z3722⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R u64 Z1615 64),(R u120 Z2691 120),Z3946⟩,⟨Z896,Z1867,(R u121 Z3137 121),Z896⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1144 21),Z2214,Z3564⟩,⟨Z465,(R Z1393 u123 123),Z2541,Z3775⟩,⟨Z648,Z1730,Z2806,Z4032⟩,⟨Z929,(R u37 Z1911 37),(R u127 Z3257 127),Z929⟩⟩,⟨⟨Z159,(R Z1206 u56 56),(R Z2271 u112 112),Z3619⟩,⟨Z491,Z1512,Z2594,Z3830⟩,⟨(R Z723 u94 94),Z1770,(R u120 Z2898 120),Z4071⟩,⟨Z970,(R u101 Z1985 101),Z3328,Z970⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1248 57),Z2336,Z3665⟩,⟨Z546,Z1582,Z2657,Z3881⟩,⟨Z785,(R Z1817 u97 97),(R u121 Z2943 121),Z4141⟩,⟨Z1016,(R u120 Z2056 120),Z3436,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1103 85),Z2156,Z3512⟩,⟨Z406,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2406 u48 48) u63 63),Z3746⟩,⟨Z604,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2771,Z3965⟩,⟨Z901,(R u37 Z1873 37),(R u121 Z3150 121),Z901⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1159 85),(R Z2221 u123 123),Z3572⟩,⟨Z471,(R u21 Z1461 21),Z2560,Z3783⟩,⟨(R Z666 u69 69),Z1749,(R u120 Z2839 120),Z4043⟩,⟨Z936,(R u101 Z1934 101),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z936⟩⟩,⟨⟨Z164,(R u120 Z1218 120),(R u37 Z2278 37),Z3637⟩,⟨Z498,Z1519,(R Z2618 u59 59),Z3854⟩,⟨Z744,Z1785,(R (R u120 Z2910 120) u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨Z982,(R u101 Z1996 101),Z3351,Z982⟩⟩,⟨⟨Z317,(R u121 Z1268 121),(R Z2353 u48 48),Z3689⟩,⟨Z554,Z1587,Z2667,Z3918⟩,⟨(R Z800 u48 48),(R Z1839 u44 44),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z800 u48 48)⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),Z3458,(R Z1040 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),Z3488⟩,⟨(R Z350 u69 69),Z1294,Z2372,Z3708⟩,⟨Z560,Z1596,(R u120 Z2680 120),Z3932⟩,⟨Z809,Z1849,(R (R (R Z3103 u92 92) u123 123) u128 128),Z809⟩⟩,⟨⟨(R u65 Z69 65),(R Z1128 u94 94),(R Z2168 u122 122),Z3521⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u11 11) u28 28) u59 59),(R u127 Z2428 127),Z3757⟩,⟨Z619,Z1712,(R u120 Z2792 120),Z4018⟩,⟨Z922,(R u101 Z1891 101),(R u64 Z3173 64),Z922⟩⟩,⟨⟨Z141,(R u85 Z1170 85),Z2257,Z3598⟩,⟨Z476,(R Z1496 u94 94),Z2573,Z3810⟩,⟨Z683,Z1755,(R u120 Z2886 120),(R (R Z4056 u48 48) u112 112)⟩,⟨Z945,Z1957,Z3318,Z945⟩⟩,⟨⟨Z178,(R u120 Z1226 120),(R u101 Z2310 101),Z3645⟩,⟨Z503,Z1554,(R Z2646 u123 123),Z3864⟩,⟨Z770,Z1800,(R u57 Z2927 57),(R (R Z4115 u48 48) u112 112)⟩,⟨Z992,(R (R Z2032 u48 48) u56 56),Z3399,Z992⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1078 21),Z2117,Z3496⟩,⟨Z377,(R (R Z1311 u28 28) u58 58),(R Z2377 u112 112),Z3716⟩,⟨(R (R Z587 u11 11) u44 44),Z1600,(R u120 Z2686 120),Z3943⟩,⟨(R Z825 u112 112),Z1862,(R u57 Z3124 57),(R Z825 u112 112)⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3545⟩,⟨Z460,(R (R Z1390 u92 92) u123 123),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3769⟩,⟨(R Z643 u5 5),Z1727,Z2797,Z4026⟩,⟨Z926,(R u37 Z1907 37),(R (R (R Z3206 u94 94) u122 122) u128 128),Z926⟩⟩,⟨⟨Z155,Z1193,Z2264,Z3610⟩,⟨Z480,Z1507,(R Z2591 u122 122),Z3821⟩,⟨(R Z718 u94 94),(R Z1762 u97 97),(R u120 Z2892 120),Z4063⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),Z3323,(R Z957 u17 17)⟩⟩,⟨⟨Z183,(R u57 Z1239 57),Z2325,Z3658⟩,⟨Z507,Z1570,Z2651,Z3872⟩,⟨Z780,Z1811,(R u121 Z2940 121),(R (R Z4134 u48 48) u112 112)⟩,⟨(R Z1013 u28 28),(R u120 Z2049 120),Z3415,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1083 21),(R (R Z2141 u44 44) u58 58),Z3506⟩,⟨Z403,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2382,Z3724⟩,⟨(R (R Z591 u28 28) u44 44),(R u64 Z1626 64),(R u120 Z2692 120),(R (R Z3952 u48 48) u112 112)⟩,⟨Z897,Z1868,(R u121 Z3138 121),Z897⟩⟩,⟨⟨(R u1 Z104 1),Z1154,(R Z2217 u123 123),Z3568⟩,⟨Z466,(R u21 Z1449 21),Z2547,Z3776⟩,⟨Z651,Z1732,(R (R (R Z2830 u53 53) u56 56) u63 63),Z4035⟩,⟨(R Z930 u81 81),(R u37 Z1912 37),(R (R u127 (R Z3258 u123 123) 127) u128 128),(R Z930 u81 81)⟩⟩,⟨⟨Z160,Z1213,(R Z2272 u112 112),Z3620⟩,⟨Z492,Z1513,Z2604,Z3833⟩,⟨Z724,Z1773,(R (R u120 Z2906 120) u128 128),Z4072⟩,⟨Z971,(R u101 Z1986 101),Z3331,Z971⟩⟩,⟨⟨Z284,(R u57 Z1251 57),Z2346,Z3666⟩,⟨Z547,(R u127 Z1583 127),Z2661,Z3888⟩,⟨Z788,Z1818,(R u121 Z2944 121),Z4145⟩,⟨Z1027,(R Z2059 u112 112),Z3437,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1106 85),Z2161,Z3514⟩,⟨(R u1 Z414 1),Z1341,(R u127 Z2420 127),Z3749⟩,⟨Z609,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2776 u53 53) u56 56),Z3966⟩,⟨Z903,(R u37 Z1875 37),Z3158,Z903⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1166 85),(R Z2222 u123 123),Z3574⟩,⟨Z472,(R u21 Z1462 21),(R Z2562 u58 58),Z3784⟩,⟨(R Z670 u69 69),Z1750,(R u127 (R u120 Z2840 120) 127),Z4047⟩,⟨Z941,(R u101 Z1936 101),(R u127 (R Z3263 u123 123) 127),Z941⟩⟩,⟨⟨Z174,Z1219,(R u37 Z2284 37),Z3639⟩,⟨Z499,Z1520,(R Z2619 u59 59),Z3858⟩,⟨(R Z745 u11 11),(R Z1788 u33 33),(R (R u120 Z2911 120) u128 128),Z4106⟩,⟨(R Z983 u81 81),(R u101 Z1997 101),Z3353,(R Z983 u81 81)⟩⟩,⟨⟨(R Z326 u5 5),(R u121 Z1271 121),Z2354,Z3690⟩,⟨Z555,(R u127 Z1588 127),(R u120 Z2674 120),Z3919⟩,⟨(R Z801 u48 48),(R Z1842 u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z801 u48 48)⟩,⟨(R Z1041 u92 92),(R u57 Z2074 57),Z3467,(R Z1041 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
