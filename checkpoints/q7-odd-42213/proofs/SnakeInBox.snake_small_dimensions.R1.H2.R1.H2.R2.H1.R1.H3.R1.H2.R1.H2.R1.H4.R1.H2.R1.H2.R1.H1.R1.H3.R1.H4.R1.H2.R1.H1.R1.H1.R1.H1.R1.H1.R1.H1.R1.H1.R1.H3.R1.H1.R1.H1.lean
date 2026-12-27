import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (lf 10773348927599370608644) (lf 125907571875973) (lf 59380406698020)) (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 6241787981) (lf 13429734148748914294828)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 132506252353741) (lf 67076786634802)) (node (lf 84122707067016) (lf 106115557138605) (lf 14967070875) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (lf 2751782919) (lf 12027664488512367419398) (lf 60480052543558)) (node (node (lf 7379382255801213173892) (lf 1753174) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 15906480269) (lf 1957999)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 32988905898004) (lf 6107586579) (lf 2039929)) (node (lf 34636831121431) (lf 4362592287) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (lf 26940786647049) (lf 1646665) (lf 136905372803303)) (node (node (lf 26940249612301) (lf 131951999451166) (lf 26940249612301) (lf 26940249612301)) (lf 1450033) (lf 14966972559) (lf 131957436039342)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (lf 4161060886) (lf 121510330785941) (lf 2072701)) (node (lf 53330676293663) (lf 35738289143856) (lf 122610245099679) (lf 3244315))) (node (node (node (lf 22541666164743) (lf 92368640737296) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915941000) (lf 1044949476249747652) (lf 9150666052579048063176)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 53331750363153) (lf 141303419347121)) (node (lf 18143619768341) (lf 9224227824150620029082) (lf 135804653068439) (lf 1153060609606779068)) (node (lf 123708011454617) (lf 46734412161093) (lf 1153045214564942032) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 125908377182341) (lf 130307766132901)) (node (node (lf 110512261111943) (lf 123155503644696) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 7315628109) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 131954818023496) (lf 29138736029701) (lf 29138736029701)) (lf 483379) (lf 123709085524113) (lf 2023603)) (node (lf 1270046982769172498) (lf 864795044787683500) (lf 53332555817045) (lf 1157563658807279808))) (node (node (node (lf 10000375941) (lf 3293523) (lf 10000375941) (lf 10000375941)) (lf 6912532487) (lf 127007486189767) (lf 131407277777123)) (node (node (lf 9961593105864873598982) (lf 1966192) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 7449747535) (lf 7584211023)) (node (node (lf 954862087250813074) (lf 125359358771296) (lf 954862087250813074) (lf 954862087250813074)) (lf 103366241173668) (lf 14295916691) (lf 16712122600)) (node (lf 105014166282395) (lf 4228243487) (lf 139103322218709) (lf 3293453))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (lf 26391030824968) (lf 44535120437257) (lf 136904835915945)) (node (node (lf 2951623176328392572936) (lf 105564391079976) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416605737) (lf 53331750412361) (lf 62129856946225)) (node (lf 84023517438318590189256710) (lf 8254890043) (lf 120960574963860) (lf 68727664902204)) (node (lf 53330676293649) (lf 106115691421857) (lf 1843297) (lf 3244321))) (node (node (node (lf 22541666164741) (lf 116557896908816) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 1044949476249747592) (lf 9150666052579047833768)) (node (node (lf 3422740499) (lf 131953475846196) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (lf 144128933447761928) (lf 68723570860085) (lf 1108003719927611542) (lf 999534)) (node (lf 1008911880453079184) (lf 46734143692805) (lf 1153045214564843680) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 92919001325701) (lf 136349643374616) (lf 92919001325701) (lf 92919001325701)) (lf 12684992653) (lf 14832771277) (lf 132507057627309)) (node (node (lf 10182836929063844724740) (lf 123159530176596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12550824083) (lf 8855378520966094717072) (lf 1859795)) (node (lf 120407194820755) (lf 4362592315) (lf 68725987057749) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3293533) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 127007083520135) (lf 8781695141208057757862)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 495439944778039310) (lf 7449731119)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 103366241058964) (lf 1744981) (lf 8389615707)) (node (lf 8191210140627843104910) (lf 106115691405471) (lf 1135030266232520916) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (lf 97318121808009) (lf 43985364631560) (lf 132506789388457)) (node (node (lf 114910844690577) (lf 123156577386536) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 62127843434513) (lf 62129789829168)) (node (lf 118208171548823) (lf 4501284810151336230938) (lf 1761367) (lf 141304224768221)) (node (lf 88521357598865) (lf 141300197728417) (lf 53332488618016) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 126453501706256) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 745551) (lf 62129722662989)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 132505178595529) (lf 9445818464106941382832)) (node (lf 17593863946248) (lf 68723570810925) (lf 8255152219) (lf 141304224751857)) (node (lf 55528357437477) (lf 55531042021381) (lf 194620404039779) (lf 3244337)))) (node (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (lf 1026919682631049348) (lf 47833655336967) (lf 1892455)) (node (node (lf 110511187435657) (lf 1474612) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 15906480325) (lf 1135039063399366828)) (node (node (lf 117108257235091) (lf 136353669906516) (lf 117108257235091) (lf 117108257235091)) (lf 33538661720085) (lf 6107603027) (lf 16712130791)) (node (lf 119859250970779) (lf 4362592287) (lf 12839492374438441861204) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 127008023044231) (lf 132506789404901)) (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 14966972615) (lf 132507191861423)) (node (node (lf 1677910023) (lf 138553766936676) (lf 1677910023) (lf 1677910023)) (lf 4228177943) (lf 50583239802900) (lf 16980599003)) (node (lf 35736342749209) (lf 1581121) (lf 123710025195679) (lf 3227927))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957412) (lf 128107132035271) (lf 136905372803273)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494649641645491191848) (lf 62128917192781) (lf 132507192107217)) (node (lf 711652314142883974) (lf 12819325083) (lf 47834259308566) (lf 141304224522429)) (node (lf 123705863954577) (lf 9445602264933595480224) (lf 123710025212065) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 1245208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 1794255) (lf 62129722466349)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 132505178595473) (lf 1007667)) (node (lf 88520954929289) (lf 11658900736126696718380) (lf 16846135515) (lf 141304224686273)) (node (lf 55528894341157) (lf 117111747322053) (lf 59930162520101) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 125908377247941) (lf 55531914428452)) (node (node (lf 110510650499207) (lf 109961363914776) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 7315529805) (lf 13429788193594314162220)) (node (node (lf 29138736029715) (lf 123158724870216) (lf 29138736029715) (lf 29138736029715)) (lf 434227) (lf 123709085556881) (lf 2056439)) (node (lf 87971199107208) (lf 139101174472885) (lf 14698569883) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3162451) (lf 10000343173) (lf 10000343173)) (lf 6912548903) (lf 12027736546106405347334) (lf 60480052543526)) (node (node (lf 7379454313395251101828) (lf 1835104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154436111) (lf 8707854109071898083468) (lf 7584211047)) (node (node (lf 117110136283269) (lf 131955757547606) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995749) (lf 12470404365078758055954) (lf 140754200477928)) (node (lf 279240771163602966) (lf 4228341791) (lf 139103322218715) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3195245) (lf 4764917767) (lf 4764917767)) (lf 26391030841380) (lf 44535120453701) (lf 132506789404873)) (node (node (lf 26940249612297) (lf 136350046027806) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622121) (lf 16040714383) (lf 131407076245678)) (node (node (lf 2080563207) (lf 138554572243056) (lf 2080563207) (lf 2080563207)) (lf 1531963) (lf 117112149942421) (lf 68727732019293)) (node (lf 35736342700049) (lf 35738289143840) (lf 122609976598687) (lf 3293467))) (node (node (node (lf 40133852209159) (lf 98965710602256) (lf 40133852209159) (lf 40133852209159)) (lf 483373) (lf 936859236700815496) (lf 9150666052579048063144)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 62127843385361) (lf 132507057660081)) (node (lf 13745439023113) (lf 1548349) (lf 1108007568553951430) (lf 1139548160517701820)) (node (lf 123708011454609) (lf 55530505183301) (lf 1013431976714698912) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 954875284611965060) (lf 128108474179749)) (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 6241755149) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 136352864600136) (lf 46730922074117) (lf 46730922074117)) (lf 417811) (lf 132505178546321) (lf 2056419)) (node (lf 1270064574955216914) (lf 1135012671898730668) (lf 68725987057755) (lf 1157561459784024256))) (node (node (node (lf 11074117765) (lf 3342675) (lf 11074117765) (lf 11074117765)) (lf 10847144907794660253702) (lf 113812943986823) (lf 128108608413863)) (node (node (lf 87420906365063) (lf 2031736) (lf 87420906365063) (lf 87420906365063)) (lf 4058562945784431820814) (lf 7449731143) (lf 7584210991)) (node (node (lf 954862087049461892) (lf 126458870415456) (lf 954862087049461892) (lf 954862087049461892)) (lf 103366241173652) (lf 14698602707) (lf 17181909224)) (node (lf 7010483411371519295630) (lf 516143) (lf 139103322218701) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 43985364631620) (lf 128108608430249)) (node (node (lf 2951695233922430500872) (lf 109962437656616) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695672361) (lf 62127843434569) (lf 62129856716849)) (node (lf 87421443301523) (lf 4228341811) (lf 117112082825364) (lf 68727664771132)) (node (lf 10625612834976808763408) (lf 106115691323553) (lf 53332555735073) (lf 3293473))) (node (node (node (lf 40133852209157) (lf 117657408552976) (lf 40133852209157) (lf 40133852209157)) (lf 1532077) (lf 1044949476249731208) (lf 9150666052578913616040)) (node (node (lf 5570224147) (lf 138550545711156) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 101553901350691461298487312) (lf 9445818464107210014896)) (node (lf 144128933447761928) (lf 35738221977645) (lf 1108007568553853078) (lf 8188182590)) (node (lf 1351717) (lf 55530236715013) (lf 1153045214430625952) (lf 3326251)))) (node (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (lf 125906229436549) (lf 47834058006599) (lf 1044961022799544484)) (node (node (lf 110511187370117) (lf 138548666662936) (lf 110511187370117) (lf 110511187370117)) (lf 15906349229) (lf 15906513101) (lf 139104127590605)) (node (node (lf 10182981044251920580612) (lf 125358553464916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 102266662445202) (lf 8855446076609906966672) (lf 1859763)) (node (lf 120409073901723) (lf 35738356244511) (lf 68725987057741) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 127008023109831) (lf 9076843046387410583718)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 14027448519) (lf 13503521126143398363182)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 4228276263) (lf 51132995624981) (lf 8389615675)) (node (lf 8191210140627843072142) (lf 106115691307167) (lf 1135030266232520908) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (lf 128104447385737) (lf 43985364615176) (lf 136904835899593)) (node (node (lf 6493974569610265067656) (lf 125355600674856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 53331750395977) (lf 62129789599792)) (node (lf 118207768879239) (lf 12819341499) (lf 47834326425623) (lf 139105067180221)) (node (lf 106113677910169) (lf 869299194305052832) (lf 6510215200) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 131951059927056) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 181425459019852) (lf 62129722662957)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 114912858284177) (lf 9445818463007429755056)) (node (lf 17593863929864) (lf 11658630518499585720364) (lf 6241869851) (lf 141304224751841)) (node (lf 29139809902597) (lf 11953868503918762827780) (lf 15504023779) (lf 3260721)))) (node (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 56629748359175) (lf 61029808365639)) (node (node (lf 110512261177481) (lf 1572928) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 13758931085) (lf 1080994217999302828)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (lf 32988906012708) (lf 5704933395) (lf 16712130775)) (node (lf 119859250946194) (lf 532543) (lf 12839492374438441861196) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 963883583378350214) (lf 136904835916005)) (node (node (lf 113811198828687) (lf 123155906297886) (lf 113811198828687) (lf 113811198828687)) (lf 12819226767) (lf 16040714439) (lf 131407143362735)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 4161159206) (lf 46734747664404) (lf 16980598971)) (node (lf 53328528793625) (lf 35738356260897) (lf 123710025162959) (lf 3277079))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 114912455614601) (lf 136905372803241)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 53331750395921) (lf 132507057856721)) (node (lf 963853893275631750) (lf 16845889723) (lf 5839044630) (lf 139104127525053)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 141302345490593) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 86871619387416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020201997) (lf 14631420108) (lf 68726792429645)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 123709085556937) (lf 811091)) (node (lf 720660063086346376) (lf 106115557187765) (lf 14832853147) (lf 141304224555201)) (node (lf 55528894275589) (lf 125907840344261) (lf 55531981545509) (lf 3326269))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (lf 125905692598437) (lf 117111747289221) (lf 59380406452260)) (node (node (lf 92919001325703) (lf 116558433779736) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 6241755205) (lf 13429788191944442740780)) (node (node (lf 46730922074131) (lf 125357748158536) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 132505178579089) (lf 2023651)) (node (lf 87971199090824) (lf 139101174472877) (lf 9224371956933029675162) (lf 1157563659344281824))) (node (node (node (lf 11074084997) (lf 3227987) (lf 11074084997) (lf 11074084997)) (lf 3154436103) (lf 12027736550504854511622) (lf 56631426072614)) (node (node (lf 1207006484530044932) (lf 1867876) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449468967) (lf 1695823) (lf 62129856897103)) (node (node (lf 810731505810817156) (lf 136353804124246) (lf 810731505810817156) (lf 810731505810817156)) (lf 103915996995733) (lf 14430150867) (lf 140754200477928)) (node (lf 88521357615255) (lf 516155) (lf 139103053766869) (lf 3326217))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (lf 22542538801160) (lf 40136939708425) (lf 132506789404841)) (node (node (lf 44532435656713) (lf 138549069316126) (lf 44532435656713) (lf 44532435656713)) (lf 62125695688745) (lf 8781650092566125265038) (lf 1974385)) (node (lf 5838725143) (lf 4228358203) (lf 121510330671253) (lf 68726792364093)) (node (lf 53328528744465) (lf 35738289045536) (lf 1008928926708908190) (lf 3326235))) (node (node (node (lf 40134925950983) (lf 105562780467216) (lf 40134925950983) (lf 40134925950983)) (lf 483375) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 5570207763) (lf 125356405981236) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 62128917192721) (lf 141303419314385)) (node (lf 18143619768329) (lf 35738222026805) (lf 999917328870719638) (lf 1153060608667254972)) (node (lf 864779649745617040) (lf 42336097181701) (lf 1153045214564941984) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 1026932878649892996) (lf 130307497435301)) (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 3984911095072614285324) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 132506252353681) (lf 2056403)) (node (lf 1270064576834289691) (lf 1135011022429913260) (lf 68725718605909) (lf 9482761497348356702400))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 127008023060679) (lf 9076870068535266394310)) (node (node (lf 96216999387271) (lf 2064508) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 5302181903) (lf 7449927759)) (node (node (lf 954862087250813060) (lf 131956428636256) (lf 954862087250813060) (lf 954862087250813060)) (lf 99517749035156) (lf 14430134419) (lf 2056315)) (node (lf 8191075032088930599054) (lf 516127) (lf 139103053717709) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 92919941079177) (lf 360328107062231048) (lf 136905372803301)) (node (node (lf 2951695242168969052172) (lf 116559507521576) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 62126769446957) (lf 62128917192783) (lf 62129722499121)) (node (lf 118207768879251) (lf 4228341787) (lf 990909030104334484) (lf 563017030879117372)) (node (lf 10625756967207516225560) (lf 106115557105825) (lf 6510313552) (lf 3326241))) (node (node (node (lf 40134925950981) (lf 123154966773776) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 647245) (lf 1941613)) (node (node (lf 3025491222364862709779) (lf 109964048269376) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 101553901350691461298454544) (lf 8892402629997261095088)) (node (lf 17593863946260) (lf 68723839311925) (lf 9076798001593970114710) (lf 999486)) (node (lf 29140078370853) (lf 55531042086981) (lf 1859683) (lf 3178801)))) (node (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (lf 810742502202318980) (lf 56630151028807) (lf 1062975421309026468)) (node (node (lf 110512261111941) (lf 1294366) (lf 110512261111941) (lf 110512261111941)) (lf 15906218125) (lf 14027432077) (lf 139104127590573)) (node (node (lf 10182981059645083369476) (lf 126458065109076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1482805) (lf 1728595) (lf 1728691)) (node (lf 102265185853586) (lf 4362592315) (lf 68725718556749) (lf 3227907))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 95668787273862) (lf 118211393151111) (lf 9076870068535266164902)) (node (node (lf 113811198713999) (lf 109961766567966) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 14966989007) (lf 132507192058063)) (node (node (lf 2080579607) (lf 131956697071716) (lf 2080579607) (lf 2080579607)) (lf 4228276247) (lf 51132995510293) (lf 1007707)) (node (lf 1318945) (lf 105565935583406) (lf 1135030266232471756) (lf 3162391))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 128104984289417) (lf 114912455614661) (lf 136904835899561)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 62127843418185) (lf 62129655382064)) (node (lf 118208171532435) (lf 12685107355) (lf 5839142982) (lf 141304224653533)) (node (lf 123705863954585) (lf 1153027620231151792) (lf 53332488618016) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 136349106503696) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 1695949) (lf 68727060930637)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 132506252353743) (lf 1007715)) (node (lf 88520954929301) (lf 11658900736126696767532) (lf 549489738181656602) (lf 141304224751809)) (node (lf 55528894308389) (lf 11953940561512800755716) (lf 15436906723) (lf 3178813)))) (node (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (lf 3154452519) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 110512261243017) (lf 1638472) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 99516071190661) (lf 123159664394326) (lf 99516071190661) (lf 99516071190661)) (lf 32988906012692) (lf 6107619411) (lf 16577781975)) (node (lf 1302559) (lf 35738356146207) (lf 12839492372788973043788) (lf 3318163))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (lf 22542605918217) (lf 1035941177416278150) (lf 128108608659657)) (node (node (lf 783713206245908614) (lf 125354929586206) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040583343) (lf 13893165199) (lf 131957436235982)) (node (node (lf 5838675991) (lf 136354877866086) (lf 5838675991) (lf 5838675991)) (lf 4161159190) (lf 50583239688212) (lf 16846119099)) (node (lf 35736342749201) (lf 35738356162593) (lf 123710025162911) (lf 3293463))) (node (node (node (lf 13745036271623) (lf 1179664) (lf 13745036271623) (lf 13745036271623)) (lf 1044928033423917192) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645491191824) (lf 62127843418129) (lf 132507057856689)) (node (lf 963857191810515078) (lf 12550824091) (lf 135804653068487) (lf 1153060609606910172)) (node (lf 106113677861009) (lf 1153027620096835744) (lf 141302345474257) (lf 3309863))) (node (node (node (lf 79791760605869319544422404) (lf 92369177608216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7315234853) (lf 1679437) (lf 68726792429613)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 132505178579145) (lf 811059)) (node (lf 720660063086346376) (lf 139101174472891) (lf 14967070931) (lf 141303956250849)) (node (lf 10773132750418941878276) (lf 125908377215173) (lf 59930162274341) (lf 3350935))))) (node (node (node (node (node (lf 141838207991812) (lf 3293509) (lf 141838207991812) (lf 141838207991812)) (lf 99517145063557) (lf 125907840311429) (lf 130307766132933)) (node (node (lf 110511187370119) (lf 117657945423896) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 7315497029) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 132506252353737) (lf 2023635)) (node (lf 1269787) (lf 139100905971885) (lf 1810525) (lf 1157563659344281792))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (lf 6912598055) (lf 118211393167559) (lf 60480052314150)) (node (node (lf 112161729912964) (lf 1884262) (lf 112161729912964) (lf 112161729912964)) (lf 4228243471) (lf 5436465223) (lf 62129856897071)) (node (node (lf 954846693886673028) (lf 138552827412566) (lf 954846693886673028) (lf 954846693886673028)) (lf 103915996881045) (lf 14698586323) (lf 17181909238)) (node (lf 88521357615247) (lf 4228341791) (lf 123709890928845) (lf 3260685))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (lf 26391030841352) (lf 44535120453641) (lf 136904835915977)) (node (node (lf 44533509529617) (lf 98967321215016) (lf 44533509529617) (lf 44533509529617)) (lf 62126769446959) (lf 1712209) (lf 62129856946257)) (node (lf 5838659591) (lf 4094124083) (lf 120960574963908) (lf 68727664902236)) (node (lf 53330676293657) (lf 35738154827808) (lf 1004422578034032798) (lf 3211553))) (node (node (node (lf 40133315338245) (lf 109960827043856) (lf 40133315338245) (lf 40133315338245)) (lf 163831125229612) (lf 1044945627757707400) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 101553310987325458780586000) (lf 141303419314353)) (node (lf 18143619751945) (lf 68723839311931) (lf 1108007568553951382) (lf 8255299647)) (node (lf 1008911880453079192) (lf 55531042054213) (lf 9445746397716005126304) (lf 3260715)))) (node (node (node (node (lf 9798992004) (lf 3293511) (lf 9798992004) (lf 9798992004)) (lf 125906229502117) (lf 1026937276964839556) (lf 1062977070778040516)) (node (node (lf 110510650499205) (lf 131951596797976) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 14027432133) (lf 139104396091565)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 8855446076609906966728) (lf 2056371)) (node (lf 102815008776339) (lf 1564735) (lf 53332555767885) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 118210990497927) (lf 9076870068535266394278)) (node (node (lf 113809185431687) (lf 92369580261406) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 7449731087) (lf 7449927727)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 14698569875) (lf 1024123)) (node (lf 8191210140627843104918) (lf 4228243487) (lf 1008927827197329612) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 128104447402149) (lf 40136872591368) (lf 132506789388489)) (node (node (lf 97317584773257) (lf 117659019165736) (lf 97317584773257) (lf 97317584773257)) (lf 35737416572945) (lf 53331750412305) (lf 62129789829200)) (node (lf 87421443301511) (lf 8254906427) (lf 120960574849172) (lf 68726725247036)) (node (lf 10625756967207516225552) (lf 141300197728433) (lf 6510313504) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 125353990062096) (lf 22541666230281) (lf 22541666230281)) (lf 12483674284) (lf 745549) (lf 68727060930661)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 123709085573321) (lf 9445818464107209818288)) (node (lf 13745371906056) (lf 68723839311917) (lf 6241869907) (lf 901182)) (node (lf 24741763391493) (lf 46734412128261) (lf 6913040483) (lf 3211569)))) (node (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (lf 1026915284316102788) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 92919001391241) (lf 1376296) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488437388) (lf 14832738501) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 5839167571) (lf 1126035161941164210)) (node (lf 119857371898002) (lf 4362592303) (lf 12839366271999406669900) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (lf 126455515504774) (lf 127007486173319) (lf 9076870067985174806694)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 16040730831) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 136354743648356) (lf 47830836387863) (lf 47830836387863)) (lf 3422871575) (lf 50583239802948) (lf 1007675)) (node (lf 18144022437905) (lf 105015844126878) (lf 123710025195735) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 110514274869385) (lf 128108474212521)) (node (node (lf 7674638247921714299016) (lf 131952670539816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91880723694654925561987088) (lf 44535388905489) (lf 132507192107241)) (node (lf 118208171532423) (lf 16845873339) (lf 5839142934) (lf 141304224653501)) (node (lf 106113677910161) (lf 1153027620231151776) (lf 141302345490653) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 138548129792016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 1794253) (lf 68727060930605)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 123709085573265) (lf 1007699)) (node (lf 84122774184073) (lf 11658900734477227950124) (lf 14967087323) (lf 141304224686305)) (node (lf 55528088969221) (lf 11953940565911115702276) (lf 1876069) (lf 3244349)))) (node (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 56630687883271) (lf 61029808136231)) (node (node (lf 6198790635083801870468) (lf 1736788) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 14832738445) (lf 1135037413527748780)) (node (node (lf 117108257235077) (lf 125358687682646) (lf 117108257235077) (lf 117108257235077)) (lf 29140413874196) (lf 5839151123) (lf 136356019618006)) (node (lf 34636831121435) (lf 4362592303) (lf 12839492374438441812044) (lf 3326211))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (lf 26940786663433) (lf 1035945575865442438) (lf 128108608659625)) (node (node (lf 927837190414786694) (lf 126454441230366) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 16040845519) (lf 131957436235950)) (node (node (lf 2080563219) (lf 138553901154406) (lf 2080563219) (lf 2080563219)) (lf 3355754518) (lf 121510330785989) (lf 138555311210682)) (node (lf 53328528793617) (lf 35738221944865) (lf 123710025097375) (lf 3326231))) (node (node (node (lf 40133315338247) (lf 86871082516496) (lf 40133315338247) (lf 40133315338247)) (lf 1044931881915957384) (lf 128106595131529) (lf 136904835670185)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 62128917192777) (lf 141303419347153)) (node (lf 1253401) (lf 16845856923) (lf 122609976533143) (lf 1153060609606910140)) (node (lf 123705863905425) (lf 1613893) (lf 141302345474209) (lf 3326247))) (node (node (node (lf 84122371432583) (lf 98966247473176) (lf 84122371432583) (lf 84122371432583)) (lf 4094009357) (lf 5436448837) (lf 13429788193594314358828)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855234388183685070992) (lf 114912724066449) (lf 679987)) (node (lf 87971199107220) (lf 139100906021045) (lf 16846151899) (lf 141303956250817)) (node (lf 10773348923201055662084) (lf 117111478853765) (lf 59380406698052) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15524a2c4170aa9 0x1cbc3b64947883a 0x155a4a5c3ad1293 0x1bdc3b6494d8a2e) (w 0x21c049800e929f 0x254e086831c92a3 0x4340b649558606 0xeac10e833a92af)) (q (w 0x1f3c3f281ff04ce 0x1e3c3ca87910f2e 0x4f40b64959800e 0x2576351876a92b7) (w 0x11ec05380af01ad 0x1a1c018840c92bf 0x1ce43ae85470a92 0x3c40ca49618a4e))) (q (q (w 0x2596038817092c7 0x1db44b3c6f90679 0x16fc2dc847a92d3 0x25b637f855692d7) (w 0x25be3ae870d0a91 0x5144b8c3030679 0x45c08e800e92e7 0x25de397874a92eb)) (q (w 0x52c4bcc14f001d 0x145c0a2855692f7 0x1594383856a92fb 0x15ae2dd84270acb) (w 0x48c4bfc3ff0a95 0x156a4c1c70d1303 0x1dcc4794985826e 0x1e0447e49878eea)))) (q (q (q (w 0x1d724c3c9871262 0x76c46249898e06 0x60a4c5c93111fa 0xecc137498d83aa) (w 0x74c0c1498f8762 0x264e2f786209323 0x23ea4cac1210a91 0x265e49788c303b6)) (q (w 0x22ea4ccc8591029 0x60c4cdc1e103a6 0x267e42c87e2933b 0x22ca4cec99d11e5) (w 0x60c4ce81e103aa 0x268632f872a933b 0x183a4d1c6fb0c05 0x10b431949a58cae))) (q (q (w 0x26a62168568934f 0x12bc4d5c72f0ed1 0x26be009831e935b 0x1da24d8c5bd0acd) (w 0x26d62aa89b38dee 0x1daa4dbc3f90a8d 0x10bc2b249b98e5e 0x26f61cd876c9377)) (q (w 0x264444d49bf8e5e 0x196439549c1912a 0x2716101826e9387 0x271e44c8121113d) (w 0x9ba4e4c7090655 0xc0c18f49cb85d6 0x273e00a8013139b 0xa8e15382a30675))))) (q (q (q (q (w 0xf724e8c39b0789 0x141c2f549d385ee 0x23fc09088dc93ab 0x276637c876a93af) (w 0x1ef24edc6870ec9 0x1c3c3af479d8f3a 0x1fa441a881a8f7b 0x1c9a4eec26708e6)) (q (w 0xc3c19549df8e36 0x46c00749e18236 0x12b425789b493c7 0x26d632f8728895f) (w 0x3a4f2c2f707a9 0xe0c3b049e7885e 0x99c3d087ea93d3 0x27ae29285488fd7))) (q (q (w 0x9ba4f6c6fd0c05 0x21543dc49ef8e76 0x27c6351876e8f73 0x27ce233848f08d1) (w 0x9ba3dfc7a10f7d 0x1a343b249f58506 0x27e6217856893ef 0x224a4fdc6a30d9d)) (q (w 0x78446d49fd8b22 0x78447749ff91c6 0x7844784a019222 0xbdc1304a03923a) (w 0x281e2f78602940b 0x1d922edc5db0ec1 0x16dc4dd4a098cda 0x28362de85649417)))) (q (q (q (w 0x1ba2507c7350ed9 0x1be43b64a118d0e 0x285639c85849427 0x14ea50bc5ab0bc1) (w 0x1fa41334a198dfe 0xd4c15a83b68fd3 0x192c118825e9437 0x287e24b847a943b)) (q (w 0x17a42f584b90aee 0x288e350876e9443 0x2896175820304c1 0x3a513c94f0aad) (w 0x28ae0a98a29829a 0x9bc02982df04bd 0x289407c830d02ba 0x28ac4bd88b8944b))) (q (q (w 0x197417b825e945b 0x28c609189e2945f 0xc72519c39b0785 0x4640074a358606) (w 0xf1251cc11f146f 0x28f61cd8a3b85a2 0x1d2251fc0990305 0x161c3a54a418e5e)) (q (w 0x2916167885e9487 0xcea523c36d12ed 0x292e1818a498736 0x1d4638b87510a91) (w 0x11ea526c3fd0c25 0x1cf438b4a4f8a4e 0x294e077800e94a3 0x1acc23989991095)))))) (q (q (q (q (q (w 0x295637c89bc9333 0xe841e24a579492 0x21ea52dc1c114b3 0x1cc42d4a5d828a) (w 0x298642a879494bf 0x183c309828f0d39 0x29961c3826e94c7 0x1532533c02f0429)) (q (w 0xdfc5324a698b0e 0x1c530881694cb 0x7c1224a6188e6 0x29b62048a6294d7) (w 0x1802537c3030635 0x1a4c3074a718dea 0x29d6349861094e7 0xcea53bc6fd0675))) (q (q (w 0x7d43014a798606 0x6b41ac83b494f7 0x1e843cf43b58366 0x1e86080853c8f3f) (w 0x14dc53ec6fb0bfd 0x2a06359876a94ff 0xe3c541c72d0ed9 0x2a1e0fa8242950b)) (q (w 0x1d1a544c5170aa9 0x1bec29d4a8b8e5e 0x2a3e1d6876c951b 0x23b2548c1f50c09) (w 0x1752549c8f507ce 0x1d42284a9589be 0x156a54cc4df152f 0xb041e34a9b827a)))) (q (q (q (w 0x5c254fc6f1153b 0x13942e94aa1825e 0x2a961f385369547 0x1844553c66d0e8d) (w 0x1f963f282669553 0x2aae00387950f2e 0x1e563cb8795000d 0x1a7a3cbc0751139)) (q (w 0x1a7e37586f10926 0x1bc2556c3e7089d 0x71c51e4aaf898e 0x5c2558c8ed1212) (w 0x123c2054ab380de 0x2ade0978340956b 0x85255cc52b14a1 0x1d42274abb8066))) (q (q (w 0x23741f388e4957b 0x2b063f58852957f 0x1c42588590f25 0x121c3a34ac38d66) (w 0x2b1e3cb8896958b 0x9ba564c075048d 0xe3c3b54acb845e 0x2b3e08689cc959b)) (q (w 0x2b461f883e91209 0x14f444e83e71149 0x102a569c591021a 0x1be418e4ad58932) (w 0x14e437b874695af 0x2b6e37c874695b3 0x226a56ec6f50bfd 0x205c2394adf8efe))))) (q (q (q (q (w 0x2b861bd826e902f 0x1d2a571c3e70895 0x2b9e29b8ae58dee 0x852574c0330815) (w 0xb445434aeb8516 0x2bbe086831e95db 0x1ca2578c28b0655 0x18ae3158af38e32)) (q (w 0x1c9257ac7710e49 0x71c44d4af78eea 0x2bee086889895f3 0x2bf626f84e510cd) (w 0x2bfe03a807110c1 0xd02580c6950c21 0x163c29b4b03826a 0x1e443c78006960b))) (q (q (w 0x2c0a3c8c1390f1f 0x4e40b84b03875a 0x2c260eb83d2960f 0xd02585c10102d9) (w 0xe545604b0d8732 0x1da43b682a90d66 0x2c46181833e961f 0x1522589c7190e49)) (q (w 0x11ea58ac1010b0e 0x152424b8b178b4a 0x16b458b4b198a96 0x2c6e294800e962f) (w 0x230258ec4090c25 0x1bfc2ac4b1f875a 0x2c8e019800e9643 0x1d1a592c07502e1)))) (q (q (q (w 0x4240b94b278cde 0x2cae0fa82449653 0x2cb618e86f90e95 0x153a597ca99112d) (w 0x1d45954b318812 0x2cd62c585ce9667 0x19b43a6c72f0e99 0x2ce616888a8966f)) (q (w 0x183a59dc08b01a9 0x12542874abb9576 0x60a59ec0db01a6 0xcfa59fc09903a2) (w 0x3c40d64b41825e 0x2d164de889a9687 0x173a5a3c39914f1 0x16443a54b498382))) (q (q (w 0x21643f182669697 0x2d3656086b28fc7 0x227a5a7c4a90d8e 0x14942b34b518b22) (w 0xd7c1ae871696a7 0x19dc1b8874886bb 0x4bc02d817a86bf 0x2d5e04e818496ab)) (q (w 0x66a5acc12f0ab1 0xe04570435d86ba 0x9a4136838a95c3 0x2d76355876896b7) (w 0x152a5afc5bd0bc5 0x6d41e14b618a4a 0x2d961d0876c96c7 0xc7c5b3c6fd0c01))))))) (q (q (q (q (q (q (w 0x2dae20b855a96d3 0x2db62ac86fb0c41 0xf6c1eb82e515c1 0x1d7c304832896df) (w 0x1cac39387030e12 0x1c3c14183288c13 0x36a5b8c2890ebe 0x1a8c3b44b738162)) (q (w 0x99c4cf87d896eb 0x2dde3be8724933f 0x18ca5bcc7190c82 0x2dee38c863b0be6) (w 0x277a5bec2bd076d 0x16ec2b14b7f8f02 0x14ac2db85629703 0x2e1629685689707))) (q (q (w 0x2e1e1f389a30a75 0x219a5c4c6f50e8d 0x188a5c5c07500de 0x21644004b8d8bde) (w 0xc3410b83289003 0x7ac1984b8f84d6 0x2e4e25d86c09723 0x2e5635686af13b9)) (q (w 0x1ca25cbc6fb0c49 0x88c3134b998c8e 0x12c0c14b9b8d46 0x614012832c973b) (w 0x1a8c3104b9f823a 0x2e8e35186d09743 0x17aa5d2c6f50c41 0x1d7a5d3c5ab09f6)))) (q (q (q (w 0xbc44c74ba98cda 0x17a25d5c3d707ba 0x16ec2f44bad8b7a 0x19bc3a44baf89ea) (w 0x2ece1c789489763 0x5fa5dac66f0c09 0x153a5dbc1830046 0x18ec3944bb98b0e)) (q (w 0x19043954bbb8e32 0x2efe2718452977b 0xab41ed4bc180e6 0xe04570898f1787) (w 0xf74177898e978b 0x2c415f4bc787ae 0x2b845e2898f05ca 0xcaa5e2cbc70702))) (q (q (w 0x4043b08bc98e1e 0x2f2e29b853b0b0e 0xcc25e6cb970ab1 0x2e425e7c023004a) (w 0x14c11a4bd18202 0x2f56343875e97a7 0x2f5e48b86a31229 0x27d25ecc4170ab1)) (q (w 0x13431949f5855e 0xcc418689f497b7 0x152a5eec3dd0656 0x1c4c1944bdf8242) (w 0x2f8e1ef845297c3 0x2f7a5f2c7130659 0x124c2f54be78a4a 0x128625080a697d3))))) (q (q (q (q (w 0x15923cfc79f000d 0x1c743194beb8b6e 0x114a5f6c5f30c72 0xb9c5704bef80e6) (w 0x2fce05580da97e3 0xcb25fac43108d1 0x240ae4af195e2 0xd8c5c84bf78016)) (q (w 0xb4416788729723 0x2fee2ef818497f3 0x18925fec4e30da9 0x1d8a5ffc4170bde) (w 0x300e3368c018e5a 0x301642d82d3111d 0x152c603c3fd042d 0xb4c48b4c09865a))) (q (q (w 0x190c2344c0b90d2 0xb4c4374c0d8a0e 0x263c1ed4c0f926a 0x138c42d4c1183b6) (w 0x30562d485489827 0x305e1c2837d04dd 0xe36134826d0719 0x18da60cc5f30c59)) (q (w 0x9c2a54c1b8d42 0x1c1c08f8185183b 0x30362188c0c983f 0x30861c082f107b9) (w 0x1d74611c70b0c29 0xe0c5ee83d6984b 0x309e4f7876097bb 0x30a648683e71271)))) (q (q (q (w 0x85a615c30f02b9 0x1c8a616c02b051a 0x1c6c3944c2f8e36 0x28760448a1c9863) (w 0x2c325ccc7191731 0xe1c5b84b0d828a 0x2f1e0eb8bc696e3 0x1a5e2c1d71789)) (q (w 0x1e4c003479b8f36 0x1e3cc80068f27 0x99a3ccc7e104cd 0x204c23942678fce) (w 0x1f9e40a84728fc3 0x11ca409c81908e5 0x207423948159036 0x2066414852288e7))) (q (q (w 0x148a40dc8250a45 0x20ac291481d904e 0x148e4118522904b 0x17c2411c83b0be1) (w 0x20e42f84827907e 0x20ae41e85f09053 0x1ed22f8c8370be1 0x215c3eb47b590ae)) (q (w 0x20de42b88488faf 0x1f823ccc8570f31 0x215c29147e190ae 0x17c642b85f08a47) (w 0x210a3e8c8590fa1 0x21643c9483990b2 0x1f9e42c87e68f27 0x1ec2414c8591051)))))) (q (q (q (q (q (w 0x21543e947b190aa 0x1f6e42a87da8fa7 0x2032401c8551005 0x215440d480d90aa) (w 0x208e42a88229037 0x1e9a402c84f1009 0x213c3f947a7909e 0x1e42780068fe7)) (q (w 0x204a133c84f04cd 0x20d43d44813909e 0x1eb641a87ac8f53 0x1f2a3e1c8350f85) (w 0x20d440347cb906a 0x203e41a880e900f 0x20c2410c8351041 0x20d43cd4831906a))) (q (q (w 0x205641a88148f37 0x1f1240cc8351031 0x1ff43ef47c58ffa 0x1e963fe87a48fbf) (w 0x1f323fdc7fd0ff5 0x11dc4b047cd8ffa 0x20d6004895e8ffb 0xc6a41dc1f516d1)) (q (w 0x303241ec1f513da 0xffc007483f810e 0x15242a785291087 0xdb445648498b52) (w 0xc1c1828aaa909f 0x193c1fe846a90ab 0x9410b48578a0e 0xc6a42cc32d15e2)))) (q (q (q (w 0x51419e495f96ce 0xa4c3b049618732 0x12643868b678d36 0x16a44b785490a9e) (w 0x30ce1d6897296d3 0x30d6104830f0659 0x3a61bc3a10785 0x19742344c39823e)) (q (w 0x121c4ee4c3b8a0e 0x30f6300860304ee 0x30fe46e841711cd 0x147c620c4190f29) (w 0x239a621c5570ab6 0xf12622c8e90d46 0x81c1964c4785aa 0x2d9e5b3875c9893))) (q (q (w 0x2652625c4f50bc1 0x12645b34b1b9636 0x7d418d4c4d8a8e 0x31461ef854c989f) (w 0x314e5d886f9189d 0x18dc62ac6a10ed5 0xcf262bc70b0e5a 0x71c54a4c598602)) (q (w 0xabc15d80d298b7 0x317e017832898bb 0x9bc5c7cb8f061a 0xf741eb8b71055e) (w 0x1ffc1f94c6197ba 0x18042ff87e103ee 0x2e265c4860098c7 0x319628d851914c1))))) (q (q (q (q (w 0x1d4633c4df08a5 0x31ae1c1889a98d3 0x227456383e718cd 0x13642ea4c6d913e) (w 0xcc40f5860298df 0x14f429b81010df6 0x31ce147869a98e3 0x1d7c3b08329093a)) (q (w 0xc7263ac7030e12 0xa244f74c779432 0x31824f7c7650ec2 0xa3c10b4c618706) (w 0x1c3c194832b005e 0x1e2a63cc7650ec2 0x2e3c1954c7b8772 0xb941374b8f861a))) (q (q (w 0x16c06e42ef85de 0x8e40f58c2d0492 0x31fe098879498fb 0x22da640c38f07a5) (w 0x88c3114c83875a 0x19aa642c5ef0d46 0x1fa2643c637085a 0xce41d2824303e2)) (q (w 0x13642394c898756 0x32362e98c8b899a 0x1e7c3cd8c89141e 0x5b403480610262) (w 0x1cd42ba4c8982e6 0x32462e58c8b191f 0x1b4c2fc87670e01 0x38c0728c910daa)))) (q (q (q (w 0xe943f587e90f36 0x8741978301067a 0x7ac0f881f70442 0x59c0b08249048e) (w 0xce40b74c918202 0xc2c0764c93848e 0x11cc3cd856f0ae6 0x1a403081650b9a)) (q (w 0xe9464987eb0fd2 0x325e39a8768992b 0x326e3658c999916 0x173264ec70f0ec5) (w 0x327e1d287eb1936 0x1dba650c70d0ad1 0x8fc1a04ca38d96 0x1cdc3f54ca582de))) (q (q (w 0x283c3658c8b0ed6 0x32a61118b8c994f 0x25a2655c13114c1 0x1d82656c3ad026a) (w 0x321c3174caf8e5a 0x86c11d86010bda 0xc245554c878472 0x1a843648c869963)) (q (w 0x1fd41bb4c878d8a 0x319429c43778f32 0x32ce2e584cd09b2 0x19c464ac6a91929) (w 0x32cc36a86d30ce6 0x3244649806900c2 0x2aaa659c8a50756 0x7c40fb8221020a)))))))) (q (q (q (q (q (q (q (w 0x32d612482471926 0x205c0c48589191d 0x18463287950f82 0x322465a810b020a) (w 0x13341d283ad0756 0x32de45285d309b2 0x32da65ccb8f05dd 0x1c3dd4cb39966)) (q (w 0x32ce659889e996f 0x1be429c81610679 0x32ee2e5876d129e 0x4040b08c59065d) (w 0x7dc3388a6098b3 0x20544228684997b 0x3306243853c997f 0x4c465e8cbf0b1e))) (q (q (w 0x9f41108c5902de 0x1d04124824703d6 0x32f40b28968997b 0x32ec36a86d30d52) (w 0x319429b4cbb941e 0x41409c879e997b 0x330e0b981710216 0x3316098810502d9)) (q (w 0x331e03480610f3d 0x3234661ccc51986 0x1aa42394cc9941e 0x332e36a86d30ce2) (w 0x1e7c18481310679 0x7c4110821d0fd6 0x3336124824703ee 0x4c4667c30b0679)))) (q (q (q (w 0x33446638ccc99a3 0x32ee65d8cc8998f 0x32ea666c7370ed9 0x14da659c89f1966) (w 0x6d41eb4cbb8b12 0x33562c485ce99a7 0x1a6a66bc5871411 0x1bfc19e4cd9893a)) (q (w 0x337609a816c99b7 0x323266fcc650a75 0x163c6374ce199aa 0x3396055800e99c7) (w 0x2174673c2ef07a5 0xe3c0e281b5061a 0x33ae0aa800e99d3 0x15a41ff8ced82ae))) (q (q (w 0x1c5c2fa842d08c6 0x32144534cef8a4a 0x16c677871d19e3 0x131c44e8c911926) (w 0x339406d4cef89be 0x1d4402d8ce58236 0x32444c183d91926 0x1cec42e889d05de)) (q (w 0x33a467787030e16 0xe3c29281c5036a 0x32523a8c4df098e 0x19cc33882a91922) (w 0x22943a886d50da6 0x332a3a8c1bb112a 0x1d446638a0f1916 0x1d464508af9114a))))) (q (q (q (q (w 0x173a4c1c0070f65 0x4042a48c918b0e 0x322629288a51912 0xc3c2b38157001d) (w 0x126c0534c958e12 0x332e1f98604998f 0x17fc30081f707e5 0x1f84416859c99d3)) (q (w 0x32cc3a88c8899df 0x32261cd889a8ea3 0x3a659c0330819 0x88c3124cf38246) (w 0x33de1d6876e99eb 0x118a3a8c7511141 0x16b44db4cf98856 0x33f6091854899f7))) (q (q (w 0x170c67fc5c108f5 0x2e862f78ba09a03 0x114c12485fd0da9 0x226a681c07509be) (w 0xe0c57c8363078e 0x327c65147518ea2 0x300c3b44d058b96 0x1aa4683c6cf1807)) (q (w 0x161c2c7858908e6 0x34141d28c9f0fd6 0x321c37c833a9a13 0x2772685c76f0eda) (w 0x173435487370b1e 0x3436507876f0eda 0x3432687c42d114d 0xb2c1628d051a12)))) (q (q (q (w 0x3446110879e9a13 0x344e03a83e708a5 0x32c268ac221067d 0xd0419e810b0442) (w 0x2fca652ccd1194a 0x34243a84bf38106 0xe0c57c4cb1913e 0x1fac6704cb19962)) (q (w 0x174c36587690e6e 0x1db2670c2cb058a 0x33843a843a7874e 0x1732658ccb1113e) (w 0x338616282cb1a0a 0xcfc63fc13918fd 0x321c37e81f71a13 0x121436785ff0c0a))) (q (q (w 0x5ba68bc71d0ce2 0x342419a830b022a 0x1ec63d8824503ee 0x1d403482411995) (w 0x1c743648c870f62 0x325c2ce4c879006 0x1e644168d17190e 0x338468583a50fca)) (q (w 0x321468288a70e3a 0x1d0418a88a51142 0x14c43a882cb058a 0xd3c3f54c879962) (w 0x1b2c64d8ca70ed2 0xd3e16582c50ba6 0x17541ef810114d1 0x1d426f845302e6)))))) (q (q (q (q (q (w 0x326e687889c94d3 0xd3e643834f0ea1 0x26ea3a8c1350679 0x321e00789bb82ae) (w 0x3432658c5911515 0x328e65182cb058a 0x1e1416081b507b9 0x174a665c5c90d8a)) (q (w 0xb041ea838f194e 0x1e1416582c51996 0x2ec2653c5c90d8a 0x246c4898ccb8e5e) (w 0x22b42c88c9e99c3 0x329c1b18ce11946 0x32c264fc2cb058a 0x23d44778ca38cde))) (q (q (w 0x327e1688c9f11fa 0x1e64653c7f506e5 0x322a682c34919c3 0x175439883490fd6) (w 0x2e22685c74f0e8e 0xcea686c66f0b22 0x90411d87e50f62 0x1be437a87330c02)) (q (w 0x327e1a78c9e9a2f 0x1cc41a487e1194d 0x1d3c3a384cd09b2 0x343433781f10daa) (w 0xc544528ca78b22 0x327c1a788ad0772 0x1bd43988c629a33 0x346e1a2894898c7)))) (q (q (q (w 0x86c12181f106e6 0x245438e842d0c6e 0x1ffc67485ed0bde 0x162c64587e10ff6) (w 0x1a846318bb10e8e 0x1b4447f84cd09b2 0x244c3378d030daa 0xc541dc8d191236)) (q (w 0x23d268ccc9f069e 0x342a68ec1c7194e 0x7c436883c50552 0x1644686866f194e) (w 0xc544568d1d114a 0x342c2c58c8c994f 0xd9c1b782a90fd6 0x71c1e383c50da2))) (q (q (w 0x246c48988ef0cde 0xd3c64f8d19194e 0x1d3c6828746993f 0x34161c783d8994f) (w 0x1b142e489490f0a 0x2ec41b181b50582 0xb2c33785311a2e 0x2be44568315058a)) (q (w 0x1fac68d8bb09a1b 0xb142988c8b18c6 0x174c266866f0596 0x19bc685858b0b26) (w 0x29a416282cb115a 0xd3c45285251a1a 0x55c4fc4a69993e 0x181403483f293f3))))) (q (q (q (q (w 0x346c3f54d0b8492 0xaa41e283729a1b 0x342c0f88d0d04ca 0x32343f087fb0ffe) (w 0x2ec43a3858b0b96 0x1b4426684d918c6 0x318e3378d030daa 0x1d2a681c5c30ac9)) (q (w 0x318c4524d0b8e66 0x327c2988a69115a 0xd3e4508315069e 0x158a534c66f1515) (w 0x15dc2d94c638e3a 0x1fbc1d287e2993f 0x329613b82dd194a 0x343614e829f0ed5))) (q (q (w 0x345e14e829f0edd 0xe3c62ac72d18a9 0x142c1ec875f0dde 0x346e08081729a33) (w 0x1840b880410489 0x347e3f3881e9a3b 0x20e43f744e989d2 0x120c41cc2dd0d06)) (q (w 0x21043414d2184ee 0x1a41224d238fc2 0x21743bc8d189a4b 0xe0c0e281b51152) (w 0x349e4c783d89a33 0x22a444a87790d1e 0x6ec0da83831a32 0x34a64568d1995f2)))) (q (q (q (w 0x263c3478a830ebd 0x22543bc83d9071e 0x6d416083831152 0x348a695caf90376) (w 0x1acc3b44d2d84ee 0x34c637a85ef1a5f 0xb741318273187a 0x30f63f387ef1096)) (q (w 0xb74699c7990fd9 0x34de00e86049a6b 0x15d442580e30f26 0xce437d86b302de) (w 0x91430082230442 0x1da41d28d3504e6 0x348461e8735141e 0x345c2e684d30992))) (q (q (w 0x34a4695890d00ea 0xb041a781c7038a 0x1d7c62a86ee81c7 0x31561d2833a987b) (w 0x34a638e842d0ac5 0x11ea695c2770d05 0xc2462a4d39884e 0xfcc3cf880898ab)) (q (w 0x8fc19f4d3b803a 0x740b94d3d82e2 0x350637e86249a7f 0xd02071c0e30b9d) (w 0xcea6a1c29d0536 0x17bc3804d45853a 0x352613a874e9a8f 0xfb453f4d4b8cfa))))))) (q (q (q (q (q (q (w 0xd9c6854d4d8cf6 0x260e4c181149a9f 0x252468b83451a69 0x173c0e381c512ee) (w 0x38e1a780e31a96 0x2e326a5c0430c49 0x5ca6a8c29f0536 0x18026a9c0690216)) (q (w 0x1d41f94d558bde 0x1e7c4c1880902e6 0x34fe0348d3e9aaf 0x5cc0b880e10f3d) (w 0x22b26acc24103ee 0x1046a54d5b8706 0x35763ca87f09a97 0x90437e8d210c01))) (q (q (w 0x357e0b88d3d1a86 0x17fa6b0c4831a55 0x7dc69b4d638bde 0x1e3c6ac8d249a6f) (w 0xcba692c841108e 0x18126b2c8fd14ca 0x148a6b3c4850912 0x396299856f01ca)) (q (w 0x1e4a299c2771071 0x1fbc41cc1390262 0x9040fb82dd02e2 0x32ac69e4d6984e6) (w 0x180430286fd1a7e 0x32ae68e8d671a5a 0x1bf429a8ca50bfd 0x5bc1a0833f0f62)))) (q (q (q (w 0xb743f8823b0482 0xb743f7883904e6 0x11423d8c27303ee 0x203c3f8c3f3084a) (w 0x1acc42588511002 0x20bc40283f29003 0x11c4255859d08a2 0x5bc69b85351002)) (q (w 0x200619f823f0442 0x20040b283390489 0x1bf437a876d0ed2 0x14cc6aa86010c0a) (w 0x7142e587b11ace 0x12a435945339a2e 0x34fc3ca8769109a 0x181468e81310dea))) (q (q (w 0x35a46af8d550c02 0x17fa3d8cd171a42 0x34c4400cce90a6a 0x349440488531ac2) (w 0x2016240823b1ab2 0x9146558339141d 0x5cc09c8131100a 0x1bc27084cf02e2)) (q (w 0x345c29985d30f62 0x14ce071834f062a 0x1d823d8c68f131d 0xe0c402c32f0e1e) (w 0x32962448d2c9073 0x1f9c1ca884b1501 0x18046aa86f513ba 0x1fac4234cab9ace))))) (q (q (q (q (w 0x45268ecd2b19d3 0x1bd43b44d218b12 0x277426484a91002 0x1fac3d988091a42) (w 0xf0c1ca8d1d04ce 0x404070833106c6 0x9040fb817102e6 0xb24161831503d6)) (q (w 0x99e0e385d30902 0x34746528395141d 0x355437a8b0e9003 0x1802400c8010c02) (w 0x1da41ca86f51a3a 0x120440084a90ede 0x38c1a785d304ce 0x14cc16482c3038e))) (q (q (w 0x14ce1ca8ccc84cf 0x202440885890fe1 0x1fc63ca879f102e 0x18b2400c4890bfd) (w 0x17bc6a54ca5885a 0x3486292854c9a3b 0x5ba692c66d0eb9 0x1c0429180e501d6)) (q (w 0xd2c1a287490bf2 0xb744a487ed1a6a 0x34342c58591038a 0x34ba072c2730e5e) (w 0x29416e80c9099e 0x1ecc41b87a70fe6 0x45401e8d1d0f5e 0x5c40b980e11306)))) (q (q (q (w 0x9cc12081f701ca 0x1cbc68685930b22 0x174c2548768807b 0x19f413a87488193) (w 0x34d41d2894881cb 0xd2e3978d0d038a 0x5c411183391501 0x212c16e806f048a)) (q (w 0x3243f087e70fda 0x164c18a803d0696 0x1cbc0728d0d0b16 0x4543f087ae807b) (w 0x7dc0b8817301c2 0xe541e141158482 0x32ac4ee87450483 0xf40e380c9022a))) (q (q (w 0x162c2c98591062a 0xf639780e51a1a 0x1d0c08ac5f90e01 0xd2e56e874885bb) (w 0x260a267c4c908a1 0x138422945f981c2 0x19f453880e48e87 0x38c01e826681cb)) (q (w 0x85a01ec8a5069e 0x18458340e38d1e 0x1e9e00d824484cf 0x27723d9c2771a91) (w 0x1a412447f38192 0x14944d4483783ee 0x2a061cf83c494e3 0x2742655c23d067d)))))) (q (q (q (q (q (w 0x1042fc4d2b807a 0x34b6123817102e6 0xb741a5834506e5 0x207412187f903e2) (w 0xcd419c8d57000e 0x252441b82670262 0x14942a4810102da 0x162c2c38315113e)) (q (w 0x20d400747f98b26 0x152434787390236 0x1d943b0898119f6 0x1de428582fb0a4a) (w 0x227442e889f115a 0x1bc44d8d5b1152 0xc54696805b00ea 0x32bc064481d906e))) (q (q (w 0x2072696c779102e 0x161c01e834f0ff2 0x34b445447f99a56 0x99c3ca8d5b115a) (w 0x162444d8d53198a 0x34ac3fc85910b1e 0x15223fcc587069e 0xbec292898119ca)) (q (w 0x227442e889f0a16 0x1d444a881d9152 0x278c2a44cc580b6 0x227c04780830a4a) (w 0x225440e889d10ba 0x2076255876e811f 0x4046498cd10fe2 0x227c11185250a9a)))) (q (q (q (w 0x114229848507be 0x3314123808f08a2 0x6ec0e285cb15f2 0xf41a78587036a) (w 0x1fc601e87f9106e 0x278e1ec838f0ed9 0xbec3b0872d1ab6 0x22b4454885d0ef2)) (q (w 0x33160da81c51ab6 0x1fe43f8859115f2 0x173c3f8c34f0b0e 0x33960f586048ff3) (w 0x29fa695c36312ed 0x226a696c47f0906 0xd14560408f811e 0x1db4154861f0d66))) (q (q (w 0x113c22984c90ed2 0x25dc39787470bfa 0x1d412481f1048e 0x34c642686b29a5f) (w 0x1d843968c930ed9 0x22a43bc88390202 0x9240f58d5b115a 0x71404780751a5e)) (q (w 0x2be40da81c70376 0xd3c01e87f10ff2 0x324e17986ee811f 0xdcc69bc3450ed9) (w 0x1d2c3ca82810fee 0x14e437b851b0e8e 0x71c18a806102ce 0xd1465a4373906e))))) (q (q (q (q (w 0x2b9c37f8161067a 0x329c2fe85370a7a 0x9240f88247043a 0x71c18a837386e6) (w 0x1fe40478af9198a 0x23e3f8803d069e 0x180a65ac7370ed5 0x125c2d94cc58bda)) (q (w 0x1a846494d3d8a96 0x34fe57c87f89927 0xcbc24b8c9f1929 0x118a64ac5250a96) (w 0x1514007842f0106 0x260463e8c950236 0x227442e8cb90a16 0x149411c8785112a))) (q (q (w 0xf643508acc98fb 0x217428582fb0dde 0x19b463e88a9113a 0x2b363a0872f0e8e) (w 0x227442e82fb1a31 0x2b3463ec8ad1152 0x7140dd81b50b92 0xd8c4bb8d5a959b)) (q (w 0xc541b9889e992b 0x7145668c7d038e 0x10cc2624373992a 0x170c05984f90d6a) (w 0xde40c58350959b 0x1f043f283370e5a 0x1e540b7875f0fea 0x283c62c868f0f1e)))) (q (q (q (w 0xf641c7898f19a2 0xc5417d88ad0ef2 0x21740dd81c7036a 0x88410e88a9038a) (w 0x34bc0f581f1112a 0xdcc03a8249048e 0x6ec69f8837192a 0xd3c3f8808f0ff2)) (q (w 0x2114340403d807a 0xf4452408f902a 0xd3e2c885ce807b 0xdce1ec87b10de5) (w 0x1fa2120c3670481 0x22821bcc2c30592 0x2bc4604403d807a 0x1f064c0830f0236))) (q (q (w 0x14da3f8c53313b9 0x1cec3b147f98a32 0x295652a833c906f 0x5c2604c2230489) (w 0xe943f44c59826a 0xbec0eb83d898fb 0x142c0eb8372992b 0x18021b9c77905f6)) (q (w 0x145429b4cb984ee 0x34be2928d289a33 0x11ea69fc42d08d1 0x10326a4c4f109fa) (w 0x355e2a4854b092e 0x16ca6acc00b0236 0x1cec3af4d5f88f2 0x330e66184729ac3))))))))) (q (q (q (q (q (q (q (q (w 0x1d7a6b4c34f1271 0x35ae1378a650d1e 0x1c6c2928aa10acd 0x152450f854a9adb) (w 0x35be1618a80943f 0x29226b8c4d308a5 0x13242e94d738df2 0x9bc1a183769aeb)) (q (w 0x1bcc378868f0d6e 0xf0c1e282750582 0x19042e98343898e 0x35bc52b8223122a) (w 0xe6c4df891b0ee2 0x35de01e83151ada 0xf46bb8d6d11dd 0x146465d4d778f2e))) (q (q (w 0x163c26985d49977 0x35ee19c81709af3 0x114c26484d31985 0x295c6bd83e7141e) (w 0x226c452889d1987 0x35de3cb8d771af7 0x35f62928c910a8d 0x15a268dcd1b143d)) (q (w 0xf7c55e84111542 0x1c6c2928d7d113a 0x1dc41a14aa1807a 0x26fc320891b0ba6) (w 0x87418a8aa1122a 0xf452b82230736 0x17042e18d1a8687 0x149462c88b31543)))) (q (q (q (w 0x35dc3cb834311de 0x22a21a1c7971af6 0x137c2e94d1b9476 0x35b466189169aef) (w 0x1b526bdc03d126a 0x28f46bd4d7d8cde 0x23bc5498c669af7 0x1e5c6b68d7b11f2)) (q (w 0x35b61a1803d1562 0x149462c8aa11181 0x24d447c8cc3122e 0x35b41a18ab10f2e) (w 0xd0e1a18ab11aee 0x1b3a3cbc4b30a1d 0xaf45704aa18ce6 0x75c5e38bc516de))) (q (q (w 0x136e26d85d49563 0x2f1617882e704dd 0x21a262cc223114d 0x1dfc4ef4cc389c2) (w 0x15b21a1c03d0686 0xf9c6384d6d8822 0x35fe2c38a8a9af7 0x36062b687110c65)) (q (w 0xcaa6c1c3350e01 0x137c4544d858e2a 0x22746c4c5d31b0f 0x2b9a1a1c3431b17) (w 0x29fa638cc7106c6 0x21726c6c5910cde 0xf3c016802701ba 0x125c198840d0f2e))))) (q (q (q (q (w 0x33cc2a589eb1646 0x14946ac877f0872 0x33cc0ab88948f2f 0x27ac24b8c9e99e7) (w 0x158c2b48cf30a96 0x30c46ac86650f2e 0x1dd43bf871b0a4a 0x22a463688a48f2f)) (q (w 0x172457c877f0f2e 0x6ec0da803d0472 0x219a1a1c343038a 0x277a3cbc8b51562) (w 0x28ea1a1c03d0686 0x31b644d88a90732 0x34e264fc5251301 0x2d4c2b4858107f2))) (q (q (w 0x46c0aa80ff0a96 0x3a2c0c525061e 0x103c2334d8f93f2 0x327c0074d9193e6) (w 0x16064fc871b0b02 0x29524fcc71b0a4a 0xae411a4a558736 0x22a26c9c6330c5a)) (q (w 0x11a2664c39b1992 0x144a6cac0830a16 0x22526cbc46913e6 0x9c2304c6d98da) (w 0x88c5814d9988d2 0x367620784609b37 0x1a8c6cfc3a10edd 0x368e08d854a9b43)))) (q (q (q (w 0x1c6c394865918d9 0x27e61a1803d13f2 0x90a62fcc5f0655 0x332448b4c6d8446) (w 0x1c6c394865913f2 0x34e24fcc343007a 0x27e2664c4590946 0x321447b49f9947a)) (q (w 0x191c4fc88f511f2 0xd0c38d87290cb2 0x2adc2b249f9807a 0x24ec6cd88c0956f) (w 0x369e397895c9b4b 0x1cfa5d4c3631751 0x8ec368473f8af2 0x26aa6d4c601171a))) (q (q (w 0xd3c4a14dab8d46 0x14b4007434f922e 0x35a66b489129b5b 0x8e46d287c11b1d) (w 0x24fa6c7cc9f0a4a 0x22f26d2c8bf1296 0x36941118c851606 0x1dfc2928d8f0b02)) (q (w 0x1ca432387270eea 0x328c48a45818e36 0xd3c6b48c85127e 0x1dfc3ba86470b02) (w 0x1c6c4fc87270e52 0x22a21a7c03d0686 0x1dfc32388a519e2 0xd3c57c87270e52)))))) (q (q (q (q (q (w 0x228401e871b0686 0xd0e05580d2807b 0x22e21a7c545065d 0x38c1944581826a) (w 0x1c0c384875f18be 0x17bc3518da881c7 0x35a625b86c093f3 0x1d0a6c7c8110849)) (q (w 0x19ec2ff474380e2 0x12642064da587c6 0x36be02284209b53 0x1a041fa88071089) (w 0x36c6113833a908b 0x8a419f4db3872e 0x1f943cd8c7f1b6b 0x129c3104db78fd2))) (q (q (w 0x36ee2e98db98952 0x236040808d001d 0x3626dec4110895 0x7f26dfc0db0042) (w 0xdb43a44dc184fa 0x37162d0847a9b87 0x157c21d4dc78b4e 0x16c26e4c0550972)) (q (w 0x1a022d8c5b508ee 0x1caa2dac7991082 0x373632c8dcb8efe 0x373e0e284e10ba5) (w 0x29a6e8c1470455 0x374e06c80db0042 0x16fc6eac4ef0bd1 0x6b415d80be9baf)))) (q (q (q (w 0x1dcc39340bf835e 0xa424f80a6835f 0xa606a80db050e 0x1b426ecc4b9087d) (w 0x21c0074ddb8cde 0x5fc0c181171bbb 0x24c08e81849bbf 0x378e3bd8bdc9bc3)) (q (w 0x1d722edc5d90bb5 0x16a42a74de58eee 0x37a6343875c9bcf 0x60c095800d0145) (w 0x31c26f5cbb702fe 0xd8c5214c7187ce 0x37b6026843c9487 0x37be2b385690b76))) (q (q (w 0x2f6a4d8c1511361 0x1a2430b4bdb8096 0x37ce60d876e9be3 0x6126fac66d0bfd) (w 0x1dd43934df78116 0x37ee3b887269bf3 0x17526fec6530e51 0x12e421e4dff89ca)) (q (w 0x14b42b48e018ace 0x53c0c14e038e36 0x381e03f81d11c0b 0x382635284150c41) (w 0x14f2705c14b001d 0x54c0c14e0d87ce 0x38c63a4e0f80fe 0xcc305821681c7))))) (q (q (q (q (w 0x5fc02481849c23 0x6141e883309c27 0x301a70ac0270066 0x1ffc1fa4c0787fe) (w 0x2bc410b4e178f1e 0x1d8a70dc32d1c33 0x1cdc4ee4e1d8d2a 0x1dbc3b684ab0d56)) (q (w 0x2e5c4a24e1f8aaa 0x1a2c1078610972f 0x18b4315862e9c43 0x388e2f986108c57) (w 0x183a712c64d0e49 0x1e22713c63b0be6 0x14942b44e298cb2 0x38b6603854e9c57))) (q (q (w 0x18aa717c7711c49 0x18ae38c863b0be6 0x38c638c863b0e49 0x1da2719c77513bd) (w 0x1b741ea4e358d52 0x38e613e8d229c6f 0x38ee099813b0f3d 0x38f640b84731886)) (q (w 0x104c71fc4af0961 0x26247174e418d52 0x14942a34e438d0e 0x391e5788e109c8b) (w 0x339a724c3e70c05 0xff42a34ce783ae 0x39360388bbe9c97 0x1d92727ce2d0659)))) (q (q (q (w 0x141c3794e518b52 0x395609e85589ca7 0xcf272bc5f30e2d 0x1cbc3804e598736) (w 0x151c01885489cb7 0xcac1878b229cbb 0x71c0b64b238662 0x39860df8aa29cbf)) (q (w 0x179a731c5070bc1 0x18b2732c7770a1a 0x8241984e678852 0x16ec27785e29cd3) (w 0x39b638e8ca49cd7 0x66a737c4c70895 0x1c742b44e7186aa 0x39d614782149ce7))) (q (q (w 0x60273bc1d302fd 0x1c744d44e79813a 0x39ee306854c9353 0x367273ec3fd0a95) (w 0x17cc5264d9d9b32 0x3a0627b85e89cff 0x3a0e2b384b90ad1 0x1712742c71b0acd)) (q (w 0x3a1e2b385690972 0x152a744c3030ea1 0x1522745c549092e 0xb3c1e24d3d9a7a) (w 0x3a3e3c0872a9d1b 0x3a22748c3030e01 0xe6c4ae4e89875a 0x3a562d3854e9d27))))))) (q (q (q (q (q (q (w 0x3a5e2b180550acd 0x159274cc4990d35 0x3a760ab8e9b886a 0x3a7e38d85251d2d) (w 0x2dda750c1570ad9 0x1a1c3084b778e36 0x1c1c30387229d47 0x1032752c96f1bce)) (q (w 0x295a753c6870d1a 0x4f40b84ea98446 0x3ab6042825e9d57 0x2a8a757c52519f5) (w 0x263c1e94eb1838a 0x3ad60da85ce9d67 0x6ec2e74eb78b0e 0x3aee21884669d73))) (q (q (w 0x3a5a75ec70d0ec1 0x1d9275fc7030e1a 0x16f44dd4be997d2 0x13ec1fd84629377) (w 0x3b0e0dc83c29d83 0x484762c3fd0a9d 0xc3c29680fe9d8f 0x11ea764c14d022e)) (q (w 0x3582505c56b1416 0x54c74d4d618d0e 0x282a765c5bb1d37 0x21c0a9842f1d82) (w 0x3b362948e7c9d83 0x27a250ac5b71429 0xe6c1e04ecf8ef6 0x14942dd8c629da3)))) (q (q (q (w 0x1c343ae4c638866 0x123c24985471da7 0x3b5e04984629dab 0x171a76cc1e10bd1) (w 0xc0c72c4edb83aa 0x1a7276fc13d1dbb 0x14ac74b4ee18526 0x3b9632487289dc7)) (q (w 0x26a2773c2d10da5 0x27442c4ee98a5a 0x193c1fe846090b3 0x1baa775c42709e2) (w 0x12d42314eed8d72 0x3bbe0a98565010e 0x15dc778c43d0ac5 0x3bce74585b308f2))) (q (q (w 0x391277ac12113d5 0x14ac2b34ef787fa 0x3bee388860e9df3 0x1c443098e750c1d) (w 0x3bf6283846a9ceb 0x60a77fc1191d99 0x19b436a4f01810e 0x3c163bb89da9e07)) (q (w 0x151a783c5770b89 0x4841964f098b52 0x9c01881809e17 0x3c3e23b85c49e1b) (w 0xcb2788c64115e9 0x602789c209022e 0xa3410a485990b2 0x63e0c783609e2b))))) (q (q (q (q (w 0x103a78bc36d0785 0x3c662308d990932 0x36b278dc96d067d 0x1c742b285670872) (w 0x3c7615986c09b5b 0x3c7e104830d0651 0x10fa4e5c2df1395 0x118423584bb009a)) (q (w 0xc42a2840e9e43 0x29c638e8a709e47 0x3c961d283ab13b9 0x13543a384850895) (w 0x70442f4f278cea 0x43c3cf4f298392 0x16445734f2b820e 0x2d0e0778b429e5b))) (q (q (w 0x28562d1852b1429 0x11ea1acc3590335 0x289a797c4ef09f6 0x8412b4f31827a) (w 0x8c12b40218056 0x215418e4f33805e 0xd661ac81ac90ab 0x3cd638381190a95)) (q (w 0x3cde27081bf0ba5 0x26da79cc5351469 0x34540ff49b78b4e 0x1f943cd87d3028e) (w 0x9f43a74f3b8fd2 0x156279ec3710636 0x3cfe0a3833f008a 0x289a7a0c4a70845)))) (q (q (q (w 0xe845134f438736 0x3d1e28b8bd89e8b 0x3d12624c1231891 0x19b43004f45826e) (w 0x3d2e406884c9e93 0x5ca4d9c9b30aad 0x16a477a4f4d80de 0x3d4638a832c9e9f)) (q (w 0x3d4e2d5869b0ebd 0x39f27aac1d307ad 0x17cc6524f578a4a 0x3d66243844a994b) (w 0x3c2a7adc1e107b5 0x17527aec7290e12 0x4bc2b64f5f89c2 0x1f0629487c09ec3))) (q (q (w 0x3c7a759c1d31d65 0x12ec21d4f6386f6 0x3d9e042817a9ecb 0x3da611884310c65) (w 0x1ca27b5c4930c1d 0x28227b6c7190c82 0x2740be4f6f86c6 0x16a475e8c149ee3)) (q (w 0x3dce25a85ea9d7b 0x16727bac7350e01 0x1bdc2aa4f778902 0x174a7bcc0c9094e) (w 0xa2434d4f7b898e 0x19bc1b68a409efb 0x3e0604881849eff 0x3ba266bc36319ad)))))) (q (q (q (q (q (w 0x14043794ee9829a 0x16ac5f44f838d1a 0x77c28685e897d3 0x3e1e2928c149f0b) (w 0x3a12791c4971e45 0x124476a4e858a4a 0x395e38c8e569dab 0x1ff2721c7711c85)) (q (w 0x16546a647fd8b4a 0x380e0068e029a9b 0x3852679c0ef19e5 0x1c0c62b4e158062) (w 0x39613980e498af 0x393a6afc4751abd 0x2c0964e4f95e2 0x1c1431a41298252))) (q (q (w 0xc3c789412d8c62 0x18d62948d588c63 0x3902696c4811a59 0xc46c84d598996) (w 0x3bc5c24e4188ce 0x3c4e0fa89cc970b 0x3e262c4858f08e5 0x39ea53dc5ef14f5)) (q (w 0x1d843b288050e1a 0x2e2c52f88829f17 0x2a9466b8a9094bf 0x352c5554cd7907a) (w 0xc6c14e834501c2 0x29e419f8243063e 0xc6a14ec2230606 0xc0c14e824304ea)))) (q (q (q (w 0x91418189af0446 0x7d414ec5ef0446 0x1e7c4138700935f 0x106420b8141066a) (w 0xfa42aa85571292 0x145c29b851707ce 0x3e360fd831e866b 0x2bd27c7c13d1299)) (q (w 0x12643b24f918cb6 0x2f7c7238f0a9f27 0x48439387070e12 0x2abe3508aae9c8f) (w 0x3e5609e807502dd 0x2ba27cbc5090bd5 0x183c3088f99892e 0x1562721c6871c86))) (q (q (w 0x3e6e20b851f0266 0xcea7cecd5d05b5 0x188a7cfc345068e 0x182c2064a7794ee) (w 0x2f7c7458fa18066 0x2140074fa38242 0x3e9e20b86209f4b 0x3ea64958ca911a1)) (q (w 0x31427d5c5ef1f4d 0x3eb62aa844b0a2a 0x1d927d7c13d02dd 0x4aa7d8c68f070e) (w 0x17fa7d9c00d0012 0x1bec1f18fb58ce2 0x504185833e9f6f 0x165456285369f73))))) (q (q (q (q (w 0x1e3c3d781109f77 0x80613982008223 0x5fa6fbc11d1bed 0x3c6a7dec14d022e) (w 0x38647854fbf827a 0x7840c24e198242 0x2b841178ef29f83 0x74c1e68bf704ae)) (q (w 0x240c28e5d0302 0xcc41c187090122 0x1c544c08121040e 0x272c1ed4ef39892) (w 0x3f164a488ac9f87 0x289a756cead001d 0x95a513c145075a 0x18c431a4fc7845a))) (q (q (w 0x4847098b57001e 0xe0c4bb89309f93 0x2c6c195858706c6 0x3bcc090800d061e) (w 0x2874503892a9f97 0x152c7d189cb07be 0x1c541868a2503d6 0x39a419583311252)) (q (w 0x6047e481d302a6 0x3f2c0078121010a 0x252c4984a259de6 0x74c45d8a250706) (w 0x3ab2512cef31f92 0x9440c24ead9de6 0x27431a4fa3879a 0x3e8c104825f1d5a)))) (q (q (q (w 0x10fc6cb4ead8242 0x8bc69e869f08f2 0x14a431a814d0572 0x9ba34fc00f04de) (w 0x3c04289cb1f8e 0xcb41c0837b061e 0x3e8e77981210662 0xe0c1bd83d10d3d)) (q (w 0x92c10182091de6 0x14c0c281dd049e 0x4847d1824d0302 0x2c8c5f38c2a8497) (w 0x74c029824b0656 0x48412681850302 0x3ad4512424b9f46 0x3c70989950b0e))) (q (q (w 0x3bcc195830f0e2a 0x155c450424d8242 0x173c2c389950a2a 0x6140da8a2502a6) (w 0x3ab41298181025e 0x4847d1824b049a 0x93c6488b1a849f 0x3ab41298185036a)) (q (w 0x28947d1824b049a 0x2172125c1211de6 0x24220dfc895037e 0x1792126c4e509c2) (w 0x15bc2e6424f9ee6 0xa6c15286d28d3f 0x3ab637b8e34944b 0x1b3c3698277197d)))))))) (q (q (q (q (q (q (q (w 0xcec02081489de7 0x30d431a4f73867a 0x15c2b24fa38236 0x1342b24fc780a6) (w 0x5546d64fc98092 0x27727e5c00b0b7a 0x180c30084870ce6 0x1c742168b829f9b)) (q (w 0x3f4609b89b29f9f 0x108a7e9c9670ed5 0x254a7eac79f1022 0x13dc23d4953860a) (w 0x1a543ae4fd78a06 0x1c442a64fd996ce 0x174c24085ce9fb7 0x3f7e38d8af49fbb))) (q (q (w 0x37ea761c3a11d85 0x1dc448b4fe18e36 0x1f741154fe39236 0x204c4174fe58f36) (w 0x39fc4904f779eee 0x329273fc901123e 0x10645614ca58c7a 0x2b0e4a285550956)) (q (w 0x3f9e48f81f5119d 0x3fa648684e110ed 0x35a7f5cf2b08e5 0x1a3c14686ed0986) (w 0xa3c14186ec9fdb 0x3fbe3c787a28507 0x3fc60ff879b0fa9 0x1ba27f9c4df0da5)))) (q (q (q (w 0x112a7fac68d09fa 0x188a7fbc4c90826 0x29e27fcc33f0dfa 0x3ff61138ffb8756) (w 0x16ba7c9c4971f25 0x3ffe3af87650e72 0x962800c1f5063d 0x220a801c25f004a)) (q (w 0x2252609c88f1826 0x43444f5005836e 0x40260f085eaa00f 0x3f607e85830335) (w 0x160e3f0882d0b2d 0x10f42b245738ae6 0x6c7f8500b9b5a 0x185a806c31b063a))) (q (q (w 0xa9453c42118422 0x163479289dd1372 0x403e1b883690b2a 0x209a808c4130aa9) (w 0x404e20b84191e56 0x44280ac1f90635 0xa7c359501781c2 0x406e1f08a60a033)) (q (w 0x102c01380310309 0xffc08f854ea03b 0x153c0118462a03f 0x1c4c1b0502187fe) (w 0x4f419e43618e16 0x8d431b50238606 0x409e08089cca04b 0x2f7a814c1f50491))))) (q (q (q (q (w 0xcac591902b8e2a 0x18b2816c1211c26 0x108a817c62f00ae 0x3a82818c817101a) (w 0x1cbc19a4ea18872 0x60c0778184866b 0x40d61118a78a067 0x376a81bc6a31fe5)) (q (w 0x7142ea50398d46 0x40f60db8170a077 0x37f281fc10d02dd 0x149477850418e36) (w 0x2772778c71b1d3e 0x88c7df50438cee 0x411e1118246a08b 0x3f02824c4111741))) (q (q (w 0x78c2f5504b823e 0x413e208812ca09b 0x2f8a828c06f048d 0xc42054be380ea) (w 0xcfc37f8e54a0a7 0x2aee55d8610a0ab 0x1c0282bc51f0e01 0x40451a50599046)) (q (w 0x41760a08556a0b7 0x2e7282fc073048d 0x4640c04b9d80a6 0x3c40075061829a) (w 0x6e452c50638062 0x419e1608ed0a0cb 0x3952834ca130675 0x3c2266dc13d19b6)))) (q (q (q (w 0x149472e506b8a4a 0x1f8a837c5a920db 0x7f2838c7d904f2 0xa0430041fd8036) (w 0x5440bd507384f2 0xd941b587eaa0eb 0x251283ccf8920ef 0x88c543507b929e)) (q (w 0x88c6a08a48a0fb 0x41fe1f38a7a9a83 0x1e25cbc417172d 0x51c5e640799fde) (w 0x71c1e24bcd883e 0x42063e987e49fdf 0x420e398858d0e8d 0x922842c7090651))) (q (q (w 0x15c21e508780ea 0x422e18c83c6a113 0x19bc846c1f51aa9 0x42461cd876ea11f) (w 0x369a849c2231495 0x162c5ca50958736 0x426611d8622a12f 0x3e9a84dc4171741)) (q (w 0x173284ec9450df6 0x7ac124509f89be 0x19cc33889dca143 0x5445db8daca147) (w 0x1fc0c150a583aa 0x2ee61ef8bb8a14f 0x10f2854c5150a71 0xf9c29d50ab80a2)))))) (q (q (q (q (q (w 0x4240818db6a15b 0x42c663f87e4a15f 0x2092859c59118e1 0x37042ff48258f3e) (w 0xc1418d4dc18c06 0x315662a8d34a16b 0x17e285bc6ad0ed1 0x20241fb45f9803a)) (q (w 0xf9c63b50b98f3e 0x39455550bb821a 0xf9c2c687f881cb 0x105c28e8554a17b) (w 0x13ae68f84eaa17f 0x180a68fc10502dd 0x1752860c1f707e2 0x430e2698453090a))) (q (q (w 0x134c1f188010ba9 0x431663f816c87c7 0xb6c03580631ab9 0x431e1ca8cb49abb) (w 0x43262538ead0aa9 0x1d1a865c7cb039d 0x1bc27350cd8b2a 0x434635486d2a19f)) (q (w 0x91a869c07508a5 0x8843ca50d58542 0xb441e050d78fca 0x1ccc1b48748a1b3) (w 0x1f9286ec9dd21b7 0xb341e050df8d56 0x1b4c13b86cea1c3 0x3c5e0e38f16a1c7)))) (q (q (q (w 0x204e409882f0b35 0xe482a482f890a 0x632872c13d0076 0x267c115418d869a) (w 0xe7c1ca87e8869b 0x439e5d2895c933f 0x3eea874c14514a9 0x9c0c24fbb8a2e)) (q (w 0x416e1b1905aa1d7 0xd02876c71d16a5 0x9cc18d50ef8436 0x43ce37a8622a1e3) (w 0x277287ac6a316ea 0x1fd41ba50f78952 0x88c5cb50f98f32 0x43f62c589dca1f7))) (q (q (w 0x1e5226dc59309b5 0x8a45e650ff828e 0x440608f8180979b 0xf0453c823b0635) (w 0x32de65b8f72a207 0x1b52882c3e90a79 0xf9c4d151078502 0x442e0e48e8ca213)) (q (w 0x1e52886c0510359 0x12ac369510f821e 0xec0228246a223 0x70c62351138846) (w 0x445e0219016a22b 0x446628b894d0aaa 0x20448898f412221 0x25342aa80430f3e))))) (q (q (q (q (w 0x44464a681410a2e 0x1562889c1470f3d 0x446e71d879f083e 0x20061f688010a6d) (w 0x26aa88ec5710e01 0x44862aa911f8956 0x15522cdc4710b35 0x19f43a451239e82)) (q (w 0x186030816ea24b 0x449e1c1877b18f1 0x3a894c2c107b1 0xe6c3b5512b8426) (w 0x2c361118b0ca25b 0x8061228201048d 0x385a897c2790491 0xd02222c017088a))) (q (q (w 0x43e2898cfd30c3e 0x7e4190513384ea 0x15c45a2513586d6 0x44961b79124a26f) (w 0x1fa40f88cb90485 0x1bd439b83390756 0x11cc25587690ede 0x10c0a0879b0f3e)) (q (w 0x32e61f885170aaa 0x275289cc1f10485 0x121465c513b8eee 0x351c2114cb9929a) (w 0x205c3cf880d01d2 0x26ac39784ab08e6 0x44dc65c4d478086 0x32e628b853b0a72)))) (q (q (q (w 0x44de321850708c1 0x21fc44491271125 0x37846ef513d8bee 0x44fe0f091271852) (w 0x3ea630c86a31f51 0x1fa423883a51c3d 0x1e6c7ea8d170596 0x24b47d481412222)) (q (w 0x24c41c18c790ef2 0x1554021812f227e 0xfc42fb894d0a2e 0x1a8c8884fa987ce) (w 0xb4c1f383f10da6 0x17ac263850910c6 0x27fc89d877b11d2 0x3ea44718abf11d6))) (q (q (w 0xee42fb8f8f227a 0x3ea42c68d469f53 0x161c2aa894d1972 0xf9c1f88539090a) (w 0x1bca65cc5170a76 0x8026a3c6870c9e 0x4b27d4c701066e 0x15c47d44a239446)) (q (w 0x20aa7d4c8270faa 0x15c42118701101e 0x29ac70b511188e2 0x29ae22284170446) (w 0x44ee1f4841314c1 0xcdc888881d2061 0x385c00f82450672 0x10c0a08a6b088a))))))) (q (q (q (q (q (q (w 0x1e6c7d4481d890a 0x145c1f4913b0f3e 0x10c0a08a6b088a 0x155440e8fa9890a) (w 0xf7240ec94d0a2e 0x14ea888c3830ef6 0x32e428b8539103a 0x32e67c78878903b)) (q (w 0x44f620e821f13b9 0xce43f481f10489 0x12ac3b783ab074a 0x5043cf879b1f12) (w 0x253428b85550086 0xce489c87e4a27f 0x1dbc06183ab074a 0x3e2425384ab0ba6))) (q (q (w 0x50403c879f0f2a 0x145c2aa8043227e 0x44e61f383f1129a 0x44e289fc3490e01) (w 0xce43b751399f1e 0x40c400f84ab048a 0x50453584451c2e 0x12142c48fa90086)) (q (w 0x44e44a685170aaa 0x145c29c853b103a 0x1d8454283d6888b 0x20143368ce4903b) (w 0x4c3d348058eca 0x4c00d82488f4f 0xb24560901894d7 0xa9488c8a6b05a2)))) (q (q (q (w 0xe6c3b790690956 0x14cc28b85551d52 0x11147c7889b150b 0x7540ef885e9583) (w 0x1dbc60d892a9f53 0xcac3bd87090e26 0xe0c19c82231796 0x86c28b85550822)) (q (w 0x2f2c19c8fc49797 0x4464009801b048a 0x111429a81011f1e 0x2b0618a8ac1129a) (w 0x445a5e5c1e12221 0x253429b8555003a 0xc542228f8f0a2e 0xdac7684ac19582))) (q (q (w 0x1e543cd87e506f2 0x111454288da9837 0xe9a542cac11f1e 0x1cd423943a78e6e) (w 0x44e63b7876d0956 0x283a8a0c2770491 0x385c4ac913b074a 0x5044e681f503da)) (q (w 0x25342aa80430606 0x145c29c853b090a 0x450e0f989cc9c2f 0x1adc31b4e179c2e) (w 0x44ec8098f74a28b 0x41c28b83e707c2 0x292c10e8c1aa027 0x1554021889b0a66))))) (q (q (q (q (w 0x41c087894d0a2e 0x2a165428e17150a 0x226260dc5a308f5 0x1aac3b74ac19582) (w 0x9240668078a28f 0x32d203cc27504fe 0x1e41ba9149874a 0x3d047ea84ab095a)) (q (w 0x335a256c7950fee 0xa7418d84ad07ce 0xa76181874103ea 0x2a40f680790635) (w 0x40d41d583a50fca 0xfd4236847f1faa 0x1eac79588092026 0xc0c083810f0f2a))) (q (q (w 0x12b61d28ccc80f3 0x256618181ed12b1 0x88c4138caf0e01 0xd8c1ba82750486) (w 0x161c25689590636 0x73414e80790a6e 0x1f243fb897d0606 0x41c79587951022)) (q (w 0x3e3c3bd8e17021e 0x253428b85550086 0x2b0454283b90e82 0xa7634a861480f3) (w 0x228a4acc1f512b1 0xeac3f2407980f2 0x162542c94906e2 0x2a1445640598156)))) (q (q (q (w 0x1e5425689590636 0xc0c0a08e17021e 0x155402180791582 0x406203cc517129a) (w 0x1fac40a82cb10a2 0x1db489c84ab0e6e 0xce4111858f0ede 0x91429b8cbb1a2e)) (q (w 0x4c00e801b14d6 0x25347c784452232 0x111603c85170aaa 0x1dba560c7371a6d) (w 0x9d41214caf854a 0x335e1cd833906ea 0x1acc2c7909f1fa9 0x1dbc89c821d0956))) (q (q (w 0x2a1466b903514f2 0x1fdc25689590636 0x43c795879510a6 0x111418181411c2e) (w 0x253428b85550086 0x140423d407980f2 0x20aa542c4f5088b 0x104c20b8cd7902a)) (q (w 0xb2c16287e49a6f 0x1a1624486849c2f 0x40662ca858d102d 0x4466343864f0c2d) (w 0x166a85ac3692169 0x43c8a1459b88da 0x2a615380a8a287 0x44ea153cd6511b5)))))) (q (q (q (q (q (w 0x22526b2c3e10832 0x20bc29d513b83aa 0x1de4479482f8a72 0xac78a514b8eee) (w 0x1a5464e4f158c2a 0x3b60a080ec993b 0x453620c8065089d 0x183a8a7c8070fa9)) (q (w 0x7540bf51518e16 0x455631c860ea2a7 0x114a667c141199d 0x17cc8aa51578026) (w 0x44fe184913ea2ab 0x21ea8acce0b02fd 0x456e4cd888903b6 0x1b528aec1e11145))) (q (q (w 0x8e403c515f85a2 0x2e245c8874e80f3 0xa9415089b88e9f 0x226c0eb885c9723) (w 0x458e3258460a2c3 0x3cfa3a7c66f0e9d 0x45967958f3f8606 0x1e0c17b8c211821)) (q (w 0x228c0ed8894a2cf 0x17e02f8450a2d3 0x3d4a8b5c1d31129 0x272c4f78f630e76) (w 0x44444e982df16e2 0xd640d949d38706 0x45921acc14f0172 0x1be418d4f538a2e)))) (q (q (q (w 0x45b63f58826a2cb 0xc6c80682730781 0xd941b587e8a2df 0x222408688e2a2e3) (w 0x45d604e8c3aa2e7 0x15628bbc1c310b9 0x2bec43c51798832 0x45e60a3917895f7)) (q (w 0x217289dd13b1145 0x45f644a917b83a2 0xf0a8bfc65d1ca5 0x2c4069518186ce) (w 0x17602e8170a307 0x461617182ed04dd 0x1e54667818d01d9 0x3d4c18f853b003e))) (q (q (w 0x1f1428b8f3f0606 0x9ec13980ca81db 0x9ee3988574831b 0x461e283865d0de1) (w 0x119c231865d0a25 0x40561b59014a313 0x11ea8c5c1df10b9 0x1a9c369518d8a06)) (q (w 0x464603c8896a31f 0x333c8c9c2a10455 0xfa42274fb99f72 0x274e3bd89d2a32b) (w 0xbdc32e8f21230d 0xe0c5e489e8a32f 0x34de69b87009793 0x3d8c32b89cb04c1))))) (q (q (q (q (w 0x53c0bd51998412 0xbac4c7519b810a 0x3d567aa83dd233b 0xe141be89cb1821) (w 0x46863bd8f55233f 0x25f665c897d22d5 0x47400780850305 0x2534097817f022e)) (q (w 0x8b40428256a347 0x25f48d151a59396 0x226444d8cb92322 0x97c328821892fb) (w 0xa941154cb984ae 0x406e1f4901aa347 0x1acc29d84d522ad 0x203c42983ef0846))) (q (q (w 0x1f743ef87e70f26 0x187c152822b0fb2 0x1dbc83487350956 0x1e41cd89bd0282) (w 0x253428b85550086 0x414085879e87df 0x469e13983c6a2af 0x114a8d4c6ab0ed5)) (q (w 0x163469b51ab8902 0x3dd269bc5170e5e 0xfbc4be51ad904e 0x46be2df847a92fb) (w 0xc5428b8afb0a75 0x46ce18a8afaa363 0xc6a8d0c1d52341 0x1b241e051b584fa)))) (q (q (q (w 0x1d241af899f0ed6 0x179a8dbc72f06da 0x23f28dcc77709ea 0xf028ddc7830eee) (w 0xc1c69b51bd9a1a 0x1b4269bc3e71aca 0x1e5480c4d658d56 0x14ec29b8107021e)) (q (w 0x19443439150a37f 0x1de41ea51c19bd2 0x46fc2c68d36a387 0x145c808872f1f76) (w 0x3eee13c81fe9a6f 0x22728dfc4810895 0x3dc6080913b1ee2 0x209c33981f90c09))) (q (q (w 0xe9438086b30fca 0x44e439a8c970756 0x471642983031026 0x468e53c91a30edd) (w 0x1f94066827521e1 0x468c1d583a50152 0x1204245845300ee 0x1e8c3ec81cd238a)) (q (w 0x1e3c3c987ab0f92 0x14ec0878f530f2a 0xfbc619830300f2 0x2a2469b84172022) (w 0x25340a085171e7e 0x1e7c8d640cd92fa 0x3341f483e72036 0x3cfc1819011082e)))))))))) (q (q (q (q (q (q (w 0x25340a08a890a2e 0x3dc429d40cd92fa 0xeac89c41cd8b92 0x9e43cf87950fca) (w 0xc7c240cac1003e 0x122e29a84851e72 0x4bc0a080cd039a 0xc0c0af8a89129a)) (q (w 0x25f461985171e7e 0x122c8d841cd8b92 0x734544894d0282 0x25f428b8f3f0606) (w 0x16240768816839b 0x40440668f890b1e 0x25f47c78c330a2e 0xc742428480819b))) (q (q (w 0x3b6181853b063e 0x32a240d13b02fd 0xc6a13fc27f04ea 0x1f940e5827f031a) (w 0x12bc1d583a50ba6 0x163c7c49139094e 0x6363e48a890606 0x1f40c6848122e5)) (q (w 0x3d4c3ca878f0f46 0x3340768101021e 0xfbc4a6812f0282 0x1e40e68f8f1512) (w 0x30cc28b8f3f062a 0x120457d407992fa 0x17bc7ba407d8202 0x11fc7a083f508e6)))) (q (q (q (w 0x4bc03e85cd094e 0x2044544894d2026 0x14e40878f531012 0xc0c18a80790a6e) (w 0x25f461985171e7e 0x2f141ec4079a322 0x3365c9862e80fb 0x319a076cc3f0aa9)) (q (w 0x33820c6c013003a 0x9fe15481cd8502 0x2c021f7c6491625 0x1adc31743f5840a) (w 0x122e0e48f5e8903 0x12be171822d04bd 0x1ddc28bc50d0bd5 0x25362df91b88f57))) (q (q (w 0x1bba4bec4930bcd 0x120c2254a898d72 0x2e4e3bb8de89627 0x9ba5d2c6a31749) (w 0x7844e94b019602 0x3c7c5f08b009a6f 0x97413082ad14ca 0x82404e86571603)) (q (w 0x3ce63be872a9e3f 0x2b745934f3f8cb6 0xcd62c88334964f 0x22fa7a0c0911f49) (w 0x3b6c2f04f539296 0x11d423b84930bd6 0x18ba7afcb670eba 0x8245804f718d42))))) (q (q (q (q (w 0x2daa7a0cf411603 0x34346b24f75827a 0x3d1e09e8f469f1f 0x196c809c7710e55) (w 0x3b9638c8ee4a1e3 0x184c308803115a9 0x1c14384832d15ab 0xcc418689c4a323)) (q (w 0x164429c49c58656 0x1a9c1138622a347 0x410e33a9042a35b 0xf728d8c1c510b9) (w 0x46e60ed8c110516 0x44328e2c6f51f99 0xa943b5510d80aa 0x47265128fe4a38f))) (q (q (w 0x3d026dec4c71b79 0x3c32318c6310ca2 0xfec30b4bf797ee 0x15dc2d74f418d12) (w 0x39a45f08ad48b5f 0x47361049084a397 0x168c8e7c5ab08f5 0x46f61cf91bca3a3)) (q (w 0x19bc1f38add1761 0x35961638d649763 0x10fa8e9c06302dd 0x4756233846b0966) (w 0x31da8ebc6a10259 0x1c1430951d9803e 0x113c01c8624a3b7 0x477e1568236a3bb)))) (q (q (q (w 0x27728f0c21b067d 0x16344ee51e38d52 0x195439451e58b2a 0x47a62fd853aa3cf) (w 0x427a640c3631901 0x7146ff51eb8b22 0x448e89185cc9bff 0x1bca8f6c5010bd5)) (q (w 0x196c39551ef89fa 0x47ce0fc89dca3e3 0xf5a8fac6550e55 0xe3c66951f7a2d2) (w 0x47e61148aaa99a7 0x2dd28ebc41123ad 0x72462351fb8e6a 0x47fe349847aa3fb))) (q (q (w 0xc7418f836b03fd 0x480e058826ea403 0x7fa902c6c50f15 0x13342e95081a102) (w 0xdf44c78fc2a40f 0x3f0e0e98f55070a 0x1d72904c4d91c3d 0x454634983fb22a2)) (q (w 0xd14905c27921f1 0x483e3b988a2a41b 0x226a908c1c91545 0xe6c4f852139dba) (w 0x204e26a8812a42b 0xf5a747ce8f1145 0x76c8cf83dd233a 0x41c6838822aa33b)))))) (q (q (q (q (q (w 0x6ba4acc1f312b1 0x1c64393519f8e32 0x12fc26183b4a42f 0x13845f752198d76) (w 0x48761c18898a437 0xe0c6fc860901c5 0xf5c5b8898e81c7 0x3d946c95111a222)) (q (w 0x37844bd8dde9ecb 0x2ace0e28ab29bbf 0x3d3290fc1bb02d9 0x3dbc41d5221838a) (w 0x194c3914f6f8642 0x489635a812ca447 0x1ec63af87b107a9 0x1db435586a92389))) (q (q (w 0x184a8e2c3a70ede 0x18ca913c4010426 0x13c4379522980a6 0x1ce45e283fb08f6) (w 0x272c12f522b8c1e 0x3584385922aa45b 0x18ca915c68717aa 0x884818522f819a)) (q (w 0x48ae327922aa463 0x1f26a3c5071a8d 0x1a3423d407d931e 0x2b3c7dd8954a467) (w 0x48d635b8c169f77 0x35845e252378dd6 0x472e10491caa473 0x29ca912c4292449)))) (q (q (q (w 0x3c7c4404a7387f6 0x1adc1374f1f9192 0x48f6347826ea477 0x22aa5b9c2e916e5) (w 0x1ad4733523f8ee2 0x490615686ea9ccf 0x4902921c6b90dd1 0x424c45352418572)) (q (w 0x2aec1458610a48b 0x1a1c381870517aa 0x475a923c64d0ee2 0x18e471151d78436) (w 0x13bc2df85e09c47 0x35415882fca493 0x1e6c8b842b181ba 0x2bb610e8aeca497))) (q (q (w 0x2aea8f1c6ab23c5 0xc6a926c75d0e16 0x874525524f92b2 0x25aa928c79b22e2) (w 0x47444b5c5e5174e 0x1d40b94dd79bae 0x1d742498b66a4a7 0x495e1458614a4ab)) (q (w 0x474292cc2c722e1 0x7b418d525b89ee 0x5f40178612a4bb 0x44f292fc0930802) (w 0x91a863cc97218e 0x10dc319513d80ca 0x331e0168cc6a4c3 0x3292931c71b035d))))) (q (q (q (q (w 0x193c7a04ca58e3a 0x489632192249e83 0x351a7c1c7771f05 0x190c7334d478eee) (w 0x360638e8d809ccf 0xd62852c5bd2149 0x74c7aa4359801a 0x390e3268e429eab)) (q (w 0x3ee2179c2f31fd9 0x270c34d4005800a 0x397420687610526 0x151c24c872b0c0e) (w 0x1c0c2d4875d0e0e 0xd627dcc7730e4e 0x76c8b3435988f2 0x459e3bd919c9fdb))) (q (q (w 0x3c42179c4f905e5 0x196457a4f118e32 0x38bc3828e4295eb 0x390e1fd847a9c5f) (w 0x46762dc85a30bc1 0x21c2932c7711385 0x27c44544b3f967e 0x12cc31652678736)) (q (w 0x13540368a60a4d3 0x49ae75488a694c3 0x1d843b2873b2479 0x13c435c86f0a47b) (w 0x49be2058616a4db 0x70c938c07102e5 0x1ce42d18f5ea4e7 0x1d7c7be83dc9ebf)))) (q (q (w 0x25ce1cd89729efb 0x49d635486a31fa9 0x1aca93bc2810da1 0x29842274f4b9e96) (w 0x7cc18f4a618896 0x6147918462a4f3 0x49f639a89dca4f7 0x5c293fc1c710f1)) (q (w 0x2742940c06f0386 0x361c44e528397f2 0x4a161bf8b8e9b0f 0x1f92943c08b02f9) (w 0x78463052898612 0x2517 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378741267),(3,220453289377796),(16,792726454290980997),(20,66800826099900788803485832),(30,8412530502476195242009),(44,59847953106111429574983815),(46,144128933447737351),(47,360328107061813255),(48,184661330094096391),(60,712789),(62,633898145016036473604085645471),(70,92918531629193),(71,33853944789827131569438764),(84,9961593115210722435078),(95,549707643026093256057979797638),(100,67076719501344),(102,609139043437913678974176051366),(113,9445872513347166314664),(114,309515537338333352333466976260),(118,8486403092793753485364),(126,14161494171),(136,1918569481602930360324),(138,4501496501875354517541),(148,116560313385109),(150,1071984270166769830),(198,508960089105932293),(199,75564874335441879278280851),(215,139104933036257),(223,86871083065377),(230,4021678471983831351342),(254,10773132750418941878293),(256,88255274414892394825711620),(264,8707908163811694452869),(288,68723839295520),(293,8265100717857529208985),(294,1080973868241920017),(295,1153045214430617760),(307,22542136057863),(317,563000537063768090),(319,33551713172779043142451252),(321,8892402627796626940069),(334,9335083949869669654692),(337,3355828239),(339,475422778704764485921533329460),(344,4868293345967529398097962876371080),(366,37782953708079925550268453),(375,106115355779217),(377,626470506219255790949660500104),(410,563003285574426697),(417,53198639737299335484866695),(421,563009333827764284),(422,30829748429675369062522886),(423,66801010733996155004666020),(428,8191286701821508395143),(430,9076816017641746686098),(431,563017031214342189),(432,1022421581635739802),(441,626470506219228780348556173457),(443,4575067281746565644332),(444,1819489987478298665),(454,138551150149807),(467,483359),(474,67102467322050530428240014),(497,3726683708984293662752),(503,140754200354985),(506,9335097462319832473769),(546,1085491219885859022),(569,224306412503116),(576,74357830281905344559308966),(581,436899746289295377),(592,130303671771268),(598,59),(599,8892375574860163776647),(615,436892599463755784),(621,563003284902903825),(628,33853243727977340482420752),(629,33853465129440271045066768),(651,9445818456959310102673),(657,14351972260597132320786),(665,532539),(690,122060220711062),(693,1013428127551529110),(697,3542193743102302847003),(704,963857187447447575),(705,3542193746401240399948),(717,1567320846489067599),(727,1008928926910283980),(728,138553499295956),(730,33853944789819433645621292),(749,9335178524913900683425),(760,213861857525859),(764,3099363781346339233798),(772,9445872513349582291125),(789,136905171460325),(792,9335137994713458876569),(794,1026937826452086931),(834,13429788191944442880044),(847,53332421533776),(927,138555311235258),(929,436889300592959505),(934,68726725247036),(935,6678387956154769383516),(936,34088216158233),(967,213856219611140),(968,1751914000486121476),(969,216055242866692),(970,218254266122244),(971,77378632022259989718745104),(972,213858904293420),(973,222652312633348),(974,3318039),(975,224851335888900),(976,81919790981188),(978,3350793),(979,22542538678277),(980,3318029),(981,9335137992517052792977),(982,3318031),(984,633901773896662836524113854623),(985,68725651152941),(986,3186967),(988,3252503),(990,1153060608666992819),(991,3350807),(992,959377233696587923),(993,3318043),(994,3350811),(997,3318049),(998,3350817),(1000,3219749),(1001,3252517),(1003,3186983),(1005,3252519),(1007,3350823),(1008,213861052039244),(1009,216057927548972),(1010,217707194990636),(1011,216060075294796),(1012,222105241501740),(1013,224854020571180),(1016,3320765255824458498092),(1017,302086689357514680561196957728),(1020,50583642480708),(1021,3350845),(1022,9445872508950864896200),(1024,454917444139106381),(1025,3252549),(1026,633901772789619494721535385668),(1027,3318085),(1030,3252551),(1031,3318087),(1033,307043285439372167850207330377),(1034,222657145061452),(1035,217709342736460),(1036,14942268070955837972498),(1037,14647120165776485146642),(1038,9445872497404247769248),(1040,3318097),(1041,218259904036963),(1042,27204004159657834113449988),(1043,224307217989731),(1044,216060880781411),(1045,222108194734179),(1047,37480242588286357860892692),(1048,3318109),(1050,539804728798110070748749037703),(1051,1139540462862303419),(1052,77380587498735597255950484),(1053,486444288650321940),(1054,454900949786730537),(1055,8892371098750474723463),(1057,959377234770149510),(1058,277331515718200808123054522372),(1060,9335065928324669931654),(1063,138542827675701),(1066,18135842856281024290144260),(1067,8892362091552025682056),(1068,68916188124400893555818644),(1186,56630687973449),(1187,56630687973455),(1188,1024062),(1189,1024031),(1190,76473450434699699634307231),(1191,679998),(1192,110511187443849),(1193,382838957635182617),(1194,46733271146521),(1195,382835107532316694),(1196,2140061025873030168582),(1197,47830903496724),(1198,67077793439806),(1199,486444289120182308),(1200,47833118294047),(1201,102265185853589),(1202,328780366661992465),(1203,8254898198),(1204,507926),(1205,77380587521268440141922463),(1206,5838888982),(1207,9445872506202152935572),(1208,4161183766),(1209,47833118318623),(1210,99516071190662),(1211,8389361724),(1212,716156463526068356),(1213,87421443301508),(1214,77379997225459182223335584),(1215,959382182840926341),(1216,959382182841196677),(1217,3099287203109908037636),(1218,47833453682713),(1219,1157562001754161216),(1220,1153060609405583580),(1221,9297884160865784561694),(1222,1013397337601654920),(1223,106115691282591),(1224,869282149525799048),(1225,60480052568134),(1226,990909030104211609),(1227,9150310206077084893214),(1228,33854018585810625662386222),(1229,869283249036984350),(1230,5645379301272462032926),(1231,222105711403052),(1232,140754200109225),(1233,55530907795492),(1234,8707894651363880632489),(1235,74357498236005668642955430),(1236,1040449725517078678),(1237,1024110),(1238,8389255183),(1239,56631627259945),(1240,9076811512392851906713),(1241,7382687766),(1242,136905708085417),(1243,1013427028241260745),(1244,8389509182),(1245,1013428127148531847),(1246,999489),(1247,1024065),(1248,689133215487098910),(1249,140754200436937),(1250,846776247426293908),(1251,84122639433780),(1252,135802303979668),(1253,106115355779241),(1254,3557064724),(1255,3556843525),(1256,4362469408),(1257,9335065917328211648672),(1258,9445818456959310438560),(1259,7379386762146062336052),(1260,7382482995),(1261,9445872508951536042172),(1262,3320765255823988736044),(1263,17181909207),(1264,117110606307475),(1265,9445602263833278414970),(1266,9445818439365111021737),(1267,968384434159108228),(1268,9445872513898734166197),(1269,120960709206164),(1270,55529901023268),(1271,9445872497403912134830),(1272,7584145470),(1273,1044947826982305928),(1274,105015844151461),(1275,9445872508950931939516),(1276,508966138433806377),(1277,62129655570512),(1278,9297843613625530097688),(1279,6641553030194527731764),(1280,7822144650911939199040),(1281,7895931627206777421888),(1282,8892375584755768656008),(1283,56631627382820),(1284,1153060607593250925),(1285,8302003219252859027591),(1286,1013428126947205270),(1287,745534),(1288,77380587593335931865440464),(1289,507955),(1290,1139534415481462938),(1291,9445872500154973159629),(1292,46733808001044),(1293,105016045396126),(1294,1040442026653720711),(1295,981901830849675412),(1296,9445746390018014355616),(1297,1044962120431878206),(1298,62127776063527),(1299,712735),(1300,968358042658717828),(1301,118207768879236),(1302,689133764974657566),(1303,8892235973167320187016),(1304,117110136283270),(1305,4362567712),(1306,4026966036),(1307,959350843269759108),(1308,117108257235078),(1309,508942496181854240),(1310,62126769381408),(1311,905311496300576913),(1312,8389492796),(1313,121508719468666),(1314,5829819681375976235038),(1315,68725651284021),(1316,4362485798),(1317,4362510374),(1318,8560320698775009566884),(1319,117112150016204),(1320,9076816018191502762162),(1321,83023128215684),(1322,532502),(1323,532518),(1324,35737349390367),(1325,53330676416543),(1326,711652309846917143),(1327,900803498021822473),(1328,2292135137996457148764911801876486),(1329,76171182117838041390874820),(1330,139100905971886),(1331,810742502202318997),(1332,68727060865116),(1333,26391030702085),(1334,623994323909329235074650570885),(1335,4026966052),(1336,1040449725718405270),(1337,9335097462319832735945),(1338,9335097462319832735908),(1339,60480052248614),(1340,4161183782),(1341,463926291520200745),(1342,59380406575172),(1343,486444291267928132),(1344,35737349513248),(1345,2056254),(1346,132506252427473),(1347,454892702644117542),(1348,77380144848943670346776751),(1349,8389492828),(1350,54431530385428),(1351,999455),(1352,486444289657053225),(1353,8412616123095850721344),(1354,508960090381426720),(1355,360328107062009881),(1356,4169401049959085973529),(1357,5839044633),(1358,97311141625888),(1359,633898146676441610708996030496),(1360,508967237811044397),(1361,62128916791313),(1362,454914145604223049),(1363,130300517498972),(1364,70126147164337935236415580),(1365,2140029502323630850052),(1366,454910296508121096),(1367,9445818460804647608401),(1368,1153027619626934417),(1369,436871705521209361),(1370,954878033391034500),(1371,999917328064299046),(1372,9076816018191838306482),(1373,71335183677961894102401192),(1374,328801260268757017),(1375,8412616116498780954676),(1376,499771),(1377,277332119701522291667169853444),(1378,563017029805252677),(1379,109962437271561),(1380,328789163828887577),(1381,1040433780048076967),(1382,8892371093253319286929),(1383,46732801245209),(1384,1026930671908069381),(1385,68916150978666632218845209),(1386,70126147164364328548991125),(1387,67623992074260),(1388,563009333223923732),(1389,68726725247027),(1390,67627213692996),(1391,141303956250688),(1392,106115557138606),(1393,454910296977907782),(1394,68725651431484),(1395,563000536661000252),(1396,954875284611965093),(1397,851279296895164548),(1398,4169419059958408142889),(1399,382835108740366361),(1400,99517749108884),(1401,16712007911),(1402,1139547611433148617),(1403,1139547611433074881),(1404,105559626096665),(1405,98966247743509),(1406,900799097895395409),(1407,756683907134595081),(1408,9335097462316812542088),(1409,2550390809),(1410,436895898602676292),(1411,17593863831559),(1412,7121298999746992791697),(1413,81915763957782),(1414,463918594737381407),(1415,4501510013223724130348),(1416,3557081110),(1417,490934695480574020),(1418,117112081981461),(1419,139103053717710),(1420,1139527817807642772),(1421,8117526758668903694468),(1422,8560320698775009263749),(1423,131951999451199),(1424,47833453846550),(1425,887312492832915590),(1426,328785314934104086),(1427,4612194984565687418948),(1428,238708374114467845),(1429,454892702174330888),(1430,563000534983155732),(1431,6198614968855515676697),(1432,1031445275242299525),(1433,3726571094801937383449),(1434,68725987041312),(1435,130300517253180),(1436,131945757810729),(1437,62870046267194771252543621),(1438,4868332964281059952614886513688712),(1439,69520650935115272243953680),(1440,10133848102),(1441,8191075032088595030158),(1442,1572986),(1443,35737684983839),(1444,53332488495135),(1445,563017030140862524),(1446,33854018585804027250196524),(1447,33551713343925724385755180),(1448,116556621946973),(1449,1108007568553975958),(1450,720660062951104521),(1451,905316444572688532),(1452,83018967040070),(1453,138551351550127),(1454,8188207151),(1455,8302025743298779676831),(1456,118211795779732),(1457,88515048620092),(1458,8187813919),(1459,77380587633869427754893516),(1460,77380587588826834210037908),(1461,56630687899670),(1462,495452589698629654),(1463,9445602264933125587089),(1464,1153060604975915181),(1465,72845455265533977341075592),(1466,8188207207),(1467,1121528813937500375),(1468,136905372786913),(1469,1121523316177813670),(1470,131404458836126),(1471,136904298913985),(1472,9076811512392852299974),(1473,1108009218089869510),(1474,1108003719121903763),(1475,454910296507842580),(1476,563009333827960868),(1477,900799093062967305),(1478,60480052568102),(1479,1026924081684324520),(1480,8388993063),(1481,9335178533710396661980),(1482,4095641104608263618604),(1483,56630687899686),(1484,16711999689),(1485,62129319755817),(1486,91819959591047),(1487,815249399827603589),(1488,62129320009798),(1489,62129655570480),(1490,67627549253702),(1491,9445872500153832251552),(1492,1153060609605869629),(1493,9445818439364976574623),(1494,9445746393866908729503),(1495,9445818456958974943392),(1496,4612194980716322824252),(1497,1564797),(1498,563012082606833700),(1499,87971199107205),(1500,117107921231941),(1501,16711999717),(1502,140754200436967),(1503,508946894630821896),(1504,508946894631018513),(1505,9445602264932722991264),(1506,132504104681649),(1507,1153027620096696465),(1508,9445872497404247711892),(1509,9335065917328211706009),(1510,6912925703),(1511,103366240837765),(1512,103366240018453),(1513,95668787273879),(1514,9445872513900143747260),(1515,1080990368634101844),(1516,463918595878494230),(1517,9076843046387410083975),(1518,9445872482560035258516),(1519,959382182505652377),(1520,124807187701924),(1521,887253111956381721),(1522,124806717800596),(1523,968391031027835033),(1524,9445872500153832145056),(1525,1013430327111630998),(1526,8892371100950437871782),(1527,360328106927792145),(1528,1085473625753428145),(1529,62871559003799854343397511),(1530,8560329696077853819015),(1531,963878632757076101),(1532,1080943079768596521),(1533,9482639885309171630216),(1534,508966136420106257),(1535,463926292795432998),(1536,1139540462862303355),(1537,1139531664621158509),(1538,8855121781692070961176),(1539,7859218307238809895077),(1540,56627600588808),(1541,8855391997672062066729),(1542,8892371098750474584199),(1543,8855464055267173736489),(1544,9445746381770133438623),(1545,8855337958878606925848),(1546,1139534415078768788),(1547,139101174472878),(1548,9076870068535266418886),(1549,1139534415615606988),(1550,959382179284066437),(1551,1112506216687542405),(1552,9445818439364506919072),(1553,1130533264211607716),(1554,77380587570812985120686244),(1555,9445872497403912110252),(1556,9298185943824139460677),(1557,7896021713497137275014),(1558,125355601207437),(1559,140754200363223),(1560,16712007895),(1561,5838905375),(1562,1031423831812767891),(1563,35738154696735),(1564,959350843269857414),(1565,8892344063958369771656),(1566,633901773564598933445542281278),(1567,8486403092793753395252),(1568,14647106647829904506884),(1569,1787976885721022468),(1570,1080990366486618164),(1571,508942496181780497),(1572,959366238378991749),(1573,9445818456959444811983),(1574,5192923331761425261497770068058322),(1575,454896551270432809),(1576,990909030103941189),(1577,4612194980714644938793),(1578,33852284353152725176074256),(1579,1130530513351917630),(1580,15435374631),(1581,4169401060404647960601),(1582,7047444454062500708488),(1583,103366241173637),(1584,77380587534764394274947232),(1585,1040455223410860239),(1586,3136320334185749331972),(1587,508960089106317320),(1588,4169401049958951755801),(1589,139100905971776),(1590,56628070391844),(1591,508960090381459488),(1592,6678284360167790911561),(1593,1080994217999302821),(1594,77380587620358628872519861),(1595,382843355748802580),(1596,77380587534779238151790760),(1597,1157561459784024129),(1598,222105577046060),(1599,218254736023556),(1600,869291495843684413),(1601,116558836432959),(1602,62129320009769),(1603,8191322753158515671172),(1604,1572927),(1605,1837530776884428881),(1606,1837530776884428832),(1607,50583642456090),(1608,14831853600),(1609,77380144848943668064821359),(1610,77380144655278989489987729),(1611,901211),(1612,1837530777756901457),(1613,118210855485512),(1614,9335083946570597949613),(1615,968391031363379333),(1616,1130538760830238870),(1617,563012082607071317),(1618,1071983720276877513),(1619,37782916774043436552929324),(1620,60480052568105),(1621,225202523840102409),(1622,253977),(1623,4161134631),(1624,68726725288021),(1625,1026932878649893029),(1626,7382483003),(1627,212944426952098962589981130756),(1628,596741507091464576815783280772),(1629,53332421550148),(1630,27808430148951558582222852),(1631,37480722248671019093557292),(1632,490942942623146004),(1633,7822068058931142991945),(1634,124801348304932),(1635,13221855373),(1636,4787225613019065034864830428250252),(1637,68727060865084),(1638,507963),(1639,5838979091),(1640,4160954387),(1641,1153027620095909921),(1642,53332421550112),(1643,3763586205431351590988),(1644,1080994217999442092),(1645,47833453936665),(1646,17594266624020),(1647,25692551701197325070286852),(1648,2361457992901419450412),(1649,508960089911697440),(1650,90716957876292),(1651,7121298999747663880337),(1652,200664764760108),(1653,968361341193601156),(1654,118208171532420),(1655,4575211414528975290444),(1656,126451421323305),(1657,7933059317931674083358),(1658,56631426072617),(1659,901151),(1660,7674777890300112208007),(1661,1139527817807634633),(1662,990909030104211589),(1663,1004420928229703839),(1664,122609976574111),(1665,968387732626989206),(1666,9445602263833278414911),(1667,9335043396576731840592),(1668,1787956542407122948),(1669,68725651243067),(1670,8187682863),(1671,118210990497894),(1672,1841994790200295428),(1673,3726625152843020312601),(1674,27490542338055),(1675,401455),(1676,116004651442244),(1677,1080899648857907232),(1678,56631627014151),(1679,382819713698390024),(1680,990910129817288852),(1681,37480832969667857997201452),(1682,1153060609606778989),(1683,77378373745322217581052063),(1684,1040453574143393993),(1685,12684599388),(1686,55531042119757),(1687,1040453574143418569),(1688,14610325770565971460142),(1689,167679415926828),(1690,33852284393686771224117264),(1691,9335065917328211648665),(1692,981902929958609095),(1693,25390246441303524251942918),(1694,9298167939327208341652),(1695,8560329699926614810760),(1696,56629546983465),(1697,3288719382),(1698,27491079413798),(1699,9335137994716411928752),(1700,132505782591689),(1701,56631425687559),(1702,68726255427661),(1703,68725651284027),(1704,56631627227183),(1705,382828510462550021),(1706,59380540940324),(1707,8412674679794329354372),(1708,62128246087753),(1709,106115557138556),(1710,18610672678221916912980718385530798089),(1711,138553499295951),(1712,9445872508951535780027),(1713,59380540940356),(1714,62129655259183),(1715,55531578957860),(1716,131957436063918),(1717,77380587633869974691815598),(1718,9076798001593969721415),(1719,35737282355232),(1720,436891499952111624),(1721,8254922790),(1722,53331616145440),(1723,62128917127200),(1724,436895898267099168),(1725,6936790978778857381961),(1726,563012082606932016),(1727,14832083052),(1728,70126220933327874010955926),(1729,549493036112404503),(1730,116011094679700),(1731,131954817900625),(1732,131947905490976),(1733,131954817900576),(1734,4612194980717128228932),(1735,15053002578593220976646),(1736,70126110207819738898301060),(1737,74357498236005667501834374),(1738,8892375589155761168519),(1739,594281344819589377503037358216),(1740,1044949476249747589),(1741,56627600547865),(1742,70126110207823587592184006),(1743,7382507551),(1744,62129319714847),(1745,959382182505652371),(1746,563005485335814217),(1747,68727060881470),(1748,1067478469435760772),(1749,8389533799),(1750,1040453574142902404),(1751,12027664488512367419431),(1752,56629009989679),(1753,56629211316271),(1754,56628204453895),(1755,255033179362054345897000714244),(1756,56631426162767),(1757,463924644199129120),(1758,114912320364612),(1759,7674638256168252850309),(1760,88255311515560969450618884),(1761,563017030878896181),(1762,1013431426489106636),(1763,123709890928846),(1764,122608969900183),(1765,136905372795073),(1766,136905372541121),(1767,53331213099025),(1768,88859811269304740122779671),(1769,62871669684270893737582734),(1770,9445746397715132653728),(1771,9445872500153563480223),(1772,1035950524204638342),(1773,563012083211083824),(1774,905307647540011140),(1775,905323041642504345),(1776,905323041642455173),(1777,9335065917328211574932),(1778,9335178533710866424028),(1779,1139534415078654100),(1780,9445872513900143747292),(1781,524947029589566527259999912080),(1782,1035941177416278153),(1783,609136020865038158979241525385),(1784,8892375604549394137252),(1785,9076838540037124833342),(1786,130298906689604),(1787,815239503753126021),(1788,139104933036225),(1789,139104933036273),(1790,136905708314825),(1791,508960090381033489),(1792,609136020496080754009288392838),(1793,9187514494832574906515),(1794,720663361822457991),(1795,87421443252359),(1796,508963389319012425),(1797,716156463525970052),(1798,454914145604149268),(1799,968361891083722887),(1800,1049447026616762533),(1801,87971199090823),(1802,9482513769128321556613),(1803,1783487578738401321),(1804,68916630846258663591714948),(1805,8412530547011919970436),(1806,9335178527112722612397),(1807,34155475209904794563493932),(1808,8892375604550803300525),(1809,1085497268072390820),(1810,1153058410315260133),(1811,1121526065091354820),(1812,77682782190777489442808000),(1813,1108003720128938134),(1814,66498779297098099254927508),(1815,9335174030110769184968),(1816,140754200355045),(1817,139104932782273),(1818,8188207183),(1819,77380144853461012930085052),(1820,37480832969667857997201445),(1821,1842020078028251140),(1822,27204041026120539168776196),(1823,495443793135919174),(1824,70126110207819738898407560),(1825,1031444175261343941),(1826,120960709206212),(1827,77380439983340797851664537),(1828,454917444139032612),(1829,1031445275242807497),(1830,508946894630887441),(1831,66498779297103047728365716),(1832,9445872506202488479932),(1833,77380144848956865694474416),(1834,47834259308569),(1835,9224493560170953719986),(1836,4362485782),(1837,68726054076466),(1838,120960574963845),(1839,436884899660742676),(1840,62128916783121),(1841,9445818456959444811977),(1842,76473450434700800018350225),(1843,9076883578784056991945),(1844,1031427680908943508),(1845,8302025743298712903840),(1846,8781695141208057897161),(1847,114903864623172),(1848,119859452272786),(1849,1040449725517054102),(1850,70126147096801536703266948),(1851,869282149525799060),(1852,905316444102901908),(1853,71637304411861567680061588),(1854,1031441426750709908),(1855,574468863618817452035002777672),(1856,9445746397715132317841),(1857,1108003719927685270),(1858,1121518367436087446),(1859,74357203029547646484463766),(1860,3557023769),(1861,117112082899092),(1862,292768063391268881),(1863,136904768495712),(1864,67076786634805),(1865,67077793439809),(1866,1013427027905642644),(1867,1108007568553951367),(1868,1080994217999245484),(1869,999917328669024391),(1870,999917328669073543),(1871,1121518367436087431),(1872,74357461301979076927676551),(1873,9335137996365948010660),(1874,5192923331458787924176897119510676),(1875,9335137999112780685444),(1876,6912745513),(1877,47830903496712),(1878,7583981647),(1879,1139528917520589001),(1880,62128916733969),(1881,7121289985950399848601),(1882,10805321820),(1883,14832377953),(1884,53332488216601),(1885,8560329692229227577479),(1886,9445872500154369015956),(1887,138003609215111),(1888,8449622213886123122823),(1889,35738154688537),(1890,1031445275242733716),(1891,8449599694788474871961),(1892,968373436022988947),(1893,1013428127551135879),(1894,1031441426146295955),(1895,9335178524913699397813),(1896,4362567728),(1897,1153060608667254995),(1898,1153060607123661005),(1899,7674750867053080682629),(1900,9445746397715199697049),(1901,68010305583082145873928345),(1902,4362510358),(1903,47833118318617),(1904,1135039063399170237),(1905,1108007568822427783),(1906,16711999657),(1907,508967236401635369),(1908,1040449724912705683),(1909,8892362086054467592393),(1910,77380144848956864486310063),(1911,64987400661665223802036359),(1912,75264118773201901591314632),(1913,307043285955912527111399260236),(1914,990910129817165977),(1915,1031445275377049801),(1916,1108007568822427798),(1917,1062977070777917636),(1918,8892375602350102446216),(1919,1031441426146336915),(1920,905311496300576903),(1921,130299711848496),(1922,9335137994716412084412),(1923,1008928926910234782),(1924,1139534415078768836),(1925,959366238378950809),(1926,108312164221061),(1927,1008928925903593630),(1928,139104932995303),(1929,55528894308372),(1930,71335072983970160288530573),(1931,4612122903329531928601),(1932,71637415128354257066598598),(1933,5838782486),(1934,131957436039345),(1935,626466878298031264889001279512),(1936,72241878047169870420320452),(1937,125359158239381),(1938,405366852517617708),(1939,4612235519709502054470),(1940,711647912471830561),(1941,1842018980395655174),(1942,563003285440069692),(1943,123709689569481),(1944,5838979097),(1945,792726454291046533),(1946,1112506219103461523),(1947,53331213148177),(1948,136905372795105),(1949,2028456379463271964571826162647044),(1950,563000534513369133),(1951,136905372737705),(1952,1085493418036633764),(1953,5839003670),(1954,47833118138393),(1955,463918596079820825),(1956,130298906689572),(1957,12064675088394053337134),(1958,184665178586120209),(1959,9335065929424987136153),(1960,116010624778388),(1961,126454441418854),(1962,9445602263832808644761),(1963,1031442526463664276),(1964,490936345016475718),(1965,9445746381771072995481),(1966,9187523500931043066009),(1967,633901773527669425849033736345),(1968,9076798001593970114583),(1969,1031430430090764457),(1970,4990064567963310287404148496597126),(1971,6235720156976914792583),(1972,74357498236005667703169159),(1973,8560320698774741164228),(1974,16712081639),(1975,633901772789227611178028793876),(1976,9076843046387410321519),(1977,84023517582448072386084882),(1978,56630687899673),(1979,37480131907821365780660300),(1980,436896998047211552),(1981,14026547232),(1982,5192923331761425220952177470046368),(1983,563012082606809141),(1984,761196308224704645),(1985,9335137996365679403184),(1986,9445818456959444263057),(1987,1139534415213011092),(1988,1837521980522930254),(1989,633901773121805020831254225044),(1990,454892702778163205),(1991,67077793480751),(1992,1139547611433148585),(1993,1153060606586691772),(1994,391853302507315220),(1995,9445746396615218036881),(1996,995412079304810661),(1997,463918595274121235),(1998,2271751207637107473949635981131780),(1999,4094124070),(2000,1049450876786745509),(2001,959376683940782227),(2002,761192459464155268),(2003,495452590436966473),(2004,1013398437112299536),(2005,495452590638293065),(2006,66498779058360583853776966),(2007,47830433693704),(2008,9445872508950931742893),(2009,116560313360519),(2010,508962289807368260),(2011,508962288800735305),(2012,139104932864213),(2013,88255274563517779733061636),(2014,968373436425642131),(2015,5838782489),(2016,1013416029299310728),(2017,9445872482559229943961),(2018,2064446),(2019,122060220457095),(2020,122060220211335),(2021,1040455223410417811),(2022,279804977871408416812245041188),(2023,1040455223679312073),(2024,60478978252825),(2025,7382482966),(2026,30830486416546749686530052),(2027,123709689569425),(2028,77380587633869427217891501),(2029,1022438075987951764),(2030,6510190624),(2031,1139547611097530583),(2032,139104932995287),(2033,9482747966750479745108),(2034,30829305680793252013326340),(2035,8412679160296561352741),(2036,9298059812248247607377),(2037,27203967239144242988359686),(2038,8892344059559182409887),(2039,436884902143983641),(2040,30224768984008543076139012),(2041,508967237542551600),(2042,77380587593335931865243849),(2043,436896997912944708),(2044,60480052051990),(2045,3557154854),(2046,6912647215),(2047,77380587570810235804811452),(2048,454892702778335252),(2049,1044931881915957381),(2050,86863633391633),(2051,116551789518869),(2052,9445746396615688069273),(2053,67103316016415098771914884),(2054,247606143699950350403966746630),(2055,4612104899927212531765),(2056,47834259382345),(2057,139104932995304),(2058,454899300049502253),(2059,1918569482702643314692),(2060,1783494178157273166),(2061,27203967239142594794635270),(2062,7822338331541218001049),(2063,990909029500002437),(2064,8117526773515532419205),(2065,47832916992025),(2066,609138438938087850119192182918),(2067,9999654948),(2068,454892702644117512),(2069,959374484917608601),(2070,959370086870941849),(2071,9076870068535266394247),(2072,30830929165428868883472390),(2073,87971199082632),(2074,56629010014249),(2075,508963389251854384),(2076,563012082741321776),(2077,436899746758729745),(2078,139625333820366856),(2079,382835107062530056),(2080,136904567349449),(2081,37783101318059662709833774),(2082,56630687637529),(2083,56628070391816),(2084,109408991109221),(2085,8301994206003068993669),(2086,9445746396615688069265),(2087,1071984270166507591),(2088,216195324652494865),(2089,954875284611965077),(2090,391851653038546966),(2091,549493036447842323),(2092,14647264289761727758386),(2093,12684795957),(2094,5839142931),(2095,328789163828887569),(2096,968391028141875336),(2097,108312298430598),(2098,35737349382169),(2099,11878801468),(2100,507942),(2101,1139534415213011140),(2102,120960709206149),(2103,1139534415213011077),(2104,252558206272996199300352745478),(2105,55531914371117),(2106,7932820615056929751176),(2107,1842007985816510510),(2108,240188478282967622498522669102),(2109,56630687899710),(2110,463926290513526825),(2111,3800484189480675614761),(2112,30225285519868054475153412),(2113,68726725238869),(2114,135802303979684),(2115,328789163828871193),(2116,1035941177416278183),(2117,2398315446753254703125),(2118,486445391383273513),(2119,4612194981816908029993),(2120,901185),(2121,56629211340841),(2122,68727060881473),(2123,309518561313305554164793163820),(2124,4058747620857078947877),(2125,508963389520404553),(2126,60480052453449),(2127,62128917282889),(2128,90712930852872),(2129,34156176249234388490338350),(2130,1040455223410417817),(2131,720660063086321799),(2132,116004651442196),(2133,1035941177416278159),(2134,454910297112125460),(2135,255033179472752825838554259477),(2136,2140029502324100751364),(2137,6678284360168126455881),(2138,68723436593188),(2139,8188125263),(2140,30226244885681618611650564),(2141,3726625148993857298457),(2142,563005484866117705),(2143,56630956449865),(2144,454917444138770437),(2145,436891499951816712),(2146,1787946645930016772),(2147,2231320098346717336479525887090727),(2148,62128246104143),(2149,14942295080455551303696),(2150,563017030879060045),(2151,6815127335798129937043953392230409),(2152,62127776325680),(2153,360328106927792153),(2154,283753167957860360),(2155,17531121683047830522052612),(2156,508942496182009897),(2157,68726724976693),(2158,309517654139239919536151314476),(2159,1783487582295244844),(2160,508942496182009901),(2161,62129789599789),(2162,47830433603591),(2163,508967237945180222),(2164,5839003679),(2165,887297097791078533),(2166,1040453574143418518),(2167,11207688214),(2168,139104932995241),(2169,67627347927078),(2170,7584145446),(2171,33551012273072582468943916),(2172,4575080794195117850668),(2173,56630687899689),(2174,309514329703916443748513726508),(2175,1787976882365546500),(2176,959350843336884357),(2177,2398355985748044693545),(2178,414377899861377029),(2179,508950742452011053),(2180,454910297179234340),(2181,436884902143926289),(2182,8191250673024489439367),(2183,14647097629632178044934),(2184,633901772974109457307273527455),(2185,1842020077893992452),(2186,508942496181723153),(2187,2619671858843062804484),(2188,9335137994714801275044),(2189,123616465476733266517180420),(2190,441403896880578610),(2191,8389255239),(2192,68725315878991),(2193,807167736801550841577814425606),(2194,563017030409134125),(2195,76472970819353782246613160),(2196,9445602264933595349041),(2197,1031423831544316038),(2198,8188182593),(2199,274745968568901640),(2200,56629614067734),(2201,4575080794195117875246),(2202,454899300049461268),(2203,8892371098750475092164),(2204,224305472921662),(2205,88520954478622),(2206,328789163828887559),(2207,53881573187643),(2208,490917101146767368),(2209,46732801286149),(2210,74357830277398994273820838),(2211,7583809583),(2212,901179),(2213,1157564208629153856),(2214,391853304319385607),(2215,2662693),(2216,77380587552798586611278025),(2217,1013397337601654932),(2218,1085497268072390852),(2219,1842018978516606982),(2220,5903674260050381160580),(2221,869283245211238424),(2222,106113677860960),(2223,508966136890007593),(2224,88521356869648),(2225,8523332621290513662121),(2226,67623992074276),(2227,1139534413736255647),(2228,106113677393950),(2229,106113677860894),(2230,3763586205429203845164),(2231,2028401911310838193864330094723078),(2232,1819489987679658030),(2233,8264952076524132671509),(2234,8892344063958369771673),(2235,79169199546393),(2236,47834259333127),(2237,88521357598736),(2238,88520953937936),(2239,77380144848953015792959657),(2240,562985691710447648),(2241,53199193144132843315757192),(2242,132503634845865),(2243,77380144857960215047700649),(2244,4543769844176793034921651578470536),(2245,123705863905296),(2246,1013429776953229457),(2247,508963388110798895),(2248,74659729681894429093699748),(2249,10847144917140509089798),(2250,382846105198592005),(2251,42540184495352216030265569345459986601),(2252,8449514115399096279176),(2253,6235720160275651002503),(2254,9445872500154771832991),(2255,139104932913377),(2256,9335065917327406260377),(2257,563003285440184340),(2258,58337533773424132162265223),(2259,292766964148117536),(2260,67077793103919),(2261,418877101442629640),(2262,62129319985199),(2263,1013432526336262303),(2264,79171347030041),(2265,83568588398613),(2266,490925348289396781),(2267,1819522976518250549),(2268,9445746381770133381279),(2269,1157557610485874752),(2270,67074571862063),(2271,418877101442646084),(2272,77380587593330983257538729),(2273,9335137974922853712048),(2274,4169419073702907379743),(2275,67074370428967),(2276,279805279438555332391464910852),(2277,70126147101307335890870441),(2278,1112515014659842217),(2279,1139534415615705294),(2280,139103322218702),(2281,328776518169952263),(2282,70126184003803232857030790),(2283,1044962114592628775),(2284,3136216737647807332357),(2285,1112516666678870180),(2286,3800470672084522532871),(2287,126455716831366),(2288,11207589910),(2289,4169464109700120789036),(2290,37782363340203724858834988),(2291,136905708314793),(2292,3726688205987186515988),(2293,563012082338537545),(2294,9445818456959310471328),(2295,77380144848956864352297136),(2296,140754200436905),(2297,250091091644622525645818544165),(2298,140754200338601),(2299,9445602264933594824734),(2300,31131979884579026288918532),(2301,7584145499),(2302,508960088569397265),(2303,1139541013222342862),(2304,722987208486467894123423760388),(2305,837764099362398351),(2306,1157561458710020209),(2307,62128917176352),(2308,279803768650427388405402288172),(2309,4575080794195117850661),(2310,4575080795294830805029),(2311,141304224751712),(2312,62128917061649),(2313,12885336086),(2314,7584145473),(2315,17181909223),(2316,72241841050086833722220694),(2317,436889300593090577),(2318,139101174472756),(2319,436866207963070484),(2320,436871705521192977),(2321,1153058410315161801),(2322,1085494517682479270),(2323,8560320698774204096645),(2324,74357498236005667501695111),(2325,77380587593330981982445756),(2326,8560158547195238596744),(2327,74357793388417197140197542),(2328,252566971723193293893406105639),(2329,1139543212782469326),(2330,9335138000214372655293),(2331,5192923329041194570895914067009712),(2332,77380587593330981445533873),(2333,1085498917339480236),(2334,9445872508950931800238),(2335,141304224686200),(2336,9445818463007429484711),(2337,77380144848956864553672879),(2338,126448199704617),(2339,76473745681695617137934504),(2340,9445746396615621025951),(2341,19647295310230786880356356),(2342,5192923327529889708908190853595304),(2343,18136027355250258721521670),(2344,19647295310228038101286916),(2345,328785314934104084),(2346,77380587633869427754893521),(2347,8707894651363545030829),(2348,14905478154053432549425),(2349,1139534415615631505),(2350,270245118056177705),(2351,574473397570423017886463475845),(2352,74357498236005668105797767),(2353,139104932864215),(2354,139104932995273),(2355,16106971201),(2356,74357719601440902302277839),(2357,15435571241),(2358,77380144830928721678827695),(2359,584377824689800799288105926788),(2360,328780366661976081),(2361,328798508603834385),(2362,34156249905595844747378692),(2363,508967235126427693),(2364,238718270792957957),(2365,564567458740417980666567925896),(2366,4538250364688819142700),(2367,83569393803297),(2368,292756517445353489),(2369,1080943079768530976),(2370,1139536062601142440),(2371,5903647236803349586053),(2372,217706725228588),(2373,633901773084934039686385827993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1faa946d0f312b9 0x2712947c2cd058e 0xeec56b49c594ca 0x41a48eb876e95af) (w 0x467423d52918aaa 0x2ad622a8ab4a33b 0x4a4e2d185b90bc9 0x120294ac39b2521)) (q (w 0xa2c55d52978e06 0x3a55dc5f31c46 0x64c2c252998862 0x4a76087924aa537) (w 0x1d82613ca65184d 0x111c2e9529f8e16 0x3dbe0fa8f6ea543 0x2152951c079113d))) (q (q (w 0x44d689a832103f6 0x1c8a952c13b0aad 0x3b5423d52a78ee6 0x4a4c2f5824f2553) (w 0x4ab65f4847aa557 0x1bc2957c73916cd 0xbec60b92b18d6e 0xbc2a7437386e6)) (q (w 0x4ad62048b1d2567 0x1dec4cb896b1185 0x27ba497c8fb125e 0xdca4b5c3d905ca) (w 0xdce42e88a90c86 0x174a4cbc36506f1 0x147464549ef9ef2 0x26ca7bcc5cd2246)))) (q (q (q (w 0x155c28f855b24ea 0xf0c92c83c4a247 0x4ade05981b2a4b3 0x4ae62f9863d1499) (w 0x2cc0d984b501b5 0x1a4c2018614a577 0x9f413986d4a57b 0x400c1478218a57f)) (q (w 0x13ec23552c184b2 0x2d963968b64a587 0x2c721f7c77507dd 0x227a962c5f30416) (w 0x45c489a52c78b52 0x323e28e8c8ea26b 0x7ec7c683eb13d9 0x14747db881693db))) (q (q (w 0x4b266ac85571886 0x3792965c48f0819 0x4b363468cfb0e1a 0x20542cf8189191d) (w 0x45c426a87c31062 0x1d8c3368d650daa 0x1d041b18365077e 0xc1418e4c8f80f2)) (q (w 0xe948729070a59f 0xcfc7d78a350756 0x4f418189cd067a 0x1a848278cdaa5a3) (w 0x4f4877813d1fa6 0x186496888989fa7 0x147c7f2504f8472 0x4b568eb89b2a5a7))))) (q (q (q (q (w 0x4b5e09e8a9b1e36 0xc0c4e68cab25a1 0x4f452a4cab827a 0x190c89188e8a5b3) (w 0x237409e90e525ae 0x1a430c8faf1956 0x3ebc65588c71f2a 0x2dea034c619209e)) (q (w 0xeac96940cd819a 0x4f47988f1b0aae 0xdac8d3832096f7 0x413e7dc889e9957) (w 0x21e2891c36b1469 0x2e9c23d406980d2 0x21ec8ad8dd6a34f 0x4b4e3bd85c91baf))) (q (q (w 0x345c3558a250555 0x1fd43cc83ab0546 0x4b6e56084df06ea 0x156a948c94f2521) (w 0x51c19f92dd808a 0x21ec8ad92aaa5bf 0x292a955c5a90b92 0x11ea6e8cedd1ba2)) (q (w 0xb541e352e18966 0x4b960ec8e64a5c7 0x11ea4afc1f512bd 0x12ac69852e78806) (w 0x34c62ad89b31886 0x26cc255803b1fa9 0x40c08481630ab6 0x283c1cf8ac2a5d3)))) (q (q (q (w 0x132471e851d192e 0x4bae28a85569c7b 0x1214976c7ff07ed 0x584869878f2592) (w 0x35dc26f909f0832 0x4bbe08181091532 0x26cc255851d09d1 0x13a62ad8ab30aae)) (q (w 0x26cc2ab82a9129d 0x4f49094d319a62 0x484c96c88daa427 0x8e496e8fe4a427) (w 0xeac181813d067e 0x7b479d52f1a046 0xc6c44b8f3b83ea 0x47da979c30306c6))) (q (q (w 0x47de45185c90ef6 0x2dec7ea92ef1a61 0x2a6c4d992df0956 0xe9497892f323ee) (w 0x408c619838f0756 0x424181813d00f2 0x1a490986190206 0x3c6c96e8b7a80d3)) (q (w 0x1a444c4b7b827a 0x3f56845824880d3 0x2a7a845cbdb001d 0x4c6334a9f86c6) (w 0x484e29392e6a3ef 0x35279dc3031e75 0x21e296ec02d004e 0x138c02f52ef80d2)))))) (q (q (q (q (q (w 0x4bce28e855680bf 0x37463f287db1ba1 0x44e3c787af0225 0x1b54369867921bd) (w 0x19e640b8e1709aa 0x1ebe089801b0635 0x155a82ec51f20b9 0x38408950df8a3e)) (q (w 0xeac10e8a78a5eb 0x4be623e847aa5ef 0x11ec59d84c10bc5 0x153c202802d1fae) (w 0x218259dc5490a4e 0x235a97dc2d105aa 0x1e6a97ed2fb17f2 0xb4c82f52ff80ca))) (q (q (w 0x14746218678a0bf 0x1e44e346798aae 0x2ac06a4c43a5de 0x315c64783c4a603) (w 0x28d46ac839b199e 0x21c02692fb113a 0x381c4c68b9d010a 0x3c513889503aa)) (q (w 0x40408c811f1152 0x289c44a4c578b52 0x315c0bf81d5191f 0x2b40694c57a5de) (w 0x4c0e3bd881ca5f7 0x4c1651a83631136 0x7840ea8c331165 0x40462b85a9260a)))) (q (q (q (w 0x289c4595305a5de 0x4c260f0930783aa 0x4bbc62b930502fe 0x22c2621cc4318af) (w 0x315c6218a2722a6 0x53c6474c43a5de 0x53e08c811f001e 0x4bbc0a792eb1829)) (q (w 0x25620a7cc43025e 0x3452621c9cd20ba 0xc0c6218c57828e 0x12b44ac4c439582) (w 0x228a68ac30318ae 0x1ff4222414f829e 0x16a44ea85eb049e 0x2d9489d44458eee))) (q (q (w 0xf1a5b2c3630ec2 0x225c5b28c37148a 0x258444a4a45836a 0x11140ea93090606) (w 0x31420a7d2ef029e 0x3dbc41e8b658202 0xc0c3d78a34907b 0x1cec347807c8f5f)) (q (w 0x228a03ec7610eca 0x3c220a7c899029e 0x53c44f5153881a 0x93c23d414f80f2) (w 0x4c2e1818c4ea60b 0xf6c1ee82b5182d 0x193c77d8e7ca61b 0x1caa77dc68707fa))))) (q (q (q (q (w 0x149c2a34e479c8e 0x12d4377530f8b4a 0xc0c111833ea623 0x1a1c31c8abaa627) (w 0x1bac34392c09577 0x156a98ac6451596 0x4f49895317828a 0x2d965b28a90a633)) (q (w 0x4a7c61387032289 0x45161c189e91f62 0x185298dc2030651 0x1c3c98d434f869e) (w 0xbdc4f287b1131e 0x1c448547b18706 0x9ac1db487590ea 0x4845ee531d84d2))) (q (q (w 0x151a98fc1d317bb 0x1d7472e93219b52 0x4c9661988aea647 0x1d7a993cc331179) (w 0x4c2c9934e379c6e 0x1c0c71b8363264a 0x229c81a93249c6f 0x1cac7888e37071e)) (q (w 0x1b741ee4e379bf2 0x2dc0d546dd8ebe 0x25ec007898f182e 0x1b741c2837d0336) (w 0x74c60f840d1e6a 0x1ff499185ad1c6e 0x1cac3818707248e 0x229a05bcdf91386)))) (q (q (q (w 0x196439146dd9e22 0x307e3858bd49387 0x225c43c93190db9 0x38de20b84508dbb) (w 0x4b9a05bc0b70db9 0x1b766f491c10e72 0x2a428e0c1e10889 0x19b42a6924787be)) (q (w 0x3d246f253238e1a 0x20f4627870d0dfa 0x1d827a4c1f50b52 0x3d241b18e512646) (w 0x3d262d48f6f0202 0x2abc54b5323914a 0x199c4738c3f1f56 0x2abe46e88e5118e))) (q (q (w 0x225a992c70d0a8d 0x299c2a65323a646 0x2f145444a678c2a 0x2ffa993c37d182e) (w 0x4841954bff8446 0x21ec8ad894ca653 0x16a4893532b944e 0x30540da8b0aa65b)) (q (w 0x2012585c5a913aa 0x27a4386838318a2 0x393c659832c900b 0x25bc6f387150d1a) (w 0x180a628c5a9182a 0x48f2727c1f707d6 0x3bb4137523d982e 0x1c2c39d83f5230a))))))) (q (q (q (q (q (q (w 0x4b21fac6510d0e 0x1c5c38f8645045e 0x242f683130876 0xf7c20685ff0016) (w 0xd8c18e81010a9a 0x149c6f287610cda 0x9b42d484770e72 0x1a3428086ee8627)) (q (w 0xbdc8c3831308f6 0x379436b92c08627 0x220a2f6c5a90e72 0x4bc236bc88d1f56) (w 0x408c08183a51b6e 0xc6c0fd81f90dae 0x394432e8363063a 0x17b423d868d1f06))) (q (q (w 0xc4c35086b70572 0x470417b85510606 0x22942d4923d0532 0x48cc4b743139132) (w 0x17b62d481210ffa 0x10324b7c7db1099 0x4846f387151892 0x454a624c5a9132a)) (q (w 0x1b72776c5a91cba 0x4f482a43f587ea 0x3eae1c191cc8dbb 0x1b7611184170db9) (w 0x7842f58f5f2551 0x1fc97d4f5f8b52 0x7841275055801e 0x8cc21b8636a2a7)))) (q (q (q (w 0x334c0b851858d76 0x171a8e6c13d2046 0xca2919c5e103b6 0xe0c4f482090e1e) (w 0x4bc627785e0a553 0x3d7a97dc0ef0249 0x39427afc5a922a6 0x1c3c1c1931b0d36)) (q (w 0x23da98dc5a916ce 0x3bb2997c88d2382 0x1c3478453318e1a 0x495476a9330a667) (w 0x1c0c95353358b52 0x16a47528c14a54f 0x1d8430393329d4b 0x3c22999c5a91ca2))) (q (q (w 0x16a497391ff1da6 0x1d8499992a69da7 0x3ec461351ff8b52 0x4cce05c84c4a54f) (w 0x22d299bc2e7182d 0x253a99cc8af17fe 0x2e5c5b589450672 0x4cf64d788cb2677)) (q (w 0x4174089913314d5 0xc0c62b92f71582 0x225c7898c4f267f 0x1d0445392ef02be) (w 0x4cf4181831500f2 0xa945a65341914a 0x253c3b785550956 0x40541cd8a4b0a66))))) (q (q (q (q (w 0x4d043628303267a 0x4c7c441533d914a 0x411499c88dd11da 0x3adc630531f97fe) (w 0x374a75bc121100a 0x226a99cc26905d2 0x48c99053419d6e 0x27a440287650e1a)) (q (w 0x1a3c6e948058706 0x1ad417d80b30dde 0x268a990c47b10b6 0x34c42ab844303ee) (w 0x229c990813d1536 0x173c26384e1036a 0x20142c385ad0b9a 0x3aaa221c7fd0d8a))) (q (q (w 0x110c440807515f2 0x4c7c44a88992682 0x227499e8897144e 0x201675c88788887) (w 0x268e2e781b518c1 0x2b0a221c4431145 0x41a437a82a51c9e 0x26f482e894f0ede)) (q (w 0x1b1444b8ac38736 0x110e4528443113a 0x15240be85291bb9 0x4ba48e688f698c3) (w 0xd8c99f815f00d2 0xc0c4d78f13189e 0x393e18a80790e82 0x2252630d01f18c1)))) (q (q (q (w 0x11047274805900a 0x13a609e84e89c9f 0x3aae4588eb710f5 0x318680f897b18c1) (w 0x48f417383b307b5 0x13a4755887903a6 0x3f742e985cf0b0e 0x13a651384410d8a)) (q (w 0x239a755ceb71131 0x3ade43f92ef208a 0x41140e28373114d 0x161c2e684c710f2) (w 0x3aac75b838300fa 0x1b1427481b5112a 0x225c727889b144e 0x13a61c18c7886e7))) (q (q (w 0x228c45283730885 0x12ac7a5842286e7 0xcec2aa861f054a 0x51c4a7876f1426) (w 0x2252509cf430736 0x1b145094e4f8382 0xdce1b984430882 0x232c99384171cdd)) (q (w 0x23541ef83fd25ce 0xe141c18abb14ce 0x276c385870d0e72 0x493a221c6871bd2) (w 0xc0c62b905d074a 0x1db44ed83631d57 0x39ba75bcde90e5a 0xf7c37788dd187e)))))) (q (q (q (q (q (w 0x49345338bc50c9e 0x1a1c1c183851576 0x1cec386870b13b6 0x31ac46d4abb9bd2) (w 0x1da43508eb71576 0x2aee6f489db0e5a 0xc6c62b8ccd12b1 0x30fe181905d1d56)) (q (w 0x1bba737d327162d 0x1cb43b486a12472 0x39be3438e6f17aa 0x3aae06c82911ba5) (w 0x1cb41378c930ed1 0x226a649cbd51ac2 0x161c2e684c71cde 0x2aee1b988971576))) (q (q (w 0x37a4737c72d1379 0x3d2e1b18c3e9d6f 0x217405993391926 0x72444b8b17112a) (w 0x17342e784c7036a 0x16b42c386871692 0xba47554c939d6e 0x217453280bb09f2)) (q (w 0x72444c8b17112a 0x161c2e781b50382 0x4ce413740bb8b5a 0xd3c27c80b3041e) (w 0x226458b889510ba 0x173c0da81c10392 0x2f546b0870b0e1e 0x161c2d68c930176)))) (q (q (q (w 0xdcc3438abb1d6e 0x257c45240bb9146 0x19b444b889906c6 0x18b4119843a86e7) (w 0x8ce67d866b0c5e 0x11ec5ba8c1711aa 0x10ee2a888d71192 0x13e61b1883d1149)) (q (w 0x11ec6228233182d 0x1a8421d84f911b6 0x1c3439687390ed2 0xdcc3ae87030e16) (w 0x2ec63587210aa2 0x225c27c88988467 0x31ac23a8b670e1a 0x374a119c0bb0466))) (q (q (w 0xdf460b82ef016a 0x23a42728863070a 0x226c23d8c3f098e 0xd8c2e785cd036a) (w 0x16942d6889718d6 0x8ce05d82330b0e 0x3dba1b9c1dd12d5 0xdcc977443b96ca)) (q (w 0x2dd4551893310de 0x13e63b0872d126a 0x2a8c977837310c5 0x13e421d88e9188a) (w 0x1da438687650cda 0x1d84396876d071e 0x10ec0da881c8877 0x13e651388c08877))))) (q (q (q (q (w 0x256c4478aa310b5 0x225c63c843a907b 0x23a221dc0bb0466 0x17fc0fa847f1c3e) (w 0x24d24afc94f0c02 0x1a6c138895f2412 0x1cb437a875f0cda 0x334c3b68a0f129e)) (q (w 0x21e24afc5cf0b9a 0x268c4af4abba362 0x225c21d85870b5a 0x8ce44d80bb0466) (w 0x22a421dc2d11da1 0x8cc1b1895f912e 0x39bc3b049a38176 0x31162e7858716cb))) (q (q (w 0xa40be812f1e85 0x21e405984c70132 0x427c2e68895113a 0x2d942c3885d162e) (w 0x71c0e081c91152 0x8cc4d18c45036a 0x31ac44c42338176 0x311682e81129347)) (q (w 0x3492649c28505f9 0x3d2c4d14cd38e5a 0x10ac23d4d25912e 0x3ade37b89449c3f) (w 0x40ac9944f4396ea 0x40ae05d88a89e97 0x30fe61f933f1885 0x1c34725837310cd)))) (q (q (q (w 0xbbc41e43738ec2 0xdcc2a4810107aa 0x1cb439d876d071e 0x2a8c2c387610e1a) (w 0x2ec8158d770b9e 0x44a21b9cd250466 0x19b434a86d5131e 0x137c84f85870eca)) (q (w 0x310e9928760907b 0x104473e85150aa9 0x26405984630052 0x131c27288610167) (w 0x310c2c38b170b9a 0x22bc41e88cb07fa 0x341241ec1b5144e 0x1cb436a876d0582))) (q (q (w 0x161c3b287610cda 0x20f2430c4df213e 0x57c03c8741187e 0x2ce1fe80b2907b) (w 0x2374458847b10c6 0x16940da8a2717ba 0x173427284c70b5a 0x20f4430881d0b0e)) (q (w 0x25ac438483d836a 0x1db4446838f038a 0x6d43b0872d16ea 0x25ae11190f490c3) (w 0x34169778bdd914e 0x3c87ad18508f5 0x152408d81232253 0x1c0c3868739184e)))))))) (q (q (q (q (q (q (q (w 0x4a7c43086950d26 0x225c68287650ec2 0x349405d88a9107a 0x2012430c3730466) (w 0x21842c38abb178e 0x8cc05d88a9107a 0x22021b9c3731a4a 0xdcc44d480595f2)) (q (w 0x20f61118ff886e7 0x225a430ce1f08c5 0xdcc81583630876 0x227427980b28877) (w 0x217484f8879112a 0x71c5b28587162e 0x296c9088a3d036a 0x10ec815889705a2))) (q (q (w 0x2e8a059c23306e6 0x228a119cb7519a6 0x1a8c41e40b38166 0x1a8c09e89b286e7) (w 0x20f66b38cee8877 0x2cc55dc7791135 0x1d0461f4b658b92 0x40b261fc15f00f2)) (q (w 0x268c44c8a2722d6 0xfac6334c3f987e 0x30fc3c54cd380da 0x225c2e480b30e42) (w 0x41748894c3f96ca 0x34144b692de9a0b 0x3f324b6d05d0f3e 0x155437d894f074a)))) (q (q (q (w 0x25b400081f72062 0x1aa4682c473190a 0x161c6834d258d56 0xeac68284cd0b9a) (w 0x264a682cd250ede 0x22a2352c6a5083a 0x26bc453499396ca 0x3412683d2ef1132)) (q (w 0x33bc84f8d0718d6 0x30fc4c980790e82 0x1e644164d05912e 0x167416282cb0e6e) (w 0x1aa42e686d30ed2 0x1e43a08d05099a 0x155a266c993112e 0x21e4682c51d027a))) (q (q (w 0x4cc93a4d07987e 0x1bec2aa85570086 0x12140fb90d30bfe 0x19c42e686cf107a) (w 0x341c266846d09b2 0x1e43a0899310f2 0x7de4528897187e 0x284a236c7351379)) (q (w 0x7dc36288971586 0x172405987210f16 0x7de45281f70772 0x251453582c9161d) (w 0x174c4f792531c7a 0x4ce2ab8133038e 0x13363b482a90d65 0x362226cc6f7129e))))) (q (q (q (q (w 0x18f4453483d96ca 0x2dd444e83fd08c2 0x1554208883d1152 0x27bc7bb851d0e6a) (w 0x1d042e785d3098e 0x3f740fb8b6500f2 0x264e3bc88a8907b 0x1e541d387c90395)) (q (w 0x112c03685530cf2 0x12148a68c671782 0x137c28e851f19de 0x1b416582468cf3) (w 0x72a561c7930fc6 0xe9456187c720be 0x6860d0905d0672 0x185430b85f30cd1))) (q (q (w 0x9241ef866d03d6 0xb4c0398bef0daa 0x6848344ac38882 0x1b5463386ab047e) (w 0x33bc24484850d9e 0x19e42ab85550832 0x57c26f85cd1ab2 0x6825b2c74100f2)) (q (w 0x2d945078c970552 0x19e42aa85570832 0x264c26f85cd1ab2 0x57c41e80790e82) (w 0x226c2e480b3112e 0x17244c980b28343 0x19e45f185469327 0x19e62c384df0a2a)))) (q (q (q (w 0x19e42ab813d10f1 0x1e43a085cd1ab2 0x20f44c9889709be 0x20f40d088050342) (w 0x19e637b8b748343 0x25ac453863d25ad 0x22744c9889710f2 0x201461f81f70342)) (q (w 0x388a0d0c83d187e 0x3774231480583d6 0x14542aa8411107b 0x161c263901f1c96) (w 0x3bfc1fe85cf0ba6 0xb2489783c69327 0x25142238897161e 0x3ddc28e85710aaa))) (q (q (w 0x3f7403c87410992 0x22742e981a10b9e 0x17240598721240a 0x7dc4c981a10772) (w 0x1d044f78cee9327 0x4ca5b2cfdd00f2 0x15c443c889d1fba 0x4ce2e78b650a3a)) (q (w 0xc9c0b9832110fd 0x16c3b1810106c6 0x11940f5870b1fb6 0xff432791190c1e) (w 0x14742aa84110266 0x173c2c3868716ca 0x225c3c585d3098e 0x7dc2e480b30e42)))))) (q (q (q (q (q (w 0x48140d089930772 0xee42e480b30e42 0x1943c741338342 0x155422880170a3e) (w 0x16742098ff7105a 0x154c94a446599de 0x105c4538d310c72 0x112c229806d0ae3)) (q (w 0x1d042e68465090a 0x7dc44b81a100f2 0x229c402824888cb 0x26f2223c417088e) (w 0xde422385550dee 0x132426988150a66 0x1a1c44b81a108ca 0x7bc124444783ee))) (q (q (w 0x1db4587806d077a 0x25142aa84710ae2 0x7dc22387350a3a 0x227444b81a10266) (w 0x21c179847a877b 0x3c10a885d19f6 0x183c090811f0e22 0x193c88c8efb261e)) (q (w 0x1a1c1de83fd1dfe 0x68409981c903ee 0x172405987210f16 0x1c8490281a10772) (w 0x6841dc85c90166 0x4ce0d0813324fe 0x1de45138fc31129 0x7e496d41a18266)))) (q (q (q (w 0x7de18189cd146a 0x7dc08983eb23ed 0x1e43a088a9114a 0x68482e83b902be) (w 0x3a0fbc30325be 0x27480f90331c0e 0x22748b5889510ba 0x173c2c388a91546)) (q (w 0x47c4bc42f3944e 0x2745ab90330306 0xbcc0da889d112a 0x289c09981a103ee) (w 0x4cc2e4824b1132 0xbce15d8c1683ef 0x77406d83dd07b6 0x2c6a1dec2f5012e))) (q (q (w 0x27432e901f095e 0xfae45888b5254e 0x1d0467787351689 0x27bc0fb844780f2) (w 0x3742232cfdd0b9e 0xe6c1b5876f054a 0x12be29987af1496 0x4044115896f0d65)) (q (w 0x253c0a382a5128a 0xe6c52a90690ede 0x7dc09982391136 0x284c44d45718d8a) (w 0x15c636281f70ae2 0x226a359c1f71135 0x11940fb88058382 0x6360c681129327))))) (q (q (q (q (w 0x4cc11c8079095d 0x8405349efa0ba 0x25c06980db092a 0x9a405882e1045e) (w 0x271442e8895114e 0x105c20c89ef1132 0x161c0da815f1f5a 0x264c45484df0b9a)) (q (w 0x1acc0e481330ae2 0x36cc89a402188ca 0xd44f689ef0f36 0x271c00788a50606) (w 0x84080811f0232 0x57c03c905d0d66 0x22541ff897a8043 0x4bc2ab85150a96))) (q (q (w 0x4cc44e809d02fa 0x36cc2e58f788d67 0x29e44089135144a 0x3e341dd896d0f36) (w 0x22941818a35006a 0x47c08c89c7001e 0x22a444d86b30202 0x7dc03c905d100a)) (q (w 0x8423281b50ae2 0x3f740d084468043 0x22a42e785d30992 0x68444d41f79aee) (w 0x417499d84ae8343 0x3b2223c30325be 0xe6c2239291129e 0x1e432886310342)))) (q (q (q (w 0x840af81330472 0x9e496d40ed8882 0x22a40c68a35139a 0x41740af80790e82) (w 0x63618192df01da 0x268c0d0ce691131 0x8403c818d138e 0x1e4223418d8266)) (q (w 0x634099815f0472 0x25c31f8b00888f 0x105c42e8899114e 0x137c2e685871f5a) (w 0x72422389c71152 0x1e40fb80ed031a 0x11aa076c0210266 0x6361fe809d0cae))) (q (q (w 0x174c0fbc4c7113a 0x25e44c844478266 0x227477f809d203e 0x7dc2e64465912a) (w 0x13cc23d41f78b0e 0x63427f930f095f 0x72444e885d07fa 0x289c0fb84651136)) (q (w 0x3b40108133088e 0x3b60a090fe8043 0x1144225801707ed 0x111e3888a7283ef) (w 0x119608481030f3d 0x3ebc3f3801d1ae1 0x3f94115806b0fb2 0x15c602284170826))))))) (q (q (q (q (q (q (w 0x21e2359c7790f61 0x25bc11540218042 0x26cc255861f09b2 0x1142ab81330472) (w 0x1f723d8c13d0ab6 0x8ac2118805901e 0x15c43d88ead16ea 0xa8402286f70a3a)) (q (w 0x3c6c82e855b0aae 0x4f409982391e62 0x195c58040218042 0x15c68b883c68267) (w 0x119a3d8d30f08f5 0x27477f83fd2532 0x123c307496da58a 0x111c67d496f8926))) (q (q (w 0x4c3c23384b308f6 0x111e1fe809d031a 0x25e695382e32561 0x4bba4c9c0f10249) (w 0x25b695c896d0412 0x27fc4648f4911e9 0x27168a584452382 0x21f44458f4910fd)) (q (w 0x4c1a4e2d14b138a 0x22024f7c4452382 0x27144f789ffa65a 0x27be010914b0176) (w 0x48f41739323155d 0x848a580bb0b52 0x236a509c9ef0e42 0x284c46488f51e92)))) (q (q (q (w 0x284e010914b0176 0x27a41738f832661 0x1b744764a558b52 0x4a9c52a88c911ee) (w 0x2ec2d489ef1426 0x238a509c0212296 0x24ac4688929135e 0x16a40108a4491c7)) (q (w 0x11140ef81d50eee 0x23945ff88dc948b 0x222a472c8c711ce 0x29563bb887d1e92) (w 0x238c4728a451dbe 0x105c6a04a458042 0x8449588d11206 0x3af40da8a9e9547))) (q (q (w 0x48422284f50d72 0x222a2f6c7770bda 0x220c43e888d17fe 0x105c1cd8cda953f) (w 0x2a7c93588d51196 0x4a9c5228aa30bda 0x291455185a90eee 0x4bac58545ed9426)) (q (w 0x2ec4e288d5827a 0x171a4e2c0212296 0xb9c0ed873924da 0xeb48344a1393d2) (w 0x88c0ea88b3148b 0x232447b90451102 0x398c4e292a71426 0x452c05d85a913aa))))) (q (q (q (q (w 0x2ee2f680210aa2 0x3d2418189611179 0x2c344584a138eee 0x75444b8a1311ce) (w 0x239e2d4877713aa 0x21fa46ac77711a9 0x238c47388d514aa 0x3aa446848e38042)) (q (w 0x1c5a473c0211256 0x1d4c790871f0a86 0x141c3bb8e530de2 0x31441b18325153a) (w 0x1ddc4ea81b518f2 0x2ec47188e70b52 0x17d439085510bda 0x2cc473914a8177))) (q (q (w 0x88c52240b38042 0x75499788c91166 0x16a44ea815f2382 0x2ec33380b30eee) (w 0x23544ff43258e42 0x2ec33389c5064a 0x28ca192c0b30e42 0x48475e854386c6)) (q (w 0x31e22f6c777036a 0x16a44ea81b50a86 0x2ec333832511c6 0x2ee05987770e42) (w 0x4cbc46490fb11d9 0x1c34725815f2382 0x2ec2d486871bca 0x43ec43e43258166)))) (q (q (q (w 0x392c1928883265e 0x2ec3438de50e1a 0x2322192c0b30b52 0x1b7445f44438886) (w 0x4c4c46d4543916a 0x2534973471f91ee 0x1c7c1c281db14ce 0xc9409e84430a86)) (q (w 0x1ce43858e51144e 0x1a1c6f2870d1c96 0x2cc3bb80bb0b52 0x23b436e8880864b) (w 0xe0c4ca88c911ee 0x392c3bb8e51064a 0x2ec3438de50e1a 0x3792192c0b30b52))) (q (q (w 0x2ec2d486871cde 0x228a059c3250166 0x495c53340bb8042 0x110e2d492cc864b) (w 0x229c44e8f431151 0x3c2238fc0b30a87 0x112c4a283df0a2a 0x16a40f085eb098e)) (q (w 0x3d0c4474753882e 0x23e47a188ec91ab 0x4845b448e391ee 0x253671d880891cf) (w 0x19c45d090c70c45 0x17bc35189f90ce6 0x27e608f8e74938b 0x139c1e380c50491)))))) (q (q (q (q (q (w 0x32fc40f828104fa 0x3b9c24190c90fce 0x1a8c1688c971746 0x207c88a84e6818b) (w 0x19c440a87e7133e 0x139e36886d30ce6 0x9f440f90cf0491 0x120c8648cbf0fce)) (q (w 0x1a8c64b8ba30da6 0x27fe3bd8f5e903f 0x284e2a888f9111e 0x154447a8f5f1115) (w 0x29562d48232948b 0x236e44088e711b5 0x3d7c60281e31f2d 0x29147b788db14aa))) (q (q (w 0x16a42a88b690202 0x321447a48db9426 0x284c46d877b11cf 0x2916797846a91b7) (w 0x22a445289c5112d 0x1c7c05d889711b6 0x321444b48db8166 0x3e5a4e2c0b31152)) (q (w 0x207c45e8c0f03b6 0x271447a86a31fa2 0x110401087411152 0x236c2d488970e3e) (w 0x23e240fc0b30176 0x2cc40f877b11ce 0x118240fc0bb112e 0x22a24e2c46b009a)))) (q (q (q (w 0x325c2734a558166 0x110401086a50d46 0x2954168871f11b6 0x29540628897103e) (w 0x11040108741103e 0x8ca273c8970e3e 0xc8418e86fd2132 0x310c1b189a30d46)) (q (w 0x16a4762810107fa 0x1dec44d42339152 0x2302119c2330d4b 0x22a240fc47b2492) (w 0x11040108741018a 0x2ec27382330bee 0x229c38f80b3112e 0x3168e0889a8167))) (q (q (w 0x84390932b0625 0x289c43d42338b52 0x848a582331fda 0x2ec05980c51102) (w 0x8ce26e86ce818b 0x2ec2a889ff1135 0x30cc96944e7818a 0xe0c1fc8c428e3f)) (q (w 0x1b5c38f887f2636 0x223c440877b0d46 0x16a406284e71116 0x179a062c0b30176) (w 0x13d415f84c122d2 0x48f4189821b0d72 0x408c513833f071e 0x843908303027a))))) (q (q (q (q (w 0xc4e18a82f70b52 0x289c44c8fed1129 0x2ec06280b30626 0xc4e44d80212296) (w 0xc4c062843b1151 0xc0c4b0913a818b 0x310c08f8da88627 0xf0c1b18e511d7a)) (q (w 0x6d43bb85a90736 0x104498b443b888a 0x10ec220917507d6 0x1ddc22281d50626) (w 0xc4e93385a90042 0xe6c83d89f11211 0x31418980b287d7 0x49248ce43138176))) (q (q (w 0x21ec44184430a0e 0x1ddc1cd90e920f6 0x4854447443b8b52 0x2ec189843b0887) (w 0x28dc0bf4313818a 0x9cc5d1443b976e 0xe6c8988cda89cf 0x31418986d7827a)) (q (w 0x4ec20f855a818b 0x16a41fa8b928627 0x107e32b844687eb 0x1c7e5b683390c4d) (w 0x1de449688db8d46 0x25861d688bb1f86 0x1a8c3b586f51f4d 0x22ec7e18779125a)))) (q (q (q (w 0x240c20b8a2712c2 0x844798889083e 0xfd24b0c0c50166 0x468427c49ffa296) (w 0x468445a4a5591f2 0x236c52a4a6791da 0x27fc20f8a67082e 0xeb401080b3018a)) (q (w 0x22043bd92aa91b7 0x236e4b083ad11b6 0x23e4484877b0ea5 0x3144ff841f13e2) (w 0x223a3a9c0210166 0x27fc46d875313e2 0x314059802112c2 0xfd63bb83f48ea7))) (q (q (w 0xfaa46dc39b20f5 0x2ec1fa8753083e 0xfd422180b3018a 0x31405987530176) (w 0x23a469b88f887d7 0x110e3bd92a8883f 0x195c8a89293103d 0x13e4484877b03b6)) (q (w 0xfd61fa85a911f2 0xfd427cc6a31365 0x2ec7ba813d144e 0x1b5c05980c507d6) (w 0x31645380b387d6 0x18dc26184bf0361 0xcf40cd821b071e 0x1c4c187830d067e))))))))) (q (q (q (q (q (q (q (q (w 0xcba0cdc7090602 0x19b438a83df19ca 0x4843b189950a9e 0x840a780c48363) (w 0xfd61cd8fd287d7 0x1c44383864b1ed1 0x25ec5ed817c8daf 0x289c59d88b31636)) (q (w 0x19ac5e088652612 0x1c8447689ef1426 0x1c44383815f018a 0x23240908de707be) (w 0x16a44ca870d1d9e 0x21223a9c0bb07d6 0x29943a983f921ea 0x379c06288f50362))) (q (q (w 0x149c38887070242 0x16a44ca870d1d9e 0x11120d8c0bb07d6 0x6c405d83eb0bda) (w 0x145494a80c48bdb 0x2ec1f585a9132a 0x1c842f6866b0362 0x398c7338eda8363)) (q (w 0x17b62d48777088a 0x1d4e3b18c73065d 0x1d4c42490f514c9 0x6c41fc85ed0ea7) (w 0x1c3438a87110a4e 0x4844ca8de70e0e 0xfac2d480c50aa2 0x3cc443c41b18176)))) (q (q (q (w 0x23b20d8c1b10736 0x2b1c7d745ed9f2a 0x3e4c2a6481f90f2 0x1d94147870d0d36) (w 0x1dec1c188391d9e 0x226a41cc89b0b52 0x2ec1f585a9224e 0x149c1fc875292c3)) (q (w 0x1c1c38687150e22 0x1d4e2d48c151bce 0x384a0d8c1b112c1 0x379c202800f2612) (w 0x2ec0908c490c6a 0x456a4b0c1b107d6 0x258444089d3144e 0x6c41f580bb0042))) (q (q (w 0x258613692a68043 0x78c801804d0141 0x274c17b922d228a 0x3ec44b08acb1136) (w 0x16a406286450eee 0x57c0d883eb0176 0xfac41c89618042 0x1ac5bd48398176)) (q (w 0x336a4f7c13d02de 0xe3c15e86370822 0x2b2c4e58c2707aa 0x4a7c63a873b0d2e) (w 0xe0c767931b0eca 0x2ec2d480c50ef6 0x23b24ffc1b107d6 0x20e408089ff13de))))) (q (q (q (q (w 0x31430c802112c2 0x25e2010c1b10472 0x20e632587770a0e 0x11a42778f1d1439) (w 0x10c41188089025a 0x46c091800f12c3 0x8432588390ea6 0xfac05d85a9018a)) (q (w 0xd8c5b140218362 0x3c1958e130ea7 0x18d46f38715080a 0x21e42d489951892) (w 0xfac0d880210736 0x48443c49798176 0x824bcc3eb12f2 0x2122010c97925b2))) (q (q (w 0x258236bcc150dae 0x46c091800f1072 0x8432585a90dae 0x2ec06283eb0362) (w 0x1c5473d87628043 0x183419741b18e1e 0x6c4195460d8ec6 0x1a947c541b18662)) (q (w 0x2ec1f585a918d6 0x44a413746d78042 0x1cec39c86930d2a 0xe0c76787650e06) (w 0x48c352889b0be6 0xfac2d486d70236 0x1a9606280210176 0x1834007918514c9)))) (q (q (q (w 0x14a4293840925ce 0x379c383870d0e2a 0x16a42f98121132a 0x1a1c92092968c1b) (w 0x1b5e2f98b930c72 0x1b5a352c95f0d49 0xd8c53286a50eee 0xfac2d48021018a)) (q (w 0xfac2d481b10176 0x207a0d8c0210176 0x40406280210c1a 0x6c605d83eb0362) (w 0x3c973823124c1 0x379c38385290a4e 0x18fc96285f3182a 0x110c44d460d8242))) (q (q (w 0x2ec0d883eb0b52 0xfd443c44438042 0x2ec221860d0c7e 0x31401081b107d6) (w 0x3cbc21884608363 0x38b4987811b001e 0xfac10980bb0b52 0x18f4307896d0d2a)) (q (w 0x17cc0d892b907fa 0x23ea010c0c50042 0x22aa05dc7710ef2 0x6c639580c58042) (w 0x242c49e8f431281 0x1dd447143eb8176 0x6c405dc0bb07d6 0x49ac44b41b18042)))))) (q (q (q (q (q (w 0x49420d8c1b107d7 0x226a218c24900da 0x19943338771016e 0x2de1f588e50362) (w 0x23520d8cd3305b5 0x21e216dc8910ee2 0x3dd405b80c51c8e 0x110e010923f07d7)) (q (w 0x841f58c7b0175 0x1d642a4460d8886 0x48439487071392 0x228c0e38d888d4b) (w 0x199430686a505b6 0x841f580bb0886 0x2de44e88a7016e 0x2de05b8fb90189))) (q (q (w 0x2da05dc1c702e1 0xb6e0628771177a 0x319c8af85fd0491 0x21721f5c4df05a2) (w 0x50421844438392 0x3b741818c4f028e 0x10c60fa82d1113a 0x18360629217016d)) (q (w 0x32ca36bca0f2389 0xcac38a8bdf1d16 0x3c2a40fc1210662 0x26542a787151c22) (w 0x48440f83870eb2 0x225c93f8d1a870f 0xe1c352481f8736 0x22a421888a4870f)))) (q (q (q (w 0x207c1c388971132 0x31430682db1146 0x1c646fc889a85b7 0x3ee416d80b7018a) (w 0xd9418d40b7818a 0x3f943ec81fb0fc6 0xcf40a390150456 0xb6e1818a79199e)) (q (w 0x39221c3c3e71b19 0x24c880443183ea 0x1a9629285628c1b 0x3a40fc6b51831) (w 0x14542b648399b32 0x2356323862c9093 0xa0a472c1090f29 0x9a423a84fd0d86))) (q (q (w 0x257e00a82428507 0x370a4b0c21d21ad 0x16842f1496d8cda 0x27e42a349798b72) (w 0x121c34049ef8a9e 0x4244b08d0893f3 0x2e324ffc3030206 0x15c11a4a13844e)) (q (w 0x304250ec62f0c5a 0x29566108bab17e2 0x298a533c2b51785 0xd540ca4a9d8e0a) (w 0x1d8407bc1a501ee 0x4954913800e953f 0x2a8e28389bb08b2 0x11dc23c87fd0a21))))) (q (q (q (q (w 0x141c7259254955f 0x2b1e2d18739155e 0x1d847ec8aa30711 0x64c77c85650e0a) (w 0x11dc50a8a9f0322 0x141c2f281db0e72 0x2b1a551c5a30bc2 0x2c0648c8acb8a4e)) (q (w 0x24f41f385ef1be9 0x2e4c38e89370eba 0x69448585111df2 0x1e44928a151546) (w 0x1ce423b84791602 0x168c2f281d90bc2 0x1b6c7ef88a09547 0x1d7423b84790a22))) (q (q (w 0x274236dc7390b46 0x248c43582d585aa 0x4954911871b11e2 0x1ce42d186db0a0e) (w 0x1c471b89148db7 0x23fc788888510d2 0x11dc23c8511155e 0x4b8c48b4aaf898e)) (q (w 0x1c1c56388ef10d2 0x2abc28392552446 0x1d841b186db00f2 0x17840da87391546) (w 0x17940ec81d503b6 0x8444f46db8b46 0x248a557c0791547 0x44ac8ed4ac7a5c6)))) (q (q (q (w 0x159422a84591df2 0x2b1c4354b019376 0x141c92a8b0111e2 0x7640da86db155e) (w 0x6940c883630bc2 0x17940ed81930712 0x168c3b0875d0526 0xafc13741918e72)) (q (w 0x3be42b2871d2112 0x1b8c36c88a108f2 0x6a40d381910a22 0x11dc23c8193034a) (w 0x17940ec86db155e 0x1d743b082930bc2 0x22820c8c7390b46 0x1b6c5578191142a))) (q (q (w 0x178428481e48323 0x6442d185e50772 0xd544b181808327 0x2a7c2b2845b0ec2) (w 0x17840c88739142a 0x22820d2c5a30bca 0x64c0d281a780f2 0x17240d28a028327)) (q (w 0x21fa0d2c5a30bca 0x22c20d4c32119ba 0xd8c0f581a9139a 0x11643b092550c26) (w 0x159457d870508aa 0x79454f89e90ace 0x142428385e5036a 0x69c2958a150bc2))))))) (q (q (q (q (q (q (w 0x64439c8193034a 0x10f20c9c5a300f2 0x3dc0ca8565001a 0x3be207bc76106aa) (w 0x3de07b871d153e 0x11e40c981a7142a 0x6442d185e50e72 0x1ce423c80f68327)) (q (w 0x28540c885a30bca 0x696565889e81ef 0x168c2f085e503be 0x4dc4b241a98326) (w 0x2214434890f11fe 0x23c21c4cacb116e 0x258a22ac8ef0042 0x3054470858506fe))) (q (q (w 0x168c39c80210a4e 0x22147a2890e8db3 0x1ce43b086d9116e 0x6a41c481e308aa) (w 0x17942f081b50322 0xe260c980f70b46 0x305472e89930b09 0xe2418a889f0a4e)) (q (w 0x64c2d187390352 0x16141aa89628353 0x168c39c8527182a 0xeb40a281a28713) (w 0x6bc3838585030e 0xe2445b890f1232 0x1ce407b81a90ec2 0x6442d185e5036a)))) (q (q (q (w 0x14240d240f78326 0x168c2f080f70326 0x70c0dc885e81ef 0x22cc0db8864830f) (w 0x16dc07b4187830e 0x1a3c1c287648323 0x68e25c90208327 0x9220d2c4270ac5)) (q (w 0x7d403a8b2b0536 0x6de2dd92f08353 0x5aa1c4c1b502e5 0x124c23d445580b6) (w 0xf9c6b146d98966 0x6962dd81a48db7 0x46a2470d00510b9 0x16ec6ea43af875e))) (q (q (w 0x4ac051818492c7 0x280e5338bd29327 0x158c50ac7110c6d 0xc7455f4a9f8e3a) (w 0xd8c29c853d0dfe 0x158c38191db1efa 0x158a563c6692152 0x2b2e30991db0e22)) (q (w 0x302c46f907d1229 0x2b1c580c913119a 0x19a4080802f1596 0x29ee53d8896958f) (w 0x29ec463837311d1 0x227445288a707ce 0x6140128acb1602 0x280c54f8669158e))))) (q (q (q (q (w 0x16ec2f484b3096e 0x5344c9847b175e 0x40746f5812f02a6 0x161c0f0877b24c6) (w 0x3a1b9c5a30b56 0xb4c369466982a6 0x428461249938d46 0x1cc60590291226)) (q (w 0x237c2808493091e 0x23fc23d88cd10d2 0x17942db824f2012 0x2292501c77b03c2) (w 0x313c249848f184a 0xc6c0f5889708f6 0x93c95683630606 0x17942db90090ef6))) (q (q (w 0x49f253dc77b03c2 0xe9c3b686a904fa 0xb4c5fe876f0492 0x1cc60b88e90532) (w 0x11f45f48501075a 0x237423d88b110c6 0x16dc2de8a7b118e 0xdcc80485e5049e)) (q (w 0x140c1b9c77b03c2 0x16dc127900908f6 0x14c43bd81e10bca 0x231e2dd847a9163) (w 0x16ac3bd81e10bd2 0x496c1b948e98b46 0x22c447488b10a62 0x16ec74083729163)))) (q (q (q (w 0x7843bd85a923a2 0x111476a851086e7 0x93c2db918d1406 0x22c41b990090bca) (w 0x3a021b9c1e10ef6 0xbfc8e888b18b76 0x48e41eb881d055e 0x2f2c945838316e2)) (q (w 0xabe3bd81e106e6 0x31742818f33014d 0xe1460b83bd261a 0x25c1ee83db030a) (w 0xdce0f0877b05ea 0x5dc21e8beb08f5 0x470465c93151f66 0x299c136826913a6))) (q (q (w 0x1dec16f83db057a 0x40220bbc1e1055e 0xdcc0bb85111836 0x11320bbc77b055e) (w 0x28d446e88df157e 0x274c385862f0c7e 0xaf41ee836314ce 0x7843bd82df07b6)) (q (w 0x37bc208875d098e 0x14b402d89890ad2 0x124c095814d2066 0x5dc2d590091daa) (w 0xabc3bd89d30202 0x384c514417783c2 0x5de0f0817702fe 0x299c0bb8f331f01)))))) (q (q (q (q (q (w 0xabc0f0877b05be 0x1dec60b8be882ef 0x6440bb847b03c2 0x4bc4b841778ef6) (w 0xef61c78565057b 0x237420f8bfd10c5 0xdcc4e983b9077a 0xabc1ee82c107ae)) (q (w 0x12cc3af866d175e 0x5dc2dd81e10bd2 0xf5c4e5835b0ef6 0x1dec1578c1707ba) (w 0x299c12b435b83c2 0x2447c0802f05be 0x54c0a6800f06b6 0x16ec2f484b30aca))) (q (q (w 0x1dec0f082af02ee 0x258c0c891a682ef 0x5de3bd81e102ee 0x562157c19108f5) (w 0x1c744d485630b7a 0x4b1c57d816c86b7 0x21fc57d8a3486e7 0xd8c2d48373110a)) (q (w 0x103c303875f0706 0x3f24097846308d2 0x15ac2d481b51d7e 0x11ec0db89630b76) (w 0x5dc69c800f1e5e 0x222a1b9c77b0322 0x5b443e887f1e26 0x95c44f81b515f6)))) (q (q (q (w 0xe141c183cd0432 0x14c2318f9307f6 0x3abc0bb812f0092 0x10bc3bd8ba709f6) (w 0x107e3818ca0877b 0x28d443f45038eba 0x2bec3b0836302e6 0x2e9c0da8177113e)) (q (w 0x16c757841f1d9e 0x16ac281849908c6 0xef421784fb0ef6 0xaba1b9c373001e) (w 0x240ac42af8ef6 0x15a42be85c4877b 0x1aa43b745038aca 0x5c4009816c8afb))) (q (q (w 0x218e1c2898e903b 0x63e39d837d031d 0xbfe135826d05fd 0x2c7243ec37124b9) (w 0x155a43fc21317ca 0x1f942b788231b06 0x12b435482a92086 0x1cbc4d5894916ea)) (q (w 0x162c23948dd8cee 0xdc00b8c6491bf 0x5b40b9853d0a72 0xe401d862491d3) (w 0xf12312cd1d02e2 0xe45554a039a86 0xd0440e81710612 0x280e6688a03067a))))) (q (q (q (q (w 0x28a638487150ac5 0x2b0a533c07911e1 0x16e407b4a7b89c6 0x2afe31d861281ef) (w 0x2b1e39987312085 0x185a565c36d0781 0xc740f586f912da 0x24424b6c36d0642)) (q (w 0x198257dc0790042 0x97417b89cb1ec6 0xf44674b0184ae 0x10c437d90ac9617) (w 0x355413b82428863 0x18ec0664b0d83e2 0x2c3e3438e22819b 0x46fa595c6a11371))) (q (q (w 0x12242c14b3b890a 0x36e420a844a968b 0x2d96745840c96c7 0xc0c083810f196d) (w 0x2e36083910e96db 0x2e86114841b0c4d 0x2f0e083851b0a71 0x14e25e5c3ad2069)) (q (w 0x34cc16b4ae595ca 0x2f8e086843097a7 0x18863118daf0c41 0x2eb25f5c59115b1) (w 0x1c640664bef83b6 0x2fc624885e4819b 0x17925fec2231591 0x302e2db8c058b42)))) (q (q (q (w 0x2a2a1adc42d06b5 0x14749524c0f8cda 0x43408185970f36 0x403a60cc8310212) (w 0x28242ff4c219c6a 0x5445064a098b0e 0x414085879a941b 0x18b415c86c0984b)) (q (w 0x20343104c278c66 0x40fa61fc817101b 0x27d41ee4c4980ea 0x194c53149f587ae) (w 0x161c518854c98a3 0x31ce3c0872698d7 0x42b430283190695 0x7541ac434b87ce))) (q (q (w 0x16ec74b4c7b8b7e 0x32ce2db8e969943 0x298a2acc6f70ab1 0x14348264cb79ed6) (w 0x47c2a54cdb8f06 0x341e081879299cb 0x342632384291b39 0x346e7458fa10a95)) (q (w 0x442429b4d1d8662 0x2d965b28bde9a4b 0x207a699c4131029 0xcc9594d378866) (w 0x359e1fe8e749a87 0x39f26b8c77f1c49 0x170477c4d679ace 0x945fd8d429b07)))))))) (q (q (q (q (q (q (q (w 0xb445654bfb823e 0x36360818fe49597 0x15a42bb84b925cd 0x36be38e85251b5a) (w 0x1c7431684bf0ac5 0x12ec25f85649ba3 0x302603a8c089bab 0x364a472c10311c9)) (q (w 0x10cc5c04d93a452 0x16842a44b818e3a 0x169c8f64de58a4a 0xa0413b83c69bd7) (w 0x2c1e0318b069bdf 0x25826d1c5291b45 0x40c0848e1f86d2 0xcfc4e68a6f10fa))) (q (q (w 0xa346634e258606 0x38b623f83f6998f 0x1df471bc64d0e55 0x204e26588129c77) (w 0x2afa71ec5b71df1 0x17049734abf8be6 0x392621691369c8f 0x1522672c3ff19c9)) (q (w 0x3b82729c5290236 0x19647ef4e698706 0x39ee2de900a9cdf 0x39742a585df21d5) (w 0x3af67dc88ac9d03 0x117c07c8d1b1e15 0x5fc7098185001e 0x3afe2a48bdf0bbe)))) (q (q (q (w 0x384c70885df0a9d 0x14a40078af11e16 0x3a02578cebf0e2a 0x2bc65788bfb1ea2) (w 0x47ba5fdc1bd1d19 0x5342b446918d22 0x3a0625a85129c23 0x309c23a84b71a11)) (q (w 0x271c2a448d591aa 0x3a52684c5310b0e 0x13d46e24e8d8806 0xd8c3a44e958bca) (w 0x19bc81c82c107ba 0xff46284ebf8e5e 0x31463838705136e 0x47921a9c353076d))) (q (q (w 0x332c354836706de 0x145a76dc2d11bb6 0x1244235451783be 0x202c8fd87e69dcf) (w 0x338c6dd8c3e8fcf 0x203640687e4987f 0x36b2784cd390ad1 0x240924ced99da)) (q (w 0x17ac2db8a849e3b 0x165c3a34f318bca 0x37ac6e24f33a086 0x3552798cf31175e) (w 0x19ce3398ba304e6 0x40625d1c06b08a5 0xc244b04f459882 0x3d7e16990509e93))))) (q (q (q (q (w 0x3da61d283ab19c1 0x2ef27b5c4df0d9d 0x1f9c3104bbd8efe 0x1f9e16586d48c43) (w 0xb9e1738c172471 0x3cc2b3857f0e2d 0x3e438b40f381de 0x15242a585791b5e)) (q (w 0x17cc38e852501e6 0x15e638e8d3681f3 0x3e22bfc68922a9 0x18c3ca40f98016) (w 0x1f648c9471780d6 0x26e269bc33f067a 0xe6c7b44daf875a 0x1c6c0a88ef89ed3))) (q (q (w 0x3de638d86a49eef 0x41a27bec6a321cd 0x1ac46744f8b8446 0x428a341cd230d06) (w 0x9f4341857d0d56 0x36d2301c5ff0c06 0x1de417346839a96 0x33a60dd85d285cf)) (q (w 0x17cc31e82b90c65 0x1af4360871d085a 0x259e4b3912c8d7b 0x3c3a61fccd5187d) (w 0xf845824d2388ea 0x15e631c8578960b 0x112a266c4cd0ed9 0x13243b48db58956)))) (q (q (q (w 0x3e5e03f93009e1f 0x112c229803b0849 0x3e9e26485cc9f43 0xd143a3827f1355) (w 0x9fe397894912ee 0x3192148c291014d 0x32f27d8c0151e1e 0x10e47394cbd8216)) (q (w 0x3ece0e38a329ce7 0x30727e6c1c704fd 0x294c7424c1d823e 0x348c2064a539d3e) (w 0x3f462d3847a9d0b 0x173a302c2790c09 0x1e0c6f54fcd9f9a 0x3c760068f1c9fb3))) (q (q (w 0x3f6e2a390630b09 0x3ecc7f6c2750789 0x3fde0e3839b1406 0x27aa7fcc1c512c9) (w 0x400e2928e5d14a6 0x2aaa804c39b2215 0x35462f78d510c4a 0x126e016849b0815)) (q (w 0xf9c3378a7d2159 0x341e0848d0694fb 0x562805c1511321 0x11746f650118a5a) (w 0x273222ece830ad2 0x37b65948109002a 0x128a7b8c21b1ee1 0x210433f44a39e2a)))))) (q (q (q (q (q (w 0x11bc2cc467f8f32 0x399c23d45998b3e 0x14be2978a508b3f 0x83c3088293065d) (w 0x84c58e800e8527 0x16b43b14a51801e 0x3c560dc88949ccf 0x221a80ac63f112d)) (q (w 0x227a80cc88500f2 0x1e4467501d834e 0x83c14e502b919a 0x21b40de88ba853b) (w 0x246403c8924a063 0x149c78e854a924b 0x41361f38a7ea073 0x9ee28c858d04f5))) (q (q (w 0x732828c4fd08d5 0x1d1c3a581cd868a 0x108c4029192a0bf 0x418e51388b6900b) (w 0x4442458c1e31161 0x42260ed83830ef6 0x1a1c8aa8f99161d 0x426637f91789f33)) (q (w 0x4286343864f0c21 0xcfa854c1610785 0x42b2863c33d2326 0x1f543c78c250a36) (w 0x1f56031806b0f9e 0x2c4a65eccbd0a79 0x2cec3cd8a8b07ca 0xf963578b950fd2)))) (q (q (q (w 0xdbc1e082770e91 0x251428e83e49627 0x2f344a483a520ba 0x120c7ac43e5882e) (w 0x26aa4a2cb3b1516 0x2ca59dc9490552 0x17047bb40b38c32 0x3d660e9919a979b)) (q (w 0x47fa752c7731d49 0x48c43f4f778ee6 0x63e1d8818e90ff 0x32ca1d8c639103d) (w 0x14b4708481f8a56 0x38463bc922a9967 0x20126e8c4331ba1 0x1de49934805808a))) (q (q (w 0x3362f980cca193 0x2d9252ac78314a9 0xf9c6924b658242 0x235638c88d49a4b) (w 0x29ea0cdc4790335 0x4344754a7b8472 0xfec2bf48eb9126 0x18bc1568a1c8aff)) (q (w 0x13d426242ad8dda 0x335e66b87008ddb 0xdc4520827d14dd 0x20b43978f32a19f) (w 0x3f3c721482d8fc2 0x26d2721ce490af2 0x1dfc39249b58e36 0x23ba724c65b0e4b))))) (q (q (q (q (w 0x35141214f3394ce 0x3e0608e8f809a8b 0x17345ca82a9169d 0xcf25a7c9491356) (w 0x269a1a3c347068a 0x269e38e85f30c7a 0x2f5286bc11d0661 0x308e3bc86871846)) (q (w 0xab2873c7771ca1 0x18b41098209156a 0x455471185f30e3a 0x19345bb42ad8c72) (w 0x16f45f88bac8c5b 0x60c0268e7a956b 0x54450681d5176e 0x2fc676d8a6896ef))) (q (q (w 0x39ee03c80211229 0x22b2254c4a91355 0x189a059c89f0166 0x113a313c2a10552) (w 0x3012875c4511c5a 0x16f446245b98b72 0x179424885e8980b 0x43fe08690aca1eb)) (q (w 0x2eb216ac1c305a9 0x3672884cab525c2 0x3bf2885c461092e 0x16847254a219442) (w 0xeb4462510f8a4e 0x444e0e28876a223 0x45c288ac61f1365 0x2e3c6734aed95da)))) (q (q (q (w 0x307438a8b9e99cf 0x44a67978d98a24f 0x1c5470c512b9f9e 0x2d965cc8bbb16ca) (w 0x386629385a11329 0x48460e80251ea1 0x146428d901a983b 0x3c02897c53d0a72)) (q (w 0x16f46764f0182a6 0x44ee24a80a6a263 0x25a28a2c025001d 0x1e244ef4969875a) (w 0x45366f6924aa297 0x456e44e8a71113d 0x9d41bb83490ed9 0x345c7fb8139229a))) (q (q (w 0x3ecc1cd8cd113a2 0xd261cd8949038e 0x14f4856848918c9 0x16542754ff787ce) (w 0x455c6c7514d8b1a 0x45d6327927a9b1f 0x11cc79287bf1ee5 0x45e637f85190a36)) (q (w 0x41ce33e90731481 0x2ed251fc1dd147d 0x87c311519387be 0x19ec86646238d4e) (w 0x133e20984ce8d4f 0x153a590cb210679 0x294c6ab4405880a 0x9452650cd8a4a))))))) (q (q (q (q (q (w 0x33d273ac7111cea 0x1a048414cf58dfa 0x2902340c84708e6 0x1cbc82f48479bde) (w 0x1e0c0ed89d4a0bf 0x303e2c38c0ea337 0x164c2e684830e8d 0xbec2858bf2a33b)) (q (w 0x2fce33b87e685f7 0x1bdc58251a19e4a 0x2d565aa855aa34f 0x2b8c85684111091) (w 0xa5614a84a09093 0x474a250c04b046d 0x1c481e51b18272 0xe640de8c46a07b))) (q (q (w 0x1b4c13b8bd2988f 0x12f485551bf8d9e 0x143c25a8358a157 0x1fc06d80d3092a) (w 0x45c19540d38156 0x44ec06d4359861e 0xb9613482e518ba 0x12561c1877507ad)) (q (w 0xe0c1738b8f1789 0x276c63c450f85ee 0x28463bb8a10971f 0x3f742e9827521ed) (w 0x367c68b8a0f074e 0xe840e083c5186e 0x269436c846698f3 0x8746a246d98cae)))) (q (q (q (w 0x3516864875e934b 0x2262864cae11131 0x141c8cb4f639ec6 0x12162428ac4a1ef) (w 0xe6c1118d730ed5 0x44ee01088ac958b 0x263c570820f0661 0x4c46db4ae18766)) (q (w 0x207c650847aa32f 0x471639a84cc9943 0x38862f986391c41 0x1cdc18483a506a1) (w 0x426684c8c5686a3 0x473601080791225 0x311250bc777142d 0x3ab47924c45a5be))) (q (q (w 0x2e945ba51d3929e 0x2a463378a90974b 0x39ca202c5a70809 0x5e489351ed82a6) (w 0x3d261858f4882f3 0x449e44e8dcd1151 0x382c702c0871c09 0x1dd43048c74a3df)) (q (w 0x118a304cdf90706 0x2d442e74f7b9ef6 0xe0c28783dca3ef 0x47ee30f8a9a8707) (w 0x91497b806f1a69 0x4c2c83e8f9f0502 0x41f611181f5211a 0x9128ffc2b5046d))))) (q (q (w 0x4e44ac89cd02c6 0x29e498983a50262 0x467479252058446 0x482639790cf1292) (w 0x31fa6d8c3ab1b61 0x345c15552299bda 0x8403c89168557 0x342e1b48d0aa457)) (q (w 0x482a712c1f51c49 0xcfc19e83470542 0x1d14923854ea45b 0x17f442252398b0e) (w 0x273456c853d003e 0x108b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378741267),(3,220453289377796),(16,139102516093015),(20,66800826099900788803485832),(30,8412530502476195242009),(44,59847953106111429574983815),(46,144128933447737351),(47,508946894765039623),(48,184661330094096391),(52,9335092931777203462169),(60,712789),(62,633901773564526867605167014047),(70,92918531629193),(71,33853944789827131569438764),(84,9961593115210722435078),(89,558512881160347732),(91,9335079439123485098071),(93,436884899660742664),(95,549707643026093256057979797638),(98,139104865656919),(100,67076719501344),(102,9187559539626887987366),(105,4868332962466785707419261436305543),(113,9445872513347166314664),(114,309515537338333352333466976260),(118,218258896773124),(121,74357276821027540949966995),(123,1153060607929049247),(124,8523427206779434082451),(126,14161494171),(136,1918569481602930360324),(137,3099161102320341663748),(138,4501496501875354517541),(148,116560313385109),(150,1071984270166769830),(153,9335083936124767641736),(167,1139537711398125655),(187,1139534415212847257),(188,7859128211055597133957),(195,864777999537676313),(198,8449568166842304110745),(199,9334921798841399500947),(200,1153060607929049303),(201,9445872508950931841197),(205,571990867366736647201752342550),(208,1031427680103465012),(209,67405731970289092424966277),(210,9076811512392852299977),(211,1753173),(212,3726571094802340061209),(215,139104933036257),(216,33852062992223840661471248),(219,9445746396616157946057),(223,86871083065377),(230,4021678473083544305710),(251,97926681115946059326627910),(254,10773132750418941878293),(256,88255274414892394825711620),(264,8707908163811694452869),(281,508967238280781841),(288,68723839295520),(293,8265100717857529208985),(294,1080973868241920017),(295,1153045214430617760),(307,22542136057863),(317,68725584338970),(319,68725651275828),(321,72846340956972236735357093),(328,112162870763652),(329,70126147164347284642439316),(330,15905955972),(334,9335083949869669720237),(337,3355828239),(339,475422778704764485921533329460),(341,495430047025643534),(342,596759038729724023150615363765),(343,9335065929424517562561),(344,4868293345967529398097962876371080),(350,10133946421),(362,62126769250321),(365,252570296601189082355741343784),(366,37782953708079925550268453),(370,477902587829124466117000102020),(371,1139543212245393585),(375,106115355779217),(377,1139516821416157327),(381,72845197092181738700021895),(383,1080966726785761424),(393,56630687506439),(402,39216871107069651019518920144669016232),(410,563003285574426697),(417,53198639737299335484866695),(419,4094124054),(420,6510092313),(421,37782916814587380084842549),(422,30829748429675369062522886),(423,4787215711312250152694669966196900),(424,4027015194),(425,105016045453470),(428,103366240968851),(429,571996308160244828022447947910),(430,9076816017641746686098),(431,563017031214342189),(432,1022421581635739802),(441,76472860093842898354847876),(443,4575067281746565644332),(444,1819489987478298665),(449,9445872508949119803552),(451,4612194980717128228937),(452,88512363921416),(454,138551150149807),(467,483359),(471,67077792981023),(472,9076883578784258318534),(474,67102467322050530428240014),(478,711652314142883973),(497,3726683708984293662752),(498,4612185974616713928748),(501,34155881083305463906639880),(503,1139547610426122409),(506,1044962112981966873),(514,1013427027905249413),(527,138003139313814),(536,3726625148993387438100),(541,959354691829022854),(545,79171347292193),(546,1139543211977121952),(547,76473118411316922678583449),(554,617010742813704212),(558,74357535124984168784773257),(562,1842001386330562566),(566,745537),(569,224306412503116),(576,74357830281905344559308966),(578,68727664648261),(581,436899746289295377),(586,9335174003719872618656),(589,116561655931021),(592,126455515504777),(593,4787215711312213236697871265726632),(596,8389271631),(598,59),(599,981899631423725713),(614,1648384541343924302),(615,436896997912944648),(620,1648379043114541134),(621,563003284902903825),(627,508966138433347621),(628,77380587534779238487335080),(629,33853465129440271045066768),(636,62129319895062),(641,74357203016031898994720918),(647,1139543209829376177),(651,9445818456959310045329),(657,14351972260597132320786),(663,9076816018189959184531),(665,532539),(673,131956832010327),(684,67625804152854),(690,122060220711062),(693,1013428127551529110),(696,14905261974673376526368),(697,3542193743102302847003),(700,1085494519158989007),(702,7583948862),(703,1085494519158907081),(704,963857187447447575),(705,3542193746401240399948),(716,1567320846489067604),(717,1567320846489067599),(719,74357830277398995616235721),(727,1008928926910283980),(728,138553499295956),(730,33853944789819433645621292),(732,9445746396066267529375),(749,9335178524913900683425),(758,60453374922304117908119572),(760,213861857525859),(764,3099363781346339233798),(769,2515293644070521399464072967602234),(770,486444289657118765),(772,1139547611030102197),(774,959377231817392261),(784,279807698139006023661391544392),(785,508963389318750249),(786,3800484196624749502471),(787,56629546967087),(789,136905171460325),(790,1121528813736173783),(792,9335137994713458876569),(794,1026937826452086931),(820,968358042658816132),(825,62129320009773),(828,7584145491),(831,37480832969673354212917292),(832,1010196855121254340687550840876),(833,56631425908743),(834,13429788191944442880044),(840,77380144830927622167199917),(847,53332421533776),(850,1108007568553976006),(851,563017030409297997),(857,9335137974922249576607),(862,8855513641600037798089),(875,508962287391113247),(876,567044850345234171425728045192),(877,486445391383535689),(878,463918595274252313),(886,72846562295392469364818062),(907,1787969185918369801),(911,495452589698629695),(914,1121531563320606913),(927,138555311235258),(929,436889300592959505),(934,68726725247036),(935,6678387956154769383516),(936,34088216158233),(937,103914653884478),(967,213856219611140),(968,1751914000486121476),(969,216055242866692),(970,218254266122244),(971,77378632022259989718745104),(972,213858904293420),(973,222652312633348),(974,3318039),(975,224851335888900),(976,81919790981188),(978,3350793),(979,22542538678277),(980,3318029),(981,9335137992517052792977),(982,3318031),(983,3099323249499515797510),(984,1139527817539190980),(985,68725651152941),(986,3186967),(988,3252503),(990,1153060608666992819),(991,3350807),(992,959377233696587923),(993,3318043),(994,3350811),(997,3318049),(998,3350817),(1000,3219749),(1001,3252517),(1002,10810246937490304999433),(1003,3186983),(1005,3252519),(1007,3350823),(1008,213861052039244),(1009,216057927548972),(1010,217707194990636),(1011,508966136889843753),(1012,222105241501740),(1013,224854020571180),(1016,3320765255824458498092),(1017,302086689357514680561196957728),(1020,50583642480708),(1021,3350845),(1022,9445872508950864896200),(1024,454917444139106381),(1025,3252549),(1026,30830486416546752706707495),(1027,3318085),(1030,2231320101671632306830276930420780),(1031,3318087),(1033,37480869804610860333277257),(1034,222657145061452),(1035,217709342736460),(1036,14942268070955837972498),(1037,14647120165776485146642),(1038,17593863946245),(1039,1108009218089869447),(1040,3318097),(1041,218259904036963),(1042,27204004159657834113449988),(1043,224307217989731),(1044,216060880781411),(1045,222108194734179),(1046,2535581003922877761965156278419502),(1047,37480242588286357860892692),(1048,3318109),(1050,539804728798110070748749037703),(1051,1139540462862303419),(1052,8560226109437932355718),(1053,486444288650321940),(1054,62871559102898836952203396),(1055,8892371098750474723463),(1057,959377234770149510),(1058,2535578526833688868117143112482836),(1059,562985691576115232),(1060,4990022472861050915551807011364884),(1063,138542827675701),(1066,18135842856281024290144260),(1067,8892362091552025682056),(1068,68916188124400893555818644),(1072,65894131933376791251583111),(1073,1139516821416157343),(1082,9150485859658302169097),(1086,562979093835259945),(1087,1044961021927006341),(1112,9445746393866841890961),(1123,1013432526336352460),(1130,5050914272654343878450337178788038),(1133,56630687899713),(1134,4612194985115376132183),(1135,15053106167432971141196),(1136,86871082541081),(1137,8855473093258928382016),(1138,1787958190802116614),(1139,8412580050869330378793),(1140,27808430148951556166459412),(1141,9297969744653746610197),(1170,136353804877944),(1175,626472621396691208042233462814),(1186,68724644716614),(1187,56630687973455),(1188,1024062),(1189,1024031),(1190,1463717709329129476),(1191,679998),(1192,110511187443849),(1193,382838957635182617),(1194,46733271146521),(1195,382835107532316694),(1196,2140061025873030168582),(1197,47830903496724),(1198,67077793439806),(1199,216195324652363781),(1200,2140020493476518051844),(1201,9445746393866841956512),(1202,328780366661992465),(1203,60477502111766),(1204,253974),(1205,7584145449),(1206,70126147029208501911461908),(1207,1044961022799651021),(1208,4161183766),(1209,47833118318623),(1210,99516071190662),(1211,8389361724),(1212,8302021238599640678559),(1213,87421443301508),(1214,77379997225459182223335584),(1215,959382182840926341),(1216,959382182841196677),(1217,3099287203109908037636),(1218,47833453682713),(1219,1157562001754161216),(1220,1153060609405583580),(1221,9297884160865784561694),(1222,1013397337601654920),(1223,106115691282591),(1224,869282149525799048),(1225,508963388110741521),(1226,990909030104211609),(1227,14905261979071758606377),(1228,33854018585810625662386222),(1229,869283249036984350),(1230,5645379301272462032926),(1231,222105711403052),(1232,140754200109225),(1233,139100905013300),(1234,27490945146916),(1235,1040457422434017446),(1236,1040449725517078678),(1237,1024110),(1238,8389255183),(1239,56631627259945),(1240,9076811512392851906713),(1241,7382687766),(1242,136903627710633),(1243,1013427028241260745),(1244,8389509182),(1245,1013428127148531847),(1246,999489),(1247,1024065),(1248,689133215487098910),(1249,1153058410315260105),(1250,1044949476249731207),(1251,84122639433780),(1252,135802303979668),(1253,106115355779241),(1254,3557064724),(1255,3556843525),(1256,4362469408),(1257,9335065917328211648672),(1258,9445818456959310438560),(1259,7379386762146062336052),(1260,7382482995),(1261,9445872508951536042172),(1262,3320765255823988736044),(1263,17181909207),(1264,117110606307475),(1265,9445602263833278414970),(1266,9445818439365111021737),(1267,968384434159108228),(1268,9445872513898734166197),(1269,120960709206164),(1270,454903698095767557),(1271,574473397349116151990498689177),(1272,7584145470),(1273,1044947826982305928),(1274,9445602263833949544608),(1275,9445872508950931939516),(1276,13429734148748914237484),(1277,62129655570512),(1278,9297843613625530097688),(1279,119988027657779468155691029),(1280,7822144650911939199040),(1281,2398355976950542180374),(1282,8892375584755768656008),(1283,56631627382820),(1284,77380587354569826074599492),(1285,8302003219252859027591),(1286,1013428126947205273),(1287,745534),(1288,76473450493253093336817872),(1289,60480052568111),(1290,9076870067984168173734),(1291,9335137992517187403981),(1292,46733808001044),(1293,105016045396126),(1294,74357719601440902301991080),(1295,981901830849675412),(1296,5192893615759762691163895905910920),(1297,1044962120431878206),(1298,62127776063527),(1299,712735),(1300,122060220711091),(1301,118207768879236),(1302,689133764974657566),(1303,8892235973167320187016),(1304,117110136283270),(1305,4362567712),(1306,4026966036),(1307,959350843269759108),(1308,117108257235078),(1309,508942496181854240),(1310,62126769381408),(1311,905329638242435217),(1312,8389492796),(1313,121508719468666),(1314,8560302679977648226440),(1315,68725651284021),(1316,4362485798),(1317,4362510374),(1318,8560320698775009566884),(1319,117112150016204),(1320,70126147164364877029589126),(1321,9187478466036428349572),(1322,8892344059559182336159),(1323,532518),(1324,35737349390367),(1325,53330676416543),(1326,711652309846917143),(1327,900803498021822473),(1328,2292135137996457148764911801876486),(1329,76171182117838041390874820),(1330,139100905971886),(1331,117660629770304),(1332,68727060865116),(1333,26391030702085),(1334,623994323909329235074650570885),(1335,4026966052),(1336,1040449725718405270),(1337,9335097462319832735945),(1338,9335097462319832735908),(1339,60480052248614),(1340,4161183782),(1341,74962256284648831390654481),(1342,4612194980716322824212),(1343,486444291267928132),(1344,35737349513248),(1345,2056254),(1346,132506252427473),(1347,454892702644117542),(1348,77380144848943670346776751),(1349,8389492828),(1350,54431530385428),(1351,999455),(1352,4612194980715181809705),(1353,8412616123095850721344),(1354,508960090381426720),(1355,360328107062009881),(1356,4169401049959085973529),(1357,5839044633),(1358,76171440408285519812329668),(1359,8781690632659889864870),(1360,508967237811044397),(1361,139096341798996),(1362,454914145604223049),(1363,130300517498972),(1364,70126147164337935236415580),(1365,2140029502323630850052),(1366,454910296508121096),(1367,16979533911),(1368,1153027619626934417),(1369,436871705521209361),(1370,9445746393866707402911),(1371,999917328064299046),(1372,9076816018191838306482),(1373,141304224686144),(1374,328801260268757017),(1375,1121523316177797284),(1376,499771),(1377,5030631862141673035567899817091089),(1378,60480052273193),(1379,4612240023311276949550),(1380,328789163828887577),(1381,4612194960923569856553),(1382,8892371093253319286929),(1383,46732801245209),(1384,1026930671908069381),(1385,68916150978666632218845209),(1386,70126147164364328548991125),(1387,4538191810746502094868),(1388,563009333223923732),(1389,68726725247027),(1390,67627213692996),(1391,141303956250688),(1392,8449478085502565605524),(1393,454910296977907782),(1394,563000536660934676),(1395,563000536661000252),(1396,954875284611965093),(1397,851279296895164548),(1398,122105677200137505590386729),(1399,382835108740366361),(1400,636371608423672212854582485140),(1401,16712007911),(1402,1139547611433148617),(1403,1139547611433074881),(1404,105559626096665),(1405,1139533859148005463),(1406,900799097895395409),(1407,756683907134595081),(1408,5030607094577097779253734966329480),(1409,2550390809),(1410,436895898602676297),(1411,40134322102279),(1412,7121298999746992791697),(1413,68916667739741308687400985),(1414,463926289976598566),(1415,1139543212379906212),(1416,3557081110),(1417,563017027993190445),(1418,117112081981461),(1419,139103053717710),(1420,1139527817807642772),(1421,8117526758668903694468),(1422,8560320698775009263749),(1423,131951999451199),(1424,47833453936662),(1425,887312492832915590),(1426,328785314934104086),(1427,4612194984565687418948),(1428,238708374114467845),(1429,16040042558),(1430,563000534983155732),(1431,6198614968855515676697),(1432,1031445275242299525),(1433,3726571094801937383449),(1434,68725987041312),(1435,130300517253180),(1436,131945757810729),(1437,1024047),(1438,4868332964281059952614886513688712),(1439,69520650935115272243953680),(1440,10133848102),(1441,8191075032088595030158),(1442,4021822604766240997454),(1443,35737684983839),(1444,53332488495135),(1445,563017030140862524),(1446,33854018585804027250196524),(1447,309517956629012298318286897196),(1448,116556621946973),(1449,1108007568553975958),(1450,5903647235699743703049),(1451,905316444572688532),(1452,83018967040070),(1453,138551351550127),(1454,8188207151),(1455,8302025743298779676831),(1456,118211795779732),(1457,463924642991120452),(1458,75264155626138957646078084),(1459,77380587633869427754893516),(1460,77380587588826834210037908),(1461,56630687899670),(1462,212951378718387190567132110854),(1463,9445602264933125587089),(1464,1153060604975915181),(1465,72845455265533977341075592),(1466,8188207207),(1467,8302003220352303620249),(1468,136905372786913),(1469,459414993432158212),(1470,131404458836126),(1471,136904298913985),(1472,1040455223410835663),(1473,1108009218089869510),(1474,1108003719121903763),(1475,454910296507842580),(1476,563009333827960868),(1477,900799093062967305),(1478,1787975784867209222),(1479,77380587593326033307607208),(1480,8388993063),(1481,9335178533710396661980),(1482,4095641104608263618604),(1483,56630687899686),(1484,16711999689),(1485,62129319755817),(1486,91819959591047),(1487,815249399827603589),(1488,60480052338695),(1489,360328106927661061),(1490,7584145478),(1491,9445872500153832251552),(1492,1153060609605869629),(1493,9445818439364976574623),(1494,9445746393866908729503),(1495,9445818456958974943392),(1496,4612194980716322824252),(1497,1564797),(1498,563012082606833700),(1499,87971199107205),(1500,117107921231941),(1501,16711999717),(1502,136905372786881),(1503,508946894630821896),(1504,508946894631018513),(1505,50583239565331),(1506,132504104681649),(1507,1153027620096696465),(1508,9445872497404247711892),(1509,56628405936159),(1510,1121516718168203417),(1511,103366240837765),(1512,103366240018453),(1513,19344953156848290564997136),(1514,9445872513900143747260),(1515,1080990368634101844),(1516,463918595878494230),(1517,9076843046387410083975),(1518,15435964457),(1519,959382182505652377),(1520,124807187701924),(1521,3726625148993387438105),(1522,124806717800596),(1523,968391031027835033),(1524,9445872500153832145056),(1525,563009333559468052),(1526,8892371100950437871782),(1527,9445746393866908999839),(1528,37783101282028116039286825),(1529,563012081197359145),(1530,8560329696077853819015),(1531,963878632757076101),(1532,1080943079768596521),(1533,292768063391260689),(1534,463910897015136281),(1535,463926292795433001),(1536,1139540462862303355),(1537,1139531664621158509),(1538,9298172445675748294686),(1539,7859218307238809895077),(1540,463910896545333273),(1541,9445746396066402181280),(1542,8892371098750474584199),(1543,15906611325),(1544,9445746381770133438623),(1545,8855337958878606925848),(1546,1139534415078768788),(1547,139101174472878),(1548,1002760449472315026431040233493),(1549,1139534415615606988),(1550,959366236701008005),(1551,9445872508951536099516),(1552,37783433377469037728473141),(1553,76473450452700903064961188),(1554,1824004580007124998),(1555,74357793388417197140459718),(1556,9298185943824139460677),(1557,7896021713497137275014),(1558,125355601207437),(1559,140754200363223),(1560,16712007895),(1561,5838905375),(1562,1031423831812767891),(1563,35738154696735),(1564,959350843269857414),(1565,8892344063958369771656),(1566,633901773564598933445542281278),(1567,2292184663154737395378114083225632),(1568,14647106647829904506884),(1569,9445872497405590012092),(1570,3210111798683562582020),(1571,62126769299473),(1572,3136275284443231625238),(1573,9445818456959444811983),(1574,5192923331761425261497770068058322),(1575,454896551270432809),(1576,623997044545875231447554105545),(1577,4612194980714644938793),(1578,33852284353152725176074256),(1579,47832111587335),(1580,15435374631),(1581,4169401060404647960601),(1582,7047444454062500708488),(1583,103366241173637),(1584,66498779297091501581082772),(1585,1040455223410860239),(1586,3136320334185749331972),(1587,508960089106317320),(1588,4169401049958951755801),(1589,7859258839086304116829),(1590,56628070391844),(1591,508960090381459488),(1592,6678284360167790911561),(1593,136905708282049),(1594,77380587620358628872519861),(1595,382843355748802580),(1596,6510092319),(1597,1013423726283399303),(1598,222105577046060),(1599,218254736023556),(1600,869291495843684413),(1601,116558836432959),(1602,62129320009769),(1603,8191322753158515671172),(1604,1572927),(1605,1837530776884428881),(1606,1837530776884428832),(1607,1294423),(1608,14831853600),(1609,8855301950424768430248),(1610,77380144655278989489987729),(1611,901211),(1612,1837530777756901457),(1613,118210855485512),(1614,9335083946570597949613),(1615,968391031363379333),(1616,9076811512392852275335),(1617,563012082607071317),(1618,1071983720276877513),(1619,37782916774043436552929324),(1620,60480052568105),(1621,292763115857379348),(1622,253977),(1623,4161134631),(1624,68726725288021),(1625,1108003719121936531),(1626,7382483003),(1627,76171182117838041390915780),(1628,596741507091464576815783280772),(1629,53332421550148),(1630,27808430148951558582378502),(1631,37480722248671019093557292),(1632,490942942623146004),(1633,7822068058931142991945),(1634,124801348304932),(1635,13221798029),(1636,4787225613019065034864830428250252),(1637,68727060865084),(1638,507963),(1639,5838979091),(1640,4160954387),(1641,4169419077551936315397),(1642,53332421550112),(1643,302088200883787143912926838834),(1644,1080994217999442092),(1645,1085491220019945617),(1646,17594266624020),(1647,25692551701197325070286852),(1648,2361457992901419450412),(1649,508960089911697440),(1650,959382182840967301),(1651,564558995595539335468333392017),(1652,53331682910233),(1653,968361341193601156),(1654,1040453574142976132),(1655,4575211414528975290444),(1656,126451421323305),(1657,7933059317931674083358),(1658,56629546868777),(1659,901151),(1660,7674777890300112208007),(1661,1139527817807634633),(1662,990909030104211589),(1663,1004420928229703839),(1664,122609976574111),(1665,968387732626989206),(1666,6107619353),(1667,1769943792292634630),(1668,959382179619250228),(1669,68725651234869),(1670,8187682863),(1671,118210990497894),(1672,1841994790200295428),(1673,3726625152843020312601),(1674,391842307391135762),(1675,401455),(1676,116004651442244),(1677,8597142120531425009812),(1678,70427788251393435224154260),(1679,382819713698390024),(1680,990910129817288852),(1681,123160269267102),(1682,454914145604149284),(1683,77378373745322217581052063),(1684,1040453574143393993),(1685,12684599388),(1686,55531042119757),(1687,1040453574143418569),(1688,4132530087506586288132),(1689,14942268071505056833607),(1690,33852284393686771224117264),(1691,14462706748440755486726),(1692,981902929958609095),(1693,25390246441303524251942918),(1694,9298167939327208341652),(1695,8560329699926614810760),(1696,56629546983465),(1697,120960574595205),(1698,633901773896662860164956283073),(1699,9335137994716411928752),(1700,132505782591689),(1701,56631425687559),(1702,68726255427661),(1703,68725651284027),(1704,2089338270595290063989420543066116),(1705,382828510462550021),(1706,59380540940324),(1707,8412674679794329354372),(1708,62128246087753),(1709,106115557138556),(1710,18610672678221916912980718385530798089),(1711,138553499295951),(1712,9445872508951535780027),(1713,59380540940356),(1714,62129655259183),(1715,574473397090807682966138028164),(1716,131957436063918),(1717,77380587633869974691815598),(1718,9076798001593969721415),(1719,35737282355232),(1720,1121531563320582337),(1721,8254922790),(1722,53331616145440),(1723,62128917127200),(1724,436895898267099168),(1725,6936790978778857381961),(1726,563012082606932016),(1727,14832083052),(1728,70126220933327874010955926),(1729,1108005919286091926),(1730,116011094679700),(1731,131954817900625),(1732,131947905490976),(1733,131954817900576),(1734,2068937015120757474300021983723524),(1735,252565763055637102942576877574),(1736,70126110207819738898301060),(1737,74357498236005667501834391),(1738,8892375589155761168519),(1739,594281344819589377503037358216),(1740,1044949476249747589),(1741,56627600547865),(1742,70126110207823587592184006),(1743,7382507551),(1744,62129319714847),(1745,117111143178387),(1746,563005485335814217),(1747,68727060881470),(1748,1067478469435760772),(1749,8389533799),(1750,1040453574142902404),(1751,8389509151),(1752,6912622639),(1753,56629211316271),(1754,499943544405434436),(1755,255033179362054345897000714244),(1756,56631426162767),(1757,463924644199129120),(1758,114912320364612),(1759,7674638256168252850309),(1760,88255311515560969450618884),(1761,563017030878896181),(1762,1013431426489106636),(1763,123709890928846),(1764,122608969900183),(1765,136905372795073),(1766,136905372541121),(1767,53331213099025),(1768,8560329705974398599375),(1769,62871669684270893737582734),(1770,131406069620886),(1771,5192923324204199844668415011962904),(1772,1035950524204638342),(1773,563012083211083824),(1774,905307647540011140),(1775,905323041642504345),(1776,905323041642455173),(1777,9335065917328211574932),(1778,1013430327111753876),(1779,1139534415078654100),(1780,9445872513900143747292),(1781,9445818456958840709280),(1782,29139205824517),(1783,59927746158624),(1784,8892375604549394137252),(1785,9076838540037124833342),(1786,130298906689604),(1787,815239503753126021),(1788,139104933036225),(1789,139104933036273),(1790,136905708314825),(1791,508960090381033489),(1792,609136020496080754009288392838),(1793,9187514494832574906515),(1794,905311496703254663),(1795,87421443252359),(1796,508963389319012425),(1797,716156463525970052),(1798,454914145604149268),(1799,968361891083722887),(1800,9335137994714801250492),(1801,87971199090823),(1802,9482513769128321556613),(1803,1783487578738401321),(1804,1013430326977274009),(1805,8412530547011919970436),(1806,9335178527112722612397),(1807,309503447895647244559117860868),(1808,1085494519158710445),(1809,1085497268072390820),(1810,4612140911129562128406),(1811,1121526065091354820),(1812,77682782190777489442808000),(1813,1108003720128938134),(1814,11953940565911451246596),(1815,9335174030110769184968),(1816,140754200355045),(1817,139104932782273),(1818,8188207183),(1819,140754200436965),(1820,37480832969667857997201445),(1821,136905372770529),(1822,1108009218089869462),(1823,495443793135919174),(1824,70126110207819738898407560),(1825,8892371100951109099721),(1826,120960709206212),(1827,69219231389185426411004063),(1828,1121531563320287401),(1829,1031445275242807497),(1830,508946894630887441),(1831,86867928686625),(1832,9445872506202488479932),(1833,120960574726291),(1834,47834259308569),(1835,9224493560170953719986),(1836,4362485782),(1837,68726054076466),(1838,120960574963845),(1839,436884899660742676),(1840,62128916783121),(1841,9445818456959444811977),(1842,76473450434700800018350225),(1843,9335178530960543686844),(1844,8855504620655411175605),(1845,8302025743298712903840),(1846,8781695141208057897161),(1847,1139547611097391305),(1848,119859452272786),(1849,1040449725516660871),(1850,4706086068968265568331064403099785),(1851,869282149525799060),(1852,905316444102901908),(1853,1139537157682937943),(1854,1031441426750709908),(1855,574468863618817452035002777672),(1856,8855446084306689687696),(1857,1108003719927685270),(1858,68917036863791566125514884),(1859,74357203029547646484463766),(1860,3557023769),(1861,117112082899092),(1862,1031448024021835924),(1863,136904768495712),(1864,67076786634805),(1865,67077793439809),(1866,633898146196781231554717909152),(1867,1108007568553951367),(1868,1080994217999245484),(1869,999917328669024391),(1870,999917328669073543),(1871,1121518367436087431),(1872,74357461301979076927676551),(1873,9335137996365948010660),(1874,9335174023513430990996),(1875,9335137999112780685444),(1876,6912745513),(1877,62871669742819887916654734),(1878,7583981647),(1879,1139528917520589001),(1880,62128916733969),(1881,7121289985950399848601),(1882,10805321820),(1883,67626878033993),(1884,53332488216601),(1885,8560329692229227577479),(1886,136904298897532),(1887,77378373619193386508279909),(1888,8449622213886123122823),(1889,35738154688537),(1890,1031445275242733716),(1891,8449599694788474871961),(1892,968373436022988947),(1893,1013428127551135879),(1894,1031441426146295955),(1895,9335178524913699397813),(1896,4362567728),(1897,77380587539285588571758798),(1898,1153060607123661005),(1899,7674750867053080682629),(1900,9445746397715199697049),(1901,309519165702410366387248021545),(1902,4362510358),(1903,47833118318617),(1904,1135039063399170237),(1905,1108007568822427783),(1906,16711999657),(1907,8560284658432313163912),(1908,1040449724912705683),(1909,8892362086054467592393),(1910,76472970819349935096955080),(1911,64987400661665223802036359),(1912,75264118773201901591314632),(1913,307043285955912527111399260236),(1914,990910129817165977),(1915,1031445275377049801),(1916,1108007568822427798),(1917,9335137994715606622356),(1918,8892375602350102446216),(1919,1031441426146336915),(1920,968384431541919879),(1921,130299711848496),(1922,9335137994716412084412),(1923,1008928926910234782),(1924,74356981655105213906362518),(1925,959366238378950809),(1926,108312164221061),(1927,549492486155345988),(1928,139104932995303),(1929,55528894308372),(1930,86865780940825),(1931,4612122903329531928601),(1932,71637415128354257066598598),(1933,5838782486),(1934,98966248267911),(1935,626466878298031264889001279512),(1936,72241878047169870420320452),(1937,125359158239381),(1938,405366852517617708),(1939,4612235519709502054470),(1940,711647912471830561),(1941,1842018980395655174),(1942,563003285440069692),(1943,123709689569481),(1944,9445818456958974992544),(1945,117661972824128),(1946,1112506219103461523),(1947,53331213148177),(1948,136905372795105),(1949,215419098215602639894023913476),(1950,563000534513369133),(1951,136905372737705),(1952,1085493418036633764),(1953,62129319895113),(1954,2535531483601038758156160695681028),(1955,463918596079820825),(1956,229707773003489284),(1957,959374485387387033),(1958,184665178586120209),(1959,9335065929424987136153),(1960,116010624778388),(1961,126454441418854),(1962,9445602263832808644761),(1963,1031442526463664276),(1964,7121204408210355814535),(1965,9445746381771072995481),(1966,9187523500931043066009),(1967,508929300431577105),(1968,9076798001593970114583),(1969,1031430430090666036),(1970,4990064567963310287404148496597126),(1971,6235720156976914792583),(1972,34638710341676),(1973,508967238280945737),(1974,16712081639),(1975,77380587498685011130130452),(1976,9076843046387409870887),(1977,84023517582448072386084882),(1978,56630687899673),(1979,9335174023513430991036),(1980,1121518367436087494),(1981,7416482938118726230048),(1982,62129319755838),(1983,563012082606809141),(1984,815244452025278597),(1985,9335137996365679403184),(1986,9445818456959444263057),(1987,1139534415213011092),(1988,1837521980522930254),(1989,6912720937),(1990,454892702778163205),(1991,67077793480751),(1992,1139547611433148585),(1993,1153060606586691772),(1994,391853302507315220),(1995,62870046294220767264604295),(1996,76473450461726246140805320),(1997,463918595274121235),(1998,2271751207637107473949635981131780),(1999,4094124070),(2000,98531217821736868141146180),(2001,959376683940782227),(2002,761192459464155268),(2003,53332488609865),(2004,1013398437112299536),(2005,9335165016312028504233),(2006,66498779058360583853776966),(2007,47830433693704),(2008,20272694539926415967319730203404607494),(2009,53330676514841),(2010,508962289807368260),(2011,508962288800735305),(2012,139104932864213),(2013,88255274563517779733061636),(2014,968373436425642131),(2015,5838782489),(2016,1013416029299310728),(2017,9445872482559229943961),(2018,2064446),(2019,122060220457095),(2020,122060220211335),(2021,1040455223410417811),(2022,563003285909700633),(2023,1040455223679312073),(2024,1013431426824708302),(2025,1044962112981942297),(2026,19647000139804861551255560),(2027,123709689569425),(2028,8892344070555909496992),(2029,619037123143232547231437594758),(2030,6510190624),(2031,1139547611097530583),(2032,139104932995287),(2033,9482747966750479745108),(2034,30829305680793252013326340),(2035,8412679160296561352741),(2036,9298059812248247607377),(2037,27203967239144242988359686),(2038,292768064733552672),(2039,436884902143983641),(2040,30224768984008543076139012),(2041,508967237542551600),(2042,77380587593335931865243849),(2043,269901457077455982749745725444),(2044,436889297707253777),(2045,3557154854),(2046,6912647215),(2047,77380587570810235804811452),(2048,454892702778335252),(2049,1121518367771648213),(2050,86863633391633),(2051,116551789518869),(2052,53330676359185),(2053,968380033428299912),(2054,247606143699950350403966746630),(2055,4612104899927212531765),(2056,7933050298088102748294),(2057,139104932995304),(2058,128108608659496),(2059,1918569482702643314692),(2060,117661972496408),(2061,27203967239142594794635270),(2062,1753300),(2063,990909029500002437),(2064,8117526773515532419205),(2065,47832916992025),(2066,609138438938087850119192182918),(2067,9999654948),(2068,454892702644117512),(2069,117661972627496),(2070,959370086870941849),(2071,9076870068535266394247),(2072,8264852992934283845665),(2073,87971199082632),(2074,56629010014249),(2075,508963389251854384),(2076,8080633278769633886343),(2077,436899746758729745),(2078,328779816906178577),(2079,382835107062530056),(2080,136904567349449),(2081,37783101318059662709833774),(2082,56630687637529),(2083,56628070391816),(2084,109408991109221),(2085,8301994206003068993669),(2086,486444291267928137),(2087,139104932864084),(2088,8892375591354986168456),(2089,954875284611965077),(2090,435807790236709231395010084996),(2091,549493036447842323),(2092,14647264289761727758386),(2093,12684795957),(2094,712723),(2095,4612100384781706362926),(2096,968391028141875336),(2097,116558836457556),(2098,35737349382169),(2099,11878801468),(2100,507942),(2101,1139534415213011140),(2102,120960709206149),(2103,1139534415213011077),(2104,252558206272996199300352745478),(2105,68726255534125),(2106,7932820615056929751176),(2107,1842007985816510510),(2108,240188478282967622498522669102),(2109,56630687899710),(2110,33853723433387551353020441),(2111,3800484189480675614761),(2112,30225285519868054475153412),(2113,68726725238869),(2114,135802303979684),(2115,328789163828871193),(2116,1139534413736353951),(2117,74357498236005664011919492),(2118,486445391383273513),(2119,4612194981816908029993),(2120,901185),(2121,56629211340841),(2122,68727060881473),(2123,309518561313305554164793163820),(2124,47833655091207),(2125,508963389520404553),(2126,60480052453449),(2127,62128917282889),(2128,9335137994716479037604),(2129,34156176249234388490338350),(2130,1040455223410417817),(2131,720660063086321799),(2132,2398355985746165424149),(2133,126457260597391),(2134,454910297112125460),(2135,255033179472752825838554259477),(2136,2140029502324100751364),(2137,6678284360168126455881),(2138,68723436593188),(2139,8188125263),(2140,30226244885681618611650564),(2141,3726625148993857298457),(2142,563005484866117705),(2143,56630956449865),(2144,454917444138770437),(2145,436891499951816712),(2146,1787946645930016772),(2147,10847144909993683369990),(2148,106115557081140),(2149,14942295080455551303696),(2150,75264044986225606753058948),(2151,8389042221),(2152,62127776325680),(2153,360328106927792153),(2154,283753167957860360),(2155,846776246755074181),(2156,508942496182009897),(2157,68726724976693),(2158,309517654139239919536151314476),(2159,5838651411),(2160,508942496182009901),(2161,62129789599789),(2162,47830433603591),(2163,9335137998564702724284),(2164,5839003679),(2165,97926681115942210632744964),(2166,1040453574143418518),(2167,11207688214),(2168,139104932995241),(2169,67627347927078),(2170,1153045214564819104),(2171,5192893615155299808378178881724585),(2172,4575080794195117850668),(2173,56630687899689),(2174,309514329703916443748513726508),(2175,3726625153942532038681),(2176,959350843336884357),(2177,2398355985748044693545),(2178,414377899861377029),(2179,508950742452011053),(2180,77379554472072366102151327),(2181,70126110248358183530209478),(2182,8191250673024489439367),(2183,1031448024424554697),(2184,138549069316159),(2185,9297807599672186118169),(2186,463918595140018198),(2187,2619671858843062804484),(2188,9335137994714801275044),(2189,123616465476733266517180420),(2190,441403896880578610),(2191,8389255239),(2192,68725315878991),(2193,35737685041172),(2194,563017030409134125),(2195,136902150586440),(2196,8560302679977648242821),(2197,70126220946838673094656133),(2198,8188182593),(2199,3394583758416736583686),(2200,1040455223410417796),(2201,4575080794195117875246),(2202,122105234316143551899140102),(2203,8892371098750475092164),(2204,224305472921662),(2205,117106310848599),(2206,328789163828887559),(2207,53881573187643),(2208,490917101146767368),(2209,46732801286149),(2210,90719508308102),(2211,7583809583),(2212,901179),(2213,9298280541413258748096),(2214,309518863286488021993932832784),(2215,2662693),(2216,77380587552798586611278025),(2217,9445746396615620960409),(2218,1085497268072390852),(2219,1842018978516606982),(2220,5903674260050381160580),(2221,1040449721489588296),(2222,106113677860960),(2223,508966136890007593),(2224,88521356869648),(2225,8523332621290513662121),(2226,67623992074276),(2227,1139534413736255647),(2228,106113677393950),(2229,106113677860894),(2230,3763586205429203845164),(2231,2028401911310838193864330094723078),(2232,1819489987679658030),(2233,8264952076524132671509),(2234,4888637661339185843954703119097992),(2235,79169199546393),(2236,212951379493263056943727231000),(2237,88521357598736),(2238,88520953937936),(2239,77380144848953015792959657),(2240,562985691710447648),(2241,53199193144132843315757192),(2242,9076838540037728886919),(2243,77380144857960215047700649),(2244,4543769844176793034921651578470536),(2245,123705863905296),(2246,1013429776953229457),(2247,508963388110798895),(2248,74659729681894429093699748),(2249,887277853652852772),(2250,382846105198592005),(2251,255033179362054345897000755204),(2252,8449514115399096279176),(2253,8892344074403931758751),(2254,68727664812109),(2255,139104932913377),(2256,309519165296523446122929709097),(2257,563003285440184340),(2258,58337533773424132162265223),(2259,553996086185402441),(2260,67077793103919),(2261,418877101442629640),(2262,62129319985199),(2263,1013432526336262303),(2264,40133852299271),(2265,83568588398613),(2266,490925348289396781),(2267,1819522976518250549),(2268,9445746381770133381279),(2269,1157557610485874752),(2270,67074571862063),(2271,279807697290302658488111005712),(2272,9335137992516583301273),(2273,9335137974922853712048),(2274,1648379043114606670),(2275,67074370428967),(2276,279805279438555332391464910852),(2277,70126147101307335890870441),(2278,1139536058171293783),(2279,1139534415615705294),(2280,139103322218702),(2281,508956241486774316),(2282,70126184003803232857030790),(2283,1044962114592628775),(2284,3136216737647807332357),(2285,1112516666678870180),(2286,3800470672084522532871),(2287,126455716831366),(2288,11207589910),(2289,4169464109700120789036),(2290,37782363340203724858834988),(2291,136905708314793),(2292,3726688205987186515988),(2293,563012082338537545),(2294,1040449725516685447),(2295,7416311780993062330500),(2296,140754200436905),(2297,250091091644622525645818544165),(2298,140754200338601),(2299,116556621946912),(2300,31131979884579026288918532),(2301,499956189325746201),(2302,508960088569397265),(2303,126456656355462),(2304,722987208486467894123423760388),(2305,837764099362398351),(2306,56628405936153),(2307,62128917176352),(2308,563003285775695925),(2309,4575080794195117850661),(2310,4575080795294830805029),(2311,141304224751712),(2312,62128917061649),(2313,1031441426817859781),(2314,7584145473),(2315,17181909223),(2316,72241841050086833722220694),(2317,436889300593090577),(2318,139101174472756),(2319,436866207963070484),(2320,436871705521192977),(2321,1153058410315161801),(2322,1085494517682479270),(2323,8560320698774204096645),(2324,1787958191271911447),(2325,1139542655241158743),(2326,4575080794194580906006),(2327,74357793388417197140197542),(2328,252566971723193293893406105639),(2329,5192853998051469872759626201047201),(2330,9335138000214372655293),(2331,5192923329041194570895914067009712),(2332,527407191603038671507628138537),(2333,1085498917339480236),(2337,77380144848956864553672879),(2338,126448199704617),(2340,9445746396615621025951),(2341,19647295310230786880356356),(2345,328785314934104084),(2348,14905478154053499658272),(2351,574473397570423017886463475845),(2353,139104932864215),(2354,139104932995273),(2356,74357719601440902302277839),(2357,15435571241),(2359,584377824689800799288105926788),(2360,328780366661976081),(2361,328798508603834385),(2363,508967235126427693),(2364,238718270792957957),(2367,83569393803297),(2368,292756517445353489),(2369,1080943079768530976),(2370,1139536062601142440),(2371,5903647236803349586053),(2372,217706725228588),(2374,508967237945114662),(2375,1842034374364053553),(2376,127558851682366),(2381,75566055071195379099197599),(2382,210469453973824877519932899334),(2384,436889300794343433),(2385,1736791),(2391,77380587588826833874542796),(2394,8560320698775479427205),(2395,67103020796430335752716433),(2396,1040457422299799716),(2397,512564606734553706001419346056),(2398,9335083949870810767524),(2399,62127776047141),(2400,71637415128336662732808358),(2401,8560302672830822645896),(2404,4169419072054378020868),(2405,1026935627428962436),(2407,32989308690452),(2408,3763527633344072458260),(2410,8560329629548675391510),(2411,127558851682329),(2412,5839003673),(2414,7674732831760427630725),(2416,119860794851527),(2418,76473450434700800018342033),(2419,1031444175731146949),(2422,14315123807345938309124),(2423,1139537711398584407),(2424,9445746397716005118153),(2425,6107619350),(2426,3099161103420054618116),(2427,3557154857),(2428,14631419981),(2429,810731505945059460),(2430,1080956279209861169),(2431,14942191485018731257860),(2433,9335065932172424085664),(2434,9445746396616359248032),(2437,55529364168745),(2439,139102919499972),(2440,77380144857966263838302384),(2441,56628405936150),(2444,463918593932075033),(2446,12819210398),(2452,959370086871089305),(2457,71939277558301698171330695),(2458,633901773527669425848631042248),(2459,1139543209829441713),(2461,6912925769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f2112c2251ff5 0x47e241ecee9085a 0xc0c4b8833f0542 0x47e64a588c09ff7) (w 0x37847de8f01001d 0x48f621584609e03 0x2d8291fc1d31e01 0x53473c52419646)) (q (w 0xc1c82b5247822e 0x415e8f28538860f 0x4796321842d1b31 0x493621385bb0989) (w 0x5c2214c429226d 0x1a2433348e191c2 0x9ea89bc6f10dde 0x173c8ce8b4f033e))) (q (q (w 0xa0439789491582 0x22620cfc5911516 0x9f4190427b9ad6 0x435a560c3711482) (w 0x32044bb420d841a 0x8c0074b4f9292 0x33be7ee8cee9903 0x24726b5ce7b1241)) (q (w 0x2abc4504e7b95f6 0x34ee2438d3aa49f 0x1b0284bc593212d 0x100c34e46c18efe) (w 0x18ec2f98abf0c22 0x254a928c215157f 0x4340b9525586ca 0x496e03a81c724af)))) (q (q (q (w 0x389a297c52f08f5 0x4ad45368409093a 0x403224ec63b0be6 0x228a536c31d0206) (w 0x642713ce310f02 0x101c23d500d8ee6 0x497637c8dc2880f 0xfaa930cb8108f5)) (q (w 0x40491c526780ea 0x20ee0fa8b891076 0x39ca5c4cb5d13b9 0x484578523982ae) (w 0x49b61b787ea95e3 0xc7293acbbb1149 0x1c4446a525da4ba 0x191e323842d1352))) (q (q (w 0x235644e8be31149 0x173293dc07322f9 0x226293ec4df16a2 0x2dc450528b807a) (w 0x162c6ac8814a527 0x2d742e687e90b26 0x5aa5aec4df0e5e 0x499c44e5295825e)) (q (w 0x229444d887924cf 0x28862838a20a52f 0x4b294cc8d5112d 0x22b294fc6b50866) (w 0x4bc86352a58ee2 0xc3c08d832ea54f 0x16845c08a1ea553 0x2c9e3378b26a557))))) (q (q (q (q (w 0x156a956ce151131 0x17320a3c1470832 0xa6c16d52b18b16 0x37167458dc4a567) (w 0x3a3a86ec35f21b9 0x2de44544e8f8c92 0x4b1e0208b6ca58b 0xe6c76e8a4b063e)) (q (w 0xdac8f152cd8606 0xcf4963833aa3c7 0x50c94e52c78606 0x4b3476e831b063e) (w 0x29a4454529d8606 0x228c3c09216a5a7 0x4b7e6fc88aca5b7 0xb446ed86ab17e1))) (q (q (w 0xcf47a4834097e3 0x23e45e08864a5c7 0x322696d8c889783 0x17aa881c3032205) (w 0x440a974c5a9266a 0x383c00752eb86da 0x4b1696288a29c1f 0x225c44f8bf11149)) (q (w 0x1c64394872715e2 0x3b948cf88ad258a 0x2bc643c88a31776 0x22647bf8acb11a5) (w 0x22b49628bbb15e2 0x3b9464488a3233e 0x3a565d2db1136 0x27ac72e811923da)))) (q (q (q (w 0x490444c4af18a4a 0x387e1b88e1e9913 0x6aa7bfc07911dd 0x3ef4738800f008e) (w 0x74c0a88bb72016 0x39c451a88989ce3 0xf4c0bf83630202 0x22540e98bcd02a2)) (q (w 0x49060258a14a33f 0x22dc578858714d1 0x2bc646088b5070e 0x2bf447f8e07146d) (w 0x19bc6588d7d09be 0x74c0bf8bb70582 0x39c467388729963 0x10c42e6889909c2))) (q (q (w 0x5fc0808bcd0b22 0x235c89381d302a2 0x149491c8a38979b 0x5fc6588bcd122e) (w 0x467c57881d302a2 0x2eec7728b991766 0x340a578cacb177a 0x252c5784bb382a2)) (q (w 0x54491c843a95e3 0x22925e6c52503a6 0x39ca578cbbb15e2 0x60c00784392482) (w 0x32c62a88a2d1f7a 0x22b2673ce331159 0x4b7a578ce3315e2 0x2272681c89b0e32)))))) (q (q (q (q (q (w 0xe1c48f4e739732 0x2bc456583351246 0xcd67398bbd1776 0x340c739927d1595) (w 0x1aac39790dc95e3 0x153a8cfc9ab0d52 0x22644e38b651c2a 0x164c5788727233e)) (q (w 0x1c642e685870b16 0x2b2c26f83351dca 0x226c6818e730cde 0x2ef44548bbb114a) (w 0x3de219ac8791136 0x13a2578c4330b86 0x9a492844e98eea 0x19bc41d8c5296cb))) (q (q (w 0x340e0e88f969077 0x2fd270ac39b25d5 0xcac44c4bf597b6 0x3e5e4df83348657) (w 0x7447038df722b1 0x1a848488334a2b3 0x22b28cfc8a50c56 0x4bfc5764f979f2e)) (q (w 0x313c1248107021e 0x10c618181f50862 0x2332576d27b0309 0x22a2920c8cb07ce) (w 0x2bb2928cf971e22 0xb4452d83eb00b6 0x494419a919f1596 0x2bb644e8ee5112e)))) (q (q (q (w 0x28e293dca5b1129 0x32c293ec52523da 0x1a8421888991bee 0x110c44e889f0ede) (w 0x1c6451e81b50382 0x4944168919f1596 0x3b9444b83350736 0x4a4a19acaed24fa)) (q (w 0x3b9419a901d0bee 0xcd643c8f97233e 0x10c6447927f1479 0x160219acb990669) (w 0x4bf41e24581827a 0x2d411a4acb8736 0x44b2096c12d098a 0x252c4594aed8e5e))) (q (q (w 0x177c90c8aed1963 0x2af44814f978d42 0x350c7a8519f91a2 0x3c67eccfd0246) (w 0x4a5c4544d439ca6 0x3912928c89702be 0x14947bc92391d0a 0x1f9c5ae4e858012)) (q (w 0x22a426f88a50cde 0x225c44e8949074a 0x13a44568b0b0fcf 0x1904772833524a2) (w 0x1c5470d44e98c76 0x13a44514b5d9aae 0x18ec6a18e8509d3 0x13a2742c7190e52))))) (q (q (q (q (w 0x2bcc6a18e850872 0x350e169824889d3 0x232447c88651716 0x2192565c8351596) (w 0x4f44df88ed12ca 0x2e2e09e928092cb 0x3a1631b8b5b0469 0x3de648f8ccb1245)) (q (w 0x1dac35090ef0c6d 0x4f421b872f0736 0x43be4df889a8c6f 0x6bc45687270f02) (w 0x2e6444c84e90e32 0x14fc2a28d1c835f 0x18a4999889489d3 0x226c21b86371296))) (q (q (w 0x294c00788a108f6 0x22b419a87190246 0x18a46c2854a8c53 0x17742d385a109d2) (w 0xd8c2d486350bae 0x317a274c7190e52 0x2c8c2a586298e2a 0x4aaa31bc635001e)) (q (w 0x150470d4d858a4a 0x17b2928c0090e2a 0x17b608086a115da 0x2e40c38a331135) (w 0x355c2f684c5015e 0x3a7c21b8f7924a2 0x169c2d0800908f6 0x22b444b85d70bba)))) (q (q (q (w 0x2de419a8ee50b52 0x2f0447640af89d2 0x2e45fc8ed08173 0x2d46498d1c8173) (w 0x4b7477284bd025a 0x9c01680b901ba 0x3c091854b07be 0x2d6c649402d8c6a)) (q (w 0x48c7728dbf0c6e 0x2e65bc8635001e 0x2e425e80b52049 0x2e623d8ee50e32) (w 0x1c4438c8e850c51 0xed40c3896481bb 0x37425e863716b6 0x3e5c01687110172))) (q (q (w 0x11ec6c28f7902b6 0x13a4057800f0246 0xcd40af8635112e 0x169c2d08b791dca) (w 0x22b42eb85df0bba 0x9b439f402d8b52 0x3d941878a1d1cae 0x18ec2f98719001e)) (q (w 0x7ac0c38aca815f 0xbf455f80a70562 0x18ec2f98bdb066a 0x160419f40b98e32) (w 0x486405c82930602 0x10dc0668d930436 0x2e040579185205e 0x298c29f854525ce))))))) (q (q (q (q (q (q (w 0xb42f9863b093a 0xcd438c85dd0bbe 0x169c2d08b791dca 0x29a447c402d8b52) (w 0x2e2c43740af91ea 0x13dc05792d3123e 0x35414380a68173 0x26fc65840cd81b6)) (q (w 0x2be94180ae81ab 0x76406ec94b1129 0x2e42f481b5015e 0x2de47728335112e) (w 0x352057ce31115a 0x22b42c380af0b7e 0x11ec631802d0b52 0x1c6463985a70b42))) (q (q (w 0x2be585891c805b 0x3b9445687e71145 0x2e65de8bbb0c12 0x225a06ac02d1145) (w 0x2e406a812d807a 0xb477283351776 0x61c57f81688173 0x170c02481e70052)) (q (w 0x4bc00784b50982 0x3a0c080812314a6 0x1d64057847b1a3a 0x1e2405b85a50b5a) (w 0xcd405c802d02be 0x1c9c5dd86351dca 0x35638c87290c82 0x35405b8525015d)))) (q (q (q (w 0xb477283350f12 0x2eec5cc81af0172 0x226439486410e4e 0x499c48440d58e32) (w 0x240c47689051196 0x2eec394864101aa 0xb477283350e32 0x22645cc81af0172)) (q (w 0x23641c388d6805b 0xf446588cd11a6 0xf9c59340b98aa2 0x244431d89291206) (w 0x3b6a06ac92d115a 0xb446ed80d50d56 0x24b449488f3115a 0xcd405c891111a2))) (q (q (w 0x204a06ac63b1dca 0x23cc1cd8d13141e 0x2344481892d1252 0x3b9419a812d1222) (w 0x3543a085510c76 0x232c62d88d681ab 0x2b22096c8d11192 0x13542658cbd0442)) (q (w 0x23cc1f382d11a26 0xf44888903125a 0x4b62a88899025a 0xf6494803d11a5) (w 0xb45cc80d50259 0x3b9431d8551007a 0x23ba01ec3351132 0x4f403a80790176))))) (q (q (q (q (w 0x2ec03c88fe8177 0x2ec03c89108177 0xcd401e80af2056 0xb45cc88991dca) (w 0xb4951403d8c76 0x3564df88ac8177 0x4b62f281b51475 0x6d40c3918d0bd5)) (q (w 0x4b42de85b713a2 0x4b42dd82d10736 0x34645c0412d8736 0x40340968587239e) (w 0xcd45f888ad0ee6 0x228445288a907ce 0x226c31d889f113a 0xf40168b990176))) (q (q (w 0xf65798ee5112e 0x375205dc57d102d 0x228a096c4331b26 0x182477283350172) (w 0x1c6439387811776 0x467c7a28a688173 0xf9c6ac810b020a 0x24a4488892d1f2a)) (q (w 0x2bc81587e71206 0x1c9c3c080b9115a 0x1c6401e86091776 0x2e6444c8ee5066a) (w 0x2aaa016cf6d005a 0x35bc66882671aa6 0x2f4201ec39b0482 0x2ec453e8bb506c6)))) (q (q (q (w 0x93443940af87ce 0x4b8c33b8ada8173 0x1aa48214105867a 0x354c8ab90c482b7) (w 0xa6c4e8416984ce 0x292466881391fca 0x23c40e3839b1dba 0x40047c68fe707de)) (q (w 0x434181861915de 0xb418a8069123e 0xd320d7c33502be 0x1c5c59441e786ca) (w 0x4c4126c1390f2a 0x16242c789570176 0x2ca2136c10d1c1a 0x1aa4550428780d6))) (q (q (w 0x255a158c8170fca 0xeac14382b118fe 0x163c2c4826d074a 0x9b626f810d1c1a) (w 0xe941d5920b2175 0xcf40b28452850f 0xc7c13684df050e 0x23e4136c303021a)) (q (w 0xa1e22088f51526 0x205c3f286b10edd 0x4c41cd81c7049a 0x163c1f0853c849b) (w 0x283c1b2836b049a 0x71c1cd831d12ae 0x936143810d0606 0x235c469924104d9)))))) (q (q (q (q (q (w 0x9b6220824d0772 0x2c5a143cbe311ad 0x4004080854915e2 0x22547728525112e) (w 0x1a418181bb1142 0xcd40af802d062a 0x22a46bb8e728563 0xac644f8f110562)) (q (w 0x49d4158920f242d 0xd3414c922e8563 0xac217ec6190436 0x2ea0d7cbbb035e) (w 0x283c56883ed18fe 0xfbe1818f8c876b 0x31fc05d858f0a79 0x43448283b507de))) (q (q (w 0x71c1cd8957141e 0x14c478886468177 0x255c09781af1776 0xac40168335038e) (w 0x6bc05d8908835f 0x1d0401683b9049a 0x2eec19a82b11e22 0xb2c0f690868177)) (q (w 0x1fdc2568374835f 0xfa40d78c4918fe 0x3b94136895518d2 0x3c443a0802d113a) (w 0x2eec19a82b10a62 0x3b9414340bb8176 0x2e6405d8909126a 0xac47888335005a)))) (q (q (q (w 0x76c55a40bb9776 0x1dcc05d88a2835f 0xc4429740bba42e 0x9b605d88ac849b) (w 0xa1e18d8e1f067d 0xa1a158c1092001 0x449c47642878606 0x2e046e39002876b)) (q (w 0x7ac18f43ef8a4a 0xcd221bc72f1552 0x226c1cd802d1e2e 0x2ef445444c584da) (w 0x400467488ae89d3 0x2d94360452f89be 0x18ac718849d025a 0xc5438c85f30c76))) (q (q (w 0x3b945de80bb005a 0x22f429788b4825b 0x14945c2800f2472 0x2cbc8ad449d8202) (w 0x14be29884111b92 0x355c2978e890939 0xb41818719219a 0x3b942928b99066a)) (q (w 0x229224ec12d09d2 0x127472e858714d2 0x9b4292812d09d2 0x12765f1889e825b) (w 0x227a274c3710fc9 0xcd4136802d15a6 0x2252297cb99025a 0x5cc09a807122c2))))) (q (q (q (q (w 0xf4c1dc81b502da 0x4342c884368a7f 0xcd4016826d0606 0x227c297863b0be6) (w 0x4a62096c4c5025a 0x3a3c01683351732 0x3a2444a426d9c4e 0xfbe1f785bd086f)) (q (w 0xcd413688a3113e 0xfbc19a426d805a 0x255444f43ef805a 0x226c1b683ef098b) (w 0x2ec456802d066a 0x228409688a304da 0x18c6838d36825b 0x4f4181817102da))) (q (q (w 0xfbe3f092ec84db 0x2bcc297c649112d 0xda408189608baf 0x2ccc43e82b12002) (w 0xc0c93a85d718a6 0x22b4739802d066a 0xac469840bb8176 0x190431d8909126a)) (q (w 0x2e64181861925ae 0xb409680bb027a 0x46d43a4402d866a 0x14bc96b40bb86e2) (w 0xb60968335005a 0x21f451a89ff0fc9 0x36ac453412d8606 0xb419ac8a90563)))) (q (q (q (w 0x4254453452f915a 0x22f42de891e8baf 0x23fc03c89008bcb 0x14bc7dc92630bdb) (w 0x3cfc29787731342 0x18a601688a68c13 0x18ae29681550acd 0x18de1fe910f1489)) (q (w 0x18ee45390951151 0x227c320d041034d 0x23bc4da8a668c8f 0x26843ba88ac8c93) (w 0x36ac4c346779946 0x192489389a10cee 0x24ac651893e8cef 0x449c304802d0cee))) (q (q (w 0x19de32489a10eea 0x42dc53485930c41 0x246a310c72f0bde 0xb433b8bd71356) (w 0x19244d087751b9a 0x1882323c647114a 0x1c1c39446218d46 0x19261fe86530a96)) (q (w 0x84233bc71b1705 0x3f6c2a442118512 0x4a6a144c7390b4a 0x151a358c52b0b82) (w 0x443421f46c1a5ce 0x11de23b92ae8e33 0x1cfe10783810651 0x11da3b9d02d1131)))))))) (q (q (q (q (q (q (q (w 0x1a8c67b47e18b4a 0x1fde0a88e768fcf 0x133a437cc6b1131 0x2262464c41316aa) (w 0x4240b748cb98be 0x67c4bb48cd80d6 0xeb44b8419f8b22 0x234e2138bb291a3)) (q (w 0xf5a46bcceb0ac9 0x3bba4abc3db266e 0x47a45774965884e 0x261e08686fd0df6) (w 0x27ba423c847133d 0xe6c4b349ef87fa 0x285e2808a1692cf 0x287634392e722a9))) (q (q (w 0x226251dc1d1250d 0x182c70d430f861e 0x153c67e8f510e52 0x182e2a487150e0e) (w 0x1b4a202c11f0809 0x29b2522c6ab1a1a 0xd7c1b483051996 0x1de40c94a638e5e)) (q (w 0x253c30f85548327 0x9cc8b24a678ede 0xdac6f783c71b86 0x18fe31f91ca94db) (w 0x114a53ec4df17e5 0x29c2550c48509aa 0x80c44c4aa982a6 0xca619488988407)))) (q (q (q (w 0x2262196c32d1131 0xe0444c437b86f6 0x48609088988703 0x2262197c32f1131) (w 0xc5409243318662 0x4ae18a812a824b 0x226208bc1171131 0x47444c411b8236)) (q (w 0x48e0918898823b 0x2262103c2071131 0xc3444c43238646 0xdfe1bf8898861b) (w 0x2262104c2091131 0x84c44c420f841e 0x85618a82148427 0x226210cc3150431))) (q (q (w 0x265444c4327864e 0x2aae5e78898932b 0x226255fcbdf1131 0x2dc444c4acb97ce) (w 0x2996532889895a7 0x226256dcb9f1131 0x2f8444c4aed96de 0x2bce5f2889895e3)) (q (w 0x22621c6c3150719 0x2c6c44c4aff98ea 0x2c6e61588989617 0x2262593cc351131) (w 0x1f0444c46358c6a 0x26064c088988f83 0x2262594cd5b1131 0x2ac444c4a319462))))) (q (q (q (q (w 0x1e5e3cb88989563 0x2262597cde11131 0x3b1c44c4b5599e6 0x2c8e591889896cb) (w 0x22624f4c9e91131 0x3b2444c4b6f9d9e 0x2de67a7889896e3 0x22624bac9751131)) (q (w 0x216444c4b8b9e16 0x2e6664f889890b3 0x22625cfcef51131 0x92c44c4bb19eba) (w 0x2eee7de88988497 0x22625decdf71131 0x3e8c44c4bc198e2 0x4a618a8128979f))) (q (q (w 0x22625e8d0851131 0x1d3c44c4bd7a166 0x2f7e18a91728e9f 0x32e25f0d1991131) (w 0x274c44c4be3862a 0x2f966f1889893a7 0x22625e4cbc91131 0x464444c49c99392)) (q (w 0x18c6318889897cf 0x22625f8cddf1131 0x4a1444c4bf99e3e 0x30d691388989857) (w 0x226262dd3291131 0x38c44c4c5f9f56 0x1a618a806881c7 0x53a1a7c34f1131)))) (q (q (q (w 0xc54960414f862a 0x4ce099889898c7 0xc92359c6b31131 0x66c44c4325862a) (w 0x31a67a588988337 0x226243fc87f1131 0x295444c4b019602 0x31ae18a92ee94ab)) (q (w 0x2262638c31525f5 0x39a444c4c739ca6 0x2bae18a8aea98eb 0x2262649cda31131) (w 0x422444c49e193c2 0x23ae18a88ea993f 0x2262528ca511131 0xc5425142938526))) (q (q (w 0x328e18a90388947 0x226265cc3151e39 0x386444c429d853a 0xab61568898997b) (w 0x39d2679cf811131 0x3d4444c4cfd862a 0x347686b88989a33 0x226260ecc1d1131)) (q (w 0xe0c44c4d379e02 0x354e91f88988707 0x2262570cae11131 0x4aa444c4495892a) (w 0x83610688989ab7 0x22620bcc1791131 0x2e3c44c450f8a1e 0xd661ac8898971f)))))) (q (q (q (q (q (w 0x22626b3c3151acd 0x388444c4d6fa48e 0x35ee6bd88989b0b 0x22626c9ce711131) (w 0x2d7444c4da3a2b2 0x2be057889896bb 0x27ba39fc73f1131 0x182c44c4315862a)) (q (w 0x18fe31f88988c17 0x22661f88a191f19 0x27be29d86ff15dd 0x245200bc017002a) (w 0x243a50cc919005a 0x45d42344dbfa0c6 0x784283878313aa 0x18609c806093ab))) (q (q (w 0x253c36b880123e5 0x1aac354876d0dea 0x3e3c86e48018ede 0x1cbc3378e352106) (w 0x3086610853c9b8f 0x3726254911f08a1 0x1fa26efcc7f02dd 0x1eec0a483a30752)) (q (w 0xc82003c0070f36 0x29ea1d1c10f23b2 0x42c21d4c6c50e42 0x1eee181833f25ee) (w 0x185a4acc3a512b1 0x123e34486f3091e 0x1eea6f0c10924f1 0x7cc0f68a79074a)))) (q (q (q (w 0x1dec5f493048f77 0x22dc03c88b897d3 0x286403c89209bc7 0x37de2bd81989243) (w 0x39f2360c5250d81 0x1345188a510e22 0x2946649846108d6 0x49b270ccaf30c25)) (q (w 0x3b5c41e436786ce 0x784597483d885a 0x47c57586149c37 0x2bae2a3854f0e22) (w 0x3202598c11f1661 0x18dc76285291972 0x41b400746379c96 0x2e0e6878b829c43))) (q (q (w 0x22fc2b2812f12d1 0x15247ed89bb085e 0x3f3c2db8b830e06 0xdcc49f4b838a4a) (w 0x1a844b389b911ee 0x13c45f924d075a 0x1524077800f1376 0x2e04213812f2042)) (q (w 0x343e292856b09de 0x26dc6878b8308f5 0x14944db4b838a4a 0x15ac7ed847a936f) (w 0x14943818e5d18e2 0x331c1944d0f936e 0x13c37380d70522 0x3f2438485651b2a))))) (q (q (q (q (w 0x1b9e2838ca1085e 0x3c22663c6a312cd 0x389e65081591c7a 0x178c3c186e703c9) (w 0x39744db85071cc6 0x1dba373c5250a8e 0x1a8c718cdab2222 0xd5474c87631152)) (q (w 0x22a2135c19504d6 0x20d40f283731c62 0x1a8435f82690566 0x11ec7978e6b249a) (w 0x13c373826b0b0a 0x3c50585610092 0x1c0c72e8547024a 0x186477b85251c4e))) (q (q (w 0x3be20f2c9b71706 0x15ac23d85b71a1e 0x26dc0068c7301de 0x7944dd8e2084d7) (w 0x328400741e584d6 0x3c0a98a0a84d7 0x7944db901f0232 0x21e20f2c5250a92)) (q (w 0xbdc8bf4437886e 0x25dc45646bf8f06 0x10dc514832b06c6 0x161c69c85bb02aa) (w 0x11ec2b5814d01de 0x7942d485a70b42 0x24cc534893a886f 0x3f2464046e7927e)))) (q (q (q (w 0xff473e883588c6 0x151441a49b78a4a 0x24e46d788bc906b 0x358c33788a89417) (w 0x23143f389429707 0xf7c4db8a0b1706 0x1a8437385250a96 0x3c4dd804f249a)) (q (w 0x26dc41a854b07fe 0x34e42b585bb1702 0x161c292847b1e5e 0x7942d385a10b52) (w 0xeb459546e7886e 0x26ec02788bf249a 0x20d42a583ff001e 0x10dc0f285a9127e))) (q (q (w 0x2e042b586e70a0e 0x26de29284270b76 0x26e41d68ca9115d 0x22bc65488d8915f) (w 0x5640248c3b1416 0x3bac21b81e50b52 0x26dc213856b0dce 0x20d44bf800e82b3)) (q (w 0x26ec41ac4270a4a 0x141c21b81e502b2 0x20d20acc5bb0dce 0x56435086ed009e) (w 0x15ac283843703ca 0x13e37384270b76 0x16ec0278e9b1069 0x1b9c283843703ca))))))) (q (q (q (q (q (q (w 0x7942d085a708f6 0x168c2d58d38809f 0x141c3c18bee82b3 0x3c6c96a855a83cb) (w 0x168667a833a886f 0xcba373d2a3121d 0x308c24b870f20a6 0x1de44ed8bd51c22)) (q (w 0x3a9c8354835a43a 0x22be02790e720de 0x5843ca8fdd102d 0x1af465248d98212) (w 0x104430f8ab692ff 0x26ee0ef8bbc936f 0x2112505c7090659 0x1cbc2c8853d090a))) (q (q (w 0x2b646608844956f 0x168611185a0908b 0xcfa595c1f51a49 0x45020a1c2210286) (w 0x12cc5d64b8383da 0x1a24327860e9847 0x121c8bc4c3b87f6 0x255a640c5390a7a)) (q (w 0xa3c10a4ca18ef2 0x476c307854b005e 0x40da654c7050e0e 0x218c5d54cc185a2) (w 0x1c9a431c77912ae 0xc0419649579416 0x255c3838d1a9757 0x343e2948d5699eb)))) (q (q (q (w 0x40cc61ccc390309 0x36be3bf91f09a37 0x388615282a914f1 0x522713c2c50da6) (w 0x29241a080430616 0x2d343dc82230b42 0x43fa021c39b0fca 0x40c69d47b998ca)) (q (w 0x2bbc30089cd140e 0x2952300c3030bde 0x844504a5583b6 0x22845ac860c969b) (w 0x3c20885250a2a 0x3bfc4a884630856 0x4840c0460d87fa 0x1494306843f00aa))) (q (q (w 0xff4231846b0c7a 0x6025acceff12a2 0x149421f80550a82 0xff4231846b0c7a) (w 0x150677f860d12a2 0x34ee080884f1469 0x270411181451621 0x149445088a7112e)) (q (w 0x3b1425186931a76 0x10fc02a8b590a82 0x118c31e860d08f6 0x1c441fe818d08d6) (w 0x3bfc4a885250a4e 0x128e24885b2828b 0x128a2a0c6531155 0x183629381451e5e))))) (q (q (q (q (w 0x7cc37e862310a9 0x188e190831d03da 0x17324e0c2c5231d 0x11f42574b598e8a) (w 0x4ac416989dd10ba 0x251c4e08b590daa 0x188c1b483711142 0x225c45484c70a2a)) (q (w 0xd445688a3114e 0x3c080864f0c7a 0x183480f8ec5062a 0x149c0a28f2f0a4a) (w 0xff436c43159dfe 0x3bfc4a885270e22 0x29cc970460d828a 0x399a311c71108ce))) (q (q (w 0x11ec58b849315d6 0x21aa36cc5270e1a 0x35ac46789231326 0x149445588cf8042) (w 0x193c31e86d909e6 0xff418a86230ca6 0x149c0a284c712a2 0x128a18ac60d1dfe)) (q (w 0x192445588a10042 0x3cbc18a8b650242 0x5162938525028a 0x124428988cf1abd) (w 0x2d6436a4315898e 0x22a442e84e505a6 0x228c4568b2d112e 0xc54231842b162e)))) (q (q (q (w 0x3cbc43043158b0e 0x392c1fe910f0b4e 0x339477f800f010e 0x13cc67c44e5828a) (w 0x118c028802889e7 0xa426385cc8053 0x40418a88a31d6a 0x3aea014c0870b0e)) (q (w 0x15dc25143158c7a 0x25942b28463162e 0xa40438153085e 0x60c068825e8053) (w 0x124402a80570a26 0x111c0c684671abe 0x39f455f80290cae 0x3c2728087062a))) (q (q (w 0x5147258ce51dfe 0x488c455402987fa 0x2a746fe8a3f0f1a 0x12cc02a8b170a26) (w 0x3bfc00784e508b2 0x124401483fd19ca 0x119a02ac1451c96 0xa404380550a82)) (q (w 0x5146728eff001e 0x1504235405587fa 0x3c043802900aa 0x51467283fd1dfe) (w 0x1566ee846a8053 0x17540da8719037d 0x15ec217818d9146 0x11ec18a84670aee)))))) (q (q (q (q (q (w 0x12442638587010e 0x13c428585071c96 0x3bfc672864f00aa 0x3c1fe81450052) (w 0xa677f814519ca 0x228c43c903b10b9 0x142c28384c70052 0x161c32783fd08c2)) (q (w 0x149c8138e7c80ab 0x4ae42bf81eb0b66 0x15440108d5f087e 0x27320a2c5c900aa) (w 0x19b430b831583d6 0x3d5c08085871516 0x3bac58b88ad0c9e 0x5160a288a107fa))) (q (q (w 0x228a223c5a91cf5 0x61c0b94459828a 0x1e0c0c3c5df035a 0x12e425e84bb0de2) (w 0x3c423d809b04a2 0x4040928c71042a 0x183c73e8025051e 0xff4382870723b6)) (q (w 0x443c283864f0052 0x94642b805b0b4e 0x27a251c78321ed 0x33f40f18e7d0046) (w 0xff46ec84a30bd2 0x215c283864f0052 0x17cc2cf44a38f06 0x61c1c485e88973)))) (q (q (q (w 0x61e02d85070136 0x33e2f480cf0de1 0x33c37085df01b1 0x185c14a8187013e) (w 0x3c40778101062a 0x3764014800f1d9a 0xff432785071e42 0x12e421f84bd0946)) (q (w 0x215c88785a704a2 0x39f2067c05508b2 0xff404a802319fa 0x128c4b6888081b3) (w 0x11ec44981010852 0x36400780cf1d9a 0x116442b910f0b4e 0x193c01483fd088e))) (q (q (w 0x228a067c14500aa 0x51406780d9809e 0x1b7c61788aa819f 0x8c017846b0c2e) (w 0xbe7ab864f07fa 0x3d5c0178a531155 0x22ac3278728805f 0x33c02a802f0aba)) (q (w 0x33e06788aa805f 0x18243be8ca91385 0x3c632783fd0882 0x357c34387710dd1) (w 0x10fc22d84bb01e2 0xbc067802d23aa 0xbe32783fd00aa 0x22461d88570b65))))) (q (q (q (q (w 0x39f477d8d670e22 0xbc0048cb91946 0xbe327802907fa 0x1c4429492b50249) (w 0xff401785470a9e 0x48f2017c64f0052 0x3a02ac47b09e2 0x33e1fe802f1926)) (q (w 0x15602a84fd1389 0x3c661a87111301 0x3c41fe8055019d 0x63202ac64f005e) (w 0x161c8878479098e 0x17cc4e2850b0af6 0x3c400787051d2e 0x151c2bb8c930c9e))) (q (q (w 0x15429383fd005e 0x40140df886c819f 0x21e40b981b5035a 0x15ec080910f0052) (w 0x27142a385770a16 0x12402d85271cfa 0x3c0678467008e 0x324c32780f100aa)) (q (w 0x2be2067c3fd005e 0x228c2ea81b507ba 0xc9c37186df10f2 0x131c0678a4d0c1e) (w 0x39f42a38587138a 0x1548878527001e 0xff40178c9301e2 0x224a017c64f0052)))) (q (q (q (w 0x7144354055a226 0x1540108887019f 0x2a6c88a8b7a80ab 0x424078c13d1f7e) (w 0x61e2c08a5c828b 0x29920c6cb370c2d 0x230a0d6c7592486 0x20c2794251944e)) (q (w 0x2e6408d800e8107 0x211c1e142959eae 0xc9e6828998862b 0x1fca1c4c03b0f3d) (w 0x164c2c582770482 0x370c0e391bd078e 0x906397836d12ee 0xf0213bc365259d))) (q (q (w 0xb3616686d10502 0x451a214c10d24e5 0x9cc537443f873e 0xf7c0f589ee888f) (w 0x1166086860f0c22 0x10f222dc10d258d 0x11ae38d8677103e 0x128e1f084d30895)) (q (w 0x43ca25ccfed0785 0x11aa25dcd0d0536 0x25c2235c02d08f2 0x23a225eca790082) (w 0xcba23fc53d08fe 0x1a8c61f44e58f42 0x13f62088aac89e7 0x205a289c4df1025))))))))) (q (q (q (q (q (q (q (q (w 0x43c44c45279e1e 0x1bd46fa87628a83 0xa04302455d8e5a 0x114c2538aac8b3f) (w 0x447c254844a894f 0x44bc252847a8bbf 0x18162c385ab0b46 0xc72306c5ab13ed)) (q (w 0xc0c09a89cd245a 0x11143f0847a8c47 0x2e9c2d4802922a6 0x111680e877b03c2) (w 0x223481a83ad1bad 0xb4304889701c6 0x221c80c80211122 0x11043bd85c9088a))) (q (q (w 0x2e14465837281c7 0x15842af8bc90e1e 0x48743bd85d90bb6 0x1c342ec8562888b) (w 0x15863af87650e06 0x38e071817710f1 0x1241ad800b013d 0xd6e216870d083e)) (q (w 0x16c1ad925716dd 0x10b48b1889f08c6 0x13ec02780e302be 0x78c0da84990b56) (w 0x198a1adc77b174e 0x4a5420f45d9a4c6 0x3fc1be81988bb7 0x15a438487610333)))) (q (q (q (w 0x4a480385db252a 0x27a2094c52d02be 0xdcc0948445083e 0x118c02d85d9012a) (w 0x64402780e31e32 0x16ac2f08499035e 0x1dec5d381b509f6 0x4a6349835b0d1a)) (q (w 0x38c5d28cad117d 0xd6c34688a9035e 0x4a63bd81290822 0x1a6c0d7d31d07a9) (w 0x27c32e825506b7 0xdcc207800d08c6 0x6dc3ad8bef1162 0x13bc2138f190ef6))) (q (q (w 0xef20dbc04f055e 0x115423442558016 0xef662f8657200e 0x27c231860708d1) (w 0x3429681a5077a 0x6d412a8373036e 0x258c4588bef025e 0xabc21384ef0ad6)) (q (w 0x38c0af877b0252 0x131490e400d809e 0x258c2b0809f86c6 0x13c071877b084e) (w 0x27c3b24129801a 0x3409482af0b56 0x36071877b009e 0x2a3c497409fa03a))))) (q (q (q (q (w 0x1c9c39683b90b92 0x16a43bd89e90e06 0x25a445c4129813e 0x8423d92490b02) (w 0x1ce400680e30252 0x487462183f913d2 0x4a604f877b0b52 0x39420dbc2f7230d)) (q (w 0x1cec4e5924906b6 0x4bc425f81b716ce 0x27c2d4877b08ea 0x305c8f082be855f) (w 0x1cec4e582af0792 0x11d4094830316ce 0x49242c084c1049e 0x12fc0db80e3001a))) (q (q (w 0x1dec04f85a925e2 0xabc32b8636855f 0x27c2d480e302be 0x443c76942af8252) (w 0x3cbc91985ea857f 0xd6e2d4877b0fc2 0x1d8460b82b918c5 0xbdc0db85c70e72)) (q (w 0x398c8cd865d0d7e 0x1dec15782bf06b6 0x4a404f85a9001a 0x1a4989893c836f) (w 0x449c45085810042 0x57c22086c52336 0x27c2d4800d01c6 0xabe0db88970252)))) (q (q (q (w 0x1a41d690351265 0x4047b7891f117a 0xabc1ad8b692492 0x34071815f0ef6) (w 0x225c094809f0b52 0x68c092400d836e 0xafc2948f2f25e2 0x34725910f1d8a)) (q (w 0x57c04f85a90252 0x5b2006c77b01c6 0x1a60ed8581036a 0x16ec04fc58102d9) (w 0x16a412781db036a 0x31c42b240e38ef6 0x12cc034906f0253 0x93c8a980e30bc2))) (q (q (w 0x1a6080877b0b52 0x3ee4071c0c51141 0x16a403485490a4a 0x1524259812880d3) (w 0x16ec83785250bc2 0x3ee44488021110e 0x1dec2d4915300d2 0x4a60bb901c80d3)) (q (w 0x378a0d1c87900d2 0x22aa0dbd167144e 0x1a444f424fa4c6 0x4c0c086860480d3) (w 0xc0c18e83632362 0xabe0d18069021a 0x76c15fd27110bd 0x43415781b503c6)))))) (q (q (q (q (q (w 0x43431181a300d2 0x68c1dc874100d2 0xc92034c00d113a 0x1c2c386873925ce) (w 0x2dc3438f051726 0x3445091d12546 0x3ee40db41a380d2 0x6dc0718924836f)) (q (w 0x38e12788a10346 0x3e0c37792350ccd 0x1d9428085eb079a 0x68e2d5877b0d1a) (w 0x6de80391b31109 0x1a343b28363146a 0x22da127c77b0b56 0x11ec44280f71d12))) (q (q (w 0xf9c4c385fe81ef 0xabe31188b5117a 0x1d043b28f050cda 0x434006877b0772) (w 0x1a460d895506c6 0x179c3718d26864b 0x16f460d81930eca 0x25541b1832503b6)) (q (w 0x69c43c80690ef6 0x1a43bd824f01ee 0x3f6423d424f8252 0x2f8a192c77b1816) (w 0x9bc05086ef0572 0x3bb40d192cb1b52 0x336c1be83cd1972 0xc9460a81911da6)))) (q (q (q (w 0x41ac8378525115e 0x840c991c11142 0x38c390824f0b52 0x38e034800d0ef6) (w 0x11ec7c983631469 0x149460a81910202 0x2284034877b20d6 0x64e7dc88ab0042)) (q (w 0x19b42ff86931149 0x1dec29e85870eca 0x14ec37d895506c6 0x1ce43b041a3821a) (w 0x161c0d1847b049f 0xd8c034877b0a7a 0x68e43c810d12aa 0x1dec23d85a3049d))) (q (q (w 0x21e44aa836300d2 0x22f40ed85e6849f 0x1a4c2498e890bca 0x1dec12785ab0eca) (w 0x21e44aa83630aa2 0x16ac4be8764849f 0x11ec2d184768573 0x1dec0ed85bd0572)) (q (w 0x17dc08682ae864b 0xabc2fe81a2855f 0xd8c12785f7064a 0xee43a08acf12aa) (w 0x21e400680e300d2 0xae41b184c48347 0x3a2445b81db0b7a 0x1dec43c81a301ee))))) (q (q (q (q (w 0x69c07bc19300d2 0x3de0c980f70dce 0x3dc8e881e12605 0x4a407b41a380d2) (w 0x305408c90548253 0x14441488a4f05de 0x4ba42f58b311daa 0x68c1be8c170252)) (q (w 0x38c07b81e123a2 0x1a6006877b00d2 0x327c5f281211b7d 0x1a40bb81e1034e) (w 0x4a625b926881ef 0x27a439c921d17d1 0x1a40ed877b0b52 0x224443a816a8347))) (q (q (w 0x221a0b5c021030e 0x2f24080816b013e 0x274c0da81e31f72 0x1a42d480f7001a) (w 0x27e44f81a30ef6 0x8405b8f7704a1 0x4874006809f1142 0x27e44f81a300d2)) (q (w 0x41bc7c98c7304d5 0x1c0c386809f20d6 0x1dec44f85a913d2 0x22d204fc069243a) (w 0x22520b5ccdd057e 0x2a3c43d4187995a 0x3dc5f481db030e 0x48743bd89e90e5a)))) (q (q (q (w 0x68e3bd819100d2 0x16ac3bd8191118d 0x4874195424f8346 0x38344454291861e) (w 0x1c0c5ea816b1106 0xa4408080ef0ace 0x27c034921d0a5a 0x2ebc0da88b10b0e)) (q (w 0x68c2d5824f08f6 0x1dec00680f70322 0x10d4514832a81df 0x48740778127001e) (w 0x11ec04f853100d2 0x6440d185ab049e 0xcc2077c0f70ef6 0x47fc5804127840e))) (q (q (w 0x199c4f282071556 0x143c37886ef0d0e 0x9542b28dd50866 0x11ec27a80ef0012) (w 0x3dc90e800d049e 0x1dec0c8806916fe 0x11ea077c1a30b56 0x3bc0ed816b975e)) (q (w 0x68c2d5877b0322 0x344c10988a481df 0x5bc080889d065e 0x29ec1f3888a849f) (w 0x223c42d825588a6 0x297c12782af9106 0x15940978155001e 0x131c25988971452))))))) (q (q (q (q (q (q (w 0x76c5f78e9d13a6 0x27c0348b7f243a 0x22c42dd800d01ee 0x16ac0c880ef08f6) (w 0xaba127c77b0346 0x12cc2b2812f11c2 0x952157ca5f098e 0x220c447885b1826)) (q (w 0x4d444a425594be 0x6d452f825502e2 0x3444b82af0bd2 0x16ec5bf809f01ee) (w 0x644077847b1162 0x93c3bd81a30b56 0x4d481e885c84ab 0x14e2157c895113a))) (q (q (w 0x68444681010cf2 0x223c6bd888b0c7e 0x93c12a82af1106 0x16ac077847b1162) (w 0x1dec0c881a30b0e 0x27c0348531243a 0x9ba006c00d01ee 0x1a623a8dd3016a)) (q (w 0x229a05ac3ad1129 0x3480e40ef9812 0x407204fc09f0a62 0x3ee445540f79f72) (w 0x12f47f241a3a03a 0x68e92781a2849f 0x9563af8cd90ec1 0xabe1d591c714f1)))) (q (q (q (w 0x2b0a046c08d112d 0x38fa15cc2390e42 0x267a15fc4a90d5a 0x1e44424325a24a) (w 0xdce351928c86b7 0xe221decb150e95 0xe26229844b0026 0x112c009803b0221)) (q (w 0x10480b411188a6 0x1be437b8a490a76 0x1e421e4c967225a 0xe4863441f8262) (w 0x1f5c20f8b11207e 0x31f221acfbb0f9e 0x22b2222c3ab219e 0x101c6f8445596a2))) (q (q (w 0xc0c21a440788f6 0x124e4a588b688ef 0x12ce17781d707b5 0xc541b38d0d1501) (w 0x136c59a881508e6 0x2dc20e4c72f0392 0x2c8c007837b1bee 0x4843fb8acb173e)) (q (w 0x272490e85b2862b 0x1347e48e2b0aee 0x54c709818103c2 0x2e7c56584970242) (w 0x986130889686cf 0x2f9445687f701b9 0x228408e88a303c2 0x7845dd800e892f))))) (q (q (q (q (w 0x125e45084971146 0x4622260c40f12c9 0x24099840f12ca 0xcaa099c087085e) (w 0x82444b44c58e26 0x3f242de80dc89b7 0xb045a744ef8306 0x5dc27788ac89f7)) (q (w 0x125c0a988a303c2 0x2d445a744979142 0x124a277c2c106ce 0xc5227dc4fb0b22) (w 0x25d43fb84fb183a 0x2d444bb44ef89de 0xcaa280c36309f7 0x252c8b545118e2a))) (q (q (w 0x252c42f44ef89de 0x125c27788a08a53 0x3c7748f5289df 0x158604980871aa6) (w 0x45c2b3c30f0659 0x13ea2d1c1eb0b03 0x2aac01383631596 0x168e2d1800e8b57)) (q (w 0xcc22d9c1bf0b9d 0x2d4413f45c79a56 0x16ac1dc80a306ce 0x9fc03f85a284ff) (w 0x92482385610b56 0x16c24b88a109de 0xe04106427f912e 0x2cbc5a88eb4841b)))) (q (q (q (w 0x3c45084971732 0x13be4508153029a 0x6040df812123ed 0x228480584ef147e) (w 0x23a277c27f092e 0x22748f58e0d0992 0x120c14085390a32 0x40457285cd15b2)) (q (w 0x4845a884ef138e 0x342475a4561892e 0x32246848d2a8b47 0x17522d5c52506ce) (w 0x17660da81dd1986 0x17640bd81510925 0x1d042d588ff08aa 0x171e10985c68b57))) (q (q (w 0x3c2e3819f1179 0x22d22e3c59117ae 0x54c2e385d9833e 0x16ac0bd8151029a) (w 0x2e657e80b88b8f 0x175429484e10bb1 0x171c0da81d303ba 0x41d2294c5ab0b22)) (q (w 0x158429445ab83a6 0x125c450827f09de 0xf9c90d885c84ff 0x125c44b88a5113a) (w 0x217415c88a889df 0x2e42778897113a 0x2df489b42b9892e 0xf540e98f990922)))))) (q (q (q (q (q (w 0xe0c6b08b8f1ffe 0xae43bc850f0d0e 0x1c8424b85c909de 0x14c413f88ad243a) (w 0xe0e3bc83828573 0x3472148c1170521 0x487470784ef8426 0x9fc45681dd0522)) (q (w 0xb92287c2b91142 0x1fc06983b7015a 0x9ba056c1dd0012 0x83468e802b18ba) (w 0xf4c056800f1556 0x17242878c2b05de 0xe0c148921d092e 0x9fc45682b903ba))) (q (q (w 0x4841b38c888057 0x22b4450921d113e 0x32445c740ad84fe 0x34dc0da921d0ef2) (w 0x45ac730885c81a7 0x34dc06988a903ba 0x22b424b80ad0056 0x3642015c8a104fe)) (q (w 0x2f8410380ad93ce 0x35bc04e865d140a 0x474280812681a7 0x229213fc5c90496) (w 0x2d4444f82b99782 0xd45688c6485cb 0x14f43978d4d216e 0x2414483800f0a72)))) (q (q (q (w 0x40408b82e513ae 0x19444bb83630662 0x34c13f8a050c8a 0xac1258b511142) (w 0x124a13fc4970b92 0xd8c759889d0572 0x82415ccb5112ee 0x34c17b827f0406)) (q (w 0xac45085c90496 0x3494434427f892e 0x229444e85d509c2 0x1724125863101a6) (w 0x22b41c181dd036a 0x1ce474342e583d6 0x27a40ba87030e1a 0xc3413d43b79792))) (q (q (w 0x95c19482b50e1e 0xf541db858705ca 0x48743bc86b30706 0x1724450827f115a) (w 0x9fe01582f7092e 0xbdc19882030571 0x2c9c2e4824b01a6 0xe0415c42b5822e)) (q (w 0x92c06982f7056a 0x3c08b8b270b92 0xac13f8091010a 0xe0c45684971142) (w 0xe0a069c4971d6a 0x11543bc86b3076e 0x92c45080d30b0e 0x34e24b85c90056))))) (q (q (q (q (w 0x49c00781531ecd 0x229213fc291243a 0x253c45390ad0c7e 0x22a444a83ad13e2) (w 0xad644e921d113e 0x42b4633855d1f61 0x3aca15cc3e7170e 0x8244e58329193a)) (q (w 0xae2104d21d1ec6 0x227c45488a50b1e 0x227415a82090b0e 0x40408e800f006a) (w 0x48742c38d3704fe 0x172412584550522 0x9fe0da8d8a8413 0x49e09386691cf1))) (q (q (w 0x279c0998d230ac9 0x4ce08e8175001e 0x74c0ee827f024e 0x115490e82910412) (w 0x4ca0bac5c90496 0x274805812703ba 0xa4490e824b1a6e 0x49c6c385cc824f)) (q (w 0x1752093c1750b92 0xbd40ba8133837e 0x1e144e5837b1eaa 0x2e439085c9024e) (w 0x3ad41ee420985ea 0x5d4104897706c6 0x22b439085c90f0a 0x3ad469b4127824e)))) (q (q (q (w 0xac0698175024e 0x22aa015c4971142 0x188448340d3936a 0x49e4858905005a) (w 0x19bc1c389fb1229 0x36ac499417589be 0xb42e4824b02ea 0x5d4534893682eb)) (q (w 0x125c01580d3024e 0x479a069c8a91142 0x34c45581758e36 0x22aa069c8a10056) (w 0x34c45682099c66 0x1152069c8a10056 0xac45080d30412 0x34e24b85c90496))) (q (q (w 0x34c455871b1c91 0x22aa069c02b1142 0xd9c18a402b8056 0x2eec5de8e0e8413) (w 0x1154099427f83ba 0xbfc07e41338172 0x263c6c981ab1d66 0x1c54295873f0266)) (q (w 0x54c0c1804708ba 0x34dc5dd8665001e 0x1c5422e40478412 0x1c6c016832b0302) (w 0x11542e841339862 0x9fc71990410172 0x277c3bf81b50412 0x140c69184c08523)))))))) (q (q (q (q (q (q (q (w 0xa4433289e70aca 0xf441ac800f02a6 0x1724104804703a6 0xb46188e330e36) (w 0x11e13f89df0efe 0x157c6918e8108c5 0x28a42c28cc88413 0x1a6461681950412)) (q (w 0x1c3c38a830d0cca 0x13bc68e8aab0266 0x9fc0168c311196 0x4743fb820d0016) (w 0x38cc9568acb0b62 0x28a2005c9df0efe 0x1a7423a8d23087a 0x199438983230c2a))) (q (q (w 0x2c1e88d3715b6 0x47410692ad0fee 0x30c43bf80470012 0xac0168e3313be) (w 0x125c2e488a101a6 0xae0ee90a68017 0x60402685110ad1 0x384c007404782a6)) (q (w 0x612069c35903a6 0x34e0e980d31556 0x244c48b84550e9d 0x1532099c0791222) (w 0x6563a785872326 0x1cc4818c0718d1 0x8e403c8d431222 0x16ca039c00b03d6)))) (q (q (q (w 0x8263a0891108aa 0xa44338e611169 0x6540df88a51aee 0x21b2104c0790412) (w 0x2a8c005407380e6 0x27246fc88aa841b 0x22b40058079041a 0x9fe6d58628841b)) (q (w 0x479c44b42919156 0x83414888a8856b 0x1c540ca88a48523 0xcc40f5813318b6) (w 0x2c10688a90e82 0x77410480728267 0x225c38a830d13ea 0x4cc0d0820f0656))) (q (q (w 0xa4439087851152 0x7ac005820d0e82 0x2c6c19540738662 0x2c2a88e1302fe) (w 0x2a039c07303c2 0x45140c24133a546 0x74c195830f1c26 0x22ea039c33100e6)) (q (w 0x2a0cac00b144e 0x168c3b941a180f2 0x6848318c5b0e2a 0x34e00580d3032a) (w 0x1e0c4fa830d0655 0xcc403980d303c2 0x3c3e0813280e7 0x7845ab8e131c36))))) (q (q (q (q (w 0x4b9c27b8eaa81a7 0x2e2c10b854b1d16 0x2a099c9bb197a 0xaec099807920c6) (w 0x3ec86482ef15da 0x2c2a8815d1636 0x384c039837b0702 0x3ee6d181e102fe)) (q (w 0x3f0460e8e130145 0x3ec051d01d03c2 0x3ee005855101a6 0x34c00585510145) (w 0x1774034847a8147 0x1fc5ae8b0b1d1a 0x418c7e08cbd0116 0xf3c0518da300f2))) (q (q (w 0xdec1c0800b01f6 0x1a606981e100e6 0x3f045e78c1d1f49 0x34c0058551203a) (w 0x6fc451406980d2 0x19bc46e874a80ff 0xd8c005872f1482 0x22e039921d115a)) (q (w 0x28e039921d1f89 0x34e488802f1205 0x2f141ed838f0145 0x1cc04588a906f6) (w 0x2c513916a8117 0x323c005408b8116 0xd8c12584fa8147 0x1cc90e88ad00d2)))) (q (q (q (w 0x26ac464899881f7 0x318414c889d21f6 0x164c2c58b512192 0x3ec44b8d2b0b0e) (w 0x22b439087850d8a 0x22c1e88069243a 0x3ee00580a300e6 0x34ac2c3860b16a1)) (q (w 0x3ec455921d115a 0x33cc70540fb80e6 0x1cc04583d11cee 0x1ce07d80a31eb2) (w 0x228a045c4a91f59 0x4072034c06900e6 0x2c2a880690242 0x1a60e98e048017))) (q (q (w 0x240a039c085112d 0x14c43908647024e 0x22841dc81750c12 0x2292042d12700f2) (w 0x241a051c8a7211e 0x3ee893802d1b56 0x225c07d90410145 0x2284016800b010a)) (q (w 0x229a042d12700f2 0x225c005802d20fe 0x35c445280851b5e 0x21603c88a10e36) (w 0x28e016814d1c05 0x21613f80851151 0x21403c8ce71141 0x449c87d893a810b)))))) (q (q (q (q (q (w 0x19344b588a1005a 0x1cac44b88a1016e 0x229c67388ad0eea 0x31343ae40b7805a) (w 0x49e5fb840c81f7 0x1d6c34d82eb035d 0x305c10c91a48267 0x4cc3af838506fa)) (q (w 0x49c2a5811f1472 0x3f0c8fa80fb0b5a 0x1dd4673800b21e2 0x22b46fc87070e06) (w 0x131c2e840b7816e 0x10ac0418463037e 0x3cd4007808700d2 0x1f8467d847b19ca))) (q (q (w 0x373401480fb0b0e 0x2dc6fc87030e0e 0x602093c8ad0eea 0x49c791845f1682) (w 0x373401480fb0e56 0xc0c6fc87030e0e 0x268444b82230016 0x228c4568775016e)) (q (w 0x227c01688a71d7a 0x28d2042cdab010a 0xa445240b7877a 0x216042862881f7) (w 0x22843268bff1149 0x36bc4ef872b112e 0x18a404291270efe 0x225a042c0851152)))) (q (q (q (w 0x3cdc483412784ba 0x43e2099c8bf10e2 0xee46d8815d895a 0x273413c800b0606) (w 0x374099800b146a 0x404015900b23da 0x60a015c1530302 0x29e2099c15322ba)) (q (w 0xac09941758436 0x22a451788968057 0x27c47c581338436 0x229c8b583ad20d2) (w 0x47b401581530306 0x656774800e8057 0x132c716855314c1 0x387c71387ff1622))) (q (q (w 0x7cc0fa8f3b0f1e 0x147428f830318ae 0x34cc22741a186d2 0x1fa4036801d1542) (w 0x6844e689a50226 0x147c28e87af06d2 0xc0c43e8c570dee 0x1c0439888148227)) (q (w 0x2ed4413841309aa 0x74111844f08a6 0x1e520d0c06d0f4e 0x1fa43f581a120ba) (w 0x27344d290b50fca 0x686181887d18ae 0xc0c3f288231cb5 0x4acc53c41af83ea))))) (q (q (q (q (w 0x8361a28cb48413 0x149475782891a71 0xbc414b424b885e 0xa2600d92f484bb) (w 0x3c5443c4291897a 0xae693f88a2852f 0xaee435807910d1 0x22a172cf292061)) (q (w 0x41bc481408b8826 0x3a5c2b1800f0496 0x193c508424b8a4a 0x1ddc30642ef8a0e) (w 0x70483b8c8c85e3 0xc5663c88b685ff 0x1b6a191c4110b41 0x197444b43459fee))) (q (q (w 0xe067c8889686cf 0x227a0c7c311031d 0x1cf435843119462 0xe1e2e18e9c8707) (w 0x3bc21dbcd6b1241 0x2c44d43bd805a 0x2ce03c80b287a3 0x3da17dc1d705f5)) (q (w 0xbc62840f7a4c6 0xf6e3578a1287ab 0x3e32079c0f501e5 0xa7c25d40f5821e) (w 0x56e355815a853f 0x4532215c36d24b9 0x1cbc8de443d8b22 0x124e3bc8d4488bf)))) (q (q (q (w 0xafa0d6c75b0359 0x7cc79d42bf883a 0x5e0858016883b 0x189224bc10d16d9) (w 0x196c44b44bb8bde 0xbae17588968983 0x225a176c2ed112d 0xb7c44b42038406)) (q (w 0xbd617a889685bf 0x225a17bc2f7112d 0x197c44b44ef8caa 0x1406328889689f7) (w 0x225a287c657112d 0x192c44b45118c8a 0xbe617c88968a53 0x225a171c2e3112d))) (q (q (w 0x25c44b42e185c2 0x26e04d8896812f 0x225a04ec09d112d 0x20444b40918122) (w 0x22604488968103 0x225a103c207112d 0x8bc44b422d845a 0x8c61188896845f)) (q (w 0x225a102c205112d 0x25444b420b8416 0x94e1298896812b 0x225a12cc259112d) (w 0x97c44b425784ae 0x96e12d889684bf 0x85a11ac2390469 0x8e410a42178472))))))) (q (q (q (q (w 0x153611c866a842b 0x29ea11cc2390cc9 0x2c14301455f8d8a 0x253c299876f0dea) (w 0x15861cd83e7137a 0x419476182751405 0x6e61cd81350372 0x158e1b88b831481)) (q (w 0x8522c2c4db0c25 0xa3e309860f051e 0x23ba2d1c09d08cd 0x16ce47a88ed0052) (w 0x3ce22e3c5010b09 0x10407245d98982 0x2ccc0d49029216a 0x3892072c07503ea))) (q (q (w 0x6c20d4cf1302c2 0x12ac19341b19a1a 0x2cec4d58a9b233a 0x5418f43278e5e) (w 0x34fa255c10902de 0x5c8ca45db8a0e 0x177620f922c802f 0xb4446808511ed)) (q (w 0xbb4171826e8bc3 0x1f3c00181fe8bcf 0xdac3ce87990292 0xc7418f917106ca) (w 0xcec22d833d0452 0xd9c23446038606 0x16f445b4605813a 0x132c0fb4607921e)))) (q (q (w 0x1c5c3cf88171012 0x2c420fbc06b00c6 0x1bec09e8e550c3a 0x182e048904a8c13) (w 0x15446358021076d 0x1cc00743b7915a 0x185661988948c1b 0xc7430ec01b03fd)) (q (w 0x1f8c1b48305216a 0x1cc01546218fa2 0x188e1b590e08057 0x3f92312c0970305) (w 0x2fd441c4631821e 0x18f42f986bd096e 0x18de216871d194a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1324114371378741267),(3,212944728962165915215240151044),(5,12953264180),(6,139103322169537),(11,3136275293789885767685),(16,139102516093015),(20,125908377215129),(21,7933045813729995841576),(22,2040039),(23,132506520821961),(30,37782068102207860119961625),(33,152464945163502311546685138474790686015512),(35,74356870853012241870020660),(39,123709488275657),(42,529902717722496021592265203745),(44,59847953106111429574983815),(46,144128933447737351),(47,508946894765039623),(48,22541666254855),(52,905329638645112967),(57,84121834545192),(60,712789),(62,633901773564526867605167014047),(63,123155906691105),(64,79723788034088),(65,932355636938809479),(66,16711688345),(68,110510113611816),(69,66498779058381475044515913),(70,80274080735272),(71,33853944789827131569438764),(72,84121834528808),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,16980385985),(81,1121514518138265747),(84,9961593115210722435078),(86,574473094933189306742979231876),(87,4612194980716322824244),(89,68177841938519),(90,1294399),(91,7859258800049681301557),(92,1080973871396167761),(93,563017027187785773),(95,549707643026093256057979797638),(98,139104865656919),(100,67076719501344),(102,62871669612198455084646532),(103,7895855035226115022873),(105,8892362090994417172552),(106,2064449),(108,118211795820640),(110,1294461),(113,1139543211976958005),(114,2535551286409246197309061845893124),(118,218258896773124),(119,1035868049221386265),(120,47831440367620),(121,9076816018191837995155),(122,454910295165779973),(123,16980582625),(124,8523427206779434082451),(125,117111478493284),(126,14161494171),(130,37783101241483073398423556),(136,24181209923200708662960146),(137,2535581001202573302397006170628120),(138,4501496501875354517541),(139,84122639949876),(141,117107988783156),(142,84122639835188),(144,117108257234996),(145,117107988668468),(146,684629066775560245),(147,1044926384022028328),(148,9076843046387410673871),(149,954845044417790005),(150,37781145733483925388730393),(153,7416460387133629464615),(161,27490542411783),(162,391842307323928597),(163,5839069191),(167,1139537705760907317),(172,9335065932723656401095),(173,4612194986215491715130),(174,558481542260047916),(180,15091224628078475214873),(181,77380144799409572540940448),(186,11207688245),(187,1139534415212847257),(188,7859002109165579575348),(195,1294361),(198,70126147029229946415054908),(199,1139516821147476115),(200,1153060607929049303),(201,1139534415078629429),(202,8523364146484884848772),(204,42041257451984714689062427564826591379),(205,571990867366727629557069152278),(207,68725986992159),(208,309519165185851986129604386852),(209,16980386006),(210,9076811512392852299977),(211,1753173),(212,4612140911129562193945),(214,626470506219318860588716105780),(215,2535553765009592383698006192758821),(216,36876369830154420143587344),(219,116558433525781),(220,4362330137),(223,86871083065377),(228,563003284970283025),(230,4021678473083544305710),(242,8892344071655152689311),(243,2068966730215651793863039443591174),(251,18777373904276899189622926607334391817),(254,10773132750418941878293),(256,88255274414892394825711620),(257,95118829191208),(258,125905692565544),(259,90718635196456),(260,252570296601189082355741368360),(261,125905155432488),(262,7382474811),(263,125905692565556),(264,8560320682279919001733),(265,125905155432500),(266,774709854475821097),(267,1026915284114505769),(268,1026915284114505781),(274,3557154823),(278,96218475716648),(279,127005338427432),(280,127004801294376),(281,508967238280781841),(282,95668719894569),(284,8855486620552901754921),(288,563003284097769497),(293,626472017007631478547913900104),(294,9076816011044274528403),(295,252558508319983662220550750212),(296,136350046027863),(297,128104178720808),(298,77380587633869427754631340),(299,792724804889280552),(300,1044931881714614312),(301,8560081975006121230376),(302,72846488364282292471103628),(303,1044931881714384936),(304,1044931881580167208),(307,22542136057863),(309,74357239909522245839634564),(310,30830818462433781957787673),(315,35738087759892),(317,77380587633869974691758132),(319,16711131249),(321,72846340956972236735357093),(323,37780887402496352330072068),(324,3099219650765100589062),(327,70126147164355527891656745),(328,25389729846883475479781397),(329,70126147164345635039248436),(330,8449577176790337634356),(331,86871619674145),(334,9335083949869669654580),(335,6912614447),(337,3355828239),(339,475422778704764485921533329460),(341,495430047025643534),(342,596759038729724023150615363636),(343,8187715631),(344,15436062833),(346,136905708314664),(348,123155503390753),(349,117661972430864),(350,10133946421),(351,68726389661775),(358,508967235394977837),(362,62126769250321),(365,252570296601189082355741343784),(366,37782953708079925550268453),(367,106114751782952),(368,97318524297256),(369,132503030849576),(370,1008893187613794337),(371,1139543212245393585),(373,106114751766568),(374,132503030833192),(375,9335137999664482885833),(376,1139543211977056444),(377,1139516821416157327),(378,106114751537192),(379,132504104607784),(380,132503030603816),(381,8892235973166648926343),(382,40878629223165041525382561119007465478),(383,279803768650328297666848866335),(387,549493036447866899),(390,12550823988),(391,12013690932),(392,81922609545268),(393,56630687506439),(394,954849988931387457),(401,109408319684649),(402,14905532228587726839871),(403,4612190477667256688665),(404,103366039732276),(405,103366039601204),(406,97867541938228),(407,846774597487591476),(408,103365100077108),(410,16108011645),(417,53198639737299335484866695),(418,255046176606031419450956234756),(419,4094124054),(420,6510092313),(421,37782916814587380084842549),(422,30829748429675369062522886),(423,4787215711312250152694669764755508),(424,4027015194),(425,105016045453470),(428,103364361871412),(429,116558433804312),(430,9076816017641746686098),(431,563017031214342189),(432,1022421581635739802),(435,132506789158952),(441,62129319690278),(443,4575067281746565644332),(444,1819489987478298665),(445,106115557187636),(447,139100906020916),(448,1139547611433148456),(449,990912328974688415),(451,118211392823431),(452,15089796980401340850194),(454,138551150108725),(465,46733271146501),(467,483359),(468,8449153783441192722449),(471,67077792981023),(472,9076883578784258318534),(474,1121506265894813760),(475,5608368711288796930101),(478,9187478466036428816584),(484,33248596292175345207148548),(488,10268180532),(490,76171514226785362506326217),(493,6913040431),(497,3726683708984293662752),(498,4612185974616713928748),(501,34155881083305463906639880),(503,30226466282644251840389124),(506,1044962112981966873),(514,1013427027905290373),(515,72846340952475784269037701),(526,26296276637646806627688466),(527,213856689512452),(532,3136275291041106698257),(533,563009331411722260),(536,8855121755854621450264),(538,252569994295893152610138660868),(539,127558851682326),(541,959354691829022854),(542,37783064352511172675223568),(543,7583834159),(545,79171347292193),(546,222109737934901),(547,32988906004525),(554,138552692973661),(556,71335183677961887726084121),(557,3173222820734786846741),(558,74357535124984168784773257),(559,68723839303727),(562,1842001386330562566),(565,1121520016971981000),(566,745537),(569,224306412503116),(571,30831298131822893934518276),(575,27808430162463454560198676),(576,74357830281905344559308966),(578,68727664648261),(581,436899746289295377),(583,77380144830940816575168676),(585,76473782548159416604680385),(586,9335174003719872446516),(587,25995041347459373848502278),(589,116561655931021),(590,7821874390950945824793),(592,126455515504777),(593,436895898267099206),(595,3726625152293264719880),(596,8389271631),(597,238718269719232517),(598,59),(599,981899631423725713),(601,9445602264933461123217),(604,35738289020960),(605,463926289104052231),(606,4161183751),(608,136905372803112),(610,124807187431476),(614,1648384541343924302),(615,436896997912944648),(620,1648379043114541134),(621,125905154768936),(626,56826081301418733940015156),(627,508966138433347621),(628,14610384289870383587374),(629,33853465129440271045066768),(631,136904835899432),(633,279805582334349753724082651168),(636,62129319895062),(637,136904835670056),(638,896271856888782856),(640,132506789388328),(641,74357203016031898994720918),(647,128108474212392),(648,132506789404712),(649,4575301488171192819785),(651,9445818456959310045329),(657,14351972260597132320786),(659,119688157584300920405565508),(660,128108608430120),(663,16913473776),(665,532539),(671,58337681405927359177236500),(672,55531041890309),(673,131956832010327),(678,9150666052578913615913),(684,67625804152854),(686,9335043396577402855492),(687,9150616447001911697425),(688,37480427087255041328357441),(689,562979093499682824),(690,122060220711062),(691,90169886793780),(693,1013428127551529110),(696,14905261974673376526368),(697,3542193743102302847003),(700,1085494519158989007),(702,7583948862),(703,1085494519158907081),(704,90170222338100),(705,3542193746401240399948),(706,8560320698773867495464),(716,1567320846489067604),(717,1567320846489067599),(719,55529901105197),(720,56629546958889),(721,8560194582591139160104),(725,7932969233844632977544),(727,1008928926910283980),(728,138553499295956),(729,7084238830028674629696),(730,33853944789819433645621292),(732,9445746396066267529375),(739,8892362092100639424552),(747,126452226728001),(748,136905372737576),(749,72846340961486832418758792),(750,963154829625891895878300672004),(751,68724778934340),(752,136896043286552),(754,8412728730129971986462),(755,132503634845736),(758,117661972889672),(760,213861857525859),(764,3099363781346339233798),(768,31133566421667903223046150),(769,140212952265871653763376010675274245193752),(770,8892267502764704342056),(771,8302039252440206442526),(772,463925193283641369),(773,8301994206003068969000),(774,689131016531509288),(778,10603913269),(782,10773348923201055662101),(784,118781573913544846685339688),(785,508942496181952557),(786,720660063086321704),(787,56629546967087),(788,2039910),(789,1108007568553533587),(790,1121528813736173783),(792,2069016245399113288403397306892294),(794,1026937826451808308),(795,8855477612803018793106),(797,131956831395905),(800,136904567234645),(820,968358042658816132),(825,62129320009773),(828,7584145491),(831,37480832969673354212917292),(832,1010196855121254340687550840876),(833,56631425908743),(834,13429788191944442880044),(840,77380144830927622167199917),(847,53332421533776),(850,1108007568553976006),(851,563017030409297997),(864,8449599697538193727694),(875,508962287391113247),(877,486445391383535689),(878,463918595274252313),(886,72846562295392469364818062),(907,1787969185918369801),(911,495452589698629695),(914,1121531563320606913),(929,436889300592959505),(934,68726725247036),(936,34088216158233),(937,103914653884478),(953,959370085461598260),(969,216055242866692),(970,218254266122244),(971,77378632022200064992854032),(972,213858904293420),(973,222652312633348),(974,3318039),(975,224851335888900),(978,3350793),(979,22542538678277),(980,3318029),(981,9335137992517052792977),(982,3318031),(984,1139527817539190980),(985,68725651152941),(986,3186967),(988,2048733843352354943841789523574788),(989,238713322789445657),(990,1153060608666992819),(991,3350807),(993,3318043),(994,3350811),(997,3318049),(998,3350817),(1001,3252517),(1002,10810246937490304999433),(1005,3252519),(1007,3350823),(1009,216057927548972),(1010,217707194990636),(1011,7584145439),(1012,222105241501740),(1013,224854020571180),(1016,3320765255824458498092),(1019,968380033428299924),(1020,50583642480708),(1021,3350845),(1022,9445872508950864896200),(1024,279804977576237984838662397983),(1025,3252549),(1026,30830486416546752706707495),(1027,3318085),(1030,2231320101671632306830276930420780),(1031,3318087),(1034,222657145061452),(1035,217709342736460),(1036,14942268070955837972498),(1037,14647120165776485146642),(1038,17593863946245),(1040,3318097),(1041,218259904036963),(1042,27204004159657834113449988),(1043,224307217989731),(1044,216060880781411),(1045,222108194734179),(1046,2535581003922877761965156278419502),(1047,37480242588286357860892692),(1048,3318109),(1050,76473450452709699157786676),(1051,1139540462862303419),(1053,7858875987482875699241),(1054,8523364150336397279385),(1055,8892371098750474723463),(1057,959377234770149510),(1058,309518863138878033458532548628),(1060,4990022472861050915551807011364884),(1063,138542827675701),(1066,18135842856281024290144260),(1068,68916188110876350577016884),(1073,1139543209829204127),(1079,7859258839083149664308),(1086,562979093835259945),(1087,1044961021926613044),(1111,9335137992516717682876),(1125,103366039478324),(1126,328791911534084101),(1128,3557023766),(1129,968387732828315801),(1130,8412616064269830922265),(1131,8191322751509248131204),(1132,1967616584337292349532083813761030),(1133,56630687899713),(1135,15053106167432971141196),(1137,8855473093258928382016),(1138,1787958190802116614),(1139,8412580050869330378793),(1141,9297843628468399939605),(1186,68724644716614),(1188,1024062),(1189,1024031),(1190,1463717709329129476),(1191,679998),(1192,110511187443849),(1193,382838957635182617),(1194,46733271146521),(1195,1153058404811571252),(1196,2324528466610125684742),(1197,47830903496724),(1198,67077793439806),(1199,216195324652363781),(1200,2140020493476518051844),(1202,7933032307332046069895),(1203,7382507542),(1204,253974),(1205,7584145449),(1207,1044961022799651021),(1208,4161183766),(1209,47833118318623),(1211,8389361724),(1212,8302021238599640678559),(1213,87421443301508),(1215,8855477612803018834121),(1216,959382182840803380),(1217,3099287203109908037636),(1218,47833453682713),(1219,454917993894682649),(1220,1153060609405583580),(1221,9297884160865784561694),(1222,1013397337601654920),(1223,106115691282591),(1224,869282149525799048),(1226,990909030103982132),(1227,14905261979071758606377),(1228,33854018585810625662386222),(1229,869283249036984350),(1230,5645379301272462032926),(1231,222105711403052),(1233,139100905013300),(1235,1040457422434017446),(1236,1040449725517078678),(1237,1024110),(1238,8389255183),(1239,56631627259945),(1240,9076811512392851906713),(1241,7382687766),(1243,8191322703676733710398),(1244,8389509182),(1245,1013394038529761332),(1246,999489),(1247,1024065),(1252,135802303709236),(1254,3557064724),(1255,3556843525),(1256,4362469408),(1258,72846082571946966780158088),(1260,7382482995),(1261,9445872508951536042172),(1262,3320765255823988736044),(1263,17181909207),(1264,117110606028852),(1265,9445602263833278414970),(1267,968384434159108228),(1269,120960709206164),(1270,454903698095767557),(1272,7584145470),(1273,1044947826982305928),(1276,13429734148748914237484),(1278,9297843613625530097688),(1279,119988027657779468155691029),(1280,7822144650911939199040),(1283,56631627382820),(1284,77380587354569826074599492),(1285,135800693096500),(1286,1013428126947205273),(1287,745534),(1290,9076870067984168173734),(1291,1139543211977195725),(1292,116556286443604),(1293,105016045396126),(1294,76473450461726245939486926),(1295,981901830849675412),(1296,633898146455049152787792527496),(1297,1044962120431878206),(1298,62127776063527),(1299,712735),(1300,122060220711091),(1301,118207768879236),(1302,689133764974657566),(1304,117107988676660),(1305,4362567712),(1306,4026966036),(1307,959350843269759108),(1308,117108257235078),(1309,5866753748655930482821),(1310,62126769381408),(1312,8389492796),(1313,121508719468666),(1314,67077793251375),(1315,68725651284021),(1316,4362485798),(1317,4362510374),(1320,70126147105815334437290036),(1321,9187478466036428349572),(1322,1085491218207727668),(1323,532518),(1324,35737349390367),(1325,53330676416543),(1329,37783101092859337825787910),(1330,139100905914420),(1331,56630687809575),(1332,68727060865116),(1333,26391030702085),(1334,562985691106353184),(1335,4026966052),(1336,1040449725718405270),(1337,9335097462319832735945),(1338,9335097462319832735908),(1339,60480052248614),(1340,4161183782),(1342,4612194978516494032937),(1343,486444291267928132),(1344,35737349513248),(1345,2056254),(1346,132506252427473),(1347,454892702644117542),(1348,77380144848943670346776751),(1349,8389492828),(1350,54431530385428),(1352,4612194980715181809705),(1353,8412616123095850721344),(1354,508960090381426720),(1355,360328107062009881),(1356,4169401049959085973529),(1357,5839044633),(1359,8781690632659889864870),(1360,4612235519709502054408),(1362,454914145604223049),(1363,130300517498972),(1364,8523364153085175996551),(1366,454910296508121096),(1367,16979533911),(1368,1153027618150424628),(1369,436871705521209361),(1370,9445746393866707402911),(1371,309518863323345474195628064788),(1372,9076816018191838306482),(1373,141304224686144),(1374,328801260268757017),(1375,959382182505422900),(1376,68723033874452),(1378,60480052273193),(1379,4612240023311276949550),(1380,328789163828887577),(1381,968391031027605556),(1382,8892371093253319286929),(1383,46732801245209),(1385,1153060604707446836),(1386,70126147164364328548991125),(1387,4538191810746502094868),(1390,67627213692996),(1391,141303956250688),(1392,8449478085501089120308),(1393,454910296977907782),(1395,563000536661000252),(1396,954875284611965093),(1399,382835108740366361),(1400,124807187562548),(1401,124805576818740),(1402,1139547611433148617),(1403,1139547611433074881),(1404,105559626096665),(1405,1139533859148005463),(1407,77380587620358628872519732),(1409,2550390809),(1411,40134322102279),(1412,7121298999746992791697),(1413,8117526743274465820724),(1414,463926289976598566),(1415,1139543212379906212),(1416,3557081110),(1417,563017027993190445),(1419,139103053717710),(1420,1139527817807642772),(1422,8560320698775009263749),(1423,131951999451199),(1424,47833453936662),(1426,328785314934104086),(1428,106115556671540),(1429,3726656680789191073833),(1432,1031445275242340485),(1434,68725987041312),(1436,131945757810729),(1438,4868332964281059952614886513688712),(1439,69520650935115272243953680),(1441,8191075032088595030158),(1442,4021822604766240997454),(1443,35737684983839),(1444,53332488495135),(1445,563017030140862524),(1446,139102583955577),(1447,869291495844192348),(1448,116556621946973),(1449,1108007568553975958),(1450,7933059301438864654366),(1453,138551351550127),(1455,8302025743298779676831),(1456,118211795779732),(1457,463924642991120452),(1461,56630687899670),(1465,72845455265533977341075592),(1466,8188207207),(1467,8302003220352303620249),(1468,9335065929424986906676),(1471,136904298913985),(1472,1040455223410835663),(1474,1108003719121903763),(1475,454910296507842580),(1476,36876406867773700704780332),(1478,1787975784867209222),(1480,8388993063),(1482,4095641104608263618604),(1483,56630687899686),(1484,968391031362986036),(1485,62129319755817),(1486,91819959591047),(1487,990910129816936500),(1488,60480052338695),(1489,360328106927661061),(1492,1153060609605869629),(1493,90169886015539),(1494,9445746393866908729503),(1495,9445818456958974943392),(1496,9187523500929902125108),(1497,968387732626989209),(1499,87971199107205),(1500,117107921231941),(1501,968361891083739188),(1502,720660062750679092),(1503,508946894630821896),(1505,50583239565331),(1507,1153027620096696465),(1509,56628405936159),(1510,8523364153084639174809),(1512,135802303840308),(1513,19344953156848290564997136),(1514,9445872513900143747260),(1516,463918595878494230),(1517,9076843046387410083975),(1518,15435964457),(1519,8264825944947502260245),(1523,74659729681894429093560372),(1525,563009333559468052),(1526,8892371100950437871782),(1527,9445746393866908999839),(1528,905311496703254580),(1529,563012081197359145),(1532,626466878298031200566765748248),(1533,292768063391260689),(1534,463910897015136281),(1536,1139540462862303355),(1537,1139531664621158509),(1538,9298172445675748294686),(1540,463910896545333273),(1541,9445746396066402181280),(1542,8892371098750474584199),(1543,15906611325),(1544,9445746381770133438623),(1546,1139534415078768788),(1548,1002760449472315026431040233493),(1551,9445872508951536099516),(1552,309521886228190318928784171028),(1553,77379554458557169173528735),(1554,1824004580007124998),(1555,74357793388417197140459718),(1556,9298185943824139460677),(1559,140754200363223),(1560,16712007895),(1561,5838905375),(1562,8560320698774203703348),(1563,35738154696735),(1564,7859033635463086801030),(1566,633901773564598933445542281278),(1568,14647106647829904506884),(1570,3210111798683562582020),(1571,62126769299473),(1572,3136275284443231625238),(1573,9445818456959444811983),(1575,454896551270432809),(1577,4612194980714644938793),(1578,33852284353152725176074256),(1579,47832111587335),(1580,15435374631),(1586,3136320334185749331972),(1587,508960089106317320),(1589,1139537709519003701),(1590,56628070391844),(1591,508960090381459488),(1592,684630166488514613),(1594,8855504620655411175476),(1595,382843355748802580),(1596,6510092319),(1597,1013423726283399303),(1599,218254736023556),(1600,2211010453760302005692851913162772),(1601,116558836432959),(1602,62129320009769),(1603,8191322753158515671172),(1604,7933059321779763331124),(1605,1837530776884428881),(1607,1294423),(1610,77380144655278989489987729),(1611,901211),(1612,1837530777756901457),(1613,118210855485512),(1616,1139543209829449888),(1618,1071983720276877513),(1619,37782916774043436552929324),(1621,292763115857379348),(1622,253977),(1623,4161134631),(1624,105563720491072),(1625,1108003719121936531),(1627,76171182117838041390915780),(1628,83572884037685),(1629,53332421550148),(1630,1013430326977044532),(1631,37480722248671019093557292),(1632,4169428084751191253033),(1634,124801348304932),(1635,62129319714838),(1637,68727060865084),(1638,507963),(1639,5838979091),(1640,4160954387),(1641,4169419077551936315397),(1642,53332421550112),(1643,302088200883787143912926838834),(1647,25692551701197325070286852),(1648,2361457992901419450412),(1649,508960089911697440),(1650,959382182840967301),(1652,53331682910233),(1653,968361341193601156),(1654,1040453574142976132),(1655,37480279495288053075394592),(1656,126451421323305),(1658,633900564860126739651584229428),(1659,901151),(1663,1004420928229703839),(1664,122609976574111),(1665,7674561691126296838279),(1667,1769943792292634630),(1669,68725651234869),(1670,8187682863),(1671,8412674674293281546372),(1672,1841994790200295428),(1673,3726625152843020312601),(1674,391842307391135762),(1675,401455),(1676,116009483796532),(1677,959354691828908166),(1679,382819713698390024),(1680,990910129817288852),(1681,123160269267102),(1682,454914145604149284),(1684,1040453574143393993),(1686,55531042119757),(1687,1040453574143418569),(1688,4132530087506586288132),(1690,33852284393686771224117264),(1691,968384431541919796),(1692,981902929958609095),(1694,9298167939327208341652),(1695,8560329699926614810760),(1696,56629546983465),(1699,9335137994716411928752),(1700,132505782591689),(1701,56631425687559),(1703,68725651284027),(1704,2089338270595290063989420543066116),(1706,59380540940324),(1707,8412674679794329354372),(1708,62128246087753),(1709,959370085729984564),(1710,18610672678221916912980718385530798089),(1711,138553499295951),(1712,9445872508951535780027),(1713,59380540940356),(1714,62129655259183),(1716,131957436063918),(1717,1139537163924217958),(1718,9076798001593969721415),(1720,1121531563320582337),(1721,8254922790),(1722,53331616145440),(1723,62128917127200),(1724,436895898267099168),(1725,6936430685860395556916),(1726,563012082606932016),(1727,14832083052),(1728,70126220933327874010955926),(1729,1108005919286091926),(1730,1085494519158644788),(1732,131947905490976),(1733,131954817900576),(1734,2068937015120757474300021983723524),(1735,252565763055637102942576877574),(1736,70126110207819738898301060),(1738,8892375589155761168519),(1739,594281344819589377503037358216),(1740,1044949476249747589),(1741,56627600547865),(1742,70126110207823587592184006),(1743,7382507551),(1744,62129319714847),(1745,716156463324733492),(1746,563005485335814217),(1747,68727060881470),(1749,8389533799),(1750,1040453574142902404),(1752,6912622639),(1753,56629211316271),(1754,499943544405434436),(1755,255033179362054345897000714244),(1756,56631426162767),(1757,463924644199129120),(1758,114912320364612),(1760,88255311515560969450618884),(1762,8302030245799030014100),(1763,4612194980716322848821),(1764,68724778934280),(1765,136905372795073),(1767,53331213099025),(1768,8560329705974398599375),(1773,563012083211083824),(1775,1787942797303676932),(1776,238718270792998917),(1778,1013430327111753876),(1779,1139534415078654100),(1780,9445872513900143747292),(1781,9445818456958840709280),(1782,29139205824517),(1783,59927746158624),(1785,9076838540037124833342),(1787,121508518412443),(1788,139104933036225),(1789,139104933036273),(1790,136905708314825),(1791,508960090381033489),(1792,609136020496080754009288392838),(1795,87421443252359),(1796,508963389319012425),(1798,454914145604149268),(1800,9335137994714801250492),(1801,87971199090823),(1802,68723839246377),(1803,1783487578738401321),(1804,8560320682279046381620),(1806,9335178527112722612397),(1807,37781182604447477131264004),(1808,7449518127),(1809,1085497268072390820),(1812,77682782190777489442808000),(1813,1108003720128938134),(1815,9335174030110769184968),(1817,139104932782273),(1818,8188207183),(1819,140754200436965),(1820,37480832969667857997201445),(1821,136905372770529),(1822,1108009218089869462),(1824,70126110207819738898407560),(1825,8892371100951109099721),(1826,120960709206212),(1827,69219231389185426411004063),(1830,508946894630887441),(1831,86867928686625),(1834,47834259308569),(1836,4362485782),(1838,120960574963845),(1839,436884899660742676),(1841,9445818456959444811977),(1842,76473450434700800018350225),(1843,9335178530960543686844),(1846,8781695141208057897161),(1847,1139547611097391305),(1853,1139533865389334624),(1855,574468863618817452035002777672),(1856,8855446084306689687696),(1857,1108003719927685270),(1860,3557023769),(1861,117112082899092),(1862,1031448024021835924),(1864,67076786634805),(1865,67077793439809),(1866,633898146196781231554717909152),(1867,1108007568553951367),(1869,999917328669024391),(1871,1121518367436087431),(1872,74357461301979076927676551),(1873,9335137996365948010660),(1874,9335174023513430990996),(1876,6912745513),(1878,7583981647),(1879,1139528917520589001),(1880,62128916733969),(1883,67626878033993),(1884,53332488216601),(1887,77378373619193386508279909),(1888,8449622213886123122823),(1890,1031445275242733716),(1893,1013428127551135879),(1896,4362567728),(1900,9445746397715199697049),(1902,4362510358),(1903,47833118318617),(1904,1135039063399170237),(1905,1108007568822427783),(1907,8560284658432313163912),(1908,1040449724912705683),(1910,76472970819349935096955080),(1913,307043285955912527111399260236),(1915,1031445275377049801),(1918,8892375602350102446216),(1921,130299711848496),(1923,1008928926910234782),(1926,108312164221061),(1927,549492486155345988),(1929,55528894308372),(1933,5838782486),(1938,405366852517617708),(1939,4612235519709502054470),(1941,1842018980395655174),(1942,563003285440069692),(1943,123709689569481),(1944,9445818456958974992544),(1945,117661972824128),(1950,563000534513369133),(1952,1085493418036633764),(1953,62129319895113),(1955,463918596079820825),(1956,229707773003489284),(1958,184665178586120209),(1963,1031442526463664276),(1965,9445746381771072995481),(1967,508929300431577105),(1968,9076798001593970114583),(1972,34638710341676),(1973,508967238280945737),(1976,9076843046387409870887),(1977,84023517582448072386084882),(1978,56630687899673),(1981,7416482938118726230048),(1982,62129319755838),(1983,116561118158912),(1985,9335137996365679403184),(1986,9445818456959444263057),(1987,1139534415213011092),(1988,1837521980522930254),(1989,6912720937),(1990,454892702778163205),(1991,67077793480751),(1994,391853302507315220),(1996,76473450461726246140805320),(1997,463918595274121235),(1998,2271751207637107473949635981131780),(1999,4094124070),(2000,98531217821736868141146180),(2003,53332488609865),(2004,1013398437112299536),(2007,47830433693704),(2009,53330676514841),(2010,508962289807368260),(2011,508962288800735305),(2012,139104932864213),(2013,88255274563517779733061636),(2015,5838782489),(2019,122060220457095),(2020,122060220211335),(2021,1040455223410417811),(2022,563003285909700633),(2023,1040455223679312073),(2024,1013431426824708302),(2025,1044962112981942297),(2026,19647000139804861551255560),(2027,123709689569425),(2028,8892344070555909496992),(2031,1139547611097530583),(2032,139104932995287),(2033,9482747966750479745108),(2034,30829305680793252013326340),(2036,9298059812248247607377),(2037,27203967239144242988359686),(2039,436884902143983641),(2040,30224768984008543076139012),(2041,508967237542551600),(2042,77380587593335931865243849),(2043,269901457077455982749745725444),(2044,436889297707253777),(2045,31131979916104222539661316),(2046,6912647215),(2047,77380587570810235804811452),(2049,1121518367771648213),(2051,116551789518869),(2052,53330676359185),(2053,968380033428299912),(2055,4612104899927212531765),(2056,7933050298088102748294),(2057,139104932995304),(2058,128108608659496),(2061,27203967239142594794635270),(2062,1753300),(2063,990909029500002437),(2065,47832916992025),(2067,9999654948),(2068,454892702644117512),(2071,9076870068535266394247),(2074,56629010014249),(2075,508963389251854384),(2080,136904567349449),(2082,56630687637529),(2083,56628070391816),(2084,109408991109221),(2086,486444291267928137),(2087,139104932864084),(2088,8892375591354986168456),(2091,309510702520629220342969499668),(2092,14647264289761727758386),(2093,12684795957),(2094,712723),(2095,4612100384781706362926),(2096,968391028141875336),(2098,35737349382169),(2099,11878801468),(2100,507942),(2101,1139534415213011140),(2103,1139534415213011077),(2104,252558206272996199300352745478),(2105,68726255534125),(2107,1842007985816510510),(2108,240188478282967622498522669102),(2109,56630687899710),(2110,33853723433387551353020441),(2112,30225285519868054475153412),(2113,68726725238869),(2115,328789163828871193),(2117,74357498236005664011919492),(2118,486445391383273513),(2119,4612194981816908029993),(2120,901185),(2121,56629211340841),(2123,37783027504065619404734508),(2124,47833655091207),(2125,508963389520404553),(2126,60480052453449),(2127,62128917282889),(2128,9335137994716479037604),(2129,34156176249234388490338350),(2130,1040455223410417817),(2132,2398355985746165424149),(2133,126457260597391),(2134,454910297112125460),(2135,255033179472752825838554259477),(2136,2140029502324100751364),(2138,68723436593188),(2139,8188125263),(2140,30226244885681618611650564),(2142,563005484866117705),(2143,56630956449865),(2144,454917444138770437),(2145,436891499951816712),(2147,10847144909993683369990),(2148,106115557081140),(2149,14942295080455551303696),(2151,8389042221),(2152,62127776325680),(2153,360328106927792153),(2154,283753167957860360),(2156,508942496182009897),(2157,68726724976693),(2159,5838651411),(2161,62129789599789),(2162,47830433603591),(2164,5839003679),(2165,97926681115942210632744964),(2166,1040453574143418518),(2167,1572989),(2170,1153045214564819104),(2172,4575080794195117850668),(2173,56630687899689),(2174,309514329703916443748513726508),(2176,959350843336884357),(2177,292768064666509353),(2178,414377899861377029),(2179,508950742452011053),(2180,77379554472072366102151327),(2181,70126110248358183530209478),(2183,1031448024424554697),(2187,2619671858843062804484),(2188,9335137994714801275044),(2189,123616465476733266517180420),(2190,441403896880578610),(2191,8389255239),(2192,68725315878991),(2193,35737685041172),(2195,136902150586440),(2196,8560302679977648242821),(2197,70126220946838673094656133),(2198,8188182593),(2199,3394583758416736583686),(2200,1040455223410417796),(2201,4575080794195117875246),(2202,122105234316143551899140102),(2204,224305472921662),(2205,117106310848599),(2206,328789163828887559),(2207,53881573187643),(2209,46732801286149),(2212,901179),(2213,9298280541413258748096),(2215,2662693),(2216,77380587552798586611278025),(2218,1085497268072390852),(2219,1842018978516606982),(2223,508966136890007593),(2224,88521356869648),(2228,106113677393950),(2229,106113677860894),(2230,3763586205429203845164),(2231,2028401911310838193864330094723078),(2232,1819489987679658030),(2235,79169199546393),(2237,88521357598736),(2238,88520953937936),(2240,562985691710447648),(2241,53199193144132843315757192),(2245,123705863905296),(2251,255033179362054345897000755204),(2254,68727664812109),(2256,309519165296523446122929709097),(2257,563003285440184340),(2259,553996086185402441),(2260,67077793103919),(2261,418877101442629640),(2262,62129319985199),(2263,1013432526336262303),(2264,40133852299271),(2267,1819522976518250549),(2268,9445746381770133381279),(2269,1157557610485874752),(2271,279807697290302658488111005712),(2273,9335137974922853712048),(2274,1648379043114606670),(2276,279805279438555332391464910852),(2278,1139536058171293783),(2280,139103322218702),(2281,508956241486774316),(2283,1044962114592628775),(2285,1112516666678870180),(2286,3800470672084522532871),(2287,126455716831366),(2288,11207589910),(2289,279807999890746490664421638197),(2290,8892371093253386739845),(2294,1040449725516685447),(2295,7416311780993062330500),(2300,131951999557744),(2301,499956189325746201),(2302,508960088569397265),(2304,722987208486467894123423760388),(2305,837764099362398351),(2306,56628405936153),(2307,62128917176352),(2308,563003285775695925),(2309,4575080794195117850661),(2310,4575080795294830805029),(2312,62128917061649),(2313,1031441426817859781),(2314,7584145473),(2317,436889300593090577),(2318,139101174472756),(2319,436866207963070484),(2320,436871705521192977),(2321,1153058410315161801),(2322,1085494517682479270),(2324,1787958191271911447),(2325,1139542655241158743),(2326,4575080794194580906006),(2327,74357793388417197140197542),(2328,252566971723193293893406105639),(2331,5192923329041194570895914067009712),(2332,1040449725516734599),(2333,1085498917339480236),(2338,126448199704617),(2341,19647295310230786880356356),(2343,16980295801),(2345,328785314934104084),(2346,382841706414252057),(2348,14905478154053499658272),(2349,29319587400945798593454105),(2351,574473397570423017886463475845),(2352,8523409191831168762060),(2353,139104932864215),(2354,139104932995273),(2357,15435571241),(2359,584377824689800799288105926788),(2361,328798508603834385),(2363,508967235126427693),(2365,86867928686640),(2372,217706725228588),(2373,8412152194057900466201),(2375,1842034374364053553),(2376,127558851682366),(2382,212951378829067663806287773714),(2383,8892375605649576943782),(2384,436889300794343433),(2385,1736791),(2386,141303956250748),(2387,10847365614963398082566),(2395,67103020796430335752716433),(2397,512564606734553706001419346056),(2398,9335083949870810767524),(2399,62127776047141),(2401,8560302672830822645896),(2404,4169419072054378020868),(2406,25995041360970173133340696),(2407,32989308690452),(2408,3763527633344072458260),(2411,127558851682329),(2412,5839003673),(2416,119860794851527),(2417,279247368904425476),(2418,76473450434700800018342033),(2419,1031444175731146949),(2421,562985691710398505),(2425,6107619350),(2427,3557154857),(2428,14631419981),(2437,55529364168745),(2439,139102919499972),(2440,77380144857966263838302384),(2441,56628405936150),(2444,463918593932075033),(2461,6912925769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c231fc12f11a1 0x244880464589de 0x19267008e2a8c8f 0x40542f9820b1639) (w 0x10bc0248e2a8c97 0x195627d87288ca3 0x37f45288705196d 0x2d8232bc3fd0ca6)) (q (w 0x290c195465b8812 0x27643a8432b8a92 0x1cc4ce465d875a 0x198e04e899c8cbf) (w 0x22ea332cf070a91 0x42ac0d9463f8c7e 0x2c5c4c446678aca 0x19ae2928e971d36))) (q (q (w 0x19ac2e284bf2621 0xaa2e2c68705ce 0xa0c10a402b8a4a 0xfec3279050842b) (w 0x19ae77486368507 0xd3233bc4091595 0x4fc925468d854a 0x48467a872a8d27)) (q (w 0x130439546998e4e 0x2ec2358c7710d37 0x81c19846b389b6 0x412471546bd823a) (w 0xa3410c46bf8e36 0x14402b825b01ae 0x242858d9505f2 0x35e292864880a3)))) (q (q (q (w 0x136024804d1c55 0x18d418784db0659 0x18d60398a38851b 0x1aca324c17f0306) (w 0x477c09346b389de 0xbb413046d184c2 0xf9438f89b885db 0x8248b746d9882e)) (q (w 0x12f41e08ccf1b66 0x8261cb83032206 0xb146ed82a5150d 0x7c00e89cc854b) (w 0x68608981a08dbf 0x273451a83690839 0x1b8e1b492ce883b 0x3a373c80307ed))) (q (q (w 0x1cc04882530b02 0x22ec1728a5884a7 0x1ba624485b485cb 0x26e21a1c0810685) (w 0x26aa37ac39f0d5e 0x2d8c71c470d972a 0x1b6e2f786db140e 0x98238cc3e91fe1)) (q (w 0x8b4025826f0406 0x86614582188e3f 0x48dc4ed8e111f31 0x1cc617386390d0e) (w 0x9ec116804d04ad 0x48c387830d001e 0x356c5e883310652 0x1202026c2f7243a))))) (q (q (q (q (w 0x1d7a13dc511045e 0x88c53b4481a43a 0x3a8c7c18ae88e77 0xd5c38585e70c1e) (w 0x140434389db1bd2 0x183e2dd8c4a86af 0x283454f82b70179 0x10cc3768f851d36)) (q (w 0x27c47740bd8b76 0x16844db873a856f 0x307c75145a1875a 0x1cee34382ac8ddb) (w 0x1cf628084db0c2d 0x5d239fc1e107b9 0x8b40504175871e 0x1c7e38f82588e9f))) (q (q (w 0x1d4649f8bcb1189 0x78476c8deb1d29 0x2ad42dc816a8ebb 0x16e48d7416b83b6) (w 0x96450d8f5a8b73 0x16e428882f70e7e 0x1dee0f0875d1bd6 0x1df6102868b1c45)) (q (w 0x96401382310141 0x17cc26d85c704c2 0x81430840a18a22 0x24400746958d2a) (w 0x1e6c92c478d80e6 0x1e4694784728f1f 0xf9c2a08b630689 0xc0c6d986030bde)))) (q (q (q (w 0x14d41c4434588b6 0x9d48834389820e 0x146428984528f43 0x273429e853b002a) (w 0x1e3a087c10f0dbe 0x17743e7478f99a2 0x32ac8cb45dd9f76 0x1f062b7911c8f5f)) (q (w 0x2b3c4aa83030bb9 0x19e0338bbe8bbb 0x319a3e8c68b24dd 0x21123ebc6df139e) (w 0xf1a3f0c3031e7a 0xe741c982ff0f22 0x338c903881524b2 0x48a40b642ff99aa))) (q (q (w 0x1fce7978b5e8f23 0xbb217fc1c105fd 0xfb47da42ed8406 0xf7c38984e48fff) (w 0x19b4272c6170c22 0x2b9c1ef818c9027 0x49c02b86d0831b 0xbd404d826080af)) (q (w 0x204e1b18812903f 0x273437183712101 0x28844ea4839946a 0x21161b3809d03c2) (w 0xf0c25e827503cd 0x7041cc8a5b0536 0x10040ca41e7968e 0x8c421685290b46)))))) (q (q (q (q (q (w 0x137c8e4429b934e 0x1b7c21a48478fae 0x4345f5853d0cde 0x248c44383030b22) (w 0x1f64953884890af 0x3edc63287930996 0x24e429d8f8d0a36 0x212648683031852)) (q (w 0x21242fb810f0bb9 0x23ac4a1890d2362 0x3b8419848499126 0x18443098ad50932) (w 0x216e2f9901509b6 0x2b54137830d0659 0x17cc6c284db04f6 0xc3419448618a22))) (q (q (w 0x126463a833090d7 0x136c308861315aa 0x16243ac5f3202a 0x10e4118808102ae) (w 0x55e20c805e80b3 0x225e3ed80050f29 0xf0a44cc4991dc1 0x15c2458c3c5132e)) (q (w 0x22c41c9839d06f2 0x33546bc8d75102a 0xbfe17f81c11212 0x23f444981b91189) (w 0xda43998b4a86f3 0x312409889608727 0x4c470f439d9592 0x440a2b8cc491592)))) (q (q (q (w 0xe6410e89710d26 0x50e1818143168e 0x31242b88c7f1c2d 0x17cc31e8a728733) (w 0x1a4e03282448ae3 0x2432399caf115a9 0x2ae245cc93f17fa 0x15348eb48c3861a)) (q (w 0xea45648a970da6 0xea639082d309c6 0x44122a6c1511475 0x146c38046d394d6) (w 0x164c63748c78616 0x233e1ef883c9193 0x107c0b187cf0401 0x147c66b48dd8f4e))) (q (q (w 0x8747a48487158e 0x1b545358983099e 0x2b248698bf31afa 0x137c7ca80752132) (w 0x91a243c13d25e6 0x27e43a644cf92be 0x1f823a6c5911e5a 0xdc003810d00ea)) (q (w 0xc0c43e8bc32286 0x21f44b08b11048e 0x450c18183931786 0xc0c43e40078b22) (w 0x1d2c1408746806f 0xe4e005888a8503 0x21043a683bf0b9d 0xb0c2c88d4f0f32))))) (q (q (q (q (w 0x23d2161c5910f66 0x377c3f243938726 0xe441b6812c8e8f 0x11c6444391872e) (w 0x11e5cf81210eb2 0x126451a83631ccd 0x16b474585470202 0x36cc3d78e5e872f)) (q (w 0x35723a6c1c70606 0xd943a647af80e2 0x1d360e38ded146a 0x254287820b04c1) (w 0x29e425e88468f67 0x6e445d487d99a2 0x23a663f8b1091c3 0x494a1c8c39125d5))) (q (q (w 0x22c2475c0751faa 0xb24098879b133e 0x71c4758b2504ce 0x30e2458c3031bc2) (w 0x6d40df809720c2 0x14940908e8a837f 0x124463885489217 0x29c42338461012a)) (q (w 0x11861fc8525085a 0x174c264844919bd 0x267c68b83c49243 0x47723f8c8150fe2) (w 0x1be437e84cd0836 0x3cac29a82730636 0x1fc41b58cab078e 0x205442884730b9e)))) (q (q (q (w 0x35e466a85d30992 0x27349058a348df3 0x1e5407092008dfb 0x21460e988628fe3) (w 0x36c65082f307b9 0x25c17c81dd0ef2 0x21e442e889b115a 0x131c27084c9087a)) (q (w 0x1b142e985cf0df2 0x35e449042f39b16 0x401c0b9806b00c6 0x1ae44e889f05e6) (w 0xd8c1df8f030ec9 0x38848388a3485e7 0x1043b7845b068a 0x39649668a4b0736))) (q (q (w 0xdd21a2c5330606 0xe2451a89cd04f2 0x38843b743898ff6 0x10f637e83bf8756) (w 0x12f409f86310df9 0x25a471086ad20d2 0x18c62568cf7075a 0x1bf450784bd1fd5)) (q (w 0x1e4a0cfc19f075a 0x116c3db853d0dbe 0x2f0c18184bd1ee6 0xfa41f385dc8df3) (w 0x1644916816508a6 0x255418181c70b96 0x383438c45dd959e 0x10f238ccbc30a7a))))))) (q (q (q (q (q (q (w 0xd3221ec591095a 0x39c42347658c46 0x1cdc1b2835112ba 0x396452580410736) (w 0x17ec7d040418606 0x1c0418f880f104e 0x3ac07087dd0fbe 0x452435188470456)) (q (w 0x39e51283030e6e 0x45241d286a310f9 0x1da456b876e81d7 0x71c1a2889c8e6f) (w 0x70603585510382 0x18c402d85ab1129 0x40429a8f8908a6 0x226c256843d0712))) (q (q (w 0x22742e58b5110f2 0x22b21a2c06b0382 0x22545a788a910a2 0x134c454819f05ee) (w 0x173444e84df0992 0x226c0da84ad077e 0x21e403581c1068a 0x46c413c87188383)) (q (w 0x2554577889d0bba 0x1ac18181c1200e 0x126c30b406b913e 0x706345820504ba) (w 0x3daa102c20d21f1 0x1f34239420d9806 0x44e42e5845084bb 0x8f411d9077078a)))) (q (q (q (w 0xe6c52592cd2206 0x163c2a882ff25ee 0x13246da423ba4b6 0xe9c37e819f0a6a) (w 0xbfe2c7859119ee 0x7b43cf82210d25 0x163c2c48f251f12 0x1945c687c8868b)) (q (w 0x13246ba84530396 0x116c29a921b068a 0xbfc21e810d020e 0x67a032d2f72286) (w 0x3e9c1d385cd09a6 0x67e27085cc820f 0xe6c88184bd2495 0x2c3c45241cba5ee))) (q (q (w 0x40d42b081eb114e 0x8ec0a1839b259a 0x16248a1855124b6 0x154422a8b5100ca) (w 0x427c454406580d6 0x256469a913c8477 0x229c537822303da 0x1de464a873106c6)) (q (w 0xe941c7889b25ee 0x34d400342ff90ba 0x67c17f88ad219e 0x427c59588a5074a) (w 0x72c083823b112a 0x1e97b91431786 0x1c25e845b225d 0x72c7d392f7020e))))) (q (q (q (q (w 0x154403291431786 0x3fca003c89d00d6 0xc7a032c6ab058a 0x1dba083c31d241a) (w 0x67e13b83c323c6 0x67a11dc1510305 0x71c086858f0b12 0x25bc23d419f8736)) (q (w 0x1bcc375870b0d72 0xd1638d838085ff 0x60a1c4cd9f1129 0x48441c4815122f6) (w 0x13ec35180a30f1a 0xb4453871b0e52 0x21e21c4c3451152 0xd144548389033e))) (q (q (w 0x1afa0cfc8ab113e 0x464452800f02a6 0x46601688a70c8a 0x3ce23d85f501e5) (w 0x35c7418eaf1dee 0x14946388cb9024a 0xe2408c88a88713 0x14944f58e5d068a)) (q (w 0x22ac016871b033e 0x405430841198b0e 0xee42e4914a833f 0x30c208cc1191156) (w 0x46445583458982 0xe262e18e468233 0x17cc31c868708b1 0x116631488aa887b)))) (q (q (q (w 0x46622c90930231 0x30c2270c64d1fbd 0xfe407945618c9a 0x49406b8e831dee) (w 0x27ac72e8cb918e2 0x1c6c01685251c8a 0x4912092c89f01e7 0xcd445643f9805a)) (q (w 0x228c1fc85d924c6 0x2d7a08cc119005a 0x183c23d43f98a0e 0x16ae3bb8a170322) (w 0x189208cc1191155 0x161c07941df83be 0x17663bf869a81e7 0xbfa2eec4551145))) (q (q (w 0x460a17fcde90d0e 0x38cc44d42e185c2 0x488a307c1190beb 0x27f444246258e36) (w 0x183c07985dc8c63 0x177627d872a81e7 0xbfa079c0f31155 0x192c00742ff8e72)) (q (w 0x183e292871d1d42 0x1b02345c71d1d41 0x2e8a349c5b70b76 0x27c29743e987d2) (w 0x46444d80f31156 0x161c09288aa8a5f 0x449c220887911aa 0x14bc31686c50bb2)))))) (q (q (q (q (q (w 0x46444d80f31156 0xac3058a3681e7 0x14be3c18f30824b 0x22ac04281191135) (w 0x21444d40f381e6 0x9bc0588b3c8233 0x3c4c7818f2576 0x40542f9864b0d2a)) (q (w 0x289415540b185ea 0x2032151c3ab0546 0xda427442aba35a 0x3b7409c878e89d3) (w 0x360c23d45d98736 0x1b0602284508d7f 0x1ecc30b82110d39 0x1a4c2d542118a1e))) (q (q (w 0x56488546178b52 0x1cc6216912a82b3 0x5444c886350fed 0x1da608f865a8c6b) (w 0x143c1fd8ee722a1 0x1e3e26388ce87f7 0x85205ec6b50179 0x193c1418f410126)) (q (w 0xa0e1699036842b 0xb4e27884270c09 0x11d41d884f11b39 0x45248df43b18c86) (w 0x334492a8db6884f 0xa7c12344758606 0x1cbc05b44f1843e 0x2de292889b06da)))) (q (q (q (w 0x41bc2d4869314a5 0x16ec7e886928c0b 0x3c0a98e828f3f 0x7548848a0c8fbb) (w 0x1fee52388ac8fbf 0x17d4406c27f1159 0x211e3c085dc8beb 0x1162428cd011179)) (q (w 0x22a445585f5242a 0x233e5e588948beb 0x195246ac96b1119 0x35c444d49218e36) (w 0xd142fa49258e36 0x1284130492f9156 0x1b1483e44a184b2 0x24bc2fa88a510f2))) (q (q (w 0x17d4455864d0c52 0x127624e88a4925f 0x17d4497877f185d 0x17d2497c89b1156) (w 0x1fea4a3c8ab1fc2 0x24be497894701e6 0x251e36291271135 0x24fa4afce6f1159)) (q (w 0x37ec3fd49619c2a 0x17d449781190e36 0x2e22079c0f31156 0x17d6397858b0b26) (w 0x19b40cfc5f3033d 0xc1e1838db68ff7 0x29ba02ec1c500b9 0x2d143a4492f83f2))))) (q (q (q (q (w 0x26aa3a4c72f12ee 0x30c5e949639332 0x17f436786d50d56 0x1e8487c40c383f2) (w 0x10ee32f843a92db 0x100410592c30421 0x123c3e8420b8a1e 0x123e3c188448423)) (q (w 0x184432fc2eb0d39 0xb42a147d184c2 0x3cc2a188a0908b 0x60a4b7c8ab005a) (w 0x21447e4975a2fa 0x4114453497d9126 0x5140b64989805a 0x25d24c8c13d1312))) (q (q (w 0x25cc76e9211025e 0x2284042889b013a 0x424c455887901e6 0x21444d802d114e) (w 0x26444b9c8ab10f2 0x3cc450896f1156 0x478412f49759152 0x262427d809b05ea)) (q (w 0x21443c8303027a 0x21443c81c510ba 0x97c57c897284bf 0x3cc45088a912ea) (w 0x97e451896f1156 0x25be47c8085111d 0x40721eac3d52445 0x45a475f41938326)))) (q (q (q (w 0x1cac2778c33114a 0x1e0401688a70b92 0x22741ea88a492e7 0x229c4b986dd211e) (w 0x21443c8781005a 0x3d1c44e43d5915a 0x21e401688a7108e 0x1b744534781810a)) (q (w 0x227c98c8780908f 0x21443c819307aa 0xb445380f31142 0x3dc45641939156) (w 0x175a07bc25f1156 0x22ac0c9889b005a 0x3de454825f01ee 0x22a40168f43114d))) (q (q (w 0x4c3c041847a8327 0x97e67785ce8107 0x25604a8089001d 0x216441808511d9) (w 0x22821eac59321f9 0x1dfc47e478181e6 0x47ec78d49738ee2 0x1a6c07b49759366)) (q (w 0x2dcc11b469b9156 0x2b7c34d423784b6 0x1e024c4c0f71156 0x264e4c489919dbe) (w 0x265e6f4870b1d45 0x1a6a17fc2ff1bd1 0x1a6e45580f7254a 0x22ac01688470f01)))))))) (q (q (q (q (q (q (q (w 0x4c6447b48479326 0x22ac0168847224e 0x264c3c080f70d8a 0x236c45047819322) (w 0x211e22c898901e6 0x22aa46dc78110f1 0x116208cc8db0232 0x46608c88471d52)) (q (w 0x3da423cd0f001d 0x222a46dc8ab128e 0x236a4a3c883005e 0x1a6e08c869b137e) (w 0x1e0444192651125 0x4c2a46dc8ab01ee 0x1c8c84687031752 0x25cc4be85b30cb2))) (q (q (w 0x1b1489380850bc2 0x1c8e3c088ab01ee 0x1c8c22c8ea90d35 0x116608c869b11b6) (w 0xb444690931101 0x16ca391c7811156 0x1c8c3c085e1135e 0x22ac07b86c5224e)) (q (w 0x22ac016896081ef 0x11643a080f72126 0x228403c869b0232 0x55405840f381e6) (w 0x1a2c8b0885d00b6 0xe243a18c670c1e 0x17cc44a861307be 0x226c4538cad202a)))) (q (q (q (w 0x2c629284411152 0x250c63381671529 0x15241ef85870162 0x228c080852516c2) (w 0x374458c40f7914a 0x222c44990150be6 0x228429280f7111a 0xc740808a6f03d6)) (q (w 0x1fec52040f78606 0x29bc0f588a70233 0x1a6e1d5908088b3 0x24a4075887d219e) (w 0x4644454723926a 0x116407b4119911a 0x6c07b81190e46 0xc0c537831d03d6))) (q (q (w 0xc74537801b01e2 0x1b0419f40f78606 0x1f9463f87170f2a 0x3ac26f887d0756) (w 0x6c45481198606 0xc0c18e810314de 0x17f440d852688b3 0x1cbc2c9858b05ba)) (q (w 0x29bc18189771482 0x29bc0fc845885bb 0x3de43c88a301ee 0x21f43eb80eb0d35) (w 0x75c90181b288b3 0x183c4398155031e 0xf7c1c4898f0e86 0x40542f986130d2a))))) (q (q (q (q (w 0x24ec49188f91182 0x9e40f58cad08b2 0x4620c7c303063e 0x40c08484df0f42) (w 0x63c0d9c8a90233 0x1e8422c831e831f 0x250c293c4df0232 0x4b420c7c303031e)) (q (w 0x3c3c26c4145828a 0x208c42986df0e02 0x1f943f5883908b2 0xc7c39782af219e) (w 0x11487544598606 0x31fc38b833f0d37 0x40c3f288030f2a 0xda415784590212))) (q (q (w 0x5140c790cf0e5e 0x24d20c7c5310606 0x228c181818f0a4e 0x9941158f9e831f) (w 0x1fd43c983750fb2 0x9e4916841f0262 0xdd61a688e884cb 0x1cbc1b482af09d2)) (q (w 0xc7c7c6827904ca 0x6cc18fc3032362 0xdd43f2418f831e 0x63e0c788a28367) (w 0xa8e1818e210545 0x164c2c58e351029 0x1cbc1b48a690fd2 0x3dc0c7887886eb)))) (q (q (q (w 0x243c00d80f081ef 0xc0c4aa8a6f063a 0x215c151810681e3 0x243c26f887d0232) (w 0x1ac18181451246 0x110403580f10882 0x14648e940f181ee 0x1b7c1f4853b09aa)) (q (w 0x2bbc18f827908ee 0x24b44888bdf12aa 0x3c607b830301e2 0x221403c8007110d) (w 0x110407b80f11112 0x3de25e834c81e3 0xe6c52589d11a2e 0x28cc1b58365038e))) (q (q (w 0x42a418e4119838e 0xd941df834c831f 0x292c25e8623031e 0x464496839b1cb2) (w 0x12f43b241198606 0xe6c0208a4b0546 0x464447888909be 0x438c6db404181e2)) (q (w 0x36c426f80eb0d46 0xc740818a6f0036 0x25b2078c8a90606 0x36c46d584df01d6) (w 0x3ae07888a90606 0x2c1c3cd91711f65 0x36cc0e381090206 0x3ae18180eb0e9a)))))) (q (q (q (q (q (w 0x40c6db827d09cd 0xc0c537831d0036 0xc0c6d886fc81e3 0x23946d586a32292) (w 0x2e841818db10fca 0x49da08cc6a32292 0x3ac451441f84ea 0x148a020c8790082)) (q (w 0x1f3c2f887010d3e 0x18c22840eb83fe 0x263c25944598836 0xdf65e3837d070a) (w 0x1bf40808d21200d 0xf7c84f84ad0b0e 0x2284032807518ce 0x10445680f3155e))) (q (q (w 0x4b6256812c870b 0xda427483990dcd 0x1cbc55081a9025a 0x319c3eb8d77070a) (w 0x6a6020806500ea 0x47121c2c007113d 0x173c2e9859d0992 0x434232883310a6)) (q (w 0x1d49298b072186 0x12ce00389168733 0x23aa0d4c1a91151 0x1040d481c71672) (w 0x1a6c12240419146 0x1fa418c88070f36 0x46a20d4cd0b0e96 0x21e2264c2c521aa)))) (q (q (q (w 0x35ac49f40418082 0x14665a688ac89cf 0x104e20984cb152d 0x14741af8f271e49) (w 0x182472a85591c12 0x148e20b813d2046 0x4bc0b68d8d1621 0x1c7446285bd16a6)) (q (w 0x3449f8e890546 0x3f420b6cb071bda 0x78c4628b5f12f2 0x24fc43b8e891702) (w 0x131c2718525001a 0x17620b6c16d09c7 0x5b444d85279bda 0x59c06189cc82db))) (q (q (w 0x112c19e8451074a 0x1a9449c812f0822 0x3f2c2de860f16a6 0x24fc744871d118a) (w 0x138c44d8303001a 0x14cc1a640c39136 0x2924891843f02cf 0x22b47c381012362)) (q (w 0x5b402080c30606 0xc7c4aa40c38082 0xadc0b6c10d08ee 0x138c0b6891a89c7) (w 0x149c06180411bda 0xadc08784e282db 0x1c74602884889c7 0x138c49f891b1d12))))) (q (q (q (q (w 0x1ee2271c0410882 0x261c3ff8a250996 0xdac0d9843514f2 0x255408791b10776) (w 0x227c92a810d0606 0x2284061816d09c6 0x104006889a8187 0x43e04f88f0801b)) (q (w 0x38aa006c041001a 0x5bc55e812f0822 0x3e1c835810107be 0x49541ce416d80ea) (w 0x421c0f981ed113e 0x1c740b641ed85a2 0x3b7409881ca82db 0x7b40b688a08397))) (q (q (w 0x104061800d114e 0x298c0d9400d915a 0xd7c5838ded055e 0x19c0e740c38e5e) (w 0x1fa40d987cb0dbe 0xabc86786e32362 0x17c86540678e5e 0xcf47f28445008a)) (q (w 0x42408181611622 0xc0c39782af00ce 0x46c41b881b280bf 0x3a2402f4067946a) (w 0x30c006405f937e 0x3402085c900be 0x169c93088a68187 0x401c2928de513d6)))) (q (q (q (w 0x1d1a0f6d2530202 0x8844ac43718dc6 0x584588833d050e 0xc0c6f083710206) (w 0x1cbc264835f050f 0x30c02081ed00ea 0xc5c3e0400d801a 0x43ac0228597048a)) (q (w 0x200c41187951062 0x40c03a87e50fd2 0x1d4550835f0352 0x3445040c38206) (w 0x46690a8118801b 0x464131841f01e1 0xeac4f841198d46 0x246a006c00d0232))) (q (q (w 0x42041904119856e 0x43c49341ed92a6 0x3cc1db800c821f 0x4b42131c00d1eea) (w 0x3413185231f2a 0x97612e81ce862f 0x113a02fc05f04d9 0x2a841f788171882)) (q (w 0x20ac3e0426d80f2 0x9b40618c19060a 0x40c08480790352 0x2a84264835f1ab2) (w 0x4b22061c72f00ea 0x42402f80c301ca 0x98c02085c90206 0x9b2020c00d062e))))))) (q (q (q (q (q (q (w 0x426c85f894503ee 0x105c03c872f1ab2 0x30e4a690ea80bf 0x40c131805f0081) (w 0x3600683170212 0x42b2020c1630185 0x34454405f8dee 0x30e345800e801b)) (q (w 0x26e2072d2f7050d 0x2b045ca89dd0c4e 0x105c15f90bf128a 0x3cf438641638dc6) (w 0x446c2c186ff1a16 0x25140b184730212 0x3e6c20b82bf217e 0x3600688788353))) (q (q (w 0x1c048638553089d 0x208c00086df002a 0x1f6c4e683031072 0x59a0fbca3509d2) (w 0xe6c31184bd077e 0x6ba0b3c3031492 0xdc4e686e30226 0x4bcc66b4113a5ee)) (q (w 0x19d468a851f0282 0x1cbc1818a4114de 0x68618c81a08283 0x44c0d08c530281) (w 0x373c45141139ab2 0x22543bc837c8283 0x50442e88ad0343 0x228a0a0c00d1d12)))) (q (q (q (w 0x5040d7c89b0692 0x2444035890e8283 0x1c40e2817284c7 0x22840b588c480e3) (w 0x22b2136c78301c6 0x63a143c00d115e 0xa1c1cd8edd06c6 0x3a24181826d1136)) (q (w 0xa1e00681411142 0x96c6c0805b09f9 0x704097821b1272 0xe3c4c7833d14f2) (w 0x16f41b181eb07b2 0x23144c58955159e 0x1e0c17b80e30232 0xc0c2e484410772))) (q (q (w 0x261c50441c18a22 0x46454988f50a7a 0xbe41c1885e860b 0x9648e8847b0bce) (w 0x2924939821b253e 0x1ddc1788b0f060a 0x70428883030882 0x7ac51a83631d12)) (q (w 0xbe412c4305939a 0x10a452488770436 0x7ac182891b11fa 0x7042888303139a) (w 0xa1c45381b71d12 0x5060a0800d1142 0x7063bb8f9906ad 0x502143c51901e5))))) (q (q (q (q (w 0x24520a0c0f3076e 0x10445f64305800e 0xf7c1228abd0436 0x1a1c587915503d6) (w 0x218c44a431780ea 0x5841a3913286af 0x23d4789930b2052 0xe6445881b506ae)) (q (w 0x3a2497b80750d8a 0xc5c0a0800d1146 0x22844538141001a 0x5b418b849c86af) (w 0x3445383571142 0x34c20a0c8ad0282 0xedc0a04357919a 0x324266414181e6))) (q (q (w 0x172c075437d8e5e 0x29bc4bb81090206 0x433c181872f146a 0x206c23884d881d7) (w 0xc08180668733 0x13a441187010732 0x212c1be80eb06d2 0xabc86783030c42)) (q (w 0x341c3c840eb8e5e 0xdf4583884b109a 0x58418f82dc86fb 0x12a426642dd8262) (w 0x14c4075431f88a2 0x114429831e81d7 0xe941a687eb00c6 0xdf416e89711622)))) (q (q (q (w 0x26fc867853101d6 0x1c62031c72f055e 0x43456785912362 0x433c220806304c6) (w 0x19e4f6806680c7 0x1b140a080631145 0xaa44cc4063801a 0x26ac4a4858b0952)) (q (w 0x1cbc75c8ce9233a 0x158c072837c81d7 0x50400686c500ea 0x91a031c8a300c6) (w 0x3963978d0d1722 0x226c3c191691e61 0x12a421242a98b92 0x11dc8d883e9002e))) (q (q (w 0x202c0a0889f036e 0x1cbc15790cf0c42 0x6dc03340178282 0x1cbc1578017095a) (w 0x26fc74482a90282 0x2284006814100c6 0x37840db8370802f 0x3942b182a90606)) (q (w 0x50400688a11d12 0xe4400b807500c6 0xd5a00bc141002e 0x5c00686c5027a) (w 0x6ec9508170802f 0x1b0a031c137130a 0x1bcc25b8b1705fe 0x19e28086870dd6)))))) (q (q (q (q (q (w 0x173a072c4ad0df9 0x39423284730f82 0x1a0c6d88dbb07c6 0x44fa09bc3030bde) (w 0x5066688a0f104a 0x1bf4083831d13da 0xd8c49742dd8606 0xe3c1d283d91b6e)) (q (w 0x424081816112e2 0x1a0c09b81b505ba 0x1de403388a50bde 0xc0c6d88619115a) (w 0x1ac44d82f70a62 0x228400b800d0882 0x140437640679146 0x25541b183dc826f))) (q (q (w 0x38c136898b1236 0xbdc8dd85c91d12 0x16aa033c067001a 0x19c44d426d8b52) (w 0xb7618190ae80cf 0x369438085210e19 0x23347fd88390bde 0x36c4867872f05ba)) (q (w 0x16d454542ff8606 0x3e3422984d30b96 0xbfc63f81650dbe 0x36c43f282dd0f22) (w 0xc7e25690cf0606 0x2a2c4d5861b0f81 0x105426b88150b6a 0x1b7c7c6844f08a6)))) (q (q (q (w 0x1e4463f8165039e 0x1fa43f282ff0f96 0x433c1818db10dc6 0x1ab42b942ff9d12) (w 0x342c8a483510912 0x43416e836921b6 0x36c4867831f05fe 0x1b1400b80670606)) (q (w 0x187c39b4067801a 0x1e4438b86df089e 0x9e41b287e51b6e 0x273451a8a4b19a2) (w 0xbfe1818db10736 0x4b9218fc3ab0edd 0x45dc14b88ad0b7a 0x5c17f8066869b))) (q (q (w 0x106c25d90ea85ff 0x1f94403879b0e2e 0x12f4925818e86af 0xc0c6d8839b1cb2) (w 0x43aa1b4c1030212 0x3544403879b0836 0xeac1ca899f0f5e 0x1fa21bec3c3078e)) (q (w 0xa7c540435786ae 0xbfa14fc36506ae 0x19e00b806706d2 0xbfe1818db3232d) (w 0x41ec37f82a1020d 0x105c0b18555172e 0xd5e57d89308543 0xd5e1ab913b0231))))) (q (q (q (q (w 0x42745b586ad11b1 0xe4685f8f9b0626 0xe440d4835701e5 0x2ca0d4c0790542) (w 0xdf2059c0f302c6 0x1045ec4163853e 0x9cc18d8d550dfe 0x58c1b58def078e)) (q (w 0x105c03c81091f36 0x1040b08b6a8083 0x19c36281a90166 0x5a006c017001a) (w 0x3643c800d240a 0x5e51a82791399 0x1bc458884b51ec1 0x4a7c35a84330436))) (q (q (w 0x111c76840418e3a 0x51c44b406786d6 0x1b8c0fb81fb0fca 0x2ce39782af139a) (w 0x12a436f80130899 0x13343f280ed223e 0x1cbc15784ad086e 0x42d4148833c8027)) (q (w 0x1a02076c303074a 0x2a0c1cb41478d5a 0x14941cd86171dda 0xc0c75b80ba82c7) (w 0x6a62bc8a1c8177 0x43e4537861d1469 0xefc25687e50fa6 0x41c25e82648523)))) (q (q (q (w 0xc0c4e68a351f1a 0x93e1278a78853f 0xa868518c8b0da9 0xd5e34f81150da9) (w 0x172c2ff86fb0ae9 0x11bc1f983570d8e 0x1d9c75882d70542 0x1fbc3f588090d52)) (q (w 0x32648df42a18fc6 0xe40b882a100ba 0x31fc53781891622 0x1f940d990f90f86) (w 0x93c1d287eb0fd2 0xa7c08681090206 0x3414883031d12 0x3042fd848c80bb))) (q (q (w 0x206426e86d50e02 0x3063f489dd2146 0xa8636386c90195 0x2941f986fb0bfe) (w 0x1d9c060846f0aea 0x1ea43f588090d52 0x428c11940a58fd2 0x12c2060cc9713ba)) (q (w 0x29402280c109a2 0xfc01c8171039e 0x29bc2cc81891622 0x20cc3e187cb18fe) (w 0x1fa43f281b321f2 0x40c12783a50fd6 0x3a2414f810d0212 0x45418d403f8606))))))))) (q (q (q (q (q (q (q (q (w 0x3401f8290808b 0x43c48e403f80ba 0x29608c891080bb 0xfe01f86ab063d) (w 0x3061cd80f71495 0x3f3c07bcf2f1a7d 0x9dc060410f8a52 0x40c1cd824e822b)) (q (w 0xfc21f81150212 0x139c0278914807f 0x7ec4524115920e 0x2c3c072822504ca) (w 0xc0c4e68a3503d6 0x23c40d0805481cb 0x22749128b1713d6 0x2c4410d803902e2))) (q (q (w 0xe943f281b318fe 0x4040798e89049e 0x229c07281030212 0xefc006803f1152) (w 0x1540db80e480ab 0x22b401f88a71152 0x24ac0f288be80ab 0x228a072c90711ee)) (q (w 0x38c49441038552 0x4e4132854111ea 0x2554567843d245a 0x3941818103014a) (w 0x141c5f740e39d12 0x24c447e88c52376 0x17474480e3121a 0xfc00688a900aa)))) (q (q (q (w 0xd941df80c0807f 0xc0c1cd8edd031e 0x163c8e9403f807e 0x1b7c65d853b0a7a) (w 0x214202ac10d08ee 0x3a24588821b134e 0x1704230847a81c7 0x288a072cd2f0b86)) (q (w 0x40e1cd8a4b0436 0xfe07983b7007d 0x2252084c00d1139 0x3a240db852901ca) (w 0x42401f88a7002e 0x139c63588a0807f 0x22b4079803f0273 0xc0c6f081ca807f))) (q (q (w 0x12b487c8c4e8313 0x34bc757812f01c6 0x38e97b830314e2 0xc0c97b815d0639) (w 0xfc45380e3036e 0xfe01f81890212 0x27ac58b85c31129 0x3a2444e81b71a5e)) (q (w 0x229c00680170202 0x170c95b4017807e 0x38e27f84ae807f 0x3cc09c80171159) (w 0x107c1024017915a 0x36c4351914901e2 0x41c0a040f18606 0x4261818a350dfa))))) (q (q (q (q (w 0x7ec08484ad05b9 0x17bc341860103f2 0x14c445283031b62 0x227407888a9005e) (w 0x3332078c00d002e 0x36c40db86fd020e 0x2abc07880170606 0xd9417f40f181e6)) (q (w 0xe6c76e80670786 0x5c07881c71bda 0x23b404f890281e3 0x482a06cc0d90213) (w 0x25545678db1095a 0x36606c80a50606 0x17403c80210231 0x17607980d91cf6))) (q (q (w 0x1abc10f83ab14ed 0x1234236847281b3 0x37b209cc6ad09da 0x1a8c33f81390386) (w 0x3e3400c85992122 0x1e6c41088310dbe 0x12f413b917120ee 0x273451a8db119a2)) (q (w 0xc0c1cd806706d2 0x3400b80f100ba 0x1abc1cf876e8273 0x7c4a7853a8283) (w 0xe6c0338acf08ea 0x17409c810d0282 0x5e00b800d01e2 0x22b202ec04f113d)))) (q (q (q (w 0x14a40724017802e 0x3c645388a101cb 0x1a7c4d586c71515 0xc380881b0b16) (w 0xdd43e981ff1046 0x27341818ac109d2 0x4e639782af146a 0xdc463f80391621)) (q (w 0x28d427486e30366 0x3e341cc90588073 0x4e442580390006 0x2b0437184e90fc6) (w 0x1cbc1578a350606 0x4e41ba80548273 0x1cbc1578a351582 0x345608139156e))) (q (q (w 0x3c444a4055802e 0x1540db800d113a 0x232459a89dc80ab 0xe9c90383af06be) (w 0x1cbc02a80eb0376 0xdc202ac145002e 0x17bc7c6868300f6 0x1ee86783031b62)) (q (w 0x26c17d850b046d 0x23bc45b886905ee 0xd9c03d88a5005e 0x6d40e288a9156e) (w 0x1e8c3c88dab03d6 0xb743cc87e5139a 0xc0c6d8894b0c32 0x15444e84ad219e)))))) (q (q (q (q (q (w 0x5c120800d002e 0x1ee2c988de80ab 0x2b0439782af0071 0x3ae00b8ded0073) (w 0x2a2a078d12919d9 0x15bc4d580a90542 0x73c53c881b08e2 0x1f2c3ed822b0e02)) (q (w 0x5400c88270f5a 0x1fa43f280030002 0xabc01c8f8d0fd6 0x2b043978303139a) (w 0xe436f8c210dc6 0x15400b872f146a 0x26b4065400181d6 0xe643f0900f0952))) (q (q (w 0x1fb438081cf05b2 0x6442988270f96 0x1f943cc8003002a 0xe47c687eb0fd2) (w 0xc0c51a89cd055e 0x43718ac10e5e 0x3402a801701d6 0x23bc0f288b68003)) (q (w 0x247407289108033 0x22da01cc92b1176 0x3f3c216860701e2 0x229c29488a1009e) (w 0x154006889d0072 0x62000c001021a 0x66451889d009e 0xe617b878307b1)))) (q (q (q (w 0xe447683f91165 0x25240da838f1146 0x1f941b185870f22 0xc0c6d889550fc2) (w 0x228400c86e31582 0x5aa01ccdab1152 0x36ac00b40a98f06 0x6445040cb8002)) (q (w 0xe408680cb1152 0x15400b800d0002 0xc1a00cc1450003 0x3ff486783a50956) (w 0xc0c811813d0c12 0x19ec6b140398e5e 0xe400c40cb890a 0x2282000c0170002))) (q (q (w 0x3a240004019809e 0x155409d84228003 0xe6238851d25e6 0x165c08683a303d9) (w 0x19d440788310072 0x332c52091b706be 0xdb4397845f12ee 0x306419240e59b56)) (q (w 0x1cbc76288a51292 0x25dc52084890b0e 0x1e444f810106da 0xe42cb40eb913a) (w 0x2b043f588111066 0x117c03c80eb04ee 0xdb44bb8a410912 0x3400b80550002))))) (q (q (q (q (w 0x584536899e8073 0x1d2460c92f31292 0x25dc5208489057e 0x2152075c07906da) (w 0xc842da81fb0626 0x122437a82771582 0x3ac1b689771482 0x154006803901ca)) (q (w 0x227a01cc0170002 0xe408680198032 0x154451800d113a 0x17f422f81ec81cb) (w 0x2b042158c770642 0x2272075c36d0746 0x3401c80eb0032 0x228c00b800101ca))) (q (q (w 0x27fc274400180aa 0xdc411e87ba801b 0x314c15283748033 0x3201cc72f06be) (w 0x2732006c12d095a 0x378486792f70032 0x433c97b800d0606 0x4482000c0170002)) (q (w 0x443c400d9d5a 0x170c1c388d68003 0x169458b83ff1a72 0x5e29289eb0a96) (w 0x667e7842d01e1 0x309a02ac5bd0a52 0x33b43888d990252 0x396216871d1a52)))) (q (q (q (w 0x25477e8c0d1085 0x14b40d240eb86ce 0x3c638e897f0c6e 0x28e40078e8d0499) (w 0x1df4292826f23da 0x17cc13d85790c96 0xd4c39f410d8e3a 0x429417b87831eb6)) (q (w 0x1c7413d90ef0253 0x704456412d8002 0x4522086c001021a 0x86c17e862f0d42) (w 0xe6c0338a4b097a 0x250c0bb88f90273 0x1c742f98001021a 0x1cfc10c877a821b))) (q (q (w 0x4ee17b87830c16 0x506288809d0bb5 0xbc47c1836320cd 0x38f423d88ad028b) (w 0x3b74081812f0866 0x576288871d137e 0x1e0c094838d0e7d 0x32c2094c00105ee)) (q (w 0x1120b0c0011362 0x23bc552834b0e8a 0xc0c0b085150a4a 0x1cbc09488f511da) (w 0x40a0871d0e82 0x50609488fc808b 0x40a081771135 0x3da022c15d008a))))))) (q (q (q (q (q (q (w 0x22a207bc09d0a52 0x228c45388a1008a 0x3de7e780f6808b 0x372022c1670089) (w 0x4620a0c001214a 0x1e340928cb309fa 0x4bc0c1817f00b6 0x429446283ad12e2)) (q (w 0x5dc0f0890d1272 0x1c7402281411136 0x229c450800101ee 0x54431f40459146) (w 0x4b447c40f78002 0x42948fc41258be6 0x1d044df81250252 0x480a829b021a))) (q (q (w 0x43645388a1008a 0x17cc38e90150271 0x43436288a11136 0x5dc4564045808a) (w 0x22840a08045021b 0x11645188a70002 0x754075814b02fd 0x213c10440eb8002)) (q (w 0xe6c4df893905b6 0x49602280f30042 0x123c51c80eb1165 0x1d72075c001107e) (w 0x7843c18fd90b72 0x1f8c42580128253 0x433c059872f055e 0x57c47680b301da)))) (q (q (q (w 0x114867800100f2 0x2ce09d80008027 0x23f44a580eb0025 0x228c28881250166) (w 0x22a407980450042 0x26fc0a788ac8027 0x5d412c40b3808a 0x1e0c45b91b91eb6)) (q (w 0x294799894b05ee 0x4c48b85110166 0x445180790aa2 0x10fc16d4013808a) (w 0x841cd89bf1272 0x10ea075c04501e6 0x4b6305812592f6 0x226a09cd1ef0cc5))) (q (q (w 0x445181d5025a 0x114619889501d6 0x1142a8901d0026 0x333c427916e8027) (w 0x17dc181839b097a 0x3cc00980450042 0x6740ea812481d7 0x4c32580eb0c2a)) (q (w 0x3ae00080451146 0x4e2092c6490001 0x4b604e848f0416 0x3044108809104c1) (w 0x4e617b87832372 0x2efc0ab86df2171 0x16c04b8aa10576 0x1e439785510002))))) (q (q (q (q (w 0x5ec09784368277 0x245c0fb81010276 0x18843ec80050272 0x4b447f90cf055e) (w 0x3ccc397894b116e 0x2cc15b80a51402 0x4c2fb901501d6 0x445180790aa2)) (q (w 0x652002c8a7008a 0x10b455485a307fe 0x79c00240138a52 0xc6c144831c814b) (w 0x302059c00102be 0x2cc1b280eb995e 0x25c40338a49097a 0xe6c18185310c32))) (q (q (w 0x40af8c44825b 0xc0c18e831b0036 0xf5c17b87848037 0x45ac1c7836307a6) (w 0x172439089490036 0x6e00080f3144e 0x8400285312276 0x1864096889b01e6)) (q (w 0x1a60348d1a8273 0x2252096c12d1135 0x4e44a588a10c6a 0x287a09cc001025a) (w 0xac02087fd1472 0x22b428c87790a4a 0x4e4000851105ee 0x35da020c0f3025a)))) (q (q (q (w 0x22a40158bcd037e 0x140208519113a 0x4b409c80f30c32 0x4c14340418002) (w 0x4e09c80010082 0x3dfa020c1d300d1 0x26fc4784069937e 0x247a034c01300d2)) (q (w 0x30458782af00be 0x125c966827703d6 0x19c94884bd04c6 0x17b4799839b18f2) (w 0x57c2888069115a 0x186400285c90002 0x10fc127405f8026 0x149158ccf0fae))) (q (q (w 0x2772060c39b01e6 0x15f4073858f0546 0x98c49186f909be 0x292425e8a0f0182) (w 0x31e41cd80671dba 0x3ccc03488ad0bda 0xc0c000815f00be 0x4c30c80050b92)) (q (w 0x116c13b80ea80bf 0x19c5249291121e 0x14a479980a50736 0xc0c009861900be) (w 0x40c4b488b280bf 0x14ac4d4812f02a2 0x2744f98d9d1a92 0x14a4000842d0536)))))) (q (q (q (q (q (w 0x14009805f00d6 0x340407240698c32 0xeb41d38800814b 0x23d465d80a51166) (w 0x10b408188ef11f2 0x27cc2d183df00d2 0xa6c04e8529085a 0x14000805f00d6)) (q (w 0x407202fc0130c32 0x65c1b040698026 0x365c1378e6d08f2 0xbdc17583cd1ad2) (w 0x49c130822f0796 0x36440c2803303ba 0x27cc7208d9d0b46 0x14a4774842d2016))) (q (q (w 0x1a4035829b013a 0x142e4800100be 0x1afa009c0130c32 0xcf2019c15111a6) (w 0xc74000815f0512 0x3ca02fca6f0606 0x433c1f24069a276 0x26fc4d588f711da)) (q (w 0x2ec36c40a58026 0x8a4427805e8177 0x139c47e839b14f2 0x842988013014a) (w 0x2ec45a405f81e6 0x182c092897b1296 0x6c00288a303c2 0x17c07980210a62)))) (q (q (q (w 0x4cec48640058002 0x84009800509ce 0x10406e400581e6 0x4002809d21de) (w 0x22b2002c8a100d2 0x299c834401b955e 0x16002901c8083 0x5f42c3848b22f9)) (q (w 0x1ec202fc0010a92 0x47c51c840d070e 0x2254292844100be 0x144221405f8002) (w 0x33941b3825f001e 0x17c848889d0d5a 0xc3c687f10bee 0x1e743e98f7301be))) (q (q (w 0x48548b887e51152 0x22b41cb88a71b62 0x4bc0598a8306ca 0x19c76e84bd141e) (w 0x149429883030736 0x226c000815f18f2 0x43bc00285510026 0x7546de8b5e8007)) (q (w 0x23e43f388b3141a 0xf7c51a8363115e 0x3e1c2d4906b0202 0x13c47680b711fa) (w 0x22a2028c00111e6 0x228c456804f02c6 0x142a88045242a 0xc0228051137e))))) (q (q (q (q (w 0x28d2001c0050aa2 0x227c22d86f920f2 0x57c6d890910d5a 0xe6c2a883030002) (w 0xc63c88a7000a 0x11ea028c89b0026 0x1ddc1b381911fea 0xbe4172405f9152)) (q (w 0x24b41b3825b0582 0x1a42b5805e80d3 0x22b444f929d03d6 0x27484892150d42) (w 0x36c4001800102be 0x154402880450606 0x674525821b025e 0x17e0028edd027e))) (q (q (w 0x113c37b861f2259 0x1e6c36f80150a76 0x3e72034d1710632 0xe8c61b83c1037a) (w 0x4fc1cd84bd00ce 0x1a444e40a59dba 0xe6c25e8a4b014a 0x4fc000815f253a)) (q (w 0x1141818db11dba 0x227c6d080050aa2 0x144022800300be 0x20ba02fc0050aa2) (w 0x231c39a86f90b36 0x44d43cd88310a36 0x116c30185ef01ea 0x36c425e805f113e)))) (q (q (q (w 0x40af83030736 0x154402880450006 0xe877889b000a 0xeb43f3813314f1) (w 0x2252028c001013a 0x14000809d2016 0x4c453805180a2 0x2f543aa849280bf)) (q (w 0x34f497384c70172 0x37dc2bd85d106aa 0x355c5b080ff0b0e 0x25c0da87090a92) (w 0x60409280d7001e 0x1db4097872d0c8e 0xc0c00983ad067a 0x28e431a85250b92))) (q (q (w 0x4002806b0056 0x17c0358635112a 0xae0008003000a 0x142a880510089) (w 0x14608688a2808b 0x1a6002805f8002 0x42ac0118b430255 0x18d40a885bd131a)) (q (w 0x22544518a0d0fee 0x44cd80050026 0xac02280691296 0x491444d40038006) (w 0x3c347bd40058006 0x60c0da81810256 0x42168ee914e2 0x12d47834013800a)))))))) (q (q (q (q (q (q (w 0x34bc1ff901f08c6 0x23444594023885a 0x4bc0a88edd0057 0x12009c0010026) (w 0x24c043800f1dd2 0x3c4a009c0010026 0x24a448887e5171a 0x440c4d38a7106ca)) (q (w 0x3dc10d82211256 0x292c97b90930736 0xc00988f300ce 0x40248bd86648027) (w 0xc0008a390a4a 0x1c748768e8302fe 0x429291ed1472 0x1140978edc808b))) (q (q (w 0x173c5dc844e808b 0x5fc208805b036a 0x28e438e8e2b0302 0x19e000852523da) (w 0x19c09781510055 0x14000804511da 0x228c00983850026 0xae63c88948027)) (q (w 0x462c0f9902702fd 0x41d08bfb0286 0x22541d082bd0006 0x19e4f888a6808b) (w 0x12022c0450025 0x40098045214a 0x24c0ca40059136 0x24ac5e588ba8027)))) (q (q (q (w 0x233c00140458006 0x26bc1d688bc80d3 0xa035c003206a 0x1a4453408792d6) (w 0x2594652840e80d3 0x36b42818d23097e 0x1c7400481531552 0x7d46624093885a)) (q (w 0xeb410d88bd0c66 0x100409789711622 0xec4233850307be 0x10b438e80030c86) (w 0x4c774800f0046 0x26a2052c0010126 0x1a84097821b142a 0xeb467b896914f2))) (q (q (w 0x167a059c42d0e3a 0xe9487c896d0f1e 0x4c2c789803908b6 0x154405988bd116e) (w 0x1445492f70772 0xe600180010cd6 0x22ec0fa83ad0dad 0x22a433580391252)) (q (w 0x3c0118003014a 0x404980131dd2 0x21c453401380d2 0x3743a840239152) (w 0x400981770006 0x47940074039800a 0x3cbc0008ee9107e 0x1c446f940a59f9e))))) (q (q (q (q (w 0x25c410d812f1352 0x2ce216871d14f2 0xeb445e8a911189 0x19ac41e83df0166) (w 0x5dc00180a51152 0x3f3c79780050002 0x24e2009c0130072 0xe6001893f135e)) (q (w 0x229200bceaf002d 0x2964538003135e 0x159414784572015 0x11ec38285c124be) (w 0xc10a864f0066 0x234c00281d302a2 0x8c05280010026 0x2cc8d18106814b))) (q (q (w 0x3c4c494891325ee 0x29c41dc80030606 0x74c0be81010a2a 0x25444f9863d000a) (w 0x10b477481511352 0x4009871d0066 0x10b401140a5814a 0x4c0528a0d03ca)) (q (w 0x2f52009c0050002 0x3c38187090332 0x17143b48a3901ae 0xc989806b025e) (w 0x1ff4000852502ee 0x229c00980050ef2 0x1c64190348047 0x8c0098003060a)))) (q (q (q (w 0x43a88177008a 0x3fa2003c003000a 0x124451c85cd1a06 0x151c5b08587093e) (w 0x17041c4893108f6 0xe3c33385bd0b86 0xc49f8039206a 0x40e981510026)) (q (w 0x1f2011c525000a 0x40e9854920b6 0x1a3c24940398ef2 0x4b843338703131e) (w 0x2c5c5d985c31d06 0x1de43fe80390b5a 0x54400985250046 0x8e002800103a6))) (q (q (w 0x14401cc0130709 0x1c00280230002 0x2a2c23e85b4800f 0x170c2e0807b08f6) (w 0xe3c1d286670fd6 0x4c81a89af216e 0x1cbc00192f7006e 0x1400081d302a2)) (q (w 0x35fa022c8a70047 0x4b9c23e85470b6a 0x170c2e08d011252 0xe3c1d286670b7a) (w 0xdc0099035135e 0x74c0a8800325ee 0x11429280050002 0x144054892a80a3)))))) (q (q (q (q (w 0x1163628005008a 0x1ae00980230609 0x26ac488847d028d 0x199c3f585bd1a02) (w 0x40d44d7838f074a 0xc97b80370026 0x1400081d302a2 0x11403588a700fb)) (q (w 0x1e00380690d8a 0xc81a8087163d 0x3912022c007114e 0x11ec25985ad0806) (w 0x5dc2e185c1125a 0xe3c49a89430cce 0x4c81a89af010e 0x40e981510006))) (q (q (w 0x1c02288a7000a 0x8c028807c800f 0x1c02288a7010e 0x3a0c33290ec800f) (w 0x14948f68a390e3a 0x4bc05a89708027 0x400980068047 0x287a009c5c90046)) (q (w 0x4c0a88d831d06 0x14948f68a390e3a 0x12009c001000e 0x2302011c01300be) (w 0x11ec45e8fd91076 0x266c45d8e3d0f3e 0xc74190ed1296 0x4003871d000a)))) (q (q (q (w 0x11601180130a4a 0x20ec60587831181 0x1da420288bd08f6 0x3c0f08b81075a) (w 0x4bc0a680f712e2 0x47b40018005008a 0x4c00080070a4a 0x26c445140238046)) (q (w 0x429280130046 0x2eca009c0070e3a 0x4c01c40238866 0x116002805f0073) (w 0x8c23d405181ba 0x40a8871d1b06 0xe601c88a280bf 0x17c87a87831151))) (q (q (w 0x74c00380390b7a 0x16002800100a2 0x252474883a522d9 0x11f46e392f70e5e) (w 0xe44d8805f0a2a 0xdc0288005113e 0xc0008013008a 0x16003871d0c32)) (w 0x3c0f30a32 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,434216),(2,1761333),(3,14295203893),(5,12953264180),(6,68727060750415),(11,9335020892328396316820),(12,70126220946842522324902047),(13,8322490455),(16,139102516093015),(17,1040449725315408025),(20,125908377215129),(21,10603995201),(22,2040039),(23,132506520821961),(25,9076766470348660269209),(27,68723033874473),(30,37782068102207860119961625),(31,64987400612104734696980625),(32,6912925758),(33,152464945163502311546685138474790686015512),(35,77682819070744941636558900),(38,5192923329040419722055532677595176),(39,123709488275657),(42,8523409190180961378344),(43,8560325187527941095464),(44,8523364123394603802664),(46,123709488177236),(48,22541666254855),(49,436896997509947417),(50,508960089106145321),(51,15435964478),(56,436889297707237393),(57,84121834545192),(60,712789),(61,1837537373954220110),(63,123155906691105),(64,79723788034088),(65,76472417322445533625852039),(66,1121506263210393624),(68,110510113611816),(69,66498779058381475044515913),(70,80274080735272),(71,33853944789827131569438764),(72,84121834528808),(73,69823731192474288126107783),(74,110510717607976),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,16980385985),(80,4888632711996585081142401992917032),(81,1121514518138265747),(86,574473094933189306742979231876),(87,4612194980716322824244),(88,23112671041454596913579837691978280082776971870233),(94,77380144826435018595885209),(95,549707643026093256057979797638),(97,69823657405502941157277828),(98,139104865656919),(100,67076719501344),(101,563017030543646797),(102,62871669612198455084646532),(103,7895855035226115022873),(105,8892362090994417172552),(106,2064449),(108,6912598057),(110,1294461),(113,119860794826897),(118,4612064353235237011477),(119,1035868049221386265),(120,8855477612803689996489),(124,8523427206779434082451),(125,117111478493284),(126,14161494171),(130,37783101241483073398423556),(132,1139520663330553920),(135,8523409190180961189928),(136,24181209923200708662960146),(137,2535581005736155810919907460456472),(138,69521536221187227937046600),(139,84122639949876),(140,1013426472713093184),(141,117107988783156),(142,84122639835188),(144,117108257234996),(145,117107988668468),(147,1044926384022028328),(148,8892344070555103912089),(155,77380587593330981109792808),(162,9335137996365679403073),(172,5132024102819174781986969403130057),(173,4612194986215491715130),(180,15091224628078475214873),(181,77380144799407923139190943),(182,626467483646488388125866663961),(188,7859002109165579575348),(195,1294361),(198,70126146885093315647807548),(200,1153060607929049303),(201,136905304498249),(205,571990867366727629557069152278),(207,1062976521021718568),(209,16980386006),(211,1753173),(212,76473450461726245939503317),(214,626470506219318860588716105780),(215,15033958425),(216,36876369830154420143587344),(220,4362330137),(228,563003284970283025),(230,4021678473083544305710),(239,1013394038865403944),(242,8892344071655152689311),(254,10773132750418941878293),(256,88255274414892394825711620),(257,95118829191208),(259,90718635196456),(262,76472675504756587238269001),(263,125905692565556),(265,125905155432500),(267,1026915284114505769),(278,96218475716648),(279,127005338427432),(280,127004801294376),(282,95668719894569),(284,8855486620552901754921),(285,968361891486441608),(293,626472017007631478547913900104),(296,136350046027863),(297,1049422835011190824),(298,77380587633869427754631340),(299,792724804889280552),(300,1044931881714614312),(302,237711691251768726194019876880),(304,1044931881580167208),(307,22542136057863),(309,74357239909522245839634564),(310,9335137992517187461333),(317,9076883578784056729640),(319,16711131249),(320,68727664771117),(321,4169428084751191056401),(326,7859213776699468972072),(329,70126147164345635039248436),(330,8449577176790337634356),(331,86871619674145),(333,8523427204579470811176),(334,9335083949869669654580),(339,475422778704764485921533329460),(341,2292184663154737345834119263109164),(342,596759038729724023150615363636),(344,15436062833),(346,136905708314664),(348,123155503390753),(353,309518863434079988981044748329),(358,508967235394977837),(361,8892299031260832145448),(362,62126769250321),(367,106114751782952),(368,52896408282395678191190056),(369,132503030849576),(371,1139543212245393585),(374,8892375573758436868136),(375,9335137999664482885833),(376,1139543211977056444),(377,633901772789281669218575032353),(378,106114751537192),(379,132504104607784),(380,132503030603816),(390,12550823988),(391,12013690932),(392,81922609545268),(394,954849988931387457),(395,626470506182461405077612863513),(401,109408319684649),(403,4612190477667256688665),(404,103366039732276),(405,64383048328712067486793780),(406,97867541938228),(407,846774597487591476),(408,103365100077108),(410,16108011645),(417,53198639737299335484858408),(418,136905372655656),(419,4094124054),(420,6510092313),(422,4888617853996583856666609325449241),(423,4787215711312250152694669764755508),(424,4027015194),(428,103364361871412),(429,116558433804312),(430,9076816017641746686098),(435,132506789158952),(441,62129319690278),(443,4575067281746565644332),(444,1135012669818077308),(445,106115557187636),(447,139100906020916),(448,1139547611433148456),(449,990912328974688415),(451,118211392823431),(452,8449613206687674048671),(457,1026875694917255192),(468,4868350293625306349178532969783313),(474,1121506265894813760),(478,9187478466036428816584),(484,33248596292175345207148548),(488,10268180532),(490,37782510950185111554211884),(493,6913040431),(500,382849953690755077),(501,34155881083305463906639880),(503,30226466282644251840389124),(506,1044962112981966873),(509,77380587539274592313999400),(515,72846340952475784269037701),(521,4169356017261548478489),(526,37782141835142058941251602),(531,34156213048132647935868944),(536,8855121755854621450264),(545,79171347292193),(554,138552692973661),(556,463914746983424007),(558,74357535124984168784773257),(565,1121520016971981000),(569,224306412503116),(575,27808430162463454560198676),(576,9445872513899807907892),(578,68727664648261),(579,170159960874955659905719775420491703328793),(586,9335174003719872446516),(589,116561655931021),(592,8560325174884228694056),(593,436895898267099206),(595,3726625152293264719880),(598,59),(604,35738289020960),(608,136905372803112),(610,124807187431476),(612,549501280100622344),(615,26391030841349),(621,125905154768936),(624,1139547611097506007),(626,584377824689692690899568074804),(629,33853465129440271045066768),(631,136904835899432),(632,56628003282952),(633,279805582334349753724082651168),(636,62129319895062),(637,136904835670056),(640,132506789388328),(647,128108474212392),(648,132506789404712),(649,4575301488171192819785),(651,9445818456959310045329),(652,117662039375993),(660,128108608430120),(663,8892344071655957995680),(665,532539),(671,58337681405927359177236500),(673,131956832010327),(678,7932816108158431928453),(686,9335043396577402855492),(687,9150616447001911697425),(688,136905372770519),(690,122060220711062),(691,90169886793780),(696,1139537714687353033),(700,1085494519158989007),(702,7583948862),(703,1085494519158907081),(704,90170222338100),(705,3542193746401240399948),(706,8560320698773867495464),(719,55529901105197),(720,999917321688784927),(727,1008928926910283980),(728,138553499295956),(729,7084238830028674629696),(739,8892362092100639424552),(747,126452226728001),(750,140754200109096),(751,68724778934340),(752,136896043286552),(754,8412728730129971986462),(755,132503634845736),(762,37783101264018116448829484),(764,3099363781346339233798),(770,76473745600622026812989589),(774,689131016531509288),(779,9335137994716412043477),(786,1153058409174196425),(788,2039910),(789,1108007568553533587),(790,1121528813736173783),(792,9298113859840010592280),(795,8855477612803018793106),(797,131956831395905),(800,136904567234645),(802,136904567349288),(805,1040457422299242536),(808,9076766475296462413959),(810,136905708085288),(811,76171514195260164309327924),(813,1031442526463230085),(814,7382229017),(815,76171182140342293417566248),(819,569519521387264314457717989526),(820,968358042658816132),(821,8855477612803018793113),(825,62129320009773),(827,8449577176787116400692),(828,7584145491),(834,13429788191944442880044),(837,8523395679382683246727),(838,33551454891329966674599942),(840,77380144830927622167199917),(841,8449622218285445210325),(842,9335097462319832473640),(844,9445854479157917065268),(851,563017030409297997),(856,139104932995112),(857,9187509990130280988712),(862,846760851511083048),(872,8560325168284608544808),(873,3394583755666279964677),(875,508962287391113247),(876,563006584109211692),(877,2515296120555173560501327949799492),(878,463918595274252313),(881,68723436593172),(884,33853944789828779494457388),(902,4612149938672131063852),(911,70124560519167615516966952),(914,1121531563320606913),(920,8560329705424642711685),(921,574473397053909695616869638196),(925,626470506440724837014913581108),(926,8892393618947298459688),(929,436889300592959505),(935,495228912380657396922425835560),(937,103914653884478),(953,959370085461598260),(958,1085494519158644776),(969,216055242866692),(970,218254266122244),(971,77378632022200064992854032),(972,213858904293420),(975,8449622218285310992597),(976,62127776178221),(978,3350793),(979,22542538678277),(981,9335137992517052792977),(983,2271810629665761341916591599796233),(985,1031434827398684712),(986,3186967),(990,1153060608666992819),(991,3350807),(994,3350811),(997,3318049),(998,3350817),(1000,41875550220003123967808216567165026344),(1002,10810246937490304999433),(1006,74356870952121120821756036),(1007,9445746395516645925017),(1010,217707194990636),(1011,7584145439),(1012,222105241501740),(1013,224854020571180),(1017,68010194902618253036880031),(1020,50583642480708),(1026,30830486416546752706707495),(1030,16913473649),(1033,574473395282612384192801513524),(1035,217709342736460),(1038,17593863946245),(1039,8560194579840212541480),(1044,216060880781411),(1045,222108194734179),(1046,2535581003922877761965156278419502),(1050,76473450452709699157786676),(1051,1139540462862303419),(1053,7858875987482875699241),(1058,136905305423959),(1059,8412674674293281439876),(1068,68916188110876350577016884),(1069,623994323872435739229776412712),(1072,609139345632466079588280598568),(1077,103366643712052),(1079,7859258839083149664308),(1082,594281042772628935630511308840),(1087,1044961021926613044),(1100,1135039063399112893),(1111,9335137992516717682876),(1116,76170813038783642816815129),(1121,9076816018191838306356),(1125,103366039478324),(1130,1035911484762562584),(1134,30225064136417872282050581),(1136,1008893184392568857),(1137,8855473093258928382016),(1139,8412580050869330378793),(1157,968391031631585332),(1168,136903627710504),(1170,1121528813736091712),(1187,8892289993818228981784),(1188,1024062),(1189,1024031),(1191,679998),(1195,1153058404811571252),(1197,47830903496724),(1198,67077793439806),(1199,1121528812796452988),(1201,37783064393046317899284526),(1203,7382507542),(1205,7584145449),(1207,1121528256127303704),(1210,56630687506454),(1211,8389361724),(1215,8855477612803018834121),(1216,959382182840803380),(1217,3099287203109908037636),(1223,106115691282591),(1226,990909030103982132),(1227,77380587593332633129156772),(1228,33854018585810625662386222),(1230,5645379301272462032926),(1233,139100905013300),(1235,1040457422434017446),(1237,1024110),(1240,9076811512392851906713),(1244,8389509182),(1245,1013394038529761332),(1246,999489),(1247,1024065),(1252,135802303709236),(1256,4362469408),(1261,9445872508951536042172),(1262,3320765255823988736044),(1263,17181909207),(1264,117110606028852),(1265,9445602263833278414970),(1267,968384434159108228),(1272,7584145470),(1273,1044947826982305928),(1285,135800693096500),(1286,1013428126947205273),(1287,745534),(1292,116556286443604),(1299,712735),(1300,122060220711091),(1301,118207768879236),(1302,689133764974657566),(1304,117107988676660),(1305,4362567712),(1310,62126769381408),(1312,8389492796),(1314,67077793251375),(1316,4362485798),(1320,70126147105815334437290036),(1322,1085491218207727668),(1323,532518),(1330,139100905914420),(1338,9335097462319832735908),(1342,4612194978516494032937),(1343,486444291267928132),(1345,2056254),(1346,132506252427473),(1348,77380144848943670346776751),(1349,8389492828),(1350,54431530385428),(1356,4169401049959085973529),(1357,5839044633),(1360,4612235519709502054408),(1362,454914145604223049),(1363,130300517498972),(1366,454910296508121096),(1368,1153027618150424628),(1369,436871705521209361),(1373,141304224686144),(1374,328801260268757017),(1375,959382182505422900),(1378,60480052273193),(1380,328789163828887577),(1381,968391031027605556),(1382,8892371093253319286929),(1385,1153060604707446836),(1386,70126147164364328548991125),(1390,67627213692996),(1392,8449478085501089120308),(1393,454910296977907782),(1400,124807187562548),(1401,124805576818740),(1402,1139547611433148617),(1403,1139547611433074881),(1404,105559626096665),(1407,77380587620358628872519732),(1409,2550390809),(1411,40134322102279),(1412,7121298999746992791697),(1413,8117526743274465820724),(1414,463926289976598566),(1417,563017027993190445),(1419,139103053717710),(1424,47833453936662),(1426,328785314934104086),(1428,106115556671540),(1432,1031445275242340485),(1436,131945757810729),(1439,69520650935115272243953680),(1444,53332488495135),(1445,563017030140862524),(1448,116556621946973),(1449,1108007568553975958),(1450,7933059301438864654366),(1453,138551351550127),(1461,56630687899670),(1466,8188207207),(1467,8302003220352303620249),(1468,9335065929424986906676),(1471,136904298913985),(1472,1040455223410835663),(1474,1108003719121903763),(1475,454910296507842580),(1484,968391031362986036),(1485,62129319755817),(1486,91819959591047),(1487,990910129816936500),(1493,90169886015539),(1494,9445746393866908729503),(1495,9445818456958974943392),(1499,87971199107205),(1501,968361891083739188),(1502,720660062750679092),(1507,1153027620096696465),(1512,135802303840308),(1514,9445872513900143747260),(1517,9076843046387410083975),(1518,15435964457),(1523,74659729681894429093560372),(1528,905311496703254580),(1529,563012081197359145),(1532,626466878298031200566765748248),(1533,292768063391260689),(1536,1139540462862303355),(1540,463910896545333273),(1543,15906611325),(1546,1139534415078768788),(1553,77379554458557169173528735),(1554,1824004580007124998),(1555,74357793388417197140459718),(1556,9298185943824139460677),(1560,16712007895),(1561,5838905375),(1562,8560320698774203703348),(1566,633901773564598933445542281278),(1571,62126769299473),(1578,33852284353152725176074256),(1579,47832111587335),(1580,15435374631),(1586,3136320334185749331972),(1587,508960089106317320),(1590,56628070391844),(1596,6510092319),(1597,1013423726283399303),(1599,218254736023556),(1600,2211010453760302005692851913162772),(1602,62129320009769),(1603,8191322753158515671172),(1605,1837530776884428881),(1607,1294423),(1613,118210855485512),(1618,1071983720276877513),(1619,37782916774043436552929324),(1622,253977),(1625,1108003719121936531),(1627,76171182117838041390915780),(1630,1013430326977044532),(1631,37480722248671019093557292),(1632,4169428084751191253033),(1635,62129319714838),(1637,68727060865084),(1640,4160954387),(1641,4169419077551936315397),(1642,53332421550112),(1648,2361457992901419450412),(1653,968361341193601156),(1654,1040453574142976132),(1656,126451421323305),(1659,901151),(1663,1004420928229703839),(1664,122609976574111),(1672,1841994790200295428),(1673,3726625152843020312601),(1675,401455),(1676,116009483796532),(1679,382819713698390024),(1680,990910129817288852),(1682,454914145604149284),(1684,1040453574143393993),(1686,55531042119757),(1691,968384431541919796),(1696,56629546983465),(1699,9335137994716411928752),(1701,56631425687559),(1703,68725651284027),(1707,8412674679794329354372),(1709,959370085729984564),(1711,138553499295951),(1712,9445872508951535780027),(1714,62129655259183),(1718,9076798001593969721415),(1721,8254922790),(1722,53331616145440),(1723,62128917127200),(1724,436895898267099168),(1725,6936430685860395556916),(1729,1108005919286091926),(1730,1085494519158644788),(1732,131947905490976),(1735,252565763055637102942576877574),(1738,8892375589155761168519),(1741,56627600547865),(1742,70126110207823587592184006),(1745,716156463324733492),(1747,68727060881470),(1749,8389533799),(1750,1040453574142902404),(1752,6912622639),(1756,56631426162767),(1760,88255311515560969450618884),(1762,8302030245799030014100),(1764,68724778934280),(1765,136905372795073),(1767,53331213099025),(1779,1139534415078654100),(1788,139104933036225),(1791,508960090381033489),(1795,87421443252359),(1801,87971199090823),(1804,8560320682279046381620),(1806,9335178527112722612397),(1809,1085497268072390820),(1812,77682782190777489442808000),(1815,9335174030110769184968),(1817,139104932782273),(1818,8188207183),(1819,140754200436965),(1821,136905372770529),(1822,1108009218089869462),(1825,8892371100951109099721),(1830,508946894630887441),(1831,86867928686625),(1836,4362485782),(1838,120960574963845),(1839,436884899660742676),(1841,9445818456959444811977),(1842,76473450434700800018350225),(1855,574468863618817452035002777672),(1856,8855446084306689687696),(1862,1031448024021835924),(1865,67077793439809),(1867,1108007568553951367),(1871,1121518367436087431),(1873,9335137996365948010660),(1874,9335174023513430990996),(1876,6912745513),(1879,1139528917520589001),(1880,62128916733969),(1888,8449622213886123122823),(1893,1013428127551135879),(1896,4362567728),(1904,1135039063399170237),(1905,1108007568822427783),(1908,1040449724912705683),(1913,307043285955912527111399260236),(1915,1031445275377049801),(1923,1008928926910234782),(1926,108312164221061),(1927,549492486155345988),(1938,405366852517617708),(1943,123709689569481),(1944,9445818456958974992544),(1945,117661972824128),(1952,1085493418036633764),(1953,62129319895113),(1958,184665178586120209),(1963,1031442526463664276),(1967,508929300431577105),(1972,34638710341676),(1976,9076843046387409870887),(1977,84023517582448072386084882),(1978,56630687899673),(1982,62129319755838),(1987,1139534415213011092),(1988,1837521980522930254),(1989,6912720937),(1991,67077793480751),(1994,391853302507315220),(1996,76473450461726246140805320),(1999,4094124070),(2004,1013398437112299536),(2007,47830433693704),(2012,139104932864213),(2015,5838782489),(2019,122060220457095),(2020,122060220211335),(2022,563003285909700633),(2023,1040455223679312073),(2025,1044962112981942297),(2027,123709689569425),(2032,139104932995287),(2033,9482747966750479745108),(2034,30829305680793252013326340),(2039,436884902143983641),(2043,269901457077455982749745725444),(2044,436889297707253777),(2047,77380587570810235804811452),(2049,1121518367771648213),(2052,53330676359185),(2056,7933050298088102748294),(2057,139104932995304),(2058,128108608659496),(2061,27203967239142594794635270),(2062,1753300),(2071,9076870068535266394247),(2080,136904567349449),(2082,56630687637529),(2083,56628070391816),(2086,486444291267928137),(2087,139104932864084),(2091,309510702520629220342969499668),(2094,712723),(2095,4612100384781706362926),(2098,35737349382169),(2100,507942),(2105,68726255534125),(2113,68726725238869),(2115,328789163828871193),(2117,74357498236005664011919492),(2120,901185),(2123,37783027504065619404734508),(2127,62128917282889),(2128,9335137994716479037604),(2134,454910297112125460),(2136,2140029502324100751364),(2139,8188125263),(2142,563005484866117705),(2144,454917444138770437),(2148,106115557081140),(2152,62127776325680),(2153,360328106927792153),(2156,508942496182009897),(2159,5838651411),(2162,47830433603591),(2164,5839003679),(2167,1572989),(2173,56630687899689),(2183,1031448024424554697),(2187,2619671858843062804484),(2188,9335137994714801275044),(2191,8389255239),(2195,136902150586440),(2198,8188182593),(2199,3394583758416736583686),(2200,1040455223410417796),(2212,901179),(2213,9298280541413258748096),(2215,2662693),(2218,1085497268072390852),(2219,1842018978516606982),(2223,508966136890007593),(2224,88521356869648),(2228,106113677393950),(2235,79169199546393),(2237,88521357598736),(2238,88520953937936),(2240,562985691710447648),(2245,123705863905296),(2254,68727664812109),(2256,309519165296523446122929709097),(2259,553996086185402441),(2260,67077793103919),(2261,418877101442629640),(2262,62129319985199),(2269,1157557610485874752),(2271,279807697290302658488111005712),(2273,9335137974922853712048),(2278,1139536058171293783),(2280,139103322218702),(2281,508956241486774316),(2285,1112516666678870180),(2294,1040449725516685447),(2302,508960088569397265),(2308,563003285775695925),(2313,1031441426817859781),(2314,7584145473),(2317,436889300593090577),(2318,139101174472756),(2319,436866207963070484),(2320,436871705521192977),(2325,1139542655241158743),(2327,74357793388417197140197542),(2328,252566971723193293893406105639),(2332,1040449725516734599),(2333,1085498917339480236),(2343,16980295801),(2345,328785314934104084),(2357,15435571241),(2365,86867928686640),(2372,217706725228588),(2373,8412152194057900466201),(2376,127558851682366),(2385,1736791),(2398,9335083949870810767524),(2399,62127776047141),(2411,127558851682329),(2412,5839003673),(2417,279247368904425476),(2419,1031444175731146949),(2425,6107619350),(2427,3557154857),(2428,14631419981),(2439,139102919499972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a009c0051141 0x3b43714039a1de 0x4822022c00102be 0xce4979855b223e) (w 0x1f9420e87950f4e 0x4bdc4a4804520ba 0xc1818c57006e 0x2252022c5310026)) (q (w 0x228c00088a90252 0x1160098c33008a 0x44a028c0fb1139 0x14c40af80510db2) (w 0x4001883b006e 0xe40038013008a 0x3052000c005203a 0x3a8a001cde72426))) (q (q (w 0x426d850115e6 0x14935889a800b 0x169400581210352 0x1600088ad173e) (w 0x136c1468a0b0fb9 0x19dc29280290242 0x32cc00740078002 0x4e38e91ed0866)) (q (w 0x49ac476909f11f1 0x40058b9f0b0e 0xe63518ac4806f 0xdc479892d1256) (w 0x2de4014800b000a 0x2e7c58b8013000e 0x42928677115a 0x22a466088a6800b)))) (q (q (q (w 0x1c6c0234037913a 0x1e4a022c00113be 0x10c3db82c9099e 0x106c18480e90292) (w 0x35043578a490682 0xe6c56286ad0446 0x11e00285188087 0x22ac028c0010d65)) (q (w 0x43b8869880bf 0x21c2034c0291156 0x24ec45f91fd1b46 0x41cd8ea9144e) (w 0x48403488ab005a 0x17e450800100be 0x2cc45858c7b04a1 0x228c2d48ea50006))) (q (q (w 0x4450812100be 0x22b400280471136 0x230a001c0010016 0x171c973826f0002) (w 0x17cc6c2857904f6 0x2942002c0010e3a 0x17cc1fe863d196e 0x159c00740478002)) (q (w 0x984025805f9462 0x140417b887f04b2 0x2784845406989b6 0x161424c8ee10fa2) (w 0x17cc80a819f0c96 0x1ae00084db0e3a 0x13c77b8d5f12fd 0x10bc044846680fb))))) (q (q (q (q (w 0x41fe82950a1e 0x1363bc804c810f 0xcba044c00310f1 0x21c44e40a58a8a) (w 0x405287628153 0xe6c15c83c2814b 0x2941b186171346 0x1404751870b0e26)) (q (w 0x426d86870e7a 0x2ce90a88a6814b 0xc4445488952472 0x6e41a488a31f0e) (w 0x2d600085250a62 0x2244568003014a 0x36c426f8426816f 0x373c05888a90d46))) (q (q (w 0x226c90e83290602 0x2c600084db0b92 0x197445d8d011d2d 0x24b4292892b0d46) (w 0x3c57892bd17a2 0x48746ad83310246 0x49a05cc00109b6 0x2e480a823117b6)) (q (w 0x2f441988123001e 0x23cc90e8d5b15e2 0x226a05cc00109b6 0x29405880b9013e) (w 0x22405488ad0006 0x8445080a5816e 0x1f9c43d4021915a 0x2c5c31b8387111a)))) (q (q (q (w 0x3bdc14a888f0236 0x17dc44189471eae 0x2a600088ad0006 0x217a058c02f1139) (w 0x2c5c04183872442 0x3bdc1fe82950202 0x2de0008f571d5e 0x2dc0808135243d)) (q (w 0xe2406140b79eae 0x227205cc5250812 0x1a2c67540b7816e 0x3d3205dc5c3007e) (w 0x20c1c3886d00fe 0xff414a8101162e 0x13c7ab8eaf1dee 0x1c74125407f8002))) (q (q (w 0x485408d8693022a 0x240c0848f870b52 0x2c405b807f1212 0x8445685310152) (w 0x31e4021407f8002 0x6ac2e0835c8087 0x2c9462c88dc8107 0x2a600081c724a6)) (q (w 0x1c2c1a781eb01dd 0x48744ed8bd50f7a 0x17dc054889b0ef2 0x22418b80010d0e) (w 0x2de456807f0042 0x71c060cb3913a1 0x35e4b588a88187 0x84c097819b065d)))))) (q (q (q (q (q (w 0x348458b80bb007e 0x20a01fc0010a4a 0xc442b680838156 0x263c01f811b16aa) (w 0x75c20883df053a 0x225442e8a9918ce 0x1c742f98dcf1152 0x226c4d180d7114e)) (q (w 0x14942988cad0186 0x22b405b800100ea 0xfe010807f0112 0x22b401f86171145) (w 0x5b403388a8816f 0x35b2033c39b1146 0xe2405c8abd02aa 0x2ee38e852507be))) (q (q (w 0x3c09780830d15 0x40408d812302de 0x20e000871d0a4a 0x19c44d809f1145) (w 0x8403f8089115a 0x8628c80b7007e 0x119a01fc0010099 0xa5421786530ca2)) (q (w 0x136000871b07fa 0x196a03fc6451155 0x330444640b78246 0x18147c340c3805a) (w 0x223c061888901af 0x2204026888309c2 0x22b401080031122 0x8445540c3814a)))) (q (q (q (w 0x23b451e89088043 0x2be46c484e1009a 0x28f449640df89c2 0x37c06b88f30572) (w 0xc061802109c2 0x82001c0a5115a 0xe45680031c66 0x136c3bb8501132d)) (q (w 0x13bc80940a58002 0xff48ed86548187 0x35e00084ef09b6 0x228401680c30a86) (w 0x30e45680210006 0x37e000837f1ac1 0x21c2072c7711c6d 0x4c3c071813d1566))) (q (q (w 0x241c1fe865314a2 0x228c000802d208a 0x30c07281931f72 0x8400188a10112) (w 0x2f4457b4003915a 0x3b8a010c001243a 0x160423d800f0aee 0x1c5cf86771416)) (q (w 0x242c00084db0242 0x78c3a740078002 0x21fc12c84a104c2 0x140417b87831e62) (w 0x1c04384db000a 0x14c0c040078002 0xa14007807304ae 0x2afc186838b0812))))) (q (q (q (q (w 0xcc468c832d0b02 0x136c00187410242 0x2942044c8790002 0xff4287910f1e5e) (w 0x2c43c40c38002 0x226000808901c7 0x3961cd89490005 0x23dc073c38f0645)) (q (w 0x74467686670aca 0x28ac45988651a02 0x19dc1ef894b2436 0x16cc4788acb1216) (w 0xc29885f701ca 0x3a600080290112 0x3c07c801325cd 0x19dc565852523da))) (q (q (w 0x39c33340138002 0x28ac459856503aa 0x32f43cf88f70b42 0x23c447986770026) (w 0xa404480e901ca 0x29f44cc40138002 0x161c2c5808b13ba 0xe941d5919d20be)) (q (w 0x16cc4a489ab21f6 0x1cbc29885f701ca 0xa600081210006 0x161c4bb83630ee5) (w 0x75400184f50bc6 0x11ec51388b30b7e 0x40908e8d197a 0x157c27b88648117)))) (q (q (q (w 0x22c3c388f90bd2 0x289c45981d50b7e 0x3a3423d80e50b66 0x4c01488a3197a) (w 0x1d0429885f70242 0x21e400080890006 0xa600080e28027 0x226430940138026)) (q (w 0xc3a09015033e 0x4322044c00109b6 0x3f1c5e8825705be 0x22e0008e971f92) (w 0x2c4c0e491810361 0x1cbc1cd8fef038e 0x248c043890881c7 0x36ac00140e78162))) (q (q (w 0xd2403588ec81d3 0x1d040438903120e 0x143c73f40878006 0x17dc07480871202) (w 0x407386c509b6 0x2e66ad80b8810f 0x4c00180e31135 0xc3c08d832c81c7)) (q (w 0x1284116805e81cf 0x38c17b887f04b2 0x22a400084db0a02 0x1864001872f216e) (w 0x14453405f9146 0x1ac47c40e380be 0x1d04071893b0692 0x38e02f80130006))))))) (q (q (q (q (q (q (w 0x38c49580051259 0x1c2002c8a100be 0x43a18ff90bf2 0xe6c1d291bf00bf) (w 0x29146d386a308b2 0x22ca038c72f09be 0x405404485850172 0xd2445385f300d6)) (q (w 0x1d042988cad00e2 0x4362800309b6 0x1445080871146 0x25d419340058026) (w 0x2c240504071827a 0x263c52082f706c6 0xfd43be866d11e6 0x34c7ba892b033e))) (q (q (w 0x24b445d802f0a02 0x57c2988a2700e2 0x21e000800309b6 0x3ebc19f81011755) (w 0x98412c805b0436 0x4f426d850105ee 0x21c00940a18002 0x20147df4087800a)) (q (w 0x3427c89491536 0x437c4c140b9827a 0x397c0b8881d21ca 0x34e000813d038e) (w 0x256a071c5311136 0x386442e8101038a 0x22741fe850f103e 0x38e071800109b6)))) (q (q (q (w 0x238c075d01525ad 0x2ac2076c0130882 0x3b444a885d0f0a 0x34c0718ff900c6) (w 0x4f400187410a62 0x21c3628013000a 0x226a002c8a30002 0x28c4505406381ca)) (q (w 0x2da043c00116a6 0x55400780b78002 0x23042de808b010e 0x228429280071296) (w 0x1426d800300c6 0x187c48340078002 0x44b41fa8b210682 0x18e09e872f0736))) (q (q (w 0xbc28080a111da 0x30c48440878006 0x10643464087810e 0x2c8458983410612) (w 0x3dd41cd912d1cb2 0x21c045c13d0e5e 0x22a4050889b0006 0x1e0028013000e)) (q (w 0x226c453806b1141 0x1b1407480030e82 0x4054483406b81ca 0x4f40458cc700c6) (w 0x18e001806b0186 0x12641c7865f07a5 0x67c7e980890b0a 0x36ac48385f3202a))))) (q (q (q (q (w 0x1d0447688b503b6 0x18c36280c309b6 0x40358003144e 0x3dd407588a680c7) (w 0x14003806b00c6 0x407340058026 0x18e05888a8800f 0x5c446e83391291)) (q (w 0x403a806ba4a6 0x13c41398c54810f 0x1d41118c09208e 0x8048a783f68113) (w 0x31c869801f090a 0x88c60490470112 0x7e000872f00ea 0xc0318087114e))) (q (q (w 0x1aa044c5f70a62 0x18c03a80030bee 0x303c690406b8002 0x263c05d808322aa) (w 0xc57c885d112a 0x6d46c285f300ea 0x32b44508001038a 0x226c29788a28107)) (q (w 0x1ac0da80831142 0x21a035c0630112 0x1ac454401f803e 0x1ac158800280d7) (w 0x1b1403e889c8107 0xc3a0808300d6 0x22605b913080fb 0x14072807d1141)))) (q (q (q (w 0x394041407d8026 0x3f32041c013000a 0x12b43f5408b8002 0x137c5f9808b00f6) (w 0x1d439784c91b92 0x228c044889480f7 0xc035807b1296 0x39403e80831142)) (q (w 0x46aa035c013000a 0x434a03dc583090a 0xa040478483090a 0x1c403d872f1516) (w 0x17dc03180751b92 0x4f4979872f0a62 0x467491840638006 0x1ee3978a9b1f7e))) (q (q (w 0x1d0445380471139 0xc82280630d8a 0x252426f91a0808f 0x157c0b88aa104ba) (w 0x18c006804700ea 0x143978a2725e6 0x4c035813d01ca 0x19d465340058006)) (q (w 0x153c16283ef0b0e 0x2fcc24383df003a 0x14c497984df18ce 0x104c36e8075027a) (w 0x360008f950202 0x2902009c3350005 0x1a200ec9770dd2 0x36ac2f040478002)))))) (q (q (q (q (q (w 0x14001856112de 0x1a62b0800480c7 0x1ae4468e93111d 0x28c485826b0f11) (w 0x1cbc034806b0e4e 0x2dc01680030e82 0x14026871b0a4a 0x228400080630772)) (q (w 0x227405488a280c7 0x1914026802d0bee 0xa5c0604069800a 0x1e7c74f800f0c56) (w 0x57c034862d08d6 0x2dc322804d0e36 0x1b84250404d800a 0x18442018b5b1dc2))) (q (q (w 0x2f44395870523b6 0x1d0426d84ef056a 0x4002802d0006 0x18c02688a080d3) (w 0x1344928004809b 0xdec38f404d9142 0x1ca43958bd1079e 0xb400940638002)) (q (w 0x49aa009c04d000a 0x11c440404d805a 0x21487d800500a2 0x3942f08013005e) (w 0x195c0424051800a 0x400280030e82 0x1444b78f4300d7 0x39400280130bc2)))) (q (q (q (w 0x394023889a80a3 0x22fc5588870808f 0x23dc3bf8a271ff2 0xbc02383b50dba) (w 0x394002802d0d8a 0x40098051027a 0x3c0318068805f 0x13bc43f84db000e)) (q (w 0x4a003c001000a 0x1401780d7108a 0x4c8228050805f 0x1d0432b402f805e) (w 0xe00080050006 0xbe002802f0c51 0x11e0028e3b1145 0x178420b8b9b12dd))) (q (q (w 0x11c003800500d6 0x1b74001889c80a3 0x1c0098051008e 0xb445380e5005e) (w 0x204c5454003800a 0x21e2003c18d000b 0xb8c38f800f022e 0x2bcc532837f0062)) (q (w 0x1a1c751873d15e2 0x4e000850109b6 0x179c5ce838303d1 0x49c368847b1b2a) (w 0x2747a0805704c2 0x140426d82d30536 0x110c2e7402f8002 0x2d44039826105f2))))) (q (q (q (q (w 0x4001850109b6 0x3c04886d08063 0x2f9c4308031008f 0xc2c085b1005e) (w 0x17241dc850109b6 0x18c4003402f8002 0x136c001802f110a 0x228400988ad0a02)) (q (w 0x34474040138002 0x54c2348565005f 0xfec023805704c2 0xa6c287809d1a6e) (w 0xc600084db0b02 0x8b4532886b04dd 0x1cc130812715a6 0x8bc53240518002))) (q (q (w 0x11c04886bd024e 0x42c08051001e 0x25748d38ef280a3 0x229c26f857d0d46) (w 0xe6c507889d1152 0x405400185f7113e 0x136c456803100a2 0xee4009878b1142)) (q (w 0xba018c0010b92 0x15c7e3846913e6 0x34dc0238261024e 0x160414d850f013a) (w 0x1a017c00109b6 0x216c31d40078002 0xbc00180310e82 0x42e488a10026)))) (q (q (q (w 0x24c007401390f2 0x15fc7748c350066 0x432785f30e3a 0x1e3278006805f) (w 0x1c0f58c6d114d 0xc67548914800f 0x10840a487bf1021 0x1ab430d830b1a96)) (q (w 0x10c6a08a490682 0x10e1cd8223158a 0x18e63c86c5114e 0x1a034c83704dd) (w 0x17dc45685910586 0x172401780310d8a 0x54c2b440078006 0x1c44200800f13ce))) (q (q (w 0x160485091190e0a 0x28b459f40318002 0x3aa463c9009117e 0xbc00380310426) (w 0x10a003c0010b92 0x388c031402f98f2 0xbc45340318d0e 0x1adc53280688087)) (q (w 0x83c0218f990e76 0x1b1406a86870062 0x4c00080070006 0x49aa003c8791142) (w 0x1c00984310cd6 0x26e46a7815a8063 0x2282021c5911516 0xc44f40318062)))))))) (q (q (q (q (q (q (q (w 0x1b4c88b8c8080c7 0xddc2c384a3068e 0x457c3d082f3197e 0xb443a084df00ca) (w 0x15f41e280658002 0x227445482d121b2 0x17243c585f700c6 0xe6c5078c7901aa)) (q (w 0x1c1dc80130062 0x160028b4a800f 0x1c009c00107a1 0xc61168126800f) (w 0x4a8a003c00710f1 0x1e00380698006 0x9d42c884ad06ed 0xf0c68b85cf0002))) (q (q (w 0x1ae0e3839b13a2 0x115203ec00700c6 0x20d444d40838006 0x18c2c88085915a) (w 0x426d800300fa 0x439780048113 0x136c2808089010a 0x4001807d00c6)) (q (w 0x268c55d89da800b 0x403e85870106 0xa047b4876c8107 0x22b43978b4b010b) (w 0x226000808300c6 0x11ca047c07d1135 0x1bbc8ab86b925f2 0x99c06484c708fe)))) (q (q (q (w 0x278a048ccd50baa 0x1204396921d036a 0x1ce404880010ef2 0x37c240826f0e5a) (w 0x20d41738779041e 0x20c0448687011e 0xc0038063000a 0x2144bb40058002)) (q (w 0xc4568b510e5e 0x33c0b940838002 0x16c046804908ba 0x1c7c116901504ae) (w 0x2272024c00109b6 0x22543d9898f0a7e 0x9bc16f8049001e 0x1c54187830d1c3a))) (q (q (w 0xca45e881010e1e 0x161c4d1889b0662 0x12600084db00f2 0x40544548679114d) (w 0x14f429c83df0b0a 0x48741988af10202 0x136c65680491136 0x5a440b40498002)) (q (w 0x1a842528ef280b7 0x2162fb8ca512fe 0x4c410686a92035 0x434c29a806102de) (w 0x16242c3807509be 0x172c02d8c8a80c3 0x229c4bf8085094a 0x2284030889d12d6))))) (q (q (q (q (w 0x16242c789a31152 0x16e00080790e82 0x30d4066804b0469 0x18f426184b70d76) (w 0x32944bf89a70ae2 0x25ac44e88a70be6 0x427c00080791142 0x32b444a885d22c2)) (q (w 0x12402d88a91bfe 0x1f400280630106 0x2a9c2724005800e 0x71c51983630002) (w 0x1e000872f09b6 0x71c519836f0079 0x1cac03c8fe2807b 0x13bc00190411142))) (q (q (w 0x12e61881a68093 0x13bc0248e2f122e 0x1caa024c8ad0006 0xc329804b1fc6) (w 0xc71789168097 0x25ba02dc04b115a 0x22b40168fe1006e 0x1e4450804b0092)) (q (w 0x18a024c00500b6 0x33fa025c0050c82 0x1a4450405b870e 0x143268c3100c3) (w 0x1f68a588a080d3 0x25bc48b83b900f2 0xc024874100d2 0x2282024c0050b92)))) (q (q (q (w 0x23bc7f1862525b2 0x1a622091270006 0x1a403c895f1141 0xcc2034c049000a) (w 0x38bc45640838e66 0x1a600280690006 0x18c3268591000d 0x1a444d8063007a)) (q (w 0x14024864d1b96 0xc04140079152 0x1914450403d8002 0xb4820803700f2) (w 0x1e445080070d8a 0xf201bc00500c6 0x12600084db09de 0x1a643c80370025))) (q (q (w 0x25dc041c0011651 0xd8c44d802108aa 0xc27784db0092 0x1401b804b0002) (w 0x229c82288a08043 0xd42024c02d2082 0x1dd43cb404b8316 0x2172042c001121a)) (q (w 0x22541418775178e 0x164444e84551652 0x458424a40898002 0x40444a8ae1115a) (w 0x2a6420a841b225e 0x33dc0448dff010a 0x124001889b0d46 0x229c6d5800100c6)))))) (q (q (q (q (q (w 0x1c0028021005a 0x493a002c03700d2 0x37c13786b70e76 0x361400188ad0eee) (w 0x419440078002 0xde000832c8043 0xcc2024c001065d 0x408d40698002)) (q (w 0x226000811c810b 0xc32046c001061d 0x41bf408f8002 0x24e00082128123) (w 0x2652050c0012439 0x486440a98002 0x2de0008aca8163 0x299205dc00115a5))) (q (q (w 0x457f40c18002 0x31e00083768187 0x4a2a064c0011301 0x446540cd8002) (w 0x3460008858819f 0x2e7a069c0011731 0x45dd40d78002 0x3960008bbc81c7)) (q (w 0x2722073c001054d 0x467040e98002 0x3b60008be681d7 0x2fe2077c00117e1) (w 0x47b440f38002 0x3de000886e81eb 0x73207cc00113c1 0x46e040fb8002)))) (q (q (q (w 0x40e000829281ff 0xab2083c0011461 0x482f41098002 0x44e0008d36821b) (w 0xc4208ac00102f1 0x46c241178002 0x4760008d7a8237 0x48208fc0011561)) (q (w 0x405741218002 0x48e0008a54815f 0x255a092c0011375 0x40d641298002) (w 0x4b600085848257 0x2a099c00109b5 0x4088400b8002 0x4d600083588223))) (q (q (w 0x131209cc0010791 0x4103413b8002 0x5060008202827f 0x16020a1c0010d31) (w 0x412941478002 0x52e000873a8293 0xbb20a6c0010d79 0x4195414f8002)) (q (w 0x55600081fc82a7 0x21d20abc00110b5 0x41c9415b8002 0x58600088dc82bb) (w 0x11a000c0011215 0x4cc0a3850f1d82 0x304039803082c7 0x4cc0a3803d008e))))) (q (q (q (q (w 0x2b5438885688063 0x15c001816301da 0x11c039812700a6 0x228c80e8133028e) (w 0x9842f3808f006e 0xc0a3804700e6 0x14040998619000a 0x14451403790f2)) (q (w 0x2c754889a808f 0xde4548879006e 0x1adc3b580c11801 0x1a1c0a58f990d42) (w 0x1c45340538006 0x46c91d8108800f 0x1c49e40578006 0x228406f862d00ae))) (q (q (w 0x22b403c86870eee 0x33b40498406800f 0x18e40a885bd1b06 0x1a02bc71d0af2) (w 0x18c01b8047137e 0xd040978e3c80e7 0x18bc344821b08f6 0xeb44dc86a10212)) (q (w 0x15e438e80571166 0x1cc47b85f30c72 0x2c01b80070006 0x1e4450804700c6) (w 0xf2003c87900c6 0x67c80a80510eae 0x1c45440378266 0xe9407a801c800f)))) (q (q (q (w 0xc240b09056803b 0xf619d83410dfe 0xa647cf827901d5 0x86c11a8a41048a) (w 0x424817862f0cda 0x1c7431c85f30006 0x474427a812a80a3 0x4cc3bb80a5026e)) (q (w 0x11c45680578a02 0xacc1374063937e 0x37c1778d470176 0x390c49f80738eee) (w 0x229c02988ac8127 0x26fc75480930736 0x14e030804700c6 0x374031c1231135))) (q (q (w 0x11c0298057115a 0x231404f88b280af 0x1ce03988fc8127 0x79449f8d9b1189) (w 0x1ce7218073013e 0x2962c391690bd5 0x226c2838783021a 0x229c7c5894b0756)) (q (w 0x11c00280731c86 0x1ce003805700a6 0x20c1ec838f20d1 0x27c0ed88b90582) (w 0x88c58180931136 0x14c02391bb0c32 0xc5c47640bb800e 0x22b206fc8f711fa))))))) (q (q (q (q (q (q (w 0x2ec06f80ed813e 0x1cc02b8053008e 0x7c47f40bb800e 0xf200fc0030bee) (w 0x411c2788273003a 0x88c03a8c091b92 0x14c2fb801f113a 0x2ec003805700e6)) (q (w 0x14435089aa803b 0xf6039889c803f 0x229c01e8075003d 0x14c02b80bb003a) (w 0x1e4548061000e 0x4342ca858d12c5 0x1c90a8914803b 0x3c401b401f8006))) (q (q (w 0xc4428119003e 0x22b402380070d8a 0x58c90a888c803f 0x11c04f800701e6) (w 0x14690a88ec807b 0x210436786850a6d 0x27743cc84d507c2 0x1bdc39a8415044e)) (q (w 0xb344ae8f7d06e6 0x14e35191490736 0xeb404981511339 0x220401881490ede) (w 0x17dc351805100a6 0x22b401e8047013e 0x229c002801f000e 0x30418080488063)))) (q (q (q (w 0x18bc10d822f1492 0x220400881390d42 0x29d401b83df0816 0x3c480a812d15aa) (w 0xc01885f30e3a 0x27c09980070d8a 0x7e00f8047115a 0x58c44686a31356)) (q (w 0x1a018c007008e 0x308c5bb40378bae 0xeb44598a0d03aa 0x1e1c01b88f713e2) (w 0x1c843a080470016 0x7c43c80070d8a 0x55a018c07f0062 0x7c3a0803101e2))) (q (q (w 0x11c00386c50006 0xc6076889a803f 0xde00380470166 0x11a01ed215000d) (w 0xf601e80318062 0x229c01e8dab000d 0x9bc0478048807b 0x22d40ec82e10182)) (q (w 0x1a5416a81b910ce 0x11c00388ed121a 0x102c013849b15aa 0x4b409986110932) (w 0x3dc458140518006 0x86c52b40538cba 0x15e38e86a10c5e 0xb344b391492161))))) (q (q (q (q (w 0x15e1cd8d6500ae 0xb84137808f01cd 0x23f443281d90d2a 0x393402980570126) (w 0x2b5438e801f00a2 0x126c1ef866d02b6 0x126420580270022 0x3c400181330c22)) (q (w 0x4b400386c5008e 0x7e01e85f3202a 0x163471a8f250675 0x26fc54588ef0b2a) (w 0x86c003872f0006 0x9c4081922f0602 0x7c3a0869d04d2 0x1844096866d0932))) (q (q (w 0x3c480a8ad502b6 0x4cc01e85f30e3a 0x11c00386c50006 0x9e078889c803f) (w 0xf600386c5008e 0x319429b8a0f0a25 0x31c3d084d50892 0x1b444f86ab0d52)) (q (w 0x9e412182490442 0x14cc84886ab018e 0xb441cd800321b2 0xdc01e801f000e) (w 0x8746b991a8806f 0x132c868403d8736 0xc601b803080a3 0x73c9298b071849)))) (q (q (q (w 0xb143f440378f96 0xcdc0b840538596 0x1f2439a81cf0e02 0x13543ca8c65102e) (w 0x8743f492bf03de 0x1448438ac90442 0x32b401b807500a6 0x15e0988d1e80a3)) (q (w 0x22aa036c9bf0061 0x2f7400f4073805a 0x20ac028407f800e 0x15c4a483a5006e) (w 0x9c03f403780ea 0x9e00386c5008e 0x14c3808333048d 0x15bc3e387cb1052))) (q (q (w 0x1cbc264810d039e 0x25241d2882d074a 0x13245508dc91296 0x22142af8075010e) (w 0xc2fb88ef0016 0x1c84036872f000a 0x1fc30c801f0062 0x3f5a001c027000e)) (q (w 0x21945d681511b06 0x2c7d487871166 0x1c8438e894b10f2 0x252c01b86c50e82) (w 0x186401380030abe 0x142fb872100fe 0x1c0188047003e 0x2dfc49e400380da)))))) (q (q (q (q (q (w 0x1cc03f400591ee 0x21ea001c0610006 0x2d22003c88118f2 0x226c44a80d70b0e) (w 0x1e45188a1000e 0x1c47783151221 0xac65688b2800f 0x2384479401f800e)) (q (w 0x321a003c007003e 0x214083805b01a6 0x34200bc0171d5e 0x3c346ab80330e12) (w 0x48405b800102a2 0x21e4000c0030a4a 0x190c04c89f2803f 0x9e38e8033085a))) (q (q (w 0xd24450801f113d 0x1e451889b000e 0x2740a681350159 0x452200fc3670006) (w 0x1db2018c0c71332 0x2a92019c5870aba 0xc4524047929e 0x3bc3a9801e80a3)) (q (w 0x345c36d8030803f 0xf0c25c8d791aea 0xf9c1cd8a0f078a 0x4044a790ac8063) (w 0x6d4221809702f6 0x14400f889d0062 0x25240a8839b0a62 0x22a4003802b0736)))) (q (q (q (w 0x9c453401f90f2 0x8fc768402790ba 0xcc834845306c6 0xc4023839b0b96) (w 0x9c028889d07ce 0x22a445690090736 0xac01789bf10f2 0x1f3a00fc01f000e)) (q (w 0x9f40aa8f730f6a 0x29fc69286ff0a36 0x9e1f385370a7a 0xf9c2c3855d1379) (w 0x7e00f88a2805f 0x40403b8015170d 0x3e240bd803b0f4a 0x9c571809718ce))) (q (q (w 0x137c452885d07ce 0x5448bd80ef113a 0x47f42be8c790056 0x49ea00ac0030736) (w 0x1a5c2d7402785a2 0x159412a87610ebe 0x5442208c9b1506 0x194482402b8006)) (q (w 0x38408840318006 0x2b8c01d8ff725c6 0x334c1f3915f0f42 0xc444e84df07d6) (w 0xd8c45680270056 0x436401c8043078a 0x1e2c298801505a2 0x7c2be8c790d8a))))) (q (q (q (q (w 0x21e4003839b141e 0x1ac45140159146 0x363a003c007002a 0x129c7cf91490c3e) (w 0x1ebc0638aad02e6 0xf0c25c8b071a2e 0xf9c1cd8cd113a2 0x2284003889a802b)) (q (w 0x28417b91c2800f 0x9e0a0898e803f 0x1a2015c03f003e 0x22b2018c00f027e) (w 0x5042504017802e 0x1984019c3b3131e 0x217417a805907a6 0xee401a805f22c2))) (q (q (w 0xc201cc003113a 0x22b40158039022e 0x61c00b808301f2 0x5e44f80070052) (w 0x42dc045907307a9 0x229c25685ef07b6 0xc452872f2472 0x3c04681528057)) (q (w 0x1cbc069802b022e 0x53c053402b8a4a 0x1e1406d86e50a0a 0xbd405580810686) (w 0x17c8b0885d023e 0x261dc8009006a 0x12a018c0f90061 0x3c944ee87c519a2)))) (q (q (q (w 0x19f41ef8f0f08e6 0xa642c5859301ee 0xd8c058874b1482 0x227400481170062) (w 0x149439788a50056 0xc3a08187033a 0x1c0148017113e 0x33401440099146)) (q (w 0x21e2015c007002f 0xac0044031819a 0xca004c8a30006 0xae17b801f06ce) (w 0xce1558db9237d 0xbd440f802707a5 0xd60148006804f 0xe614080f51291))) (q (q (w 0xfe39785911696 0x19cc8a481c50065 0xce35184f3235a 0xca01fc03f1159) (w 0x22a402888a70bde 0xae22083b90056 0x263c34786911ffd 0x28417b8779003e)) (q (w 0x21748b080268067 0xcc45483b91d62 0xfc050802b0a52 0x14c401a8007030e) (w 0x1ef401040278012 0x7c4c781410d1e 0x42b200fc0a10ef2 0x2dd437d8e351b1e))))))))) (q (q (q (q (q (q (q (w 0xec3ea80ff0aba 0x2b8c22983e90b0e 0x22a41f3811d09be 0x284028801f113a) (w 0xd40138187007e 0x2645180070012 0x7e1f6867114fd 0x25da00bc003002d)) (q (w 0x228a010c72f0072 0x15c6884017802e 0x5a40e7806f1ebe 0x9e23988170f9a) (w 0xae1f88a8d2181 0x22840048017000d 0x1f44508345000f 0x248444e4009800e))) (q (q (w 0xce00388a1002f 0x174c0da823b1c9d 0x22a426f8c310292 0xcc43c871b0702) (w 0xce00380091142 0x71c4548d77002d 0xcc450871b0702 0x228c44d80070012)) (q (w 0x5e26087248013 0xce8018d5f0779 0x203438d80171151 0x1c71980070012) (w 0x30c2004c8a10012 0x5e00389df1c52 0x11457a80cd111d 0x449c38d8009002e)))) (q (q (q (w 0x5e44e8003000e 0x406b8d5f1e0d 0x1c00480330062 0x11401840018006) (w 0x1c00480010006 0x22a2000c0170882 0x1c38d87290cb2 0x3940074017913a)) (q (w 0x225442e917d1c0e 0x11540518b492012 0x30c411c89df0ee2 0x226c0018441005a) (w 0xcc00180308067 0x40038009002e 0xc00480cd0052 0x2b1447340019146))) (q (q (w 0x178200bc0030d46 0x44c0da8017147a 0xb446a8c310472 0x1c00480030d8a) (w 0xc00480cd0002 0x57464285e0802f 0x5c00183b9019a 0x5e0008009000e)) (q (w 0x24a40008c850011 0x1c01680171256 0x352000c8a10006 0xc49b88f5239a) (w 0x260628000800f 0x1544799839b0081 0x5e45680090002 0xe9483990970219))))) (q (q (q (q (w 0x17bc4a489ab07b6 0x40038017137e 0xe6c2889290800f 0x42a88f33122a) (w 0x1e445680070012 0x48ac4a040078002 0x43bc00088ad000e 0x400d88aa800f)) (q (w 0x3a43ac80a8802f 0x195427d872b0e0e 0x22b435888a88063 0x22b2003d0ef000e) (w 0x43bc00b40098012 0xa2c0648216802f 0x13400340338e0e 0xa2003c89b002e))) (q (q (w 0x1c004800100e2 0x1e400d8918806b 0xd6a01cc0350002 0xd401c80710016) (w 0x229a01ac0070002 0x4f4893802d16d6 0x400380350052 0x23d490a8932800f)) (q (w 0xc201ac003005a 0x27c400340318242 0xe601688a70736 0xe4440803111c5) (w 0x1c3628001115a 0xc60d78017005a 0xb40038cf10069 0x220a018c031002e)))) (q (q (q (w 0xd639584fb0286 0x11047a181431119 0xcc0744039805a 0x4840a187270252) (w 0xb401c803511aa 0x41142ee40338006 0xcc4df88f711c6 0x1e2400b802d0002)) (q (w 0x1c36280310e82 0x286490a88ee8063 0x1c00b8721034e 0x5e01880010aa2) (w 0x2843ba80c31bf1 0x1c3628009115a 0x2172004c003002e 0x2e40c38ff9023e))) (q (q (w 0x1b143a08785027a 0x1c00b80090052 0x1aa403d40318002 0x3404589ab0b16) (w 0x41cc2fa400da08a 0x155c5458e350df6 0xe94006866f0e5e 0xee409e80311292)) (q (w 0x1c00b80090052 0x1c004827f0002 0x645180012546 0x141c1b381591cc5) (w 0x1e001826d0eee 0x2a142f5875305e1 0x3cc2004d1d108f6 0x1ddc0d188af0ea6)))))) (q (q (q (q (q (w 0x11ec765800e801b 0x644178814d026a 0x47443d5400f8eee 0x6d40de8baf10ba) (w 0x1ddc00783630786 0x3e000839b1152 0x1ddc0c887df1129 0x2edc30640178002)) (q (w 0x7540a880e30306 0xc60a2847a8053 0xa400780171181 0x3e45688790002) (w 0x2f48e8851710b9 0x5e3bb8bfb114e 0x22019c7df117d 0x64400b8033017a))) (q (q (w 0x475488a90eee 0x474473240098736 0x21e200bc1d9159a 0x2284456800f0012) (w 0x43bb8c3c8013 0x264df8008801f 0x47443ad84f51511 0x30417480c10eee)) (q (w 0x21e400480128067 0x1e00388ac8013 0x16ec2db80311189 0x41b380070b7a) (w 0x22b2003c0090372 0x361cd8001001a 0xbe4826866d001d 0x45dc2c380330a1a)))) (q (q (q (w 0x22b444e8015069a 0x4003800d113e 0xe6c028800902be 0x16f43218018800f) (w 0x3672006c379127e 0x13c321842d028a 0x229c00180010a0e 0x240af8ea9001a)) (q (w 0x3600080070772 0x9b40b685bd1169 0x475488a7115a 0x2c3463f9288801f) (w 0x3648608a490682 0x561cd85ef0446 0x660e182cf13a1 0x129c6968a0f09d5))) (q (q (w 0x30a403a8d130063 0xe6c00085c9121a 0x5a019c00300a2 0x5e45a88670b7a) (w 0x1d468983e70061 0x229c00c8033002e 0x32b4007889f002a 0x42e48007001a)) (q (w 0x26fc1cd80510012 0x3602e8000800f 0x24c007c1e51135 0x40038009195a) (w 0x1e0c0528020802b 0x428385c91166 0x3c0004017995a 0x1c0048015002e))))) (q (q (q (q (w 0x32b40318092801f 0x2600380090002 0x32c4a483a50e19 0x562f790730e5e) (w 0x226c3c1816b113d 0x1c004894b112a 0x48c45a40178002 0x5400e401991da)) (q (w 0xf9c85e83ab0bbe 0x252c00080191292 0x3c004801700a2 0x1e45488a1000e) (w 0x2e040838dc51cb9 0x14942de868b19da 0x36b47e490108013 0x43a444a400f9a52))) (q (q (w 0x4b640034015800e 0x18c6478006802f 0x45442340198002 0x61470980ef02fe) (w 0x21e4001812103aa 0x154480e8001002a 0x21e2003c017000e 0x1c00c40138026)) (q (w 0x7c436b40079152 0xf486c8533018e 0x5602880070742 0x38c092866903bd) (w 0x68c623918b10ba 0x21e400a8001000e 0x3f200ac895115a 0x1c5401280490122)))) (q (q (q (w 0x2242a68183017e 0x1c7467684391362 0x283475488a70046 0x16f40ea802902a2) (w 0x40d188790002 0x564df8015115a 0x26c216852908d1 0x1c00080b30a12)) (q (w 0x1540dc885e802f 0xb5400080b3002e 0x1b1405a4017800e 0x2cc0034019800e) (w 0x14dc3fc91d2803b 0xd8c2cf802f003e 0xd0200fc3e7000e 0x114c01d81651fca))) (q (q (w 0xf9c66883e90896 0x1b3456e912c8043 0xf0416380210d96 0x22741f3801f0786) (w 0x7430c8019113e 0x1441cd88ad002e 0x33a00bc007002a 0x22542de8ced1452)) (q (w 0x227a00cc001085a 0x6444e8067003e 0x419486c8363114e 0xe6c75488ad00a2) (w 0xb4436280010b92 0x26fc00a8017000e 0x5e6d58006802b 0x226c00ac0151141))))))) (q (q (q (q (w 0x7600080ed0033 0x4ec613401f802e 0x2540078b850b76 0x154216810f0e62) (w 0x1c362871d0a52 0x2e00588a70002 0x444f800901b9 0x3e00e801f114e)) (q (w 0x2c00780af1139 0x1c3378a4106c6 0x7400f801900a2 0x3e4b580068017) (w 0x2a2c08283ab01f5 0x1fcc008858712ee 0x15940ed8ced025e 0x10b44a585e5117a))) (q (q (w 0x23d400e80071f9e 0x3c4998001002a 0x252c45e40118006 0x400e89130012) (w 0x32b401b40098006 0x4448283a90012 0x17240ae800f1266 0x5400386c50002)) (q (w 0x26001800b003a 0xaa007c0150025 0x32b484180270216 0x5400085c90d4e) (w 0x74397866f1c6a 0xb2c1244011800e 0x1d44a480f503e2 0x332c008800d113a)))) (q (q (q (w 0x740058009001e 0x2dfc47a4009800e 0x22aa001c003126e 0x3214002400d96fe) (w 0x400188fb005a 0x2c000800d000e 0xe45080150012 0xe6c4a480058036)) (q (w 0x3ac242859e8013 0x403c85c9105a 0x19bc3978f8f1c6a 0xd1c0038003000a) (w 0x2904004813d25e6 0xc00280070cde 0x22ac00480510026 0x1e482788ac800b))) (w 0x5c00280030002 0x2802d114e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u27 := (R (R (R Z3945 u14 14) u78 78) u91 91)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z908 u17 17),Z1754,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z173,Z3925,Z173,Z173⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R Z2776 u53 53)⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,Z1235,Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z615 u92 92) u108 108),Z1537,(R u101 Z2317 101),Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z944 27),(R Z1787 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z189,(R (R Z3951 u14 14) u78 78),Z189,Z189⟩,(R u21 Z1140 21),(R u101 Z1941 101),Z2806⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2083 57),Z3052⟩,⟨Z730,(R u63 Z1563 63),Z2356,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1001,Z1818,Z2678⟩,⟨⟨Z367,Z3977,Z367,Z367⟩,Z1182,(R u101 Z1999 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u27 Z528 27),Z4162,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2150,Z3158⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2421,Z3445⟩⟩,⟨⟨⟨Z149,Z3900,Z149,Z149⟩,(R Z1041 u92 92),(R Z1865 u108 108),Z2694⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,Z2029,Z2900⟩,⟨Z566,Z1496,Z2215,(R Z3207 u122 122)⟩,⟨Z822,Z1723,(R Z2482 u108 108),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,Z1758,Z2580⟩,⟨⟨Z177,Z3931,Z177,Z177⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2791⟩,⟨⟨Z473,Z4110,Z473,Z473⟩,(R u57 (R u27 Z1248 27) 57),Z2055,(R u121 Z2938 121)⟩,⟨(R (R Z639 u5 5) u14 14),(R Z1547 u78 78),Z2330,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z956 27),Z1797,Z2621⟩,⟨⟨(R Z326 u5 5),(R (R Z3957 u14 14) u78 78),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u63 Z2814 63)⟩,⟨⟨(R Z508 u78 78),Z4133,(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2100 121),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z753,(R u27 Z1570 27),Z2367,Z3378⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1831,Z2682⟩,⟨⟨(R Z375 u136 136),Z4019,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1193,Z2016,Z2863⟩,⟨Z534,(R u21 Z1456 21),(R (R Z2166 u108 108) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z797,Z1635,Z2435,Z3471⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,(R u85 Z1060 85),(R Z1869 u108 108),Z2698⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2034,Z2906⟩,⟨(R (R Z586 u28 28) u140 140),Z1507,(R Z2220 u108 108),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z827 u78 78),Z1727,(R Z2486 u108 108),Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,Z928,Z1765,(R Z2589 u122 122)⟩,⟨⟨Z181,Z3937,Z181,Z181⟩,(R u85 Z1110 85),(R u101 Z1933 101),Z2795⟩,⟨⟨(R Z480 u14 14),Z4115,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u121 Z1280 121),Z2060,(R u121 Z2942 121)⟩,⟨Z657,(R u27 Z1554 27),Z2341,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1801,Z2643⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R u85 Z1158 85),(R (R Z1983 u47 47) u167 167),(R u63 Z2826 63)⟩,⟨⟨(R u27 Z515 27),Z4139,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1340 u92 92) u122 122),Z2117,(R u57 Z3111 57)⟩,⟨Z774,Z1582,(R Z2378 u78 78),Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2686⟩,⟨⟨Z399,Z4025,Z399,Z399⟩,Z1200,Z2021,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z545,(R Z1470 u157 157),Z2170,Z3187⟩,⟨Z808,Z1648,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨Z159,Z3911,Z159,Z159⟩,Z1076,(R u37 Z1879 37),Z2765⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,Z2043,Z2910⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1518,(R u37 Z2284 37),Z3301⟩,⟨Z896,Z1732,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z934 u81 81),Z1774,Z2594⟩,⟨⟨Z185,(R (R Z3944 u14 14) u78 78),Z185,Z185⟩,Z1129,(R u101 Z1937 101),(R Z2801 u117 117)⟩,⟨⟨Z489,Z4121,Z489,Z489⟩,Z1305,(R u57 Z2070 57),(R u121 Z3027 121)⟩,⟨(R (R Z668 u69 69) u78 78),(R u27 Z1559 27),(R Z2352 u14 14),Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,Z1811,Z2674⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z2842⟩,⟨⟨(R u27 Z520 27),Z4146,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u27 Z1358 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z783,Z1606,Z2412,Z3425⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R Z1037 u92 92),Z1850,Z2690⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,Z1204,Z2025,Z2888⟩,⟨(R Z559 u91 91),(R u85 Z1487 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3200⟩,⟨Z812,Z1656,Z2465,Z3500⟩⟩,⟨⟨⟨Z163,(R (R Z3918 u14 14) u78 78),Z163,Z163⟩,(R u21 Z1081 21),(R u101 Z1895 101),Z2769⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,Z2047,(R u57 Z2925 57)⟩,⟨Z596,(R Z1526 u14 14),(R u101 Z2310 101),Z3305⟩,⟨Z901,Z1749,Z2548,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,Z920,Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z174,Z3928,Z174,Z174⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R Z2777 u53 53)⟩,⟨⟨Z462,Z4105,Z462,Z462⟩,(R u57 (R u27 Z1239 27) 57),Z2052,(R u121 Z2935 121)⟩,⟨(R (R Z616 u92 92) u108 108),Z1539,(R u101 Z2320 101),Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z945 27),(R Z1788 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z190,(R (R Z3952 u14 14) u78 78),Z190,Z190⟩,(R u21 Z1141 21),Z1957,(R u63 Z2811 63)⟩,⟨⟨Z505,Z4129,Z505,Z505⟩,Z1319,(R Z2086 u33 33),(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R Z747 u47 47) u143 143),(R u27 Z1565 27),Z2358,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1819,Z2679⟩,⟨⟨Z370,Z3978,Z370,Z370⟩,Z1187,(R u101 Z2000 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u27 Z529 27),Z4163,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1447,Z2152,Z3166⟩,⟨Z794,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2426,Z3447⟩⟩,⟨⟨⟨Z150,Z3901,Z150,Z150⟩,(R u21 Z1046 21),(R Z1866 u108 108),Z2695⟩,⟨⟨(R u1 Z411 1),Z4041,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2030,Z2901⟩,⟨Z567,Z1500,(R Z2217 u108 108),(R Z3209 u122 122)⟩,⟨Z823,Z1724,(R Z2483 u108 108),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R Z1760 u97 97),Z2583⟩,⟨⟨Z178,Z3932,Z178,Z178⟩,(R u85 Z1107 85),(R u37 Z1914 37),Z2792⟩,⟨⟨Z474,Z4111,Z474,Z474⟩,(R u57 (R u27 Z1251 27) 57),Z2056,(R u121 Z2939 121)⟩,⟨(R (R Z640 u5 5) u14 14),(R Z1550 u78 78),Z2332,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z959 u17 17),Z1798,Z2630⟩,⟨⟨Z331,(R (R Z3958 u14 14) u78 78),Z331,Z331⟩,(R Z1154 u151 151),(R u37 Z1970 37),(R u63 Z2815 63)⟩,⟨⟨(R Z510 u78 78),Z4134,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z771,(R u63 (R u27 Z1571 27) 63),Z2369,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨(R Z376 u136 136),Z4022,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1195,Z2017,Z2869⟩,⟨Z539,(R u21 Z1458 21),(R (R Z2167 u108 108) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z798 u14 14),Z1640,Z2450,Z3473⟩⟩,⟨⟨⟨Z156,Z3908,Z156,Z156⟩,(R u85 Z1062 85),(R Z1870 u108 108),Z2699⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1219,Z2035,Z2907⟩,⟨(R (R Z587 u44 44) u140 140),Z1511,(R Z2221 u108 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z883,Z1728,(R Z2487 u108 108),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,Z929,Z1770,(R Z2591 u122 122)⟩,⟨⟨Z182,Z3938,Z182,Z182⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2796⟩,⟨⟨(R Z481 u14 14),Z4116,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R Z1282 u81 81) u91 91),Z2061,(R u121 Z2943 121)⟩,⟨Z660,Z1556,Z2343,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,Z1808,Z2644⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R Z2829 u53 53)⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,(R u27 Z1352 27),Z2124,(R u57 Z3112 57)⟩,⟨Z775,Z1587,(R Z2379 u78 78),Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1031,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2687⟩,⟨⟨Z400,Z4026,Z400,Z400⟩,Z1201,Z2022,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z547,(R u85 Z1475 85),Z2185,Z3193⟩,⟨Z809,(R Z1653 u92 92),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨Z160,Z3914,Z160,Z160⟩,(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2766⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,Z2044,Z2911⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1521 u14 14),(R u37 Z2285 37),Z3302⟩,⟨Z897,(R Z1734 u33 33),(R u121 Z2516 121),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1775,Z2606⟩,⟨⟨Z186,(R (R Z3946 u14 14) u78 78),Z186,Z186⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R Z2802 u117 117)⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z3028 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u63 (R u27 Z1560 27) 63),(R Z2353 u14 14),Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,(R Z1813 u97 97),Z2675⟩,⟨⟨Z346,Z3972,Z346,Z346⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z2851⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z784,Z1609,Z2413,Z3427⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z1038,Z1851,Z2691⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1205,Z2026,Z2897⟩,⟨(R Z562 u91 91),(R u85 Z1488 85),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3204⟩,⟨Z813,(R Z1657 u92 92),Z2471,Z3501⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,(R u21 Z1082 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2770⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,Z2048,(R u57 Z2926 57)⟩,⟨(R Z612 u92 92),Z1527,(R u101 Z2311 101),Z3306⟩,⟨Z903,Z1750,Z2551,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,Z1756,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z175,Z3929,Z175,Z175⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R Z2778 u53 53)⟩,⟨⟨Z463,Z4106,Z463,Z463⟩,(R u57 Z1242 57),Z2053,(R u121 Z2936 121)⟩,⟨(R (R Z617 u92 92) u108 108),Z1541,Z2325,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z953 27),(R Z1791 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z3953 u14 14) u78 78),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1142 21),Z1958,Z2812⟩,⟨⟨(R Z506 u78 78),Z4130,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1320,(R u121 Z2093 121),(R (R Z3100 u92 92) u122 122)⟩,⟨Z751,(R u63 (R u27 Z1566 27) 63),Z2361,Z3359⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1822,Z2680⟩,⟨⟨Z371,Z3979,Z371,Z371⟩,Z1189,Z2009,Z2859⟩,⟨(R u27 Z531 27),(R u21 Z1449 21),Z2161,Z3178⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2432 u127 127),Z3449⟩⟩,⟨⟨⟨Z151,Z3903,Z151,Z151⟩,(R u21 Z1050 21),Z1867,Z2696⟩,⟨⟨(R u1 Z415 1),Z4042,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,Z2031,Z2902⟩,⟨Z570,Z1501,(R Z2218 u108 108),(R Z3210 u122 122)⟩,⟨(R Z824 u78 78),Z1725,(R Z2484 u108 108),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R Z1761 u97 97),Z2586⟩,⟨⟨Z179,Z3933,Z179,Z179⟩,(R u85 Z1108 85),(R Z1931 u166 166),Z2793⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,(R u121 Z1268 121),Z2057,(R u121 Z2940 121)⟩,⟨(R (R Z642 u5 5) u14 14),(R Z1551 u78 78),Z2335,Z3316⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,Z1799,Z2641⟩,⟨⟨Z332,(R (R Z3959 u14 14) u78 78),Z332,Z332⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R u63 Z2823 63)⟩,⟨⟨(R Z511 u78 78),Z4137,(R Z511 u78 78),(R Z511 u78 78)⟩,(R (R Z1338 u92 92) u122 122),(R u121 Z2106 121),Z3105⟩,⟨Z772,(R u63 (R u27 Z1572 27) 63),Z2372,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1018,(R (R Z1840 u44 44) u164 164),Z2684⟩,⟨⟨(R Z377 u136 136),Z4023,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1197,Z2019,Z2875⟩,⟨Z542,(R u21 Z1461 21),(R Z2168 u122 122),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z800 u14 14),Z1646,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3475⟩⟩,⟨⟨⟨Z157,Z3909,Z157,Z157⟩,(R u85 Z1066 85),(R u37 Z1873 37),Z2753⟩,⟨⟨(R Z429 u137 137),Z4067,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1221,Z2036,Z2908⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1513,Z2222,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z894,Z1729,Z2488,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z930 u81 81),Z1771,(R Z2592 u122 122)⟩,⟨⟨Z183,(R (R Z3940 u14 14) u78 78),Z183,Z183⟩,(R u85 Z1112 85),(R u101 Z1935 101),Z2797⟩,⟨⟨(R Z484 u14 14),Z4117,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1288,Z2064,(R u121 Z2944 121)⟩,⟨(R (R Z665 u69 69) u78 78),(R u63 Z1557 63),Z2346,Z3321⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R (R Z983 u81 81) u91 91),Z1809,Z2645⟩,⟨⟨Z336,Z3969,Z336,Z336⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z2838⟩,⟨⟨(R u27 Z518 27),Z4144,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1353 27),Z2135,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z777,(R (R Z1601 u91 91) u127 127),(R Z2381 u78 78),Z3422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1034,Z1845,Z2688⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,Z1202,Z2023,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z551,(R u85 Z1481 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3198⟩,⟨Z810,(R Z1654 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,(R u21 Z1078 21),(R u101 Z1889 101),Z2767⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2045,(R u57 Z2923 57)⟩,⟨Z592,(R Z1524 u14 14),(R (R Z2299 u47 47) u173 173),Z3303⟩,⟨Z898,(R Z1735 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z941 27),Z1782,Z2610⟩,⟨⟨Z187,(R (R Z3949 u14 14) u78 78),Z187,Z187⟩,(R u21 Z1131 21),(R u101 Z1939 101),(R Z2803 u117 117)⟩,⟨⟨Z499,Z4124,Z499,Z499⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨Z724,Z1561,(R Z2354 u14 14),Z3326⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,Z992,(R Z1814 u97 97),Z2676⟩,⟨⟨(R Z347 u69 69),Z3973,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u27 Z522 27),Z4151,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z785,Z1614,Z2415,Z3428⟩⟩,⟨⟨⟨Z146,(R (R Z3896 u14 14) u78 78),Z146,Z146⟩,(R Z1039 u92 92),Z1854,Z2692⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,Z1206,Z2027,Z2898⟩,⟨(R Z564 u91 91),(R u85 Z1490 85),Z2213,(R Z3205 u122 122)⟩,⟨Z820,(R Z1658 u92 92),Z2475,Z3505⟩⟩,⟨⟨⟨Z165,Z3922,Z165,Z165⟩,(R u21 Z1083 21),Z1905,Z2771⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,Z2049,(R u57 Z2927 57)⟩,⟨(R Z613 u108 108),Z1530,(R u101 Z2313 101),Z3307⟩,⟨(R Z904 u17 17),Z1752,Z2560,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3639,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z923,Z1757,Z2579⟩,⟨⟨Z176,Z3930,Z176,Z176⟩,(R u85 Z1105 85),(R u37 Z1911 37),Z2790⟩,⟨⟨Z469,Z4107,Z469,Z469⟩,(R u57 Z1245 57),Z2054,(R u121 Z2937 121)⟩,⟨Z618,Z1544,Z2329,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z954 27),Z1796,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z3954 u14 14) u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1143 21),(R u37 Z1959 37),Z2813⟩,⟨⟨(R Z507 u78 78),Z4131,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1331,(R u121 Z2096 121),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z752,(R u63 Z1569 63),Z2366,Z3376⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1825,Z2681⟩,⟨⟨Z373,Z4017,Z373,Z373⟩,Z1191,Z2011,Z2862⟩,⟨(R u27 Z532 27),(R u21 Z1452 21),(R (R Z2164 u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2434 u127 127),Z3470⟩⟩,⟨⟨⟨Z154,Z3906,Z154,Z154⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1868 u108 108),Z2697⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,Z2033,Z2903⟩,⟨Z576,Z1504,(R Z2219 u108 108),(R u63 Z3226 63)⟩,⟨(R Z826 u78 78),Z1726,Z2485,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3649,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z927,(R Z1763 u97 97),(R Z2588 u122 122)⟩,⟨⟨Z180,Z3936,Z180,Z180⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2794⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,(R u121 Z1271 121),Z2058,(R u121 Z2941 121)⟩,⟨Z656,Z1553,Z2340,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1800,Z2642⟩,⟨⟨Z333,Z3963,Z333,Z333⟩,(R u85 Z1157 85),(R u37 Z1974 37),(R u63 Z2824 63)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R Z1339 u122 122),(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z773,(R u63 Z1573 63),(R Z2377 u78 78),Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1019,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2685⟩,⟨⟨Z396,Z4024,Z396,Z396⟩,Z1199,Z2020,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z543,(R u21 Z1462 21),(R (R Z2169 u108 108) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z801 u14 14),Z1647,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨Z158,Z3910,Z158,Z158⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1875 37),Z2764⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,Z2042,Z2909⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1515,(R u37 Z2281 37),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z895,Z1730,(R u57 Z2490 57),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z932 u81 81),Z1773,(R Z2593 u122 122)⟩,⟨⟨Z184,(R (R Z3943 u14 14) u78 78),Z184,Z184⟩,Z1128,(R u101 Z1936 101),Z2799⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,Z1296,(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z666 u69 69) u78 78),(R u27 Z1558 27),(R Z2351 u14 14),Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z988 u81 81) u91 91),Z1810,Z2646⟩,⟨⟨Z343,Z3970,Z343,Z343⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2839⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,(R u27 Z1355 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z782,(R (R Z1605 u91 91) u127 127),Z2409,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1036 u92 92),Z1848,Z2689⟩,⟨⟨Z402,Z4030,Z402,Z402⟩,Z1203,Z2024,Z2886⟩,⟨Z556,(R u85 Z1482 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3199⟩,⟨Z811,(R Z1655 u92 92),Z2464,Z3498⟩⟩,⟨⟨⟨Z162,Z3916,Z162,Z162⟩,(R u21 Z1080 21),(R u101 Z1891 101),Z2768⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,Z2046,(R u57 Z2924 57)⟩,⟨Z593,(R Z1525 u14 14),(R u101 Z2304 101),Z3304⟩,⟨Z899,(R Z1737 u33 33),Z2541,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z1785,Z2613⟩,⟨⟨Z188,(R (R Z3950 u14 14) u78 78),Z188,Z188⟩,(R u21 Z1133 21),(R u101 Z1940 101),(R Z2804 u117 117)⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R (R Z3050 u91 91) u127 127)⟩,⟨Z727,(R u63 Z1562 63),(R Z2355 u14 14),Z3327⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,Z995,(R Z1817 u97 97),Z2677⟩,⟨⟨(R Z349 u69 69),Z3974,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R u101 Z1998 101),(R (R Z2854 u117 117) u127 127)⟩,⟨⟨(R u27 Z524 27),Z4152,(R u27 Z524 27),(R u27 Z524 27)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2148,(R (R Z3155 u117 117) u127 127)⟩,⟨Z786,Z1620,Z2417,Z3430⟩⟩,⟨⟨⟨Z148,Z3897,Z148,Z148⟩,(R Z1040 u92 92),Z1860,Z2693⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,Z1213,Z2028,Z2899⟩,⟨Z565,(R u85 Z1493 85),Z2214,(R Z3206 u122 122)⟩,⟨Z821,Z1712,Z2477,Z3506⟩⟩,⟨⟨⟨Z172,Z3923,Z172,Z172⟩,(R u21 Z1084 21),(R u37 Z1906 37),(R Z2775 u53 53)⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,Z1231,Z2050,(R u57 Z2928 57)⟩,⟨(R (R Z614 u92 92) u108 108),Z1533,(R u101 Z2316 101),Z3308⟩,⟨(R Z906 u17 17),Z1753,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
