import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 7449731143) (lf 1135037413527748780)) (node (node (lf 13758505101) (lf 131952670539816) (lf 13758505101) (lf 13758505101)) (lf 91277957943850287122137102) (lf 119311307415701) (lf 17248886969)) (node (lf 30238247673875) (lf 1396149973036711958) (lf 139103053766869) (lf 3350935)) (node (lf 990895282853200012) (lf 6778626117) (lf 1603340847750594596) (lf 3244349))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 6510223439) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 1867876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11216124826914795126800) (lf 119311441649815) (lf 16846119099)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 6510338139) (lf 3408153)) (node (lf 158331889188880) (lf 6912925767) (lf 1612349146651181126) (lf 3539273))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 132505178579089) (lf 9445818464107210014896)) (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 15101272277) (lf 139105067180253)) (node (lf 1261025489527685128) (lf 12685107379) (lf 53332690051153) (lf 3227943)) (node (lf 55528088969221) (lf 1477224662940811272) (lf 128108608659625) (lf 3408215))) (node (node (node (lf 1677860873) (lf 126453501706256) (lf 1677860873) (lf 1677860873)) (lf 12684992677) (lf 14698602707) (lf 2056419)) (node (lf 117108257235091) (lf 101716973740197) (lf 14698569883) (lf 210014908956734)) (node (lf 155035032051730) (lf 139100906021045) (lf 123709622460577) (lf 3211569)) (node (lf 810742502202318980) (lf 7315628109) (lf 68726792429645) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 100949364644900102929432590) (lf 62129856897071)) (node (node (lf 9731956871) (lf 126455917625396) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 990909030104334484) (lf 140753999036600)) (node (lf 47832447000599) (lf 101717107957911) (lf 139103322218709) (lf 3514795)) (node (lf 14966841505) (lf 55531042086981) (lf 130307766132901) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 1333091880732491784) (lf 6510223437) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 9076798002144061571270) (lf 68727732019261)) (node (lf 12282159239) (lf 12416639145) (lf 6376087639) (lf 3522841)) (node (lf 1843361) (lf 56630687883271) (lf 128108608413863) (lf 3260747))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 1080987069898670224) (lf 9445818463007429755056)) (node (lf 1220629) (lf 12550824083) (lf 1008925627905638552) (lf 141304224653501)) (node (lf 101715631349911) (lf 12819325083) (lf 1585320401457348688) (lf 3424553)) (node (lf 10773348923201055662084) (lf 647245) (lf 16175145189) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 1245208) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 1744981) (lf 1859763)) (node (lf 10268876933) (lf 103916265447573) (lf 53332555817045) (lf 17249050849)) (node (lf 1532059) (lf 16980091061) (lf 9445746397716005191840) (lf 3424565)) (node (lf 1368103) (lf 14027432077) (lf 13429788191944442740780) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 14027448463) (lf 7449927727)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 52232641372183) (lf 2056315)) (node (lf 10268893331) (lf 105015642841255) (lf 16980386013) (lf 3244303)) (node (lf 855771900466610318) (lf 117111747289221) (lf 1062977070778040484) (lf 3227973))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 6510223377) (lf 1657386792661942320)) (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328744) (lf 9076798002144061472918) (lf 1711436586065690684)) (node (lf 7896026202252887867526) (lf 12416622745) (lf 15101321435) (lf 3211553)) (node (lf 10805780625) (lf 127008023044231) (lf 9076870068535266394310) (lf 3457359))) (node (node (node (lf 22541666164743) (lf 3473791) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 6107603027) (lf 811091)) (node (lf 29138736029701) (lf 29140480991253) (lf 6376087635) (lf 1153060609606910140)) (node (lf 101715094446217) (lf 9224227824150620029082) (lf 1585320401323032608) (lf 3162411)) (node (lf 125905692598437) (lf 1794255) (lf 1080992019110461608) (lf 3178845))) (node (node (node (lf 92919001325701) (lf 131951596797976) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 1531274456545771540) (lf 2023639)) (node (lf 117108257235077) (lf 828761849185206420) (lf 68725987057749) (lf 3162371)) (node (lf 14832378011) (lf 4228341815) (lf 1859683) (lf 3359031)) (node (lf 56628540153895) (lf 15906611405) (lf 139104396091597) (lf 3375461)))) (node (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 16040845519) (lf 132507191861423)) (node (node (lf 114908697059469) (lf 138550679928886) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688745) (lf 1540282755446259734) (lf 1007707)) (node (lf 12282175639) (lf 9076653869361651925158) (lf 16980353229) (lf 3178773)) (node (lf 999903581619536014) (lf 125358017388676) (lf 1892455) (lf 3408201))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 123709085573265) (lf 141303419363537)) (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 119311441764505) (lf 1711436585126035516)) (node (lf 18143619768329) (lf 4094124083) (lf 14967070935) (lf 3178789)) (node (lf 29140078370853) (lf 4765294601) (lf 9076870068535266164902) (lf 3473749))) (node (node (node (lf 22541666164741) (lf 92368640737296) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 6107586579) (lf 2056439)) (node (lf 10182836929063844724740) (lf 1387137825643986964) (lf 14832853203) (lf 8255168575)) (node (lf 7969822190145161576596) (lf 1423171021246464044) (lf 123709890961617) (lf 3309867)) (node (lf 99517413499013) (lf 6241787981) (lf 62129722662957) (lf 3277151))) (node (node (node (lf 756688309946753156) (lf 116559507521576) (lf 756688309946753156) (lf 756688309946753156)) (lf 3154436111) (lf 119311307530437) (lf 16577650871)) (node (lf 14295670933) (lf 34638307680295) (lf 12839492372788973043788) (lf 3252619)) (node (lf 14832378005) (lf 12819292335) (lf 15436906723) (lf 3506487)) (node (lf 10846928735012546469894) (lf 5436465223) (lf 139104127590573) (lf 3506533))))) (node (node (node (node (node (lf 141838207991812) (lf 3457383) (lf 141838207991812) (lf 141838207991812)) (lf 127005338443943) (lf 5302181903) (lf 1957999)) (node (node (lf 11610988677) (lf 138549740404776) (lf 11610988677) (lf 11610988677)) (lf 11879702695) (lf 990910679573217476) (lf 17248755897)) (node (lf 47830433718291) (lf 1396146124410372118) (lf 14832853205) (lf 3416479)) (node (lf 990895282450497676) (lf 6778691653) (lf 1603336999258325028) (lf 3309885))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 1333091880732508196) (lf 7583965263) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 1884262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 122609976631495) (lf 138555311210682)) (node (lf 12282159251) (lf 101717107974313) (lf 53332690001999) (lf 3424537)) (node (lf 158336117121040) (lf 5839052807) (lf 1612349146651181094) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 132506252353681) (lf 8892402629997261095088)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 123709622493337) (lf 139105067180221)) (node (lf 1261025489527668744) (lf 12685107355) (lf 53332690051105) (lf 3309863)) (node (lf 55528894341157) (lf 180324605132808) (lf 16175145191) (lf 3424599))) (node (node (node (lf 2751602697) (lf 138548129792016) (lf 2751602697) (lf 2751602697)) (lf 11611185293) (lf 14430134419) (lf 2056403)) (node (lf 12147925139) (lf 101716973740181) (lf 16846119067) (lf 210014103650366)) (node (lf 155037179535378) (lf 16980091067) (lf 141302345441441) (lf 3309873)) (node (lf 1026919682631073957) (lf 14027432133) (lf 68726792429613) (lf 3473761)))) (node (node (node (node (lf 9798992004) (lf 3309933) (lf 9798992004) (lf 9798992004)) (lf 100617059360903) (lf 14027448519) (lf 7584211023)) (node (node (lf 11745239183) (lf 131953475846196) (lf 11745239183) (lf 11745239183)) (lf 11745419407) (lf 990910679573102740) (lf 140753998905528)) (node (lf 47832446984211) (lf 105015777091751) (lf 15101305045) (lf 3547567)) (node (lf 12819062935) (lf 55531042021381) (lf 128108474179749) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 7583965261) (lf 1657386792662171728)) (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 8191327264458147414166) (lf 68727731888189)) (node (lf 14429642887) (lf 12416639129) (lf 6376054863) (lf 3244315)) (node (lf 10805780625) (lf 12027736550504854511622) (lf 131407143526599) (lf 3293515))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 1080987069898653840) (lf 1007715)) (node (lf 29138736029715) (lf 837769598330101906) (lf 1794139) (lf 141304224522429)) (node (lf 119307817394327) (lf 16845889723) (lf 12986944728738600452128) (lf 3457321)) (node (lf 10773348927599370608644) (lf 181425459019852) (lf 132506789388457) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 123155503644696) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 51132995624981) (lf 1728691)) (node (lf 12147957909) (lf 101716973625493) (lf 68725987057755) (lf 141304224686305)) (node (lf 1794203) (lf 16980091053) (lf 9445746397716005126304) (lf 3473717)) (node (lf 30239724216359) (lf 14832738501) (lf 139104396091621) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 819750800968704134) (lf 14966972615) (lf 13503521126143398363182)) (node (node (lf 26939175854089) (lf 125356540198966) (lf 26939175854089) (lf 26939175854089)) (lf 16040452239) (lf 1540282755446358086) (lf 1024123)) (node (lf 100615582834835) (lf 100617327796375) (lf 139103053717709) (lf 3522833)) (node (lf 999887088542466190) (lf 125907840311429) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 97318121824393) (lf 7583965201) (lf 1657386792527724592)) (node (node (lf 82814444134824463330082835) (lf 125359358771296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 9076798001593970114710) (lf 1711436586065559612)) (node (lf 1253401) (lf 12416524441) (lf 123710025162959) (lf 3244321)) (node (lf 15100813465) (lf 117661570228358) (lf 9076870068535266394278) (lf 3375445))) (node (node (node (lf 1677795335) (lf 3506559) (lf 1677795335) (lf 1677795335)) (lf 7315267629) (lf 5704933395) (lf 811059)) (node (lf 46730922074117) (lf 33538661720085) (lf 6376087579) (lf 1153060609606779068)) (node (lf 119309428072601) (lf 1548349) (lf 123710025212121) (lf 3195179)) (node (lf 99517145063557) (lf 14631420108) (lf 1941613) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 1531270608053633044) (lf 2023607)) (node (lf 117110136316053) (lf 846776247694688404) (lf 68725987057741) (lf 3187075)) (node (lf 14832328853) (lf 4228309039) (lf 6913040483) (lf 3408183)) (node (lf 56627600613383) (lf 15906480269) (lf 139104396091565) (lf 3391845)))) (node (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 16040714383) (lf 131407143362735)) (node (node (lf 97317584773263) (lf 1736788) (lf 97317584773263) (lf 97317584773263)) (lf 62125695672361) (lf 119311441748167) (lf 1007675)) (node (lf 14429659287) (lf 9076653869361651925142) (lf 9298167940976811344076) (lf 3227925)) (node (lf 999903581216882830) (lf 1630279) (lf 61029808365639) (lf 3424585))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123428) (lf 132505178595473) (lf 141303419363505)) (node (node (lf 14161191059) (lf 131956697071716) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 15101272279) (lf 141304224768237)) (node (lf 18143619751945) (lf 8254890043) (lf 14967038159) (lf 3227941)) (node (lf 55528357437477) (lf 5436399625) (lf 9076870067985174806694) (lf 3490133))) (node (node (node (lf 1677795333) (lf 1179664) (lf 1677795333) (lf 1677795333)) (lf 11879686309) (lf 14430150867) (lf 2023651)) (node (lf 10182981044251920580612) (lf 11363464594523139899412) (lf 16846135515) (lf 7449862207)) (node (lf 7969822186296669536392) (lf 1423205656064114732) (lf 141302345474265) (lf 3326251)) (node (lf 125906229502117) (lf 7315529805) (lf 68727060930637) (lf 3318163))) (node (node (node (lf 1207006484530044932) (lf 117659019165736) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449468967) (lf 117112149942421) (lf 17249001657)) (node (lf 117110136283269) (lf 34638307680279) (lf 123709890978005) (lf 3260675)) (node (lf 846764701211852940) (lf 105015844192430) (lf 1876069) (lf 3522871)) (node (lf 10847144907794660253702) (lf 6376005711) (lf 139104127393965) (lf 3539301))))) (node (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 7449862223) (lf 7584211047)) (node (node (lf 13758734477) (lf 100067638165556) (lf 13758734477) (lf 13758734477)) (lf 12819243183) (lf 990910679573217428) (lf 15638143161)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 16980353243) (lf 3449251)) (node (lf 990895282853150860) (lf 5704818693) (lf 1603340847750348836) (lf 3326269))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (lf 1333088032240467976) (lf 5436465169) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 1966192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 118211661586583) (lf 2072701)) (node (lf 14429642899) (lf 101717107974297) (lf 6510338135) (lf 3473689)) (node (lf 1319065) (lf 6912794631) (lf 1612345298024710182) (lf 3195211))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 163831125229612) (lf 1080987069898670284) (lf 9445818464107209818288)) (node (lf 14161240211) (lf 12550856883) (lf 14564368537) (lf 139105067049149)) (node (lf 101715094462613) (lf 16845873339) (lf 53332689952801) (lf 3375401)) (node (lf 55528894275589) (lf 180325276237832) (lf 132506789404841) (lf 3473751))) (node (node (node (lf 2751668233) (lf 98966247473176) (lf 2751668233) (lf 2751668233)) (lf 15906218149) (lf 14698569875) (lf 2056371)) (node (lf 14295408787) (lf 103915996995749) (lf 9224371956933029675162) (lf 1720442135247568958)) (node (lf 155037179789339) (lf 12685058221) (lf 9445746397716005191888) (lf 3375413)) (node (lf 1026915284316102788) (lf 14832771277) (lf 13429734148748914294828) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 14966989007) (lf 7584210991)) (node (node (lf 13892722831) (lf 1490998) (lf 13892722831) (lf 13892722831)) (lf 16040452263) (lf 1761367) (lf 135255501242552)) (node (lf 47832446984199) (lf 105015777091735) (lf 139103322218701) (lf 3383707)) (node (lf 14966546575) (lf 11953940565911115702276) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 62128917192781) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 9076798002144061571222) (lf 68726792364093)) (node (lf 14429905047) (lf 101716973658265) (lf 12913153249393756520526) (lf 3277083)) (node (lf 15100813465) (lf 127008023109831) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12483674284) (lf 1728595) (lf 1007699)) (node (lf 46730922074131) (lf 1482805) (lf 6376104027) (lf 139104127525053)) (node (lf 119309428007063) (lf 12550824091) (lf 1585320401457348640) (lf 3506473)) (node (lf 99517413531813) (lf 1695949) (lf 15638241449) (lf 3391835))) (node (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 51132995510293) (lf 1126035161941164210)) (node (lf 14295441557) (lf 846777897163571364) (lf 68725718605909) (lf 17248952545)) (node (lf 12550627475) (lf 1135011022429913260) (lf 9445746397715736690848) (lf 3506485)) (node (lf 56628003282983) (lf 15906480325) (lf 132507057823949) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 16040714439) (lf 132507192058063)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8781505959783715618958) (lf 1540282755446358038) (lf 8389615707)) (node (lf 118207768879251) (lf 105015642742935) (lf 14832804045) (lf 3358995)) (node (lf 999903581619568790) (lf 125908377182341) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 101716168335497) (lf 62128917192721) (lf 141303419363565)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 123709622509781) (lf 14020088513050138345532)) (node (lf 18143619768341) (lf 833265998702641304) (lf 15101321431) (lf 3293473)) (node (lf 15100813457) (lf 126457663250566) (lf 8781695141208057757862) (lf 3391829))) (node (node (node (lf 2751537159) (lf 3539327) (lf 2751537159) (lf 2751537159)) (lf 4094009381) (lf 6107619411) (lf 679987)) (node (lf 46732801155093) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 141302345490649) (lf 3244331)) (node (lf 125906229469349) (lf 1679437) (lf 68727060930661) (lf 3277149))) (node (node (node (lf 684626317392527492) (lf 98967321215016) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449485359) (lf 1531274456545656852) (lf 16577781975)) (node (lf 12147925125) (lf 846777897163456660) (lf 68725718556749) (lf 3195139)) (node (lf 12684845197) (lf 1432179320012849198) (lf 194620404039779) (lf 3424567)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 132507057627309) (lf 3424613)))) (node (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 8781650092566125265038) (lf 131957436039342)) (node (node (lf 114910844559503) (lf 1753174) (lf 114910844559503) (lf 114910844559503)) (lf 62125695639569) (lf 122610110881991) (lf 16980599003)) (node (lf 100615582834823) (lf 9076626847213796245654) (lf 1826911) (lf 3211543)) (node (lf 1318945) (lf 5839118407) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 132506252353741) (lf 141303419347121)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 123709622509721) (lf 141304224768221)) (node (lf 1261025489527685140) (lf 94905178124558541550665754) (lf 1008928926708973774) (lf 3309861)) (node (lf 29139809902597) (lf 5436383241) (lf 132506789404901) (lf 3539285))) (node (node (node (lf 2751537157) (lf 116557896908816) (lf 2751537157) (lf 2751537157)) (lf 12685025453) (lf 14698586323) (lf 2023635)) (node (lf 10268876947) (lf 1387141674136010772) (lf 16846151899) (lf 210014909087838)) (node (lf 7969822190145161576584) (lf 1423205656064065580) (lf 123709890961569) (lf 3457327)) (node (lf 125905692565637) (lf 6241755205) (lf 68727060930605) (lf 3375457))) (node (node (node (lf 9731940485) (lf 123156577386536) (lf 9731940485) (lf 9731940485)) (lf 4228243471) (lf 121510599237829) (lf 16577667257)) (node (lf 7822230218758660702340) (lf 34638307581975) (lf 139103322218715) (lf 3293443)) (node (lf 990879889287708812) (lf 1613893) (lf 59930162274341) (lf 3391803)) (node (lf 10847144912193109417990) (lf 7449747535) (lf 1080994217999302828) (lf 3359079))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 7449731087) (lf 62129856897103)) (node (node (lf 1216014783430647814) (lf 1474612) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040468655) (lf 972894631594852500) (lf 140753999036632)) (node (lf 47830433718279) (lf 101717107957927) (lf 123709890928845) (lf 3482023)) (node (lf 12819112087) (lf 6778560517) (lf 130307766132933) (lf 3211583))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 1333091880732508168) (lf 62128917192783) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 2064508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 122609976533143) (lf 68727732019293)) (node (lf 118209782145171) (lf 12416639157) (lf 6510338127) (lf 3490073)) (node (lf 1319057) (lf 56630687948871) (lf 1612349146650951718) (lf 3244363))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 1080978823360118928) (lf 9445818464106941382832)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 15101272217) (lf 141304224653533)) (node (lf 119307280507029) (lf 12819325107) (lf 53332555735073) (lf 3408169)) (node (lf 10773132750418941878276) (lf 180325276221448) (lf 15638257833) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 981902380739747986) (lf 1859795)) (node (lf 117110136283283) (lf 103916265447589) (lf 1810525) (lf 17249050865)) (node (lf 1269907) (lf 139100905971885) (lf 8302034753247350751392) (lf 3391797)) (node (lf 1026919682631049348) (lf 15906513101) (lf 13429788193594314162220) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 16040730831) (lf 7449927759)) (node (node (lf 927837190414786694) (lf 116560447045686) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 52232641470535) (lf 140753059381432)) (node (lf 10256632912558071889926) (lf 101717107859607) (lf 15101305037) (lf 3244301)) (node (lf 14966841499) (lf 125908377247941) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 7584096337) (lf 13577312605488510795824)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 9076770979996205891734) (lf 1711436586065690716)) (node (lf 118209782145159) (lf 12416622761) (lf 123710025195735) (lf 3293467)) (node (lf 15100813457) (lf 127007486173319) (lf 131407143297191) (lf 3359055))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 5839167571) (lf 1007667)) (node (lf 46732801122323) (lf 33538661834773) (lf 6241869851) (lf 1153060609606910172)) (node (lf 101715631349909) (lf 16845856923) (lf 1585320401457250336) (lf 3522857)) (node (lf 95119098552453) (lf 1794253) (lf 16175145129) (lf 3440987))) (node (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 1531274456545771588) (lf 2023655)) (node (lf 99516071190661) (lf 846777897163571348) (lf 53332555767885) (lf 141304157569248)) (node (lf 14698111123) (lf 1564735) (lf 9445746396616225063072) (lf 3522869)) (node (lf 30239321546759) (lf 13758931085) (lf 132507057823917) (lf 3342691)))) (node (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 13893165199) (lf 132507192058031)) (node (node (lf 82209907429036952849055752) (lf 131953610063926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 1540278906820018198) (lf 8389615675)) (node (lf 10268893319) (lf 7010591510958326464662) (lf 16980353237) (lf 3391763)) (node (lf 999903581619568782) (lf 116561924366468) (lf 1062977070777794724) (lf 3375433))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 101716168319113) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 14564384981) (lf 14020088513050138345532)) (node (lf 13745439023113) (lf 4228358203) (lf 15101321423) (lf 3326241)) (node (lf 1351717) (lf 5436399685) (lf 9076843046387410583718) (lf 3424597))) (node (node (node (lf 1140924421) (lf 83572547584016) (lf 1140924421) (lf 1140924421)) (lf 7315234853) (lf 5839151123) (lf 1666398938913718322)) (node (lf 46732801122309) (lf 1387141674136125460) (lf 14967087323) (lf 1153060608667254972)) (node (lf 7969714099905612644488) (lf 68723570810925) (lf 141302345490593) (lf 3260715)) (node (lf 125905424130181) (lf 5436448837) (lf 62129722662989) (lf 3211615))) (node (node (node (lf 756688309946753158) (lf 1376296) (lf 756688309946753158) (lf 756688309946753158)) (lf 4228243495) (lf 121510599237843) (lf 16577781943)) (node (lf 14295408773) (lf 1499191) (lf 12839366271999406669900) (lf 3227907)) (node (lf 12684894357) (lf 12819325111) (lf 15504023779) (lf 3473719)) (node (lf 56628540137479) (lf 1695823) (lf 139104127590605) (lf 3457381)))) (node (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 1712209) (lf 131407076245678)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215841098488869093392) (lf 122610110881943) (lf 16980598971)) (node (lf 118207768879239) (lf 9076653869361651826838) (lf 53332690034775) (lf 3375385)) (node (lf 53328528744465) (lf 6912860231) (lf 61029808136231) (lf 3490121))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 123709085556881) (lf 9445818464107210014928)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 14564384921) (lf 141304224768189)) (node (lf 1261021641035644936) (lf 12819341499) (lf 1843297) (lf 3211559)) (node (lf 55528894308389) (lf 180325276237892) (lf 15638257893) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 125353990062096) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 14295916691) (lf 2023603)) (node (lf 99516071190675) (lf 103916265447603) (lf 14967070875) (lf 210014909087806)) (node (lf 7969822190145161560200) (lf 12685107381) (lf 141302345474209) (lf 3178801)) (node (lf 125906229436549) (lf 7315497029) (lf 62129722466349) (lf 3408225))) (node (node (node (lf 11611021453) (lf 125355600674856) (lf 11611021453) (lf 11611021453)) (lf 7449600047) (lf 121510599237781) (lf 17248887001)) (node (lf 1237015) (lf 1396149973036711974) (lf 15101305051) (lf 3326211)) (node (lf 990895282853200020) (lf 5704884293) (lf 1603340847750594628) (lf 3178813)) (node (lf 100617059377319) (lf 6375989319) (lf 1135039063399170220) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b52462c3a10925 0x1b400548c78a2e 0x197c18f48c980ce 0x20d43f04317862e) (w 0x1c8e2a6831f8e46 0x3d40ec836505e9 0x232e15f831a83b3 0x233607a81d305e9)) (q (w 0x1252467c6930dc1 0x193423748d1889e 0x21043dc88d38d5e 0x1fd43fb87050e0e) (w 0x23562ea83830b0a 0x1fca46bc64d0dc1 0x236e40e88d9907e 0x1c7c38687bf0931))) (q (q (w 0x35416b48dd8282 0x1efa470c2b511bf 0x23963cb88e39096 0xe841e188e78932) (w 0x1694329830291d3 0x1c1c38488030ef2 0x7c424c87c50f8e 0x212c3b848eb8742)) (q (w 0xc04477c71f11db 0x354478c2b5027a 0x23d641f883c91e7 0x23e635788f78fbe) (w 0xfac0c148fb8a9a 0x16400148fd87de 0x7ac17f48ff80a2 0x1d540e4824506e6)))) (q (q (q (w 0x1bdc37986f90e72 0x16ca480c0030de2 0x4f2481c65f0cd2 0x181436f49058212) (w 0x17ac0158398920f 0x1a743678483090a 0x238c38f490988ba 0x1b8432783009217)) (q (w 0x1c14384884f0ef2 0xf4a486c7c30f8e 0x244629b890f8a62 0x2a489c6550929) (w 0x1214015891581ca 0x198c24249178906 0xad418049198d9e 0x247622784709237))) (q (q (w 0x247e06f80ef0015 0x12ac25686750769 0x248e42588489243 0x38c0bd49259076) (w 0x45c005492782ce 0x197425849298222 0x23d440e44ab8956 0x24ae31586af0963)) (q (w 0x21da372c64b0dc9 0x1ba444f492d8666 0x1b3a498c8a7125f 0x6b40ae49338cb2) (w 0x24de2b985a0926b 0x1eca49cc0f30909 0x24f63df893b9096 0x1a3a372c6e50b41))))) (q (q (q (q (w 0x20e43d2493f925a 0x250e42587dc9283 0x251e2a789459092 0x195a4a4c93d08e5) (w 0x1da2414c70d1052 0x1f742a7494b906a 0x253e0d6889e929b 0x208c3e2495182ba)) (q (w 0x19442c149539006 0x255e41f87b492ab 0x173445049598fbe 0x250c3df495b90ee) (w 0x1f924aec4931287 0x24b443447e58fce 0x258634986dc92bf 0x1eda4b1c00f05b1))) (q (q (w 0x1db416c4965906a 0x12b24b3c7bb0e12 0x193436e49698a6a 0x1dfa4b6c49312d7) (w 0x1f7c2a8496f906e 0x1b7a4b8c7b50e06 0x6940ae49738d26 0x25de425883a92eb)) (q (w 0x642087c71d021d 0x197c177471d834a 0x9f413c82fe92f3 0x9f60d2819284f3) (w 0x6024bdc77105fd 0xad416c4085810a 0x25fe37388a692fb 0x1b843028693114a)))) (q (q (q (w 0x212c40d49818dc6 0x26162f586d69307 0x20724c3c95d0a9d 0x1f6c3d54989907e) (w 0x262e12283cb0eb2 0xbba4c6c2050639 0x39c005498f8586 0x100c203896c9323)) (q (w 0x101e1b7831a8807 0x1d6e12287010eb5 0x160a4b6c45b0909 0xda436949938ca6) (w 0x265e292854e932b 0x1b8a4ccc1a502ad 0x145c242499b8c0a 0x267e28a83d2933b))) (q (q (w 0x96c12649a18a06 0x269641f87669347 0x14644d3c5f10dad 0x1eec3f3876c9353) (w 0x259e4b384729357 0x26b63fb88230f71 0x2a4d7c58308e6 0x19dc2dc49b182ce)) (q (w 0xda417749b3840e 0x25c423a49b5857e 0x26de3f387ba92e3 0x1b5a4dcc32f0d11) (w 0x14d425549bb8ba6 0x26fe42587fc937b 0x1a6437049c18fe2 0x1974335831c9387)))))) (q (q (q (q (q (w 0x271e32786e0938b 0xf4a4e4c0dd0015 0x195423949cb8a0a 0x1d663ac8244939b) (w 0x18c44c1c9831091 0x27462888994939f 0x135c4e9c3eb07a5 0x11940b784e493ab)) (q (w 0x119632c86d282df 0x2a4ebc6790639 0x21024ecc11d0226 0x268448b49db9296) (w 0x277e41a884093bb 0x26424f0c9db0d65 0x384005499181f6 0x3a44e449e381e2))) (q (q (w 0x121c4ea848493cb 0x137435149d593c6 0x275425649e38496 0x116c4ee49d588b6) (w 0x2194193886693cf 0xcac198888490cb 0x1af4336486590ca 0x51408a84850596)) (q (w 0x226a442c45b13aa 0x1d1a4f4c6b309e2 0x3a40af49eb907e 0x27be1f685fe93db) (w 0x104c4f8c4df0a79 0x19b24f9c1990322 0x149424949f58d42 0x27e638687bf13ef)))) (q (q (q (w 0x1a8a4fdc65505ad 0x279c1d949fd8496 0xcd434649ff8096 0x280e41a87c29403) (w 0x281e2498a05909e 0x1e6a504c1a70331 0x28363f08a0b906a 0x28462a78a0f878a)) (q (w 0x1dd642788350ee9 0x215a509c6e105fe 0x20cc37b485780c6 0x285e0018755142b) (w 0x163c2c982650bfd 0x97c13282429433 0x1a8c3364a1b8bfe 0x287e1b3824c943b))) (q (q (w 0x207c510c8350e91 0x289627384889447 0xbbc50fc361143d 0xc50a87a6944f) (w 0x174c3584a158796 0x28ae1a586a29453 0x28b6163866d0636 0x1aca47cc8f90a91)) (q (w 0x28c62a88a2f91ee 0x1ac2519c3951431 0x20cc3d34a35907a 0x28e63258580946f) (w 0x1eca51dc2bf05e1 0x20fc3cc4a3d93f2 0x14142724a3f8f6a 0x25ee386897a9483))))) (q (q (q (q (w 0x1642520c16b1481 0x1a7c3364a438bee 0x934523c2c9148b 0x16441c981d10016) (w 0xbfa524c5f70b1e 0xad417f4a4b8ca6 0xd8c1b5824c949b 0x272e28c89ca949f)) (q (w 0x2c2fd802b07e9 0x5a405b83d3049a 0x293c0c2818102d6 0x1a740b74a519396) (w 0x20403e83d30016 0x9b20b7c9cb14a2 0x2dc126800b0052 0x1b540c281810d3e))) (q (q (w 0x11141f383e9013a 0xa2c0478a4f02de 0x6fc2c1408f9396 0x64c1a4837a813b) (w 0x23b43cb40b78332 0x1bfe38086fe82df 0x27ba380c2c3018d 0x90c2c9825f0c7a)) (q (w 0x27be19781d50b22 0xbb2528c53f0ddd 0x934160866d068a 0x15fa529c2430556) (w 0x1fcc2378a558ca2 0x93252bc7030f6a 0xbc4177837704c2 0x2a52cc2bf1196)))) (q (q (q (w 0xb143364a5b81c6 0x214c3f2854894bb 0x29863f387c694bf 0xc1c19a4a638ef2) (w 0x2f40984a6585c2 0x263e071898e94cf 0x26d2534c8cd0016 0x6fc1114a6b81c6)) (q (w 0x29be162824c94db 0x612538c6930d5d 0x59c040800b01ea 0x29ce29c819107a6) (w 0x93253ac69d0cd9 0x1a7434f83d30bf6 0x272c52786d70da6 0x29e6264868694ef))) (q (q (w 0x153253dc1bf0b09 0xe0c450495d92ba 0x29fe053885a94fb 0x2a0644985d5112d) (w 0x1542541c44f0925 0x17d41e94a85885e 0x17d632386410816 0x18fa517ca2f0a99)) (q (w 0x1a1a543c64704be 0x2a1c3004a89896e 0x8c41094a8b8c7e 0x6744f94a8d8506) (w 0x12642a780ff151f 0x1c3438287bf0fc2 0x1941e287970f36 0x2a4629f839b085e))))))) (q (q (q (q (q (q (w 0x1264549ca630605 0x2a4254ac109056a 0x149454a4a978a4a 0x102c32388a49533) (w 0x2a4443b4a9b8766 0xa2c14482831536 0x2a46292804b0426 0x1c143f08a8f0a9d)) (q (w 0xecc1e284170f36 0xe6c43b842f00ca 0x2a3a54dc5250a7e 0x5a40cd4a8f8a7e) (w 0x102c2098a87049a 0x2a7645283b3082e 0x28d62e987031469 0xc2c1878a9b1539))) (q (q (w 0x22740258a91041a 0x1e7a54dc5a90b5e 0x2a7e3a68a9d8fce 0x2a862178227078a) (w 0x2a8e4468a95110d 0x81c1978aa58a4a 0x7a41cd889d1536 0x1ca638587289537)) (q (w 0x2a2444d4aa78286 0x21a42d4866f1536 0x2aa603283c49537 0x1a22555c4350a9d) (w 0x2a6c2d48aad8cde 0x2abe1c184749537 0x1542558c38308dd 0xcbc4434ab3883e)))) (q (q (q (w 0x2ade4b28840956b 0x174c1be86af08ea 0x2aba55cc5910b26 0x13c442087050f6e) (w 0x175432088a49577 0x2aec3578abd8ba6 0x16bc3498ab91142 0x16a406a84f10b5a)) (q (w 0x1acc32684709577 0x1c2442087bb157f 0x2b063b4876d0e0a 0x8b44dc8abb110d) (w 0x16a433786890462 0x1be437b80029577 0x285e50b82449587 0xdcc0808105038a))) (q (q (w 0x1c143db8470958b 0x1acc16b88410caa 0x28fc1e04ac79582 0x28f42384ac988ea) (w 0x27ac3da4a3d889e 0x27ae1c18475044a 0x1ed416c865508e1 0x7a41124acb8ece)) (q (w 0x2b2c381874700ca 0x2a6c43480d509e2 0x1c8e3918142959b 0x6dc0df8ab91141) (w 0x13c42d685a9159a 0x1a4c54d886901aa 0x18fe20f863e959b 0x2a6c55d8acd10ed))))) (q (q (q (q (w 0x138c0634acd90d2 0x77c336800b0d46 0xcd412582e105d6 0x2b3e34486a50426) (w 0x15fa568c327110d 0x89c3288297157a 0x1ed43f9874d08de 0x1e643cf87030e12)) (q (w 0xe0c43b80650786 0x2af627881e91142 0xf3c569c2490d45 0xc9c1cb866d03c2) (w 0x163c567802d060e 0x1a4c35785d30b22 0x13c4234883d0d4a 0x17fc20f864695ab))) (q (q (w 0x164c1be83ed0782 0x2b3c12382830b22 0x1a94025839b0426 0x2b5e0b48194959f) (w 0x1e640328ad1159d 0x126c2508ad50e06 0x14fc23486870992 0x2aec566839b157a)) (q (w 0x16bc2d68a9b10d2 0x21dc337804b0b52 0x1a244348a9b1576 0x50254dc5a90cde) (w 0xf8c1cb4abb80be 0x14742268920957b 0x5042a6846f01fe 0x1c1439087df0f6e)))) (q (q (q (w 0x2b3641e88410e06 0x1644321802d1579 0x27d623089f4959f 0x17b41268ad587a6) (w 0xb40f04ad98bde 0x2b7603283c295b7 0x1f845594adf90ea 0x1e6c2e987050c86)) (q (w 0x19456683c30d5e 0x2062559c4f10736 0x174c3214acd8eb6 0x21042a886af083e) (w 0x1edc38187050fbe 0x224a570c4f10f6a 0xf7c3574ae38706 0x2b9e0148a5a95cb))) (q (q (w 0x834574ca6f0635 0x2b3e567858e95d7 0x2c1cb83cf1459 0x28b62c78591005a) (w 0x1f84382879b077d 0x2bbe064847495db 0x19b2578c2bf05d9 0x2bac1628af38696)) (q (w 0x1d3a57ac20d049a 0x1c2c3bd474f8e16 0x8ac1198a528ef7 0x8ce161800a8457) (w 0x932529c2ef119a 0x27443b4af78406 0x2be456e887e95f3 0x1c0c38387990fee)))))) (q (q (q (q (q (w 0x35423a87b50f72 0x1e6456f4af9910e 0x20f455c870301aa 0x174c57a86af04ca) (w 0x2be434684a1145a 0x19bc1cd844d0ca2 0x1a942d685a90096 0x2b7e10384690d26)) (q (w 0x1a34250849b1459 0x2be656e8876945b 0x11bc3da87030f32 0x2b7e103839b15be) (w 0x19457dc42f0789 0x128424d8af495fb 0x163c2c9868d04ca 0x19bc56f837d14fa))) (q (q (w 0x2b7e27885ad0b52 0x221c4bec0d512f9 0x21043828769111a 0x164c2e981b70d5e) (w 0x1da627886930b1e 0x25f4385c70b0edd 0x2ae423a81b70f7a 0x13c4349888701aa)) (q (w 0x1da6446876906fa 0x22ec00c842f1591 0x1bdc0018011038a 0x40412287550df2) (w 0xc0c4be8373020a 0x1c243b8876d05fe 0xad43d987bb0e1a 0x1a4c563835506ae)))) (q (q (q (w 0x25f23b7c4f101aa 0x1db417f8303158a 0x1eec38687090ee2 0x228453e84750f66) (w 0xad4563835706aa 0x1a4c0f480d5111a 0x2b7c3b4888709e2 0xf0a3b4c5ad0b52)) (q (w 0xc0c1188ae10272 0x1c0c3b88799066a 0x1ecc3da876f0e1a 0x35427881e908ea) (w 0xe0c3498887056a 0xe6c2d785a9111a 0x6fc4f5476f90d2 0x1dbc103887700ca))) (q (q (w 0x21a40f4888701aa 0x21a43b488a109e2 0x88414b8ace8edf 0x834183806515b2) (w 0x1d1c377833510ee 0x6dc1168acb0e06 0x7a433780d51572 0x221c23486930d4a)) (q (w 0x16a429f87690ede 0x2a6c43485ad0b5e 0x1aba110c4f1075a 0x76c57847698ba6) (w 0x2b161f683968edf 0x16442c98ac98042 0x28b2565c1d513de 0x1a8c1258213064e))))) (q (q (q (q (w 0x118c16183cf0cda 0x1644016800b072e 0x28ea516c04b0b1e 0xa0c0514a3b864e) (w 0x28ec109885b0516 0x10c40648021004e 0xf0423a8397083e 0xe6c1be858d07da)) (q (w 0x19410c84690096 0x1edc41e87030f32 0x174c35788410e0a 0x66a567c69309e2) (w 0x278c35184e3024a 0x84c125828b0512 0x49c57a44e38d4a 0xb0c33684e3064e))) (q (q (w 0x76c0ef800b08c6 0x21da271c66f0b26 0x12c56584e3159e 0x11a443485ad0b52) (w 0x138e1108a9b0d4a 0x138c2c881d51459 0x16b42d4866f0442 0x1542271c6a508d2)) (q (w 0xdf42c94a2d941a 0x193c56082d69597 0x1d563aa8244959f 0x2b663578ab708e1) (w 0x2a56fc64b0afd 0x216c04c88cd124e 0x2b840ce819f016e 0x128424d822b0c86)))) (q (q (q (w 0x80c197868d093a 0x16a4025866f040e 0x1abc2e985ad0b5e 0x13c43db87051082) (w 0x27a41a98af90d26 0x1c0c38287991082 0x29f423a87b50f6e 0x1a4c27884690736)) (q (w 0x8ae3d383ca8133 0x14fc11080990ddd 0x138c54d86a510d2 0x1ede3528a508133) (w 0xc0c14181351565 0x28ec341888d0426 0xd4c2c181b705ea 0x11bc4f486510caa))) (q (q (w 0x1dc43da87f3107a 0x1e5c3cc870d0e06 0xe6c43b80650786 0x13c4234804b03d2) (w 0x1fce53e88a10192 0x23361b2835f0499 0x80c493c32f14a6 0x8843db87f313d3)) (q (w 0x16bc2d4804b0d26 0x3242718a9b075a 0x1aca04cc8690132 0x1ed441e846f0c9a) (w 0x208c41042218e06 0xefa3dbc7e309c7 0x1a7c52e47f38706 0xa0c118824d0426)))))))) (q (q (q (q (q (q (q (w 0xbca410c647150e 0x2a1e4ca8a518cca 0x2c1268463148d 0x1c82523c1d703a2) (w 0xe5a559c767107e 0x9840f04ae1805a 0xe5c1f586d705ce 0x299257cc58f005a)) (q (w 0x23643cc4a65845a 0x2c0656e858515ff 0x78e173826103c5 0x2be40f189cb0dad) (w 0x21da0f1c22d08d2 0x6dc4508a7d1602 0x29943364af9845a 0x2be42fb83d30d3a))) (q (q (w 0x1a241cd81e30ba6 0x16a433786870936 0x78e43483ad0b5a 0x29963d0874f0449) (w 0x299457d4af995ba 0x299643b88a500ca 0x1ed4580c9cd05b1 0xefa381c7030ece)) (q (w 0x8b45324767953a 0x21a40db81e30dce 0x1d1a581c39b03d2 0xa41774b0591b2) (w 0x3543818798960f 0xe6c53247038fe6 0x78c37381b703d2 0x9841774b0990d2)))) (q (q (q (w 0x22841c18af89617 0x29141264af980ca 0x2282522c1cd0586 0x10bc4438a7d0e06) (w 0x22945238a450e07 0x12c337839b0016 0x291610181b70b5a 0x74c0eb87031149)) (q (w 0x1a3424d8b09148a 0x6dc0f186e71606 0x21a42d4866f0736 0x1c0e06a82d883c7) (w 0x291645286e714ed 0x147436986830959 0x19942a8854f09ce 0x80c5224a478cd6))) (q (q (w 0x1b9c4524a45875a 0xbb435f866c9607 0xf0456588a08d7f 0x932565c42f0fe6) (w 0xb0c160800b03b2 0x2da0ecc04b0d7e 0x14fc0ce808f811e 0x2c36411879c9613)) (q (w 0x50c5658b0f8e4a 0x23e0d3808e9597 0xd1c0cd809b0329 0x93434f866d069a) (w 0x184121885b0552 0x221c06a8acb009e 0x30e06182ca8137 0x932588c07f04d9))))) (q (q (q (q (w 0x17e4272866d069a 0x16441e986c70d76 0x2c2404d4a499492 0x1274250849b03b2) (w 0x16b4025839b0d1a 0x16a41018207075a 0xc0a04dc6210cde 0x10bc15a87f302de)) (q (w 0x292444688871142 0x7661cd892101fe 0x2b2c030808f10b5 0x14fc1cd888701aa) (w 0x23e02586211612 0x23a524ca3f08e5 0x12c0f481d9094a 0x81c1d685ad0b52))) (q (q (w 0x28342a7408f8406 0x6040c6809e83b3 0x67c42d8a4f0102 0x15242a784e7033a) (w 0x1fcc450418d8a3a 0x6343f087050f36 0x14e41cd83d3085e 0x137c0c1418d875a)) (q (w 0xe5c01383d30056 0x164c52186c90d8e 0x1a0c047818d0b22 0x26c1188235065e) (w 0x78c1d684690b5a 0x291433785a90406 0xeb41018a7710d2 0xbd452382f2811f)))) (q (q (q (w 0x2b2c0a080c901fe 0x3d415982f28137 0x2f407f800b0606 0x26c0ce81970332) (w 0x240204dc39b06d2 0xbfc080810506e2 0x6fc15a81bd027e 0xa6c04d888701aa)) (q (w 0x1f84392874d044e 0x1c1438387090ee2 0x1e6c3ce879f0e1a 0x29940328afb0f2e) (w 0x10bc310839b10ee 0xbdc109828b0512 0x2bc204dc1e90096 0xda4539418d864e))) (q (q (w 0x1a3442d819d066a 0x1274253829d0a9e 0x26c11389cb0a3a 0x84c446828b0512) (w 0x1f84217804b03d2 0x1c243a6879b0e0a 0x21dc0328afb0f3e 0x1114054409b8736)) (q (w 0x290c1cb8021004e 0xa5c42d88a10b26 0x89c0ce819f037e 0x14fc06a8acb14ca) (w 0x1c243a6862108d2 0x21dc0328afb0f3e 0x126c35f42318736 0xc9c15f86890d1a)))))) (q (q (q (q (q (w 0x19bc04d8231110e 0xeb42d685a903d2 0x26e04781e310d2 0x8c6032806110b1) (w 0x164211ac3271195 0xdf423944df8bf2 0x97436b47078b26 0x12c41083e50bea)) (q (w 0x6fc57c45f58bf6 0x220444585fb9142 0xf4c1268a430bea 0xc1c336869d0d3e) (w 0x7a41cd8683064e 0x222c15f86be8beb 0x137c4508af9037e 0x1a24373888115ea))) (q (q (w 0x19bc1cd89210bea 0x16bc2d4804b03d2 0x17d610683ad0b5a 0x222c1e98a430bf5) (w 0x1a3437383271102 0xe6c230849b0d0e 0x1aec2c885fa8d7f 0xc1c440888b0cda)) (q (w 0x1a1c34686e7064e 0x12842fa45fb83d2 0xe6c35f85fb093a 0x16b42d481e90cde) (w 0x2c0c34445f5875a 0x272c36945fb8cde 0x1a74336833505be 0x229432085f107a6)))) (q (q (q (w 0xeb42d7866f0d06 0x17ec02582130506 0x78c047809b0bea 0x23e2d485ad10d2) (w 0x78e18288ef0281 0x23c2facb030d0d 0x23e04d85a90cde 0x26c047849b0be9)) (q (w 0x1c82047c5a90cde 0x1bc4001409b92ae 0x19411245f58de6 0x1afe1978a688bf7) (w 0x23e04c808f114d 0x23340c68ae705dd 0x26610682bf064e 0x1d2a378c8e30ec9))) (q (q (w 0x1d2e39286f39046 0x2414445c90b092d 0x22f2482c44f0212 0x29160db81bf0b26) (w 0x1f72523c44f13ed 0x2a4c24b49f993f2 0x29ce06a8a3c94d3 0x3fc24c4acb89e2)) (q (w 0x2be6385870295cf 0x184c1ac896f101d 0xcdc13f83fd0c46 0x1abc46786dd04b2) (w 0x20ec42785490d66 0x1f0c38687050fba 0x1a4c29289f70f7e 0x113c27885990736))))) (q (q (q (q (w 0x23c44e839b1596 0x84a407c8a710d2 0x4140a04927924e 0x11c4064892692df) (w 0x125c3df870d0f66 0x12c1cd888d0212 0x89c43b4927889e 0x152409d82030c4e)) (q (w 0x1d1451e854d124e 0x2a8c3df870d0fba 0x424181864f0dba 0x1f1c384877903d2) (w 0x1c144278525111a 0xe6c22789f70f86 0x2a3c533817e924f 0x4fc0a080c9033a))) (q (q (w 0x21dc37b828b11fe 0x1e9c35f86f90426 0x13bc27483cb06d2 0x1b74305892709ce) (w 0xc0c1b7864f057a 0x22345518109121a 0x2294434804b03d2 0x1c3438f85250dce)) (q (w 0x1f0c382884f0f7e 0x27dc3e387090ef2 0x203c047889d089e 0x164c45046bf8736) (w 0xdd237cc1b7037e 0x1e9441c87098f0e 0x1b84305860d0796 0x1c0c32782b70dba)))) (q (q (q (w 0x354239837d0df2 0x13bc2748099110e 0x14942d685a90096 0x1efc38687b30eca) (w 0x27dc3e18705109e 0x21dc17b839b089e 0x29cc44348ff840e 0x229435f88ff0132)) (q (w 0x23c025839b113a 0x1afe40786e710d2 0x2572407c16b07a5 0x1afc53c48ff8a4a) (w 0x14fc3378469011e 0x2a4444e408f8b52 0x249e44d84b70d7f 0x21a42d78203041a))) (q (q (w 0x16a43378687011e 0x2a4652786d294cf 0x2acc16c447788ee 0x10bc0ec8afa9597) (w 0x2a3c32388a503b3 0x14941d984170816 0x21a41cd887700ca 0x84c185830f091a)) (q (w 0x16a4344804b14ce 0x2992581c66f0b5e 0x21dc44388a1037e 0x2c4e28b86d69613) (w 0x2c56158825d04be 0x2c54410866308ed 0x14fc26483b30816 0x1a1c2d6804b091a))))))) (q (q (q (q (q (q (w 0x16bc2d4868914ce 0x2a9223bcb030cde 0x11dc103832f0736 0x19bc344886903d2) (w 0xeb453b44778b52 0x1a1c533853f0992 0x2272533c5a90cde 0x1a1c23b8a67096e)) (q (w 0xc0a23bc5a90cde 0x23c44d4a67856a 0x2a96292889c94ef 0xfac581c50107a5) (w 0x2c0a58ac487090a 0xac24185138a26 0x12b458a80b50016 0x19bc1d684b708b6))) (q (q (w 0x2a9628e8aa50096 0x22741d6845b1241 0x12c337868d061e 0x1aec52e4b038b52) (w 0x137c2c88479049a 0x2c2453281b70df2 0xe6c3738877110e 0x16b42d481e90cde)) (q (w 0x81c434847714ee 0x1940ec4b09841a 0x105c4528877151e 0x7661cd848d0766) (w 0x2bb62178aed0a9d 0x764581841313fd 0x29dc55286e70096 0xc3c103886908ee)))) (q (q (q (w 0x19bc584868d0616 0x116c44e41d98b52 0x2a8c0258517122e 0x29dc55281e90736) (w 0x22724ffc86903b2 0x2a6644688871532 0xe6c0ec89ff096e 0x76653b886903d2)) (q (w 0x80c1978a1f14a5 0x12dc22d8b1493ff 0x1e5c56e4a1f8766 0xdf44fb87bf0e1a) (w 0x145c242848b089a 0xe6c44e804b1322 0xa2454b88a49547 0x84c15f8a26952f))) (q (q (w 0x2a8c3418a97144f 0x287c20b83ad113a 0x76402589910dce 0x864434847714ee) (w 0x11dc4ff887688ef 0x12c53b81d91322 0x12c4c889e883b3 0x26604c821288ef)) (q (w 0x1a8a4f4c3ad13cd 0x12c1d983d103b2 0x2a5e1ca8592943f 0x180432186ef0d7d) (w 0x19b422f800b152e 0x19bc16f82e7143e 0x21a42d685af0b52 0x91c29f81d908ee))))) (q (q (q (q (w 0xf3410682830496 0xb7e02583b30816 0x1afe30086430ddd 0x287e161800b152e) (w 0xf344c8853f05e2 0x2a8e34483b30816 0x2c35fc1df0d7d 0xf34336845f154b)) (q (w 0xb9434483b30816 0x91c14182df1546 0x16bc2d681d90a7e 0x1a8c337804b0b52) (w 0xecc1e8824b03b2 0x12dc4f342df8096 0x12c16f82e5875a 0x279e02582e485bf))) (q (q (w 0x16bc2d48683124d 0x2a493c869011e 0xb0c5524aa3805a 0x2a9634482ef05ea) (w 0x299250fc2e1143d 0x117c243858d0c86 0x6dc35f800b03ca 0x249c3438a1f05e6)) (q (w 0x7a4337839b154a 0x21a42d685af0b52 0x14fc0ec84771322 0xb7c1068283048e) (w 0x279c1d9840b079a 0x1940a042df8096 0x11dc16f80988d7f 0x14942a640998096)))) (q (q (q (w 0x11de24684c885bf 0x23e04780991135 0x89204cc0d10285 0x1dc41814927837e) (w 0x12c4ee49918e1a 0x29da4eec45b096e 0x12c1d949e793ce 0x29960b3817e943f)) (q (w 0x7a41cd89e71531 0x287a4f3c08f10d2 0x250c2a749dd93ba 0x50250fc4991287) (w 0x17bc2c74a99961e 0x1134450837d15ea 0x1e6c24989270782 0x1c3438287bf0e92))) (q (q (w 0x19bc2a787dd0fc2 0x1c16103887703d2 0x20c386c2ad0149 0xddc0b3824d0016) (w 0x69c50487498326 0x3fc382843110b6 0x105c205841311ba 0xe6c34183b300ca)) (q (w 0x21a42d685a90096 0x279c1038877041a 0x149429f81d90dde 0x11344c34705913a) (w 0x5c442d89170862 0xc2c4f9819b034e 0x1a3420b8413061e 0x19bc1cd870513ba)))))) (q (q (q (q (q (w 0x29dc2d4804b0a7e 0x5c644e852513ce 0x6740258749151d 0x932382c19f10b6) (w 0x2c0b4807d0e1a 0x1c1418a8123032e 0x277420b840b0826 0x5c40ce819f10b6)) (q (w 0x21a4025853f0dde 0x279c1068a7703b2 0x5c653b804b05ca 0x2bd2172c3950915) (w 0x21ea18ac66315a6 0xb1c33647058a4a 0x115447f474988be 0x59c06347e189d6))) (q (q (w 0x5c444348ff81ca 0x81c43b408f811e 0x2a6c4534171911a 0xeca047c1d9011e) (w 0x2a9c3f441d99512 0xb7a48bc54d0192 0x1a4c35a42df8fba 0x261e19888868d6b)) (q (w 0x16a433784c50d1a 0x20422249dd811e 0x23a4f3c09f014e 0x67453f4a09930e) (w 0x2bec2a7804f00c6 0x1efc42587970fba 0x22945238525085e 0xa0c44d8877113a)))) (q (q (q (w 0xe6c37389ff144e 0x12fc1d984170816 0x247c2d4866f0d1a 0x221c453808f0096) (w 0x1a2248fc9dd1412 0x16a4337891f130e 0x314233491f811e 0x291c4728afa93bb)) (q (w 0xd3c28d817e93ff 0x289e29f869f068a 0x226c44e89ff1149 0x1fe42c249ff8dce) (w 0x12fc3464a778fce 0xcac2d48a7f8cde 0x1f145234a8f811e 0x1e761df879d1046))) (q (q (w 0x52c5134a9b8706 0xa4233866d15ea 0x9340f082c5000e 0x28642c785930bde) (w 0x2a6c45e879d06fa 0x247c16685ad0736 0x16a4337868d041a 0x81c458808f0656)) (q (w 0xef452282249537 0x1b40f04a4586fa 0x164c31e85ef014e 0x1b4050463d8b1e) (w 0x22f431e8397004e 0x1bdc0018055124e 0x35c1e587a71066 0x11bc23984e9019e))))) (q (q (q (q (w 0x1d143d981b1148a 0x230c52387bf1096 0x10c4214842f10c6 0x22c4441844f1536) (w 0x102c1e883cd059a 0x12c1d983f7082e 0x81c2d485ad151e 0x247c0f4839b011e)) (q (w 0x1bde233866c8c7b 0x932458c1a5011d 0xc4c3368a270106 0xcac00d802302aa) (w 0xc4418989f28047 0x27940c286bd0cda 0x22c4011804b149e 0x105c29f800708ce))) (q (q (w 0xecc1e8863d079a 0x8340478a8f0096 0x9f2011c66f0b5a 0x8c4ec800b02ce) (w 0x12c1d984170826 0x1a2444d808f151e 0x23c19585a90cde 0x20e262868c8047)) (q (w 0x16a4337832b0046 0x30c0c84023811e 0x161231ec2cd0cda 0x1fe436e8a6d0c4a) (w 0x20d43f3884f0e9a 0x10bc3f9879b0f3e 0x6fc2bd8a7d114a 0x14740f4863d0d22)))) (q (q (q (w 0x1af656d858e8c7b 0x164a458c5f71486 0xb2c00381e1072e 0x22c41e9869d0cda) (w 0x129c31e88a1144f 0x91c166839b0946 0x84c144828b0496 0x11841e9463d8096)) (q (w 0x2482458c8b1144e 0x12940cc49218236 0x2214144863d1242 0x84c14582cd0496) (w 0xccc34386e70096 0x18f60d284bf0d1a 0x1dc4490c84b0e89 0x221431e889a8ee3))) (q (q (w 0x12c109824b0d0e 0xb3425f868d0666 0xeb4346833310ee 0x16b42d4866f097e) (w 0x18f6011891f011e 0x782442c6e70c8d 0x29f40518593004a 0x18c3ce885b06fa)) (q (w 0xb344ff889b009e 0x26723cec89d0432 0x54446489ff88be 0x105c20581ab014e) (w 0x18c14e8aa09193 0x131404188c910b6 0x7a4452842f0f3a 0xecc20b840b0736))))))))) (q (q (q (q (q (q (q (q (w 0x8641098283048e 0x5340cc479d8096 0x1e74344868702a6 0x84c1418289110a) (w 0x105c20584130432 0x1bda3cec04b0766 0x17e4126834d02da 0x15d432b86910daa)) (q (w 0xf2c3d388330fd6 0x67452789e502fe 0x228427384e909de 0x20c43f985490a9e) (w 0x212c3f387970fba 0x113c52387bf0f8e 0x1494101842f056a 0x21dc44688a51136))) (q (q (w 0x20c34486e7113a 0x19bc2cc879d125a 0x16bc2d685a90736 0xf44011891f011e) (w 0x12c31e83b307ee 0x5b60b5817e8047 0x562011c023114d 0x18f608d89e5034a)) (q (w 0x1aba3ceca7d08dd 0xc4437b47a78baa 0x69413e89f302ce 0xf4418ac417062a) (w 0xcac34684bf0766 0x16b42d4804b0cde 0x11a4352808f0a7e 0x277433647c78046)))) (q (q (q (w 0x64c1a480c30d46 0x12fc44e48c993e6 0xa240d28198923f 0x277619982130516) (w 0x247e025891f0d1a 0x19bc28e85250f8e 0x1c72513c08f0b52 0x128c4f1866d0186)) (q (w 0x92c1458289123e 0x12fc34683330426 0x1c7616686a50096 0x247c522c4130765) (w 0x184a38ec04b0e3a 0xff413f891f959a 0x233c12c862306aa 0x1abc35985490dba))) (q (q (w 0x20d441d87dd109e 0x291c3df87c31096 0xeca3e1c4f10d26 0x1f1c3468413097e) (w 0x289c3e1871d0656 0x12c1cd866f0b32 0x8c04785ad0b52 0xf4420983148e3b)) (q (w 0x20c34684bf0766 0x16a4025866f0656 0x1a94047853f0b5a 0x69446443158046) (w 0x12fc1d983d1082e 0x14fc02580830d1a 0x1f1e02589dd059a 0xecc25f89d51135))))) (q (q (q (q (w 0x20a464c4130096 0x23243e349d58666 0x16b42d4866f062a 0x1c7401186a5011e) (w 0x1c7622d84ac862b 0x1aba3e3c2cb1439 0xe5441d848b09ce 0x12643df89291096)) (q (w 0x3fc349839b0a4a 0x190c2e98601113a 0x1a941d983cd0816 0x27a40a2804b151a) (w 0xccc10986ef048e 0x19bc26280830656 0x14fc2d785a90096 0xc5401186a5011e))) (q (q (w 0x5ac35186f6828b 0x46c08881970596 0x84c125828b0512 0x1a9419583330292) (w 0xd343364149859a 0xd1c579434f869e 0x119c3e3834f032e 0x14943e146f78222)) (q (w 0x105c08c86f68f87 0x12fc0a583b307a2 0x19bc0a281490d1a 0x23c2d685a90096) (w 0xc5416680230d4a 0x12c2538a44828b 0x1ac20a2c315028a 0x19b20a4c5dd06ae)))) (q (q (q (w 0x66406184a313c6 0x52e125811b0322 0xc561e589410fad 0x1a321a1c34306d9) (w 0x6940a5436d8662 0xccc109828b0512 0x18f4352804b0656 0x19bc25f836d0096)) (q (w 0x8c04785ad0b52 0x5160a28a088297 0x29f2253c8450f4d 0x11bc2e9837d0b1e) (w 0x212c41d87b30d5e 0x113c34989f70f7e 0x16b444e84f10736 0x226c011814b0b52))) (q (q (w 0x19bc2d481450106 0x1f0c44e4145811e 0x260c316414b910e 0x183414c85ad8dba) (w 0x1bde08c831a8c7b 0x16423e1c4c50d0d 0x1f0c44d47c795c2 0x12fc198814a8faf)) (q (w 0xe6c33785990d12 0x23c0a287d70d0e 0x8e011866f0b52 0x203a047c3270d11) (w 0x24440cc8195082e 0x52e1f68590828b 0xf0a3ebc4c706d9 0x1941c18227153e)))))) (q (q (q (q (q (w 0x25061be848a9193 0x11ba4eec40b0acd 0xe0c35cc6b9156e 0x2826511822693d3) (w 0x1fc2513c45b090d 0xcac37b4a459096 0x2a3e32985808def 0x2adc3594a9b85b2)) (q (w 0x2a8625b868c953f 0x89a552c3ad0991 0x19442d04aa780ca 0x11c2579c497159b) (w 0x181436e4a9f953e 0x2c0e522884895eb 0x213a4e7c9cf0db9 0x13043454b09906a))) (q (q (w 0x2c563768688961f 0x16da58bc66f0b86 0x2c6633785bf0aee 0x1fd258dca3f078d) (w 0x2c7635889df93be 0x14cc2544b1f8b0a 0xafc583818c9643 0x118429784a8960f)) (q (w 0x2c9623184ae9647 0x11ca593c679024e 0x1aba594c38312aa 0x2cb62bf8b2b8c96) (w 0x11c2597c9210f7d 0x2012598c8d1127a 0x29f42394b338fce 0x2cde30285a6966b)))) (q (q (q (w 0x168c35889770ff9 0x125a4bbc5730baa 0x1e7a59cc5a712a6 0x20fc3ff4b339666) (w 0x124025831c9677 0x2cfe0db82f4967b 0xf0a5a0c4150c39 0x18444c54b4395fe)) (q (w 0x19442d24b458c1e 0x2d2647283c2968f 0x207a5a5c5770b65 0x20043168b4d906a) (w 0xdcc294898a969f 0xfec1ed85dd06e2 0x18c431686df0dba 0x212c41a881b109e))) (q (q (w 0x7c42d387fd1002 0x18c25a8c6050d26 0x2d3c2d14b539036 0x18144bb4b4f8baa) (w 0x24f424b49778d26 0x2d5622783a1123a 0x2d3e2b98605169d 0x3bc0af801f05e1)) (q (w 0x2d6646d862c96af 0x16825adc6050b41 0x20d43fa4b5d8c96 0x2d7e4d6857e8feb) (w 0x20025b0c5d30da1 0x24ec4244b099612 0x24ee34989ce9093 0x1ed2401c8231005))))) (q (q (q (q (w 0x14d42b647b59676 0x10dc299856c939f 0x2d8e287856e9677 0x2d9629784ff0ad1) (w 0x1ac23fec9210ff9 0xe6c2dd49218baa 0x175458f45bb8c06 0xef42c24b1f8706)) (q (w 0x175453b87ba96cf 0x16144ef86b68f77 0x12bc2d4831c93bf 0x1fde41187f68b53) (w 0x29de0ae801d02b1 0x2da633785bf0d19 0x2dae37685c30d1d 0x1e6a5b6c0eb05e9))) (q (q (w 0xf1c319879b969a 0xa525a6c0630866 0x19941774b6f8116 0x139c06486d316e3) (w 0x16125b9c46f08e6 0xbbc0db866516c2 0xe6c2db4b7585ea 0x83418c4b7783d2)) (q (w 0x2dee226849696f3 0x1c725bec16906a1 0x32459f471d896a 0x2dfe2f586d0967f) (w 0x125c2c18a450f7d 0x1efe2b983a10706 0x16da4d1c2851345 0x14740cc4a458086)))) (q (q (q (w 0x1f9c3cf83c49703 0x2e0e07984868f3f 0xf1a5c2c66905d9 0x10cc1e34b8786fa) (w 0x2e2e33482f09713 0xa5c6c3e70add 0x18c1e346ff8dfe 0x2e46108831c971f)) (q (w 0xbc25c9c08b0331 0xa3418c4b9583be 0x232c144831c972f 0x1e6c1e24b99857e) (w 0x2e6e21986050c62 0x232a5cec5730b45 0x2c2c1784b9f8cee 0x2e8652483c29617))) (q (q (w 0x2e8e0f4836f062d 0x18b25d2c29d10b5 0x228a41ec83d1312 0x157c0af49898742) (w 0xc5c1458198974f 0x15cc2d2428b86f2 0x1a443684ba98742 0x174c34886d49757)) (q (w 0x2ebe5028494975b 0x2ce252ccb9914b1 0xc625d8c6050742 0x2c243714bb3808e) (w 0x1eee3dd8472976b 0x1212400c8351001 0x14742b44bb78a12 0x2eee2bb85b09773))))))) (q (q (q (q (q (q (w 0x121a598c44f1661 0xa744524bbd8042 0x2c7a5e0c85b177f 0x4640ac4bc38d26) (w 0x2f1e2c386ce978b 0x28de1e58a370f21 0x2f26012826303c9 0x2a2211ac6730469)) (q (w 0xd340614a898ce2 0x23e339808e8187 0x2c1a1a6c6711541 0x19cc37b4aa1864e) (w 0x2bae33b8aea8def 0x100a0a2c1a90289 0xa745a644038a56 0x1bf637e8002960f))) (q (q (w 0xa37ac6f50005 0x1c5405940038df6 0x2ce38b80b28df7 0x91238ac7510489) (w 0x1d5c12247178ea6 0xa063ae8280848b 0xf2a19ec77d0679 0x1e941e547518f46)) (q (w 0x1d5e3d483ca8ea7 0xf2a3aec7ab0795 0x1ebc20443cb8f5a 0x10263d884088efb) (w 0x13523d1c7cb09a9 0x1f3c26a47a58f9a 0x1ea63f5857489ab 0x15d23d5c7ef0ae9)))) (q (q (q (w 0x20ac32b45758fda 0x1ebe41686568f5b 0x195a3d8c8310cad 0x212c37d4657905e) (w 0x1df6425877c8df7 0x2ca3d1c84b0f45 0x20fc19e40b3907e 0x1e9641f87a4867b)) (q (w 0xa023d6c83f0f59 0x208c20442819046 0x1ebe41a87ae8813 0x1c4a393c7e70e4d) (w 0x20dc38a47138f1a 0x1d4641b87508e2b 0x1c5a37ac8390de9 0x20e43a947179072))) (q (q (w 0x1c6e419871a8ea7 0x1d0239dc8330e75 0x20cc3c847419066 0x1e4641987a88f1b) (w 0x912001c8150005 0x20543ab4245902a 0x1cbe3ed872e8eaf 0x1bf239ac7db0e69)) (q (w 0x1f6c3ae46fd8fb6 0x1e163c587848ebb 0xc5a39bc78b0e6d 0xf3c484478b95d6) (w 0x1f2e2e689ee8f53 0xb523e6c1bf1535 0x285a3e7c1bf1326 0x6f43edc2b9056e))))) (q (q (q (q (w 0x7923f3c2dd05ae 0x1fae1788b0b003e 0x1f3e4d288d90f9d 0x1c2c3fa8a8f05a9) (w 0x175435888471082 0x19dc2db47ed837e 0xc0240ac2070fdf 0x20ae42a88238ef6)) (q (w 0x20b62fe82690da5 0x121424583ed0cc6 0x20c6284882f9232 0x160c12983df1315) (w 0xe8c56148338b02 0x20d624a849908ae 0x1592416c82d0d9d 0x117c0054837886e))) (q (q (w 0x1dac3fb85809073 0x1fb416a864b107f 0x1532425c5d5037e 0xdf4244490989ce) (w 0x1fb4327884a9327 0xa14147809e8fdb 0xbd45e481849097 0x23d4595858093df)) (q (w 0x114450a4a9b91b2 0x10bc1e34aeb88a6 0x2d3604d84749657 0x28b41e34bcb8286) (w 0xbd40db8582945b 0x11d423780c90ca2 0x2f3e13285fc979b 0x2f364ab88d91799)))) (q (q (q (w 0x26944ab89cd05ad 0x2b1e5678ac6939b 0x2b3e33884b70d15 0x2f460f681f3142d) (w 0xbbc014826503c9 0x1b5c369866505da 0x2f560808ac297a7 0xf2a4e1c5211385)) (q (w 0x4fa5ebc427085a 0x1b725ecc22705fa 0x15143138bd70d32 0x2f7633286d497b7) (w 0x1fc04082f30bfa 0x18aa5efc1851792 0x148436d875d0bae 0x1d645ed85490a4e))) (q (q (w 0x20ca5edc3710eb6 0xaec10d86e10a4e 0xc04182864f0ca6 0x2f7c2738bdb1386) (w 0x188410c80c9026a 0x12ba419c29b0532 0x189c3714be18cc6 0x87c1824be38a8a)) (q (w 0x7c45ce421f827e 0x2f9e15d8a1697cb 0x2fa611282ff0382 0x7040f780cd142d) (w 0x8a41138bd90376 0x14e42308a4097b3 0x1ca44134a418d3a 0x118c09280c697d7)))))) (q (q (q (q (q (w 0x38c0b382c317db 0x7042eb8a1497df 0x1d7440585e897e3 0x2fc63058bf097e7) (w 0x7bc5facaeb08dd 0x8a411381c10afa 0x33408286fe97ef 0x2fe60a1814101a6)) (q (w 0x2fee08080cd0279 0x2ff602c80510dfd 0xf2a5fdcbfb17f2 0x15442a784ef0a4e) (w 0x25142a64bff97ae 0x300627485211386 0x1bfc15d81010601 0x6ec0f781eb0eb6))) (q (q (w 0x300e11482270382 0x404602c2bd0601 0x301c5fe8c02980f 0x300e274846e97fb) (w 0x302627485210a99 0x302e31984e71375 0x303606481b705e5 0x2ffa607c69f0da5)) (q (w 0x2340524bff9812 0x304e04481989823 0xe6260ac1a710b5 0x3ec0054c17805a) (w 0x306e0f885a49833 0x2ff260ec0650451 0x2ff61e5877b0e9e 0x145c60fc0f90909)))) (q (q (q (w 0x308e07d84849843 0x2f8a5adc57316b5 0x1b725f1c54717b6 0xf2c305862b175a) (w 0x139c27784e90a86 0x2f8c1b88bdb0eb6 0x2f6e32782fe975b 0x182c34d84ef1315)) (q (w 0x270c37186e10a92 0x1941c183c69387 0x30960f7830297c7 0xc0406981ef17cd) (w 0x87e603821f060a 0x304a5f3c5d30c55 0x10b42a84c138256 0x2f560828bd4885b))) (q (q (w 0x150c23a4c278606 0xa645d688331386 0x1c7a419c19d0536 0x17542bf49c39246) (w 0x30a62788550975b 0xd62615c6931241 0x2b0a616c7150efe 0x7bc617c0d3019a)) (q (w 0x1a5c18184710eaa 0x30b2618c64f0c9a 0x87c61886b3066e 0x1b6c2908bfc843f) (w 0x2ff631885490c16 0x29c2618c6970d65 0x9d436f4c338baa 0xe41124c3584e6))))) (q (q (q (q (w 0x1d3c39480510282 0x1d4440485e6986f 0x30ee0db82249873 0x9cc1388bdb1869) (w 0x30f630986dc97b7 0xa8461fc7150ebd 0x2dbe1bc8b6e9883 0xc12621c6530b49)) (q (w 0x87e10f827304e2 0x8943b082710541 0x11d41c5857d0dea 0x4e409a8101020a) (w 0xbfa10fc253043e 0xe2452b4c4584e6 0xf5c5964c478bc2 0xec2d24b2d8bc2))) (q (q (w 0x9d41388b9c9893 0x16406981429897 0x11d41c48aea989b 0x10142d04c4f88e2) (w 0x312601c8c4898a3 0x13e2629c5730afd 0x1d5c56187d5019a 0x40437a4c558456)) (q (w 0x1a6c3704c57820a 0x1d8462b830298b3 0x315e62082a10576 0x122262dc5731891) (w 0x174c3674c5d88b6 0x153c1fe86dc98bf 0x9443584c618a4e 0x2b7c3584c638bc6)))) (q (q (q (w 0x319e21083c498cb 0xc82634c431078d 0x30340a14c6b841a 0x30363948051186e) (w 0x8924b7c05112dd 0x2c42384c37802a 0x10a41e540b1819a 0x70402c822898db)) (q (w 0x31c6393813c98df 0x8a260ccc191135 0x1b82639c1430e96 0x14742554c7586de) (w 0x184a63bc0ff0736 0x1a6c36f48139026 0x31ee153824c98f3 0x10ec30a83ad0839))) (q (q (w 0x218a63ec53b011a 0x202c2f248638a2e 0x8342d94c7f8eba 0xdc41ac4c818c2e) (w 0x320e50683c686b3 0x174c31f4c858a9e 0x283c2a84c878c06 0x32260f985a4941f)) (q (w 0x30340a18c4d18a9 0x11442374c0d8e52 0x322e1bb824c989b 0xf1a646c69f0da9) (w 0x1ada647c725161a 0x93c12885810c96 0x1ade47a88d904a6 0x1adc4918bdb0541)))))))) (q (q (q (q (q (q (q (w 0x1e843cc87970ef6 0x1ade1c383c28543 0x7c42c18b050449 0x1a741e94b058ae6) (w 0xc1436d8be497b7 0x50438f88ed137e 0xdcc3ac4c9183e2 0x325630186dc9927)) (q (w 0x3fc64bc39b0955 0x16c4146824c9933 0x17cc330869f0b6e 0x2fda64dc6d70da6) (w 0x255c6238a57043e 0x1f4052421f91ea 0x121c1f5839897ef 0x1c0738c9d890a))) (q (q (w 0x328634f86d0993f 0x2b0c5fd88ef180d 0x16e25fdc22b0796 0x1d2c1124ca38c2e) (w 0x329606481b70286 0x121c653c37d0785 0x2c39280fb161a 0x3fc095839b0282)) (q (w 0x12dc64f84ad0952 0x3032654c67108b6 0x2f8c51687a109de 0x32ae4aa846e981b) (w 0x303664285271819 0x3d43798c3b1475 0x7a40a0800b0e4a 0xc6407f812f024e)))) (q (q (q (w 0xc9c15f86711196 0x2bc40f48ca49197 0x4b4466831d14b2 0xafc19388cb06f2) (w 0x232e0328671111a 0x274e24289d3090d 0x1d7261dc77b100d 0x8aa652c5270a42)) (q (w 0x2fa2656c5270a42 0x1d3c46c85830376 0x215442686530ef6 0x226a5f4c6e11426) (w 0x300a657c0651952 0x25ec3a24c0388a2 0x10a40698bfa92f7 0x30045168bcb0842))) (q (q (w 0x32c649186de97f7 0x1e8a659c6670965 0xf2c65687b302c2 0x1bfc561846f0e5a) (w 0x89a001caeb0006 0x1bcc2f187a398ae 0x1c7c3928a5711da 0x34c001896f0e42)) (q (w 0x10c42108429019a 0x13c43498a2d1796 0x28b2001c37306e2 0x216c64d843109ce) (w 0x19c42e18c7d075a 0x10c43d14cb58dce 0x1c9464288ed0de6 0x2f540a08c910e3e))))) (q (q (q (q (w 0x2c140e081bb0eaa 0x26a41e98cb51146 0x229c37383691482 0x18841b883730006) (w 0x15041378be88007 0x1a4434f8c0d049a 0x1b5c4ca85f30cca 0x13c445386e706d2)) (q (w 0x4040828bfb09ce 0x228400181e31802 0x1c5c0dd85828007 0xeac2db87930ae2) (w 0x2f8c1e184210736 0x1c8439288d9161a 0x7a41b882fd0282 0x1e4e0f781eb03e2))) (q (q (w 0x326c34e83ad07a5 0x1b9c1b489951352 0x19c427384f1114e 0x170c3c98bfb0b86) (w 0xc0f881ef1146 0x19c465788a114fa 0x245a001c8cb00ca 0x12dc241848709ce)) (q (w 0xe6c1e1479388b6 0x4ac39284af161a 0x12dc24247a38286 0x1e8c60c491788b6) (w 0x14e429d89d30192 0x1474338879306fa 0x226c22d84b7193e 0x26a23d1c00300ca)))) (q (q (q (w 0x2fd24e9c6e706d2 0x34c394895712de 0x15345e587e90fbe 0xf4c4e988a709e2) (w 0x108421485390a76 0xf4a5f4c51d190a 0x2fa25fac5390a76 0x232c00187a314fa)) (q (w 0x1d2c0a0400380ca 0x1e8e46682ee8e97 0x1e4e3c9837d1909 0xf1c58687e317fd) (w 0x1e843948bf9085e 0x226c53e842f078e 0x232c0328ca9114a 0xc45248cb8006))) (q (q (w 0x10bc28e87928007 0x226c1c18c848f27 0xc21788a10f26 0xe03288cb0a3a) (w 0x1e4e0a1831f0a9d 0x84046840b0141 0xe641e984a900fa 0x245c1f5850317ea)) (q (w 0x116c25b80f9090e 0x1d3c10f48cb8ce2 0x1e843cc877b0e52 0x67c2a28527078e) (w 0x152210fc4f100ca 0xa8456e4be99906 0x7bc1cd87611192 0x114457584a90ea6)))))) (q (q (q (q (q (w 0x11d423780d3089a 0x178c6208bd88543 0x1b84357837106e6 0x1ca43a789231082) (w 0xa843de87b312ca 0x87c5f484210852 0xb341938683111a 0x1884032819f0ce2)) (q (w 0x1b9c453869309e2 0x2e644668bcc8543 0xf1c4468799025a 0x1941668545043e) (w 0x6dc4f5476189e2 0x23340f480c915e2 0x4b45cc831d14b2 0x9444ef48c9857e))) (q (q (w 0x2f6462081bb0bc6 0x2134370837106e6 0x277e34987210e8e 0x27ae5e683530441) (w 0x1d84464888d13be 0x1d862788065033e 0x7bc3c283591425 0x19542288aeb0796)) (q (w 0x11d423785e301a6 0xd661108a570842 0x277c5f483d512ae 0xa84446851d17ea) (w 0x13c43498761064e 0xb3431086e7114e 0xa86032819f0ce2 0x1d8627885d514ad)))) (q (q (q (w 0xc9c446883317f9 0x216c52b8bcd0bae 0x23644ab877b033e 0x22843b088a706d2) (w 0x15fc5f8858294af 0x194422980310dba 0x3d4239800b0c9a 0x150c2748bdf0192)) (q (w 0x229c1b48a5709ce 0x248c3f1881f0ec2 0x2c34505895711b2 0xf1c3d087990f2e) (w 0x29f415088a5085e 0x1945f788cb1136 0x67410c88a110b6 0x216a150c003033e))) (q (q (w 0x232e0cf819d1196 0x89c5f2827518ad 0x1e5c3bd874f137e 0x311c1ac4bd98f42) (w 0x87c4ef8be912ae 0xe0c0cf84f10d26 0x23642bf421f80ca 0x13bc5f18c390f32)) (q (w 0xd661c1854709d2 0x2f924efc1f117b1 0x2bac301846f0f6a 0x10a41cd83a5083a) (w 0xd644ef8be315ba 0x15cc58281c10376 0x23421d8c7d1146 0x274c5fa83d307ee))))) (q (q (q (q (w 0xb3410f88a71482 0x1941c1819f10b6 0x2f4c453421f8c42 0x232446684e709e2) (w 0x864193812d1732 0x295a1acc8a10ce2 0x229c1b488331816 0x1d8449187e3103e)) (q (w 0x282c3bd895711b2 0x1e843cc8797161a 0x87c452842f17c6 0xe0c0328359111a) (w 0x67c450885b1136 0xe00182a11196 0x84a10fc6950d5d 0xa862db85b1051a))) (q (q (w 0x11c21acc95908e9 0x2d8220ec54d12b2 0x136c351483386a6 0x2e7410d862c9193) (w 0x2a465c4e30b02 0x251436e49df88c6 0x22c0524a578a9a 0x2de25ecc2a716c3)) (q (w 0x3e43d14b7986f2 0xe001889c8f47 0x18725f8c089013d 0x13c446a4bfb881e) (w 0x2ffe3ca83aa97fb 0x15fa605c06118d1 0x12a2606c3810bc2 0xfb41cc4c198736)))) (q (q (q (w 0x1fe44db846e988f 0x2f540fb830298af 0x31a63ac87550dfa 0x320e1fe83f90b41) (w 0x2a4044807d0015 0x1bc0054c91814e 0x5d40524c9f80d2 0x32be0ff83189953)) (q (w 0x32d628384fb07a5 0x32de33884bf0d15 0x32e60cf84310a9d 0xbba65dc0ff062d) (w 0x1a4c4954cbd81d6 0x1eb44264cbf8c0a 0x181434985ac9983 0x330e374868a8b5b))) (q (q (w 0x124a662c6eb0d9d 0x19cc6614cc78a3a 0x14242454cc9898e 0x33362f586ce9997) (w 0x57a667c5871059 0x19dc5c847eb8fd6 0x12f408d89689723 0x29160208a4499a3)) (q (w 0x1252669c3a11421 0x56a66ac7dd11c6 0x153266bc31d0082 0x174c2bf4cd999aa) (w 0x3376036815e99b7 0x12ba66fc6e70d15 0xed2670c121138a 0x338e25784ad0826))))))) (q (q (q (q (q (q (w 0x572672c67108c6 0x339e03381ab022e 0x33a6303839f0b41 0x33ae31887b70aa1) (w 0x3362676c11f02b9 0x162c0f24cef89ce 0xfc0af4cf1805a 0xe6c2d84cf382b2)) (q (w 0x33de08d815899eb 0x33e61788b0b03c9 0x231267dc5f90da9 0x76c2c84b47968e) (w 0x1f742a44cfd8bde 0x19bc2e1868899ff 0x16c401185b29a03 0x231449e8ab09a07))) (q (q (w 0x341e2bb85909a0b 0x34263dc87f70b05 0x163a685c5c90d11 0x174c686c5bf0aee) (w 0x2e5e1488b969a1f 0x48c688c1290015 0x345622d84ae9a27 0x8d268bc2111631)) (q (w 0x2ece15f86731766 0x340a685c6e71a15 0x346633785bf0aee 0x346e33785bf0d11) (w 0x30e268ec60b0db9 0x41c37f4c3984ae 0xf2c41a8d1f8206 0x100c3be4d218456)))) (q (q (q (w 0x248c471860b073a 0x1df64a985a08807 0x24cc6854d238932 0x15cc5d64d0b8bd6) (w 0x349e4a985a49a4b 0x2bd44c1c9830c55 0xdf42414d298c0a 0x15cc1c189ae9a57)) (q (w 0x34be25a896c9a5b 0x2bca698c0611711 0xf12579c8e3137e 0x142436b4d338f2e) (w 0x34de505884e9a6b 0x1b7a502ca0515e9 0x2d7c2394d399612 0x1dbe1b2876e9a77))) (q (q (w 0x2e5269ec44f1761 0x4bc68a4d3f81ea 0x295652a84729a83 0x296a6a1c5730b01) (w 0x115466c4a5b81ea 0x125a6a2c4eb0a3e 0x15dc3364d478212 0x352e15a82d69a93)) (q (w 0xf0a638cc710ed9 0xac2424d4d961a 0x200c2d24d4f8906 0x2d3409e4d518eee) (w 0x354e4ab846e969b 0x2a8a4f6c07113d9 0x122417a82ef0586 0x355e3018d189aab))))) (q (q (q (q (w 0xb5a6acc96508dd 0x6d42b34d5b9356 0xcb40ea82f49abb 0x277629989dc9abf) (w 0x12ba6b0c4110331 0x9940f04d638cea 0x359e2c684889acb 0x55a411c8230f91)) (q (w 0x35a607481850036 0x15b26b5c6e913a1 0x1c2c3fd44398872 0x12b420984ae9adb) (w 0x19c425b84ac9adf 0x35ce0ce81849ae3 0xb5a6bac33105dd 0x25a26bbc8290eca))) (q (q (w 0x1cc0aa49698976 0x19bc34340738356 0x35ee3a382289af3 0x121a5dbc4c1176d) (w 0x1eb26bec48507d6 0x29843d84d7f856a 0x19bc2e186869b03 0x36162df8d789b07)) (q (w 0x361e20f84e70acd 0x362625480490959 0x35f26c5c50f0ad1 0x12dc6c44d8d81da) (w 0x18726c7c67108b6 0x16dc2d8820f0832 0x12ec37686869b23 0x12ac6c88d938ce2)))) (q (q (q (w 0xec42db80470976 0x17ac2c84d958ce2 0x366602384ae9b2f 0x236e2bf88db0c55) (w 0x366e1e188e51a8d 0x6a42b44d9d80ca 0x368617385909b3f 0x15926d1c6591ad5)) (q (w 0x161c3434da58a3a 0x369e48c8ccb0cba 0x26726d4c0610281 0x116c25c899d81da) (w 0x2e365c686d69b57 0xb526d6c50b0909 0x6cc2b74daf8eca 0x36ce22f84849b63))) (q (q (w 0x17fa650c5eb1941 0x15dc2c94db584d6 0x356e6ad84729b6f 0xf9c24186630d9d) (w 0x2040c04db987c6 0x36f60d485669b77 0x13926dfc2690bfd 0x171c3464dc189fe)) (q (w 0x1b2401582f49b87 0x164c2c88a43072e 0x371619781d5069a 0xbba6e3c9470dc5) (w 0x23126e4c65f0cfa 0x3b448b4dcb8a4a 0x373e24082f09b9b 0x374622080810151)))))) (q (q (q (q (w 0x19026e9c09b027d 0x120a6eac649081e 0x18643204dd78a2e 0x376e1da84a89bb3) (w 0x12e607984b912d9 0xc824b6c32b0d19 0x11842564ddd86de 0x3786103823e9bbf)) (q (w 0xc8266bc11d19ad 0x13143454de38cf2 0x15fc2738c5e9bcb 0x379e16887ac98bf) (w 0xed26f4c6e70d11 0x14242414deb8096 0x37be103831c9bdb 0x56a6f8c0f305e1))) (q (q (w 0x33826f9c0210056 0x338633c80410086 0x37d6339832b0105 0xbc26fbc5c31bd1) (w 0x7f26fcc1d501be 0x98c0f04dfb8e82 0x37fe24085929bfb 0x3806446810912bd)) (q (w 0x277a701c9130605 0x19d425584ad0762 0x172425f896c93bf 0xa1c30e4e058cf2) (w 0x75416082ec9c0f 0x185c15286409c13 0x902705c6d7149e 0xc62706c203054a)))) (q (q (q (w 0x19d41d94e0f8cee 0xf0a708c5b30b6a 0x384e5d483a1043a 0x262a52ec67714b9) (w 0x1a1a70ac37106e6 0x26544434e178982 0x1a4c47d4e1981aa 0x98456d48fb89e2)) (q (w 0x19842c88adb8b1e 0x1b9c2f589850d9e 0x169413d81f89c37 0x15dc40a4e1d8b42) (w 0x1abc1ee83be9c3f 0xbc2710c5db0856 0x388e15f832701f2 0x3896278869314ad))) (q (w 0x32361268a4f1919 0x389e06780d70dfd 0xc02110c4f10441 0x238c47681091226) (w 0x1c53 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(17,127006949040225),(57,6789163011584847675537),(65,1108013065977659545),(66,8117490733721517818010),(71,140753059111093),(76,10330415389651463372805),(77,2793753),(78,13134536697924198768681),(88,12544200348019135275027),(89,126033542186047456325828627),(91,8191174119527472611470),(97,100067639189659),(135,14462490561363849658374),(162,1013422079700615318),(164,14020088513050473570349),(165,8560320698774472663204),(182,990912327162527892),(183,2695479),(184,127004800630824),(198,103366375415972),(236,77380329298372757644959878),(241,18740379517029239962648584),(271,1711436585126035547),(272,15385147560759206117436),(277,217709342736460),(280,92368640614409),(281,99517815898244),(282,104465887043734),(290,220455974060076),(316,1396146124410445839),(318,999883789940473998),(320,128452426897000134244352014),(325,8191183131675536392342),(336,609136625549358428175966994566),(367,1855536378965319712),(370,8449599696438547349637),(394,192970331111500),(395,855785096552431766),(399,2892057),(414,126035017979635242799349786),(417,1135011022027194523),(422,127557778972856),(423,1108009767241474203),(428,1589821251701473300),(438,1108013066178961561),(485,224306412503116),(513,15237519563324868132943),(515,9076626847213796114495),(516,128452427041132916653998094),(526,29319919527918515347783700),(534,12987016787981905797152),(540,77379554490087314904318097),(562,1153060609405452476),(571,1008925627770929239),(595,15790975944126590918748),(597,999917878962077846),(600,3121521),(604,990910129817165977),(618,126941712488478997090025498),(623,9335097462319832473764),(625,3481969),(649,139103053717710),(698,222108194734179),(724,40878487243817402008151532576206897302),(726,4612194984565821653040),(733,9076838540034976899143),(762,213856219611140),(765,1333088032240467993),(798,4501514520122959978537),(799,9445818464107210014801),(811,1909593318791725106),(858,1711436585126035516),(859,1477236207812411397),(860,37782916774054983438467132),(862,584377824689863836486870565029),(863,1261030437799796758),(882,115465624137406452391788606),(888,2810165),(889,3481897),(890,216055242866692),(891,104465887019161),(892,8560307171472714309669),(893,124824616366432827151122451),(894,222652312633348),(895,224851335888900),(896,7748447747163028619411),(897,11363577184513824161817),(898,963862685744357416),(899,841869352861222924863956205588),(900,1765445692438265902),(901,3547445),(902,72845455256526777146785932),(905,3547409),(906,213858904293420),(907,216057927548972),(909,3252501),(910,9076811516241478590614),(913,29319919527889374464344072),(915,3514649),(916,3547417),(919,3318043),(922,3318049),(923,3350817),(925,3252517),(928,3252519),(932,9224480046622218576019),(933,1337586683192983560),(935,3547433),(936,213861052039244),(937,216060075294796),(938,217707194990636),(939,220458121805900),(940,222105241501740),(941,224854020571180),(942,222657145061452),(944,126035128889805808591347780),(947,235850613440580),(948,1711498158918287452),(951,1031425482020004013),(952,2548009),(954,3137847),(957,3547447),(958,1544795152240623686),(962,3350845),(965,8523251547150365327510),(966,3252549),(968,218259904036963),(969,29319919473846178935898120),(973,3023177),(974,1531349223806246994),(975,235850613440520),(977,959367887847833774),(978,126035018123768025208995866),(979,14020088513050473963612),(980,77380587593326035388268757),(981,224307217989731),(982,1878068121400131634),(983,1896082519909613618),(984,1927607717301207090),(986,2941269),(987,3023201),(989,309519165702374335941162860564),(991,31133566489239492906745878),(993,1153056760108064921),(995,71335183677961896250147013),(997,77682782100701645718757512),(998,107605761626495690282967060),(999,15385039458423552778281),(1003,1108013066782941337),(1005,1955584580685928644612),(1008,4612122917624860950560),(1010,3514721),(1011,762589200042650530363560067078),(1013,4624924235346818366299457996398740),(1014,4612194980714644938793),(1015,8560329705973257527462),(1017,1477236208819634246),(1018,3449189),(1019,3481957),(1022,2941225),(1024,3449191),(1025,3481959),(1031,13826097307),(1033,14610325770565971460142),(1034,8560329705973257527465),(1040,2854839792045893272271824754618800557583032454),(1041,1544768760739938326),(1044,1860053722890649650),(1045,1724912745834758166),(1046,77380587633869427754893516),(1047,633901773527669423100053332116),(1048,633901773527669425848832401556),(1049,1153060609605869629),(1050,14648255077280829849604),(1051,77380144799411771899838671),(1052,117112149426308),(1054,1715933587817988144),(1055,1391671665264181284),(1060,3137877),(1061,7047444454062500708488),(1067,684626310949175305),(1073,995412625301930000),(1074,101708449873944),(1090,9335137999664684073136),(1093,1265559329550417942),(1112,23112737947774411899109361344386833404154432815272),(1122,1540287703718486098),(1123,1139548160517644476),(1124,138555311235258),(1125,70622499260159227230391533803200593961),(1126,12685058222),(1127,210015110283326),(1128,1540282755446382614),(1129,114860497212369227316109380),(1130,4612194980716792684580),(1131,210013029818430),(1132,3416421),(1133,34156213174253781957345348),(1134,28412966809682178847457288),(1135,11363577188362316300313),(1136,11363577188362450542617),(1137,3383639),(1138,2810185),(1139,1481735960290443286),(1140,3800452665382459850760),(1141,3800452665381587591190),(1142,3383607),(1143,2547993),(1144,18740379584583234373206036),(1145,25691961310803128658108438),(1146,3416445),(1147,3121505),(1148,37783433354953239219109968),(1149,4612172460519766794272),(1150,923346238124015764),(1151,959382181297438867),(1152,51509613221243524374061317447175159812),(1153,1071984270166614182),(1154,26297272838392927807021076),(1155,1720442135448969278),(1156,1585388571379613728),(1157,2810137),(1158,1544786353395785750),(1159,123710025089228),(1160,15101321420),(1161,1540282755446104086),(1162,117107988676740),(1163,120960709206164),(1164,77380587570808037050065044),(1165,1396149973036736534),(1166,1531274456680013844),(1167,33854018585804027250196524),(1168,14020088513050473963580),(1169,3383679),(1170,3137917),(1171,10920927384338228887560),(1172,10268893316),(1173,37783433377478385121067088),(1174,12416393256),(1175,17249050720),(1176,17247993952),(1177,1153060609405583580),(1178,8302007711854148894856),(1179,1612349146651205702),(1180,8117540287063797440665),(1181,4612194985664729186352),(1182,2810197),(1183,1153049062452437032),(1184,990910679572709445),(1185,1544788004810915872),(1186,3137889),(1187,1724931989905735712),(1188,1544781406935744532),(1189,3449141),(1190,1855536379099480096),(1191,10805780576),(1192,7969822186296669438048),(1193,2941271),(1194,1603336998251692068),(1195,3416405),(1196,2892117),(1197,15637184552),(1198,29319919527919614859722784),(1199,12415467544),(1200,210015110414430),(1201,11363433067675541118981),(1202,3449173),(1203,25692699239112873404039188),(1204,1108009217821393046),(1205,210014103650387),(1206,1108013066178977945),(1207,10330424401798990340103),(1208,29319845709414273399390228),(1209,210015110414398),(1210,972878684850667656),(1211,4612194981816908087334),(1212,1112492474403037332),(1213,1337603177880895526),(1214,11363577185613537116185),(1215,17248952444),(1216,1720516351812681790),(1217,1724940787072729168),(1218,9445872508951536042172),(1219,12416393268),(1220,15435751495),(1221,3320765255823988736044),(1222,74355727132375419045724295),(1223,103366442524819),(1224,1860016886029533206),(1225,990909030103941189),(1226,1153060609606779061),(1227,1585320400987488288),(1228,972861642219094152),(1229,1720437186975481918),(1230,1139529467276443801),(1231,121510666346702),(1232,14832804046),(1233,105015844151461),(1234,3416373),(1235,9445872508950931939516),(1236,1153060609002676412),(1237,2793781),(1238,2924885),(1239,30528992889958886600376340),(1240,10402971780),(1241,8781695141206178586793),(1242,1139511873076895892),(1243,3514709),(1244,1153056760107802793),(1245,1153060607593250925),(1246,1013428677844189334),(1247,3383655),(1248,2941285),(1249,3137817),(1250,950360688727212182),(1251,210013029646387),(1252,84122639843460),(1253,16980353230),(1254,15384967400829514850324),(1255,9445746394417134698656),(1256,1153060609606820021),(1257,139104395829429),(1258,1108013065977536665),(1259,7932928714643804045462),(1260,100615582834820),(1261,3121461),(1262,68010194893611054185111712),(1263,8523395679932774531204),(1264,1391681012522254396),(1265,138555311251631),(1266,10268876934),(1267,594278926303732231058777817224),(1268,37782916814591228576940092),(1269,1032497610029993782375696998468),(1270,7969822195093433688197),(1271,564567155771016743521914978452),(1272,1008928926440472731),(1273,67707742001203571661652110),(1274,9076816018191838306482),(1275,1540284404713799750),(1276,1589824000614875206),(1277,1387154318989631508),(1278,138555311210671),(1279,1139529467275935891),(1280,74357498168427482627506328),(1281,3449175),(1282,1544801749981519966),(1283,1724930340168548422),(1284,1661854653530554376),(1285,3449161),(1286,2892105),(1287,3579082725450534092808),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,3320765255821304053764),(1291,2140029502323630850052),(1292,76171182117838041390874820),(1293,623994324093810174514053849224),(1294,76171403451739279753429170),(1295,29319919505397767626555414),(1296,3449129),(1297,3023145),(1298,959382182505381981),(1299,972895731307806868),(1300,1711498158918287420),(1301,138555311210687),(1302,3579082725450399875080),(1303,37783433305411993916112928),(1304,37783433305410893599178784),(1305,623994323909329235074650570885),(1306,1878131345130995772),(1307,178676679950412),(1308,1603349094557589540),(1309,100617461989524),(1310,3579082729299831734292),(1311,2793801),(1312,16980336855),(1313,9335097462319832735908),(1314,9076843046387410083975),(1315,1540284404713824326),(1316,1481731012152557588),(1317,1396170314471628838),(1318,1396149973036736550),(1319,16980091054),(1320,1130506872711053460),(1321,6936804533563372503174),(1322,107606942218116409841975316),(1323,4501501003276764282912),(1324,9076626847213997441172),(1325,12147925126),(1326,9224412492627606724791),(1327,1724931989905834064),(1328,3514711),(1329,2810167),(1330,990895282853150867),(1331,1396146124611698710),(1332,26297162157928486757777430),(1333,1139511873076895891),(1334,10920927384338698674214),(1335,100617327853740),(1336,208915598770268),(1337,29319845718424221567590425),(1338,9335160511064878760114),(1339,7969822190145161576581),(1340,77380329298378805495890072),(1341,13134568224770857803817),(1342,15301517381),(1343,1044962121572876441),(1344,8855464076159572877366),(1345,1540282755446382662),(1346,1585329197751697440),(1347,77380587498732848476881044),(1348,140753059373269),(1349,633901471333153050184327495884),(1350,833265998501306502),(1351,1603340847750209572),(1352,1153060609606779054),(1353,1544764912113598486),(1354,28412966809694825110355993),(1355,8560320698775009263749),(1356,1481701871268839432),(1357,15385147566807594008612),(1358,3514697),(1359,37783433282889047305846804),(1360,103366375415941),(1361,108312969494662),(1362,69823731201487537983512728),(1363,1333091880732508185),(1364,1477224662940590105),(1365,12987016787982039646225),(1366,140753059504312),(1367,1531279404817883156),(1368,1531279404817883218),(1369,2531609),(1370,12416524340),(1371,3121493),(1372,4706086072895540145821421006397460),(1373,10330361346455935041553),(1374,116562259910788),(1375,114860497212360430753120276),(1376,11400650838089163833364),(1377,218254266122244),(1378,130306356584580),(1379,4612100396326377136148),(1380,130306356584585),(1381,1265540635704983572),(1382,1612349146651058246),(1383,140751918506168),(1384,12416639028),(1385,138555311210669),(1386,74357276803008194235818162),(1387,999903583431557270),(1388,37783433354950489835978772),(1389,584377824689863841435209760933),(1390,1477219165248233497),(1391,1603349094557589572),(1392,116561924366501),(1393,1026920776303419446),(1394,14020088513049064480837),(1395,1540314091997552710),(1396,74355948497810652302508182),(1397,3136320334185749331972),(1398,4169401061503958286368),(1399,1531305793096949828),(1400,846777897297813668),(1401,15237506057473788264470),(1402,1720442135448969310),(1403,1040433780048076967),(1404,15975263202941212065817),(1405,1477242806694625288),(1406,12101573072442370629657),(1407,2924873),(1408,102770058244436240212721684),(1409,3137893),(1410,31133566403654604560826376),(1411,508966136084504593),(1412,3137895),(1413,828761849185280148),(1414,3481929),(1415,1153056759638302904),(1416,8707709976289488437393),(1417,1153060608667197628),(1418,1108018015055388856),(1419,132506655137976),(1420,127008962560166),(1421,187472101801992),(1422,1607853794636169276),(1423,37783433377473435774976036),(1424,74357239914028594649227462),(1425,9076811514592278274246),(1426,9076770979995400192147),(1427,972895730301067411),(1428,13135613059885548470292),(1429,1477242806694608904),(1430,114861087508175737731031117),(1431,2810153),(1432,3468402264857574031380),(1433,2941257),(1434,1531349223336460308),(1435,1612350795918393382),(1436,33249260460539738727956502),(1437,77380144799408473029337248),(1438,9076694401758298259591),(1439,846777897162416149),(1440,131957435981998),(1441,196267523735560),(1442,4095641104608263618604),(1443,108211478892378172974219302),(1444,188570942341128),(1445,9076870068535266418854),(1446,27808430103891370167156756),(1447,4612194981816907989030),(1448,309519165776170312837313724457),(1449,1855545176266244144),(1450,3800443658184345960468),(1451,65288783476258500376731781),(1452,1607847196761096240),(1453,1612350795918647366),(1454,1612356293946564678),(1455,1535786853340037188),(1456,7674638264415596716172),(1457,9445746394416664912032),(1458,9445746396066469306528),(1459,13134568224771730079753),(1460,127008962707640),(1461,1085494518890561720),(1462,846777897163456665),(1463,8781474434586324025489),(1464,1130506872912519316),(1465,6896653167013176954001666823831620),(1466,7221171720671603680784827072421956),(1467,9076843046387409543207),(1468,9076838516946374115503),(1469,1540347076876484630),(1470,1126004373065261234),(1471,9445872513900143747260),(1472,855771900198109279),(1473,7969952822025031950489),(1474,1022420481855627428),(1475,180333128056840),(1476,1477242804748034056),(1477,1022418282630906004),(1478,633901772974231069891986161824),(1479,1477224662806372369),(1480,8523224525002509566087),(1481,8191210148874247389329),(1482,8449437547608159715461),(1483,9076874545743393079471),(1484,9076626847213997645974),(1485,4169428069906106163208),(1486,1612349146651205670),(1487,8523251547150365401238),(1488,3136315826187538694152),(1489,828762946816958503),(1490,79172420902953),(1491,636369190424472543453699539080),(1492,1612345298226176038),(1493,1153060608666992763),(1494,13134644792563807830084),(1495,1724930340168548374),(1496,4169428079254236872726),(1497,855785096552554631),(1498,197369719930942),(1499,1139534415078768788),(1500,9445746396616224669791),(1501,9076870068535266418886),(1502,7969952822021810364549),(1503,131944684003345),(1504,131951059410985),(1505,4612194980716322717732),(1506,7969822202790015082644),(1507,77380587633865579531305157),(1508,125355601207437),(1509,27808430103891370167140360),(1510,1032498819066746063026261762116),(1511,1080994217999302821),(1512,31131979875570177766735876),(1513,633901773084911518939671339176),(1514,1787959290313760772),(1515,1837530776884428881),(1516,8892267488468502978700),(1517,139105066926284),(1518,1139540462862303411),(1519,42041703709569996652487871197344858257),(1520,9261373529272213880982),(1521,12101519022650443505689),(1522,13208364209366676987945),(1523,1657454962584436816),(1524,3579091739247529984008),(1525,3023129),(1526,968371786755506323),(1527,14429888659),(1528,6493974569610130817159),(1529,37480722248671019093557292),(1530,14967038156),(1531,7674638256168252850309),(1532,123622995615113317506555912),(1533,131957436063918),(1534,4612194980717128228900),(1535,15053002578593220976646),(1536,436899197338763296),(1537,1531277205727518788),(1538,1396149973036482579),(1539,1396149973036507155),(1540,1585320401255964704),(1541,1477234008655077393),(1542,1603350193599430733),(1543,1153060607593251003),(1544,7674777876553801015436),(1545,8191322747111268819079),(1546,1318928),(1547,125358017388709),(1548,9076798002144061571143),(1549,13208332681418425950249),(1550,1333091880732491801),(1551,990910679573217461),(1552,1139529467276443829),(1553,8117540287063797440645),(1554,11437229051169969717255),(1555,119997324825803115358003204),(1556,12987070831176964505632),(1557,1711436585461653564),(1558,274751466596843564),(1559,1787975782988161030),(1560,1711436584052031547),(1561,1711436585461653596),(1562,210014908588079),(1563,10920657160112907026437),(1564,37480832969667857997201445),(1565,2941239),(1566,945896811228035281817214500910),(1567,167679415926828),(1568,4132331908230449299472),(1569,1612345296145506342),(1570,11437229051170506792998),(1571,130307430326404),(1572,1612345298024325127),(1573,1612345298225864751),(1574,1531274456948449348),(1575,841829755485587614731245502468),(1576,13208332681420103868486),(1577,1603340847884836932),(1578,2515249074903823188992562502352900),(1579,1607835650211070020),(1580,210013029646395),(1581,1612345298225651719),(1582,990910129817288852),(1583,881490688558824548731148017732),(1584,14094897806459651350560),(1585,14020088513049668231213),(1586,114861087508179586625601596),(1587,1477234009393643528),(1588,51509674068472335329081600336944316420),(1589,74357461157846294518423702),(1590,1837521980321570894),(1591,10920927381589449711621),(1592,1391629878721429524),(1593,14508622630536774728974344),(1594,210019539697758),(1595,972895723387936791),(1596,210014103388219),(1597,1085469776657350801),(1598,1085494518219399313),(1599,33853944789827131569438764),(1600,74357830281905344559374511),(1601,1612345298024800335),(1602,3579091732649654616072),(1603,9445818460800285515857),(1604,13208332681418425835527),(1605,105015642800300),(1606,1139540462862188716),(1607,154486752968712),(1608,7674638256168319983752),(1609,1819488887966720044),(1610,210022760923230),(1611,999917878961684551),(1612,999917878961037335),(1613,5192923330552536312854939442921660),(1614,8412688192243149996164),(1615,92918531629193),(1616,9445872508951535780027),(1617,74357830281905342680260774),(1618,222657614962764),(1619,180333127974920),(1620,62871116281942085045723278),(1621,107606942186586264648056868),(1622,217709812637772),(1623,74355948497810652570968233),(1624,227057339318334),(1625,9076820523440733208726),(1626,123709890928846),(1627,140751918268569),(1628,1585320401456799761),(1629,855785096552431639),(1630,846777897163571353),(1631,4612194984565821636688),(1632,1724945734069534770),(1633,1139545960756215992),(1634,9335178533710866424028),(1635,1540353673946349638),(1636,1139534413132390553),(1637,9335065929974743072916),(1638,9445872513900143747292),(1639,5192923331761425261500518847054021),(1640,1108009217821393049),(1641,31133418946813199999303688),(1642,1589822351347433494),(1643,609131788111892360949530787975),(1644,29319919527919614859411478),(1645,1603411766250586180),(1646,65288783381669163501232261),(1647,1139545961829957816),(1648,65289927187904617560219783),(1649,74357424381469331744276614),(1650,8486475169633473290374),(1651,972878684850626695),(1652,1612350795918622799),(1653,34156213124709237045723168),(1654,65289927187891973176492167),(1655,66796730625444760787353622),(1656,1049447026616762533),(1657,7969822190145161560199),(1658,9076870068535266394183),(1659,7969961814928219381908),(1660,68915560935102388437680260),(1661,9335178527112722612397),(1662,8892375604550803300525),(1663,1855536379099578448),(1664,140753663484088),(1665,9076870068535266394209),(1666,31133566520768538924982354),(1667,1062977070912282788),(1668,1535783004847767588),(1669,9445872508951536042168),(1670,129757876101316),(1671,127008962543725),(1672,100615448576132),(1673,12282159236),(1674,9076770979996407218326),(1675,1040457421293019271),(1676,130857387728993),(1677,140752992379064),(1678,1720442135448895567),(1679,1842020078028251140),(1680,846779399948766841137961050116),(1681,33249260510085932839911446),(1682,13134644792563942072388),(1683,1544791303614152742),(1684,4501514520123564343376),(1685,990910679573217349),(1686,3800484189481279455252),(1687,1013430876867567764),(1688,1477242804748099601),(1689,226504764604424),(1690,9445872506202488479932),(1691,3137865),(1692,197370525368382),(1693,32644723813297375276466196),(1694,4169428079254438199318),(1695,1031425481885761669),(1696,74356907868130567932797063),(1697,1603340847884836900),(1698,4612122917624860639254),(1699,12617964804669589348377),(1700,9224480049372071608498),(1701,1387141674270367764),(1702,233650919079944),(1703,990910679573217413),(1704,1400676115538296870),(1705,1878051627853299780),(1706,544758000333941088814342766726),(1707,127008961847393),(1708,1896066026362781764),(1709,25692699239116721896177684),(1710,8302034753247350751377),(1711,8449455562006065258644),(1712,8191295734861366821014),(1713,8523368657784919343254),(1714,1067452079008948356),(1715,71637304411861567680061588),(1716,66498889919009148279898245),(1717,139104999973045),(1718,2924853),(1719,9076770979996205965462),(1720,999917329072144534),(1721,990895282047778849),(1722,846776247694598292),(1723,36875853429412795251048468),(1724,140753059504344),(1725,1873523836016951304),(1726,972894631594926228),(1727,15385134050509878386741),(1728,1544801748974714930),(1729,140753663484120),(1730,140752992379096),(1731,8302034751044568457297),(1732,9076798002144061571207),(1733,9445746397715736666272),(1734,972894631594926233),(1735,122060220833927),(1736,609139043437913678975786860679),(1737,132506722246871),(1738,8560329705975069728903),(1739,9335137996365948010660),(1740,74356907868128918665224327),(1741,26297162157935633918795784),(1742,26297162157935633918926873),(1743,1153045214564942040),(1744,71335183677961894706487477),(1745,139104798646453),(1746,9445746396616225063007),(1747,5192923325414011229630964409458836),(1748,1261025489527685137),(1749,139102651064473),(1750,1013428677710069908),(1751,1855516035382657060),(1752,9445746396616225063065),(1753,990910679572709523),(1754,1135039063399170189),(1755,1044962122512498852),(1756,77380587498748243787522253),(1757,8117490733720645353617),(1758,1013431976714764496),(1759,1135039063399170237),(1760,9224385468831423414426),(1761,1108012516423172265),(1762,636377653311096785368593637545),(1763,4058720597062372016160),(1764,1112508417590075540),(1765,1540287703919812690),(1766,120960709206169),(1767,65592084914379326806704292),(1768,8892253978219376681096),(1769,1535741218305245192),(1770,9445818463007429746864),(1771,1139529467276443844),(1772,77380144848956864486310063),(1773,609136020754362200886062203014),(1774,9076622340864584368191),(1775,9076798003793396162710),(1776,70126220762173494038659208),(1777,7932955736241568268438),(1778,1153056758832758937),(1779,126035018141776923609833493),(1780,1139545961830088888),(1781,126457663250599),(1782,9335065929974743187652),(1783,74357461130824696754151574),(1784,7859141737249454194841),(1785,7969880750134456926341),(1786,127557644509337),(1787,1139545961830080696),(1788,69217792390006045798506643),(1789,14647174191377277050886),(1790,810740302977540228),(1791,70126147164367078200475797),(1792,833265992460468247),(1793,103374594981762691779313686),(1794,1085493418707574937),(1795,131957436039345),(1796,8449455565305607004329),(1797,633901773564598946642567856297),(1798,72846340961464289745772680),(1799,8523251547150365376678),(1800,71939646596776409689276550),(1801,886464203846024866999950450725),(1802,3320765255824324354092),(1803,1153056760108163285),(1804,77380587633858423040450581),(1805,76473450466229845700804776),(1806,886453927976544622506294968326),(1807,8560329707622524969129),(1808,114860054490519156277485638),(1809,117110270763172),(1810,4612181467719021535264),(1811,1842018980395655174),(1812,15237433991081979469849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a4715c33f0499 0x1ef2716c6d30d9e 0x1f6c16b4e2f8ef6 0x266608b89988fb7) (w 0x8f2718c3570d65 0x38ce03781cf0552 0x72270fc5c11c3d 0x1bf439d810d184a)) (q (w 0x1efa71ac7590eaa 0x254c24c47bf889e 0x283a71bc3a11752 0x17542c04a0f885e) (w 0x38ee2628b829c73 0x263271ec3830b05 0x8345a5498d825e 0x38fe2e985809697))) (q (q (w 0x50a4b5c96b0929 0x19ac1784e4180be 0x39160ef83969c87 0x137a549ca930929) (w 0x16ac2594e4783b6 0x2ed42d145ab8cda 0x39261988cb6976b 0x168a725c7750dbd)) (q (w 0x147457a4e4d937e 0x1eb43e08d469c9f 0x20c32f8df09ca3 0x1a4c29286dc9ca7) (w 0x395e278891c9cab 0xe5a72cc4311421 0x80c6514e5b8bda 0x397620a83b29947)))) (q (q (q (w 0x180c3154e5f8b66 0x19bc2e180829cc3 0x3996263868e9cc7 0x399e33983290d19) (w 0x17f24ddc3531375 0x153a734c3f304d6 0x13bc2164e6b8342 0x39b62928548885b)) (q (w 0x3322737c4c91ccd 0x11f46864cc98656 0x39ce33184889ce3 0x25b273ac0c91281) (w 0x10342b7496d8ce6 0x13e61ec84f89cef 0x31841fc864d13ed 0x2d2e33b8b4a98c3))) (q (q (w 0x343273cc2c516f9 0x13c45634e7b86fa 0x1924207861e9cfb 0x14645704e7f8c82) (w 0x198436b85910b1e 0x14345c64e8196fe 0x3a0e1f78398971b 0x2872742c04f078d)) (q (w 0x30e1a780c302d6 0x2eca50ec3f31b69 0x116c6b84bb3864e 0x340e3378d029ae3) (w 0x36e25bcc67716f1 0x19c44b44db587ca 0x36e63378d4892d3 0x342a6a0c6791a81))))) (q (q (q (q (w 0x19e44c64d0b8dce 0x38362e28e0c931b 0x394a6fcc32d1bf1 0x17146514e538662) (w 0x1ea628087a89947 0x16a2672c00919c9 0x69c64845a98cee 0x100e29584029923)) (q (w 0x37122d5c6750b55 0x17147054dc58b9a 0x1dc00280789c17 0x112c1e6844880ef) (w 0x16d432d85b880f3 0x112e1618df88893 0x2cb22dac5c91c35 0x108c20145b987b2))) (q (q (w 0x2c9605a8b248807 0x2cb61f583ef0301 0x37e627484ef0795 0x359a70dc5730139) (w 0x1b4c36b8a870cc6 0x359e07c83690a2e 0x198c244802d188d 0xda44ca8a870dae)) (q (w 0x215a743c51701f2 0x4b4446485780ca 0x3a2e6f384729d13 0x1b5c734ce690309) (w 0x2b46248a169d1b 0xb6416a8273066e 0x1c2c52683030446 0x7c415a877b0e9e)))) (q (q (q (w 0x88c12882d49d1f 0xad43a7870b1d1e 0x25ec1114e8f83e2 0x2f940f88c4b04fe) (w 0x312405686fc92f7 0xb642c18303002e 0x1d144d288d911da 0x6fc2b982b50e8e)) (q (w 0x258c747401783e2 0x160a4b1c2b50e16 0x8944b187fb0772 0x16943ac801712c7) (w 0xad44bd857303e2 0x258c2d24017837e 0x1e424b1c57303e2 0x9fc19b8755168a))) (q (q (w 0x1abc46786dd04b2 0x23d43d687a510a6 0x2bc46887c114c2 0x2be22782bd0216) (w 0x96413f83370ea9 0x214c35788cf0dba 0x125c3e08a6111ea 0x1c6c2fa83a3021a)) (q (w 0xcdc649471b8e32 0x214c35788cf04b2 0x1e963e08a6111ea 0x20ec35782590ea9) (w 0xbec19b83731052 0x1eb416780d892f7 0x1eac4bd86e1109a 0x1bfc3d284930742)))))) (q (q (q (q (q (w 0x4340848ac30dfa 0x58426a42cf8e36 0x20242f2860b0eba 0x96419b83730e2a) (w 0x1cbc35788cf0dba 0x280c3d288f510a6 0xb3c46887c114c2 0xe141c1844f015e)) (q (w 0x1eac41440af86fe 0x42c17d86ff02c3 0x125446783a30742 0xb3e47189230926) (w 0x1ecc35980af08e1 0xe0c1c282cf1076 0x175430940af889e 0x1ec43ad88190f56))) (q (q (w 0xbec19b837304b2 0x1abc359839d0742 0x124c24a88cf0dba 0x26dc4718923108a) (w 0x113c057846f0f66 0xb3e0e282d8815f 0x1a2217dcb1b08dd 0x192226ac6730652)) (q (w 0xb7238dc5f3055a 0x139c1a984711356 0x2cc2368c6cf0da2 0x1e9644688690212) (w 0x25ee5e481a90309 0x26ae1e986151a05 0x141634e85051329 0x11d41d283d915d5)))) (q (q (q (w 0x3242d28be3166a 0x2a1c4df8a9d136e 0x6dc0e087f10ff2 0x15cc0f88b050afe) (w 0x228453e86d70ba6 0xebc4104b0580ca 0x228c64d85b30816 0x1b9c4c283f7160a)) (q (w 0x21a419788770c32 0x2086193888d0662 0x20842e18b051145 0xc9c43b8869111a) (w 0x26141fb832f0662 0x173c6f448218dce 0x226c4108bd3160b 0x1a7c74385f3049a))) (q (q (w 0x1b5c32c86610cc6 0xda43738995130a 0x392400188689043 0x22340f88ba9113a) (w 0x11d24cac8a110ee 0x63406481b71a12 0x2f343ff8995136a 0x228c4508a7d0ae6)) (q (w 0x1b9c2e785c30b92 0x14943d2499586d2 0x372444e80c901d6 0x23c344868f0ce2) (w 0x1e961b486e7132a 0xc4cac5eb1d01 0x21a4197887706d2 0x145c44d87a50662))))) (q (q (q (q (w 0x20842738511113e 0x1b9c28289d307a6 0x2656373899497cb 0x1f044ab879d06d2) (w 0x1494227810911a2 0x21a4193888d17ca 0x226c27387a50662 0x2084288889f0a2e)) (q (w 0x1b9c28289d307a6 0x149408488ea8f3b 0x170c2e488a30006 0x21dc434888d0f3a) (w 0x1e941978331064e 0x144428b889f1136 0x14141e9882109ce 0x160a3cec6e713a6))) (q (q (w 0x26fc58687f71c26 0x113c55887b30f72 0xfb436b47a58ae6 0x23b44718e029043) (w 0x274e1f58ae091d7 0x389c6fc4ae18b22 0x125a5f2cab108e6 0x324e1d084570206)) (q (w 0x160a684c5cf09a9 0x23426e4c2d91ada 0x1d62701c13d1216 0xadc36e86fd0c1a) (w 0x15f416c864f0572 0x4245aa4e818bb2 0xcdc19c82fe96ab 0x292e52585a28673)))) (q (q (q (w 0xe62139c27504e6 0x162e6be802d0b16 0x15cc747c3a10b41 0x3a4e084813e9d23) (w 0x169a74ac5250929 0xe8c30284970072 0xf2c3ae86ff0aea 0x26fc47186510806)) (q (w 0xcb61968cbc9d2f 0x124c08183a71429 0xe8424b4cbd91a2 0x3a6e2eb857e9d33) (w 0x11ba74ec6510702 0x23d44ab84f515ca 0x17d438c80d89d3f 0x3a8612781ca81b3))) (q (q (w 0x248266ec0ef19b9 0x39dc2b44a399472 0x42c08680d89cef 0x144436a4ea38212) (w 0x10f4287856a9d4b 0x9c413d86309d4f 0x34763268d1c9d53 0x2fca755c8d90f99)) (q (w 0x18ac3188ead84a6 0x251e4a38af49d5f 0x38aa758c6ef1bc9 0x5f40bf828f04ce) (w 0x277a133c19504fa 0xa3e0038535024a 0x38ae34c85290db9 0x3ace294852b1315))))))) (q (q (q (q (q (q (w 0x122275ac2b711bd 0xf642a64eb78cce 0x1b9c3434eb98a9e 0x17347334ebb8ce2) (w 0x337e3388cde9d7b 0x399c346866f1129 0x262c1c0857e9d7f 0x21c426288aa9d83)) (q (w 0x3b163738d089d87 0x7ea763ceb90795 0x1f52764c6fd0e86 0x169227cc4f90eae) (w 0x240c18e4757874a 0x187e30f86428fab 0x2ed62b986051769 0x7e63aa874103f1))) (q (q (w 0x18c2765c4bb1985 0x4247014ecd885e 0x10841ce83be9d9f 0xc0c32985a29da3) (w 0x392c5264ed3937e 0x7d430883731c97 0x20861f588209dab 0x262a76bc1bf05b1)) (q (w 0x7c11d4ed98bc2 0x19943674edb8482 0x9ac13481849dbb 0x3b8657b84489dbf) (w 0x13da5a1cb430afd 0x12aa771c7510fa2 0x1eaa772c9df076a 0x3b9e1d083a31c4e)))) (q (q (q (w 0x16da087c6f5021d 0x3ba633a82090762 0x3bae291851f0455 0xc5c18d81ff14dd) (w 0x2e52537c3290ce6 0x159a776c0ef064a 0x2852777c3f107ce 0x19dc6f74ef186fe)) (q (w 0x3bce0df8bfc9bdf 0x3bd615a81090601 0x8a277bc0430765 0x12c2d84ef9837e) (w 0x14940574efb8b66 0x7c452640af8d26 0x241e34989069dfb 0x35409f4eff9246))) (q (q (w 0x3c0e394813e9e03 0x19c46c7845b1bb5 0x325e64b85a69bb7 0x3a3a782c5dd1315) (w 0x96400b4f078ca6 0xad477e82d506e2 0x1d144df88ed134a 0x6fc3a388d90b02)) (q (w 0xe0c3d240178ae6 0x1dac3798c1c8f4b 0x3c2e00b82229e13 0x23aa786c3a1077d) (w 0x42424c4f0f8212 0x2e1e0328b869e23 0x2b9e190839b15cd 0x18b2789c02b072d))))) (q (q (q (q (w 0x1af42c84f158baa 0x3c5e22b87ac8d7b 0x2da78cc10b0929 0xeca78dc049008a) (w 0x116c6a74f1d8976 0x27142564f1f8a12 0x1cfc12a87169e43 0x3c9608c89349e47)) (q (w 0x3c9e12a82590b01 0x238c49188d71189 0x7c40df8f0a9e53 0x3cae5618cac9e17) (w 0x386a796c7cf0f31 0xe845a34e1b8706 0x1a5427686ae968f 0xbfe62182fe9e5f))) (q (q (w 0x3a42621c77b137e 0x12ca798c7f30c46 0xbb2799c12d138a 0x33c0874f358cbe) (w 0x32ee1b78cba9e6f 0x2d1a6ccc04b1b31 0x262a5a3c8e3137e 0x113c69d4f398c12)) (q (w 0x3a3a79dc0d50706 0x251c3ee864b137e 0x1494302842f0a9e 0x1fa43278af8928f) (w 0x1d0a79ec54d14ae 0x3d0670e8f3f8dfa 0x32fa5a2c4eb1689 0x168a7a1c5d5085e)))) (q (q (q (w 0x23644008d430436 0x26fc3fa88ca8437 0x15cc41d88411086 0x3d161b789069197) (w 0x2d6a7a3c3531785 0x3bfc3f84f498742 0x42469e4eff9a86 0x19447474d3d83e2)) (q (w 0x213c5018801118a 0x39b27a5c5251caa 0x2bfc1df4f4d885e 0x244c4154f4f8afe) (w 0x2adc558482b921a 0x2bd255bc6af1227 0x29dc4ef4a07940e 0x3a3a7a8c1ad0236))) (q (q (w 0x281c42786511002 0x3d4e1d0860515ea 0xed27aac1bf05a9 0x6fc71c4f57808a) (w 0xe0c2394e398ae6 0x3d6e5ea87549eb3 0x4f2788c5251e21 0xadc16a4f5d8202)) (q (w 0x149c30786dc9ebf 0x3541c189cc9ec3 0xe0c2768c4c9ec7 0x11542948492989b) (w 0x1c544044f658742 0xb1c09188fe9013 0x1cd40d148ff88be 0x3da60f885fa9ecf)))))) (q (q (q (q (q (w 0x2b0a7b5c065078d 0x2b0a7b6c75503de 0x13343574f6f88ae 0x13ac5eb4f718d2a) (w 0x1ac27b9c54d0a9e 0x262c7bac69706aa 0x3de630687549eef 0x38527bdc69315e9)) (q (w 0x94c3154f7d8bba 0xe041df4f7f8c62 0x3e0e38b873e9f03 0x3e161fd83ff077d) (w 0x3a7a7c3cf8303f5 0x1c1cb4f89889e 0x3e36010815e9f17 0x3e3e16e81b90fcd))) (q (q (w 0x168a172c0f705c9 0x181457a8f918c96 0x1c543bf835a9f27 0x2d1e0f88b469f2b) (w 0x168a7cbc10d1585 0xe5a7ccc27704fe 0xe0c5e64f9b8042 0x2ac41c189549f3b)) (q (w 0x3e7e06b8ac292ab 0x3e860288107027d 0x31427d1c10d0dfd 0x2b0c1158cbd074e) (w 0x31464df88e3089e 0x3d62063c0e3018d 0x31341e54cbd889e 0x3e961d18c4d8dfe)))) (q (q (q (w 0x20a27d3c9571eb1 0x9c40fe4fa98d32 0xf4a0fec2250452 0x8a27d5c4ff0a1e) (w 0x347c6fc4fad80be 0x3ec6028813e9f5f 0x1b727d9c03d0449 0x3ede36a8fb58d22)) (q (w 0x89a7dcc44f1189 0x4fa750c2251d42 0x113c23984970772 0xf2c1d186fe9f77) (w 0x3efe06a8f589f7b 0x3f061c2839d1429 0x20a26fdcdfb0ea9 0x2e8c4cd433b8676))) (q (q (w 0x1bfc6fc499b9f26 0x3f0e10885b69747 0x19643488c750635 0x30de0078c3698eb) (w 0x18aa7e2c73f03f9 0x3cda7e3c3f90802 0x1a641e54f3781ae 0x322e1bc8c8a9f93)) (q (w 0x9641ad4fcb8f16 0x3f3646c85850f9e 0xdfc7e08ee71f51 0x3b9e067844f0706) (w 0x240262cc37118b1 0x24060df82b50372 0x313637f8c4d0f55 0x1b82026c0890099))))) (q (q (q (q (w 0x88a7d4c69b066e 0x3f3e17e835b04a2 0xe741d0875d0ae9 0xa6c14c87549fa3) (w 0x13d4276822a9fa7 0x3f5e288889e9fab 0x3f027afc3551ebd 0x3eca7ecc37f0746)) (q (w 0xcc1124fb3806e 0x3ece7d984970072 0x2a012c0251bf9 0x1b6c2d34dfd80ce) (w 0x5827edc1f11dfa 0xc0c18081f10db2 0x3f760f885a682c3 0x163a36cc6d91051))) (q (q (w 0x42c6024fdf8b7a 0x78236cc2bd0db2 0x15dc7ef4c058bf2 0x3f861278c409fbf) (w 0x20a27f1c3d9077d 0xaec19d4fe58576 0x43e056810e8677 0x4347f3c3a3092d)) (q (w 0x3fae12c85e49fd3 0x3f927f6c1110015 0xdcc7594fe58d2e 0x3fc606f800a9fdf) (w 0x834153861716dd 0x24f649e8e989fe7 0x172c0e885ef0b21 0x7a40eb823e9feb)))) (q (q (q (w 0x38766248e1c9fef 0x1eaa7fcc64f05a9 0x17046db4ffb8eb6 0x3ffe15987ac9ffb) (w 0x1612800c5730b05 0x7547fe50038baa 0x401e045809ea00b 0x402615282ab0499)) (q (w 0x5fc03f81690499 0x228a805ca4f030a 0x67c42d500d9c3e 0x153c21a885aa01f) (w 0x1b5a808c19d0362 0x59c133501384c2 0x405621f83d284cf 0x7ea80bc6090c61))) (q (q (w 0xe141e1501984ee 0x347c1fc83caa037 0x34c2a78c091d72 0x229a80ec525026a) (w 0x2a4dac88d136a 0x45c0aa501f816a 0x444133502180d6 0x408e0858e9884cf)) (q (w 0x3bc2812c5d31685 0x34c37f4ef1870a 0x7546db5027819a 0x3240d281549b6f) (w 0x40ae12b82d4a053 0x2b5e6458ad70499 0x285a816c60d0c59 0x124a50bc0cf01ae)))))))) (q (q (q (q (q (q (q (w 0x2cd2817c3a11692 0x1d04115500da01a 0x40ce2748fd8a063 0x3bc281ac2550391) (w 0x32ba81bc5290a56 0xbbc58588cd1916 0x2a657c2bf0ce6 0x254c5d450398246)) (q (w 0x397c2db503b9d32 0x2d042d94e5f8b8e 0x40fe4a98e98a07b 0x41060d984c702b1) (w 0x124a821c7b70c61 0x29843f288d1203a 0x964616501d889e 0x1abc19b827f208b))) (q (q (w 0x13c446789610d66 0x2c242d350478d26 0x3442824c605120e 0x2a825c0f501c6) (w 0x3d4825831d040a 0xafc3398caf01c6 0x173c1528eda995f 0xaac77b8240a097)) (q (w 0xa445a08415049a 0xc5c2e38903102a 0x19cc18e82c50cd2 0x1ed63da8b5aa09b) (w 0x2ab2657ccaf110d 0x74426f504f8b8e 0x32be1948caea0a3 0x662829c6170b65)))) (q (q (q (w 0xa9412150558512 0x41666938d46a0af 0x24f6227893d1561 0x1c9c82dca611f75) (w 0x41763b9877912ae 0x417e201839d1a65 0x2db25aec60516b9 0x17e41264b6d86d2)) (q (w 0x2e1426f824ca0c3 0x90c14183691c12 0x40847f64e09847e 0x418e0d680eb2082) (w 0x418a489c9130d65 0x418e26381ad13da 0x27b41788cf30465 0x8ce26381b301d6))) (q (q (w 0x173c832c6ed0d1d 0x1efc5e188bea0cf 0x2302834c66f01fe 0x25e41a990690f7e) (w 0x3fc11c868d0cde 0x6cc075815902be 0x8cc0db84c720ce 0x2b7e56f87a68467)) (q (w 0x27ac4268525208d 0x113c55889b7108a 0x2264571889109e2 0x27ae119857b195e) (w 0x22d2823c5cf20ad 0x20ec2e388e31d32 0x22dc37789211372 0x1c40aa80ff208e))))) (q (q (q (q (w 0x13c40d290210016 0x23341a9844f1226 0xbc4161865f05ea 0x40ba823c69301d6) (w 0x22d413390578a3a 0x199c489905309ce 0x2334027822f0cba 0x263c0aa870106a6)) (q (w 0x4084005811102ce 0x74c075844f034a 0x13c4057422f8706 0x2c7c11788b6815f) (w 0x263c0aa83530472 0x694810800b0222 0x6dc34980eb015e 0x27ac119904703a6))) (q (q (w 0x1c4035800a845f 0x3a6400a8ea28467 0x236447184730b06 0xefc3cc879712ae) (w 0x5622785730742 0x233412682c10659 0x8be11788a68473 0x13c41be85d30d71)) (q (w 0xd4c44885930b22 0x7546af90631716 0x3ac22788930b9a 0x1ae64f68fec84cf) (w 0x197c03887cb0d11 0x40845c582f10016 0x6942e681d50896 0x418c05780eb1166)))) (q (q (q (w 0x99e1178caf04ce 0x16424f5c0af1165 0x411e2c98d5f958a 0xa0c07588cd05e9) (w 0x112c1198243047e 0x99c45e85cd03aa 0x131c661422f845e 0xe843da847284cf)) (q (w 0x113c44a8ae3112e 0x1b3c1f38db08f6b 0x2bfc3f95063905a 0x41a62b983a10b06) (w 0x397c143806b0481 0xcb410186690b66 0x171c11cc3690472 0x225c2179069112a))) (q (q (w 0x99c2468ae31122 0x26b45b94ae3960a 0x3c06c49ad96ea 0x4343fc8a9d0786) (w 0x34b43df85830216 0xe0c22785730742 0x6dc09988a301b3 0x2dd662b858296e7)) (q (w 0x6dc0e68b7315c5 0x2b8e657822f16da 0x8e62e381cd0471 0x3d325b9c9591561) (w 0x41a65588c5792b2 0x2db4246823915c5 0xda44bc4ae3845e 0x3ac1178ae320d7)))))) (q (q (q (q (q (w 0x251c0ce902095c7 0x8e416188b90016 0x74c2468369065a 0x2c1445d82671166) (w 0xcb64fc8f4c8473 0x41aa11cc0eb0471 0x2db4571823901d6 0x1b242c84239845e)) (q (w 0x38224fcc2f51716 0x1734225823303aa 0x241a117c22f0472 0x394211ccb9d05f2) (w 0x112e46188710d26 0x29843498d4710e5 0x2d6c3ff88050f5a 0x228c1d085730896))) (q (q (w 0x21c2225c2f10566 0x238c4df8d4716b6 0xe0c1d084730f66 0x38264518ae3889e) (w 0x1bb4446844b0192 0x112c4464e51889e 0x38243da444b889e 0x26e42e7844b0192)) (q (w 0x22841178caf1ca2 0x11cc81388688897 0x100c4b28fe90796 0x210427a84ed11c6) (w 0x1a4c49089131076 0x22944988383089e 0xf0a704c2f506a6 0x1b7c008860319ea)))) (q (q (q (w 0x9542b88e15038e 0x15fc27a84ed0e76 0x400c3d38fd51242 0x24c41c186930baa) (w 0x1fdc42288a50806 0x1ee44db8923161a 0x113c1c184730f66 0x3242e38aad0432)) (q (w 0x8bc657888d1c12 0x171c5568b170a7e 0x2c520e3c8a10896 0x18147a5444b8b9e) (w 0x22644488897112a 0x3a644a98e90962b 0x22dc45a81090c0a 0x18146914cf590d6))) (q (q (w 0x230c08485730742 0x2bc29288731182 0x22f2461c44f19ea 0x2c5446188bd93d6) (w 0x1a342e785c71187 0x11a40e384c913d7 0x71e1178caf091a 0x3a441df86030c7d)) (q (w 0x9bc309463f8742 0x385440b86df119a 0x244c1ce84ed0eba 0x225443786931a8e) (w 0x174c2f185e10c7e 0xd4c337844f18ca 0x351a40bc3830c42 0x21cc46089138742))))) (q (q (q (q (w 0x1fdc42288171132 0x238c4df8923161a 0x11cc3d987b9136e 0x1bb4337844f0706) (w 0xbc40648f350b9e 0x2b8c45f48178cbe 0x1fdc6328a810baa 0x11cc4db88450f72)) (q (w 0x230258ac44f0706 0x205c58a889915c6 0xd4c337822f195e 0x197c17880c91e6a) (w 0x255c59a4817838e 0x22e40848e990f82 0x324227889310da 0x22446e58ebe962b))) (q (q (w 0x21ac48988b499eb 0x23041d08a469227 0x238c67a8913015e 0x113c1c184730f66) (w 0x132446185cf0cde 0xbc40648b15102e 0x11a40e3865f0cde 0x71e1178caf091a)) (q (w 0x11cc81381071fcd 0x238c20189b70796 0x13d427687f10ff2 0x2a0444b88d50b0a) (w 0xe0c227889910ce 0x230e06c886e902f 0xf2a489cc352059 0x238c2018fe9204e)))) (q (q (q (w 0x23543f884f509da 0xe0c22788a52006 0x400c45248d590d2 0x235423987b90fee) (w 0x23561c1822f089e 0x23042e389311559 0x235443981090f7e 0x6dc1178caf102e)) (q (w 0x1f2240bc53f038e 0x205c45048d59e06 0x13b462848178896 0x2b406987f109ea) (w 0x34b42c18b75020e 0x219c44a85730f7e 0x228a056c383089e 0x2b446181090f7e))) (q (q (w 0x1efa056c66f036e 0x226443988c10212 0x2b633781b7015a 0x205c0e3822f195e) (w 0x2b44f548179142 0x205c26481c7195e 0x2b61178469091a 0x205c05688bd1125)) (q (w 0x368c58240ad995e 0x205e1b489ac838f 0x2c3479848bd8192 0x11cc3d987b9137e) (w 0x71c44b88bd1a76 0x413c44a85730742 0x71e1c1844f0dd2 0x23062e786e70d1d))))))) (q (q (q (q (q (q (w 0x225644a85c71d7d 0x251c817813b0f69 0x230444b88950b32 0x71c26488910a4a) (w 0x113c246846910ce 0x413c45141c78706 0x22f244ac6e90f6b 0x22f63748383089e)) (q (w 0x188c37e880b0bcd 0xefc085801107b6 0x3fa474c8e910786 0x95c47189bf161a) (w 0x11cc69d87b30f72 0x1a9422780d9117a 0x22541d085730706 0x174c76e82f081b3))) (q (q (w 0x2364239857f0192 0x1f040db84e712ae 0x4246a387bf127a 0x22542b983a101b2) (w 0x3661c1844f0dd2 0x315212bc66f1b85 0x3b4427780d30746 0x2ac46018473077e)) (q (w 0x1f043e28957161a 0x424292842f11a2 0x113c45a886f117e 0x10bc00a45e78706) (w 0x561c1886b10e2 0xff43118df9116d 0x15fc1df8e91204e 0x2364586880308e6)))) (q (q (q (w 0x1f043e281f712ae 0x4246a3893d2076 0x179c2b983a1002a 0x36426488c104ae) (w 0x12342348383038e 0x1a941178caf089e 0xda45b84015815a 0x4fa06cc0c91ad6)) (q (w 0x38ac2958eaf077a 0x2c1445d86051ea6 0x1a946b586590d22 0x1f1427187c90e52) (w 0x22e474c8a6110a6 0xf7408486e9209e 0x1f044ab8b5508e6 0x1ba482788b91d32))) (q (q (w 0x36606c844f0212 0xe847a9864b1a45 0x22ec45c85250c0a 0x132445988c104ae) (w 0x224c436810901b2 0x123423480ad002a 0x164200ac22f195e 0x36dc82787cb1592)) (q (w 0x2b60ea85cd0aee 0x9a41f6844b0bfd 0xbd42c985910cbe 0x7542e68b8b05e2) (w 0x16440158ac481b3 0x324c77841c78b26 0x255c530803108e6 0x38c3ff88050016))))) (q (q (q (q (w 0x3a3c29585291a7e 0x225c34986051ea6 0xff6064844f1132 0x7a411f804f027d) (w 0x1f1439488030b4a 0xff40848d470f92 0x113c43488a30742 0x15c422580c903aa)) (q (w 0x3640e3865b0cd2 0x11a405681d50b9a 0x197c0e382f0815b 0x1ba405640d98cb6) (w 0x36434689b90992 0x11a400a85cd03aa 0x561178caf091a 0x1a6c15d8cc118f1))) (q (q (w 0xb040e6824c815b 0x2334117c2ef05ea 0x18240fa85a287fb 0x188e2ed8f048bcf) (w 0x11ba00ac015110d 0x192c253486b96be 0x1754237886b136e 0x100c3cb8ed0894f)) (q (w 0x34343018be69127 0x317c23748959a32 0x11cc0088dd29133 0x9ee13d86de917b) (w 0x2d2200ac32f0029 0x50245fcfe90746 0xe5c50c48c1991e 0x251e58683c49187)))) (q (q (q (w 0x221a4d6c5111b3d 0x131c8334015802a 0x205e075881693d7 0x414a435c38310d5) (w 0x1a7c540c24d15ee 0x3c1c1804ac58cc2 0x1f243e2877b1006 0x14341e94ac99d32)) (q (w 0x255c7454b1589fa 0x113c74c87bf0f82 0x160a3dfc5730706 0x23643d6847305a2) (w 0x33c62642d192ae 0x11cc2bf8fc70746 0x25943fa84e3092e 0x20ec420884311c6))) (q (q (w 0x2c7c49087bf038a 0x17544f484f50706 0x3f1c7d24b1f889e 0x238c4db881d092e) (w 0x35c3f887f911b2 0x192c69d857f019e 0xe0c4f484f5163e 0x4fa4f4c5d5089e)) (q (w 0x3741194b1f80a6 0x6cc263815d2082 0x131c0d989ed1252 0x27b630184488467) (w 0x348a5a4c2072099 0xf2a5afc52b074e 0x417477a4b719a3e 0x252c40f4b758212)))))) (q (q (q (q (q (w 0x1c9c4db8fba9297 0x2f9e3b2876d11c6 0x81c72f4c0391c2 0x31463398577189b) (w 0x322c5374c5f8092 0x323e32d859294df 0x2e72657c7990fe5 0x2cf40054cc19a72)) (q (w 0x34162278d0499eb 0xe8c45f803514d1 0x3b4447288d0806b 0x389c5618df91dd6) (w 0x22fe27780cf01ae 0x40a22d2c4910b49 0xa0c10b4d39809e 0x35ae2338db8842f))) (q (q (w 0x40ba6d1c1e90605 0x354c4264db7809e 0x370e70a86de9aa7 0x20ec7c488530292) (w 0x1f04530852b0a52 0x3a647a983a115e6 0x372e349844f0c0a 0x131c0d681170d71)) (q (w 0x1ae610c892d113e 0x1c403589c902b1 0x227c2638951035a 0x1ae610c892d0d72) (w 0x18141d08af31a65 0x4c400280fc92a3 0x3fdc45040fd816a 0x382622787bf1762)))) (q (q (q (w 0x228453e81b70f75 0x38244518c511bc2 0x1eee349844f091a 0x171c4ad87bf1145) (w 0x175469d4e098432 0x397c4508a7d0ae2 0x2544451817118a2 0x13c64f885b0866)) (q (w 0x48c339800b0f76 0x113c24682f70252 0x3fc3498e090432 0x100c70a8ef48f77) (w 0x1ecc27a84ed0ef6 0x2cd456c83570f7a 0x113c2bd85d513d2 0x6124f4c69301aa))) (q (q (w 0x6dc2c88c51943a 0x23844be855b06a6 0x22845f38b690aee 0x22346e588a313d2) (w 0x6a470487bb01fa 0x354166848d08d2 0x21a437688a50d26 0x3f635c801501fe)) (q (w 0x7a472f80491631 0x228482e85770606 0x12346e589e91146 0x5415a80d501fe) (w 0xca433d88a5111a 0x86407e895f0dda 0x1eee2e6868c81fb 0x22f207ec0fd113d))))) (q (q (q (q (w 0x1c5439c81c90032 0x3d1418b48bd86e6 0x2ec453081e910a6 0x16c74b4bb19d32) (w 0x2d6c2d083c31c42 0x26dc4df8b0d108a 0x3bc423987b30f72 0x14ac2948103020e)) (q (w 0x18147a983a11762 0x12341948b491146 0x35437688a5089e 0x31425adc693002a) (w 0x6dc2ad8591038e 0x25f45b4857706a6 0x22845f388a311c2 0x11a44f48dcb1c12))) (q (q (w 0x22940d4869301aa 0x2ec608480150dda 0x164458c83ed0289 0xdbc0f481b70b26) (w 0x3bd4181897d0aee 0x228482e8be71146 0xad406a89e91b96 0x22345d886810212)) (q (w 0x1bb4452886916b6 0x1ae407e889f002a 0xe0c25340fd9262 0x13c77883c2828b) (w 0x1ae640485e4894f 0x233c1c1835504fe 0x1acc3578e311caa 0x23d47c4885308de)))) (q (q (q (w 0x23443e08a6112ae 0x149434984f1089e 0x238c2188cfe9013 0x1cc01d885b148e) (w 0x21a429280c91e6e 0xe8451e403b81fe 0x2d2445184f10076 0x257c00a848d05ee)) (q (w 0x223201dc0ff0432 0x202401d8b5b815e 0xaac321403b802a 0x15245378603083e) (w 0x248c3ef888d1caa 0x255c2e980ff0212 0x11c456c8b310f66 0x1a4c292803b01aa))) (q (q (w 0x113c37786210b9e 0x229c278853f002a 0x1cd43ac403b81fa 0x18ac1be8d0e81fb) (w 0x2314325877c9013 0x14943becf530742 0x15c0d04a6f8c0a 0x2c343ef8b2b0a9e)) (q (w 0x1bfc23987b912ae 0x37e47e087371c4e 0x10bc22784ef09d2 0x214c4cd4057873a) (w 0x2ec63e28a611006 0x1efc49e86a70afd 0x1f0446c85730706 0xe5a628c44f1d32))))))))) (q (q (q (q (q (q (q (q (w 0x25642a44cff887a 0x10f42b7495988e2 0x25f445e83009a1f 0x2f9c82e835506ae) (w 0x31363398c4c917b 0x3132684c03b1a11 0xccc4f54c4d8252 0x3bd47f788d093d7)) (q (w 0x1dec471835506ae 0x29f43de87b31ab6 0xad406a844f166a 0xdf46db4dcb8212) (w 0x7a46478eb3047e 0xd541ab81b706e6 0x25f477a83031146 0x4174225904f11c2))) (q (q (w 0xec2278dcb17ce 0x5415a80d50b9e 0x2d543da444b8212 0xec446844b09ea) (w 0x331a225c01501aa 0x397c2db8f1b0736 0x19bc2e7848d20a6 0x1f240308f02998f)) (q (w 0x1cc470188d10346 0xd5c1b987171d66 0x41744708ef506aa 0x36de06a84f517ce) (w 0xc0c2b881e9198d 0x1ecc3bd88e31052 0x2d5423888a30f7a 0x223470082b51b6e)))) (q (q (q (w 0x14fc10c844f0896 0x27ac43480d50d26 0x300a225cd09002a 0x112a601c10901aa) (w 0x1352225c8a70352 0x34e45a14cc78b9a 0x31442b980ff1a76 0x228c53e85d50742)) (q (w 0x1a3c2e385cd12b6 0x257c43488a5098e 0xec00a8219089e 0xccc1194d098896) (w 0x1ed2119cd0910e6 0x29f42ea8d3b0ae6 0xca466388a51142 0x354225803b089e))) (q (q (w 0x5f2439c0150466 0x4244f44d0982d6 0x112c119888d114a 0x300a225c01510e6) (w 0xad4084844b117a 0x8642278873111a 0x8ce00a823301aa 0x229a225c329209d)) (q (w 0x303481842338466 0x1fdc291851f1c3a 0x15cc1d08d05137e 0x228c3d987b918a2) (w 0x2284278844b1562 0x5410c844f113e 0xec66382f70466 0x18fe2e7863e8077))))) (q (q (q (q (w 0x2d6a439c5cd0d11 0xee119889f0076 0x424119c5251661 0xee01d88a6917b) (w 0x27b24f4c66f1cbd 0x292459549ed8736 0xe845d8849296b7 0x314600883c29763)) (q (w 0x3eba411c82311a1 0x113c23984710716 0x124c5eb8942998f 0xee600983b91a3e) (w 0x250e4d7865305b5 0x34e60fb83a914d1 0x22fc1e38037077d 0x22fe20d8198806f))) (q (q (w 0xd8c52790091bb1 0x32848048dd486c7 0xd8e2e585eb06c6 0x19a416290530499) (w 0x328633b8c8b0642 0xcdc6dbc2551f29 0x3756497803a9b97 0xe8c1df4dd98a4a)) (q (w 0x3d3423680369c07 0x2c343ee88a5085e 0x1b9c46887c511c6 0x546ec8dd50076) (w 0x2d261948b48806f 0x22345a48bb11145 0x2ec607f895f114a 0x864227848d006e)))) (q (q (q (w 0x38266ec803b0dce 0x228c8068c5f1691 0x22944468b3514de 0x123446887c112ae) (w 0x375401d86e7089e 0x12345d88e091bb2 0xec3738219089e 0x22544514bb19bb2)) (q (w 0xdf459a842f14de 0x138c452803708e6 0x23443e087c512ae 0x375401d86e7089e) (w 0x3b9c3ee40379bb2 0x37e47a6832d05f6 0x10d40aa804f20be 0x389c039885b034a))) (q (q (w 0xad46ea844f0192 0x257c08680ff002a 0x1b9c45288690432 0x1ce01d8bb1006e) (w 0x1f7c54180571e99 0x15e3d9895711c6 0x556201881b0c55 0x343477886030ba6)) (q (w 0x2cd41be84e91a32 0x228c02b847308e2 0x1cc227842f14de 0xdc086810b114a) (w 0x375401d86e7002a 0x3ff201bcbb11bb2 0x11cc59a81b706fa 0x1f04385895712fa)))))) (q (q (q (q (q (w 0x380444688d10f92 0x228c2e382571cce 0x12342348a6f0992 0x3540998219089e) (w 0x376401b86e7114a 0xec00a86e91baa 0x328c5278c9a806f 0x15e302877c8077)) (q (w 0x255c5868e0317c9 0xe0c22787c10f8a 0xe0c37f87aa80e7 0xcb66ad8d77070a) (w 0x1a444ab88d91131 0x113c74c87bf0f82 0x22623bec5730706 0x255c46c82d10d22))) (q (q (w 0x1ffc3a18e1c85a3 0xb4408181070dfa 0xe0c2b9877d038a 0xe8406a844f1a5a) (w 0x1ffc2e9863e8efb 0x1edc2a7463f8f32 0xe0c16847b78c56 0xd8c4e542d18ae6)) (q (w 0x228453788a51a16 0x544fb87c105a2 0xdc10c895f0742 0x257c82788a3089e) (w 0x34ea1b1c0370432 0xe0c1688ae30c7e 0x418a31fc44f0ae6 0x131c32c868f0b9a)))) (q (q (q (w 0x227c7eb826713d6 0xdc1b1821912be 0x3254681436390d2 0xd4c23288728f7f) (w 0x2d5460188a109ce 0xd8c06a81330c7e 0x413c4518015006e 0x1df44ad4465806e)) (q (w 0x119410c888d09aa 0x1ed401b8363002a 0x6dc3834465806e 0x1b4c4be89570cc2) (w 0x22844ad8be70f82 0x2d5431f8e9909ce 0xd4c06a8133089e 0xdc10c8e011806))) (q (q (w 0x1194194888d06c6 0x3c8c0fd463f802a 0xc0c4be837106e6 0x1ef43bd870b1dea) (w 0x15ec1c18b35006a 0x300c15a80d5089e 0x27a40028396806b 0x6dc0f48ffd1486)) (q (w 0x41742bb897d0606 0x171c01a88a117ce 0x1234234863f1146 0x864700836301aa) (w 0x1194194888d056a 0x26fc4b14035802a 0x5c16c876503f7 0x24021b1c2b5037e))))) (q (q (q (q (w 0x43469c4465837a 0x26fc7ed84928c7f 0x259a383c8ed11c6 0x22ca3bec1bf0706) (w 0x27da3dac8b51a36 0x1a6447188739fb2 0xb5c6ad832d0eca 0x40cc239432d889e)) (q (w 0x26dc44ac9f708e2 0x113c3b2876d11c6 0x1dec19d84649133 0x124a19dc7bd0f66) (w 0x1a6c7ec87b114c2 0x11c4239835b09d2 0x17d43d5877f0676 0xb6412a81bd0dfe))) (q (q (w 0x42c086832d1132 0x113c15a877d0a4a 0xb5c6db82d8865b 0xdc41b987c90e16) (w 0xad4196882311a2 0xe8c534432d8a4a 0x102c2b5433b83de 0x3f3c16a456b8826)) (q (w 0x1c2c77e837108ca 0x240615a877b0e9e 0xdc43e0877f1f99 0xcec41188d10bea) (w 0x33c06b82b5089e 0xd6a411c383037e 0x29ec4f5c2591f52 0x1c2c49187f705aa)))) (q (q (q (w 0x2ac43de87b30f72 0x6fc15a86a509ce 0x170c4d54a838706 0x3a34330869d1352) (w 0x26dc5f249ab8da6 0xb543cc876d1da2 0x2a0c4d583530f9e 0x4340d285f50efe)) (q (w 0x15ec0df83831046 0x21dc15a86a5089e 0x35c06488a3006a 0x2da4d5c525019e) (w 0x2a0e30d84190836 0x2b8e14989f31631 0x2ec630e828d0522 0x54c54189cb0b6a))) (q (q (w 0x16fc68c8687029a 0x123429f89ab1142 0x19bc01a82f7059a 0x1e6474241539146) (w 0xd4c07f87cf02ae 0x228453e8e8d1046 0x16fc2e1851d083e 0x131c34385690ade)) (q (w 0x54c44f8fd7129e 0xd443b86a50192 0x1a1a0a9c8a30cde 0x228444f85bf098e) (w 0xad4227877d065a 0x2282411c8a30cde 0x99c2df889f1356 0x19bc4118153155a))))))) (q (q (q (q (q (q (w 0xd443b86a51146 0x24043e488c482a7 0x1dfc0f885251526 0x21dc31f80d70bea) (w 0x208e067844f056a 0x2a4c48087c91f71 0x253c26385690a3a 0x1dfc411889f1fae)) (q (w 0x1a9406b80cf0bea 0x7c422782b50c7e 0xd443b886902a6 0xd4c27389848eff) (w 0x29bc16b8a3d114a 0x2a4c08588990742 0x7c422782b50a4a 0x243a411c3631142))) (q (q (w 0x139c5c685691cee 0xb5c23881ad06a6 0xe8438387650f66 0x1dfc411889f098e) (w 0xad4434887702a6 0x15220a9c035089e 0x1f7c7a6470796e6 0x2f9471389571bf2)) (q (w 0x224c03989f70746 0x1ce1c1844f085e 0x11c23bfc431171d 0x22e2411c44f18ae) (w 0x229244cc5c30b92 0x16fc2e188a100e6 0xb442e488a09173 0x231453787c1114a)))) (q (q (q (w 0x27aa168c525089e 0x37e44a18a7b0f0a 0x1c2c49187f70806 0x1ef43d987b91046) (w 0x29f459a88a5037e 0x16fc2e188b91142 0x1a2429282d11146 0xcac6648673113e)) (q (w 0x54c4348877111a 0x54e01a86a5089e 0x1fec3f8874f03f5 0x7ee2b981bf0b02) (w 0x205a168c44f20d1 0x228c2df88a114fa 0x1e74452844f14de 0xcc4133889f0d12))) (q (q (w 0x14ac29484a684cf 0x2a745308493126a 0x201407f810d0216 0x227c7ee8b39098e) (w 0xe84537860503e2 0x19bc33988a3111a 0x1e7419888a504ce 0x54c4348877110e)) (q (w 0x2ec20a9c035089e 0x397415042679506 0x1e161338117094f 0x1cc45085771a32) (w 0x69402b88a3065a 0x12341958681111a 0x1b9c45286e9089e 0x149401a887710d2))))) (q (q (q (q (w 0xcb63528153125e 0x255c39b87df1cd5 0x224c59a80631bf2 0x29f403982d116b6) (w 0x10bc292844f1142 0x12340d2878480e7 0x1e1668c85770b7e 0x17e426f8aa30b1d)) (q (w 0x106413e8ad702ce 0x15dc2df861b0836 0xa3458c427d8232 0x9f440bc61d0766) (w 0xc5c1bc8b4084fb 0x46413e82111a2e 0x1ba43c2832d091a 0x228c43b80731a32))) (q (q (w 0x2294497852500ae 0x1b9c4348887089e 0x3b3213ec03502a6 0x216c3f18bbf09c6) (w 0x9f40d89011065b 0x228c0398d190c06 0x2294227888700ae 0xd443b88690dce)) (q (w 0x1ce0a9892f0a4a 0x6c4642806310b5 0xda407589ef033a 0x228453e82d109ce) (w 0x9f6217852510ee 0x51c49481df13f1 0x1ba4373848d04ce 0x34641988b690b7e)))) (q (q (q (w 0x345c7f84147925e 0x2e5c4ec8b4114b2 0x99e19882bf1dda 0x6742a781ab0659) (w 0x34643018267028e 0x1b9c452842f04fa 0xcc4497852510ee 0x99e53788a2828f)) (q (w 0x22942278073028e 0x24bc01a88690dce 0x19bc133407382a6 0x1b9c49788a500e6) (w 0x2aea039c44f02a6 0x3ed43694147833e 0x2cc453084e710a6 0x18a42a4415391a2))) (q (q (w 0x1fdc3ef82290f9a 0x1ee44ab874f0e16 0x3cf423881390f7a 0x390213ec1bf01aa) (w 0x2aac18f832d833e 0x194c4d74785833e 0x2dd245cc77d1127 0x113c3be490181aa)) (q (w 0x5823bec2b501aa 0x4fc0dc871f0eb6 0x4fa0b0c06512fa 0x1f244be8729043a) (w 0xad44688be71526 0x87606a844f0212 0x2c62487c8d511a1 0x124c112839b03d2)))))) (q (q (q (q (q (w 0x1d943b588e30de6 0x8a43a08fd2926b 0x180c317494383fa 0x2b0c2d885d31fa6) (w 0xe141cd83b70dae 0x2474239849309ce 0x1d3c4ab88e3104e 0xd4c4a187470e8a)) (q (w 0x24d438182dd056e 0x8742bb8599089e 0x1944878103020e 0xdcc0b0462f81aa) (w 0x240482e8be706e2 0x3542278109056a 0x6fc1c188b882c3 0x5860b0821c9173))) (q (q (w 0x8a438182b71fa5 0x3a6210ec74f0e16 0x1df40b048d591aa 0x1c2c3fb87cc8efb) (w 0xc0a480c7bd0f72 0x24d608482b520ba 0xd4039877d10ed 0x21dc22788b88efb)) (q (w 0x22e603980d5006a 0x1a444528af51145 0x1b4c2da88531a32 0x54c2738a610c06) (w 0xb342278b31092a 0x29e20a9c52501aa 0x139c51e89890b7e 0x14fc099848d08d2)))) (q (q (q (w 0xe84503498981aa 0x934190820d1146 0x16d42fc88a51916 0x1a4434f89890dae) (w 0x1494166844f0cca 0x22920a9c15301fe 0x1b4c5bf84e71046 0xd43be888d02a6)) (q (w 0x22e4450807301aa 0x2f9c0288f8e82a7 0x32a24c4c0d5121e 0x644141853d081a) (w 0x262407f83210332 0x293c13783790116 0x22943c2885b182a 0x199434e86c50b6a))) (q (q (w 0x14fc1668877091a 0xd4c45080d50a4a 0x1f9c1378a4e8507 0x1ef408381b90e16) (w 0x1b342388b310da2 0x149406a844f09ce 0x346413346c586a6 0x5ac1e986cd8832)) (q (w 0x262407f81990322 0x3054527826f0116 0x17dc3c28c8b10b6 0x16d436788a50bf2) (w 0x54c1a982830d8a 0x21dc22788b91142 0x14943be888d059a 0x54e03980d5006a))))) (q (q (q (q (w 0x214c2398e810f99 0x144385895711b2 0x1f243e08a6100b2 0x3542278495121e) (w 0xd6c56187808507 0x1f3412c82b70716 0x236416e870308e6 0x2154426870b12ae)) (q (w 0x340a1adc1bf01aa 0x1b7434088a30c06 0x19943488c7515ea 0x189411446c58cc2) (w 0x1ef448081390e9e 0x354238841d04fa 0x2be4413427d837e 0x109c36e862b0c9e))) (q (q (w 0x3544808cc70c16 0x18962928283037e 0x5ac66383f70a79 0x1db40cc8191136e) (w 0x293c16e83790116 0x18942e986d506a6 0xd6c362827d09ce 0xa0c07f81070206)) (q (w 0x14fc352848d037e 0x305442d877d111a 0x21dc37388a50f0a 0x35401a844f0a4a) (w 0x194487427d80e6 0xd6e06a85250507 0x213c4ab8a031129 0x149422786c5109a)))) (q (q (q (w 0x208a312c6e7114a 0x1b1603980d509ce 0x7f21dcc1390771 0x1d042a3864f1a52) (w 0x1c2c10e81430e06 0x1b4606a87290e9e 0x13a422787c910e5 0x347c82f8df88f03)) (q (w 0x1b440a181bd0a8e 0x13a41dc87810e52 0x41c06a847108e6 0x113c292835b0206) (w 0x1e0606a88228773 0x347c02c81bd0da1 0x27dc7e387811bf2 0x1ecc3dc88e309c6))) (q (q (w 0xd6c08383b90f7a 0x14f21dcc44f0a4a 0x6640c8816b0d9a 0x1b5452783790116) (w 0x189436283b90ba6 0x22841ad80ff0206 0x1e1442d8c1504fa 0x14940a986e7114a)) (q (w 0x35443b844f091a 0x223429f803500e6 0x26ec3e641538efa 0xae4381427d85ba) (w 0x125c1be8fd90df2 0x238c2df857708e6 0x1c8438f88a312ae 0xa0c294813f11aa)))))))) (q (q (q (q (q (q (q (w 0x228406a844f17ce 0x14dc45f435b80ca 0x2c6434488170616 0x16fc2bb85b11a2e) (w 0x6741cd83a11146 0x1ca447181430926 0xee624687bd0f66 0x16fc2bb86f90c5d)) (q (w 0xee4239837d114a 0x3fc1668fd70b6a 0x584446806506b6 0x227c45c88a110ee) (w 0x35401a8153125e 0xb5a29ec44f00e6 0x1b943298bd1066e 0x214c0dc85a10b4e))) (q (q (w 0x2984385821d1006 0xe8424987c90f8a 0x2b0c29e88a30c0a 0x22941dc8473070a) (w 0xb342278fd70b6a 0x41c07f8161111a 0x2284032835b0206 0x54c497889f1172)) (q (w 0x1cc06a803510ee 0x12447788ba082a7 0x40c0a9852b0a52 0x22e4032835b020e) (w 0x1cc06a8877089e 0x139c1684153806a 0x3a320b0c79d114a 0x15ec0b08369182a)))) (q (q (q (w 0x16da10ec0c90f3a 0x38640f489cb082a 0x1b7432786911526 0x34640478603111a) (w 0x149422785bf0aee 0x51c10e88a104ce 0x234442987c90e52 0x1cc2278525203a)) (q (w 0x1e74452803510ee 0x3a320a3c153110e 0x2cbc6a3421d8352 0x16c40f4839b044a) (w 0x34f4451861b0b66 0x16242fb83d300ca 0x934193888d043a 0x1a7c0db826505de))) (q (q (w 0x2a1c36b86610cca 0x113c44f8fd713a2 0x1e74452803510ee 0x1cc28283690192) (w 0x51e0a38153110e 0x113c59a80651ba5 0x3f4436c888c843b 0x125c047837f1fb2)) (q (w 0x255c47185bf08e6 0x2354390871f1146 0x15ec82e8065027e 0x113c1418529043a) (w 0x1b746ab88a2843b 0x2344530885315ea 0x51c10e42678a4a 0x221c01a887700e6))))) (q (q (q (q (w 0x1d3c2fd414782a6 0x1b5c27384710f7a 0xda457881b704ca 0xc7464580c903d2) (w 0xc9c15f823514b2 0x51c07f8109111a 0xd443b8073089e 0x29420a3c153110e)) (q (w 0x109c62a421d9792 0x153c2168c0900a2 0x34c227814119b2 0x238c3ee87c90e52) (w 0x2f7a168c52511a2 0x3243ce88a102c2 0x39ec237416186d2 0xf4a1adc4e70d8e))) (q (q (w 0x5a40b5824d0c36 0x6140bf808100fe 0xd6e4978d1906b6 0xee644683271369) (w 0x193c45181f11525 0x113c0b0826706b6 0x1f044ab819d06d2 0x67c42d852511a2)) (q (w 0x3241dc810905a2 0x1a9443b879d114a 0xa0c43b4161925e 0x1cc292803502c2) (w 0x54c4438147125e 0x844535800a82c3 0x76c4508bb51146 0xda40f4818d1542)))) (q (q (q (w 0x8d418e836f1916 0x4244468327057e 0x2294039816101fe 0x14940a988870f3a) (w 0x28120a3c147125e 0x2a4c46888a50c9e 0x1df444385250f3a 0x19bc45181f1089e)) (q (w 0x2234084803510ee 0x54e03981470ce6 0x221a0b0c0d51269 0x24bc44f816113a2) (w 0x228c44681f102a6 0x51c32c866f0ce6 0xd601a807310ee 0x2b8a039c41915ad))) (q (q (w 0x1cc30e4147841a 0x4fa039cc8b028e 0x1e7444341479566 0x58614989f282a7) (w 0x99e08681ef1525 0xa0e2c78c050b25 0x1522023c0470b6d 0x200c4b142d18fbe)) (q (w 0xd6e0df87770de6 0x3e4a1dcc8551f25 0x16da216c9bf1246 0x5842db4505a07a) (w 0xb141838903049a 0x14f62fe86d482c3 0x16264be903511c1 0x17cc12645fb8e72)))))) (q (q (q (q (q (w 0x189633b87d48be7 0x1922317ce790499 0x2b8468646c584b6 0x782366c5c90aee) (w 0x1b142c846d1800a 0x96c2c846c58d7a 0x7a44f646d98d7a 0x1df60f489268dcb)) (q (w 0x198434f8c810499 0x1f362e489948f03 0x55a3eacc8b0331 0x16f468347e78232) (w 0x19cc195868a9047 0x22566458c6a90e7 0x1efe33086910f7d 0xd4c2e9883f05a9))) (q (q (w 0x22e65ac8d42907f 0x58245fc5370ac9 0x5867e58c8b0cd2 0x3eca46ac32b1789) (w 0x2154427874f1406 0x24d634f9060921f 0x1b542fc8c8b0c5d 0x17dc28c86ce8c5f)) (q (w 0x14602881409313 0x20b24cac005094d 0x131c6d8482d87ce 0x1b4c49a86d69357) (w 0x20b43674935949e 0x186c0948816905b 0x8341bc8b4b0642 0xa0a4dac5bf0cde)))) (q (q (q (w 0x27460028283872e 0x16cc2d882110765 0x404c26f49d98c3a 0x134c0b249eb8bf2) (w 0x27ce02a8afa89a7 0x2d4a26fc1dd09bd 0x27e621184030c16 0x3ce2502c5111269)) (q (w 0x6e416a4a518c0e 0x24d40b0889485ab 0x58633b857713d6 0x31606284e108cd) (w 0x13861628a5d06a2 0x3b2a19dc10d0675 0x12d478f48958ce2 0x29ae33b8c8093d7))) (q (q (w 0x3cca537c4b71bb5 0x19e47904a798cf2 0x2aae29a8f509527 0x417a139c1f504e5) (w 0xdc40564abb8846 0x258e0df8962815b 0xea570d011129d 0xda44c7403b8b8a)) (q (w 0x35540028c4695c7 0x1b5433584890b1a 0xbd428b82ef0cca 0xe62578c36901f2) (w 0xfb434785871a9e 0x1b3c260865d0906 0x1ba458786590a12 0x2cbe6b38e8695f7))))) (q (q (q (q (w 0x18ba555c4bd1555 0x19bc6fb462f949e 0x2ce60328e929663 0x2d4e1b4851117a5) (w 0x2d4a5acc19d1771 0x1a7c2f94b53864e 0x17ce52786d30dae 0x3bc25adc3970b2d)) (q (w 0xccc7324b738a52 0x26fc37989628667 0x1964332832096ff 0x322c5c98ad6971f) (w 0x1ef462187b295af 0x2e5e4c8871e9727 0x169a0cac16b0329 0x6f416c4ba19002))) (q (q (w 0x41643298a689763 0x7c459b4bb58212 0x1b40ab4b378742 0xda44bd8a869773) (w 0x874752497b8a22 0xda42888e69030a 0xbfa10ec97b0dd6 0x1f243e2877b1006)) (q (w 0x25ee3738d8285ff 0x382a117c369045d 0x14c42b44a878be2 0x19a418d4bc589fa) (w 0x2b6c4114bc98cb6 0xdbc3714adb8aee 0x112433486030642 0x12541cd80ff0b6e)))) (q (q (q (w 0x19dc471892313ee 0x303c1264bd38a4a 0x3bdc7704bdf86d2 0x2f9612586171c1a) (w 0x17ca5f3ca4f0da9 0x9f2601c5171fe6 0x9f60df89a511b2 0xae40818c7105b1)) (q (w 0x303e4d28eaa980b 0x22cc621c6e91c2d 0x310c43e48a99152 0x2f141e94c5790f2) (w 0x6742b78e771b6a 0x198c6954bc58a12 0x174c3df86d498bf 0x1d1c3a28c0f1246))) (q (q (w 0x16d473884c898d7 0x1b32638c97b0bd6 0x17ac2da8c711c2e 0x1b362df866f0dce) (w 0x26d2638c39b194d 0x2ab449a81610612 0x410c2a741618b7e 0x27fe07289fe936b)) (q (w 0x149413e87e91211 0x1b9c0a187210e52 0x242645288a100ca 0x223442d86e71805) (w 0x2424556c19f114a 0x3cfa484c0351136 0x2cac0fe8103070e 0x1d1c3cc8fa1027e))))))) (q (q (w 0x1efa601c0650e42 0x14946358943121e 0xd4c32a82b7118e 0x303c16e82d90ba6) (w 0x6fc28b8c03134a 0x226c2cc88a100ca 0x24264438909006a 0x50c39487e9132d)) (q (w 0x231c62f809c921f 0x174c33f83530ca6 0x303c13e82dd05b2 0x145c60189a511b2) (w 0xd444d88a1037e 0x24242e18887114a 0x9098b32 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(10,92914571714612),(11,10957829906074121445417),(17,127006949040225),(18,98967322140813),(26,16979255381),(27,141298586280021),(29,633901773749088904827306033321),(35,74357498236005667501695111),(38,7305658333200229924999),(40,10330361346455935041543),(43,508963389050642514),(57,39881687941440266354469375684109402262),(59,92369178460297),(60,131956429430928),(65,1108013065977659545),(66,8117490733721517818010),(71,140753059111093),(76,10330415389651463372805),(77,2793753),(78,13134536697924198768681),(86,495449840583925815),(87,563003285574426679),(88,12544200348019135275027),(89,126033542186047456325828627),(91,8191174119527472611470),(97,76171403451734879827820699),(98,117661972979867),(99,7748447760357436604563),(108,74659729681894428019957924),(126,158883322904620),(135,1992356458997481521156),(162,4612194980716792684626),(163,1391626030229389320),(164,14020088513050473570349),(165,8560320698774472663204),(169,16980516916),(170,4169459615996836446287),(176,42540427909028074578222074406112780448),(182,990912327162527892),(183,2695479),(184,127004800630824),(198,103366375415972),(202,999919526551486614),(227,8560320698774942154901),(236,77380329298372757644959878),(241,18740379517029239962648584),(252,17531416839961858464342022),(253,3984960646211910934569),(254,732949363068065805943653335046),(267,1035927981732978822),(269,8539926918379562255679575762018345),(270,76472970819332340091977876),(271,1711436585126035547),(272,15385147560759206117436),(277,217709342736460),(279,9334881263145949929620),(280,92368640614409),(281,3579082729299831341076),(282,104465887043734),(284,7748766871446167756795088470466611),(290,220455974060076),(299,127008090030249),(307,28412966863738020437499911),(313,13209264929289064030255),(316,1396146124410445839),(317,1720442132025958439),(318,1032519373351505834276999733268),(320,128452426897000134244352014),(321,5132024103121443089840328007811204),(325,8191183131675536392342),(327,1040455223477985427),(336,609136625549358428175966994566),(359,11363649242107861958661),(360,1873550777609060432),(362,11363464594523139973161),(367,1855536378965319712),(370,1031445275444158597),(381,3394583760616229994504),(383,12654930343813439741990),(394,192970331111500),(395,855785096552431766),(399,2892057),(406,10330613552982870097937),(409,1153049063056547993),(412,1396149423549374502),(413,3210102794234831904775),(414,126035017979635242799349786),(417,1135011022027194523),(422,127557778972856),(423,1108009767241474203),(428,1589821251701473300),(429,11474338740137988890665),(433,3800484172986658922516),(438,1108013066178961561),(476,15939599230480971186214),(485,224306412503116),(510,828761848916811924),(513,227056735150159),(515,9076626847213796114495),(516,128452427041132916653998094),(526,29319919527918515347783700),(534,1860048775423967270),(540,77379554490087314904318097),(548,1071984270166769830),(549,140752992002217),(562,767540355810700743991263117318),(571,1008925627770929239),(595,4990064567963310287404147288637574),(597,999917878962077846),(600,3121521),(604,990910129817165977),(617,155037515333659),(618,140753059111081),(623,9335097462319832473733),(624,5071174397523272421231499501068471),(625,3481969),(636,37480131907821365780660300),(642,74357793388417197140197542),(649,139103053717710),(670,626473226597592430477972045996),(693,9445746396615621009568),(698,222108194734179),(708,6247705145133938837241673724141572),(709,70427898945374174525563028),(722,108202661326193491427246103),(724,4726373431238916359465472586301590),(725,619042261483807790925434208406),(726,4612194984565821653040),(730,9335137994716076212392),(732,14021128846212858519629),(733,9076838540034976899143),(755,13208377720165357772847),(761,1153060609002799278),(762,213856219611140),(765,7870337527507329603326250598998020),(783,596758434119235748101247860910),(785,37783101318059662709833774),(786,71939646596753318401589398),(791,9335178527112722571438),(798,4501514520122959978537),(799,3800421137435417001991),(811,1909593318791725106),(858,1711436585126035516),(859,1477236207812411397),(860,33853944789819433645621292),(862,71335183677961894102401192),(863,1261030437799796758),(866,5192893616968946859784893688610984),(870,626470506182461404535038738584),(872,810742502202318983),(876,71335183677961894102442152),(882,1044962114592628775),(888,2810165),(889,3481897),(890,216055242866692),(891,104465887019161),(892,8560307171472714309669),(893,124824616366432827151122451),(894,222652312633348),(895,224851335888900),(896,7748447747163028619411),(897,11363577184513824161817),(898,963862685744357416),(899,30528956037008634526974032),(900,1765445692438265902),(901,3547445),(902,72845455256526777146785932),(905,3547409),(906,213858904293420),(907,216057927548972),(909,77380587593332631719485585),(910,9076811516241478590614),(913,29319919527889374464344072),(915,3514649),(916,3547417),(919,3318043),(922,3318049),(923,3350817),(925,3252517),(928,3252519),(932,9224480046622218576019),(933,1337586683192983560),(935,3547433),(936,213861052039244),(937,216060075294796),(938,217707194990636),(939,1612345298024448007),(940,222105241501740),(941,224854020571180),(942,222657145061452),(944,126035128889805808591347780),(947,235850613440580),(948,1711498158918287452),(951,1031425482020004013),(952,2548009),(954,3137847),(957,3547447),(958,10921224648302719737864),(959,1477234008655208465),(960,626473529050466816413817823404),(962,34155733495824480477544465),(965,8523251547150365327510),(966,3252549),(968,218259904036963),(969,29319919473846178935898120),(973,3023177),(974,16980517045),(975,235850613440520),(977,959367887847833774),(978,3800484193329906098217),(979,14020088513050473963612),(980,9445872508950864920789),(981,224307217989731),(982,1878068121400131634),(983,1896082519909613618),(984,1927607717301207090),(986,9445741873217737097312),(987,34156213174251582665654304),(989,1108011416911544489),(991,14094443003379419193438),(993,1153056760108064921),(995,71335183677961896250147013),(997,77682782100701645718757512),(998,1139543212245549244),(999,15385039458423552778281),(1002,8191178622027588354190),(1003,1108013066782941337),(1005,762589200042650530362150666244),(1008,4612122917624860950560),(1010,3514721),(1011,7969817686545534189704),(1013,4624924235346818366299457996398740),(1014,4612194980714644938793),(1015,8560329705973257527462),(1017,1477236208819634246),(1018,3449189),(1019,3481957),(1022,2941225),(1024,3449191),(1025,3481959),(1028,111229698831694382343258181),(1031,13826097307),(1033,14610325770565971460142),(1034,8560329705973257527465),(1035,72544367761002406014992518),(1040,1153060606586691772),(1041,1085497268072390820),(1044,1860053722890649650),(1045,14130629346659406372886),(1046,77380587633869427754893521),(1047,633901773527669423100053332116),(1048,633901773527669425848832401556),(1049,1153060609605869629),(1050,14648255077280829849604),(1051,77380144799411771899838671),(1052,117112149426308),(1054,1715933587817988144),(1055,71635828136344082803212324),(1060,3137877),(1061,7047444454062500708488),(1067,83572547723273),(1073,995412625301930000),(1074,101708449873944),(1077,3984951637365872042066),(1081,140751985369241),(1090,9335137999664684073136),(1093,1265559329550417942),(1097,30528513261094473547677716),(1098,139103322169528),(1100,132506788348004),(1108,76473634933670024986755156),(1112,23112737947774411899109361344386833404154432815272),(1116,34156213174254881670037540),(1118,29319845718424220560728084),(1119,9445746396616225063119),(1120,2951785314162053398536),(1121,623994323909329235074583462020),(1122,1540287703718486098),(1123,1139548160517644476),(1124,138555311235258),(1125,115154353777909426801123369),(1126,12685058222),(1127,210015110283326),(1128,1540282755446382614),(1129,114860497212369227316109380),(1130,972878135564640404),(1131,210013029818430),(1132,3416421),(1133,34156213174253781957345348),(1134,28412966809682178847457288),(1135,11363577188362316300313),(1136,11363577188362450542617),(1137,3383639),(1138,2810185),(1139,1481735960290443286),(1140,3800452665382459850760),(1141,15237433991081509568534),(1142,3383607),(1143,2547993),(1144,18740379584583234373206036),(1145,25691961310803128658108438),(1146,3416445),(1147,3121505),(1148,37783433354953239219109968),(1149,4612172460519766794272),(1150,923346238124015764),(1151,14295687315),(1152,12581165902558564524052),(1153,1071984270166614182),(1154,26297272838392927807021076),(1155,1720443784716410942),(1156,42041521167871471171527086920075255828),(1157,2810137),(1158,1544786353395785750),(1159,29319661219429147002175496),(1160,15101321420),(1161,14094969864054763257903),(1162,117107988676740),(1163,120960709206164),(1164,77380587570808037050065044),(1165,1396149973036736534),(1166,1531274456680013844),(1167,33854018585804027250196524),(1168,14020088513050473963580),(1169,3383679),(1170,3137917),(1171,10920927384338228887560),(1172,10268893316),(1173,37783433377478385121067088),(1174,12416393256),(1175,17249050720),(1176,17247993952),(1177,1153060609405583580),(1178,1153060608197492910),(1179,1612349146651205702),(1180,8117540287063797440665),(1181,4612194985664729186352),(1182,3800484193329906098198),(1183,1153049062452437032),(1184,990910679572709445),(1185,6003873047959521407133030128091142),(1186,3137889),(1187,233651590184968),(1188,1544781406935744532),(1189,3023157),(1190,1855536379099480096),(1191,10805780576),(1192,4169428079254102523912),(1193,2941271),(1194,13135613059886018633764),(1195,3416405),(1196,29319919527918515348176916),(1197,15637184552),(1198,29319919527919614859722784),(1199,12415467544),(1200,210015110414430),(1201,108209781791927237838544937),(1202,3449173),(1203,25692699239112873404039188),(1204,123709488251030),(1205,14094852763866106617878),(1206,127557845835929),(1207,10330424401798990340103),(1208,29319845709414273399390228),(1209,210015110414398),(1210,972878684850667656),(1211,4612194981816908087334),(1212,1112492474403037332),(1213,139104396042456),(1214,11363577185613537116185),(1215,17248952444),(1216,1720516351812681790),(1217,1724940787072729168),(1218,9445872508951536042172),(1219,12416393268),(1220,1153060609606852813),(1221,3320765255823988736044),(1222,7932928714643804070023),(1223,103366442524819),(1224,1860016886029533206),(1225,990909030103941189),(1226,4990064567963310287404147288637573),(1228,972861642084778119),(1229,945894395664112099661947134046),(1230,1139529467276443801),(1231,121510666346702),(1232,14832804046),(1233,105015844151461),(1234,3416373),(1235,9445872508950931939516),(1236,1153060609002676412),(1237,1153045214430625945),(1238,1153060607929073880),(1239,30528992889958886600376340),(1240,10402971780),(1241,8781695141206178586793),(1242,34156213124710336557350944),(1243,3514709),(1244,1153056760107802793),(1245,1153060607592603709),(1246,1013428677844189334),(1247,3383655),(1248,2941285),(1249,3137817),(1250,950360688727212182),(1251,210013029646387),(1252,84122639843460),(1253,16980353230),(1254,15384967400829514850324),(1255,9445746394417134698656),(1256,5132024103121443089840328007811207),(1257,121510263562405),(1258,1108013065977536665),(1259,7932928714643804045462),(1260,4990067043843388858164698697621678),(1261,3121461),(1262,68010194893611054185111712),(1263,8523395679932774531204),(1264,1391681012522254396),(1265,138555311251631),(1266,10268876934),(1267,594278926303732231058777817224),(1268,8523413693228685508742),(1269,1139534415213011077),(1270,1044962118283944007),(1271,564567155771016743521914978452),(1272,1008928926440472731),(1273,12101573072442370629639),(1274,9076816018191838306482),(1275,1540284404713799750),(1276,62128246087728),(1277,1387154318989631508),(1278,138555311210671),(1279,139102718173331),(1280,74357498168427482627506328),(1281,3449175),(1282,1153060608197533870),(1283,36876406926329292692013126),(1284,1661854653530554376),(1285,3449161),(1286,2892105),(1287,4169401060404446363656),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,3320765255821304053764),(1291,25691813727839492241530886),(1292,76171182117838041390874820),(1293,623994324093810174514053849224),(1294,138554573168781),(1295,29319919505397767626555414),(1296,3449129),(1297,3023145),(1298,959382182505381981),(1299,972895731307806868),(1300,1711498158918287420),(1301,138555311210687),(1302,3579082725450399875080),(1303,37783433305411993916112928),(1304,37783433305410893599178784),(1305,623994323909329235074650570885),(1306,1878131345130995772),(1307,178676679950412),(1308,940942028867029695485570416676),(1309,100617461989524),(1310,3579082729299831734292),(1311,2793801),(1312,16980336855),(1313,9335097462319832735908),(1314,9076843046387410083975),(1315,1540284404713824326),(1316,1481731012152557588),(1317,108210298332287599078989862),(1318,1396149973036736550),(1319,16980091054),(1320,34156250045217882449068076),(1321,6936804533563372503174),(1322,107606942218116409841975316),(1323,4501501003276764282912),(1324,9076626847213997441172),(1325,12147925126),(1326,9224412492627606724791),(1327,1724931989905834064),(1328,3514711),(1329,2810167),(1330,990895282853150867),(1331,1396146124611698710),(1332,26297162157928486757777430),(1333,8892375605650314944687),(1334,10920927384338698674214),(1335,1035949974516048078),(1336,208915598770268),(1337,29319845718424221567590425),(1338,9335160511064878760114),(1339,7969822190145161576581),(1340,8191322751510926254246),(1341,13134568224770857803817),(1342,15301517381),(1343,1044962121572876441),(1344,609139345669368582630597296297),(1345,8818584112558756855958),(1346,1585329197751697440),(1347,77380587593332082769240233),(1348,140753059373269),(1349,633901471333153050184327495884),(1350,833265998501306502),(1351,1603340847750209572),(1352,1153060609606779054),(1353,67103352950426848959185046),(1354,28412966809694825110355993),(1355,8560320698775009263749),(1356,1481701871268839432),(1357,15385147566807594008612),(1358,3514697),(1359,37783433282889047305846804),(1360,103366375415941),(1361,108312969494662),(1362,69823731201487537983512728),(1363,1333091880732508185),(1364,1477224662940590105),(1365,1040455223410622617),(1366,626467483203302595822268719129),(1367,1531279404817883156),(1368,1531279404817883218),(1369,2531609),(1370,12416524340),(1371,37783433354955438108090450),(1372,4706086072895540145821421006397460),(1373,62128246087688),(1374,116562259910788),(1375,114860497212360430753120276),(1376,11400650838089163833364),(1377,218254266122244),(1378,626473529050466816413817733289),(1379,4612100396326377136148),(1380,33249260460539738191224854),(1381,1265540635704983572),(1382,1612349146651058246),(1383,140751918506168),(1384,12416639028),(1385,138555311210669),(1386,74357276803008194235818162),(1387,8191178622027588354193),(1388,37783433354950489835978772),(1389,596758434119240263244606505128),(1390,1477219165248233497),(1391,940942028867029695485570678852),(1392,1585355589789032542),(1393,139100570427539),(1394,14020088513049064480837),(1395,6937193211099269804917620864696407),(1396,74355948497810652302508182),(1397,3136320334185749331972),(1398,4169401061503958286368),(1399,1531305793096949828),(1400,139102516609205),(1401,15237506057473788264470),(1402,1720442135448969310),(1403,1040433780048076967),(1404,15975263202941212065817),(1405,139103322153144),(1406,12101573072442370629657),(1407,2924873),(1408,102770058244436240212721684),(1409,3137893),(1410,1139545961829695657),(1411,508966136084504593),(1412,3137895),(1413,828761849185280148),(1414,3481929),(1415,1153056759638302904),(1416,8707709976289488437393),(1417,1153060608667197628),(1418,139103322218702),(1419,132506655137976),(1420,127008962560166),(1421,187472101801992),(1422,1607853794636169276),(1423,1261021641035644935),(1424,74357239914028594649227462),(1425,9076811514592278274246),(1426,9076770979995400183955),(1427,972895730301067411),(1428,13135613059885548470292),(1429,1477242806694608904),(1430,923346238124064922),(1431,140754468642997),(1432,139104396042424),(1433,2941257),(1434,1531349223336460308),(1435,13208377720164619575337),(1436,10330568524684251570196),(1437,77380144799408473029337248),(1438,9076694401758298259591),(1439,846777897162416149),(1440,131957435981998),(1441,3984951637364395507720),(1442,309518561313305554164793163820),(1443,15237474527328594223145),(1444,1040449173949063318),(1445,8781695141208258961583),(1446,27808430103891370167156756),(1447,4612194981816907989030),(1448,309519165776170312837313724457),(1449,77380587534781986595315880),(1450,31133234447846164322787348),(1451,65288783476258500376731781),(1452,9445746396616224137249),(1453,71335183677954199131553924),(1454,1612356294147891270),(1455,4058747620859629395990),(1456,7674638264415596716172),(1457,9445746394416664912032),(1458,9445746396066469306528),(1459,13134568224771730079753),(1460,127008962707640),(1461,1085494518890561720),(1462,1139511872942538905),(1463,8781474434586324025489),(1464,27204041026120535947534340),(1465,28715198332165122271887366),(1466,26297272802364132197343252),(1467,9076843046387409543207),(1468,1040432681274720431),(1469,1540347076876484630),(1470,1126004373065261234),(1471,128463605808585524549951529),(1472,855771900198109279),(1473,7969952822025031950489),(1474,1022420481855627428),(1475,1477288985041903641),(1476,1477242804748034056),(1477,1022418282630906004),(1478,77380587521266241387331744),(1479,1130507972356915350),(1480,8523224525002509566087),(1481,12581143367518601535526),(1482,8449437547608159715461),(1483,1265541735216627734),(1484,9076626847213997645974),(1485,4169428069906106163208),(1486,1612349146651205670),(1487,8523251547150365401238),(1488,1896075923175292966),(1489,29319882602901317951209476),(1490,79172420902953),(1491,636369190424472543453699539080),(1492,1612345298226176038),(1493,1153060608666992763),(1494,13134644792563807830084),(1495,1724930340168548374),(1496,11363433067675876753413),(1497,104465887043719),(1498,31133049957879182753316889),(1499,1139534415078768788),(1500,65287897906426778783719557),(1501,9076870068535266418886),(1502,7969952822021810364549),(1503,131944684003345),(1504,131951059410985),(1505,4612194980716322717732),(1506,9445872500154570547233),(1507,77380587633865579531305157),(1508,1022421581367271574),(1509,27808430103891370167140360),(1510,1032498819066746063026261762116),(1511,1080994217999302821),(1512,31131979875570177766735876),(1513,1022608598670481767610406592594),(1514,1787959290313760772),(1515,1837530776884428881),(1516,8892267488468502978700),(1517,139105066926284),(1518,1139540462862303411),(1519,9445872497403442348204),(1520,9261373529272213880982),(1521,12101519022650443505689),(1522,4888635188481643205669913334481065),(1523,1139548160517701806),(1524,3579091739247529984008),(1525,3023129),(1526,968371786755506323),(1527,14429888659),(1528,6493974569610130817159),(1529,37480722248671019093557292),(1530,14967038156),(1531,7674638256168252850309),(1532,123622995615113317506555912),(1533,131957436063918),(1534,4612194980717128228900),(1535,15053002578593220976646),(1536,436899197338763296),(1538,26296092093637178211598355),(1539,1396149973036507155),(1540,1585320401255964704),(1541,1477234008655077393),(1542,1603350193599430733),(1543,15385071001762416369684),(1544,7674777876553801015436),(1545,8191322747111268819079),(1546,1318928),(1547,125358017388709),(1548,9076798002144061571143),(1549,13208332681418425950249),(1550,1333091880732491801),(1551,990910679573217461),(1552,1139529467276443829),(1553,8117540287063797440645),(1554,11437229051169969717255),(1555,119997324825803115358003204),(1556,12987070831176964505632),(1557,1711436585461653564),(1558,274751466596843564),(1559,1787975782988161030),(1560,1711436584052031547),(1561,1711436585461653596),(1562,210014908588079),(1563,1333088032240345093),(1564,37480832969667857997201445),(1565,2941239),(1566,945896811228035281817214500910),(1567,167679415926828),(1568,4132331908230449299472),(1569,1139545961226051797),(1570,11437229051170506792998),(1571,130307430326404),(1572,1612345298024325127),(1573,1612345298225864751),(1574,8523413693229625057431),(1575,841829755485587614731245502468),(1576,1477219165248200709),(1577,1603340847884836932),(1578,2515249074903823188992562502352900),(1579,76473634933637039369388072),(1580,210013029621815),(1581,1612345298225651719),(1582,990910129817288852),(1584,945892588104166460805685567520),(1585,14020088513049668231213),(1586,114861087508179586625601596),(1587,1477234009393643528),(1588,51509674068472335329081600336944316420),(1590,1837521980321570894),(1591,10920927381589449711621),(1592,180333263233032),(1593,14508622630536774728974344),(1595,972895723387936791),(1596,210014103388219),(1597,1085469776657350801),(1598,1085494518219399313),(1599,33853944789827131569438764),(1601,1612345298024800335),(1602,3579091732649654616072),(1603,9445818460800285515857),(1604,13208332681418425835527),(1605,12819292332),(1606,1139540462862188716),(1607,1112516666678870180),(1608,936845489315389576),(1609,1540287703248216083),(1611,886432171481282684980134993958),(1612,999917878961037335),(1614,8412688192243149996164),(1615,92918531629193),(1616,72846340961463739788607638),(1617,9076883578782177681577),(1618,222657614962764),(1621,107606942186586264648056868),(1622,217709812637772),(1623,1873552976028237894),(1624,227057339318334),(1625,9076820523440733208726),(1626,123709890928846),(1627,140751918268569),(1628,1585320401456799761),(1629,828762947890700311),(1630,1531279404482338836),(1631,4612194984565821636688),(1632,4501501006575768682534),(1633,1139545960756215992),(1634,9335178533710866424028),(1636,139103321907353),(1637,9335065929974743072916),(1638,9445872513900143747292),(1639,5192923331761425261500518847054021),(1640,1108009217821393049),(1641,31133418946813199999303688),(1642,1589822351347433494),(1643,609131788111892360949530787975),(1645,1603411766250586180),(1646,65288783476248604302254213),(1647,1139543211373158584),(1648,65289927187904617560219783),(1649,74357424381469331744276614),(1650,1035946675980648595),(1651,972878684850626695),(1652,1612350795918622799),(1653,34156213124709237045723168),(1654,65289927187891973176492167),(1655,66796730625444760787353622),(1656,1049447026616762533),(1657,7969822190145161560199),(1658,74356280539203979342659716),(1659,7969961814928219381908),(1660,68915560935102388437680260),(1661,9335178527112722612397),(1662,8892375604550803300525),(1663,8892344070006422151300),(1664,140753663484088),(1665,1071984270166999137),(1666,3800484194429753286741),(1668,990912325283381388),(1669,1139543212245614776),(1670,129757876101316),(1671,77380144799410672119685280),(1672,100615448576132),(1673,12282159236),(1674,9076770979996407218326),(1675,1040457421293019271),(1676,130857387728993),(1677,140752992379064),(1678,1720437186371412047),(1679,1842020078028251140),(1680,846779399948766841137961050116),(1681,33249260510085932839911446),(1682,13134644792563942072388),(1683,1544791303614152742),(1685,990910679573217349),(1687,1013430876867567764),(1688,1477242804748099601),(1689,226504764604424),(1690,9445872506202488479932),(1691,3137865),(1695,1031425481885761669),(1696,7969961830873688367239),(1697,1603340847884836900),(1698,4612122917624860639254),(1699,12617964804669589348377),(1700,9224480049372071608498),(1701,1387141674270367764),(1702,233650919079944),(1703,990910679573217413),(1704,1400676115538296870),(1705,1724929240522702916),(1708,1896066026362781764),(1710,8302034753247350751377),(1711,70126147164364328347664516),(1712,8191295734861366821014),(1713,8523368657784919343254),(1714,1067452079008948356),(1716,66498889919009148279898245),(1717,619039843558363570424115511442),(1718,2924853),(1719,9076770979996205965462),(1720,122060220833942),(1721,990895282047778849),(1722,846776247694598292),(1724,140753059504344),(1725,1873523836016951304),(1726,972894631594926228),(1727,15385134050509878386741),(1728,1544801748974714930),(1729,140753663484120),(1730,140752992379096),(1731,8302034751044568457297),(1732,9076798002144061571207),(1733,9445746397715736666272),(1734,972894631594926233),(1735,122060220833927),(1736,609139043437913678975786860679),(1737,132506722246871),(1738,8560329705975069728903),(1739,9335137996365948010660),(1740,9076770979996205637767),(1741,26297162157935633918795784),(1742,26297162157935633918926873),(1743,1153045214564942040),(1744,71335183677961894706487477),(1745,1396207697397170198),(1746,9445746396616225063007),(1747,5192923325414011229630964409458836),(1748,1261025489527685137),(1749,139102651064473),(1750,1013428677710069908),(1751,1855516035382657060),(1753,990910679572709523),(1754,9445872495206566863053),(1755,558479892791279653),(1756,1126026915805282482),(1757,8117490733720645353617),(1758,1013431976714764496),(1759,1135039063399170237),(1760,9224385468831423414426),(1761,945823066310217839281378353196),(1762,77682818994189795419660457),(1763,4058720597062372016160),(1764,30528992813381748808515604),(1765,558480992504234021),(1766,120960709206169),(1767,65592084914379326806704292),(1768,8892253978219376681096),(1771,1139529467276443844),(1774,9076622340864584368191),(1775,9076798003793396162710),(1776,70126220762173494038659208),(1777,7932955736241568268438),(1778,1153056758832758937),(1779,126035018141776923609833493),(1780,1139545961830088888),(1781,126457663250599),(1782,9335065929974743187652),(1783,8523224525002509721750),(1784,7859141737249454194841),(1785,7969880750134456926341),(1786,127557644509337),(1788,1837521980522930254),(1789,30829748465705265861550086),(1790,689131017068421252),(1791,70126147164367078200475797),(1794,1085493418707574937),(1795,131957436039345),(1797,77380587593334832286630057),(1798,8892371076208741654664),(1799,8523251547150365376678),(1800,71939646596776409689276550),(1801,886464203846024866999950450725),(1802,3320765255824324354092),(1803,1153056760108163285),(1805,13134545706773861802025),(1807,1040457421293019305),(1809,117110270763172),(1810,4612181467719021535264),(1811,1842018980395655174),(1812,15237433991081979469849),(1814,9445872513898734149806),(1815,2793783),(1816,14020088513049064284205),(1817,8560068465856640852101),(1818,421966752096624259329823143097241952206852),(1819,3800484194429417340950),(1820,107599010140683813456879657),(1821,959382182505652377),(1822,1603336999258464292),(1823,1603411766250586148),(1825,950360688592978068),(1826,8449563661043385147557),(1827,9335097462319832539309),(1828,140751918243993),(1829,4501500984032693231654),(1830,1860047126156558374),(1831,1720497661390233703),(1833,1044952223686361241),(1834,1720443784515035223),(1835,12544348973408069525524),(1836,3579091727149680435208),(1837,8892398122548000759940),(1838,131406002446470),(1840,1657456062096048208),(1841,1085494518084993177),(1843,127557845835945),(1844,72544293960510362747142292),(1846,1585320401323090000),(1847,70125962642880394784219288),(1849,1130524467044843668),(1850,990910679572062229),(1851,9445746396616225054880),(1854,4612122914324513988628),(1855,77380144848956866029813934),(1857,125357547167876),(1860,14429642806),(1862,633901773527669423098173849748),(1864,1612349146651205719),(1866,1540284404713799702),(1868,1540287703248683030),(1869,13134590742771008118852),(1870,1603343596529541197),(1871,15385147574503101579341),(1872,732948758531360015135107252228),(1873,3209981195393813356548),(1875,9445818456959444689056),(1876,1657386790648406055),(1878,37480722248671019093557297),(1879,7464233777429770628539699872514124),(1880,76171403514792973272809625),(1881,3505273228957730586668),(1882,11363577188362718978073),(1883,1022438075987951764),(1884,1585320401457225760),(1885,1139543212446908631),(1886,125908578394281),(1888,7220805244477473225539284711620652),(1889,1080983215097413656),(1890,139104395649193),(1891,123323420545420914286247968),(1892,30829305680793252013326340),(1894,1657386792662081584),(1895,28412966877248818111520788),(1897,124833028351988749761298454),(1898,549495783079452719),(1899,11363649242107862130708),(1900,309517956776577237110430744620),(1901,8560118009301034123397),(1902,1153060608667254963),(1903,1067474069577007252),(1905,3542193746401240399948),(1906,67103352950438941372235908),(1908,8560329705974398263431),(1911,8744770122914773704864),(1912,3320796782121629925382),(1913,37783101282034714451288105),(1914,11437373172956055117849),(1915,117661570228361),(1916,10920927384338698674184),(1917,9076870068535266394247),(1918,11437445230550093045801),(1919,37783101313563211451580452),(1920,10330559516384411435016),(1924,1391638675888308249),(1925,3800484172986658979881),(1926,1477237308465479748),(1927,15237433991081509568537),(1928,12618009843414642122777),(1929,116561924366485),(1930,13577366650333441073200),(1931,15385134050510213890067),(1932,12617996332616565317651),(1934,1013429226996031622),(1938,8302007711856162185352),(1939,1603336999258267693),(1940,1860043277261791294),(1941,3579096234046903074820),(1942,12138412501450671693865),(1943,1711436585126027349),(1949,32644723813298474989297689),(1951,162179173105668),(1952,7261357683376656168054850616082436),(1953,4612194981816908390492),(1955,6973432271944817483812),(1956,1612350795918647383),(1957,563010433473847383),(1958,1585329197751697495),(1959,3984951637365066612804),(1961,549501283859152983),(1962,11363649245956354228265),(1963,126457663250575),(1964,1531279404348096532),(1965,17531453733450004876681220),(1966,10330424396850718212115),(1967,1387177408666705956),(1968,1720442134777831503),(1969,15385039467769401614361),(1970,188023401308247),(1971,222657547345936),(1972,10920936392636995239961),(1973,1477224662806372377),(1974,143617668984422448746939432964),(1975,1787976886391980036),(1976,1711436585126060123),(1977,123323420671532149682978848),(1978,1711436585125765173),(1979,7707625167041774001019491640000556),(1980,1783487582295244844),(1981,1720443784716410974),(1982,309519165997544756920166375479),(1983,1657386792661942317),(1984,1477236208484065350),(1985,162181857787948),(1986,180326282944580),(1987,30829748429675369062522886),(1989,116561924366483),(1990,65289263105105319632732293),(1992,1612356293946564646),(1995,14647106637931078631428),(1996,1612345298024652847),(1997,116561924366473),(1998,126037453499358650271760469),(1999,14647097629632178044934),(2000,10330568516986596392967),(2001,15089828495700107870212),(2003,1878056575655624724),(2005,15101305038),(2006,10920688686960572833809),(2008,10330361342607443001351),(2009,103374078441400680801665031),(2011,115461750888668854173417566),(2014,27204041026120539034501124),(2015,12544240880419607060505),(2017,74357498236005667501957255),(2018,970634455073768626038872539142),(2019,1657386792527716423),(2020,224308627095628),(2025,1783487578738401321),(2026,1783494178157273166),(2027,16980353120),(2030,13208364209364596613161),(2031,1085497268072390852),(2032,4132331908230449242128),(2033,1477231810236170308),(2034,15237573608719084118071),(2036,1540278906819895303),(2037,13429734148748914294845),(2038,84122774061188),(2042,1085493419445690537),(2044,1387176309222187044),(2045,3763586205429203845164),(2047,1878099459092267090),(2048,1603338098971279396),(2049,13134644792563807584292),(2050,1040457421158785193),(2051,6494042131851214160008),(2053,9335043388883304874129),(2055,79171347030041),(2058,1013429776953229457),(2059,13577312601638340788271),(2060,10847144917140509089798),(2061,1477227411719389189),(2063,83023128215684),(2065,12618036865013211652115),(2066,8744211608381459824648),(2067,1842018978516606982),(2069,11363685274753373192237),(2075,3505273233906270879750),(2076,100615448477828),(2078,609139043437913678974176051366),(2079,1616848896913981462),(2080,1013411081497002132),(2082,490925898380771374),(2083,8560320698774942154884),(2084,4612194981814827728934),(2085,8892159402078050238597),(2088,9335097462319832473769),(2089,74357830281905344559308966),(2090,8191142590481790320782),(2091,8227711775470338473992),(2093,1062255322732092060519150829588),(2094,11474266673745844420628),(2097,5192923331761425220963724154306713),(2098,1085495068646375608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc44d8e17113d 0x3daa4cbc6a51262 0x15bc37a841f070e 0x7f40ce81030e7e) (w 0x1e647d08143027e 0x6fc13e87210e8e 0x2284260850900ca 0x24c401a889b113e)) (q (w 0x166448488870d4a 0x300e18f813c9213 0x243c0ce851702c1 0x19bc44d8c43091a) (w 0x265c452842f111a 0x30420b0c0350b7e 0x1fc4ec8bfb0db2 0x243e2bb82470bf2))) (q (q (w 0x4a4317861b102d 0x243c35e80730d76 0x1e4c42d819d0a2e 0x10bc0b085250f0a) (w 0x1234452888d00ca 0x15dc44d8c4310ee 0x16fc4cb8d190cde 0x21dc48486cd006a)) (q (w 0x122a039c869091a 0xe5454b81618052 0x205e630854e8f0b 0x242603e80f70309) (w 0x2340cc840d014d 0x12342e38e6e921f 0x3b6c13281e6932f 0x97c64549d98476)))) (q (q (q (w 0x15dc36a831913b2 0x2d2462686610cd2 0x19dc24685c70652 0x1cc4cb8517040e) (w 0xa16142824c84bf 0x9743348e0f067e 0xca45a4823b189a 0x6dc4cbc2070b8e)) (q (w 0x123412f835305ba 0x235c5e9425f80e6 0x19a418c836f0a4a 0x171c1948b49189a) (w 0x248c1038677091a 0x227c039825f0eca 0x180c4b5425f910e 0x1f7422488e31246))) (q (q (w 0x149450f854f0736 0x322c719800a93b3 0x67c42d81290246 0x3fc334831913b2) (w 0x22945a48c4d085e 0x19dc24685c71d8a 0x97c44649d9840e 0x2fee374844a84bf)) (q (w 0x1122608c42b0c55 0x251c3924c5f8766 0x19bc2e38c42928f 0x97c5fd888f18c3) (w 0x2a5a039c073006a 0x2b9a12fc57703ae 0xdbc30184491206 0x2f4c32688d70dba))))) (q (q (q (q (w 0x248c47186770a4a 0x322c0e78de0911f 0x4a4091800b061a 0x115474e822a95cf) (w 0xb5a5e9c495106a 0x115c7644bfb856e 0x23ac372896a98d7 0x36ec2fe46e59e22)) (q (w 0xa8c1268c8d02d2 0x39453245fd8552 0x31d63378c4294cb 0x318601a8c611135) (w 0x15dc640d03d1631 0x19bc11e82a30bfa 0x82411e82af0b8e 0x6dc4848a650016))) (q (q (w 0x171c16b82d906a6 0xdcc63545fd8a2e 0x238c71488eb092a 0x1d942fe4c6b8212) (w 0x227c42d852518d6 0x13c15a82190b32 0x42409e819d027e 0x14c02d80611136)) (q (w 0x17f60848035027e 0x149478889ed12d5 0xc0c0f4889f0b8e 0x1c7c47688e31246) (w 0xad40848c610bfa 0x248c37245fd80e6 0x1b96292810911c6 0x221a4f6c81b1cc1)))) (q (q (q (w 0x2bec44d45fd8bfa 0x2c6476b88a098c3 0xc0c57e81e90736 0x1c944d288ed161a) (w 0x42459c87210e3e 0x21dc44f88a5056a 0xbdc19a8b3118c2 0x221c2fe803500e6)) (q (w 0x171c19a407390d2 0x2a4628b8a908bfb 0x20ba630c40b07a5 0xe3c1e9482f8a2e) (w 0x198c4c483d2992b 0x329e10685f29937 0x1714654c207111d 0x33661be8eb6998f))) (q (q (w 0xf1c1e283811f79 0x20d420088129a0f 0x2282409c49912d6 0xe8c46e4d2997a6) (w 0x6fc0fe4d2d80a6 0x12242158b869a73 0x20d422684550456 0x1bd47e24b87892a)) (q (w 0x34f63c7838c9a77 0x235a028c10700a1 0x204c4b5849504fe 0x6fc0dc8e349027) (w 0x31ac01e8f109aab 0x149408488e311d6 0x383c0108ae698d7 0x4a44f486691d6e)))))) (q (q (q (q (q (w 0x2d2419482071a26 0x171c63a848d1122 0x355c654888c9aaf 0x231a654c0c90b8e) (w 0x160c2e981b7132e 0x3adc454837d0afe 0x313433085710aee 0x31d433788911692)) (q (w 0xca44ec49978b8e 0x32a43f88997111a 0x1cc0648035091a 0xe6400281d8932f) (w 0x17ac4428eb70816 0x221615290530be2 0xd444d8517132d 0x13046c28830932f))) (q (q (w 0x32444f89d98dd2 0xdf48124c7580e6 0x15c475b86cf0736 0x185c53587810892) (w 0x17cc4548ca7048e 0x315c36680650a2e 0x2cc437385c3066a 0x32401a848d18ea)) (q (w 0x1e064cb80730cde 0x145c5c38aff17a5 0x32443b88a51142 0x248c4b5840101a2) (w 0x346447185250932 0x238c292896b0c06 0x16fc45044019246 0x3adc0fe81bf0df2)))) (q (q (q (w 0x32143f4837d0e9e 0x145c217873f0a9e 0x166443b88a50dea 0x149406580d10192) (w 0x100409a8137020e 0x1cfc69c838c8df3 0xf742fa86f50f1e 0x2bf45958f4d0746)) (q (w 0x1f743cb874500ca 0x166401a88a510ee 0x1cc37c80cb01a2 0x2a4237cc781132e) (w 0x248c44787bf041a 0x214c61e47bf8a4a 0x2984408869904de 0x126437a8c550be6))) (q (q (w 0x1a941dd8d2d0842 0x188429280cb01a2 0x153c75c814109ce 0xeee29285990a9a) (w 0x1c6e653871b1941 0x1c6c42f481190b2 0x1c6c79f8d388e37 0x4dc2cc8cb91022)) (q (w 0x139c20f80ff020e 0x2ab42a6854f0776 0x1efc38f87450fba 0x1b9c2e183350d9a) (w 0x149437c86211662 0x32c068848d0f02 0xd444d899700e6 0xe7458c8d288777))))) (q (q (q (q (w 0x14940848f110736 0x27a466c83c08d9b 0xc0c76480310746 0x80c36687c90ef6) (w 0x4ec42d900b04de 0x3d342a784e7033a 0x424064848d085e 0x1f7465c87f10f2e)) (q (w 0x14942cc821918d6 0xad406580d1114a 0x11947e982288277 0x1f24486877b06e2) (w 0x2aec1d18b871586 0x1d143cb806515fa 0x229420088770a2e 0x149406580d10192))) (q (q (w 0x204a09dc13b0212 0x31d21e0c8e31246 0x4ee1dd80730276 0x382c01d82031109) (w 0x17cc30b85c30cde 0x2cc419a86e70a2e 0xbdc03980c90276 0xd444d403b8776)) (q (w 0x276201dc03b00e7 0x221a09dc4c112f6 0xad46aa403b8076 0x9c01080a08777) (w 0x1252366c3990803 0xec43446f988aa 0x17d438c80da8e37 0x18c42ef8f7881b7)))) (q (q (q (w 0x8ac7e9842b0c66 0x1c6622b8f188bbf 0x12523c0c1a72015 0x43e06d810f08ae) (w 0x1efe1b981eb1499 0x2823f3c0210fcd 0x43461248118112 0x216621e83d29027)) (q (w 0x14242b78e770f52 0x22160d986eb0986 0x9f43e780c91325 0x264e1cc8dec9153) (w 0x15bc8318db50cc6 0x1ba4078814f0b7e 0x4ec57d8c430a12 0x53e262897b0cde))) (q (q (w 0x120a4cbc3531ea9 0x352a4ecc50108ba 0x2b6a548c13d1566 0x2b6e2f58aad8b7a) (w 0x3e02249c6510925 0x27c40cc4aff8852 0x243e045890f0322 0x120a4f8c4550795)) (q (w 0x2e1e3678d4f188e 0xc6c0f480ff1c6d 0x251c0a14c258632 0x7ec4198f54928f) (w 0x20fc3694833856a 0xc845c782b31dba 0x2ea43fe8926907f 0x2e3e23e858e8ffb))))))) (q (q (q (q (q (q (w 0x196432e867d170d 0x2a6654c83c48cfb 0x11f464a869d1999 0x17ac68c8d0d0c2a) (w 0x19446a8447d92f6 0x16da5c3ca690606 0x19545c34c3d9b46 0xdf453d4bb5976a)) (q (w 0x198c2e9848918ab 0x194c71f8cc48913 0x14244548f550cc6 0x1b4a454c1bf11b2) (w 0x22a41a98d350912 0x2364284827d0192 0x22a633184828913 0x2462244c9a50911))) (q (q (w 0x7c45d44c5782ee 0x7041c3858298d7 0x24642f883d298eb 0x353c4c94ca18f52) (w 0x4245da49938a12 0x28525dac1f10742 0x13144394a1588aa 0x2b2e5658b38994f)) (q (w 0x3682654ce150601 0x342c4c285b50cc2 0x26162e485eb199a 0x221c24487ff18d5) (w 0x2232662cafb12be 0x33664348ca7994e 0x25ec451879d1989 0x21a2662ccd90982)))) (q (q (q (w 0x1a1c66285d1029e 0x130457d85090cfa 0x264e3318992998b 0x311c66cc6631bd9) (w 0x3ec623cd350da6 0x221419a4d0b85d2 0x1592694cafb05ee 0x113421b837d20ae)) (q (w 0x14245db8ca11996 0x10dc45f4ca18982 0x332e2848d0a917f 0x37b428e844d1189) (w 0xf0c20f837d0aca 0x1c944718b0d1552 0x328406481430e3e 0x22144368bc500ca))) (q (q (w 0x19f434388990742 0x21fc2608afb0a12 0x20b46da89929133 0x19646214d2d8a12) (w 0x14246d38bb69a73 0x2f1c4ec4bb78982 0x161c66c49d98d3a 0x161e2848d350da6)) (q (w 0x2f1e64a8c9b1bd9 0x142436985871a71 0x1c2c41945878982 0xabc1204833900e) (w 0x33661168b189937 0x350a69acb2f110d 0x3247394d398ba6 0x221a6a1c27d0d9e))))) (q (q (q (q (w 0x1c6406d4d5186d2 0x3d4c32680569aab 0x22a645486d280af 0x2a26abc1f10859) (w 0xe1c5954d5b948a 0x39a44634d6780ba 0x16468f4d778a2e 0x368e38c8fa29b43)) (q (w 0x205e49188e3102d 0x184e36e827f0c25 0x1c6456187330341 0x113469583c29b4f) (w 0x243a695c8c50742 0x2bc4443490f854e 0x2f4e1ce8bd29b63 0xe326dac10b1f2d))) (q (q (w 0x36ee1e283bf0026 0x12461cd84911879 0x30f606880cb0dfd 0x123e328848f0b41) (w 0x374e1f383e30b1d 0x2ed44514dd5888a 0x228c5da88689bb3 0x37861d08adc9bb7)) (q (w 0x1ada6f6c1290641 0x324c7a046b780b6 0xbf42d34c938742 0x3eb217ec9bf15e6) (w 0x2f4c24c4df7853a 0x1b545e782f297a7 0x37b61088dec979f 0x8f2700c58d05e5)))) (q (q (q (w 0x15c4524e03850e 0x20ce4198c6a9c13 0x228c45088870cb2 0x24fe26287c3127e) (w 0x38262928e091145 0x24fc705c6e7125e 0x267249fce0b194e 0x228c45088330cc6)) (q (w 0x174437384c510ee 0x329a419c887127e 0x24fc2e888330dce 0x20cc6ed88769067) (w 0x236469c8d42927f 0x126447487c106fa 0x17cc1bc883f01fe 0x14943fe81e90a2e))) (q (q (w 0x15cc0df867300ca 0xe84450888d10d2 0x22942928056907f 0x21dc7058833107e) (w 0x221c451889f127e 0x238c4df8c929067 0x23a60318d7a907f 0x1bac4428cc510d9)) (q (w 0x2bec33e8686910b 0x1744374893f8982 0x22164198509110a 0x1f040a18b591a55) (w 0x122406487210f32 0x142426088991942 0x20cc43b80650dd6 0x142449f4489910a)))))) (q (q (q (q (q (w 0x20cc24485d11c16 0x369469544899146 0xf4c4718b0d087a 0x50c45f871f0e4a) (w 0x1945e28ca10192 0x174469487a910ca 0x130457d867d1886 0x122444488750dd2)) (q (w 0x382c59788330a12 0x25e436584848913 0x1314198836d0cba 0x3b441747a981e6) (w 0x20be597871b098a 0x19ac5c18d7d182d 0x3cc26282f51aea 0x19ac6788df09067))) (q (q (w 0xd9c36589390916 0xd9e26280f31066 0x19ac46383ed179d 0x1a0c610848b0cc6) (w 0x145c07c8af106d2 0xd9c3d446cb8e36 0x369c2a743678662 0x1f043ef8d670efe)) (q (w 0x35dc1a987cf0f32 0x149415a81a504ce 0x99e0768133085e 0x1f9c07f8cd515c1) (w 0xcac66b800b1be6 0x11341be8267111a 0x27fc24586630cd6 0x228428b80ed133a)))) (q (q (q (w 0x221c2628525114a 0x21dc244866f06ce 0x122441784890d96 0x170c3e1871a84cf) (w 0xd9e33786e7165e 0x12241b38267113d 0x332c0a7871a84cf 0x1ba42608afb0276)) (q (w 0x1d8209dc2670912 0x19544d7414f8706 0x99e0df83831b92 0x1b8a1b3c0fb1729) (w 0xc5c549836f0a3a 0x1b2e07f813e8913 0x11c23b0c6151775 0x138c75747a993f6))) (q (q (w 0x11f6373847c8fcf 0x1ac2417c0d50279 0x7ac7b648338c46 0x2b0c7ea80da90cb) (w 0x14dc6b0856681b7 0xf7e1ef85e490eb 0xfee64183fb0925 0x18542508b3d0765)) (q (w 0x124e2d985b7063a 0x32c0688865184d 0x7d46604885856a 0x2bc44e488986e6) (w 0x16c402582129133 0x26dc82d48bf8b66 0xe144b348c78e4e 0x13f46cf4939837a))))) (q (q (q (q (w 0xdee148837a927f 0x21724bcc04b0641 0x9c4114485d80c2 0x26be0df8065124e) (w 0x314a4fdc8d918a5 0x98c35e4ae18706 0x199c25442638b22 0x10e25acc593191e)) (q (w 0x14bc49f44398a66 0x26b629a89ac927f 0x1b8a5c1c65917c1 0x11d2371c5270c16) (w 0x1ca406981430026 0x2eee3ef89570fd2 0x4bc5e2c1270015 0x504007813c979f))) (q (q (w 0x164c010823c801f 0x16fc2d84be183ae 0x213a60bc66f0aee 0x18142d6884d0436) (w 0x86e2ea85731ef6 0x2b1216ac35705a9 0x355408745c58b8a 0x77c5c58a96821f)) (q (w 0x309e27583ca958b 0x11c4019801315d5 0x4e09e814308ea 0x17a2019c0f91a5d) (w 0x164a2f4c75b101a 0xa443124c538b7e 0x1e2e123820d0f16 0x21ca647c4c716d5)))) (q (q (q (w 0x2a649c4c70dda 0x29443154ca199c2 0x286e0108a1a994f 0x187e1e683e30c3d) (w 0x21ea321c6010c85 0x19447ac4cc18006 0x1bb46c14cc584ce 0x164c6b2858e9997)) (q (w 0x30ec6354cd58b92 0x16fc6404d299dfa 0x34ae2f588229903 0x3f8a697c50b0905) (w 0xc542964d3987ba 0x122c27386b4862b 0xefa2bec37d0afa 0xe6235acc83073e))) (q (q (w 0x17dc2ca4c839afa 0x350e0678f9e8b2b 0x6626aac45308e1 0x147460c4d61882e) (w 0x359620583b49833 0x18144838cbb15e5 0x53c1684af39246 0x30fc14f4cbb89e2)) (q (w 0x32ee2178cba987f 0x31e21acc3590a91 0x3546624c7986e2 0x35d60cf8970998b) (w 0x234e1bf85db11a5 0xb3a10fc4eb043d 0x7144d288d9151e 0x1d945bf876a951f)))))))) (q (q (q (q (q (q (q (w 0x35de3778d7896ff 0x122a378c6f11a8d 0x19bc6404d7b8a16 0x35f61f285689903) (w 0x369642087f515c1 0x2f1e5e381771ced 0x34b42b78177188d 0x1872623c5091062)) (q (w 0x13ec2b44da7879a 0xce285803289f7 0x311a2b5c56b0765 0x4b456b4c47896a) (w 0x12f408d89bc9bb7 0x26f61db857e897b 0x262a469c4f511a5 0x18414f4df399d2))) (q (q (w 0x33406986fc9c17 0x16c4146861c9c1f 0x12dc2434e198b6e 0x38862788f429c3b) (w 0x1ddc3bd88030771 0x38ae0328f008773 0x3fe2719c4b50905 0x38d60a483570386)) (q (w 0x113c59c809b1eb1 0x38fe26388728137 0x53e217814f195d 0x3d642c282d318c9) (w 0xe0c4ab88d911ea 0x34be2608d2e995f 0x36226bdc4c31af5 0x193424b4d898a5e)))) (q (q (q (w 0x11bc51f8f0c892f 0x11547f24e41889e 0x1934325886a9ca3 0x32c37a486b8d5e) (w 0x113c37888e08deb 0x193c32a8a9e8de3 0x301216dcac105b6 0x20c254fc0cb037e)) (q (w 0x1a1a418c4c1176e 0x197433183ed199e 0x2466242848b1232 0x2b064ab88d91955) (w 0x30162628c831c75 0x20fa641c5cf1935 0x8a241fc05b00a6 0x13cc2a842298e96))) (q (q (w 0x1d82655c4291937 0x99473f4ccf875a 0x121a71dc24704b6 0x7c4533458b8b16) (w 0x2b2e15a8aca94cf 0x27a0b0c02d02c1 0x163a208c0a90822 0x39862e48e5f8bda)) (q (w 0x2e1a732c5391bbd 0x582734c1f10742 0x2e9e078801f174e 0x287e2918421143d) (w 0x14c0fb8b970281 0x39ae22d8e1c972f 0x116c01680291c39 0x135c2098c949c3b))))) (q (q (q (q (w 0x19d422d89df095e 0x16c420c84a889af 0x10642554e718cea 0x11c1504e73882a) (w 0x1943a58926808f 0x19d41d68b208e97 0x39e62b98dc89643 0x2192687c5071a1d)) (q (w 0xd0c0c24e7b86aa 0xf5c1c6434382fa 0x1bb42e4868e87af 0x39e60df8e789cff) (w 0x1592740c52f1bbd 0x314a742c4370dda 0x12fc1b64c538aee 0x3a2e28184849d0f))) (q (q (w 0x2dfe15a8b7f1ea9 0x35ea50ac4571429 0x39c2424d7b81da 0x93c16e4e8f88be) (w 0x157c7c64e9384a2 0x20e274bcd4f090e 0x33cc0af84850042 0x3a960d9850b1af6)) (q (w 0x162c6f84eab81da 0x564679800b017e 0x122a75bc4850abe 0x37c46798cf10abe) (w 0x19ac22f800b1616 0x390c74b455f9d6e 0x12ba2afc55f174e 0xc7c35f4ba7822a)))) (q (q (q (w 0x2ddc24c4cf18a9e 0x2dde08488e31e1e 0x2ada74bc50b1355 0x21043fa857f0ca2) (w 0x3ade34987a78f4e 0x2f6275cc0dd2081 0x2d043124bd98882 0x2a3c5c4a10f16)) (q (w 0x3b2e0958ebf824a 0x20045254ed193be 0x4b419a4a4b8ef6 0x27ac6234ee18236) (w 0x1ba44d649eb8dd2 0x169c0f48af2988f 0x19e4096871c95e7 0x3b9e20b8f568e3b))) (q (q (w 0x26fc3fa89bd126d 0x26f62b9883b1082 0x16442c983ed1435 0x16c1e34a1b83ae) (w 0x2bf459985a69dd7 0x3c061d88d409ddb 0x2192062c0c5069d 0xdcc6164f038576)) (q (w 0x292c4274f0586e2 0x27c2525c6df10aa 0x21aa4f8c8c51b46 0x20ac467486b9b4a) (w 0x368e14d86329057 0x20aa6d2c39d1e21 0x15aa783c5250212 0x15dc60b85b30096)))))) (q (q (q (q (q (w 0x2a322b5c66f0b7e 0x3c3e2d885b30096 0x2e425684dd0cd9 0x2fc33640b9816a) (w 0x121424384db09ae 0x15dc33a845b0172 0x135e33a8cce8173 0x325426dc5ed1fbd)) (q (w 0x300e60185508ceb 0x333e09686790965 0x3c6602d80531585 0x3c6e1d2839f1de1) (w 0x19c425f811b1bbd 0x12dc22d84a89bbf 0x102c28d8f1f8ce2 0x16821f2c3e507a2))) (q (q (w 0x113432884a90736 0x135e2de84d68a37 0x2042309c6130dc1 0x69c6ed406780ce) (w 0x149c21085489bb7 0x15dc2e08ee89e43 0x358e1d88d629e47 0x19e416381270639)) (q (w 0x23147b7822a9e63 0x2ef2799c5250c1e 0x14745084bbd81e2 0x3cd625784ad0736) (w 0x24524fdc9fb1039 0x407c6b8491581ee 0x363c48a4f379b1e 0x3cf61c78bf49e73)))) (q (q (q (w 0x116c79fc12b1ac5 0x34262818d089e83 0x245a6d4c19f1b51 0x116c25b8d4f1e6e) (w 0x236447a8c649e6f 0x3d0e148861c98cb 0x27ee30289fb0c59 0x3d162bb85c120a1)) (q (w 0x3d4601383ef072d 0x255c1c185d514a9 0x2f40be4a5591b2 0x2f62318b25095e) (w 0xfea37ac0d10de9 0x149440b43fb87f2 0xcfc12e8284902f 0xf34205864284bb))) (q (q (w 0x1e8c1528ca317ca 0x173c1a68d030cd2 0x3cca142c66f065e 0x12641c3845518b6) (w 0x20046068583118a 0x213442788d91406 0x3d2c1d085730a4a 0x3ccc1c38c508b07)) (q (w 0x1264606803908aa 0x160c5d488c51d22 0x213446c85250742 0x213c4008a0b1406) (w 0x19446e440398ae6 0xbbc18787008b07 0xa441904643857e 0x1c0633b820d1696))))) (q (q (q (q (w 0x242bb8e5d0fdd 0xc2c1774b2588c6 0x411a185c2bf067e 0x15dc2708b9f05ce) (w 0x118c22f8663000e 0x2c942d940c18182 0x19dc05d80c10616 0x49c1d940bb8aee)) (q (w 0x16cc19084150183 0x19b41a580090fde 0x19dc2bb82bf0176 0xc2e17581c6824f) (w 0x190c07380b5173e 0xd3c1a2834b024e 0x15dc33b80bb0cda 0x38c17940bb857e))) (q (q (w 0x9340ed859104d2 0x2ec15f8577041a 0x16442f78f42824f 0xc8418e824d05d6) (w 0x2ec15f80b50e02 0x49c2d987ef082a 0xbca05ac6770aee 0x9a60ed859104d2)) (q (w 0x9a412680c10e01 0x1fbc2d98415016a 0x19dc00480bb024e 0x2e5205ac2bf0aee) (w 0x9a205dc1df038e 0xafc2bb81db038e 0x1fbc1938b3c8183 0xafc2bb86770422)))) (q (q (q (w 0x2ea093c0b50016 0xafc2bb8127064e 0x325472f83d28177 0xc841a5866d08ba) (w 0xafc2d783b30092 0x15dc5358cfd049a 0x49e30a86770176 0x84419fc1df0015)) (q (w 0x138654b800a8697 0x16dc1a5c2110696 0x2ec2bb80b5024e 0x77c27041278cee) (w 0xd2c2d944e18016 0x19dc05d80b50aee 0x1243808b408697 0x15dc27082110fde))) (q (q (w 0xd2c05d80b5057e 0x138205dc34b024e 0x3f0a093c577016a 0x17fa1a5c6770762) (w 0x16441e983610c2a 0xac551839305e6 0x164a2d7c5770016 0x9344fa85af067e)) (q (w 0x16dc2d8820d0182 0x49c05a82bf0cee 0xcfe2bb80bb0696 0x83482986c30bfd) (w 0x27d4230824d0cda 0x71c1c982f307a6 0x2c0ef85930b22 0x2d415f86770182))))))) (q (q (q (q (q (q (w 0xeb42bb834b024e 0x29d205ac0bb067e 0xe4c2ca40bb88c2 0xba060c1df07a6) (w 0xf4430e402f81ea 0x19dc6f641278d46 0x2c08e8b90867f 0x2d62df80b4823b)) (q (w 0x165643c803510f5 0x16be42b8bc1044d 0x3432321cc950b1d 0x2d02361c3f307de) (w 0xb144d1470193fa 0x268e19b904490af 0x17ac7ef89d31a55 0x27f63768d8493a7))) (q (q (w 0x29d618090190605 0x258254bcc2f1fa9 0x65a13fc8cf04fe 0x170412f4b2582d2) (w 0x17063388e8684bf 0x377a38ec5350e39 0x1ba45db45398a72 0x161e3748586967b)) (q (w 0x1d82562c0fb1589 0x11846c447618b7a 0x20c637488309697 0x27625cac463174d) (w 0x19642e245018a02 0x27661d68e708b8b 0x2d7a1f2c40d07c9 0x69c56b4b5f8c1e)))) (q (q (q (w 0x19ee33d867c95af 0x187a33ec5771901 0x3cc602461f87da 0x287e1ce8a1e973f) (w 0x13e2560c3831581 0x35c49c44f987b2 0x124e33b84929273 0x20fa33bc105172d)) (q (w 0xffc70a483f80ca 0xd0c1308184972f 0x3b7c1a14261804a 0x7546af4a1d943a) (w 0x184a5d3c577200a 0x3f2440c83cb0a52 0x1a5426686b2976f 0xf2c78c8bf897cb))) (q (q (w 0x3d72602c527195a 0x16c02986ff204e 0x93c2c04bf997f2 0x138c42087f50c66) (w 0x88a127c6511086 0x2ed445a4223988a 0x3ec7358c53115a 0x1d823fac1df072a)) (q (w 0x15dc73083d3075e 0x3946d94c2f8cde 0x31462e48d92988b 0x351c77a8b970929) (w 0x2e5e08488ed11c6 0x273a12bc32f04ad 0x15ba62dc5351afa 0x2d965b28439202a))))) (q (q (q (q (w 0x18aa640c5350acd 0x3fd412645e98bd2 0x357e0978de29a57 0x34ae33482c51a55) (w 0xf0a19bc337123d 0x6521ebc3c507ae 0xcc43454195834a 0x13ea48fc8870663)) (q (w 0x252474c44fb8a62 0x142c79b4949889e 0x316c63089ce9afb 0x2a0e0238a82939f) (w 0x316e0f886051495 0x113c74c890b1c55 0x113c5248de09217 0x1ef43298af89493))) (q (q (w 0x3540df8cc504ce 0x255c46c8b2895f3 0x100604684009653 0x259a662c3b31c31) (w 0x5ac6e048939126 0x19742df82a09b13 0x81c2494db38cce 0x1ca43f488168927)) (q (w 0x1446148178e3e 0x15dc70c82a1079a 0x377e6da8fd29b83 0x1c1a6f6c3b30541) (w 0x6f437f4e5d885e 0x39c6193868c9cbf 0x16447a881d10685 0x28762bb8a1d1a1a)))) (q (q (q (w 0x417448284911d9d 0x11442298ef0920b 0x275a743c47508e2 0x1bbc72449d7857e) (w 0x3d641f08aea9c93 0x2ffa767c38308ea 0x1943914bffa04e 0x4f46d081428e47)) (q (w 0xf2c5eb8c9a9b43 0x2f5e7b985230a3e 0x9ae13583f30c01 0x168a1f9c52504fd) (w 0x319a300c60903da 0xe442454609873a 0x2c646388c5298cf 0x89c60e81e9036e))) (q (q (w 0x28860328a0b1442 0x2442156c2ad18f5 0x6a45b149119a1e 0x21042268d5896c7) (w 0x139c0bd86af0186 0x3d441c985d31b7e 0x314c2c88a1d06fa 0x6a476881d7038e)) (q (w 0x173473386710d4a 0x306a061c5770976 0x39a43298655207e 0x3bdc52282a0943b) (w 0x31ee3778d8498e3 0x326e3378e631d61 0xf2a510ca21103d 0xe745084d0f97f2)))))) (q (q (q (q (q (w 0x17947974a118842 0x1aca6acc80d0796 0x1c324d1ca711346 0x3d9c39e470d80fe) (w 0x1e541fc83aa94e3 0x4dc81383c3078e 0xfe60748bb88757 0x13cc2a483db0d5d)) (q (w 0x10a41bf8f6a87b7 0x2ee66038c048f2b 0x3854734c5dd1b45 0x2c7a758c42f0c16) (w 0x94c61f4edf820a 0x2c5261fc62b0c62 0xd4258ac11b1ac2 0x1d3c11143518d42))) (q (q (w 0x2b92111c1eb0ef6 0x16f467e4ae587ba 0xdc419e45bd8aee 0xbd219ec69b0576) (w 0x5b26b0cb851bfe 0x347470a416d8a06 0x1c4c3d04d1d91ae 0x1842198d31012e)) (q (w 0x19d633a83d2812f 0x2bd26ffcd630015 0x141c6334b5d96ba 0x358e08f8d628a0f) (w 0x37c2781c2bd1e05 0x233a192c2bf064a 0x167c78840398072 0x17e02f8c408b3f)))) (q (q (q (w 0x39f26f8c4f108e1 0x13c445e4e7d81aa 0xce402f48bd81aa 0x2dfc11282530f7e) (w 0x7ec785801706b6 0x1b6202fc1f1037e 0x276c71842538c6e 0x14c46c4435b85aa)) (q (w 0x7d413982808c6f 0x9ce1b982790c22 0x139c3568c550915 0xa0615c8f1684f3) (w 0x1c2236cc4f31689 0x248c72a47098e2e 0x16441c785fe968b 0x31562df857718a6))) (q (q (w 0x2d046e04d8983c2 0x16fc2bb866f117e 0x22fa78bcd850dda 0x3cce1238f2f8c3a) (w 0x28847664f538bfe 0x3d5e16580ba9443 0x3d142e289d31999 0x274e4e989848b8b)) (q (w 0x33fa787cf0f0c8d 0x15847874cff805a 0x16440ef86bc8ac3 0xf3450c85ff072e) (w 0x16c4123820f0766 0x3d762bb88bf0b66 0xa4c7b3c0490331 0x10545a08f431e3a))))) (q (q (q (q (w 0x3dbe2df8ba69edb 0x2d1672b8b450f65 0x2caa72bca3f08e9 0x340c301842f1012) (w 0x124a404c5bf0aee 0x16fc53583291a56 0xfc468644938aee 0x15dc3c28a33072a)) (q (w 0x1d2400587858b7e 0x346a3a4c5770cde 0x31345a44a338dde 0x17fe2ff86bc989b) (w 0x2c02695c40f0889 0x209c40e870b12ae 0x387c3c58c4c9603 0x15dc19482071d7a))) (q (q (w 0xc3c739478b8b7e 0x3b1456d87cc9c3f 0xb1456a4adb816a 0x2b5635e824d0bda) (w 0x7742c78abd0d89 0x35455c8ad50bde 0x361419588690992 0x2d4443866f1a36)) (q (w 0x1a4c44d85bf14d6 0x2af62bb8adb114e 0x2a8c16384631b71 0xb1e2df85770696) (w 0x22742278d531ca9 0x9241e786a3058e 0x1af41be802d072e 0x2af431a858f0b22)))) (q (q (q (w 0x340c30a86030a7e 0x13c405a85770b7e 0x2af644d8adb114e 0x932249c4931d79) (w 0x6140bf807f069e 0x12064848cd50902 0x12041a98a291559 0x32e4281885b182a)) (q (w 0x213442988f50fca 0x12dc44e8e550a4a 0x19d422e86030cde 0x1a4c2df8d030c2a) (w 0x12062bb847d114e 0x216c60a8d5b0015 0x1f9465c8503188a 0x28a672a852510a6))) (q (q (w 0x22741a580b91545 0x164413183951452 0x361431a86390b1e 0x19d443488a70902) (w 0x19bc55e8df508fa 0x94c30a8a6b0c06 0x15dc6818493016a 0x12ba131c88d0b7e)) (q (w 0x138c404447d861e 0x120642788511416 0x1e2c43b80651caa 0x16fc2bb8d030c06) (w 0x4cc38d88a7114a 0xd43774639816a 0xcac6fa889b1a36 0x14fc2df863910d2))))))))) (q (q (q (q (q (q (q (q (w 0x202625f896c8c73 0x16fc2bb8da71a05 0xbec3268ab89453 0x230c278837d03ba) (w 0x10bc44d88a71432 0x137c14141dd914a 0x6745fb41dd83ba 0x1ca43a781430b5e)) (q (w 0x16dc20d882703d2 0xa0c5a0861d0c56 0x1af42ff82b10ba6 0x19bc5148d2b03ba) (w 0x15dc68186030a7e 0x221c217889b01aa 0x21dc03288a5016a 0x227440488690f16))) (q (q (w 0x2bf20eec5bf0c72 0xe6c158c62b0f36 0x186c35e8e190ba6 0x10bc43b81dd048e) (w 0x180c05a866f0f16 0x21a445285771a06 0x16fc31c889d1012 0xe6c21782b083bb)) (q (w 0x186c35e8e190ba6 0x22943018577048e 0x98c0ee42b190ee 0xac430e41dd911a) (w 0x12dc22d8ebd13b2 0x2274404886903ba 0x223405a866f0c72 0x98c2df85771a06)))) (q (q (q (w 0xf340028cc483bb 0x314c50c826503c2 0x16fc2bb866f1a1a 0xac625d889e84c7) (w 0x6740da8ba518e5 0x221c44d80d50686 0xa4012886900ca 0x22942bb8a1907e2)) (q (w 0x6dc13281e11c3a 0x16fc4048d0d18a6 0x36143778877016a 0x12ec49f42658562) (w 0x17dc1e9889f0dd2 0x99613283ad1a1a 0x38641588e1f16d1 0x19bc13285b70b62))) (q (q (w 0x1bba132c5bf0aee 0xf4a05dc0bb1d02 0x24bc35143938726 0xfb433686bd0492) (w 0xe4c005839708c6 0x2da418380bb192a 0x99405a834b1b0a 0x16c41d685b3025a)) (q (w 0xac42bb85bf0cde 0x91c5a08b828177 0x15dc2c886bd058e 0xf4a163c0b50b7e) (w 0xb1c1f684df9cca 0x4b405d82b11ce6 0x22340ee866f04ca 0x119c00388c28177))))) (q (q (q (q (w 0xf44132c7490cda 0x18740938d17060e 0x91c1248b410cfa 0x15dc33786e90bfe) (w 0x361405a85bf16d2 0x22b438d86ee858f 0xb1e1f682c68c73 0x345c1e687491185)) (q (w 0x9245a0861d024e 0x164435e802d048e 0x15dc31c86e9058e 0x2d42df896d1b0a) (w 0x18e605a8262858f 0x1d2638d86e91159 0x17fc12486a304c9 0xc1c1d983cd07a2))) (q (q (w 0xb1c2d985b10422 0x36145b487490c72 0x16fc2bb866f12da 0x158c0cc4265816a) (w 0xc1c18983111a36 0x119c351866d058f 0xe5c2ff80070492 0xf341e884170826)) (q (w 0x2d42608f1d04c6 0x16fc2d982110b62 0x36e2188c5770cde 0xf4423c85ff15a6) (w 0x19bc0ec8263079a 0xc1c26485bf0aee 0x166418886ef0f6a 0x16c405a82650af6)))) (q (q (q (w 0x19bc2df85b30422 0x105478e41d98aee 0x119c1638db8860f 0x230c1248007024e) (w 0xf4420c841b0bfe 0x16dc70c820d079a 0x2d42df85770cde 0xfb42ff41278982)) (q (w 0x49c5a082470d7a 0x2d42df857704c6 0x17fc1f68262824f 0x227a106c2470d7a) (w 0x2ec13281d9024e 0x28ca093c88d03ba 0x994093832b098e 0x49e44681dd0176))) (q (q (w 0x37d444d80351159 0x1c6c44e41d9898e 0x99409381d904c7 0x77405a85bf0176) (w 0x2e3c56d40bb911a 0x1b9c2f5897b130a 0x227a093c5bf0aee 0x105c3b041d98982)) (q (w 0x154c27f8b2507a6 0x6a41a142658aba 0x93444f8c8b04ca 0x39842f780250052) (w 0x19bc6868c5319aa 0x15dc2df8a6b016a 0x33fc3624025824e 0x2d41a142658b22)))))) (q (q (q (q (q (w 0x3c4c7a881270352 0x1bb413285ef0bda 0x49e2bb85bf016a 0xb1e35084d91b71) (w 0x119c52e834502f5 0x314093855d058e 0x3c4c1cb82c5000e 0x9942f785ed049a)) (q (w 0x19bc25d86ed1ea2 0x15dc2df8a6b016a 0x960ec8025113e 0x9405acccb113d) (w 0x960ee888d0176 0x223401284930f15 0x20542508c4c804b 0x19bc18c83170cd2))) (q (q (w 0x171c73382070652 0x10641038a788177 0x2ec1488b411e86 0x98c37741278652) (w 0x11fc12d853c83bb 0x1bbc0ee822f05da 0xdc44e41dd8992 0x2c00e817e806f)) (q (w 0x4a4091818b15ce 0x97419486691bde 0x399c2ad85630176 0x9740ee85c709aa) (w 0xf3473384d50652 0x205433486611e86 0x9405d82911682 0x40e2093c1270b8e)))) (q (q (q (w 0x49c76d8241007e 0x20543348def040e 0x171c05d82911682 0x19a46f781190652) (w 0xca41488b41102a 0x5ea08cc0bb0b8e 0x2b9c67a801d0036 0x974091818b030e)) (q (w 0x19bc2e383290176 0x2ec76d90388177 0x1242e382070652 0x4644d986251206) (w 0x2ee2e38329040e 0x4664848a650015 0x34454787991655 0x2232093c05b070e))) (q (q (w 0x113c0a240bb8176 0x4d456c417b89e2 0x61e278869311f6 0xe6c28e844d0951) (w 0x13c40a78cbb028a 0x62e07c848a829f 0x2a6c60780c904f1 0x2bf20eec1bf11b2)) (q (w 0x1e644938943007a 0x81e0df80650e8e 0x2aec292863d1315 0x10fc2878c80845f) (w 0x199c023425b836a 0xeb42998b210956 0x9964808cbc84bb 0x2892162cf3f0015))))) (q (q (q (q (w 0x260c72a431186fa 0xc66079855e8627 0x21a21a1ceab10d1 0x22341a183458656) (w 0xbbc0db8f468687 0x221c15f889b1476 0x3bc06f811c882f 0x37e16682bf082e)) (q (w 0x3be2ea826510ed 0x21dc53e8b0710b5 0x564089800b00da 0x3240d9815f19e6) (w 0x175406f888701de 0xd0c05d80251136 0x3282036c869111a 0x6cc53b815d1d72))) (q (q (w 0x1b4434889d0242 0x1faa036c88d068a 0x228206fc1b301d6 0x21a2036c02500da) (w 0x21da036c06d098e 0x9405d88a115f2 0x1944a140ef80da 0x216c484800b0062)) (q (w 0xd540ee87471bee 0x17542cc87ed06a6 0x130462288a1037e 0x1b4077889b0a16) (w 0x39d453d4113804a 0x37dc3a388d9181e 0x142c08981b510b6 0x3bc2ea889b0982)))) (q (q (q (w 0x9403688a1037e 0x33e2036c0bb10ee 0x388c28580f902c2 0x3be15f83270982) (w 0x296c089c1291721 0x22845e1889a823b 0x28ec17781b706a6 0x47419380ef057e)) (q (w 0x1b44438327057e 0x1b605d888d004a 0x226a077caf91135 0x3bc443411d81aa) (w 0x22bc25d89ac83bb 0x332438d86e903ba 0x2ec012886910ee 0x1b4453888d1992))) (q (q (w 0x223405d802516a6 0x77603688a70dd2 0x2272077c0ef1141 0x229c0ee813b13d6) (w 0x1b605d802500da 0x2a844c781130015 0xc9c15f8b79119a 0x1b603688a48227)) (q (w 0x1dac3fb84f112a9 0x37fa0eec76d136e 0x1bbc5674265979e 0x27fc6a782648687) (w 0x105e25b845b0a2e 0x8ba23cc0e51939 0x2a6c10f84f30d56 0xd541ab820711ea))))))) (q (q (q (q (q (q (w 0xec45387ed0baa 0x228444e81bf00ca 0x221c19588a50b32 0xd14012888d064e) (w 0x1824683422f911a 0x3c6450f822a88ff 0x21da249c0cb026e 0x245a117c0bb045e)) (q (w 0xd1444644d58a2e 0x94077887689b3 0x223419388870176 0x2234117841709b2) (w 0x353c072826489ff 0xd54103450f922e 0x6fc3f685d51536 0x2a6229ec8a1114e))) (q (q (w 0x3cd407f8cf11832 0x139c287455380ca 0x3bc25b845b0a7a 0x221c45280250b32) (w 0x13fc26c822f064e 0x8be05d8877111a 0xc5c3358023095d 0x48425f866f0dee)) (q (w 0x13fe05d887689b3 0x19bc5ca80231e61 0x2c10889c48a1f 0x8c255426584ca) (w 0x14f609084bf1526 0x29dc29e818909b1 0x12fc090850f04ca 0x996434888d045e)))) (q (q (q (w 0x221a20bc4171135 0xd0c07784d98006 0x3d621a1c417091a 0x255c2d480c9089a) (w 0x1e6415f8a590d1a 0x10bc57c8be3110e 0x22341a188a10cde 0x8bc13288a500da)) (q (w 0x13621a1c4ff004a 0x94132848d15f2 0x226c01288a109fe 0x22340968343096e) (w 0x9c401e8dfa84cb 0x19454c874b0452 0x2282114c1bf085e 0x87c23f4343804a))) (q (q (w 0x1d1c3a688f5153a 0x41c37e874303fa 0x166444e80650206 0x1754093842f04ca) (w 0x227220bc8a5037e 0x23945e944ff84ca 0x150c10f80cb08fe 0x236447a8a9b181e)) (q (w 0x10bc0df82070452 0xd5c2ea812700ca 0x105c27f87ed06aa 0x229a093c8a50b32) (w 0x227409982cd0076 0x49e1328343024e 0x81e01a813b1135 0x226c10fc13b1139))))) (q (q (q (q (w 0x8a464d88688453 0x2ec036822f04ca 0x49e093889b004a 0x8a645380351139) (w 0x99409388a11de6 0x224a093c025114a 0x552117c2670ca2 0x13cc275875d0c16)) (q (w 0x1a4c31e88f90eb2 0x210c6154155885e 0x6143fb835304cb 0x99e1be80272006) (w 0x21da168cac105a1 0x221a05dc0bb024e 0x2ee44680bb0226 0x175446c88f51471))) (q (q (w 0x2ec036889e8227 0x3e840818d3a80db 0x10dc54540bb827e 0x1b2093cf1d079a) (w 0x3bc4344343962e 0x385c0128c8f01df 0x1bb404788870cde 0x258220bc06d0b86)) (q (w 0xf4c753851d175e 0x185433086670c6e 0x6a422487ef0c06 0x1bb4183812688ff) (w 0x385c01280ee824f 0x1bb404788870cde 0x105c195806d0b86 0x364c0a68130860f)))) (q (q (q (w 0x1bb42e18d011b06 0xc1c098c005000e 0xca42ca414d80da 0x385c6f48d930262) (w 0x4c633785c30dda 0x49c43d844f08fd 0x3fc0128d831b26 0x385c43c830f000a)) (q (w 0xca433785c30dda 0x1b40a68131114e 0x2a093c88d0686 0xc341848127067e) (w 0x3bc43b41278246 0x22340938b168263 0x4c2093c89f00da 0x324c5b584bb1692))) (q (q (w 0x221c3378e17024e 0x170c44f86ed011e 0x4c2093c02500da 0x19bc70b8c93004a) (w 0x227c376808f110e 0x49c194806d0b86 0x14943834127911a 0x318c6fd414d889e)) (q (w 0x30744938f5f1f66 0x1c2c47a8a03135e 0x2154426884f0e9e 0xa12183c065037e) (w 0x1843c942858c2e 0xc36225888c8613 0x13c406a82331139 0x3545a2889c861f)))))) (q (q (q (q (q (w 0x19bc011847c867f 0x8ba1a1c88d024e 0x4c2117c383037e 0xc346c18417896e) (w 0x23c4438d010656 0x9403685c3111a 0x170c04782628897 0x22340368d010656)) (q (w 0x2272131c44b114e 0x360c1868025082e 0x23c4438d010656 0x105e03685c3111a) (w 0x1b444683451a01 0x256464381868897 0x354227830f067e 0x61e292848d09e2))) (q (q (w 0x1e5c3a7877d111d 0x347c1e0430f8f42 0x84440c800b001a 0x1664491888f0c26) (w 0x318c620447d8a4a 0x30747af8cb908ff 0x1d143b287dd135e 0xc3c304847d1076)) (q (w 0x19445081bf11fe 0x149431080251136 0x105c22581870d26 0x2234047888704c6) (w 0x61e03685c3024e 0x61e0c3830d10ed 0x7f47af8c631f05 0x1d143b289af183a)))) (q (q (q (w 0xe8c47f847d1076 0x1943498599073a 0x18544d041fd837e 0xd0c00584491a9e) (w 0x227422d8b271a82 0x170c310839b03fa 0x49c37388a71142 0xc9c44380ef0d06)) (q (w 0x4cc0368187111a 0x26846a74263804a 0x18541d68448861b 0xc3423c800a882f) (w 0x1c7c3a280ba8897 0xc3c44786b70177 0x84478080c9113a 0x1664186844b193a))) (q (q (w 0x4cc07786830b86 0x9445081bf04c6 0x1944468327110e 0x846093806d030e) (w 0x227430183071ca9 0x1134333845b1a06 0x1a4c45085c30b32 0x3bc09386e7114e)) (q (w 0x61c4468327110e 0xc1e012813300da 0x121c23e80c90175 0xf0c35b837d11fe) (w 0x6fc0328599061e 0x22741a184168177 0xc1c10883f70176 0x1a0c44380ef04c6))))) (q (q (q (q (w 0x22342e18621064e 0x229c34980251142 0x4cc03681870dce 0x2de43d140bb824e) (w 0x3d7c23f4211857e 0x1d143b289af183a 0x10c447f847d1076 0xc3c0fe86091552)) (q (w 0x22741088887037e 0x22342e18621069a 0x49c37388a70d26 0x1b40c388a100ca) (w 0x1a320fec0bb004a 0x4c4443800308ee 0x9433780bb03fa 0x1b4093853f0b86))) (q (q (w 0x327a05dc2190266 0x32e442d8c830246 0x227466385250fba 0x49c2e1834d1692) (w 0x2ec43b832902e2 0x39ba0fec88d00da 0x2234093853f0b86 0x3b6c005421180da)) (q (w 0x170c681834b0c76 0x3cc40c3812700da 0x3b6a131c88d0652 0x128400589b30c76) (w 0x19a47338def131a 0x7f41088f3104c6 0x2ec43b81710652 0x1b40c3888d0b86)))) (q (q (q (w 0xcdc35940bb8266 0x21144678e5504fe 0x178c3d989b71246 0x113c2108ab71562) (w 0x13c43498525029a 0x534404889c829b 0xd144348e631136 0x166445088a70176)) (q (w 0x49c2e18621004a 0x1b40c386e7111a 0x19547d9810e804b 0x280c7aa82dd070e) (w 0x213c3a7870b0f9e 0x1b60df8855109a 0x164406288fd1c89 0x18d412688cd0b1e))) (q (q (w 0x15dc3378cfd0c2e 0x3c5c4fe820c8177 0x15dc01282f7098e 0x88c3aa410f8b7e) (w 0x7747af87bd05aa 0x49e15a81bf1562 0x2742003c0071ead 0x2d0430e82a1079a)) (q (w 0x1ba46bc41718aee 0x371401087ca830f 0x19bc4dc8ba7200a 0x37f20fec5bf0aee) (w 0x1be2106c15707f2 0x35b480142118a3e 0x2b7a111c1bf1dae 0x98e2ea88d911ea)))))))) (q (q (q (q (q (q (q (w 0x9fe22d84b70905 0x19bc6818b7713d9 0xc3464e4307804a 0xf4c4d08c66861f) (w 0xcde7f68158864f 0x171c2bb8a1b1edd 0x4341d184988687 0xe1e0ea8d608697)) (q (w 0x13544ff80f70015 0x11e60a48f7688ef 0x248c414824f1a39 0x340c2b884791076) (w 0xc4c301860d0c16 0x10bc47c84eb09e6 0x14943498025056a 0x2754434424f8baa))) (q (q (w 0xc4e2e3866f1136 0x11f618980af0049 0x227c43480370665 0x229a199c3130b8e) (w 0x11f4199447f9132 0xc4e1898229113a 0xb2634f82c91b71 0x2bdc1268e030b65)) (q (w 0xc4c53f88688667 0xc4e10c895f0b8e 0x98c52a846b195d 0x47c00542638baa) (w 0x1546a18fd288fb 0x3d7c432892714da 0x1fec3a7870b05aa 0x88c2c280cf01ae)))) (q (q (q (w 0x6fc1c182b50baa 0x389c7ea8e868447 0x255c6bf87ab0f22 0x3c3c2ac856a89ff) (w 0x15dc01282f70cde 0x143e6c28d1b0b7e 0x2bec6c28d0b0669 0xbdc37485091062)) (q (w 0x147e2608ccb004a 0xc161808f030609 0x12f429a8b150ad1 0x81c44e453d835a) (w 0x131c4978d850a7a 0x17545834207913e 0x10fc452885b0a7b 0x39dc29883d3087a))) (q (q (w 0x285a298c5690ade 0xad40df896705aa 0x30cc4528c8f130e 0x1c2c47188451fd2) (w 0x2ac43de87b3136e 0x9453e853109ce 0x131c6c288a1035a 0xf8c1e94531889e)) (q (w 0x142c6bd8e971cee 0x21dc298889b09f6 0x3a0a27dc1ad098e 0x35ec076818504ce) (w 0x15ec0df87ed06a6 0x261c18c836c84cf 0x3cca298c4c7110e 0x1e144948d8910ea))))) (q (q (q (q (w 0x99c45085770b7e 0x131c01282f70cde 0x229443b82cd035a 0x19bc298850b0dda) (w 0x16fc3eb810e8a63 0x24a40ac410f8cde 0x261c42d8cdd01d6 0x17541118b07110e)) (q (w 0x226c08788a114fa 0x13ec37688a50a62 0x131c43b8025113a 0xe4c686410f835a) (w 0x22941118eef1142 0x2c665889b07a6 0x261c22d83b1075a 0x14e425e828f0a6a))) (q (q (w 0x229c0878aab19a2 0x227c26381ad040e 0x19bc1b8837310ee 0x21a4189836f004a) (w 0x17541c18c64821f 0x13ee2df813a840f 0x15ba298cf271d81 0x277a2acc5091a5a)) (q (w 0x88c44d447d88fa 0x99a111c877004a 0x21dc0d982230a16 0x88e434889f0626) (w 0x131c1118ccb1149 0x982111c869113e 0x314c0d981e10052 0x1af42ff83ed07e2)))) (q (q (q (w 0xbdc2348f17048e 0x15dc01282cd0d4a 0x99e26389fd0b7e 0x22fc0f486031c95) (w 0x1e146c482470cfa 0x16fc4fe82671136 0x19bc11188a10aee 0x131c087802505ee)) (q (w 0x227c18982cd0d4a 0x1e9a111c69310d2 0x99e34983830baa 0xd4c18082070ee5) (w 0x37c4f780ff0566 0x139c0d980eb2082 0x2294450889b04ce 0xcc45b58b690632))) (q (q (w 0x88c44389870fae 0x131c08780250cde 0x37e1898869113e 0x216c3e7829d11d1) (w 0x29f45c6843f06a6 0x156434e889b07a6 0x6cc4d58e77105a 0x6fc45284c71fae)) (q (w 0x25ec6c2891f1142 0x21dc06f88a71262 0x19bc434889f098e 0x3cb459540df8626) (w 0x55c746804f06a6 0x139c087cee1034a 0x10bc0df851d05a2 0x32401a889d114a)))))) (q (q (q (q (q (w 0x88e4508877045e 0x228443b810f1149 0xeb477084aa821f 0x324111810f1396) (w 0xd453e889d045e 0x21dc337868b0662 0x43e06f88a10626 0x226c27d8dab1139)) (q (w 0x19bc48f8d79021e 0x2a087c8a70626 0x245c6a780e11ac6 0x87e189821f08b6) (w 0xfe2111c11b095d 0x11f40d2885b0236 0x397417d851d00c6 0xfd2168c8a5085e))) (q (q (w 0x1e41e980210036 0xfe41d681570d92 0x11f425580e91ad2 0x2cac51f8f588037) (w 0x25d40ac804f0192 0x128c29d8e190d02 0x14fc33781a50036 0x11842318667089a)) (q (w 0x229c01a889d114a 0x228406f8a7d0236 0x87c44d8035113a 0x265a00dc8a7021e) (w 0x59c443817f056a 0x1e60d28bef01ba 0x35a41a987cf1aa1 0x1e6438580790016)))) (q (q (q (w 0x12bc1cd87f30f42 0x10bc08d81a51e7e 0x227443b88a114fa 0x6c453889b006a) (w 0xc4c012866f043e 0x6e45388a501be 0x2e54168844d0445 0xd453e889d075a)) (q (w 0x139c28b89cb1136 0x37c33788a10036 0x6e453831310ee 0x1e141800707a5) (w 0x91c125861b1161 0xbdc3378dab02e2 0x1e62df8577004a 0x129c06eca451331))) (q (q (w 0x227401a889b01da 0xc4c01282f700f2 0x229c06f8d190aee 0x6c33785bf06da) (w 0x116c6b7830e8037 0x46c779889b01da 0x221c4528d851142 0x14fc35286ef0662)) (q (w 0x6c18988770cde 0x14940aa407981be 0xd5c1aa8079113a 0x228444385d50fda) (w 0x19bc3778d850662 0x1a9418988770a7e 0x6e06f88a50036 0x229a03cc3571cf5))))) (q (q (q (q (w 0x226c087c035015e 0x12fc262889d02ab 0x6e06f80250036 0x87e3ce85c108fd) (w 0x2a413081510d19 0x2bc44e81b1097e 0x87c12985b5114e 0x1b0c44d859107d6)) (q (w 0x346433a85ed09b6 0xc4c012866f0aee 0xf3c1e685c301be 0x31020a8c01b0882) (w 0x1dcc3a38a6d0f7e 0x2b041ad8f5f10ca 0x1a4c0ee80cf01ae 0x25ec453822f09e2))) (q (q (w 0xad40488621097e 0x49a048c1bf004a 0xad4117833b1a86 0xd445384f1089e) (w 0x37c048889d024f 0x94189801b10ee 0x3114033800a8123 0x13140d885150102)) (q (w 0x6c22080911136 0x226a033c1511142 0x398c453889d029a 0x221c4c3879d0b82) (w 0x170c31080df0b32 0x199c6f6414d8036 0xe4426284871cd6 0x19c44d800501e2)))) (q (q (q (w 0x544450814d0122 0xc4c01282f70cde 0x19e1e6801b0b86 0xc9c005866701b9) (w 0x14540768c45090a 0xf342e1866f098a 0x49c06f4091879e 0x376012831310ee)) (q (w 0x3c63bf8ac10f31 0x25ec45384f114fa 0x216c06e889d097e 0x6c048889b00ce) (w 0x21dc0df857b01be 0x3241ac40dd8626 0x12fc76882610a3a 0x13c4057889d034a))) (q (q (w 0xfac21887cd114e 0xe4c2c88aad06fa 0x22842bb85ed09b6 0x170c01282cd01ba) (w 0x19c42d83cf079a 0xc4c00d80911136 0x87c443406781be 0x94048889b00ce)) (q (w 0x19e00d85c301be 0x39b2048c10f0049 0x3d7c13c8c410862 0x14940df806d1df2) (w 0x236442a870b0e9e 0x1b642987e5109a 0x15dc68c861518e1 0xb54027806d1142))))))) (q (w 0x1c2c07681a502ae 0x284c42a80ff03d6 0xbdc33788cf1056 0x170c310831310ee) (w 0x229c3498987056a 0x94262852512f6 0x2274048889b1cc6 0x36c01b01be)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8412530502476195242009),(3,23112737947774411899109361344386914471146883023016),(7,1261025489527685125),(9,6896712539471997906047565113270292),(10,92914571714612),(11,10957829906074121445417),(13,131956898734104),(17,127006949040225),(18,1892406),(23,7231938918596048126085),(25,123709488275637),(26,16979255381),(27,141301606850645),(28,37782732347153240864514110),(29,9335092931777203462169),(35,609136625549358428175966994583),(38,7305658333200229924999),(40,10330568516987066195975),(43,62129319952471),(47,33853723433382603550695449),(51,127007351578648),(54,1040449171934920728),(57,16980279383),(59,92369178460297),(60,309503447969474753250602401796),(65,1108013065977659545),(66,8117490733721517818010),(71,140753059111093),(72,127000103280725),(75,34154663377497674662158348),(76,10330415389651463372805),(77,30528587061574419771236372),(78,13134536697924198768681),(86,495449840583925815),(88,12544200348019135275027),(89,126033542186047456325828627),(90,132506655064160),(91,8191174119527472611470),(92,571997517233665424539738333316),(93,42706338017110367468983597023433760916),(94,609132998218447722479778685068),(96,76473007717344430653874309),(97,2676403882784425195338929866315292042859593813),(98,9076816015442857910427),(99,7748447760357436604563),(108,74659729681894428019957924),(109,309513120224451282288920018948),(111,15502934040),(119,1026937273473998889),(120,250093207781356223204140810257),(126,158883322904620),(135,53332153114679),(137,15385147569556372815908),(140,8117526762517664243846),(142,116551789518869),(152,1026937274548551733),(157,1139536064345866327),(162,4612194980716792684626),(163,1391626030229389320),(164,14020088513050473570349),(165,8560320698774472663204),(167,609131789255329249003517517909),(169,16980516916),(170,116554742816823),(176,990910679572848773),(182,986405429000274068),(183,2695479),(184,2821379145344861974769067402512107127543546024),(189,4612194980717128245333),(195,1139538264577548504),(197,990910679573102773),(198,103366375415972),(202,999919526551429270),(227,8560320698774942154901),(236,14564368480),(241,18740379517029239962648584),(252,17531416839961858464342022),(253,3984960646211910934569),(254,8523427204580209238185),(259,15385147569556373020732),(262,65287897906426778783727761),(264,1540284404982276118),(267,1035927981732978822),(269,4612194981816908365865),(270,76472970819332340091977876),(272,15385147560759206117436),(276,14362312789),(277,217709342736460),(279,454910295165706260),(280,92368640614409),(281,3579082729299831341076),(282,104465887043734),(284,7748766871446167756795088470466611),(290,220455974060076),(295,574473998306694173105161166901),(299,127008090005673),(301,1013428677844246673),(302,4990047236500307431212312052547752),(303,1040457422299537541),(305,126035128889805807785902133),(306,1909594969065955388),(307,563012082607030357),(308,70126147164347284642439316),(309,138554371768461),(313,128461577598983638876569647),(317,1720442132025958439),(318,1032519373351505834276999733268),(319,120960709206212),(320,15385134050510213914643),(322,41875570499936544829734037704379015265),(325,8191183131675536392342),(327,1040455223477985427),(336,609136625549358428175966994566),(342,132503634845841),(344,14564384864),(354,8523368657784918917252),(355,8523427207879213932722),(356,9335092958719131476115),(359,11363649242107861958661),(362,11363757328498919055401),(365,37782326446705681499455508),(367,1855536378965319712),(370,1031445275444158597),(381,3394583760616229994504),(382,124825649622825273462874167),(383,12654930343813439741990),(386,93694038664121072536961028),(387,38552297673964057746407954859770380313),(388,29319919473846178935898129),(389,70126147164364327542497429),(390,972894631594934405),(391,8412688192243150471316),(392,959382179283705925),(393,15503532056),(394,3542202753600629358668),(395,855785096552431766),(399,2892057),(402,959367338091905177),(406,10330613552982870097937),(409,4990047236500344189568828600254600),(411,65288783381669163501142148),(412,1396149423549374502),(413,3210102794234831904775),(414,1878034033922203674),(415,64682143530850379264073753),(417,623994323872435739228703727785),(418,12416639000),(421,1540282755446136839),(422,127557778972856),(423,1108009767241474203),(424,8080529691580627828890),(428,29319919527918515213860884),(429,37783433282871452972195881),(433,3800484172986658922516),(435,8449568153646822473861),(438,1108013066178961561),(445,131404458836150),(451,574473397238435683150463410345),(457,1031444175261311109),(469,6652882915760803491096355823329286),(476,1400681613432176678),(477,51509349549918677013035279974718914564),(480,124825723405301818104922116),(485,224306412503116),(491,99143871148965503038455812),(493,114860939934234693262360653),(495,13429734148748914237484),(498,9298167940976609992911),(505,1720443783642538031),(509,13209409044479287631951),(510,828761848916811924),(512,7674777888098673107077),(513,227056735150159),(515,9076626847213796114495),(516,128452427041132916653998094),(520,7637744768020833730696),(523,8892375605649576943782),(526,29319919527918515347783700),(534,1860048775423967270),(540,77379554463065167384281233),(548,1071984270166769830),(549,8412688192243150471302),(562,767540355810700743991263117318),(571,1139529467410686086),(572,63140865403075486146672815893079564334),(576,14131246417877104599048),(580,945851479941218434641363648622),(583,13208364209366274596947),(584,51512574883901990418802218112551149618),(585,1967616587058224119998127733383177),(587,1540298698364862486),(595,4990064567963310287404147288637574),(597,999917878962077846),(600,3121521),(604,990910129817165977),(606,123709488152729),(617,155037515333659),(618,139102651064468),(619,1085494519158989007),(620,8412152194057900466201),(623,9076770979995937505430),(624,70126147164364877029589126),(625,3481969),(636,4575211414528975315022),(639,567611759686266038007222782675464416043014),(640,77380587557302186171629781),(642,74357793388417197140197542),(643,8302007727800557142149),(647,633898146676437118664979431584),(649,139103053717710),(653,886439425257565840973453123667),(655,9335092956520309391512),(664,7220805244477473225539284913045550),(668,14698602649),(670,4612194980715181711377),(681,4990007617582793082260203461935129),(684,633901773527669425848832401568),(688,2854830263308791126544881701741733199773876385),(698,222108194734179),(702,7707850503865366739109016880250917),(705,30528439411059537521967124),(707,1139536614907355324),(708,6247705145133938837241673724141572),(709,8597155632980245651604),(719,846784538363160590171068751897),(722,108202661326193491427246103),(725,619042261483807790925434208406),(726,4612194984565821653040),(727,10921553439119171199014),(732,14021128846212858519629),(733,9076838540034976899143),(734,1085494519158710445),(736,127557778710681),(738,77380587593332083373277353),(751,119697233454442779676983337),(755,13208377720165357772847),(756,61147003104704680988952183158996320300),(761,1153060609002799278),(762,213856219611140),(765,7870337527507329603326250598998020),(766,8597223171579614494872),(768,13208377720165357707305),(772,1477234009930588168),(783,72846340956972236466946222),(785,37783101318059662709833774),(791,9335178527112722571438),(795,137454054760658),(799,3800421137435417001991),(801,71335183677961896652873934),(811,1909593318791725106),(827,3800277004653611393031),(829,9335165015764084891833),(830,1080990919531282598),(858,13209345994085242626116),(859,1477236207812550661),(860,33853944789819433645621292),(862,71335183677961894102401192),(863,1261030437799796758),(865,127008962617485),(869,1261090910469521416),(870,68916446482411162749247630),(872,810742502202318983),(876,37783027504065619404734508),(881,1720437186572705854),(882,124830151204845509595815961),(888,26297272838395678129823769),(889,3481897),(890,1769943792292634630),(893,124824616366432827151122451),(894,222652312633348),(895,224851335888900),(896,9298289548613520146631),(897,11363577184513824161817),(898,963862685744357416),(900,283758665985802284),(901,3547445),(902,8892267487368991350926),(905,3547409),(906,213858904293420),(907,216057927548972),(908,1540282755446136851),(910,123709488275639),(913,29319919527894322736472084),(915,3514649),(916,3547417),(919,3318043),(922,3318049),(923,3350817),(925,3252517),(928,3252519),(933,30527332484809677464608790),(935,3547433),(936,213861052039244),(937,216060075294796),(938,217707194990636),(939,1612345298024448007),(940,222105241501740),(941,224854020571180),(947,235850613440580),(948,1711498158918287452),(951,1031425482020004013),(952,2548009),(954,3137847),(957,3547447),(959,1477234008655208465),(960,1139531663681945745),(966,3252549),(970,12101501008251732697113),(973,3023177),(974,16980517045),(975,235850613440520),(977,959367887847833774),(978,3800484193329906098217),(980,102770058275970783923052564),(982,1878068121400131634),(983,1896082519909613618),(984,1927607717301207090),(987,34156213174251582665654304),(989,1108011416911544489),(991,1396146124611772457),(993,1153056760108064921),(995,71335183677961896250147013),(998,1139543212245549244),(1002,8191178622027588354190),(1003,1108013066782941337),(1005,762589200042650530362150666244),(1008,4612122917624860950560),(1010,3514721),(1011,8620331124837915842704693195817036),(1014,4612194980714644938793),(1018,4645226460755810592312292452671513),(1019,3481957),(1022,31133566489221897969254408),(1024,3449191),(1025,3481959),(1031,13826097307),(1032,7674566190327542120583),(1033,11437373169107428777991),(1035,1265564827444174880),(1040,1153060606586691772),(1041,1085497268072390820),(1044,1860053722890649650),(1045,4612109404625277739030),(1047,10330559516384881221654),(1048,1139542662221308052),(1049,7707625171273862973942379900780590),(1050,14648255077280829849604),(1051,77380144799411771899838671),(1052,117112149426308),(1054,1715933587817988144),(1055,124825391345890242318245897),(1060,3137877),(1061,7047444454062500708488),(1067,860288146155643045),(1068,1085491219885859022),(1070,954842291477094409),(1073,995412625301930000),(1074,17531453724441157293981700),(1077,4612172463818771497045),(1081,140751985369241),(1090,8052884153005523859052699559600149),(1092,4501501006575768625199),(1093,1265559329550417942),(1098,139103322169528),(1108,77380587498748243787415740),(1116,34156213174254881670037540),(1118,37782510923167361879416857),(1119,609138438975003871658447847592),(1120,2951785314162053398536),(1121,623994323909329235074583462020),(1122,1540287703718486098),(1123,15827698275141298602004),(1124,138555311235258),(1125,115154353777909426801123369),(1126,12685058222),(1127,210015110283326),(1128,1540282755446382614),(1129,14021056788619625930829),(1130,972878135564640404),(1131,210013029818430),(1132,3416421),(1133,34156213174253781957345348),(1134,28412966809682178847457288),(1135,11363577188362316300313),(1136,11363577188362450542617),(1137,3383639),(1139,1481735960290443286),(1141,15237433991081509568534),(1142,3383607),(1143,2547993),(1144,18740379584583234373206036),(1145,25691961310803128658108438),(1146,3416445),(1147,3121505),(1148,37783433354953239219109968),(1149,4612172460519766794272),(1150,923346238124015764),(1151,14295687315),(1154,2743307479841811695590117005474710476214681620),(1155,1720443784716410942),(1157,31133049971380634846961686),(1158,1544786353395785750),(1159,4888615376302194322883018631553160),(1160,77380144799412321387192480),(1161,14094969864054763257903),(1162,14295408774),(1163,120960709206164),(1164,77380587588822435559547028),(1165,1396149973036736534),(1166,1531274456680013844),(1167,1153056759033831476),(1168,14020088513050473963580),(1169,3383679),(1170,3137917),(1171,10920927384338228887560),(1172,10268893316),(1173,37783433377478385121067088),(1174,12416393256),(1175,17249050720),(1176,17247993952),(1177,1153060609405583580),(1178,1153060608197492910),(1179,1612349146651205702),(1180,3136315816840482070533),(1181,4612194985664729186352),(1182,3800484193329906098198),(1184,990910679572709445),(1186,3137889),(1187,2951794321361308123144),(1188,3800421139085556629524),(1189,3023157),(1190,1855536379099480096),(1191,10805780576),(1192,4169428079254102523912),(1193,2941271),(1195,3416405),(1196,29319919527918515348176916),(1197,15637184552),(1198,29319919527919614859722784),(1199,12415467544),(1200,210015110414430),(1201,108209781791927237838544937),(1202,3449173),(1203,25692699239112873404039188),(1204,123709488251030),(1205,14094852763866106617878),(1206,127557845835929),(1207,10330424401798990340103),(1208,29319845709414273399390228),(1209,210015110414398),(1211,4612194981816908087334),(1212,74356280566225577106915463),(1213,139104396042456),(1214,11363577185613537116185),(1215,17248952444),(1216,1720516351812681790),(1217,1724940787072729168),(1219,12416393268),(1220,1153060609606852813),(1221,3320765255823988736044),(1224,1860016886029533206),(1225,76473819383094722090934476),(1226,4990064567963310287404147288637573),(1228,972861642084778119),(1229,945894395664112099661947134046),(1230,1139529467276443801),(1231,121510666346702),(1232,14832804046),(1233,114852565098897935287353390),(1234,3416373),(1235,9445872508950931939516),(1236,1153060609002676412),(1237,1153045214430625945),(1238,1153060607929024727),(1239,10920927384338631565337),(1240,10402971780),(1242,34156213124710336557350944),(1243,3514709),(1244,1153056760107802793),(1245,1153060607592603709),(1246,14056914439506230026321),(1247,3383655),(1248,2941285),(1249,3137817),(1251,210013029646387),(1252,84122639843460),(1253,16980353230),(1254,15384967400829514850324),(1255,77379554472072916932026528),(1257,77380587593332083373277352),(1259,7932928714644005372054),(1260,70126220951342823417462991),(1261,3121461),(1262,68010194893611054185111712),(1264,1391681012522254396),(1265,138555311251631),(1266,10268876934),(1267,594278926303732231058777817224),(1268,8523413693228685508742),(1269,9335133490567028859093),(1271,564567155771016743521914978452),(1272,6936839128509930919061756294914052),(1273,12101573072442370629639),(1274,9076816018191838306482),(1275,1540284404713799750),(1276,62128246087728),(1277,4169450606049742061616),(1278,1085494519159070936),(1279,139102718173331),(1280,74357498168427482627506328),(1281,3449175),(1282,1153060608197533870),(1283,36876406926329292692013126),(1284,1661854653530554376),(1285,3449161),(1286,2892105),(1287,4169401060404446363656),(1288,3579091736498683510792),(1289,4501428926438655279142),(1290,3210107310480587538436),(1294,3800421130838347161622),(1296,571997513322478234470552248345),(1297,3023145),(1299,972895731307806868),(1301,138555311210687),(1302,3579082725450399875080),(1303,37783433305411993916112928),(1304,37783433305410893599178784),(1306,1878131345130995772),(1307,178676679950412),(1309,100617461989524),(1310,3579082729299831734292),(1312,16980336855),(1313,9335097462319832735908),(1315,1540284404713824326),(1316,31133049971388881184170004),(1317,4501501006573151379494),(1318,1396149973036736550),(1319,16980091054),(1320,34156250045217882449068076),(1321,6936804533563372503174),(1322,15385147569556373020692),(1323,4501501003276764282912),(1324,9076626847213997441172),(1325,12147925126),(1327,1724931989905834064),(1328,3514711),(1329,2810167),(1331,11437445226701668032534),(1332,26297162157928486757777430),(1335,1035949974516048078),(1336,161084896190480),(1337,29319845718424221567590425),(1338,767611684168060962188527058950),(1339,7969822190145161576581),(1342,15301517381),(1344,609139345669368582630597296297),(1345,40878608940755437874383258188160237728),(1346,1585329197751697440),(1347,77380587593332082769240233),(1348,140753059373269),(1350,833265998501306502),(1352,18135916674775919785852948),(1353,67103352950426848959185046),(1354,28412966809694825110355993),(1355,37782363340203722644037638),(1356,2951794321361308139528),(1358,3514697),(1359,30528586917451534510006291),(1360,103366375415941),(1362,69823731201487537983512728),(1363,1333091880732508185),(1364,1477224662940590105),(1367,1531279404817883156),(1368,1531279404817883218),(1369,2531609),(1370,12416524340),(1372,4706086072895540145821421006397460),(1373,62128246087688),(1375,114860497212360430753120276),(1376,1878056576125411364),(1377,218254266122244),(1378,8560320691626237665413),(1379,4612100396326377136148),(1380,33249260460539738191224854),(1381,26296165957179615255666708),(1382,1612349146651058246),(1383,140751918506168),(1384,12416639028),(1387,999899734134145169),(1388,37783433354950489835978772),(1390,1477219165248233497),(1392,1603340847884836949),(1393,139100570427539),(1394,1711436586065436741),(1396,74355948497810652302508182),(1397,3136320334185749331972),(1398,4169401061503958286368),(1399,1531305793096949828),(1400,139102516609205),(1401,68628656840651636662133108715886927942),(1402,1720442135448969310),(1403,1040433780048076967),(1404,454910295165706265),(1405,139103322153144),(1406,12101573072442370629657),(1407,1477236209624916038),(1408,13614079969752927993876),(1409,3137893),(1410,1139545961829695657),(1411,508966136084504593),(1412,3137895),(1413,828761849185280148),(1414,3481929),(1415,1153056759638302904),(1416,8707709976289488437393),(1417,1153060608667197628),(1419,132506655137976),(1420,127008962560166),(1421,187472101801992),(1422,1607853794636169276),(1423,1261021641035644935),(1424,8523409190731657134287),(1425,9076811514592278274246),(1428,1878056575655247892),(1429,1477242806694608904),(1430,923346238124064922),(1431,140754468642997),(1432,139104396042424),(1433,2941257),(1434,1531349223336460308),(1435,13208377720164619575337),(1436,10330568524684251570196),(1437,77380144799408473029337248),(1438,1139536614907355284),(1439,846777897162416149),(1440,131957435981998),(1441,3984951637364395507720),(1443,15237474527328594223145),(1445,9076811514592278274183),(1446,27808430103891370167156756),(1447,4612194981816907989030),(1448,309519165776170312837313724457),(1450,31133234447846164322787348),(1451,65288783476258500376731781),(1452,574473397422916649530787659940),(1453,71335183677954199131553924),(1454,14094924823110016024646),(1455,463924643528040470),(1456,7674638264415596716172),(1457,1153045214162190541),(1458,77379554481080116186448017),(1459,13134568224771730079753),(1460,127008962707640),(1462,1139511872942538905),(1463,8781474434586324025489),(1464,27204041026120535947534340),(1465,28715198332165122271887366),(1466,26297272802364132197343252),(1467,8377244302933689243461209767206937),(1469,1540347076876484630),(1470,1126004373065261234),(1471,3800484175735572308009),(1472,855771900198109279),(1474,1022420481855627428),(1475,31133049903827740552118294),(1476,1477242804748034056),(1477,1022418282630906004),(1481,12581143367518601535526),(1483,8376858021812373438489781346861081),(1484,9076626847213997645974),(1485,4169428069906106163208),(1486,1612349146651205670),(1487,8412674679793054326916),(1488,1896075923175292966),(1489,29319882602901317951209476),(1492,1612345298226176038),(1493,1153060608666992763),(1494,13134644792563807830084),(1496,11363433067675876753413),(1497,104465887043719),(1498,463918594066292761),(1499,123324527417623729115086924),(1500,421996659929445134115779629966963889143833),(1501,13023815693936053395461),(1502,7969952822022145908869),(1503,131944684003345),(1504,131951059410985),(1506,968374535333134468),(1507,42540427881791579993145869290943520917),(1508,1022421581367271574),(1509,27808430103891370167140360),(1510,1032498819066746063026261762116),(1511,118209782145156),(1512,31131979875570177766735876),(1513,881516675298186882426222067716),(1514,1787959290313760772),(1515,123323420671532149682921504),(1516,8892253977669620867212),(1517,139105066926284),(1518,1139540462862303411),(1519,9445872497403442348204),(1520,70126147164344535259332741),(1521,12101519022650443505689),(1522,1711436584253612092),(1523,1139548160517701806),(1524,3579091739247529984008),(1525,3023129),(1526,968371786755506323),(1527,14429888659),(1528,6493974569610130817159),(1529,37480722248671019093557292),(1530,14967038156),(1532,15090697706923012390937),(1533,1387141674538803220),(1534,4612194980717128228900),(1535,252565763055637102942576877574),(1536,436899197338763296),(1537,29319845686869884097708052),(1538,46524947481439421195116747721472679954),(1539,1396149973036507155),(1540,1585320401255964704),(1541,1477234008655077393),(1542,1603350193599430733),(1544,1657386792662171725),(1545,8191322747111268819079),(1546,1318928),(1547,130857387729094),(1549,13208332681418425950249),(1550,1333091880732491801),(1551,990910679573217461),(1552,1139529467276443829),(1553,8117540287063797440645),(1554,4989943235330579381096770515484759),(1555,15053106167432971141196),(1556,12987070831176964505632),(1557,1711436585461653564),(1558,274751466596843564),(1559,8892371100950639181959),(1560,1711436584052031547),(1561,1711436585461653596),(1562,210014908588079),(1563,1333088032240345093),(1564,37480832969667857997201445),(1565,2941239),(1566,1842001386330562566),(1567,911158025127088011675156414480),(1568,4132331908230449299472),(1569,1139545961226051797),(1570,120960776315027),(1571,139103322177751),(1572,1612345298024325127),(1573,1612345298225864751),(1575,841829755485587614731245502468),(1576,132506520920279),(1577,127008962543780),(1578,76171182113334440890826916),(1579,633901773380059439514133176481),(1580,210013029621815),(1581,4501514517372033490985),(1582,990910129817288852),(1583,71939646596769812619509894),(1584,119860794851527),(1585,14020088513049668231213),(1586,15385147566807593812028),(1588,51509674068472335329081600336944316420),(1589,13208332683068834242601),(1590,1837521980321570894),(1591,10920927381589449711621),(1592,4990047236500344315688310736748681),(1594,1603336999258103813),(1595,972895723387936791),(1596,210014103363639),(1597,9298240004069145706712),(1598,1085494518219399313),(1599,33853944789827131569438764),(1602,3579091732649654616072),(1604,13208332681418425835527),(1605,12819292332),(1606,1139540462862188716),(1608,936845489315389576),(1609,132506252140697),(1610,1031444175731146949),(1611,886432171481282684980134993958),(1612,999917878961037335),(1614,8412688192243149996164),(1617,9076883578782177681577),(1618,222657614962764),(1619,7464206541237490776196839589232684),(1620,767550028065911478904183685142),(1621,1585335794821341216),(1622,217709812637772),(1624,227057339318334),(1625,9076820523440733208726),(1626,123709890928846),(1627,140751918268569),(1628,1585320401456799761),(1630,1531279404482338836),(1631,4612194984565821636688),(1632,68916667739741308687400985),(1633,1139545960756215992),(1637,132506655138008),(1638,9445872513900143747292),(1639,999917328870719671),(1641,31133418946813199999303688),(1643,609131788111892360949530787975),(1644,8523427195232548364453),(1645,1603411766250586180),(1646,65288783476248604302254213),(1647,1139543211373158584),(1648,65289927187904617560219783),(1649,74357424381469331744276614),(1650,1035946675980648595),(1651,972878684850626695),(1652,1612350795918622799),(1653,34156213124709237045723168),(1654,65289927187891973176492167),(1655,66796730625444760787353622),(1657,7969822190145161560199),(1659,7969961814928219381908),(1660,68915560935102388437680260),(1661,9335178527112722612397),(1662,8892375604550803300525),(1664,140753663484088),(1665,1071984270166999137),(1666,3800484194429753286741),(1668,986405427121127564),(1670,129757876101316),(1671,693273625967052098186632232985),(1672,100615448576132),(1673,12282159236),(1674,9076770979996407218326),(1676,130857387728993),(1677,140752992379064),(1679,1842020078028251140),(1680,846779399948766841137961050116),(1681,33249260510085932839911446),(1682,13134644792563942072388),(1683,1544791303614152742),(1684,31133566489226846711226409),(1687,123709354033348),(1688,1477242804748099601),(1689,226504764604424),(1690,140754468642868),(1691,3137865),(1692,180326148710470),(1694,14315123807345938309124),(1695,1031425481885761669),(1696,7969961830873688367239),(1697,1787975784867209222),(1698,4612122917624860639254),(1699,12617964804669589348377),(1700,9224480049372071608498),(1701,1387141674270367764),(1702,233650919079944),(1703,990910679573217413),(1704,16980090932),(1706,1531274456545263635),(1707,15237519568273140015145),(1708,8276163990502802806015771724578860),(1710,8302034753247350751377),(1711,7932955736241568268423),(1712,574473397238435683150463410340),(1714,126457864577158),(1715,12101573074643205824517),(1717,619039843558363570424115511442),(1719,9076770979996205965462),(1720,122060220833942),(1721,990895282047778849),(1722,240188176051521727687334985745),(1723,9298240004619035738328),(1724,140753059504344),(1726,123709958054101),(1728,1544801748974714930),(1729,140753663484120),(1730,140752992379096),(1731,8302034751044568457297),(1732,5111761501162993580262940938141828),(1733,9445746397715736666272),(1734,972894631594926233),(1735,122060220833927),(1736,609139043437913678975786860679),(1738,8560329705975069728903),(1739,9335137996365948010660),(1740,9076770979996205637767),(1741,26297162157935633918795784),(1742,26297162157935633918926873),(1743,1153045214564942040),(1744,123622995624112820179902484),(1745,13577312604387119833129),(1746,12618009843415246102553),(1748,1261061223655587857),(1750,1013428677710069908),(1751,1855516035382657060),(1752,139102516609076),(1753,69823915641898979055435910),(1754,1787976884513071108),(1755,558479892791279653),(1756,1126026915805282482),(1757,99143871148965503710101574),(1758,1013431976714764496),(1759,1135039063399170237),(1760,41875671934268693385341596796362080424),(1761,945823066310217839281378353196),(1763,4058720597062372016160),(1764,30528992813381748808515604),(1765,558480992504234021),(1766,120960709206169),(1767,65592084914379326806704292),(1768,8892253978219376681096),(1769,1044961022799651021),(1770,72544109497576526230200526),(1771,1139529467276443844),(1772,1035875746742345753),(1773,999917327058567313),(1774,9076622340864584368191),(1775,279800745155142597782351831044),(1776,12101528030948404568089),(1777,7932955736241568268438),(1778,1153056758832758937),(1779,126035018141776923609833493),(1780,1139545961830088888),(1781,126457663250599),(1784,12544348973407935283220),(1785,7261382443689632329996143281160236),(1788,1837521980522930254),(1792,71637304308265030409142420),(1794,1085493418707574937),(1795,131957436039345),(1796,131956831166551),(1797,91880170278820815613141001),(1798,8892371076208741654664),(1799,1824004580007124998),(1800,71939646596776409689276550),(1801,886464203846024866999950450725),(1802,3320765255824324354092),(1803,1153056760108163285),(1804,74357793388417197140459718),(1805,13134545706773861802025),(1808,4612194981816908390485),(1810,4612181467719021535264),(1812,15237433991081979469849),(1813,10330559516385485201430),(1814,9445872513898734149806),(1815,2793783),(1816,14020088513049064284205),(1817,8302025743299115630788),(1818,114859316620751259287593005),(1819,3800484194429417340950),(1820,107599010140683813456879657),(1821,9445818460808271995045),(1822,1603336999258464292),(1823,140752589349017),(1824,3800443658184346435652),(1825,950360688592978068),(1827,9335097462319832539309),(1828,9298240000219915133081),(1830,1860047126156558374),(1831,1720497661390233703),(1832,124826203002631686776643639),(1833,1044952223686361241),(1834,1720443784515035223),(1835,1481734860644581396),(1836,3579091727149680435208),(1837,8892398122548000759940),(1839,15089675365617135403014),(1840,1085493419445952708),(1841,1085494518084993177),(1842,1108005919353659542),(1844,13577366650331427348521),(1845,118211795779732),(1848,1108013066178977973),(1849,1076479072627450006),(1851,9445746396616225054880),(1852,31133566403653505653219348),(1854,4612122914324513988633),(1855,1085493419378933944),(1856,9076811514592278274198),(1858,8892344075504718643407),(1859,12544200348022692020230),(1860,14429642806),(1861,986407079945846932),(1863,990910679572979859),(1864,1612349146651205719),(1865,1387137825576951828),(1866,1540284404713799702),(1868,1540287703248683030),(1869,13134590742771008118852),(1870,1603343596529541197),(1871,15385147574503101579341),(1872,732948758531360015135107252228),(1873,3209981195393813356548),(1874,8302007727799147896980),(1876,1657386790648406055),(1878,37480722248671019093557297),(1879,7464233777429770628539699872514124),(1880,61147023387114586761442082317893296169),(1881,3505273228957730586668),(1882,11363577188362718978073),(1883,37783101313562111336161348),(1885,1139543212446908631),(1887,118207634522244),(1889,1080983215097413656),(1891,123323420545420914286247968),(1892,30829305680793252013326340),(1893,14429642884),(1894,1657386792662081584),(1895,841832173669268237316366843908),(1896,1040453574210543748),(1897,124833028351988749761298454),(1898,549495783079452719),(1899,11363649242107862130708),(1900,309517956776577237110430744620),(1901,8560118009301034123397),(1902,1153060608667254963),(1903,1261038133911388167),(1905,3542193746401240399948),(1906,67103352950438941372235908),(1907,15436669071),(1908,8560329705974398263431),(1909,1477224662806241285),(1910,279807698139001511263187812377),(1912,3320796782121629925382),(1914,11437373172956055117849),(1915,117661570228361),(1917,9076870068535266394247),(1918,11437445230550093045801),(1919,37783101313563211451580452),(1921,2029371555881054167044),(1922,283760315320401964),(1923,4612122915424159850521),(1924,1391638675888308249),(1925,3800484172986658979881),(1926,1477237308465479748),(1928,12618009843414642122777),(1930,13577366650333441073200),(1932,218254735982601),(1933,3800434649884640452626),(1935,122060220833990),(1936,193520556802127),(1937,1040457422433755271),(1938,8302007711856162185352),(1940,1860043277261791294),(1941,3579096234046903074820),(1943,4990067043843388858160299040424104),(1945,4990067043843388858160299040415912),(1947,122060556394709),(1948,122060220833941),(1949,32644723813298474989297689),(1950,1031446924644491461),(1951,1040450275608510599),(1952,1040450275608535175),(1953,131957436039359),(1954,1139537714687090857),(1956,1612350795918647383),(1957,563010433473847383),(1958,1585329197751697495),(1959,3984951637365066612804),(1960,14228693133),(1961,343045504485541515915416519693293592166568),(1964,1531279404348096532),(1965,17531453733450004876681220),(1966,343045504485543991795495103969040855908520),(1967,1387177408666705956),(1968,1720442134777831503),(1969,15385039467769401614361),(1970,188023401308247),(1971,8191250689517230866567),(1972,10920936392636995239961),(1973,1477224662806372377),(1974,72544367733976960161341600),(1976,1711436585126060123),(1978,1711436585125765173),(1981,1720443784716410974),(1982,309519165997544756920166375479),(1983,1657386792661942317),(1986,180326282944580),(1987,30829748429675369062522886),(1989,116561924366483),(1992,1612356293946564646),(1996,1612345298024652847),(1997,116561924366473),(1998,126037453499358650271760469),(2000,10330568516986596392967),(2003,1878056575655624724),(2005,15101305038),(2008,10330361342607443001351),(2011,115461750888668854173417566),(2015,12544240880419607060505),(2019,1657386792527716423),(2025,1783487578738401321),(2026,1783494178157273166),(2027,16980353120),(2030,13208364209364596613161),(2032,4132331908230449242128),(2034,15237573608719084118071),(2036,1540278906819895303),(2037,13429734148748914294845),(2045,3763586205429203845164),(2047,1878099459092267090),(2048,1603338098971279396),(2049,13134644792563807584292),(2050,1040457421158785193),(2051,6494042131851214160008),(2055,79171347030041),(2059,13577312601638340788271),(2061,1477227411719389189),(2065,12618036865013211652115),(2067,1842018978516606982),(2069,11363685274753373192237),(2075,3505273233906270879750),(2076,100615448477828),(2084,4612194981814827728934),(2085,8892159402078050238597),(2089,74357830281905344559308966),(2090,8191142590481790320782),(2098,1085495068646375608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117412482cb1a91 0xf4c00486bd09ba 0x346430a84a70c6a 0x9417b866f0aee) (w 0x2be2e180df0626 0x18542538c711331 0x9417b866f1a06 0x3762e180df0626)) (q (w 0x3fc0f488eb0fe1 0xdf40ab8449013a 0x121c5de86150826 0x199c2b88c9d061e) (w 0x228407681a501ba 0x1f0c1898877015e 0x261c33785c306da 0x398c01284c50a4a))) (q (q (w 0x19c44e80911136 0x1fc2057c01b01be 0x55c04e80ff0782 0x121c0068bbd06fa) (w 0x228407681a5193a 0x166433385710aee 0x45c0ca409d8a4a 0x340c30a84a707a6)) (q (w 0x1b41b780af013a 0x226c2628e63130e 0x9417b866f0122 0x1884189887701be) (w 0x2274033801b0b86 0x2465fa84a880db 0xeb404ec53907a5 0x19c33786670122)))) (q (q (q (w 0x272048c06d097e 0x1b40488d030c2a 0x37c00d85c300ce 0x177c7e989f88037) (w 0xd2c38c8c591586 0x1f2441388551ace 0x3c7a033c5250f42 0x5c2036c3ad0a76)) (q (w 0x9417b866f0c36 0x6c43440918b7e 0x27622e8e8a8037 0x1754632857d0225) (w 0x18d437740af91ea 0x37e0a58c5281bb 0x6ac6738cdd066d 0x3ae07588868227))) (q (q (w 0x88208bce49110d 0x49e2788bcd06a6 0x52e22d8f3f08ed 0x20ec1b984f11345) (w 0x1494372882b1136 0x66a0a6c1090d26 0xa4c052415182ce 0xb7a052ce070c3a)) (q (w 0x367445641718dca 0x2bc453419590fa 0x3c443e088a1114a 0x170c34089191982) (w 0xd4c20a81951a06 0x390c1d9837d072a 0x199c22d848b05e6 0x3ec0b0866b089a))))) (q (q (q (q (w 0x941cd800b1846 0x2be74782570036 0x22844528c2b114d 0x149424a87c111ea) (w 0x227c43b80030212 0xd4c2e186811232 0x36cc1798e430542 0x584335844d0cce)) (q (w 0xbdc3378c2301f6 0x2bc12b801b004a 0x62a057ce8f0016 0x16fc05780050732) (w 0x39542758eb08337 0x228445288a71866 0x243447a84e310a6 0x12543e087c514c2))) (q (q (w 0xc09d81090a4a 0x66c1ea889f10ee 0x170c12b801b089a 0x32720cdc0250b7e) (w 0x2bc002819b01f2 0x19ac67c41dd8b7e 0x1afa10fc0f9193a 0x21dc08486e50e3e)) (q (w 0x23340c2819d0447 0xe641f785b7041e 0x3e464e848b0cce 0x6c012889f1982) (w 0x19bc057800504ae 0x9260578f4103ba 0x36e42c886bb01b9 0x35e424282e305d6)))) (q (q (q (w 0x3762bb866f0d1a 0x94e30a8c95185d 0x986335847b1c01 0x9e624582eb18a5) (w 0x1bbc1b082610da9 0x9e423d8269049a 0x198c335845d04a6 0x305c58c820f01ba)) (q (w 0x1a346bc82490aee 0x376057866f03ba 0x7765b48c9504f1 0x504107c06510ed) (w 0x4240c2819d0493 0x233482986ee84c3 0x12c3378d7904c2 0x11ec1e983ef0cce))) (q (q (w 0x351c3e487290276 0x7741be81951982 0x2bc1d883af08ba 0x95c22680dd0736) (w 0x62c0cd801b004a 0xbac62a40af983e 0x19f422e8247090a 0x13841d7804b192a)) (q (w 0x9e46658e8f0aee 0x3762df818716d2 0x305c6c8840f1b79 0x16fc27080dd1c32) (w 0x332c747866f0aee 0x367443b40dd815e 0x1a0470c839b113a 0x2d8c00d80250cde)))))) (q (q (q (q (q (w 0xdf41cc83cd07c6 0x3274245844d0cce 0x37466580f90066 0xce00280af04ae) (w 0x221a09dc3b10891 0x1a046cf40338066 0x102c206840f0b62 0x6bc200418b8cde)) (q (w 0x22942ea8b0710b6 0xf4c0c588771142 0x1174245850706fa 0x2c61180fb0cce) (w 0x3746658e8f0066 0x6c099851f114e 0xce44380af04ae 0x308c07d81611c85))) (q (q (w 0x374019821f015f 0x22b2019c88704ae 0xb8416340dd9982 0x18d44118643049a) (w 0x16f42bb85c30c2e 0x62e28e8f1e82c3 0x121c21d808d0d99 0x6740cf866710b6)) (q (w 0xc30a81711a06 0x95c00d887707a6 0x139c44f85c3004a 0x23246dc41718a16) (w 0x2c12582c308be 0xf4c30a8efb117e 0xbdc337887d0fea 0x15dc2e1801b004a)))) (q (q (q (w 0x346430a8160832b 0x360c3468171032a 0x142c12b866f0b86 0x3d3447b8c3282c3) (w 0x227c45288a71142 0x1b40b8c01b01ba 0x14540b08c7b07a6 0x142c28b80f90a06)) (q (w 0x221c12b803309ce 0x220c0a788808067 0x1234001887910fe 0x5860018876829f) (w 0x12344438195913e 0x221c12b85bf0337 0x5ec45041dd8036 0x226c01a88a7114a))) (q (q (w 0x6c0ee80dd113e 0x16fc019888704ae 0x2b0c7ea814482f7 0x3346cd839d0746) (w 0x19404d838301a6 0x6c0eec8a1089e 0x16fc01a8025114e 0x87e019889b114a)) (q (w 0x3572130c1b516c9 0xf240434269887e 0x2f54387871100f6 0x10cc0a08097012a) (w 0x34c43d087130e52 0x87429e88a680f7 0x67429a8ed101ea 0x7bc0f581bb00f6))))) (q (q (q (q (w 0x1d3c5538c1d18de 0x216c5df8d310f42 0x2284452802504ae 0x98203dc01b00ca) (w 0x2c82043c4391f56 0x139c7d58145089a 0x25e2ea8eb6812b 0x2d0c52a881d1f8d)) (q (w 0x1754328846b15d6 0x1fdc32b421d89ea 0x16ec78a42618afe 0x9e63cc881d15ba) (w 0x29541a980c913dd 0x15c413c8283840e 0x25404b821d04c2 0x1a0449885d50d26))) (q (q (w 0x229429f866f010e 0x7bc0f4807b00ca 0x31bc60e81bb1e06 0x16fc45082570036) (w 0xa0c3a38aa7004a 0x1a0429f8931012a 0x6c0ce807b010e 0x95c2df88a51142)) (q (w 0xa6c3138dc2843b 0x8745f18add1f8e 0x207442684ed09ea 0x1a4c14180970f32) (w 0x1a0449885d5012a 0x9412b819d010e 0x6c45088a50a7e 0x50a04bc5bf00f6)))) (q (q (q (w 0x1e640a0896f0756 0xa0a10ec0650e42 0x21c3408931012a 0x2284452853f04ae) (w 0x25c10e81b50b7e 0x226c53e889d00f6 0x6c0198599043e 0x5ec2df8025110e)) (q (w 0x108c7e383be810f 0x21da04ac81d0f32 0x21e4438257010e 0x15dc7ae89951185) (w 0x5ee0438d76812f 0x5ec0dac0731139 0xcc44d417b8066 0x7760ee88a4843b))) (q (q (w 0x119c62982e11b71 0x366c004870106fa 0x25c1cd84a7079e 0x7742bb8dc11eba) (w 0x1a3401282f7089e 0x5ec0c388a70cde 0xcc043887700ca 0x87400d888704ae)) (q (w 0xe4c629417b913a 0x1c0445f418783be 0xb0c2318db913c6 0x3a040c3800b1dca) (w 0x95c01282f704ba 0x7762bb8d950cde 0x1c04351824b117d 0x230c16183cf1b72))))))) (q (q (q (q (q (q (w 0xbdc6e085770016 0x3d4a10ec66f004a 0x77c0c38591079e 0x36540ee84a5043a) (w 0x15dc3778dc104ba 0x95c01282f70cde 0x1f422341dd9af2 0xba10ec80f02fa)) (q (w 0xfa403b818505ce 0x159c10e826907c6 0x14d47d58a5b0352 0x4cc01282f704ba) (w 0x19bc34682570036 0xa3c095800b000a 0x95c0ee814f113e 0x21c0bd866f0036))) (q (q (w 0xf4a017c8870066 0x974740807b04b6 0x227c43b889b14fa 0x6c01282f7029e) (w 0xbc12b81dd0cde 0x5ec44380870066 0x8ac3058dc6805f 0x66c00d4077995a)) (q (w 0x35e4374817b04ae 0x1ee043802f110e 0x37541e986c30149 0x11c73940a58aee) (w 0x59c5f6414f875a 0x290c00582eb05c2 0x30470c83d30762 0x227c68c8a41029e)))) (q (q (q (w 0xbc374807b0aee 0x21c3468d7902f6 0x95c01282f70cde 0x53444f402f910e) (w 0x1ee44388a701ba 0x652043c4050629 0x332c019807b091a 0x95c00d85c312f6)) (q (w 0x1ee0128887005e 0x18d441181df1da1 0x227c28e8d831a32 0x35cc71240c19996) (w 0xfac7a8889b114e 0x77c17582e7072e 0x180c31a8d0d1046 0x25ec06080b51a32))) (q (q (w 0x360c33785c30d1a 0x208c17580ba816b 0x360c3468d190c6a 0x1ec05a85c30cde) (w 0x227c0178033110e 0x5fa017c02f1996 0x9340628fab0352 0x16f433786150c2e)) (q (w 0x4cc2648b170616 0x15dc2df802f0036 0x15842874033910e 0x15dc01282f70cde) (w 0x314a03dc6ed0b7e 0x1417385911cb6 0xcbc03d84a70066 0x9417b866f162e))))) (q (q (q (q (w 0x13242df8577110e 0xce017801b0266 0x1ee2df857701bd 0xb846dc87011b81) (w 0x25c1e7846700f6 0x15dc19784a70012 0x19bc01282f70b7e 0x143417386d6812f)) (q (w 0x2f6a05aca430bee 0x2ee5ef86d30c36 0x2ec27e86c11ad5 0x314c68682e105ce) (w 0x25c72380b5072e 0xbdc2538009000a 0x16fc3378577004a 0x6d47ae4009865e))) (q (q (w 0x4cc26486830012 0x16fc197802f0036 0x19bc443802505ee 0x37047b68f5c8013) (w 0x1ba42b185550686 0x132401980091a36 0x4cc01282f70cde 0x16fc01788870036)) (q (w 0xba004c02f0562 0x2a5c55840338562 0xe8c1ce844f197a 0x171c01b89b8812f) (w 0x234201bc8870cde 0xf2a05ac1090a52 0x2f8c81380b50b72 0x1ee44db87f7108a)))) (q (q (q (w 0x351c7f4839d012e 0x26c22787990f82 0x366c4ab80968137 0xdc43b80650136) (w 0x6c012844f14fa 0x400c1a98b3e806f 0xe0c46c820714aa 0x8a401b889c812f)) (q (w 0x226c01980091142 0x227c25d889c8013 0xc143298c748067 0xd046e740378602) (w 0xe1c80281d51502 0x221a04dc5770b7a 0x1a0c59740b5919a 0xbc0ec80088177))) (q (q (w 0x3060dd8c1c8013 0x113474a40c58536 0x9400d81090012 0x2a141888b2a81bb) (w 0x2c343f480dd114a 0x1c7c392872911c6 0x132401281090282 0x2429f8d01005e)) (q (w 0x83c246801b0266 0x1c7c12440dd8036 0x374342822281bf 0x123426480f9004a) (w 0x14fc017801b0266 0x9206ec8870012 0x6c06e867f0dca 0x42406f8009005e)))))) (q (q (q (q (q (w 0x385206ec01b004a 0x3d3473484f309d6 0x2aec41587dd1036 0x9408485250dca) (w 0x2443b842f00ca 0x1d3c06240df8036 0x13ac4158e1500ce 0x5c42928abb09e6)) (q (w 0x1234004853f110e 0x6c03280250212 0x368a033c5bf0d4a 0x1822062c0c51446) (w 0x536291839d11ce 0x37c2df80671141 0x2bc2033c877114a 0x318c06040bb8176))) (q (q (w 0x385427586b28183 0x5341ed80c11e0a 0x1494415869300ca 0x23340b640c18212) (w 0x3464253861704a6 0x1f7406088a10aee 0x170c372883b0e8a 0x9417b866f00ce)) (q (w 0x229c43b819d01f2 0x4cc24684c90176 0x374443802f0a7e 0xa12033c01b0012) (w 0xff412386ef0136 0x19bc2e3832f1372 0x123426480bb01f2 0x2429f801b0266)))) (q (q (q (w 0x19c04dc887005e 0xb041a7835080cf 0x94c466824d08ba 0x16f468c84a70c2e) (w 0x19bc25b8cc10aee 0x221c00d802505ee 0x3062e18009005e 0x8c40a189c30db9)) (q (w 0x14740ce80c9034e 0x12cc3488b2d11fa 0x2334301866d069e 0x27d426b83d3185e) (w 0x221c2de824d0582 0xec40238d190c2e 0xbc00d81330992 0x9417b80090a7e))) (q (q (w 0x3762bb85c30cde 0x233406e866316f9 0x93403380c10582 0x346430b88870b7a) (w 0xd3c06340dd8012 0xa8424d84a10016 0xb044fa818701ba 0x9417b866f049a)) (q (w 0x221c2de85770b86 0x19c06084c909ae 0x14fc017801b0266 0x5840048d190c2e) (w 0x19c00d8009110e 0x180c510801a8183 0x2a0a063c0091a32 0x305442d80a5154a))))) (q (q (q (q (w 0x346452080c7053a 0x229400185770b7e 0x19bc05d84c910ee 0x14fc01788870266) (w 0x2401282f70036 0x1d642ed8ca4814b 0x258463c84f11256 0x226c30182990536)) (q (w 0x10bc68c80c70902 0xc0328693096e 0x21dc453889d114a 0x9400d802f110e) (w 0x304052c0a50012 0x3c1436f40c180ce 0x1abc35986030bc6 0xec449188450892))) (q (q (w 0x2c3d989b70412 0x32407a80e308ea 0x1d2063c693110e 0x412c1d882950116) (w 0x328c15286171c1a 0x13c406383fd0406 0x7f444d8a7d1142 0x9444e88a7096e)) (q (w 0x19c017801b0266 0x221c197866f160a 0x1d600480c10b8e 0x171c00582090275) (w 0x296c77484c881bb 0xda437740df81f2 0x14fc44382f50277 0x2b8c005414f8012)))) (q (q (q (w 0x90477b86ef0762 0xa1c30d8edb0b6e 0x5b606f83fd0406 0x132209dc13b05dd) (w 0x3e407a80e301ba 0xbc443801b0266 0x3ba2071c0090a7e 0xda452982ef0cd2)) (q (w 0x53c0db8bfd114e 0x221c4dc832f0012 0x229406085c70cde 0x227425b889b00ea) (w 0x65a0b8c02f00ce 0x5cc0bc8bf50836 0xda436a85191396 0x236c2e985d5114e))) (q (q (w 0x38c33085710c06 0x226c53e817101be 0x229445084b7085e 0xbc00d8133113a) (w 0x221c03380090a7e 0x19e03a80c10b8e 0x4cc2bb816d1a31 0x2429f802f0036)) (q (w 0x19bc44389b9065e 0x19c03a80c10b8e 0x106409585aa80cf 0xa4409d861d14b6) (w 0x1d633386690cc2 0x6dc6a88bfd114d 0x1d4071814f05de 0x19c004853f0cd2)))))))) (q (q (q (q (q (q (q (w 0x171c33789b9065e 0x12dc0fe88a11136 0x26c44e8887005e 0x5b46814075914a) (w 0xbc00d813300ea 0x26e419780090a7e 0x1d62e3866f110e 0x80c148904b01b9)) (q (w 0x2fbc27880c707fa 0x228403a8b05114e 0x12dc44d81fd14fa 0x240178025113a) (w 0x221c04d832f00ce 0x58203ac5c70cde 0x221c09984c9091a 0x1d4004853f005e))) (q (q (w 0x1494415409b8036 0x2ec6608109114e 0x3464060c09b096e 0xdbc004802f110e) (w 0x9400d807500ce 0x1dec46c8036818f 0x3143158827103a 0x2284453842f0baa)) (q (w 0x33040848877114a 0xbc04d84b70176 0x6c03a836f0012 0x221c0338603004a) (w 0x78c08480a4806f 0x64c0ce81a70462 0x106c20c804703d2 0x3d0c5a085050692)))) (q (q (q (w 0xa4401b857706f6 0x19c1b7866f018e 0x9417b801b00ea 0xdc2df80c0806f) (w 0xdbc004802f110e 0x9400d807500ce 0xf4c5968e60806f 0x2334160834913ea)) (q (w 0x346426b861706f6 0x3c1c001889d0aee 0x67443b879d114e 0xdbc00488870cde) (w 0x11e01282f70036 0x1dec39483d51771 0xb044fa885507a6 0xdec6008e250dbe))) (q (q (w 0x3464349889b0c06 0x229c25b84d70aee 0x21dc3ce889d0006 0x2401788870cde) (w 0x9417b801b06de 0x19c03a8037008e 0x1c7c35f88828007 0x3c1c2648e290176)) (q (w 0xc24681090a4a 0xdbc03a8037008e 0x6c099802500ce 0x2429f802f110e) (w 0x3c64656854c8007 0x255c08084290fbe 0x2abc5a68bcb12e2 0x31e401240098706))))) (q (q (q (q (w 0x32cc681402f8c06 0xb3401d889c806f 0x11e00d81330006 0x16fc2bb87c71a19) (w 0x8b4368821280cf 0xbdc20a861b1632 0x1d600182cd004a 0x1c844d287031135)) (q (w 0x544005409b856a 0x3a1a052c4a1093a 0x17144e940bb92ae 0x30602384b70dce) (w 0x38641498be10149 0x9347088e071e86 0x19bc7a28f2315ee 0x11c06085bf0aee))) (q (q (w 0x17dc79986bc814b 0xbdc33780a5000e 0x12dc00182cd004a 0x3042df8577008e) (w 0xbdc3378f2e800f 0x92c2df8577004a 0x12744e584e4814b 0x19bc230834f1c32)) (q (w 0x1c34f85bf0aee 0xb22062c0470182 0x1ec0eb800b08c6 0x29479180c507a6) (w 0x1e0608047000e 0x60a052ce2f08e5 0xa341268a4f02d2 0x71c1e680670bf2)))) (q (q (q (w 0x2c0eb8c531ea2 0x24458c8f2308c6 0x4cc25d8aa50b62 0x16fc2bb866f0036) (w 0xc1668047096e 0x35d2062c0c1000e 0x229442d80d5085e 0x346c54680a31136)) (q (w 0x227c06284e70d8e 0x314c1be8f510042 0xbdc231800b03ae 0x2c641e68067004a) (w 0x244791841b081e 0x4cc25d8aa50b62 0x16fc2bb866f0036 0xc16684b70182))) (q (q (w 0x2172048c047000e 0x4f40a080d5034e 0x65c3bc819d0e4e 0x12cc1a380ff0606) (w 0x1a7c048834f1b72 0xa3420c841b049a 0x2c642d885f903d2 0x1c1e68aa500ce)) (q (w 0x4cc33785770b7e 0x6c0128003056a 0x1e02384b70976 0x19e02384b71135) (w 0xda048c519150d 0x2fd41e98aa50c2a 0x12ec00d81330cde 0x36a201bc5c3096e)))))) (q (q (q (q (q (w 0x216c18187790e4e 0x105c63e80ff03d2 0x290404883d3006e 0x1b9c2e18047056a) (w 0xb3401282f7066a 0x6c0998b310006 0xde02384bb113e 0x24604c8ab3059d)) (q (w 0x4040828ac31e32 0x10bc15a88f300ee 0x35400484e909de 0x24602d809080ef) (w 0x17640e18b010c55 0x26611587550c16 0x1c9c029877914e9 0x1d045ea882f1182))) (q (q (w 0xdc41b980910132 0x2427784e900ee 0x2621780d5056a 0x29d42298fa70ee5) (w 0x1de3a08bd51586 0x2c7a04cc58312cd 0x3d8c5ea80770e42 0xdc41b98db70eaa)) (q (w 0x1de0e180d5056a 0x14c48d816f078d 0x3a7457540a3820a 0x236442a8f590dc6) (w 0x3063b9877b12ae 0x3b241e3879b1d51 0x301c1808a4d0272 0x10bc03b80a30182)))) (q (q (q (w 0xad406a80990012 0x29f44528099038a 0x3bc06a82b51142 0x71404c40098266) (w 0x19c01b800880ef 0x1a9402384b7000e 0x1664012801b0006 0x1de4393813e800f)) (q (w 0x12ec003889e806f 0x3440484007808e 0x3b5c09a8302808f 0x1d1c3a289a511da) (w 0x19e03282b5124e 0x1a2a048c1471dad 0xbdc3378d790bfa 0xb3400d8133004a))) (q (q (w 0x2272051c0070006 0xc166803b0296 0x226c003801b0266 0xc0c1be80a48183) (w 0x113407f8c5303d2 0x276473980751632 0x30406a82b5075a 0xcd47a285bf0aee)) (q (w 0xc166802505ee 0x6c099800716d2 0x11d42a18c0480eb 0x26c49189b70dba) (w 0x193422887650eda 0x1ec0db896712fa 0xad41be8f8b07aa 0x2ac30180d508d2))))) (q (q (q (q (w 0x8c7038be10016 0x30468c80751c32 0x3c8c2bb85bf0cde 0xb3401282f7066a) (w 0x6c0998b690006 0x399203dc00712f6 0x1aec1e98db9017e 0x118c03d8d0d0bee)) (q (w 0x381c0118be10016 0x19bc79180751c32 0x16fc68c857712f6 0x9417b8d85066a) (w 0x1c5b48003059a 0x1412011c01b0266 0x7a47c3807584de 0x8c44e407b8b32))) (q (q (w 0xc09982cd0076 0x166400440238036 0x25ec3528003004a 0x6c0608469000e) (w 0x23bc71540078046 0x1d544328bd50606 0x24c40514009856a 0x2dda003c0070d4a)) (q (w 0x23843b288ed0922 0x242011c2b50de2 0x3cda01dc0d100b2 0x16622d8b21196a) (w 0x116c25b806d0619 0x327407282c480db 0x26e036845b096e 0x3852051c007114d)))) (q (q (q (w 0x11d479084d106fe 0x1f944b086df1be2 0x1d943b68923136e 0x1a4c55c81b705b2) (w 0x34643018e7d06ae 0x9415a85770b7e 0xc00d84f101aa 0x14841b98ed8814b)) (q (w 0x3c844b086df0d5e 0x9468186030d26 0x38545ea891a817f 0x1ec42f084510456) (w 0x1dec3498f210d5e 0x26dc42289570fbe 0x25f40e182b5059e 0x35455787bd0e16))) (q (q (w 0x2fc2b880c189e2 0x255c3ef87b31246 0x25f40e189b7108a 0x1ef438588e106aa) (w 0x6c27880d5155e 0x4c42e38003004a 0x4cc23480a51142 0x29605180030036)) (q (w 0x2c05c899f1889 0x2da44ec83351e46 0x1b404d85770b7e 0xbdc44d84b708b6) (w 0xb3400d8133004a 0x242036c0a50006 0x12ec665409180ca 0x1cc40d18bf88137))))))) (q (q (q (q (q (q (w 0x13b43a983cb1a62 0x254390879909ea 0x29f42ea826304ce 0x26c450889b114a) (w 0x1c453801b004a 0x14d402c409b8006 0x16644f84bb0136 0x26e12f8c450015)) (q (w 0xcd44fe85350185 0x9417b84bb16d2 0x6c0998003059a 0x26a052c89b0d26) (w 0x2da419a80a50a16 0x16fc44f84bb1b2a 0x1b445380590aee 0x6c099802505ee))) (q (q (w 0x22740038003059a 0x1ac44ed8d4a80b3 0x1c7c01e899080db 0x41402981411532) (w 0x18cc13a87588137 0x138c71a8f750c56 0x1dcc3bb89a511ea 0x2a7c03c40a58baa)) (q (w 0x11c08487ed0e96 0xef463240b9856a 0x1cfc53a8773014a 0x4f402986f50dfa) (w 0xad402385d50282 0x193434a8b96817f 0x319471a89210702 0x1c8438f89a511ea)))) (q (q (q (w 0x32c05f40c38baa 0x2e408480c3027a 0xc0c13b8f86817f 0x23c409e871f11da) (w 0x615a80010196 0x125c74e842308f1 0x3b241d18fe90136 0xc0c5e982771ee2)) (q (w 0x23d447688e31dea 0x424390871f11b2 0x2e415a80470baa 0x29446c8b668137) (w 0x1bf439f8a750ee6 0x4f402982d30dea 0xd54000809b0282 0x11c05c80bf06ae))) (q (q (w 0x16408482b50b32 0x175400180250036 0x130419a8b688003 0x6c099802505ee) (w 0x141204dc003059a 0x1c0028d89048e 0x16fc2538003059a 0x19bc2bb8059091a)) (q (w 0x2532052c02505ee 0x942e386e50a4a 0x124a05cc0590036 0x50409e8a8509e6) (w 0xc0c3bc87270fca 0x21e468c80a503d2 0x351445e80b910fe 0x42400182b5085e))))) (q (q (q (q (w 0x1640008621004a 0x35448240a58036 0x16fc04d88790173 0x19bc43f887d0aee) (w 0x1640848003056a 0x2e204dc0250036 0x1c5a05cc109056a 0x248c6a5802f06ae)) (q (w 0x4f4390871f134a 0xc453a873f0dea 0x7a413b89e90b66 0x19bc2cc8ef50606) (w 0x4242468003056a 0x171c012801b00b2 0x1d43aa40bf8aee 0xe6c01784970292))) (q (q (w 0x171c2bb8b190b66 0x29843b988f50cde 0x32c561877b10aa 0x3c0a08053027a) (w 0x26c05f87790e4e 0xc3108001014a 0x6c02c80250212 0xbe2608dac801f)) (q (w 0x227c44d825f1072 0x4f4064800f0412 0x2e405f87790e4e 0x16401281090cde) (w 0x29404d85c70036 0x22842bb80030002 0x134c37d400f8002 0x6f41dd883508ae)))) (q (q (q (w 0x1d64442872f1596 0xc0c0f588e30eaa 0x1d615a810911da 0x15d45eb8e5109ed) (w 0x2b0c37e86ff0fa6 0x6f435985db0196 0x1a5c75a8f751522 0x204c03a83551ebe)) (q (w 0x23d447687e905aa 0x1c8438f8729134a 0x400780650282 0x16408482b50b32) (w 0x600180250036 0x1154595839d1dc5 0x1e3c7f2838d07ae 0x32c37e85f50aea))) (q (q (w 0x352c0de86b30bb6 0x3d7c34b8eb51eea 0xb54409807506aa 0x269447a88ed161a) (w 0xad4390871f0e4a 0xdc477a400f80ca 0x1d4469e409b91da 0x2960a684eb1656)) (q (w 0x1bf424a85751b01 0x13dc1d1845517ca 0x1acc3c787d107ae 0x2aa431482268173) (w 0x2e42fa83a303de 0x3dd435985db014a 0x26c41d87450f2e 0x19415a83550d2e)))))) (q (q (q (q (q (w 0x34406581091c56 0xf5a04dc00f1672 0x3f4c3c68ac30746 0x21943a28797044e) (w 0xb5203ac06500ea 0x29614d81b91e12 0x34471580cb00e9 0x294007809b1672)) (q (w 0x942cc82b50212 0x3e00180590036 0x13ac4c58a031b49 0xf6c1b8884f0292) (w 0x395441d87dd0a92 0x1b942928f0706e6 0x3464301842f0d26 0x16401280030b7e))) (q (q (w 0x27a203ac8a10036 0xdcc7fd409b8062 0x2dd43d8835706aa 0x35422788c70046) (w 0x1a4c08482b50b32 0xa445c08a948173 0x14141cd8049008a 0x82477d807b1632)) (q (w 0x142c622800b0062 0x94337835706aa 0x15dc02c80030036 0x130443b825f0b7e) (w 0x164451a8772817f 0x30e0f4822d0606 0x14740db8b771b5d 0x91c148819918aa)))) (q (q (q (w 0x16cc4f48049008a 0x2fc0618b190a0a 0x2e444d84c116d2 0x19bc44f88770d26) (w 0x4242468007056a 0x6c02c8003004a 0x1d445085bf0aee 0x40ce8621001e)) (q (w 0x1641278002801f 0x13b41ab8b96808b 0x51401187b309ea 0x8e06a844f1eb2) (w 0x6c012866f1136 0x1d6007800300b2 0x2ddc017849116f5 0x20ec064877b11c6))) (q (q (w 0x19bc615806d108e 0x3c2ea8109056a 0x6c00180590d26 0x26c03d402f804a) (w 0x164246866f03d2 0x140f3833280f7 0x91c125861b1dee 0x14142db85b313d2)) (q (w 0x123400182cd0cde 0x2504698409b80b2 0x464005885b01ee 0x1ddc586809b0412) (w 0x142c622807b0606 0xbc1a9835706aa 0x11444f80750982 0x940848003056a))))) (q (q (q (q (w 0x164000819d0c42 0xbe007857b0036 0x8c43c84c11401 0x4cc01282f70cde) (w 0x16400182cd0036 0xc1a011c02f001e 0x8c43e842f0e0a 0x164246801b005e)) (q (w 0x34e2011c00f0baa 0xdcc7c3898b0746 0xc0c71a8f751866 0x100c54e88431dea) (w 0x1fdc22a877b0e16 0x9843fd87f10ff2 0x175408482b50afe 0xdf4697402f8d26))) (q (q (w 0x6c0128599005e 0x199c00780590006 0x3cec44d80230ae2 0x3c2ea80230ae2) (w 0x227c00d800300b2 0x21da011c00f008a 0x8e011802f8b8e 0x2441aa80cb10c9)) (q (w 0x1fb403380a50076 0x42415a800f0046 0xc012801b00b2 0x600388a70002) (w 0x1d544428a631069 0xb5459c80d10212 0xc15a871f0eca 0x28c00d8059004a)))) (q (q (q (w 0x22ec01d83c0801f 0x3c37285c30b7e 0x408482b50b32 0x3c1c1b983710a4a) (w 0x6c051800300b2 0x298c53a400f804a 0x42402d8053106a 0x180c1fb8c5e8047)) (q (w 0x2a5472a8bb703d2 0x298401883a310a6 0x1d6c3aa88351586 0xdc4084848d0b32) (w 0x20ec1ed8f0706e6 0x1b943ee85250d26 0x1ac201dc0d10196 0x4fa022c3572056))) (q (q (w 0x4242cc803b0046 0x1cfc3aa871f0a4a 0x20ec3b280450e2e 0xdcc15a86930dca) (w 0x3c0178f0706e2 0x16400d80250006 0x314a007c0a30002 0x2241d98d1b19b2)) (q (w 0x29c30a8f5104d6 0x110c32386490152 0x6c43c885d055e 0x385c02c848d000e) (w 0x1e027866f0dda 0xdc41b983571f0d 0x1db477a830311c2 0x67400388c70ef2))))))))) (q (q (q (q (q (q (q (q (w 0x2ce409f813d00a6 0x9408482b50b32 0x28c00d80590006 0x385c00d8003023a) (w 0x13fa003c66f0dda 0x3d644688fe90a56 0x238c44d80d5089e 0x1c390871f12ae)) (q (w 0xc2cc86ed1c2e 0x1a4c00d80250212 0x227c02c866f0146 0xe00088a5001e) (w 0x400185c31149 0xe4928c2a8003 0xf6452840079ef6 0x15b2007c62d0c66))) (q (q (w 0x142c622401b8366 0x118c09284ac8047 0xbe3388b22804b 0x3dea01dcc950905) (w 0x176c6dd405394be 0x1cf42c440598baa 0x9fa03ac6fd00cf 0x7146e4407b8a2a)) (q (w 0x33a474340918716 0x193452b409b8ca2 0x16c068813e8147 0xe4468483d2814b) (w 0x69c4d0807d18ba 0x2fe07c88868173 0x221a061c5331d09 0xb0c44340c5846a)))) (q (q (q (w 0x3761958cd6818f 0x2afa06fcaa1110d 0x221a071c7bd108e 0x73444340f986ca) (w 0x47617688868233 0x221a098c2f1110d 0x3cc443413985de 0x4ee179888681e7)) (q (w 0x221a0a2c2f5110d 0x39c44340f581ea 0x51e174888681cf 0x221a07dc0fb110d) (w 0xc8c443414b83a6 0x53e15f8886829b 0x221a0a8c2c1110d 0x754443416186be))) (q (q (w 0x5b60ed888682d3 0xcd20b7c1df110d 0xb340f04171859a 0x5e60c6888682e7) (w 0x221a0bdca3b110d 0x23c443417f8fae 0x60e5858886811f 0x221a0c3ca59110d)) (q (w 0x2d5c443418d9732 0x65e5c28886832b 0x221a0cdcb8b110d 0x2fbc44341bb9842) (w 0x7363d18886838b 0x221a0e9cbb3110d 0x1dbc44341d594b6 0x77669f888683b7))))) (q (q (q (q (w 0x221a0efc4b9110d 0x36444341e19ca6 0x78e5b6888681b3 0x221a0f3cae3110d) (w 0x170444341eb958a 0x7f65cf888683df 0x221a101ccfd110d 0x275c443420786ce)) (q (w 0x83e72188868413 0x221a109c325110d 0x3584443421d9ce2 0x88e7ce8886843f) (w 0x221a089c113110d 0x2bc4434127824e 0x25e04b8886815f 0x2a2116cc1f110d))) (q (q (w 0x4147d842318882 0x1b7c04388ce846b 0x6e416e40878d26 0x31fc4d7898a8493) (w 0xc0c3df8f5a8497 0x19442d1424f856a 0xdc181425388e2 0x95e0688bb0806f)) (q (w 0x6e45268371049d 0x1bcc7b4824f837a 0x96e3b2876b11da 0x9760a881610275) (w 0x97e25a845b0075 0x3a92133c19b0b25 0x355c3ee42698986 0x9e677186b284d7)))) (q (q (q (w 0x2eb2141c035114d 0x4c2142c8a114fa 0x255c3d442878cbe 0xa1c48f428d934a) (w 0xc483428f930e 0x292c4018f908007 0x19742c542918eee 0x1754435428f851e)) (q (w 0xa863fb90008527 0xa460f882911df9 0x1f6a15fcaeb1f7d 0x6e40de86530c02) (w 0x405a160c2dd05ae 0x1244bc42c38532 0x36840288c3c8093 0x238c292896a80a3))) (q (q (w 0x5b409d42c59246 0x876339821c858f 0x3544126816d02f1 0x35420b6cad1031a) (w 0x3edc327835311be 0x108c315418d8dba 0xbc5a583b48593 0x3e42017c6710976)) (q (w 0xba138cc3504e2 0x37ca017c00107a2 0x350c74342cb9f32 0xb466a887cc859b) (w 0x4e39489570025 0x146a09dcaef0275 0xb7e302864d1c9e 0x1a443258cdb0da9)))))) (q (q (q (q (q (w 0xb8e356847485c3 0x169a173c50d134d 0x93c4be42e99932 0x1b4c4108992849f) (w 0x3f72175c5091152 0xa843dc42ed8742 0x2932150caaf0706 0xdcc476892304f6)) (q (w 0x2e607b80b884f7 0x4bc10583791bc5 0x7600e8a268417 0x6f41608bd10ead) (w 0xb7432982b70572 0x4142fa41bd85ae 0x1b9c69a42b78202 0xcb45f586308573))) (q (q (w 0x28c20e42c1886a 0xb764c186de8147 0xbbe0e990390189 0x21da121c24310ed) (w 0x19ac09c416982d2 0xbce61d8c1a85e3 0x12ba078c38301e1 0x47c0ad804305e2)) (q (w 0x56e3328138823f 0x2a178c7bb10ed 0x7e679815f003e 0x3f72035c06b10ed) (w 0xbd63028f7b1612 0x258a078c1bf01e1 0x386c00b87f1137e 0x408a8ce4802f)))) (q (q (q (w 0x3b41344115897e 0x8fe11f887684d3 0x3dd40a482cb120d 0x206c47a89bf1246) (w 0x18ac27984eb103a 0x1a4c2ea8573197e 0x32fa165c605085e 0x2042180c5db09e6)) (q (w 0x1bac17343058102 0xc1e33c8ddc85cf 0x372185c00114dd 0x184444440dd8ce6) (w 0xc462918a10861b 0x9c2048c0d70121 0x6c4106427184ea 0x2b843538de68363))) (q (q (w 0x21dc00a8573127a 0x1f144018b0d1c26 0x1f0446c90011292 0xe0c141844f1d32) (w 0x8362e78876802b 0x21da13ac2a910ed 0x73c43b42a98556 0x46608c8876839f)) (q (w 0x21da155c5cd10ed 0xca443b43138b96 0xabe15788768633 0x21da152c2a510ed) (w 0x1c443b42a38546 0x1be037887680e3 0x21da034c06910ed 0x53443b414b8296))))) (q (q (q (q (w 0x7fe0ff8876829b 0x21da100c20110ed 0x75c43b41d183a2 0x8de11b887683af) (w 0x21da102c20510ed 0x8ec43b4323956a 0x90612088768477 0x85211ec23d10ed)) (q (w 0x8640f242158432 0x5ce10c817283cb 0x5c2192c2190ba1 0x24b434641718432) (w 0x38f210cc671097e 0xc9e2b98ba91382 0x2b0411082d3155d 0x8861c184f112ae))) (q (q (w 0x24b410684c720c9 0x2b841718f628653 0x23644ab80d50706 0xcb6084801485c7) (w 0xb62197c6ed161d 0x46068813f0022 0x8c2198c2050015 0x355437e4231855e)) (q (w 0x445143339c1e 0xaa4152824c866b 0x214c4028b5c866f 0x2cec01783d28683) (w 0xd0e25d86ed1b16 0x38ca061c4bb0185 0x181c164434788b6 0xd261518b608593)))) (q (q (q (w 0x188c15a84d11051 0x9dc01e81f907fe 0x241c57a85a30b42 0xd5c49189bf0c0a) (w 0x272201ec6a906aa 0x4840ae815919c2 0xaac10c41f994ee 0x117c06e800a8433)) (q (w 0xabc12140dd8cd6 0xd2e1ca8a2684ef 0x26fc49182df1051 0x62e1cd818a85bf) (w 0x1ee5fa838f00f5 0x122428e81e9192d 0x18144df89231336 0x12ac7738198869f))) (q (q (w 0xbce1798efc86a3 0x247c079828f0d1d 0x5a40f0428f930e 0x84c06e858a86bf) (w 0x83206ec21d01e6 0x84e75d8cdf02e2 0x82a182c4410609 0xfac1f685f31dba)) (q (w 0x116c0028dd70732 0xd863738ebb0b92 0x338c021c0431a29 0xd96338800108b6) (w 0x10a00ec0210039 0xaac1af403f807e 0x57403589e48087 0x85c11f415982b2))))))) (q (q (q (q (q (q (w 0x215c120415d8486 0x36a10bc317063a 0x36e4df8a9d0d6a 0xf2a11fc35517f5) (w 0x188c2ed8f5f1cbe 0x9963fb82648483 0x2fc21afc20d1bd1 0x1bc13b436780d2)) (q (w 0xea44458fa084ef 0x70c2c04369820e 0xd5c2f18b1d0bc6 0x400435a8c3886db) (w 0x90a1bdc57315c2 0x804020824d0232 0x46629988368083 0x6a016c02d02e5))) (q (q (w 0x10411d401b886e 0x8ee176886e8083 0x195422a82571a41 0x139c5f342ed918a) (w 0x1fc13a826c8703 0x7442c8438783a2 0x1c4005438d8bf2 0x73c198406b80d6)) (q (w 0x4bc1044071842e 0xf4a097c14d040a 0x1ab4653414d811a 0xe1a0e7c4eb09e6) (w 0xe2474d42058bf2 0x13b4356800e8413 0xdf4334813a801f 0x111209dc5970b22)))) (q (q (q (w 0x2a4208826d07ce 0x88445340a980fe 0xe0c13142179142 0x57c088806a8443) (w 0x5460a8811c8223 0x17a20afc3a513e5 0x40403c426394a2 0x3f4a03cce2b154e)) (q (w 0x1e6715807917aa 0x71a07cc0f9058d 0x114c4144197832e 0x1ce475041c7857a) (w 0x4de61b82b7026e 0xb52136c0551de1 0xd4c58842bd856a 0xcc61aa8c30858f))) (q (q (w 0xbb21c4c6b90d5d 0x2a176c0650c12 0xe4e034839180de 0x1a403789b102f9) (w 0xabc6e885150102 0x2c040836682fb 0xed205cc0b907a6 0x8c21cbcee71ece)) (q (w 0x8c642d8c150102 0x10bc73481cf0379 0x53405341cf847e 0xf4a1ccc1a71ba2) (w 0xabc6e883990876 0xe7626587528733 0x29041e9853b1bb5 0x271a1d1c5f70bf2))))) (q (q (q (q (w 0xf4a183c2b3060e 0x64429d817517b2 0xdac1bc808b1bb6 0x29040d3812d149e) (w 0x1c3429d87d482eb 0x69c096843b011a 0x8540258cce8323 0xefc13683c48097)) (q (w 0x1540f98224842b 0xb5c6e582d884db 0x98e7bf82628757 0x63638589230319) (w 0x1edc3f487dd0ba6 0x181429384270a9e 0xebe0d38398875b 0x371a03bc38b00ed))) (q (q (w 0xe2e29384210c1e 0x1e643ff87f706f5 0xe0c16b89cd0ed6 0x20bc1678bd486f7) (w 0x35415a87290e16 0x18646e983d2859f 0xec632486410cc2 0x1a221d9c20d1d75)) (q (w 0xc6434743b58556 0xef66458ae88777 0x48425f832b03f1 0x365c016858e83f3) (w 0x11da016cccd0cc2 0xb21b0c4b706c2 0xb637385c90bd6 0x1bb44d5802f10b1)))) (q (q (q (w 0x198c67d43bf8186 0x4b46ed84ad06d6 0x198c025831c8783 0xa2c1b5862f17ba) (w 0x41d181a715ae 0x812025c12d0ce2 0x134005420586d6 0x279c053807d0816)) (q (w 0x6640b383931096 0x22c15181a70326 0x2c0eb823c809b 0x134092812b0726) (w 0x2a2053c2ab0546 0x59c1c9800b0052 0x69c3c0818106ce 0x1fc13a836b048e))) (q (q (w 0x24ec21186228053 0x56203fc6050b5a 0x12fc49681a50236 0x2a4c3408dd28153) (w 0x199c4ee8deb18c2 0x4b44b48e810956 0x159c2b486710002 0xef2092c5350976)) (q (w 0x2f2418b838d03fe 0x1241058e2c82cf 0x12ac331866b1aca 0x14d40968565095a) (w 0x1ba425d86710002 0x155c0358cec8093 0x353c6f280e10016 0x19c422d8f37122e)))))) (q (q (q (q (q (w 0x84a035c92d097e 0x3ba070c89b06c2 0x17241d980e108d2 0xb5436c41819d76) (w 0x248c11f83070dba 0xf0c3d087970e16 0xd32105c69300ca 0xe6c105820d0632)) (q (w 0x227c45388691146 0xdf40008bcf1a82 0x366448b80c904fe 0x139c6a78c450016) (w 0xc22105c45b0ce2 0x39e41188431033e 0xad479e8bf51142 0x227c43488a3111a))) (q (q (w 0xfc1be851d0002 0x324005820b0ce2 0x9fc48b8d4f188a 0x226c28e84e708b6) (w 0x13c4453403f8302 0x60401f820b913e 0x60601680ee807f 0x19846e9837b1141)) (q (w 0x26a4367864906a6 0x223415a8bf50be2 0x8341af82a50632 0x3542f982470302) (w 0x21a445184e909de 0x4273889f1136 0x1b9c31086a50ce2 0x226a109c03f096e)))) (q (q (q (w 0x12dc10982318416 0x17ac1d8403f807e 0x1ca476f4213999a 0x2b8413087fb15d6) (w 0x1a6c1e985d307ee 0xd4c6db89a90dae 0x15cc03b837b0132 0x29041098a7d1142)) (q (w 0xa9418c888d056a 0x9bc0c0820d06be 0x13bc06a85f3048e 0x226c43488a309d2) (w 0x19c400084e7113e 0x3cdc37386210d4a 0x96a0c0c4e7007e 0x604118425b83e2))) (q (q (w 0xfe273803f1e6e 0x34541cd87670681 0xdf428e842f1d96 0x22944518181913e) (w 0x9fc79b86710002 0x12dc273845b1a9e 0x2a7457e4261807e 0x63440d42758682)) (q (w 0x9d41cf8eaf104e 0x18143528bf50bee 0x63628e857b085e 0x1edc4da83ad1d59) (w 0x9d621786050d4a 0xf8c04f82370b2d 0x32341a4808b0546 0x67c42d82050102))))) (q (q (q (q (w 0x2fd42fb8275033a 0x14740c682ab05e2 0x15ec00088a30ce2 0x12ac1cd8b9a846f) (w 0xf04096885b1782 0xdcc1d5428b914a 0x223415a825b0522 0x1a94032828b05ab)) (q (w 0x2fe2145c8a50c0a 0xeb46fc8eaf17d6 0x13bc27486a509ce 0xd02183c42f0c0a) (w 0xa2402643098f3e 0x3b9c05b804d8332 0x2820ccc0010956 0x612050cee71aca))) (q (q (w 0x199c01585910d92 0x75c05084a916b2 0x664765812b00fa 0x6740cf885b0726) (w 0xc644468025060e 0xa2c15582f10d0e 0x19c4273857b046e 0x13a400088a3114a)) (q (w 0xae44f80d509de 0x16c3ef8957057d 0x32142a7839f074a 0xc5a0c2c42f15da) (w 0x3a2464583bd03fe 0x7fe33882f70632 0x27c6b280bd0725 0xa8c045834906ce)))) (q (q (q (w 0x2fd40148081191a 0x6140ce819f10b6 0x229444f86710a3a 0xe0205ec0011146) (w 0x4b412384ad0cc6 0xafa11bc67103fe 0xb3c03b86770f7a 0x32b411b888d056a)) (q (w 0x35427781850a4e 0x10bc2b988db0ba6 0xa2600088a30c0a 0x22c03e841113cd) (w 0xe4c6468ecb0546 0x216c01280290332 0xa240ce819f046e 0x15cc46d85d3017a))) (q (q (w 0xac53e88a101de 0x21a433884e7085e 0x4451860509de 0xae44d889f114a) (w 0x229442d8bc10581 0x1a0c1238934817b 0x2f416a804b1bb6 0x181406a86a5031a)) (q (w 0x12e00088a51146 0x63c0c4836b0109 0x19c45fa816703fe 0x3aba042c3190556) (w 0x6dc1cf897d1296 0xf8c02785970612 0xa8c0458349013e 0x216c1028081191a)))))))) (q (q (q (q (q (w 0x223413a819d033e 0x127c5fa80850bee 0x228c30286a50a3a 0xaac2bd842f0002) (w 0xe343308380810b 0x59c0ff83790bf2 0xc641558671025a 0x22c82a80a6817b)) (q (w 0x2dc2fb814c814f 0x81452080a7191a 0x24d41519006814f 0x1f4037815d0d06) (w 0x29c765812b03ae 0xc1c0ce819f10b6 0xaac04280bd111a 0x228c273857b0096))) (q (q (w 0x229400084ef09d2 0xe945d1404b913e 0xe4c18480ab073e 0xad404f8077009e) (w 0x323444682a30116 0x216c014808103fe 0x2fd40c2819d033e 0x35427784e70a3a)) (q (w 0x10bc2b988db0ba6 0x44518605113e 0x32c43cb4081914a 0xc6c0308b8906de) (w 0xe045ee885b0d22 0x4b4123836b0052 0x19c4273831903fe 0x445288a30c0a)))) (q (q (q (w 0x3b3c16787bc810b 0x61433b83ad195a 0x1814217857311b6 0x29e06a82b500ee) (w 0x13604581a70099 0x3b2c03e806f013d 0x3234151808b009a 0x29c8078029034e)) (q (w 0x139c0408085111a 0x15cc46d85d309de 0x228c302889f085e 0x228407788a50002) (w 0x21a4015804b14fa 0x26ec5bf40299136 0xc94343402b83f6 0x181416e404b8ce2))) (q (q (w 0xfc1308028809b 0x34940e7895a8053 0x1c2c46c880109c6 0x2154426884f10a2) (w 0x14741be80c915ea 0x3cdc13f89171512 0x228c11886ef0d26 0x139c44f88a7114a)) (q (w 0x1c2c1d540818002 0x371c3f48373010b 0x98a04fc2b50a9e 0x248c271827318f2) (w 0x1d943b588ed137e 0xd5c12440a78c0a 0x21c69b83c48157 0x1e24211839f06ea))))) (q (q (q (q (w 0x6f2043c2451316 0x1d3c4df8827001e 0xa640f68aa70e8a 0x13b411f80ab010e) (w 0xf12007c06509ea 0xe7c204829f0126 0x1c544c5875f0846 0x282c428860500fe)) (q (w 0x20f203fcf7b109e 0x21e2ee81491d26 0x1c2c043823f00fd 0x1a4c3028f7b10aa) (w 0x20203fc6931daa 0x3852014c03f0052 0xfe54888f106ae 0x23d447680451951))) (q (q (w 0x504390871f134a 0x2f5401f80cb1e32 0x8ac15a8693008e 0x14bc299825e807f) (w 0x21e39d85888103 0xd5c41387550e16 0x1a4c036862b06aa 0x282c7c2406d81aa)) (q (w 0x18ac036881f070a 0x24e1c28eea80db 0x13347ee839f0a59 0x299c3bb83b91006) (w 0x1d541228bd50fb2 0xa4415e825706e2 0xad40f88ed504b6 0x3a05bc6050d26)))) (q (q (w 0x3e06a8721134a 0x14fc45389311359 0x53601480bd8976 0xb5c2b882df0ec9) (w 0x1b41e986ad1ba6 0xc542b383f70846 0xad403f8ed50352 0xaac1788319111a)) (w 0x19c429f848d0af6 0x445186050976 0x35427a84ed0d26 0x1b62738f371136))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,4612194981816908103740),(3,4612194981816908365884),(4,14124223971161167232287898738071060484),(7,3133424860354447786981211172752621214722498585),(8,93097618525725993520513029),(9,8783315828182367449669981842907156),(10,463926292795531286),(11,3800484189479467655209),(13,77380144799411771631329433),(14,972895731307323525),(15,65288783404191010264350866),(17,123709555384467),(18,1108007568621101203),(20,1008924524232286261),(21,633901772789236644766502264873),(22,76473450452714095794102313),(23,15101288663),(25,14563410006),(26,16979255381),(27,16624574865259053319356424),(28,37782732347153240864514110),(29,69219120722233432773116110),(30,8376944685474137488404924212879400),(31,2535551291548103425517402961739801),(32,574460400068223070638363279400),(33,1031441422924283944),(34,114859316620756203868667949),(35,3726481021159518445573),(36,1139534415548571831),(37,77380107928444920884027433),(38,4501514520123564228670),(40,123622995624119417853706265),(41,37783101291041914310328400),(43,62129319952471),(44,812186593374793230411278975046),(47,33853723433382603550695449),(51,8194856081165756330109406619574276),(52,79723788034088),(53,8302025743299115163688),(54,311736037140195822143550819159850139058201),(55,79723788017704),(56,40878466845031459475914359228731555880),(57,16980279383),(58,51177306289146057637908343973335842820),(59,3726625137998069661701),(60,3300891426404963232919133374125981936946192388),(61,125909048418517),(64,8449622218285445210325),(65,1108013065977659545),(66,130870795049569805069041684),(67,8052879213940194637141775860572164),(71,140753059110964),(72,3726683702385613094917),(73,1477227412390617093),(74,1873559574641500228),(75,126037305659656299185086516),(76,30528513198035832360173588),(77,7261944471489966918130406250414086),(78,120411020501140),(79,2515291166981369390088762165559316),(80,69520577152638178315796614),(81,33249039131141550169653268),(82,1261037034399776773),(83,51343946635788810806147318684878037042),(84,14429659176),(85,11363757328498583478292),(86,495449840583925815),(87,8117540287062052216884),(88,12544200348019135275027),(89,126033542186047456325828627),(90,12685000756),(91,20771479601469188896820716603745574937),(92,4422097672195857611697584438648872),(93,15384998935373962969094),(94,15101255804),(95,14295408692),(96,309515538814289072455305043993),(97,1085491220020125903),(98,104465886789684),(99,12013690932),(108,74659729681894428019818548),(109,4784072012326248819193897434616068678057246724),(110,7969952807178738892852),(111,103366375022644),(112,76473450394164550517293109),(113,15938549880221713530900),(115,117107988783156),(117,10268876852),(119,1026937273473998889),(120,30528956027997584833716241),(121,117108257234996),(122,10000310324),(124,1031422182813761588),(125,117107988668468),(126,158883322904620),(135,53332153114679),(136,65288783381669163702583336),(137,7969822186296535294004),(138,14429659283),(139,9298240000219914903604),(140,77380144799410672119767247),(142,846777896962129972),(143,4990007617581981817374267178803252),(146,8449622216635841962144),(147,1032497607963850357529677168692),(151,968374534258720808),(152,828760198978109492),(155,6003840847313400187296660272111637),(156,846777896961998900),(157,6896603643066257636832965005320244),(162,846777896022474804),(163,103916265185332),(164,14020088513050473570349),(165,90718635196456),(166,968357491090628661),(167,12282388532),(168,846779546632224820),(169,16980516916),(170,116554742816823),(172,7969822190145161576488),(173,1130506872912248884),(175,12101573075742717452295),(176,12685107252),(180,125905154768936),(182,76473634920136141930938420),(183,125905155432500),(184,833265996822650921),(185,774709854475821097),(186,9335137987017414467729),(188,103366375276596),(189,100616321007668),(190,72845639868082702519509032),(191,1108013066782711860),(192,40878304682323928514565150594843943015),(193,828760199582089268),(195,9076626847211917049908),(197,118211794952263),(200,1085485721589309585),(202,65288783462737805420044340),(203,574473397053855650222317936692),(205,1022418281489924148),(216,7969682573058819375249),(218,16980295892),(221,1139529467276443700),(226,14429610036),(227,15237560097920403300371),(230,959367887646474292),(232,125905692565544),(233,104465886666804),(234,10000318516),(236,14564368480),(237,1031425482019938356),(238,1031425481684066356),(239,990910129816936500),(240,1044952222545420340),(241,1139511871801598004),(242,1026915284114505769),(243,139100570148916),(245,8560320691626237272116),(247,127557778481204),(252,118209782218905),(253,3984960646211910934569),(254,8412674679791175106612),(255,118209782317096),(256,96218475716648),(257,8892375604550803234868),(258,1139536611417137192),(259,8449568153646620778548),(260,13134590742771008184397),(261,138553498247253),(262,16175145000),(263,950360687451996212),(264,1540284404982276118),(265,5192923329041046983426479872147631),(266,812115869738457612876721233938),(267,15385719589930699235381),(268,125908511039528),(269,4612194981816908365865),(270,127557845835828),(271,574473397238435683150463270964),(272,15385147569556373020725),(273,126037453499314669202612276),(276,14362312789),(278,990910679573217332),(279,454910295165706260),(280,138553499222109),(281,3579082729299831341076),(282,10330424401798520537095),(284,7748766871446167756795088470466611),(285,886434586971265760204480127000),(286,8560081975006121230376),(287,1387177408666705940),(288,419248647526212509642303481267949611925510),(289,8560118009300698333224),(290,220455974060076),(293,402912933837337629144817281980180877090841),(295,767615914781240316533848457241),(297,886467830881747137868582928404),(299,11363433067675876794373),(302,102815344263220),(306,1607853794032132156),(307,70126147029240944149037108),(308,123709353820313),(309,13023910279427993821225),(310,1333122117302255623),(312,1720571877149515823),(313,128461577598983638876569647),(315,72846340749784110129520680),(316,7707625171273235784647173519015996),(317,1860053720004730927),(318,1032519373351505834276999733268),(320,15385134050510213914643),(321,8322211925),(322,13135108669923302064213),(323,1112490274037334068),(326,15384998935372755279892),(327,1153040266158088244),(328,4058747601066272399401),(329,4612194981816908349525),(336,3800484193329771479060),(337,97318524297256),(338,132503030849576),(340,132503030833192),(341,15638241320),(342,132503634845841),(343,132503030603816),(344,14564384864),(347,1751930493294796804),(348,139104395894836),(350,11363757329598632009769),(353,13577312601638340780073),(354,1860047125753815062),(355,8707655931444088414269),(356,1657386792527913039),(357,4612194981816908390453),(358,119998431797099968281878534),(360,1139543212245549108),(365,37782326446705681499455508),(367,8377244298097395200828419550756914),(368,107603732989098573951705156),(369,126035128844769811512074265),(370,1031445275444158597),(371,1139543211977056444),(372,886432171481282662989432143895),(373,77380587534781988810170556),(374,465560782542908202461412303364080485605401),(375,104465886642228),(376,1108011416911544360),(377,31133455732201210788618281),(378,37783101291040263431970857),(381,3394583760616229994504),(382,124825649622825273462874167),(383,12654930343813439741990),(384,4612194981816639815757),(386,8892253969422276952199),(389,122060220833998),(390,549495786166476847),(391,8412688192243150471316),(392,436896997912608776),(393,132506789388328),(396,12416639016),(399,2892057),(401,12415565864),(402,1080992019110461481),(403,3800484190580992426020),(404,132506251894824),(406,3800484190580992565273),(407,1108018014585528504),(408,1711436584052023349),(409,122416283436329223074136068),(410,102),(411,132503634845736),(412,1396149423549374502),(413,3210102794234831904775),(414,1878034033922203674),(415,64682143530850379264073753),(417,1085491220154343584),(418,12416639000),(419,1013430876867567812),(421,8449581681490282053765),(422,127557778972856),(423,1022603762376912011684035305575),(424,69521425955105634350530710),(428,29319919527918515213860884),(429,37783433282871452972195881),(431,1139545961829695528),(433,3800484172986658922516),(434,972895731307430025),(436,31133049957863237821300743),(438,4612235513113841410093),(451,8707894630471280238632),(452,63140865403075183620079013154968158252),(453,463924093235216416),(456,657605269384118312),(457,80274080735272),(459,8486502186286723874976),(460,8892312516217432768552),(462,216068732338252),(469,93091863186612643359473684),(471,1085487366695616552),(473,1139543211373158440),(474,1153056759906500648),(477,1153049062452682792),(478,9076626847213527859350),(479,1085491220020125849),(485,224306412503116),(491,99143871148965503038455812),(493,114860939934234693262360653),(495,13429734148748914237484),(498,9298167940976609992911),(505,1720443783642538031),(509,13209409044479287631951),(515,9076626847213796114495),(534,1860048775423967270),(549,8412688192243150471302),(562,767540355810700743991263117318),(572,63140865403075486146672815893079564334),(583,13208364209366274596947),(600,3121521),(606,123709488152729),(618,139102651064468),(620,8412152194057900466201),(623,9076770979995937505430),(625,3481969),(636,4575211414528975315022),(640,77380587557302186171629781),(649,139103053717710),(664,7220805244477473225539284913045550),(668,14698602649),(681,4990007617582793082260203461935129),(684,633901773527669425848832401568),(707,1139536614907355324),(708,6247705145133938837241673724141572),(709,8597155632980245651604),(719,846784538363160590171068751897),(722,108202661326193491427246103),(727,10921553439119171199014),(755,13208377720165357772847),(761,1153060609002799278),(765,7870337527507329603326250598998020),(783,72846340956972236466946222),(785,37783101318059662709833774),(795,137454054760658),(799,3800421137435417001991),(827,3800277004653611393031),(829,9335165015764084891833),(859,1477236207812550661),(860,33853944789819433645621292),(863,1261030437799796758),(869,1261090910469521416),(870,68916446482411162749247630),(876,37783027504065619404734508),(888,26297272838395678129823769),(889,3481897),(894,222652312633348),(895,224851335888900),(897,11363577184513824161817),(900,283758665985802284),(901,3547445),(906,213858904293420),(910,123709488275639),(913,29319919527894322736472084),(916,3547417),(922,3318049),(923,3350817),(925,3252517),(935,3547433),(938,217707194990636),(940,222105241501740),(941,224854020571180),(948,1711498158918287452),(952,2548009),(954,3137847),(957,3547447),(959,1477234008655208465),(960,1139531663681945745),(970,12101501008251732697113),(978,3800484193329906098217),(982,1878068121400131634),(983,1896082519909613618),(984,1927607717301207090),(991,1396146124611772457),(993,1153056760108064921),(998,1139543212245549244),(1008,4612122917624860950560),(1011,8620331124837915842704693195817036),(1019,3481957),(1022,31133566489221897969254408),(1024,3449191),(1025,3481959),(1035,1265564827444174880),(1044,1860053722890649650),(1048,1139542662221308052),(1049,7707625171273862973942379900780590),(1055,124825391345890242318245897),(1060,3137877),(1068,1085491219885859022),(1073,995412625301930000),(1081,140751985369241),(1098,139103322169528),(1116,34156213174254881670037540),(1118,37782510923167361879416857),(1122,1540287703718486098),(1123,15827698275141298602004),(1125,115154353777909426801123369),(1127,210015110283326),(1129,14021056788619625930829),(1130,972878135564640404),(1131,210013029818430),(1132,3416421),(1133,34156213174253781957345348),(1134,28412966809682178847457288),(1136,11363577188362450542617),(1137,3383639),(1141,15237433991081509568534),(1142,3383607),(1146,3416445),(1148,37783433354953239219109968),(1149,4612172460519766794272),(1151,14295687315),(1155,1720443784716410942),(1157,31133049971380634846961686),(1158,1544786353395785750),(1159,4888615376302194322883018631553160),(1160,77380144799412321387192480),(1161,14094969864054763257903),(1162,14295408774),(1163,120960709206164),(1166,1531274456680013844),(1168,14020088513050473963580),(1169,3383679),(1172,10268893316),(1173,37783433377478385121067088),(1174,12416393256),(1175,17249050720),(1176,17247993952),(1177,1153060609405583580),(1178,1153060608197492910),(1179,1612349146651205702),(1180,3136315816840482070533),(1186,3137889),(1187,2951794321361308123144),(1188,3800421139085556629524),(1191,10805780576),(1192,4169428079254102523912),(1193,2941271),(1195,3416405),(1196,29319919527918515348176916),(1197,15637184552),(1198,29319919527919614859722784),(1199,12415467544),(1200,210015110414430),(1202,3449173),(1204,123709488251030),(1206,127557845835929),(1208,29319845709414273399390228),(1209,210015110414398),(1211,4612194981816908087334),(1214,11363577185613537116185),(1215,17248952444),(1216,1720516351812681790),(1219,12416393268),(1220,1153060609606852813),(1221,3320765255823988736044),(1230,1139529467276443801),(1234,3416373),(1237,1153045214430625945),(1242,34156213124710336557350944),(1243,3514709),(1246,14056914439506230026321),(1247,3383655),(1248,2941285),(1251,210013029646387),(1253,16980353230),(1255,77379554472072916932026528),(1262,68010194893611054185111712),(1264,1391681012522254396),(1269,9335133490567028859093),(1272,6936839128509930919061756294914052),(1275,1540284404713799750),(1277,4169450606049742061616),(1279,139102718173331),(1281,3449175),(1282,1153060608197533870),(1283,36876406926329292692013126),(1284,1661854653530554376),(1286,2892105),(1287,4169401060404446363656),(1289,4501428926438655279142),(1290,3210107310480587538436),(1294,3800421130838347161622),(1301,138555311210687),(1302,3579082725450399875080),(1303,37783433305411993916112928),(1304,37783433305410893599178784),(1307,178676679950412),(1310,3579082729299831734292),(1312,16980336855),(1315,1540284404713824326),(1316,31133049971388881184170004),(1317,4501501006573151379494),(1319,16980091054),(1320,34156250045217882449068076),(1328,3514711),(1332,26297162157928486757777430),(1336,161084896190480),(1337,29319845718424221567590425),(1342,15301517381),(1346,1585329197751697440),(1348,140753059373269),(1354,28412966809694825110355993),(1358,3514697),(1363,1333091880732508185),(1364,1477224662940590105),(1367,1531279404817883156),(1373,62128246087688),(1377,218254266122244),(1379,4612100396326377136148),(1380,33249260460539738191224854),(1382,1612349146651058246),(1383,140751918506168),(1384,12416639028),(1388,37783433354950489835978772),(1392,1603340847884836949),(1394,1711436586065436741),(1397,3136320334185749331972),(1401,68628656840651636662133108715886927942),(1404,454910295165706265),(1405,139103322153144),(1406,12101573072442370629657),(1407,1477236209624916038),(1409,3137893),(1414,3481929),(1417,1153060608667197628),(1421,187472101801992),(1428,1878056575655247892),(1429,1477242806694608904),(1433,2941257),(1434,1531349223336460308),(1435,13208377720164619575337),(1438,1139536614907355284),(1443,15237474527328594223145),(1447,4612194981816907989030),(1448,309519165776170312837313724457),(1450,31133234447846164322787348),(1453,71335183677954199131553924),(1455,463924643528040470),(1463,8781474434586324025489),(1464,27204041026120535947534340),(1465,28715198332165122271887366),(1471,3800484175735572308009),(1475,31133049903827740552118294),(1481,12581143367518601535526),(1486,1612349146651205670),(1488,1896075923175292966),(1493,1153060608666992763),(1498,463918594066292761),(1501,13023815693936053395461),(1504,131951059410985),(1506,968374535333134468),(1507,42540427881791579993145869290943520917),(1509,27808430103891370167140360),(1512,31131979875570177766735876),(1514,1787959290313760772),(1518,1139540462862303411),(1524,3579091739247529984008),(1529,37480722248671019093557292),(1530,14967038156),(1535,252565763055637102942576877574),(1536,436899197338763296),(1537,29319845686869884097708052),(1540,1585320401255964704),(1541,1477234008655077393),(1542,1603350193599430733),(1544,1657386792662171725),(1545,8191322747111268819079),(1546,1318928),(1550,1333091880732491801),(1554,4989943235330579381096770515484759),(1555,15053106167432971141196),(1556,12987070831176964505632),(1557,1711436585461653564),(1558,274751466596843564),(1561,1711436585461653596),(1566,1842001386330562566),(1567,911158025127088011675156414480),(1568,4132331908230449299472),(1569,1139545961226051797),(1571,139103322177751),(1572,1612345298024325127),(1573,1612345298225864751),(1575,841829755485587614731245502468),(1576,132506520920279),(1579,633901773380059439514133176481),(1580,210013029621815),(1581,4501514517372033490985),(1585,14020088513049668231213),(1588,51509674068472335329081600336944316420),(1589,13208332683068834242601),(1590,1837521980321570894),(1594,1603336999258103813),(1595,972895723387936791),(1596,210014103363639),(1599,33853944789827131569438764),(1602,3579091732649654616072),(1604,13208332681418425835527),(1605,12819292332),(1608,936845489315389576),(1609,132506252140697),(1614,8412688192243149996164),(1618,222657614962764),(1621,1585335794821341216),(1622,217709812637772),(1627,140751918268569),(1628,1585320401456799761),(1630,1531279404482338836),(1631,4612194984565821636688),(1633,1139545960756215992),(1638,9445872513900143747292),(1641,31133418946813199999303688),(1649,74357424381469331744276614),(1652,1612350795918622799),(1653,34156213124709237045723168),(1655,66796730625444760787353622),(1659,7969961814928219381908),(1666,3800484194429753286741),(1668,986405427121127564),(1671,693273625967052098186632232985),(1672,100615448576132),(1673,12282159236),(1674,9076770979996407218326),(1679,1842020078028251140),(1681,33249260510085932839911446),(1682,13134644792563942072388),(1683,1544791303614152742),(1684,31133566489226846711226409),(1687,123709354033348),(1689,226504764604424),(1701,1387141674270367764),(1702,233650919079944),(1704,16980090932),(1708,8276163990502802806015771724578860),(1711,7932955736241568268423),(1719,9076770979996205965462),(1720,122060220833942),(1726,123709958054101),(1731,8302034751044568457297),(1734,972894631594926233),(1735,122060220833927),(1740,9076770979996205637767),(1748,1261061223655587857),(1752,139102516609076),(1754,1787976884513071108),(1759,1135039063399170237),(1766,120960709206169),(1772,1035875746742345753),(1775,279800745155142597782351831044),(1776,12101528030948404568089),(1794,1085493418707574937),(1796,131956831166551),(1797,91880170278820815613141001),(1799,1824004580007124998),(1802,3320765255824324354092),(1803,1153056760108163285),(1805,13134545706773861802025),(1808,4612194981816908390485),(1813,10330559516385485201430),(1816,14020088513049064284205),(1819,3800484194429417340950),(1820,107599010140683813456879657),(1821,9445818460808271995045),(1823,140752589349017),(1824,3800443658184346435652),(1830,1860047126156558374),(1835,1481734860644581396),(1836,3579091727149680435208),(1842,1108005919353659542),(1844,13577366650331427348521),(1845,118211795779732),(1851,9445746396616225054880),(1852,31133566403653505653219348),(1854,4612122914324513988633),(1855,1085493419378933944),(1859,12544200348022692020230),(1860,14429642806),(1864,1612349146651205719),(1868,1540287703248683030),(1871,15385147574503101579341),(1873,3209981195393813356548),(1876,1657386790648406055),(1879,7464233777429770628539699872514124),(1881,3505273228957730586668),(1885,1139543212446908631),(1887,118207634522244),(1889,1080983215097413656),(1891,123323420545420914286247968),(1893,14429642884),(1894,1657386792662081584),(1897,124833028351988749761298454),(1898,549495783079452719),(1903,1261038133911388167),(1910,279807698139001511263187812377),(1912,3320796782121629925382),(1914,11437373172956055117849),(1918,11437445230550093045801),(1919,37783101313563211451580452),(1925,3800484172986658979881),(1926,1477237308465479748),(1928,12618009843414642122777),(1933,3800434649884640452626),(1935,122060220833990),(1936,193520556802127),(1938,8302007711856162185352),(1940,1860043277261791294),(1941,3579096234046903074820),(1947,122060556394709),(1948,122060220833941),(1950,1031446924644491461),(1956,1612350795918647383),(1957,563010433473847383),(1959,3984951637365066612804),(1964,1531279404348096532),(1967,1387177408666705956),(1968,1720442134777831503),(1970,188023401308247),(1972,10920936392636995239961),(1973,1477224662806372377),(1978,1711436585125765173),(1981,1720443784716410974),(1982,309519165997544756920166375479),(1983,1657386792661942317),(1997,116561924366473),(2005,15101305038),(2011,115461750888668854173417566),(2025,1783487578738401321),(2026,1783494178157273166),(2027,16980353120),(2032,4132331908230449242128),(2037,13429734148748914294845),(2047,1878099459092267090),(2049,13134644792563807584292),(2061,1477227411719389189),(2065,12618036865013211652115),(2067,1842018978516606982),(2075,3505273233906270879750),(2084,4612194981814827728934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc62589bd08f1 0x8844fd809511b6 0x228453e85730baa 0x2294302802f00da) (w 0x13b434980011146 0x139c79b889b09ea 0xa4434814d0a6a 0x2254024817080db)) (q (w 0x86c4504049914e 0x228c79b851d0102 0x674092407f8002 0x2dc446800f0286) (w 0x14fc24680ef00ca 0x226c06a80011146 0x12443484e700fe 0x139c014806d114a))) (q (q (w 0x17c462b80ee801f 0x15bc62883b305ce 0x30c01783d3087a 0x1592036c6ed0976) (w 0xbc1e9843d0a6a 0x12ec00780c30dda 0x2a4007c4e70052 0x29c2a0842c8053)) (q (w 0x2094318407f8eca 0x2cac0d88a9d1782 0x13c4528115085e 0x32423684bf02ae) (w 0x18142738dcd1136 0x20608d8335114a 0x2041b1807f0755 0xad40f8829106e6)))) (q (q (q (w 0x18140d281f9111a 0x13a43528335114a 0x139c6e6889b09de 0x223401588a080ff) (w 0x1b9c75d88730b92 0xa46e6823100fe 0xcd425f84e7113e 0xb7c3f84029801e)) (q (w 0x7e44468285056a 0x229c2b986930366 0x229444a88a11136 0xca4496821900d6) (w 0x139c19a84bf0ce2 0x12f44ee83968057 0x1814148836f0a6a 0xefc0fc88a5111a))) (q (q (w 0xa429f802b129e 0x3c00084bf066a 0x313c2fd400f89ce 0x41415b870b12ae) (w 0x1fa43ef8bbb0a4e 0x3542a8809f1806 0x182c1bf80128053 0xa44b887e90fbe)) (q (w 0x235a009c0d5150a 0x9ec38589230756 0x152432687e90fba 0x3c6a014c2b512b2) (w 0x352a015c45308a2 0xd5c3aa406b93c2 0x10a4656407f86aa 0x2b0c03f8a2f1462))))) (q (q (q (q (w 0x1a4c15a8ed50cee 0x2bf463b85488103 0x1c843cc87df1c56 0x32ac125409f885e) (w 0x1fa4055823f0d5e 0x1ca44d288f50de6 0x148429387210e4a 0x1a4c03287230286)) (q (w 0x11441bf8c7e8157 0x23d423884750d5e 0x64426f40b792ae 0x194472640c38cf2) (w 0x1fc1c28086824b 0x26944ab827b08ea 0x35403587210e3e 0x395c04940878d26))) (q (q (w 0xe141994093870a 0x9ec4db875908ea 0x53606a87650eda 0x4409e8a710b11) (w 0x3f20abc2b501aa 0x50c3d981a304f6 0x1d41c2805b08ea 0x3b7c0a681570202)) (q (w 0x194401e407581aa 0x255c47a84710d5e 0x38c34987210e3e 0x114c004403d8e52) (w 0x255c13d825708e2 0x354390871f134a 0x1dc403c4009856a 0x5344be825708ca)))) (q (q (q (w 0x247158edf0202 0x2b1c1ab8355056a 0x11c2004c69301aa 0x213c4ab88010136) (w 0x3b3203ccf7b109a 0x26e30281f11412 0x35bc73285130075 0x9ac2a4403b88b6)) (q (w 0xacc20389c681fb 0x18c14e809a8203 0x3d844a28f2082af 0x1fc13682cc82bb) (w 0x2dc37986b305a6 0x1dcc3bb895711ea 0xbec092879682cf 0x1b6c652837f0efe))) (q (q (w 0x23e2092c43100c6 0x10c40928be907be 0x262a092c69300c6 0x255c47a833111a6) (w 0x6261aa8622830b 0x1f8c29385210fcd 0x636051838306fe 0xad465280a700cd)) (q (w 0x31e461f40678a42 0x248c2718273014f 0x1ecc3dc877b137e 0x19c1bf84750f7a) (w 0xad40098029033e 0x181418c888d0027 0x10bc04980011146 0x1814009402981aa)))))) (q (q (q (q (q (w 0x4e06a842f0126 0x1840cf837d1459 0x17e40e8885b0b2e 0x7fc4464067840a) (w 0x15ec155801300ce 0x4451842f0d4a 0x1d8c754829e8027 0x138c6528b9d0c62)) (q (w 0x70c0cf85d7137e 0xd6446d87b30f72 0x15cc55782a112e2 0x4c033c8a114fa) (w 0x229421780d50c0a 0x4434889b1146 0x3c25d889f096e 0x3dfc0c28eae8027))) (q (q (w 0x26fc49184e304e2 0x149c290838306fe 0x33ac3ef87dd0fc6 0x10bc54280a312e2) (w 0x3b7c0a640a38c0a 0x216a0c7c0d50b12 0x22340ff88a1070e 0xd4c1aa818f0ba6)) (q (w 0x329439e81c905b6 0xc0465f803d0bba 0x229c149869300a6 0xcd40518093033e) (w 0x226c434842f01aa 0x4c00788a5096e 0x3b5439d807e8027 0x28e1aa8693031e)))) (q (q (q (w 0x4e25d8013113d 0xb0c14c81ed1411 0xdfc2908bf2831f 0x3c842a48f7f0c56) (w 0x1e643ef881d1ed6 0xeac0264199885e 0x1c0c0ae81b917e6 0xdfc32a864d08a2)) (q (w 0x26944ab847508e2 0xcd4302818f0332 0x19457c842f0d4a 0x6c625b889b01aa) (w 0x2b1c0ae85210311 0x229c3498053197e 0x1940d88335031e 0x10bc25b889b01aa))) (q (q (w 0x15440c689708313 0x624434418d885e 0x7b413882268313 0x114c1d28f2a8363) (w 0x1fa42388aa90a96 0x1c943948957161a 0x2f2c0a1837f0e42 0x32220dec09300ca)) (q (w 0x26fc2388e870ca2 0x1c8438f842112ae 0x2f2c0a181bd076e 0x31fc56c41bd80ca) (w 0xdfc1d2852115d6 0x24c7b58aa90a92 0x22920e4c69302ba 0x2c6c23a41898312))))) (q (q (q (q (w 0x26fc5668470839f 0xedc390871f12ae 0xac20ebcbcb0286 0xac55441898312) (w 0x1c944ab8b0d08e2 0xae03281cf0e42 0xe946248b330429 0x2c4743865108a2)) (q (w 0x7c412740b188e2 0x4a0f6c70b0ef6 0xaa009c00f0312 0xb2c42f418983ae) (w 0x3dc0c0848283af 0x135428b8f390303 0x226c22d853f0ce2 0xbc2102c013066a))) (q (q (w 0x19a014c57b0052 0xa406a842f0c0a 0x4c19a8671040a 0xa645286a5001e) (w 0x2282033c2ab0d0d 0x19c45288a70596 0x19c419a80290dde 0xa6434853f0026)) (q (w 0x1fa457e818b0a91 0x10bc3928729161a 0xee338803a8317 0x3fc09f80c909a9) (w 0xee032818b0076 0x11c4058864d02b9 0x27c0158957027e 0x194000889b1146)))) (q (q (q (w 0xae44d80d5085e 0x6046b8403b8076 0x228c74484d50a2e 0x14fc338800108b6) (w 0x1a340b882f70056 0x4338803b064a 0x28342a4402b914a 0x35c41cd851d15fa)) (q (w 0xee21786711a2a 0x2fa428e8d8f1d7d 0x3241a5848706fa 0x62c01d80ff027e) (w 0x2c622d842f00ca 0x1940c586cb0075 0x29441cf8eec8077 0x114411f818517a2))) (q (q (w 0x195416c81b908a6 0x3544d2895708e2 0xdfc19a818f114e 0x27c06a8093039e) (w 0x10bc01580651136 0x218c0eb88608057 0x2fa428e8f1f0142 0xdf40108027000a)) (q (w 0x67c2438917193a 0xec2a980c9033a 0x10bc015845b0162 0x229403280010ce2) (w 0x4c007802910d2 0x19c44978066800b 0x9c4f5889e804f 0x174c5d588288053))))))) (q (q (q (q (q (q (w 0x8245708aeb06a6 0x1fdc76f88e119d2 0x1ee4394870b137e 0x11d403b87bd0f66) (w 0x228453e80d50ae6 0x223415a892f1136 0x9e0148027066a 0x9c18c8cc3113d)) (q (w 0x1400788690ce2 0x311c45b40278026 0x9e0028013004e 0x19c37785351af9) (w 0x26f465f40298ce2 0xae30285d51866 0xa401dc8a11146 0x3c45288a70002))) (q (q (w 0x24a014c0270026 0xd5c05180750866 0x35401e806b06aa 0x228c44686931136) (w 0x42bd82f10632 0x229c33880010076 0x21b44af82f0807b 0x3c01e886f0056)) (q (w 0x229c00986710002 0x9e0148005004e 0x71c139823f18d1 0x26fc06a8693056a) (w 0x9e01388a48053 0x9400589150695 0x4c338807b1b1e 0x22cc0158930807b)))) (q (q (q (w 0x1d600088b5116e 0x1a1c03a871d02e1 0x3c01e83250d1a 0x9c00280130ce2) (w 0x201c129403d8002 0x1d60f681f10f7a 0x227c3528fd70091 0x50a024c005004e)) (q (w 0x226a03bc0650312 0x241a004c88d0012 0x11341b784711092 0x4096896906a2) (w 0x181406a8077033a 0xe940f98ba080ef 0x14747bd8079109e 0x2444d80d500ee))) (q (q (w 0x229400088a30c0a 0x3c44f8049114e 0xf401380050026 0x26054800590d2) (w 0x6ac1a8851d01f9 0x55c1b7885b0236 0xcac44680138522 0x228c302842f097e)) (q (w 0x267437740278002 0xf625f845b159e 0x228c302842f0025 0x67406488d48027) (w 0x57c79085511d0e 0xd3c3cb87b30fba 0x226c009888d0242 0x12fc4518027007a))))) (q (q (q (q (w 0x4e44f842f0002 0x46c29a81ad06a1 0x228c148836f004f 0x22340d981f8807b) (w 0x228c30284bf007a 0x273c25e403d8002 0xf40094049835a 0x229400780050012)) (q (w 0x84c1fb89ca800b 0x3b7c4db82a51d0e 0x1c843b68a4f1482 0x3541a9828d05ae) (w 0x1b9c25b889b0f9a 0x2615a820d0766 0x1abc1ea85d316b5 0x26dc0db88451ab2))) (q (q (w 0x340a682cd12fa 0x1fc0518edf0eb6 0x39f4043835506ae 0x3b542bd889b01aa) (w 0x35c2009c69302ba 0xd2c7358ecb1e7a 0x1ec79c403d896e 0x229c0098077807a)) (q (w 0x228c10686210012 0x187c7cd40098002 0x17bc0e882430b2e 0xd340ff82470552) (w 0x834004888d0632 0x3144434889f0002 0x192421d89ca8013 0x216c2e986d7055e)))) (q (q (q (w 0x23846058ae106a6 0x1ee43858b0d0fee 0x35453e8aaf0f7a 0x21a445084b71136) (w 0x4e10683b30dce 0x1e60048335114e 0x6740cf839910b5 0x327404e8081003a)) (q (w 0x116c06480cb01a2 0xfc22c87ac803b 0x300c09e84290e42 0xad4023808117aa) (w 0x1ac03f815d0ae6 0x39aa01fc6931daa 0x3ce41f2808d0d9a 0x11e5fa830b1e6e))) (q (q (w 0xf3c0be80e50171 0x216c1578047079a 0x7401f819d033e 0x257c060889b096e) (w 0xcd42b9853f001e 0x30444d401d800a 0x83400e834d10d2 0x1e445085730026)) (q (w 0x1419a800f0012 0x223418c835e8027 0xb1a00ec671114e 0x2b8435982af0ba6) (w 0x1fdc422885b03fe 0x1ee44db81b71816 0x85c55782a10f32 0xd3444d80d514fa)))))) (q (q (q (q (q (w 0x228444686930632 0x74352833510d2 0x14004820d0026 0xcc1d94013801e) (w 0x70c014401d891a 0x1ef43d987b90e16 0xb8c23a80990ee6 0x226c06a8a7d0122)) (q (w 0x228437685731512 0xad443488a3113e 0x229c004820d0002 0x1bb41dd4009803a) (w 0x24019889f111a 0x834007848d0026 0x1ef47434009800a 0x41403a81ed0c1e))) (q (q (w 0x7c415a8065006e 0x11c1b283048027 0x67c744885b19c6 0x14fc3388001033a) (w 0x216a00ec4b708b6 0x324218830f0322 0x229c00e80ab0aa6 0x228402f888d01c2)) (q (w 0x143108671001e 0x21a400480011146 0x7625b845b08d2 0x338c1b283050185) (w 0x6740cf8e8910b6 0x12dc22d86710002 0x32401e402985ee 0x5c445380290156)))) (q (q (q (w 0x742e4834d1d76 0x14310800f096e 0x1f3200ec8690012 0x1844384402982ea) (w 0x7242a289610dc2 0x2dc3cc87df109a 0x39f40ae835506ae 0x216c01488a70d26)) (q (w 0x4c0de888d033e 0x3bc44d857b01aa 0x14310800f003a 0x4451800910d2) (w 0x76284806c8027 0xa6064850b122d 0xacc3368a2b1abd 0xdf42258e791b32))) (q (q (w 0xa42858d2f0232 0x2b3c22d8171003a 0x1bb42bc88a101de 0xcc44f802f18a2) (w 0x424688a30026 0x2600480050ce2 0x116c6b88d8d17e9 0x23ea009c11b097e)) (q (w 0xf5409285e50342 0x14745fa8735101a 0xdc41a887590eb6 0x59c0d28efd06de) (w 0x1a4c1ad8ed502ba 0x22842e48ebb114e 0x188415a81f1002e 0x228c0548133097e))))) (q (q (q (q (w 0x4c44d811b0002 0x3240d588d4802f 0x6fc07882a110b6 0x5c4468e051142) (w 0x228c25f80131136 0x284a009c0a90002 0x12200bc2f30c96 0x227c29c84bf0dda)) (q (w 0x3c00280090026 0x18144df8af2800b 0x244c29840098742 0x206c42889211eea) (w 0x14ac401883b0fe2 0x3d242b98009099a 0x3e2ea869300ae 0x4e7a489c11c71))) (q (q (w 0x761d3852b140d 0xa61ee83d911b5 0x25ca017cfff0f81 0xa201bcef50eea) (w 0x183401b402987c2 0xd542958eb31c2a 0x10ac026403786ae 0x1a4c4c587090c46)) (q (w 0x4fc1698c1c807b 0xfe03287290e9e 0x442ce828118d1 0xad41818c59008a) (w 0x464b088f50d26 0xdd41cc839d0f0d 0x4fc11f804f00ca 0x36a418f8cb8808b)))) (q (q (q (w 0x1fa41ed82ec808f 0x269447a88e3161a 0x1c8438f87250e52 0x13645e82828093) (w 0x1c8a02fcf5f17a1 0x10a427c83cb187a 0x30f41088ec680d7 0x205c1d488e30fd2)) (q (w 0x50446e871f0e52 0x2cc267816480db 0x1d6439686fd08ae 0x7c45c34075848a) (w 0x12c47344079856a 0x3bc4720407b8292 0xe840f880168103 0x2d1c6994017856a))) (q (q (w 0x18e21880630742 0x21e1f987750f7d 0x1e02046c379121d 0x3d9477840918a2e) (w 0x113c5c982ff08de 0x1944a340938742 0x256c007803a8133 0x19cc260868d05e2)) (q (w 0x3e00088a30632 0x181449182fd120d 0x2094164898a8077 0x1ab41aa835703ea) (w 0x29a446384f509da 0xad40848b550de2 0x227a04ec3a1089e 0x286000809f9c12)))))))) (q (q (q (q (q (q (q (w 0x8f2051c005113a 0x2a615589350546 0x2ae0d2811102b1 0x3b4058c1a511a9) (w 0xbac0bb85588167 0x16341c980a8816f 0x15bc4c48d2f088e 0x196432e89331cee)) (q (w 0x281403381770402 0x1ba428880b70b0e 0x20c448a84c113fe 0x161c2808bc680cf) (w 0xc9426086e90a22 0x3b40b886731886 0x457d883100ce 0xa0c051889b114e))) (q (q (w 0x2272033c005113a 0x2b9451b40a9800a 0x1a4c786862b00b2 0x14ac29483a10c0a) (w 0x206c3cb883b00ae 0x10ac01b827880b3 0x1a4c01d883b00b2 0x15c29585290742)) (q (w 0x1f840288c6c806f 0x228a028c06519a6 0x4002889d006e 0x28c29f846900ce) (w 0x19c007888d006f 0x3e0518005113a 0x3c434895f04d1 0x9047ba400f8146)))) (q (q (q (w 0x1e6401e870b11ea 0x63c01881030f42 0x2c4a88aa900f6 0x22842b382e5083e) (w 0x2aec28e85290352 0x142c349801300ae 0xe8403284c10046 0x19c002889d066a)) (q (w 0x4e01b800f0146 0x3854311881b1821 0x14ac4df829b06e2 0x2cdc5a890490a52) (w 0x1a4c30282f51daa 0xcd4011c3a103e2 0x21a41a28268806f 0x4c44e8037111a))) (q (q (w 0x28c0338005001e 0x272007c89b114a 0x2a419a888d01aa 0x68a009c067001e) (w 0x347c09e813f00c2 0x241e5871f0e6e 0x406a01bc693003a 0x2401b879700b6)) (q (w 0x13b427a83a1089e 0xde18c80d50a7e 0x35448e80090f65 0xcd400980370632) (w 0x19c051800f0152 0x2ac07489288027 0x6a443484c702b2 0x4e00980a312be))))) (q (q (q (q (w 0x1a4c02b801d16e5 0x242c5248103089e 0xcd406a844f06d2 0x4c00780670152) (w 0xcd4011888c806f 0x24746c383c48047 0x2c479280c9009e 0x2428e87970f66)) (q (w 0xd1419a83a100ae 0x8c43481b3098e 0x19c0028037113a 0x2294009800f0146) (w 0x1f468483ae8013 0xc64344400f80de 0x67c03640138ce6 0x227c42d852500c2))) (q (q (w 0x8e05481090152 0x3a443488ccd1141 0xdbc14a86030dba 0x22c0f4880310a6) (w 0x2a543e28a61121a 0x149478880910a2e 0x4241d0889f114e 0x8c00482af0152)) (q (w 0x21448640238192 0x2a5424c81f50f92 0xe8415a81090046 0x227c451888d0a4a) (w 0x25fc00980a90002 0x4e44d8009041a 0x238c162859f11d5 0x333433d40238a4a)))) (q (q (q (w 0x2bec70b85090cb2 0x25fc00988a71136 0x42009c009041a 0x1c7c3b2877b10a6) (w 0x8c3e487c114c2 0x149476a81091e22 0x1c41de40118d26 0xe4c1578243011a)) (q (w 0x26047b080448047 0x1f7442983db07e6 0x3054394870b11ea 0x1f044718a6110b6) (w 0x1a4c24c80470f92 0x228c1d080110a4a 0xde05480090002 0x8c094800f0015))) (q (q (w 0x3e47f885b182a 0x305407b8d110045 0x3e47f885b001e 0x1494030819f1cb1) (w 0x3c00088a30742 0x4444686730632 0x2410680050742 0x227c05480011146)) (q (w 0x15a2007c0131136 0x13040d4850b1222 0x3c376889b0023 0x7d403a400f8012) (w 0x1f041c2835506ae 0x3a644a486f114d2 0x35414183a116aa 0x113c15a863f0212)))))) (q (q (q (q (q (w 0x2a444680011146 0x20fc6a64013801e 0x15cc3d987b90742 0xed44508a7d166a) (w 0x4c17b86730632 0x35422780011146 0x402009c0a9001e 0x248c41486730632)) (q (w 0x1ecc07f888d0b36 0x28f40268525067e 0x228c34984710466 0x4c376820b113e) (w 0xd4141844f01aa 0x240008005001e 0x2ed4446400f8152 0x2a40078013866a))) (q (q (w 0x151c3b486448047 0x23d45868aa9083e 0x1aca01ac7c10f8a 0x211c554803d8a8e) (w 0xb5c3b5870b161a 0x3ca43b28256808b 0xd5c03f87091586 0x3f52022c04506aa)) (q (w 0x2c3448e8aa9084a 0x23143e087c512ae 0x42023c1a3206e 0xdac01640118dda) (w 0x17ac37385171626 0xba016c00f0012 0xc8422a8f650d32 0x237466980ff00d6)))) (q (q (q (w 0x14941d080650622 0x1ffc09a827c805f 0x2dbc30189371a46 0xbc0cf885b054e) (w 0x7a40f985f306f2 0x22842b987fd0a2e 0x2435286e7005a 0x19423480230ce6)) (q (w 0x2a400785250742 0xfc01e402d866a 0x23d458682971552 0x1f243e087c5006a) (w 0x7a4693402f8932 0x194c32a832113ee 0x1844022403d8566 0x14409a81070206))) (q (q (w 0x1a4c0248f4b0c1e 0xd201fc5250742 0xf44fb8377055a 0xbc07f803f0caa) (w 0x183c028860305ee 0xe8434980491e96 0x38c438a402f8a4a 0xf5c2a3878f0662)) (q (w 0x1f1447a8b0d1552 0x19424c80a50f82 0x29844298980806b 0x195401e89f706de) (w 0x19cc17b80ff007e 0x17a01ec5250742 0x15cc3fe836d0e16 0xd406587c9037e))))) (q (q (q (q (w 0xf401b8499014a 0x1440cf885b005e 0x3d2c02486110c1e 0x149401688a70d26) (w 0x11a401186730012 0x2a41d0800f00ca 0x4444f4023866a 0x29ca011c0090046)) (q (w 0xe840da889b0462 0x1401180a9066a 0xfec1e5402d8a7e 0x1c7c47189bf1eca) (w 0xe8403280990286 0x1ccc1d08046805f 0xe1437f802f1586 0x242c081844f06d2))) (q (q (w 0x226c06a8a4906fe 0x1cc453800f066a 0x3e01180a9005a 0x21a426280ed0155) (w 0x8e44d800f12be 0x9641b883731881 0x18c0fd8d291e16 0xcd4004862116fe)) (q (w 0xb6002889d0a4a 0x2232017c00f10d1 0xb6262802d0166 0x163c71d839502e5) (w 0x1f0c2f5865b0b22 0x1724000897f114e 0x1b641c440358012 0x5c04383db06e2)))) (q (q (q (w 0xd43498f4b057a 0x2d1c41d87650fba 0x22842e4896d111a 0x188401784c5005a) (w 0x227429283350012 0x5e011889b000a 0x5c44f80110011 0x43c44e40119136)) (q (w 0x1abc1f986b8802f 0x3a7c42983311c62 0x1a4c3e08a6111ea 0x113c0048621148e) (w 0x1444e828309e2 0x149468240238022 0x13c419a83a10046 0x44002889d0506))) (q (q (w 0xb619488688047 0x3c0048023113e 0x23144a9823a805f 0x1d6201ac52b0c1e) (w 0x24c1b8837306b6 0x434980351faa 0x1bf46da81f10506 0xcd41d080790216)) (q (w 0x113c15a833b1272 0x14007889d0022 0x39dc42c4035805e 0xde26386ed1356) (w 0xdc7d585370035 0x1a1c32c865d0c6e 0x1bb401a84c70366 0x242e48023113e))))))) (q (q (q (q (q (q (w 0x21a471f888c8037 0x8c44f86ed0036 0x36a004c009001e 0xc9c3f887f903e6) (w 0x386c2b980cf01ae 0x1e941178383037e 0xa0c19a80091142 0x3c017889d0022)) (q (w 0x13cc6134005800a 0x3e0da88a68013 0x14453851703bd 0x6e00280428023) (w 0x22740a98b3d0141 0x1407988a70022 0x4dc35f401190d2 0x1419182f08047))) (q (q (w 0x116c25b81ba805f 0x161a01ac005114e 0x1459e8afb028e 0x229c1918db0806f) (w 0x1415c403d800a 0x10e0008e08807f 0x344c062837702d9 0x19cc0a78ad1040e)) (q (w 0x10c45a8bb51122 0x44000803d007e 0x229c01b8035113a 0xc8c1da4011800a) (w 0x39c0984035800a 0xa1a01bc005018e 0x5a4191802f017e 0x36fc2c8403f800a)))) (q (q (q (w 0x1a94133819b071e 0x10e05f80050022 0x8a022c0771139 0x8e3f487290e9e) (w 0x2d40b082a50081 0x142c1164047800a 0xe8450e4049800a 0x13e4768ed2809b)) (q (w 0xf0a00dc01b10d1 0x1d1402e82250032 0x6842a640198f2e 0x36d437f87330012) (w 0x2d1c30787dd0032 0xe842928f4b00c6 0x134085810d03e2 0xcd402280110036))) (q (q (w 0x2c023821e8013 0xc8c01b81eb007e 0x376400285c902d2 0x6e02280090002) (w 0xc8c00d8043043d 0x140b482ab007e 0x1145da80088037 0x2600088a30036)) (q (w 0x21a200dc1d9007d 0x227c26086ed051e 0x400d8dd9000a 0x2d440898bc0806f) (w 0x4443480f3130e 0x130419a83a1114a 0x227c260803f000a 0x6c0228bb5006e))))) (q (q (q (q (w 0x223400088a30012 0x2c64581d28013 0x53c10388ff03b6 0x26002800915a2) (w 0x14101866901f1 0x6e004889a8023 0x343a01bc2351d0d 0x1da409d403f9812)) (q (w 0x10e002895711ea 0x23d43578feb0d65 0x329401f880b0e42 0x3c84349854d1956) (w 0x1400482d0807f 0x6a022c8a7114a 0x17240f7889d021e 0x11e434888d000a))) (q (q (w 0x22ac08781171139 0x1a940238871112e 0x1429f8009008a 0x140b08150808b) (w 0x3d40108266808f 0xcdc02082430016 0x140b481c5008e 0x1060cb81448043)) (q (w 0x11e0028153114d 0x36434680210991 0x4cc2e481690646 0x8600280090a7e) (w 0x7c401f80230379 0x9546164023800a 0x213419c8f690362 0x10c3b987470ffe)))) (q (q (q (w 0x1a4c0f8806506a6 0x259401b403f800a 0x1acc07188410e52 0x1d1c01880ba806f) (w 0x6dc0b78f690016 0x143498037007e 0x89c15d8fe0806f 0x1dec3a783031ed2)) (q (w 0x1acc126884704de 0x7c4032803f04ba 0x3faa01fc0050d26 0x1abc3598795101a) (w 0xc447a8a9d204e 0x3da400587470e9a 0x4401f81b702de 0x67c01b80c9026a))) (q (q (w 0x1a4c0ae81c50046 0x1a9429f82310af6 0x2ed444e80091136 0x44518021000a) (w 0x223402285c9008e 0x12fc67b4011914a 0x1400480408043 0x3ac0d2801e8047)) (q (w 0x8a00fc00503c6 0x140b483230556 0x1a240da86ee8047 0x5a4155821901b2) (w 0x14fc31089870012 0x1bba01bc0050022 0x261c310853f003e 0x32dc08a8005097e)))))) (q (q (q (q (q (w 0x408a00fc005130e 0x1543ee808111c6 0x1f8450785510a46 0x113c1d0823112ba) (w 0x7c44e81b50506 0x6c19a8009006e 0x7e008853f085e 0x6744c380eb0041)) (q (w 0x6c00f8017000a 0x1bba00bc88d10d2 0x14310853f1aa2 0xaac01180d90d12) (w 0x2400881690646 0x1a6c525401f800a 0x13a42778e151316 0xd740b1833c806f))) (q (q (w 0x2b0c3c187590e56 0x3a1c06980cd1c1e 0x66407e89570a42 0xe7c1d2829b006e) (w 0x194776818f0136 0x1430281f1085e 0x3df201bc01b0af6 0x14c180892b0a42)) (q (w 0x1a4c302842f02ba 0xdc27886931496 0x228c00d81f10c0a 0x5c008801f0002) (w 0x131c73f4011911a 0x6e002811c802f 0x4e200fc0050261 0x140a24037800a)))) (q (q (q (w 0x10600280be807f 0x3ea021c005028d 0x140a74045800a 0x14e00281ca80a3) (w 0x5e202ac0051aa1 0x140624059800a 0x17600280b480b7 0x5fa02fc00502f5)) (q (w 0x1406f4061800a 0x196002808e80c7 0x652033c0050305 0x140e2406b800a) (w 0x1be00284d880db 0x76a038c0050399 0x140ee4073800a 0x1de00281e080eb))) (q (q (w 0x54a03cc0051d45 0x140c3407b800a 0x1fe0028c2c80fb 0x79a040c00501b1) (w 0x140f74085800a 0x22e00281fc810f 0x872046c005041d 0x146d8408f800a)) (q (w 0x24e00282228123 0x2b4204cc005024d 0x144c3409b800a 0x28600280ea813b) (w 0x2ba051c00501e5 0x140ea40a5800a 0x25e00280968153 0x5a2055c0050645))))) (q (q (q (q (w 0x1417740af800a 0x2ce002815a8163 0x52a05ac005023d 0x1406e40b7800a) (w 0x2ee002828e8173 0xd2002c005025d 0x2fe37680ab0102 0x5a060c011113d)) (q (w 0x229443480c1013a 0x2bc00480be802f 0x314406040bf8626 0x22745da80be8187) (w 0xcd400b80c10186 0x19c425d802e802f 0x223400b88a4817f 0x30e0558894802f))) (q (q (w 0x30205fc0bf0181 0xba402740bd817a 0x34029404f937e 0x6bc609873b0016) (w 0x2a9c2d7829b1fa6 0x21a402787451ed2 0x12ec29a8025004e 0x316c1b783710ce2)) (q (w 0x15ec45181f10c0a 0x2f434980c10c42 0x3600080bf002e 0xec1b8883b1065) (w 0x74564826f0a52 0x17430280570742 0x42444d844f066a 0x229c34988690066)))) (q (q (q (w 0xd401780610dd2 0x2ac011808106a6 0x4400480af0556 0x3a008c0c1002e) (w 0x377a004c009001a 0x2d4401d801906e2 0x7c41d0804d18b6 0x34008889d066a)) (q (w 0x223400b80090d26 0x16c0398c8a8013 0x2a006c0090136 0x34094812300ea) (w 0x26004809b00a2 0x1a40c9816b075d 0x360d3812b0112 0x3e02280b7003d))) (q (q (w 0xfa008c06f10d1 0x5e054800b016e 0x2543028bff1eb1 0x236446d8f4f136e) (w 0x1b5417085d30ff2 0xe0c326864b0d22 0x2c05b82768033 0x21c434400b801a)) (q (w 0x24450401d841a 0x153404c87de803f 0x226c1c1820b114e 0x3242011c01f0156) (w 0x1f7c2a4841f0726 0x29f442d82af0132 0x67c453889b0462 0xd34036801f0046))))))))) (q (q (q (q (q (q (w 0x2400e820d0156 0x1f405b8bc48047 0x2ac00280a900be 0xe4464840058ce2) (w 0x216c03682af001a 0x1f7c6058c29083e 0xe0c4bf80990f32 0x1a2400e889b003e)) (q (w 0x2ac106834d0ce2 0x2a006c0230a3a 0x340cf885b00da 0x2ac00e80230a3a) (w 0x2292005c89d041a 0x2284451889b1c42 0x2b3c0048001114e 0x2c377889d0156))) (q (q (w 0x2ac048800b913e 0x12fc05080b4801b 0x2ca4426401d8ce2 0x960648023836e) (w 0x2f7436f80230035 0x409c0c684e70032 0x1a941c58c010796 0x321200cc605085e)) (q (w 0x1d7c65289b51c16 0xdc41b987150eb2 0x17642eb85d30032 0x15cc217860511b6) (w 0x2cc012801a8033 0x150c36a8bdd1f6e 0x179c053401b89ce 0x24c3ff881d109a)))) (q (q (q (w 0x174c00c819f0036 0x15cc217860511b6 0x21a453e888d114a 0xc400e88a31136) (w 0x2140028055002e 0x2ac338835f0002 0x2c44e800d003e 0x3272005c89f0012)) (q (w 0x274008400d8082 0x8200bc0090016 0x2c00880a1034a 0x2e44f8009002e) (w 0x2272008c36f1dfd 0x5e0aa800b8016 0x226a00cc36f0071 0x6e2468229007a))) (q (q (w 0x3c006401d8016 0x20c32e865f0012 0x2ac1068869098a 0x3b0c37780ba801b) (w 0x74352800d10e2 0x28543d8400d88d2 0x303435b88cf05f2 0x298446c8b0d10a6)) (q (w 0x3c440fb87c10f8a 0x15cc1d08e3716be 0x3408488a11146 0x1a4c000800b0a4a) (w 0x3600b8009003a 0x1dc32e80b70115 0x3e00480ab0106 0x14433980191849))))) (q (q (q (q (w 0x1494436886f10ce 0x3c00480ab0002 0x3d945b8400f841a 0x280c1ed86b70932) (w 0x213c41d87970fba 0xdbc30788cf1e52 0x19cc1d08c251e96 0x228444688a300a2)) (q (w 0x40058525001e 0x229400486930156 0xcd2006c00d003a 0x226c27888a11a0a) (w 0x3400580090a4a 0x11c452400d803a 0x113467780a4801f 0x1f42c581e501fe))) (q (q (w 0x19cc028805f00ce 0x5e004808f0136 0x298457f8c7513e1 0x20143cb87f11c6e) (w 0x14946358b4703e2 0x1aa00cc3a10ae6 0x14405c8017033a 0x3d2c3078019111a)) (q (w 0x149404e84c50146 0x2445080011146 0x30941bc8070802f 0x223402886730136) (w 0x228c00b8869176a 0x2c292800f1142 0x360048001001a 0x226c1188d051145)))) (q (q (q (w 0x3445088a500f6 0x2400585250002 0x404f800a801b 0x233a005c00d0c42) (w 0xc741b781e90b4a 0x26c02880ff00b6 0x3649189bf0ce6 0x1a3a005c00b113d)) (q (w 0xd0a007c0ab041a 0x227400585350352 0xb40054017914a 0x226c196888c8033) (w 0x1942608019066a 0x5c00f820d001e 0x21a2007c00b0dda 0x2c37684c10176))) (q (q (w 0x255c03c8cbc8033 0x5419387ff0382 0x7c400c889b18d6 0x5c00f8335111a) (w 0x4c00b4019801e 0x1e5a009c019001e 0x15cc00a8de1001a 0x7c1c180170506)) (q (w 0xcbc44d88691146 0x4c339809b1926 0x360058001001e 0x2292007c04305d5) (w 0x2c0c692400d801a 0x227406188a68027 0xcc02540158016 0x14fc453892f0002)))))) (q (q (q (q (w 0x3400a889d0c42 0x3dea00ac0090016 0xd1c28e837d0026 0x4e006800b1e6e) (w 0x26fc491823905bd 0x4c44d8ae10fe2 0x18142b9802b09ce 0x401986711146)) (q (w 0x1754349853f111a 0x54006800b003e 0x26c192868c8027 0x188429f80010066) (w 0x14006800b0cf2 0x1644e80130012 0x6dc1a982652005 0x19ac046837d006e))) (q (q (w 0x142c02080490916 0x4e00584c1001a 0x130441886e9001d 0x24005800d0c42) (w 0x5600d8004801f 0xbe44df848f0f5d 0x1c4bb883b1082 0x1a4c0028c2b0006)) (q (w 0xe2b9800d0c0a 0x2ac00a80131141 0x95445c40078012 0xc34056807f04a2) (w 0x15cc001844f0c0a 0x228444d83350baa 0x240068693000a 0xe003888d002a)))) (q (q (q (w 0x229c44d800f15f5 0x2e002800b0506 0x30cc63180291d65 0xc344658b4f06e2) (w 0x7c410d8c5b0ae6 0x228419a85d50c0a 0x2c3498003000a 0xe4468009001a)) (q (w 0x25c3ff8f490669 0x14003889b1142 0x3400580030136 0x4405840058012) (w 0xd4c02c8063036e 0xc30288cb1856 0x3445085d5000a 0x445180090016))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u37 Z1970 37),(R Z2804 u117 117)⟩,⟨⟨(R u78 Z288 78),Z4030,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1154,Z2158,(R u124 Z3096 124)⟩,⟨Z515,(R (R Z1364 u28 28) u59 59),Z2361,Z3328⟩,⟨(R u78 Z721 78),(R u36 Z1724 36),(R (R Z2563 u52 52) u58 58),Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),(R u36 Z2016 36),Z2859⟩,⟨⟨Z401,(R (R Z4071 u32 32) u96 96),Z401,Z401⟩,(R Z1206 u32 32),Z2205,(R u121 Z3150 121)⟩,⟨Z548,Z1393,(R u63 Z2385 63),Z3433⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1773 36),(R (R Z2615 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,Z2053,Z2907⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),(R u124 Z2261 124),Z3192⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1478 85),Z2437,Z3501⟩,⟨Z899,(R (R u36 Z1840 36) u44 44),Z2677,Z3718⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3911,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1107 85),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨Z489,Z1316,(R u101 Z2320 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1533,Z2479,Z3546⟩,⟨(R Z930 u81 81),(R u37 Z1913 37),Z2770,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1983,Z2813⟩,⟨⟨(R u79 Z331 79),Z4043,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),(R Z2168 u122 122),(R u124 (R Z3100 u122 122) 124)⟩,⟨Z522,Z1370,Z2367,Z3337⟩,⟨(R u79 Z760 79),Z1729,Z2580,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z2022 36),Z2875⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1220,Z2217,Z3167⟩,⟨(R u79 Z555 79),(R u124 Z1429 124),(R u63 Z2394 63),Z3439⟩,⟨(R u79 (R u78 Z807 78) 79),Z1785,Z2630,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R Z2062 u100 100),Z2911⟩,⟨Z459,(R u121 Z1280 121),(R Z2271 u100 100),Z3199⟩,⟨Z597,(R u85 Z1487 85),(R (R Z2456 u44 44) u64 64),Z3510⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),(R u124 Z2684 124),Z3724⟩⟩,⟨⟨⟨Z173,(R (R Z3925 u32 32) u96 96),Z173,Z173⟩,(R u85 Z1111 85),Z2117,(R u121 Z2943 121)⟩,⟨(R u78 Z496 78),Z1326,Z2330,(R u124 Z3302 124)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1545 78),Z2484,Z3566⟩,⟨Z936,(R u101 Z1935 101),(R Z2778 u53 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u101 Z1988 101),(R u63 Z2824 63)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,(R u85 Z1170 85),Z2188,Z3105⟩,⟨(R u79 Z539 79),Z1378,(R u78 Z2371 78),Z3385⟩,⟨(R u79 Z771 79),Z1756,(R Z2589 u122 122),Z3635⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,Z1020,(R u36 Z2029 36),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1230 u96 96),Z2221,(R (R Z3180 u58 58) u64 64)⟩,⟨Z562,(R u124 Z1436 124),(R u79 Z2412 79),Z3470⟩,⟨(R u78 Z814 78),Z1811,Z2641,Z3684⟩⟩,⟨⟨⟨Z149,Z3884,Z149,Z149⟩,(R u21 Z1078 21),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨Z473,Z1296,(R u37 Z2287 37),(R Z3206 u122 122)⟩,⟨Z605,Z1496,(R (R Z2461 u44 44) u64 64),Z3517⟩,⟨Z922,(R u101 Z1895 101),(R Z2696 u100 100),Z3742⟩⟩,⟨⟨⟨Z181,Z3936,Z181,Z181⟩,(R u21 Z1130 21),(R (R Z2140 u44 44) u58 58),(R u124 (R u121 Z3028 121) 124)⟩,⟨Z500,(R Z1338 u122 122),Z2341,Z3317⟩,⟨(R u78 Z701 78),(R u63 Z1566 63),Z2488,Z3572⟩,⟨Z945,(R u101 Z1939 101),Z2793,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u101 Z1998 101),Z2842⟩,⟨⟨Z383,Z4063,Z383,Z383⟩,Z1189,(R (R Z2195 u44 44) u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u79 Z544 79),Z1389,(R u78 Z2375 78),Z3412⟩,⟨(R u79 Z775 79),(R (R Z1761 u97 97) u100 100),Z2594,Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,Z2046,Z2893⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2253,(R (R Z3184 u58 58) u64 64)⟩,⟨Z570,(R u21 Z1452 21),(R u79 Z2421 79),Z3488⟩,⟨Z894,(R u36 Z1822 36),Z2645,Z3712⟩⟩,⟨⟨⟨Z155,Z3900,Z155,Z155⟩,(R u21 Z1085 21),(R u57 Z2083 57),(R u121 Z2935 121)⟩,⟨(R Z480 u14 14),(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),(R u63 Z3227 63)⟩,⟨Z614,(R (R Z1521 u14 14) u32 32),Z2472,Z3524⟩,⟨Z926,(R u37 Z1907 37),Z2766,Z3754⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4023,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1141 21),Z2145,(R u121 Z3041 121)⟩,⟨(R u78 Z504 78),Z1352,(R Z2354 u14 14),Z3322⟩,⟨(R u78 Z710 78),(R u79 Z1596 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3578⟩,⟨(R Z957 u17 17),(R u37 Z1959 37),Z2797,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3789,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z969,(R u37 Z1971 37),Z2806⟩,⟨⟨(R u78 Z290 78),Z4032,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1156 85),(R Z2164 u122 122),(R u124 Z3097 124)⟩,⟨Z516,(R (R Z1365 u28 28) u59 59),(R u78 Z2362 78),Z3331⟩,⟨(R u78 Z722 78),(R u36 Z1726 36),(R (R Z2565 u52 52) u58 58),Z3603⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1011 u28 28) u52 52),(R u36 Z2017 36),Z2862⟩,⟨⟨Z402,(R (R Z4072 u32 32) u96 96),Z402,Z402⟩,Z1214,Z2207,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z550 79),Z1422,Z2387,Z3434⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1774 36),(R (R Z2616 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,Z2057,Z2908⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),Z2262,Z3193⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1481 85),Z2439,Z3505⟩,⟨Z901,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u124 Z2678 124),Z3719⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3916,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1108 85),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨(R u78 Z491 78),Z1317,(R u101 Z2322 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1536 78),Z2480,Z3550⟩,⟨(R Z931 u81 81),(R u101 Z1932 101),Z2771,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3816,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z979,(R u101 Z1985 101),(R u63 Z2814 63)⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1167 85),(R Z2169 u122 122),(R u124 (R Z3101 u122 122) 124)⟩,⟨Z528,Z1372,(R u78 Z2368 78),Z3339⟩,⟨(R u79 Z762 79),Z1732,Z2583,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,(R u36 Z2023 36),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1221,Z2218,Z3168⟩,⟨(R u79 Z556 79),(R u124 Z1430 124),(R u63 Z2399 63),Z3445⟩,⟨(R u79 Z808 79),(R Z1791 u33 33),Z2632,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R Z2063 u100 100),(R u57 Z2923 57)⟩,⟨Z462,(R Z1282 u81 81),Z2276,Z3200⟩,⟨Z598,(R u85 Z1488 85),(R Z2457 u44 44),Z3512⟩,⟨(R Z908 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2686,Z3733⟩⟩,⟨⟨⟨Z175,Z3931,Z175,Z175⟩,(R u85 Z1112 85),Z2124,(R u121 Z2944 121)⟩,⟨(R u78 Z497 78),Z1328,Z2332,Z3304⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1546 78),Z2485,Z3568⟩,⟨Z941,(R u101 Z1936 101),Z2790,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z983 u81 81),(R u101 Z1995 101),(R Z2829 u53 53)⟩,⟨⟨Z359,Z4057,Z359,Z359⟩,(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z541,Z1381,Z2372,Z3399⟩,⟨(R u79 Z772 79),Z1757,(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1021,(R u36 Z2030 36),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z429,Z4133,Z429,Z429⟩,Z1235,Z2222,(R (R Z3181 u58 58) u64 64)⟩,⟨Z565,(R u124 Z1440 124),Z2413,Z3471⟩,⟨(R u78 Z816 78),(R (R Z1813 u97 97) u100 100),Z2642,Z3707⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3885,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1080 21),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨Z474,Z1305,(R u37 Z2291 37),(R Z3207 u122 122)⟩,⟨Z610,Z1500,Z2462,Z3519⟩,⟨Z923,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2753,Z3745⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,(R u21 Z1131 21),(R (R Z2141 u44 44) u58 58),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z501,(R Z1339 u122 122),Z2343,Z3318⟩,⟨(R u78 Z704 78),(R u63 Z1571 63),(R u57 Z2490 57),Z3574⟩,⟨Z946,(R u101 Z1941 101),Z2794,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u101 Z2000 101),Z2851⟩,⟨⟨Z387,(R (R Z4068 u32 32) u96 96),Z387,Z387⟩,Z1195,Z2198,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z545 79),Z1390,Z2376,Z3415⟩,⟨(R u79 Z776 79),Z1765,Z2606,Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z2047,Z2894⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1248 57),(R u124 Z2255 124),Z3186⟩,⟨Z576,(R u21 Z1456 21),(R u79 Z2426 79),Z3491⟩,⟨Z896,(R u36 Z1825 36),Z2646,Z3713⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z3903 u32 32) u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1103 85),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨(R Z481 u14 14),(R Z1313 u58 58),(R u101 Z2310 101),(R u63 Z3231 63)⟩,⟨Z615,(R (R Z1524 u14 14) u32 32),Z2473,Z3525⟩,⟨Z927,(R u37 Z1908 37),Z2767,Z3756⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4024,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1142 21),Z2152,(R u124 Z3085 124)⟩,⟨Z505,Z1353,Z2356,Z3323⟩,⟨(R u78 Z718 78),(R (R Z1601 u96 96) u127 127),Z2541,Z3579⟩,⟨(R Z959 u17 17),(R u37 Z1960 37),Z2799,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z1972 37),(R u63 Z2811 63)⟩,⟨⟨(R u78 Z293 78),Z4034,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1157 85),(R Z2166 u122 122),(R u124 Z3098 124)⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),(R u78 Z2365 78),Z3333⟩,⟨(R u78 Z723 78),(R u36 Z1727 36),(R (R Z2567 u52 52) u58 58),Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1013 u28 28) u52 52),(R u36 Z2018 36),Z2863⟩,⟨⟨Z403,(R (R Z4075 u32 32) u96 96),Z403,Z403⟩,Z1215,Z2211,Z3158⟩,⟨(R u79 Z551 79),Z1423,(R u63 Z2388 63),Z3436⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 Z1775 36),(R (R Z2618 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2058 u100 100),Z2909⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),(R u124 Z2265 124),Z3194⟩,⟨Z594,(R u85 Z1482 85),Z2444,Z3508⟩,⟨Z903,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2680,Z3721⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3923,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1109 85),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨(R u78 Z492 78),Z1319,Z2325,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2482,Z3563⟩,⟨(R Z932 u81 81),(R u101 Z1933 101),(R Z2776 u53 53),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,Z980,(R u101 Z1986 101),(R u63 Z2815 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z4050 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1168 85),Z2170,(R u124 (R Z3102 u122 122) 124)⟩,⟨Z532,Z1373,Z2369,Z3341⟩,⟨(R u79 Z765 79),(R Z1737 u33 33),Z2586,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,Z2025,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,Z2219,Z3178⟩,⟨(R u79 Z557 79),Z1434,(R Z2404 u15 15),Z3446⟩,⟨(R u79 Z810 79),Z1808,Z2636,Z3670⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u57 Z2924 57)⟩,⟨Z463,Z1288,(R u37 Z2278 37),Z3204⟩,⟨Z601,(R u85 Z1490 85),(R (R Z2458 u44 44) u64 64),Z3514⟩,⟨Z920,(R u101 Z1889 101),(R u124 Z2688 124),Z3735⟩⟩,⟨⟨⟨Z178,Z3932,Z178,Z178⟩,Z1128,Z2135,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z498 78),(R Z1336 u122 122),Z2335,(R u124 Z3307 124)⟩,⟨(R u78 Z650 78),(R Z1548 u96 96),Z2486,Z3569⟩,⟨Z943,(R u101 Z1937 101),Z2791,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),(R u101 Z1996 101),Z2838⟩,⟨⟨Z378,Z4058,Z378,Z378⟩,Z1180,(R (R Z2193 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨Z542,Z1384,(R u78 Z2373 78),Z3401⟩,⟨(R u79 Z773 79),Z1758,(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,Z2031,Z2887⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),Z2250,(R Z3182 u64 64)⟩,⟨Z566,(R Z1441 u96 96),(R u79 Z2415 79),Z3473⟩,⟨(R u78 Z818 78),(R (R Z1814 u97 97) u100 100),Z2643,Z3708⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3886,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1081 21),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨Z475,(R (R Z1310 u28 28) u58 58),Z2299,(R Z3209 u122 122)⟩,⟨Z612,Z1507,Z2467,Z3521⟩,⟨Z924,Z1905,Z2764,Z3746⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4017,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨(R u78 Z502 78),(R Z1340 u122 122),Z2346,Z3319⟩,⟨(R u78 Z705 78),(R (R Z1574 u15 15) u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3575⟩,⟨Z954,Z1957,Z2795,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,Z2009,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z389,(R (R Z4069 u32 32) u96 96),Z389,Z389⟩,Z1201,Z2201,(R u121 Z3137 121)⟩,⟨Z546,Z1391,Z2382,Z3424⟩,⟨Z777,(R u36 Z1770 36),Z2607,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z2051,Z2900⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),Z2256,Z3187⟩,⟨(R (R Z588 u28 28) u44 44),Z1470,(R Z2429 u127 127),Z3495⟩,⟨Z897,(R u36 Z1831 36),Z2674,Z3715⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3907,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1104 85),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨(R u78 Z486 78),(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z616,(R (R Z1526 u14 14) u32 32),Z2474,Z3540⟩,⟨Z928,(R u37 Z1910 37),Z2768,Z3758⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4025,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1143 21),Z2154,(R u124 Z3088 124)⟩,⟨Z509,Z1358,Z2358,Z3325⟩,⟨(R u78 Z719 78),Z1712,Z2560,Z3591⟩,⟨(R Z962 u17 17),(R u37 Z1961 37),(R Z2802 u117 117),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u37 Z1974 37),Z2812⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z4035 u32 32) u96 96),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1159 85),(R Z2167 u122 122),(R u124 (R Z3099 u122 122) 124)⟩,⟨Z521,Z1369,Z2366,Z3335⟩,⟨(R u79 Z756 79),(R u36 Z1728 36),Z2579,Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1014 u28 28) u52 52),Z2019,Z2869⟩,⟨⟨Z404,(R (R Z4077 u32 32) u96 96),Z404,Z404⟩,Z1218,Z2214,Z3166⟩,⟨Z554,(R u124 Z1424 124),(R u63 Z2390 63),Z3437⟩,⟨(R u79 (R u78 Z805 78) 79),Z1782,(R (R Z2619 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R Z2060 u100 100),Z2910⟩,⟨Z455,(R u121 Z1277 121),(R u124 Z2268 124),Z3198⟩,⟨Z595,(R u85 Z1484 85),Z2450,Z3509⟩,⟨(R Z904 u17 17),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u124 Z2682 124),Z3722⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,(R u85 Z1110 85),(R Z2112 u97 97),(R u121 Z2942 121)⟩,⟨Z495,Z1325,Z2329,(R u124 Z3301 124)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1544,Z2483,Z3564⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),(R Z2777 u53 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u101 Z1987 101),(R u63 Z2823 63)⟩,⟨⟨(R Z349 u69 69),Z4054,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2181,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R Z533 u15 15),Z1375,(R u78 Z2370 78),Z3375⟩,⟨(R u79 Z766 79),Z1755,(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨Z87,Z3839,Z87,Z87⟩,Z1018,(R u36 Z2028 36),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z411 1),Z4125,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2220,(R (R Z3179 u58 58) u64 64)⟩,⟨Z558,(R u124 Z1435 124),Z2409,Z3447⟩,⟨(R u79 Z812 79),Z1810,Z2639,Z3680⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u21 Z1077 21),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨Z469,Z1294,(R u37 Z2285 37),(R Z3205 u122 122)⟩,⟨Z603,(R u85 Z1493 85),(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨Z921,(R u101 Z1891 101),(R u124 Z2691 124),Z3737⟩⟩,⟨⟨⟨Z179,Z3933,Z179,Z179⟩,Z1129,(R (R Z2138 u44 44) u58 58),(R u124 (R u121 Z3027 121) 124)⟩,⟨Z499,(R Z1337 u122 122),Z2340,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u78 Z651 78),Z1553,Z2487,Z3570⟩,⟨Z944,(R u101 Z1938 101),Z2792,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),(R u101 Z1997 101),Z2839⟩,⟨⟨Z379,Z4061,Z379,Z379⟩,Z1182,(R (R Z2194 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨(R u79 Z543 79),Z1388,(R u78 Z2374 78),Z3403⟩,⟨(R u79 Z774 79),(R (R Z1760 u97 97) u100 100),(R Z2593 u122 122),Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1029,Z2045,Z2889⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R u124 Z2252 124),(R Z3183 u58 58)⟩,⟨Z567,(R u21 Z1449 21),(R u79 Z2417 79),Z3475⟩,⟨Z883,(R u36 Z1819 36),Z2644,Z3710⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3895,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1083 21),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z479,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨Z613,Z1518,Z2471,Z3522⟩,⟨Z925,(R u37 Z1906 37),Z2765,Z3752⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4019 u32 32) u96 96),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1140 21),Z2144,(R u121 Z3040 121)⟩,⟨(R u78 Z503 78),Z1341,(R Z2351 u14 14),Z3321⟩,⟨(R u78 Z709 78),(R u79 Z1591 79),(R u121 Z2516 121),Z3577⟩,⟨Z956,Z1958,Z2796,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,Z2011,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z400,(R (R Z4070 u32 32) u96 96),Z400,Z400⟩,(R Z1203 u32 32),Z2203,(R u121 Z3138 121)⟩,⟨Z547,Z1392,Z2383,Z3432⟩,⟨Z795,(R u36 Z1771 36),Z2613,Z3658⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,Z2052,Z2906⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),(R u124 Z2259 124),Z3188⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1475 85),Z2435,Z3500⟩,⟨Z898,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u124 Z2675 124),Z3716⟩⟩,⟨⟨⟨Z158,Z3910,Z158,Z158⟩,(R u85 Z1106 85),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨Z488,Z1315,(R u101 Z2317 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z617,(R u78 Z1532 78),Z2477,Z3545⟩,⟨Z929,(R u37 Z1911 37),Z2769,Z3759⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4026,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1144 21),Z2156,(R u124 Z3095 124)⟩,⟨Z512,(R (R Z1363 u28 28) u59 59),(R u78 Z2359 78),Z3327⟩,⟨(R u78 Z720 78),(R u36 Z1723 36),(R (R Z2562 u52 52) u58 58),Z3598⟩,⟨Z967,(R u37 Z1969 37),(R Z2803 u117 117),Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
