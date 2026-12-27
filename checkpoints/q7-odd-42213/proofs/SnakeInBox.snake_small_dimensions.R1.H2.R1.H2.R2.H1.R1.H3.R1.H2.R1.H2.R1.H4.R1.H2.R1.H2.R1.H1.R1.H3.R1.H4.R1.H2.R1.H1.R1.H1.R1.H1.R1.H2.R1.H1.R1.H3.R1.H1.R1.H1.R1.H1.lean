import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2612671 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 117111747322053) (lf 7449927759)) (node (node (lf 110511187370119) (lf 1335416) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 100344827939109294114897932) (lf 3187075)) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751733905) (lf 14698602707) (lf 3473719)) (node (lf 87971199107220) (lf 139101174472861) (lf 1008928926440472734) (lf 3309935))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 11611218085) (lf 56629748359175) (lf 9445818464107210014896)) (node (node (lf 7379454317793767399556) (lf 11275272232) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1433647) (lf 100949364644900102929432590) (lf 3178761)) (node (node (lf 117110136283269) (lf 13422649416) (lf 117110136283269) (lf 117110136283269)) (lf 103366241173652) (lf 1540282755446259734) (lf 3342661)) (node (lf 1286173) (lf 4228341815) (lf 15906709701) (lf 3539321))) (node (node (node (lf 2617368583) (lf 131951999451166) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 1477224663142154308) (lf 1024121)) (node (node (lf 113810124972175) (lf 105565330604086) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 62127843418185) (lf 3490073)) (node (node (lf 84022336846697872777953286) (lf 15772336214) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107989974220161190) (lf 53332555767885) (lf 3359055)) (node (lf 1302559) (lf 1441187619047702576) (lf 15638012073) (lf 100065222246416))) (node (node (node (lf 22541666164743) (lf 13423108168) (lf 22541666164743) (lf 22541666164743)) (lf 792726454291169416) (lf 1925325) (lf 140754468946108)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 123709085556937) (lf 3424553)) (node (node (lf 118209782210711) (lf 16108052592) (lf 118209782210711) (lf 118209782210711)) (lf 35738221912093) (lf 53332689936415) (lf 3408225)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 16980517101) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 12080873500) (lf 1597573) (lf 1597573)) (lf 8265006124671624773776) (lf 117111478853765) (lf 131407344681134)) (node (node (lf 110510650499205) (lf 100066832859176) (lf 110510650499205) (lf 110510650499205)) (lf 7315365933) (lf 15906480325) (lf 3260675)) (node (node (lf 99516339626131) (lf 1597547) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 1531274456545656852) (lf 3277117)) (node (lf 1269787) (lf 139100905906333) (lf 1585320401457348688) (lf 3457393))) (node (node (node (lf 10000343173) (lf 12080889886) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 98531217821735768159698950) (lf 9445818463007429755056)) (node (node (lf 112709673787525) (lf 1474627) (lf 112709673787525) (lf 112709673787525)) (lf 7449485359) (lf 14966972615) (lf 3440913)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 1108007568553951382) (lf 3375433)) (node (lf 10478020865789331144716) (lf 4228243487) (lf 129757943185604) (lf 3416479))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (lf 783718705347707014) (lf 128107132035271) (lf 16577650871)) (node (node (lf 113811198697607) (lf 116560447045686) (lf 113811198697607) (lf 113811198697607)) (lf 8781505959783715618958) (lf 53331750363153) (lf 3326235)) (node (node (lf 118207768879251) (lf 15033221216) (lf 118207768879251) (lf 118207768879251)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3391829)) (node (lf 88521357615255) (lf 175926223011888) (lf 893035) (lf 109960827043856))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957384) (lf 1794243) (lf 25636487262)) (node (node (lf 10403094675) (lf 12885778496) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 123709085556881) (lf 3162411)) (node (node (lf 7896026205551422750854) (lf 16913358972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11658900734477227884572) (lf 6376054815) (lf 3514795)) (node (lf 123705863954585) (lf 565315) (lf 139104396091565) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 319523) (lf 13758931077) (lf 62129722499121)) (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 1695823) (lf 3350935)) (node (node (lf 99516339658901) (lf 983107) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 117112082825364) (lf 3440961)) (node (lf 102815008792731) (lf 1564735) (lf 193520556802128) (lf 3309941))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 118211393151111) (lf 2023603)) (node (node (lf 918828891648401540) (lf 14362771542) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 14966972559) (lf 3277077)) (node (node (lf 30238650343447) (lf 14227955796) (lf 30238650343447) (lf 30238650343447)) (lf 170428463505430) (lf 1794139) (lf 3539273)) (node (lf 103914654638235) (lf 106115691372703) (lf 129757942939812) (lf 3473791))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 1333091880732508196) (lf 8560226109437932765320) (lf 16846119099)) (node (node (lf 10035389090457605734408) (lf 12214689846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 3522847)) (node (node (lf 100615582834823) (lf 15033368672) (lf 100615582834823) (lf 100615582834823)) (lf 12819341499) (lf 1826911) (lf 3424599)) (node (lf 7010483411371519295630) (lf 141300197744817) (lf 1925347) (lf 9664512016))) (node (node (node (lf 40133852274697) (lf 1335398) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 5436448837) (lf 141304224686305)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 132505178546321) (lf 3309867)) (node (lf 153933305790484) (lf 103916399665309) (lf 123710025162959) (lf 3457383)) (node (lf 88521223381137) (lf 1728707) (lf 15906480301) (lf 116558433779736)))) (node (node (node (node (lf 872488965) (lf 10469818396) (lf 872488965) (lf 872488965)) (lf 1859747) (lf 47834058006599) (lf 1657386792527724592)) (node (node (lf 7379382255801213173892) (lf 11275124776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992653) (lf 6375989319) (lf 3514795)) (node (node (lf 117110136316053) (lf 116561655005256) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 52232641372183) (lf 3547567)) (node (lf 120409073901723) (lf 35738356211743) (lf 1153045214564843680) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 963883583311200390) (lf 1859795)) (node (node (lf 87420906365063) (lf 1925300) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 62127843434569) (lf 3375385)) (node (node (lf 47832447000599) (lf 138552693194836) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 1126021967331868826) (lf 3260747)) (node (lf 846764701413228692) (lf 864796144299327662) (lf 196819494158374) (lf 9663963152))) (node (node (node (lf 13355901063) (lf 1597475) (lf 13355901063) (lf 13355901063)) (lf 97318121824393) (lf 12175328519692063703106) (lf 1711436585126035516)) (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 114912858284177) (lf 3227943)) (node (node (lf 118208171532435) (lf 16107044966) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3277149)) (node (lf 8191210140627843072142) (lf 141300197630113) (lf 68727060930605) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 1925283) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 6241755205) (lf 141304157569248)) (node (node (lf 15944596496389) (lf 14228676692) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 8855446076609906966672) (lf 3211569)) (node (lf 88520954929301) (lf 106115557138589) (lf 122609976598687) (lf 3309933)) (node (lf 123708011454621) (lf 42336097181701) (lf 62129856897103) (lf 10201423896))))) (node (node (node (node (node (lf 1106053) (lf 10469269532) (lf 1106053) (lf 1106053)) (lf 7084274890716363292816) (lf 13758963909) (lf 7449927727)) (node (node (lf 110512261111943) (lf 16912449571) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 14027432133) (lf 3195139)) (node (node (lf 10182981046450943836164) (lf 835651) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132504104607913) (lf 14430134419) (lf 3506487)) (node (lf 84122707067016) (lf 103915996946589) (lf 1004422578034032798) (lf 3342703))) (node (node (node (lf 4630683653) (lf 10603487262) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 56630687883271) (lf 8892402629997261095088)) (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 14027448519) (lf 3211535)) (node (node (lf 6641530511650192507012) (lf 15772221512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517749035156) (lf 1540282755446259734) (lf 3227975)) (node (lf 33537050976269) (lf 4228341791) (lf 15906709669) (lf 3187075))) (node (node (node (lf 2617434119) (lf 10604183582) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1477220814650114056) (lf 991317)) (node (node (lf 113811198713999) (lf 12214362166) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 62128917192781) (lf 3522841)) (node (node (lf 84023517546408279781031942) (lf 131955757547606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1107989974220161174) (lf 68725987057749) (lf 3178833)) (node (lf 10551960982613777399830) (lf 175926223028284) (lf 132506789159081) (lf 105562780467216))) (node (node (node (lf 40133852209159) (lf 14227767331) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957412) (lf 1695939) (lf 139105000063164)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 132505178579145) (lf 3457321)) (node (node (lf 118209782145159) (lf 983147) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311917) (lf 6510338079) (lf 3440993)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 16175177933) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 8265006124671490523280) (lf 13490495621) (lf 1974385)) (node (node (lf 92919001325701) (lf 105564391079976) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 13758931085) (lf 3293443)) (node (node (lf 117108525670547) (lf 1925315) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320616) (lf 117112149942421) (lf 3350935)) (node (lf 10404369013426366930962) (lf 7084401006900703232156) (lf 1585320401457348688) (lf 3482023))) (node (node (node (lf 11074084997) (lf 100066161770526) (lf 11074084997) (lf 11074084997)) (lf 12148056197) (lf 118211393167559) (lf 2056439)) (node (node (lf 95118293082253) (lf 1597620) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 16040714439) (lf 3457297)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 1108003719927611542) (lf 3424585)) (node (lf 10478164980977407000588) (lf 106115691405495) (lf 129757943185572) (lf 3359103))) (node (node (node (lf 10134560903) (lf 1474595) (lf 10134560903) (lf 10134560903)) (lf 819750800901554310) (lf 114912455614601) (lf 3080313)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 62127843385361) (lf 3440925)) (node (node (lf 87421443301511) (lf 15033262176) (lf 87421443301511) (lf 87421443301511)) (lf 1531963) (lf 68725987057693) (lf 3424597)) (node (lf 122608365609119) (lf 106115691421873) (lf 909419) (lf 116557896908816))) (node (node (node (lf 40133852209157) (lf 15033172003) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915941000) (lf 1925339) (lf 25636487230)) (node (node (lf 10403111059) (lf 15772155968) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 132505178579089) (lf 3195179)) (node (node (lf 1253401) (lf 16107110512) (lf 1253401) (lf 1253401)) (lf 106115557187765) (lf 105784551419033653416149022) (lf 3539297)) (node (lf 106113677910161) (lf 581699) (lf 132507057627309) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 14295801989) (lf 1657386792662171728)) (node (node (lf 110511187435657) (lf 116559507521576) (lf 110511187435657) (lf 110511187435657)) (lf 12684992677) (lf 5436465223) (lf 3416479)) (node (node (lf 117108525703317) (lf 1597560) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 117112082825364) (lf 3473729)) (node (lf 120407194837147) (lf 35738356244535) (lf 140752589668560) (lf 3252619))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 963883583378350274) (lf 2056419)) (node (node (lf 918828892453707908) (lf 15033860192) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 8781650092566125265038) (lf 3211543)) (node (node (lf 47830836387863) (lf 15772319828) (lf 47830836387863) (lf 47830836387863)) (lf 170427993604118) (lf 6376104027) (lf 3162443)) (node (lf 88521223348365) (lf 106115691307167) (lf 61029808136231) (lf 3506559))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (lf 1333088032240467976) (lf 1044945627757707400) (lf 2072701)) (node (node (lf 114910844690577) (lf 15772074038) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605737) (lf 101553901350691461298487312) (lf 3178789)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 12685107379) (lf 53332690034775) (lf 3473751)) (node (lf 8191075032088930599054) (lf 141300197744801) (lf 2056427) (lf 15771762704))) (node (node (node (lf 40134926016521) (lf 876579) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 6241787981) (lf 141304224686273)) (node (node (lf 15944596496403) (lf 13422362691) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 132506252353681) (lf 3326251)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 123710025162911) (lf 3506535)) (node (lf 106113677893785) (lf 1859779) (lf 9298240007368015970476) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 15771861020) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 56630151028807) (lf 141303419363505)) (node (node (lf 7379454313395251101828) (lf 11275165736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 7449731143) (lf 3547567)) (node (node (lf 99516339626117) (lf 117661166649416) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 188022797295686) (lf 3178821)) (node (lf 837756402579759250) (lf 4362592311) (lf 1153045214564843680) (lf 3449251))) (node (node (node (lf 1105927) (lf 10604036126) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 1646665) (lf 1859763)) (node (node (lf 96216999387271) (lf 16107602032) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 62128917192783) (lf 3408153)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 135802505322647) (lf 53332555817045) (lf 3293515)) (node (lf 846764701413228684) (lf 864796144299262110) (lf 1612349146650951718) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 128104984289447) (lf 1695949) (lf 141304224768189)) (node (node (lf 7674638256168252850316) (lf 12885450816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 132506252353743) (lf 3309863)) (node (node (lf 118209782145171) (lf 983142) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 6510338135) (lf 3211615)) (node (lf 8191210140077751713934) (lf 869299194305052832) (lf 62129722466349) (lf 85772107743256))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 7315497029) (lf 141304157438144)) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 14430150867) (lf 3309873)) (node (lf 88520954912905) (lf 139101174472885) (lf 1008928926708973774) (lf 3342701)) (node (lf 106113677861009) (lf 46734143692805) (lf 62129856897071) (lf 15771828248))))) (node (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (lf 8264866511433774596240) (lf 112713432342661) (lf 110620845065368920025317422)) (node (node (lf 84122371432581) (lf 16912769148) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 15906513101) (lf 3227907)) (node (node (lf 99516071190675) (lf 1597542) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 1744981) (lf 3522871)) (node (lf 87971199107208) (lf 139100905971885) (lf 1843297) (lf 3375473))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (lf 12148088997) (lf 98530627489893313900199942) (lf 9445818464107209818288)) (node (node (lf 24740957921293) (lf 12215287862) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 14966989007) (lf 3293455)) (node (node (lf 7822122132367603810436) (lf 131954818023496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 1108007568553951430) (lf 3293511)) (node (lf 51131384569877) (lf 4228309039) (lf 15637979301) (lf 3219847))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1477224663142154248) (lf 1024085)) (node (node (lf 96217938911367) (lf 13087719478) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 53331750395921) (lf 3244315)) (node (node (lf 87421443301523) (lf 14362280022) (lf 87421443301523) (lf 87421443301523)) (lf 1107986125593821334) (lf 53332555767837) (lf 3211601)) (node (lf 10551960982613777399822) (lf 1441187619047702576) (lf 131957033337000) (lf 9664225296))) (node (node (node (lf 40134925950983) (lf 14228414548) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 1794255) (lf 140754468831420)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 114912724066449) (lf 3506473)) (node (node (lf 6715326495144419672198) (lf 1925240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311901) (lf 6376087639) (lf 3473761)) (node (lf 88521357598865) (lf 1153027620096835744) (lf 16175177901) (lf 12080840728)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 14295867589) (lf 62129856946257)) (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 12685025453) (lf 15906480269) (lf 3318163)) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (lf 8855234388183685070992) (lf 14295908548) (lf 3375425)) (node (lf 10404369013426501148690) (lf 9298023808194401632412) (lf 193520556818524) (lf 3506545))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 113812943986823) (lf 2023651)) (node (node (lf 112710479126669) (lf 13423247432) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 13893165199) (lf 3522833)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 1108007568553853078) (lf 3457353)) (node (lf 10478164998020038606868) (lf 106115691405471) (lf 127558517031076) (lf 3383707))) (node (node (node (lf 11208302727) (lf 1474723) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 1044949476249747652) (lf 16980599003)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 62128917192721) (lf 3522845)) (node (node (lf 100615985504407) (lf 15772418144) (lf 100615985504407) (lf 100615985504407)) (lf 4228358203) (lf 68725718491165) (lf 3539285)) (node (lf 122606218076311) (lf 106115691421857) (lf 1941739) (lf 117657408552976))) (node (node (node (lf 40134925950981) (lf 15033720928) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 1053962173398220994) (lf 25636356158)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 132506252353737) (lf 3244331)) (node (node (lf 13745439023113) (lf 138554572243056) (lf 13745439023113) (lf 13745439023113)) (lf 106115557187741) (lf 123710025195735) (lf 3359079)) (node (lf 123705863954577) (lf 1614019) (lf 16980484301) (lf 13087473688)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368227) (lf 7822338331541218279556) (lf 1657386792662171696)) (node (node (lf 110512261177481) (lf 117659019165736) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 6376005711) (lf 3449251)) (node (node (lf 99516071190661) (lf 16912449603) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 14295793812) (lf 3506497)) (node (lf 102815008776339) (lf 4362592315) (lf 123709957996704) (lf 3375481))) (node (node (node (lf 13221666949) (lf 116558836432926) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 927851487757353094) (lf 2056403)) (node (node (lf 17043571204103) (lf 1474662) (lf 17043571204103) (lf 17043571204103)) (lf 91277957943850287122137102) (lf 1712209) (lf 3277079)) (node (node (lf 30238247673863) (lf 131955623329876) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 16846151899) (lf 3195211)) (node (lf 6936696433977169445004) (lf 105015911309471) (lf 196819964190790) (lf 3539327))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (lf 1333091880732508168) (lf 1044949476249747592) (lf 8389369917)) (node (node (lf 6493974569610265067656) (lf 131953610063926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672361) (lf 123709085573321) (lf 3309861)) (node (node (lf 118209782161559) (lf 876646) (lf 118209782161559) (lf 118209782161559)) (lf 12685107355) (lf 6510338139) (lf 3490135)) (node (lf 8191210140627843104918) (lf 106115557105825) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 40134926082057) (lf 1925155) (lf 40134926082057) (lf 40134926082057)) (lf 1925293) (lf 7315529805) (lf 141304224555201)) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 8855446076609906966728) (lf 3457327)) (node (lf 153933305790472) (lf 139100906021021) (lf 123710025097375) (lf 3539303)) (node (lf 123705863938201) (lf 1613893) (lf 1957999) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (lf 1315075282931302404) (lf 56630687899719) (lf 141303419314385)) (node (node (lf 7379454317793297612932) (lf 15771959336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218125) (lf 5302181903) (lf 3383707)) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (lf 103915996881045) (lf 188022797295638) (lf 3227973)) (node (lf 981886983818403986) (lf 4362592303) (lf 140752589553824) (lf 3473785))) (node (node (node (lf 1543577607) (lf 10604077086) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 40136939708425) (lf 1728691)) (node (node (lf 113809185431687) (lf 1474680) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 53331750412305) (lf 3424537)) (node (node (lf 47832447049751) (lf 14362132566) (lf 47832447049751) (lf 47832447049751)) (lf 135801968320663) (lf 68725987057755) (lf 3342667)) (node (lf 846763051944411276) (lf 1581121) (lf 16175145161) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 1597603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 1679555) (lf 140754468946156)) (node (node (lf 7674638256168252850312) (lf 13087801408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 123709085573265) (lf 3326247)) (node (node (lf 100615985488007) (lf 16912449638) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026781) (lf 53332690001951) (lf 3318163)) (node (lf 88521357631641) (lf 1153027620231151792) (lf 13429788193594314407980) (lf 86871619387416))) (node (node (node (lf 110510650499207) (lf 16107462768) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 7315628109) (lf 141303352131776)) (node (node (lf 46730922074117) (lf 14362894422) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607917) (lf 14698586323) (lf 3359031)) (node (lf 720660063086346376) (lf 106115557073053) (lf 1008928926708973726) (lf 3244399)) (node (lf 123705863905425) (lf 11953832472922519257092) (lf 7584211023) (lf 131951596797976))))) (node (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 8265006124671624773784) (lf 14295834821) (lf 132507191861423)) (node (node (lf 92918464454789) (lf 12080971816) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 14027432077) (lf 3252619)) (node (node (lf 117108257235091) (lf 1925187) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 51132995510293) (lf 3244349)) (node (lf 87971199090824) (lf 139100905971869) (lf 53332690051153) (lf 3441009))) (node (node (node (lf 9463472261) (lf 92369580261406) (lf 9463472261) (lf 9463472261)) (lf 11342749829) (lf 98531217785703672605851654) (lf 9445818464106941382832)) (node (node (lf 86321394720901) (lf 12886376512) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 16040730831) (lf 3326223)) (node (node (lf 1237015) (lf 13422755912) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 999917328870719638) (lf 3342663)) (node (lf 51131384569869) (lf 4228309023) (lf 15906414757) (lf 3391869))) (node (node (node (lf 79187223900077411688054791) (lf 11274616867) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100617059360903) (lf 1477224663142137864) (lf 204517485248596)) (node (node (lf 113810124955783) (lf 109963377180726) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 62128917192777) (lf 3293467)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974220062870) (lf 68725987057741) (lf 3375445)) (node (lf 10551960982613777367054) (lf 175926223028272) (lf 1925227) (lf 13087408144))) (node (node (node (lf 13745036271621) (lf 14362001443) (lf 13745036271621) (lf 13745036271621)) (lf 1044928033423917192) (lf 1925327) (lf 7449862207)) (node (node (lf 10134659219) (lf 12885737536) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 132506252353741) (lf 3522857)) (node (node (lf 7895918115861830975622) (lf 16912449643) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570745373) (lf 6376054863) (lf 3490145)) (node (lf 106113677910169) (lf 1597507) (lf 139104396091597) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 303139) (lf 117111747289221) (lf 62129856716849)) (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (lf 11879686285) (lf 1062963875027648652) (lf 3326211)) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320592) (lf 14295908500) (lf 3408193)) (node (lf 87421711769747) (lf 9298010295745849426076) (lf 193520556818512) (lf 3539313))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 118210990497927) (lf 2023635)) (node (node (lf 112710479093893) (lf 14228553812) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 16040845519) (lf 3178773)) (node (node (lf 17044108140551) (lf 14227914836) (lf 17044108140551) (lf 17044108140551)) (lf 170428463505446) (lf 9076798001593970114710) (lf 3490121)) (node (lf 88521223397525) (lf 106115691372719) (lf 129757540286628) (lf 3441023))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 10920688686960707141640) (lf 936859236700815496) (lf 16980598971)) (node (node (lf 10035389090457605750792) (lf 12214648886) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62125695688745) (lf 101553310987325458780586000) (lf 3490079)) (node (node (lf 118208171548823) (lf 131956428636256) (lf 118208171548823) (lf 118208171548823)) (lf 4094124059) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 122608365592727) (lf 106115691323553) (lf 1958123) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 835619) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 1679437) (lf 210014103650366)) (node (node (lf 7748434236364146507923) (lf 12885884992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 123709085524113) (lf 3260715)) (node (node (lf 1261021641035644936) (lf 16912449656) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472891) (lf 123710025195679) (lf 3424615)) (node (lf 123708011454623) (lf 1630403) (lf 16980484269) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 1466531) (lf 1630279) (lf 1657386792661942320)) (node (node (lf 110512261243017) (lf 123156577386536) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 7449747535) (lf 3482023)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 12550856883) (lf 1761367) (lf 3522881)) (node (lf 120407194820755) (lf 35738356211759) (lf 140752589668512) (lf 3408249))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 963880284776317062) (lf 2056371)) (node (node (lf 9961593105864873598982) (lf 1474667) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702695) (lf 53331750412361) (lf 3293463)) (node (node (lf 47830433718279) (lf 14228062292) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036613654) (lf 14967070875) (lf 3244363)) (node (lf 720662262378037388) (lf 105015642808479) (lf 196819964190758) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 548899) (lf 11208417415) (lf 11208417415)) (lf 1333091880732491784) (lf 1044949476249731208) (lf 68726792364093)) (node (node (lf 7674566190327676371080) (lf 12214796342) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 132505178595529) (lf 3211559)) (node (node (lf 100615985488019) (lf 1925222) (lf 100615985488019) (lf 100615985488019)) (lf 12819325083) (lf 53332690034719) (lf 3539287)) (node (lf 8191210140627843104910) (lf 141300197728433) (lf 68727060930637) (lf 9664659472))) (node (node (node (lf 79791760605864921497911300) (lf 1335403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 5436448781) (lf 141303419248833)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 8855378520966094717072) (lf 3178801)) (node (lf 153933305774088) (lf 106115557138605) (lf 122610245099679) (lf 3178861)) (node (lf 106113677893777) (lf 46734412161093) (lf 7584211047) (lf 10201382936)))) (node (node (node (node (lf 1409392645) (lf 10469965852) (lf 1409392645) (lf 1409392645)) (lf 99517413531813) (lf 47833655336967) (lf 9445818464107210014928)) (node (node (lf 7379454317793767399558) (lf 131952670539816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8707709976289488437388) (lf 7449862223) (lf 3490055)) (node (node (lf 117110136348821) (lf 13422608456) (lf 117110136348821) (lf 117110136348821)) (lf 103366241173668) (lf 188022327394326) (lf 3293509)) (node (lf 981886983952621714) (lf 4362592287) (lf 15906660549) (lf 3506553))) (node (node (node (lf 4764803079) (lf 15771877406) (lf 4764803079) (lf 4764803079)) (lf 88859811120685952352403462) (lf 44535120453641) (lf 1126035161941164210)) (node (node (lf 96217938927759) (lf 16912908412) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 53331750395977) (lf 3473689)) (node (node (lf 47832446984199) (lf 14362173526) (lf 47832446984199) (lf 47832446984199)) (lf 855784546461073558) (lf 53332555816989) (lf 3391821)) (node (lf 846764701413179532) (lf 1441187619047702576) (lf 16175145129) (lf 12080775184))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (lf 128104984289417) (lf 1794253) (lf 1153060609606910140)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 132505178595473) (lf 3375401)) (node (node (lf 118208171532423) (lf 16107044971) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311931) (lf 6510338127) (lf 3375457)) (node (lf 88521357631633) (lf 1153027620231151776) (lf 13429788191944845393964) (lf 10200834072))) (node (node (node (lf 92919001325703) (lf 983075) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 6241755149) (lf 3162371)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833297) (lf 14295916691) (lf 3424567)) (node (lf 720660063086346376) (lf 139101174472877) (lf 1008928926708908190) (lf 3285391)) (node (lf 123708011454617) (lf 11953868503918561476612) (lf 7584210991) (lf 10201530392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x198a4b8c41d0a35 0x18c41a3497386b6 0x1e6c3b1433f867e 0x16344bac6bd068f) (w 0x25e6188834292ef 0x12ca4bdc3a70cd9 0x67c2ba81d900b2 0x25f613b82b9057a)) (q (w 0x1ae434e874f0a41 0x26062ae897f82ea 0x1ca44c1c7ad0e9d 0x10742218521130b) (w 0x1a5c3b885b8930f 0x8d429086978ea6 0x1eb437e4989883a 0xcc44c6c6b91317))) (q (q (w 0x25ea4c8c171131f 0x1ea43d349938ac6 0x265e09c8170932b 0x3624ccc5f70cd5) (w 0x266e23680b3017a 0x19344cec5e10cb9 0x6bc074819a933f 0x26864c186b8835f)) (q (w 0x1ebc33649a38a3a 0x143a4d2c7510d2a 0x26a632e89a78c6a 0x1eaa4d5c13d0661) (w 0x52c00a49ad8f5a 0x4f428f49af828a 0x26ce4d2851c9363 0x14b24dac13d0ad2)))) (q (q (q (w 0x10ac293c5270c5e 0x1024288452d8ae2 0x1eac33749b78242 0x178445f49b98d3a) (w 0x178449c49bb9176 0x18ac32e49bd926a 0x23c40f78844937f 0x7a40c249c192a6)) (q (w 0xeb41d9827a9387 0x271e1128266938b 0x1c324e4c1190a1d 0x23ba4dcc3bf1372) (w 0x272e4a8884303de 0x1cd24e6c7a90e1d 0x1eb43af49cf8f4a 0x163c4e9c7ab13a3))) (q (q (w 0x1a743d5866c93ab 0x1d4a4ecc70d13af 0x19a24edc7710f16 0x1ea43a449dd8f56) (w 0x27862f085a893bf 0x162c4e8c9d10e9d 0x278e4e8851a8b17 0x1c544f2c7690ecd)) (q (w 0x19b24f4c58f13cf 0x100428649eb93aa 0x27b621785268803 0x1c324f7c39b0cd9) (w 0x1c341e349f18f5a 0x19ac4f9c7ab0d3a 0x506359814093eb 0xcbc359c98b0e19))))) (q (q (q (q (w 0x202408c881293ef 0x27ee318832093f3 0xcba4fec2f504f5 0xf1a156c2b1055a) (w 0xc0c1f249ff8736 0x280e276859c9403 0x281648c81191159 0x2322503c7ad0f09)) (q (w 0x24da504c8a50232 0x1992505c8bd0232 0x1a3435b4a0d8bc2 0x1ade31b865e8d1b) (w 0x24d2507c225063d 0x1cea508c8bb0232 0x9bc22c86f10eba 0x285612283449427))) (q (q (w 0x43450bc3150641 0x127624e851a9433 0xc9a50dc42f0029 0xdec3304a1d843e) (w 0x1a543a58508943f 0x6ae2a281ab0d96 0x1b2e13786910de5 0x146a379c4fb0a1d)) (q (w 0x91419f474b882e 0x288e1c386609443 0x163a512c64f04f5 0x1d9c2c74a278ab6) (w 0x44c45747678d32 0x19ba4fcc9f90222 0x1c444ff4a298bee 0x9ea515c7990d2a)))) (q (q (q (w 0x244c00a4a2d8516 0x179c33249139102 0x28c61c38320945f 0x28c2519c241067d) (w 0x27cc3374a318622 0x28de4f9866c946b 0x101c192863d0a25 0x7fc4534a39844a)) (q (w 0xfbc50d4a3b9166 0x24b40ff88e09437 0x84c10a8266947b 0x1e663cd8798947f) (w 0x15b44f64a418e22 0x29163d6876c9487 0xd12523c5e10c3d 0x14e2524c62f0c7a))) (q (q (w 0x1bc41374a4b8c9a 0x1eae50387aa8de3 0x17dc503c66f0c2e 0x1a742a889dc949b) (w 0x293e4f9899893bb 0x1d7c34e874f0a39 0x61a529c58f14a3 0x5252ac1f30222)) (q (w 0x524418c8251062 0x20da52bc14f02a6 0x295c43488fd135e 0x21944d7883494af) (w 0x19241a249af91f2 0x85410b885114b3 0x29762ad8a5294b7 0x297e0f9838107c9)))))) (q (q (q (q (q (w 0xf0a530c6b30785 0x24c0bf4a638736 0x299e209851094cb 0xcba196c6b30659) (w 0x1a7437e86b38736 0xe6c530832e94d3 0x1e9e4e687a694c3 0x29ae370879b0e21)) (q (w 0x16b2534ca690e19 0x156c28d4a6d880e 0x1a643aa851a94df 0xe6c2ad832f0e06) (w 0x29c63cd87508d33 0x29d628d8a738f5e 0x1caa53bc39f078d 0x29ee3b18a798f36))) (q (q (w 0x29fe2c78a7d888a 0x1ebc37fc79b0dfd 0x2a0e336832f1503 0x1a12542c0730f6d) (w 0x2a1e00086ed0f26 0x1b82544c38504f5 0x2a363c38a8b8f36 0x146a544c3731511)) (q (w 0x94a34ac6950ea2 0x1e4c39b4751804a 0x2a461888322951f 0x16a2549c1930a71) (w 0xe2413d4a958bda 0x274c336437586ea 0x27ae2b189ea952f 0xd5c1dc4a99873e)))) (q (q (q (w 0x1a3a1dcc1d903a6 0xc54077468f8d22 0xed4149827a8d23 0xc444bc83230642) (w 0x1ecc4f285889537 0x1d563b48754953b 0x42450b4a9f8e06 0x2a861c8866c942f)) (q (w 0xeac1ef4aa38686 0x2a9e4f383c2954b 0x278c2c64aa98b1a 0x2aae263859093c7) (w 0x1484556ca9f0665 0x26060998980955f 0x1b94558c7690e5d 0x1b0e34d86c29567))) (q (q (w 0x13342c74ab582ee 0x1a1c3428000956f 0xafc15b83dc8d0b 0x25de4bb81768d0f) (w 0x5d255cc19103a9 0x158c41b4abb80de 0x1b2c3c14abd8ab6 0x2b0625a8622957f)) (q (w 0x1b82561c311063d 0x1a6c3734347868e 0x1a6e34d87048dc3 0x1d4373c4c70889) (w 0x2b160c881ba8e0b 0x2b0a543ca8704dd 0x29ec2c84ac78452 0x2b2e26384409593))))) (q (q (q (q (w 0x110a376c6ed04dd 0x1cdc22c4acd80ea 0x2b3e1b5827a8e6f 0x2b461c1837104f5) (w 0x1d943c4c78b0f11 0x2b56149832095a7 0x1afc396c78b0e59 0x2b66055829e95af)) (q (w 0x298256dcad702ed 0x1d242844add86b6 0x1c441e346938d26 0x1d403887bc95bf) (w 0x1d456d86e695c3 0x2b8e4ba859095b7 0x17bc2d54ae582ee 0x2ba6098833495cf))) (q (q (w 0x2bae19a898d02e9 0x2576c9df0d75 0x2ba233fc6810cfe 0xec41ed4681874e) (w 0x2ab6556851e95d3 0x1afc371c78b0dc5 0x265c4d0851e95df 0x15142c64af18272)) (q (w 0x2bd609a817495e7 0x1af257bc1eb07b5 0x2be638886bd8f36 0xe6419a4afb82e2) (w 0x2bfe2ad89e295fb 0x1d22580c13911a9 0x4cc4154749939a 0x18141ca8abe939b)))) (q (q (q (w 0x2afe334866d0566 0x1d3a581c06b02ed 0x104c2d6474f93e2 0x2c1603a817493e3) (w 0xcca583c55b0b19 0x14a234ec69d0dfa 0x2ac06d4b098aa2 0x14844e8858e9617)) (q (w 0x2b5e56b817493a3 0x762586c2ff01b5 0x104c28a4b0f8762 0xe7c2b1866c9623) (w 0x2c562ad88949627 0x2c5e27f83190c7d 0x3ba58cc53d15fd 0x2c760858b1b831e))) (q (q (w 0x207255acab50ed5 0x279c2c84b1f85ba 0x35424384f49643 0x1eb436f4b2381ba) (w 0x143a37ec6fd164b 0xe9c4da4b2789fe 0x2ca60c981b8936b 0x1d6a595c4fb0a51)) (q (w 0xf223adc459139e 0x2a7c28f49cf85b6 0xddc5674337866e 0x2b3e03787ce953f) (w 0x1652196c32d078d 0x2acc2214b2d8ae6 0x2cc62518594965f 0xf22599ca8d04a9))))))) (q (q (q (q (q (q (w 0x13ec2884afb95f6 0x2cde1b283c8966b 0x2ce62b4839f0cd9 0x95459dcaef02ed) (w 0x1d412a4b3d80ea 0x10742b48520967f 0xf7c1778a9e9683 0xa2c18f4b4387c6)) (q (w 0x2d16148865f0c6e 0x19a25a3c4cb0889 0x1e6c3d74b498bee 0x1400181669697) (w 0x56c281852a800b 0x56c4894b4d8c92 0x1d403787c8969f 0xdec4b48a9e96a3))) (q (q (w 0x2d563b4877296a7 0xdb61b6837d04f5 0xdf62dd89db0a3d 0xd12397cb550e5d) (w 0x244a4edc05900b6 0xc8456180e70066 0xa540df4b558622 0x18043018a1296af)) (q (w 0x26164c2844296b3 0x284a5adc79b0f0d 0x17641d083a50aca 0x19ac334849508ea) (w 0x1e143d786170c2a 0x1db43b787ad0f36 0x2d762fb82350b76 0x6125afc7850c2d)))) (q (q (q (w 0xac1914b61809a 0x25ea5b1c115030e 0x17dc2da4b658ad2 0xf941d7836c96cf) (w 0xdb45524b6987c6 0x2da417e82f104f6 0x2dae2fb8614954b 0x1dba5b6c4e10b39)) (q (w 0xc742d74b4b9696 0xf9417e89c496df 0x1e2c3b84b7187be 0x2dce0aa8a5a8ee3) (w 0x2dd626d85710b35 0x21123b6cb250ed9 0x602592c9470ad2 0xc9a5bbc1850052))) (q (q (w 0x2d6c3954b798222 0x2d6e15b83e28e57 0x2dee1bb8a9f138a 0xf7c1f282fb1389) (w 0x2dfe05f82c896fb 0x2a7c5bd89c505de 0xc825bdcb7d06ee 0xbf413d4b818c6e)) (q (w 0xf7c1f283ab075e 0x2e164c187949707 0x19d43304b878a3a 0x2e2e1d5827a9713) (w 0x14725c6c19106b1 0xac1934b8f94e6 0x190c49c4b918052 0x178432f4b938c82))))) (q (q (q (q (w 0x2e5e32f8968972b 0x2e6649a85f7125d 0x2e6e4a1841d1249 0x28b25cec5f70b6d) (w 0xc9c1898a2d8572 0x14425cfc3e50642 0x18ec18f4ba18232 0x2e961fa84469747)) (q (w 0xc8a5d3c4cb088d 0x13ec5d04ba98c76 0x2eb6242859c9757 0x2ebe2de84ed0c4d) (w 0x25d8c48d0165 0x191449b468f8d1e 0x2ed603984469767 0x16ea5dbc41d066d))) (q (q (w 0x26d44214bb9883a 0x2ef605f81d89777 0xeea5dfc0b901b9 0x9dc1c64bc186a2) (w 0x2f1611583229787 0xd125e3c2c30681 0x2f261888979057e 0x9ea4dcc5f71371)) (q (w 0x2f2e315864f1792 0x17dc30b872b0889 0x2f245e0472b8996 0x2b541914bc192f2) (w 0x15a41cf89b895ab 0x1c5e38c87169373 0xedc19f82c103b1 0x2f3e15b833e979b)))) (q (q (q (w 0x16e25e8c02f037d 0x2e3c59c4bd3883a 0x5344218bd58ad2 0x2a6c5e04bd7824e) (w 0x2f0618883211792 0x1ff25ecc2970cc9 0xdf25edc7b705be 0x14421bec5f7083a)) (q (w 0xb7c49a4bdd880e 0xb7c3e44bdf8f96 0x27141f14be1924a 0xc0924be383de) (w 0x1e6c3b74be58016 0x1e6e1948b728edf 0x2dce1bf836f04f5 0xe3a5f3c5691051))) (q (q (w 0xf8a5f4c27104ee 0x14425e7c3af179e 0xec419f4beb805a 0x1ebc2b4869497db) (w 0x1b4638c86d08d2b 0xff422c8a8f0e39 0x18f42d38322951f 0x4644e485151352)) (q (w 0x2ce41cf89f297df 0x211409e88d897e3 0xddc17e83e497e7 0x2fde31985ae97eb) (w 0x173432f4bf98cba 0xf7c1908b9f0c6e 0xc540b44b9f86f6 0x173c3044bfb8622)))))) (q (q (q (q (q (w 0x10e61f784388c13 0x10d2219c3ef0865 0xfb420a443587de 0x92e10a824a882b) (w 0x10da124c2150491 0x17342f9443787de 0x8b6109822c8be7 0x177a516c2131459)) (q (w 0x17242ee45df8b92 0x8fe108823e8bbb 0xffa11ec2110479 0xfa41fe43ff87d2) (w 0x10961f5842487fb 0x109a214c3eb0851 0x172c302442787d6 0x876107821c8c0b))) (q (q (w 0x2d125a0c1331681 0x7ac5be4b45870a 0x12762b3849c96fb 0x2dea5acc5cb16b1) (w 0xaec4be4b7b83d6 0x25f65e48a9a8577 0x24cdc00f1335 0x1a0c000468b8d16)) (q (w 0x634480008d07 0x9ba023c69f008d 0x1bac13746898dd2 0x9be377826e8d3f) (w 0x116215ac6f50569 0x1cd422c46e98e66 0x1bbe39c84588dd7 0x116237ac73b08b1)))) (q (q (q (w 0x1cfc24044598e7a 0x12863a084a08903 0x1282323c7910c8d 0x1ea424044a18f5a) (w 0x1aae3c586aa8903 0x1b0215ac78b0569 0x1da436746c18ed2 0x11e3b480468d9f)) (q (w 0x1ab2366c7190d99 0x1e8c34446ad8e32 0x1ba63d186e88d13 0x1a7a341c7a50d05) (w 0x1e94375469f8f4a 0x1b663c986d88dd7 0x1c8a38cc7930e39 0x1dfc000471d8f26))) (q (q (w 0x9be3bf826e8003 0x1a92377c77f0ddd 0x1d7436346a58eba 0x1c7e3ae871e8d8f) (w 0x1a2a391c75d0e49 0x1d7437a468b8eba 0x1a9e38586a68deb 0x1b72364c70b0d91)) (q (w 0x242c00a46dd8e16 0x118e23180148e17 0x521f8c3f10029 0x216400a43ed87da) (w 0x1cce48480148e4b 0x521f3c3e70029 0xfcc00a43ef87de 0x117622e801487e7))))) (q (q (q (q (w 0x52234c4690029 0x23d400a4735911e 0x1cee47c80148e73 0x5239ec8dd0029) (w 0x243c00a473f922e 0x1d7647e80148e83 0x523b4c8c50029 0x1fb400a477f920a)) (q (w 0x1e4648080148f17 0x523c9c8ab0029 0x203c00a47a38f8e 0x4e009846c802b) (w 0x11b23d2c85d08d9 0x3c23640098012 0x11b643c87a4801f 0x1c92385c8790e15))) (q (q (w 0x21dc3994725841a 0xf9e42d83e68e67 0x1cd21f9c21907e5 0x218439c47359092) (w 0x1cee432873a8e73 0x1cfa39ec8550e79 0x21f43a0473f910a 0x1d76434875c8e83)) (q (w 0x1dfa3b4c8510ed1 0x1f843c5477f90e2 0x1e4643687908f17 0x1e8a3c9c84d0f25) (w 0x201400a47a38f76 0xaee00582ba802b 0x115a3d2c0031335 0x1ea627685bd080e)))) (q (q (q (w 0x2400780131225 0x102c22b47ad92ca 0xfb23ddc5bd09da 0x244a3e3c151028e) (w 0x26aa3f6c151028e 0x1a6c19848058732 0xe3242cc7b5101f 0xc8c2d583130bca)) (q (w 0x16fc1128ba9064e 0x21e618a832290bb 0x170c22a488f844a 0x107445a48ab89da) (w 0x17dc45a48c5915a 0x88c19148dd9176 0xfc247cc31111eb 0x164a47eca49048a))) (q (q (w 0x13fc1f6490189b6 0x242628a89c9120b 0x133412b8a8d0c31 0x2e2a485c2df00de) (w 0xf941ef82ef05f6 0x245e1d783e2921f 0x243e4878b7305de 0x2da4cdc3f50a25)) (q (w 0xb1406a46a78d4e 0xcc18f4a8d8572 0x2e2e26384469537 0x5dc576caed0a11) (w 0x111a5fec54501f6 0xa445124ac99592 0x2a1a512c6650cc2 0x19f2543c233046e)))))))) (q (q (q (q (q (q (q (w 0xbbc13d4bff877a 0x4ac34242fb85f6 0x300e11a85b69803 0x15543364c058bee) (w 0x12ec2618458980f 0x302e084873a9813 0x14aa606c6370cc5 0x3e40bb4c0f8c6a)) (q (w 0x155e2ab858c9823 0x304e0ba832b04a9 0x305630b86670b1d 0x185260bc2dd0791) (w 0x94260cc5c90b96 0x2a4a60dc211041e 0x307632685770a02 0xc54281815901dd))) (q (q (w 0x1f5a60fc109031e 0x3086440896505f6 0x304e37086c31825 0x30563b5878f1829) (w 0x1ad60a180010d69 0x1de637a87790bbd 0x301c611c9d30b19 0xcc2612c53b0aaa)) (q (w 0xec41a14c278256 0x30a6324831102c2 0x1e72615c8d71086 0x15542c64c2d8dc6) (w 0x942618c53b185f 0x14ec2ab4c33847e 0x3d40948170986b 0x30e602f8256986f)))) (q (q (q (w 0x1c2261dc64f0cc1 0x1ac2137c36904de 0x47c28740018002 0x30ba384c4fb0d63) (w 0x122c0594c2f8a7e 0x30fe0988174987b 0x19ba620c2350b71 0x113a621c3a70ac6)) (q (w 0x4842874c45885a 0x15e42bb87ac988f 0x1a2a625c5291893 0x4c39e4c4d81e6) (w 0x37a627c009001e 0x2efa628c0a70112 0x17543094bbf80fa 0x3156261859098a7))) (q (q (w 0x5d21d1c3a30cd9 0x184a62bc061025e 0x4d46004c59893e 0x316e09883309803) (w 0x317609883a70661 0x16424f6c15f13d9 0x2efc4894c5f8c22 0x57c4894bbf98a2)) (q (w 0x58c5a74c6182b2 0xa94154866a969f 0xa94154866e98c7 0x31960788176854b) (w 0x319e17386890ded 0x13443a1c6e90e85 0x31a64af890d09a3 0xc82635c3a1065d))))) (q (q (q (q (w 0xedc5bf4c6d8622 0x31be26488de96ff 0x31c60b1815b0e7d 0x5da000c0010205) (w 0x16d2081c06901fa 0x208224fc499093e 0x31b2639c37b06f2 0x1b0c3d04c7586f6)) (q (w 0x31e603a825298ef 0x2b0a63dc4b70e6d 0x19cc46a4c7d86f6 0x153a63fc8d91182) (w 0x1a143ac80f501e6 0x236a640c7370dde 0x320e48a890d0ce6 0x1982642c4290889))) (q (q (w 0xdec643c3250c6e 0x322e2e586689913 0x192a646c3950cd9 0x13c43114c7798ee) (w 0x324603a8444991f 0x157c2c784970cd1 0x32561ca83c29927 0xfb264bc0e30001)) (q (w 0x1d40bb4c99806e 0x327626484469937 0x94a57ac06115e9 0x1e743254c9f8042) (w 0x19244bc4ca18dc6 0x3296090873e9947 0x952653cc7702e1 0x95a654c6bf0dc6)))) (q (q (q (w 0x95a655c64b185a 0x1e7a656c17715de 0x22145a94caf9562 0x7840cf4b5386f6) (w 0x13ec08f85129963 0x32661098c989967 0xf24520ca410c95 0x32de0b08348996b)) (q (w 0x32e609385510a4d 0x313a65dc7a10c95 0x157c3364c4f91d6 0x30426f80da997b) (w 0x330600983ee997f 0x3252661c64f1719 0xb4c3784c9586be 0xe1c1934cc5859a))) (q (q (w 0x3c3ae4cc7823e 0x33264a080130012 0x111a665c3af07b9 0x325253dc58f14f6) (w 0x77c5df4c958e2e 0xf1c5358254977f 0x333e0868bdc999b 0x192421781630a55)) (q (w 0x334e38b83c299a3 0xf0a53eca7d0b21 0x8bc12949d993b2 0x1b0c6328b3499ab) (w 0x163c53d876b07ea 0x31966468a1294f7 0x335e35e87110785 0x5da66cc9ad13dd)))))) (q (q (q (q (q (w 0x193c3314cdb95f2 0x337e4c5833099bb 0x338e1e38ce18e1a 0x33961bc811f18d9) (w 0x94a673c76d04a5 0x263c0ba4ce9846a 0x339e67385b899d7 0x49c676c4170a4d)) (q (w 0x5d44c6868099df 0xe9c66f498d8262 0x138c3d64cdf8d72 0x2a044c94cf189ae) (w 0x33ce327865e9327 0x1342611cc230cd9 0x211267ac53f0a92 0x336c1e34cf78ac6))) (q (q (w 0x2a242f4865e99f3 0x40c3424cfb84f6 0x110a62bcc57186e 0x3c64c4cfd87ea) (w 0x34061cd833099ff 0x341635c8d039316 0x1bd2683c69b0ee9 0x1cda684c55f0aaa)) (q (w 0xcba685c55f0aaa 0x29ac1df4d0d8d36 0x34464f3858c9a1f 0xf1a577caef02e9) (w 0x163c3b587171826 0x128c27a4c1385ba 0x2d0c1638a9e9a27 0x2d0e0f58b7d16f6)))) (q (q (q (w 0x16325bdc5430b19 0xbc413d4d158a96 0x84c18f4d1785fa 0x105c2974d19842e) (w 0x4941914d1b824e 0x5dc4ba858e9a3b 0x47c09080149a3f 0x348e1bc83269a43)) (q (w 0x2a864d68aa107b5 0x3306215842f1981 0x2584009800f0e81 0x349e08683ee9a4b) (w 0x3482694c4fb136d 0x1af456f4d21821a 0x1f4278845495bf 0x1154016844c9a57))) (q (q (w 0xd1e1a382549a5b 0x34be1cf85631469 0x3332698c10d0a21 0x2a6c1904d33846a) (w 0x10bc0b185269537 0x16344e986689a6b 0x6fa69bc5f713a7 0x2fc06d4d39815a)) (q (w 0x1dbc3884d3b85e6 0x15444e94d3d8b6e 0x35062b18c229a7f 0x94a6a1c131106d) (w 0x351e1978d458dfa 0x5d264ec0711939 0x105c2924d4980c6 0x127e24f858e9a97))))) (q (q (q (q (w 0x353624b84930b69 0x1104479449f893e 0x36a6a7c3eb07d2 0xf226a8c0dd004e) (w 0x15842c742d785ae 0x354e12083408ac3 0x1e7a57ec13115f9 0x13242c74d5593ca)) (q (w 0x37401380b29aaf 0x49c19f4d5981b6 0x166a6aec22f1ab7 0x35862ba8d5f89aa) (w 0x61a6b1c4a90871 0x2e7a6b2c08d022a 0x19c432e4d678cea 0x35ae1dd83429ad3))) (q (q (w 0xdbc5b98d17122d 0x107439549179706 0x2e0e2ea85b08e57 0x139c00780090135) (w 0x107453f4d6d89e6 0xd1402681829adf 0x35ce2b188269ae3 0x163a528ca510b19)) (q (w 0x19cc48b4d759aaa 0x35de0428186922f 0x35e60aa8a490a55 0xfc26bdc4cd0c31) (w 0x12a421a4d7d8102 0x36060a581849aff 0x16426c1c07903ca 0x6126c2c61715a6)))) (q (q (q (w 0x61a6c3c07902a6 0x16b26c4c1810096 0x1c6c1fe4d8b9752 0x17bc33143fd8cfe) (w 0x363e20e8afe9b1b 0x3646087808502f9 0x1cd25e3c2c7178d 0x14aa6c9c15702ba)) (q (w 0x101c28a4d9589f6 0x48408687349b2f 0x366e5a585b69b33 0xcfa6cec0570491) (w 0x4e428e4d9f845e 0x4b409b868e9b43 0x12826d1c4590a3a 0x260c2fe8419093a))) (q (q (w 0x1460288166893b 0x14320b3c7ab0c25 0xbec1ed44a189f6 0xbc06a47ab83d6) (w 0x35ce1d88d729b4b 0x1caa6d3c4070a19 0x1c45d3472b80e2 0x36ae4c1851e9b53)) (q (w 0x9226d6c3ab1459 0x2b0a6d7c33f056e 0x1ca42224dad9b5a 0xcfc02981d89b63) (w 0x29ce5398b489b67 0x243a5a5cb4b0cd5 0x46c5e2490f8402 0x36de276859a9b6b))))))) (q (q (q (q (q (q (w 0x147a6dcc211065d 0xd42874dbb8272 0x2bb40b84dbd8a1a 0x3262576c0fb0a8a) (w 0x36fe1938321062a 0x14226e0c399078d 0x26926e1c0fb0a8a 0x165a6e2c55b0736)) (q (w 0x156c5794dc783d2 0x203e40787569b93 0x4f46e5c55d14a1 0x373e32188f69b9b) (w 0x164a6e8c6411229 0xfac5654dd389da 0xd6c5314acb87d2 0x1e643254dd58cc6))) (q (q (w 0x375e5208dd48f33 0x192a6ecc6711339 0x16625c2cdbb170a 0xfac4d84ddb89e6) (w 0x32e06581d89363 0x19b26eec225064d 0x156c4d24ddf8f66 0xe6c4d2c3eb14de)) (q (w 0x2cc62b88b309bc3 0x147a6f1c4d50b29 0x32bc2214de587d6 0x4c00483e69bcf) (w 0xfac2214de989b6 0xa5c1164deb87d2 0x37be04b81829bdb 0x1982620c3eb1881)))) (q (q (q (w 0x139c6f44df18702 0x32be657864a9bd3 0x144a6f9c0751bd6 0x15d40654df58b4e) (w 0x1e544c18dba8197 0x192a6fcc8fb1bef 0xfac5c24dfb8f2a 0x17dc5a585b49bfb)) (q (w 0x198a6ffc3eb1206 0x9c0bf4e018bda 0x5c2013c10f037e 0x12a4295410f9342) (w 0x7fc0c049a18a52 0x43e087851e9c07 0x370a702c3991845 0xf0a703c70f13be))) (q (q (w 0xb6c1e34e0999c2 0x37a64838de89c17 0x2662706c1390a45 0x1642944e0f8736) (w 0x10342864e118a4a 0x385621885269c27 0x1b3c3814e1782be 0x386e2f085aa9c33)) (q (w 0x164a70ec0570a55 0x16a270fc4b50aa2 0x8d434c4e21880e 0x388e1f58a6e8d33) (w 0x1452712c55b13dd 0x101c59a4e278232 0x2b2e6578aca9c53 0x377a657c4fb0801))))) (q (q (q (q (w 0x2442367c1c30d9e 0x10c42974ddf8c86 0x13ec4e488a89c57 0x23ca716c64311ee) (w 0x27141ed4e2f9596 0x38ce31a86609c63 0x1d8a716ce2d1221 0x128447d4e358f32)) (q (w 0x37f647984071bfa 0x1eba71bcdd11221 0xe045064e398f32 0x18ac31a8e109c77) (w 0x38fe0d886609c7b 0x70e0e18e190661 0x165a5d6cbad0cc9 0x27b270cc67503fe))) (q (q (w 0x100c2274e418ae6 0x18a2722c4e11c87 0x16c4554e478606 0x5ec1f3841504ce) (w 0x217408281150232 0x16ac2d684890bc2 0x5ee0ff81f5044a 0x23cc4d880731309)) (q (w 0x145427d840711f6 0x190c47b81191392 0x20bc3e2817b111a 0xfa41f581e903fa) (w 0x13c1f8417b9186 0x29b4015844d09fe 0x13b43d484071b4e 0x373c42d8df311e6)))) (q (q (q (w 0x16ac2f08dd090bb 0x1fac42e888d044a 0x19c46e8417b82f6 0x3c6f4485d8b3a) (w 0x19c42f0865d0c9a 0x139c26d8641122a 0x365a455c90710ba 0x5ec4554de98232)) (q (w 0x167c6b48dd082f7 0x18e432188f70a1a 0x21720bdc17b0c66 0x12d43f587c503fa) (w 0x37ac6a7807500e6 0x31043b98ab111e6 0x16f42df8903111a 0x3ba0bdc8c302f6))) (q (q (w 0x52408283150a06 0x14b4521800e81df 0x1fac0f4882e8b3f 0x1dce1f58dbb1362) (w 0x217613182bf07c5 0x3852455c5e119e5 0x2343dd49b182a6 0x10bc722859e9487)) (q (w 0x23da2cfc08102a6 0x17ca620c6431bd2 0x13fc5ee45f3853a 0x128457888fa99e7) (w 0x14546a7c3eb01e2 0x1fac32188f7080e 0x1652620c8c31882 0x15b45254dd18aea)))))) (q (q (q (q (q (w 0x13ec6fc864a9497 0xfac32188f70a1e 0x19d450f4deb9186 0x49c02f817e9bf3) (w 0x2ac43b98de50886 0x192c3ca879f1306 0xfac28784fb11f6 0x37ac3f58dcf07d2)) (q (w 0x1dce62088f31186 0xf926f2c39b1bfd 0xdec33a82010602 0x1c43e28de511b6) (w 0x22343cf8ab10886 0x190448a8df30c96 0xfa41f581190fd6 0x31043b98dcf11e6))) (q (q (w 0x22a4461817b121a 0x1dce70883ee82f7 0x1f1628686350cb9 0x3402241c483090a) (w 0x132c30b44858272 0x5ec4884c4185c2 0x373e53c871082f7 0x19aa6f2c2dd0c2d)) (q (w 0x49c1984dff8736 0x39164ea866e9c2b 0x2832724c55b12e1 0x37cc4794e4b870e) (w 0x39362df85bd111a 0x320c506837b1151 0x190446d860b122a 0x19044884e4f9222)))) (q (q (q (w 0x394e52083c29ca3 0x395e1ad8e558736 0x23dc4618df31bf9 0x37526fec9111bbe) (w 0x223411285ab0c66 0x24542f08e4d1bfa 0x230c3d087170c82 0x24443258e4f1222)) (q (w 0x37ac4884dd59152 0x190c47b84071a9e 0x37544868acb11e6 0x24440bd88ff1186) (w 0x353e30386209597 0x5fa6eac11714cd 0x37a47174deb8102 0x190c1ef88f71906))) (q (q (w 0xe9c1bd882f03ce 0x37844d288db0722 0x2b2c3f588c31152 0x5ec47f8e370ca6) (w 0x464379417b9222 0x230e20384a0905f 0x23ec5658e2d0fd5 0xe441a4417b82f6)) (q (w 0x2b2e2808528934b 0x18226f0c6390b51 0x37b42d44dfd857a 0x33ca6f6c6390b5a) (w 0x2040c24cf3820e 0x22a2717c1511c5b 0x244432188f71c4e 0x35c60a88d709c4f))))) (q (q (q (q (w 0xd2271bc6711419 0x4641914e4d8c92 0x2f0431789c89c9f 0xdc3e3818103fe) (w 0x241c42d81191c9e 0x39660bd83111c4e 0x1924026804f1af1 0x15fe22f857e9af3)) (q (w 0x22a272dc6491655 0x192447d4e599cb2 0x22a408c8bc114de 0x1e544c18e5911fe) (w 0x241c42d83eb0c96 0x31d272cc3bd02f6 0x236c4548e5d8232 0x5ec72889151cb2))) (q (q (w 0x104c3e34e519222 0x389c0bd885b1ca2 0x89408283229c4f 0x396604b81849ca3) (w 0x377e7138ddf11ed 0x8fa713c3eb16cd 0x6541ac46d98db2 0x39861128a909cbf)) (q (w 0x37ce6ef8df30fd5 0x3c00480130e75 0x45439d4e639266 0xc4c18f4e65820a) (w 0xba44fe4e67844a 0x12ac027843893fb 0x1162734c44d08ae 0x284a735c47d0a66)))) (q (q (q (w 0x8b2736c3a1074a 0xe1c4064e6f806e 0x9ec1ba8cdc9ce3 0x3c009878a99bb) (w 0x292a739c7fb0012 0xd5c0ce4a4b8a02 0x1354270800e86af 0x18d45b786629ceb)) (q (w 0x246924b6f8c72 0xa41304d2592c2 0xd5c0e94e778066 0xd5e2f885ae83a7) (w 0x14722f8c493084d 0x1d5428e4e798ab6 0x26ac73dc13d0e06 0x39fe4d68b389cfb))) (q (q (w 0x39c3924e818e1a 0x4545e24e838642 0x5440a387251d0b 0x335c0b84e878622) (w 0x1d420e898099af 0x3a2e2638a7c9d13 0x354a746c229063d 0xb6c67c4d53875e)) (q (w 0x6cc06c4cf980de 0x8445e941b381ba 0x3a460aa852a9d1f 0x2e7643d8b9d10dd) (w 0x31e2749c2110b7a 0x2e7263cc20f0422 0x217c63c88470b7e 0x1e8437082111d26))))))))) (q (q (q (q (q (q (q (q (w 0x23d25cec795148a 0x58c50a48f58242 0x3a4e320887e942b 0x31f2741ca9b1d05) (w 0x190c4314e95844a 0x3a66321887e9d2f 0x144c0a6862f1781 0x1c5c1e1839f1046)) (q (w 0xd6c2d2864b0f42 0x46472788530642 0x83474c88631cba 0x220c43f831110ea) (w 0x192a74dc7df1d26 0x2e7643f8e9b173a 0x1f7a74dc2df1835 0x21ec037891703fe))) (q (q (w 0x83c1088e9b04a6 0x83433a890f0f72 0x2fbc74b4e9d90ea 0x3a7e08c8e9697df) (w 0x23d474b4ea190fe 0x21fc0868e969d47 0x23d474c88629d4b 0xd141228ea50e4a)) (q (w 0xa41334e998622 0x2f544294ea58446 0x9a4411831d1b5a 0x12c0ae886704ce) (w 0xce4752872502c6 0x39c0938b9d10ea 0x15c75187249d4f 0x3a640738ea70682)))) (q (q (q (w 0x271a74cc87f0622 0xcf475287250096 0x271e74c8b9d01ce 0x2a2474cc6411105) (w 0xc7c43f8875041a 0xae41314ea38622 0x2e747518241067e 0x4cc5ea49c7938e)) (q (w 0x398411289c69d47 0x3a9e7518822938f 0x21fc754cc751d31 0x17d45bf87b89d57) (w 0x306c2db82cb05b6 0x1e843ca86e1148a 0x1f7c751864b1046 0xcfc75588531d0e))) (q (q (w 0x219c4e388470422 0x3ab643f886f0c92 0x13c431185a708a1 0x217c20b887b0f72) (w 0x16e416e82db00be 0x291460d825318f2 0x192c3d087950dc2 0x3abe423820f0422)) (q (w 0x2e747578ea910a5 0x2ec2754c87f138e 0x7c406c8623005e 0x21ec3dc817d09e2) (w 0xb7416d805f10be 0x291460d82531d1e 0x192c3d087950dc2 0x3aa43ef8eab10a6))))) (q (q (q (q (w 0xb0c16082b7067a 0x211c5ce820f0422 0xc441918271138e 0x21fc437864910ce) (w 0xebc7298852867b 0xd6c19e8ead0722 0xcf643f83110642 0xcf45e48e870fbd)) (q (w 0x3a3e15c8eae9763 0x3a3c1a082b71d5d 0x220c63a885310de 0x2f1c5d886410646) (w 0x2e744e3833d0622 0x48474b433d90fe 0xcf407382470e4a 0x335a5d8cbc910fe))) (q (q (w 0x214c747831f06b6 0x2ec41a08391075e 0x2f240938e870fbe 0x3c45ce8311178e) (w 0x271c43f886f067a 0xb245bf80509763 0x1bc16585f50f72 0x29140b98c1b0b6e)) (q (w 0x1e843ca86c30dc2 0x49c19d80e70c96 0x21bc19e80f10422 0x19240b589c7108e) (w 0x214a028c87f1762 0xcfc1d783b71d4e 0x2ec4324886700a2 0x14474f87de80a3)))) (q (q (q (w 0x1c92028c87f067a 0x190c4318121021a 0x21fc19e8051048e 0xcee38e877c80a3) (w 0x3a6219ecca118f1 0x3a840c147258bc2 0x1e84370825300be 0x83c108887f0c96)) (q (w 0x2dfe74389c7108e 0x19a25d8c6711d31 0x26b44358c798ab6 0x13c431185f50f2a) (w 0x844129806f0f72 0xb7443d82cb041e 0x214c3d086e11836 0x1f7c19e885f0c96))) (q (q (w 0x271c4238b7f10fe 0x13c43148bb1173a 0x2e7442982dd10f6 0xcf442f8c1b0596) (w 0x2dfc3ef806f0f72 0x192c3d086e104a6 0x271c423820f0422 0x3a7474c4bb190fe)) (q (w 0x200c5a48cf49d0f 0x21bc24f858f0b1a 0x19b41c883db03ee 0x26b4522887310ae) (w 0xb2c3cf89e50f2a 0x1bc3dc833d1836 0x1b841298b7f0fbe 0x84443f864b0f42)))))) (q (q (q (q (q (w 0x2a7c4e38847041e 0x156c106805110ea 0x2ec4401ce8710d6 0x211c32587a10dc2) (w 0x200a42bc87f138e 0x211c32587a10dc2 0x21ea401c87f138e 0x1c9642982dd0e4a)) (q (w 0x1b8460d88571006 0x211c43f864b0f42 0x58c7414803938e 0x215e13d83ab12f2) (w 0x19241888ac3052e 0x8340288875153e 0x1e843708c1b0e4a 0x271c423887f0c96))) (q (q (w 0x21ba392c80310ce 0x13c431185f50b6e 0x84442982dd10f6 0x8a442b48738596) (w 0x8344398a9f1586 0x211c5ce831110ea 0x1c943248051138e 0x217c3dc880310ce)) (q (w 0x2dfc3ef833d00de 0x1b845228c1b04a6 0x84432587a10f2a 0x271c423887f041e) (w 0x83e037817680a3 0x16da392cd790309 0xc8a401c7010ee2 0x2fbc43f48578c7a)))) (q (q (q (w 0x271e4c58dfa90e7 0x2e764298b7f8d66 0x84443f88730cea 0x2dfa439c051109e) (w 0x2ec64298b7f8422 0x144427867510fe 0x1445bf884e97df 0x287c31a8da696ff)) (q (w 0x3a5c5bf885317de 0xcf4507884699eb 0x33d442f8a1f0c6e 0xdec43987df17de) (w 0xcf643f8b7f10a6 0xf7a42fc22915cd 0x271c6dc487383ce 0x399c4fe83dd0722))) (q (q (w 0x1444278875041a 0xf72507c37b10fe 0x36e460d83910596 0x192c3d0869b0dc2) (w 0x213c1bd8a0f108e 0x213c5d8887f00a2 0x2bda507c87f00a2 0x3a6c60d87b90596)) (q (w 0x7ac55b87b895ef 0x1ee458488668f73 0x18f43ef83db0272 0xc7c08c89fd0c62) (w 0x211c1128ddd1cce 0xe9c093882315ee 0x27946dc83330722 0x1e843cf869b0dc2))))) (q (q (q (q (w 0x21fc32188630c96 0x21d4106821106f6 0xcf44358051109e 0xcf63b785b6841b) (w 0x1ee64cc85f71b35 0x213c1cd886f0422 0x836106885300a2 0x21ec3398b9d10fd)) (q (w 0x1444278211041a 0x2a043354051941e 0x8462448414841b 0x16423efc5511691) (w 0x13fc66748238992 0x213e0f38e30908f 0x220a429c36b1ccd 0x5f2028c0511d26))) (q (q (w 0x150462a486380fe 0x21ae2ad858890cf 0x1672437c1fb07c5 0xe7c1e14875894a) (w 0x21fe239854e90f7 0x163a441c3171719 0x13343b34a0f896a 0x2bde04581868ecf)) (q (w 0x212a584c05f04a5 0x377c3f5405180a2 0x123624685f28fd7 0x28522f9c1191cc9) (w 0x1724735484b8c92 0xaee23282ba942b 0x1de2484c1191211 0x136c6b647798b92)))) (q (q (q (w 0x2176174885c96ff 0x1272487c675121d 0xc050449d8ace 0x11942c0409f813e) (w 0xc5472840a18afa 0x16062768b7e8afb 0x1f5a24ec4b90939 0x244a5bfc8a1012a)) (q (w 0x23f25cec8a10106 0x2d34324852b14b6 0x296e10f8c7c91fb 0x2d3629d854108b1) (w 0x2ec602880f91899 0x199464386351be9 0x4c67f4bef8cc2 0xe1c5c08a229837))) (q (q (w 0x1fba626c11f1703 0x94a542cb51150a 0xff25a8c23700c2 0x193451143fd80a2) (w 0x333e244866498ab 0x167267ac4b50889 0x4b428f4cff89de 0x268c0b84d6d883a)) (q (w 0x35e61a6832e9347 0x16d26cdc2a90b6d 0x4e40b94db9883a 0x2e1e5c3864a9bbf) (w 0xe143324df58ad2 0x4b428e4e318bd2 0x1fc12282669ca3 0x39ae20e851e9ccb))))))) (q (q (q (q (q (q (w 0x402693c1211a4d 0x406028867f0d5e 0x35da357c27f0439 0x4140c04d77822a) (w 0x7fc0c34e838292 0x3a3e32089649d0f 0x4f4749c5690a39 0x3a6632089529d2f)) (q (w 0x143a74dc64112a1 0x8941918e9d8c7a 0x13244924e9f8232 0x4c3d14ea1899a) (w 0x3a9e3e9800f0012 0x40243ac8750b2d 0x3aa609c813b027e 0x184c30b82830ef1))) (q (q (w 0x27564ea8b489d57 0x149a756c10d111d 0x149a757c05700b6 0xcd2758c04b009e) (w 0x19a2759c3a7027a 0x4cc7494eb58aca 0x15942b38a129d27 0x13740044eb780a2)) (q (w 0x17bc32e4eb989d2 0x3af631c85129d77 0x3afe2c784730b19 0x2d7255fc051157d) (w 0x1445ac4b5d80a2 0x2a1e0288a8696b3 0x1a0a33fc0510cfd 0x144347468380a2)))) (q (q (q (w 0x1a1602886848d1f 0x1bc2345c0510d15 0x14436546f180a2 0x1bb602886ec8d97) (w 0x1a7a344c0510d11 0x14435a469f80a2 0x31960288c648d6b 0x3312509c0511425)) (q (w 0x1446334cc580a2 0x9be028826e98cf 0x320262bc05118ad 0x1440004c8180a2) (w 0x325e0288c968003 0x368a600c0511801 0x1447364da380a2 0x1fc122826880a3))) (q (q (w 0x1a2c36d823c9cdb 0x1bbe37787589d83 0x1a143be475990fe 0x29bc24d841f0c0a) (w 0xb2c560477d92e2 0x24a426487d890ff 0x3b0e66987b49583 0x188a589c39f1626)) (q (w 0x1a82762c2970516 0x185a03bc0770cfe 0x3c3c846a1898e 0x3b1e4a680130012) (w 0x3312764c68f08b1 0x3b2e1e183c90726 0x140c324815b0a51 0x3b3631b865c8a07))))) (q (q (q (q (w 0x6fa767c1ff0b39 0x396a14ec29d0536 0x10d42934e5b82aa 0x50634181409da3) (w 0xe2a769c1331345 0x40276ac27104ee 0x154c39b410181c6 0xaa43024ed78ab2)) (q (w 0x3b6e1fb8ec89db3 0x10540168035030d 0x102408b85149dbb 0x1454014844e9dbf) (w 0x2c40da44098812 0x3b863208968836b 0x3b8e2e685d30cbd 0x17342e98641172d))) (q (q (w 0x32aa5cbc3cb07a2 0x190c4b24cab80e6 0x3b9e31e8ba09dcb 0x4646c483211b7e) (w 0x3bae32189329dd3 0x1c742134eed92ca 0x18c454d4eef8e6e 0xcbc37e82549de3)) (q (w 0x51c0a8870a8dfb 0x3bd611a832e9de7 0x388277bc9ad1331 0x2592710c5d10b9a) (w 0x38847754b97972e 0x22e41bd865e9c43 0x17342e9864112d2 0x3b8277dc9651df3)))) (q (q (q (w 0x259477d8efd8ce6 0x8d41a088d29dff 0x101c7754f01845e 0x16ac2d789650b8a) (w 0x17442e682510436 0x45c7794f03913a 0x1d43fd81871dba 0x17c44e84611246)) (q (w 0x3b742038eec9dbb 0x3bb671089649dbb 0x8d44698edd067d 0x3a4a76ec22f113a) (w 0x20fc32587951306 0x1c2c324815d1282 0xc4473980e71e02 0x9d41168ef318da))) (q (q (w 0xcfc235846708c2 0x8bc44e823511a6 0x11d43a184ce9ce7 0x185c75a855b0ace) (w 0x171c2fb8b6b0a3a 0x8ac45c4ef3920e 0x3b742d789651ce6 0x5ca739c5d10b9a)) (q (w 0x2b0c45c4edd8d86 0x234c73982570436 0x2e5c1658f03046a 0xf641eb889d1dfe) (w 0x1e74325896487af 0xf5e77d83d70dc6 0x234c11a83a70669 0x49c0a78155107e)))))) (q (q (q (q (q (w 0x2e5e11a825487b3 0x39ce1a08d9d0685 0x9e44b48b531dc5 0x25e46ce83409df7) (w 0x1e643c34d9d8622 0x19d476384cd0c2e 0xc0475382cb1df2 0x17dc230846b08ce)) (q (w 0x25a41eb830312c2 0x192431f43d792ca 0xc442e885d309f6 0xf5e74783d688c3) (w 0x22e2233c1390d39 0xd420a446b8622 0x17342e9865c8f33 0x16ac73785a89d4f))) (q (q (w 0x17442e682751cdf 0x41408a870a9dff 0xf5e1eb89569e03 0x17342e9866312d1) (w 0x2d8602b8b609e07 0x3c160a481070305 0x13cc30f86711dc1 0xd407483ee9e0f)) (q (w 0x156c6e285209e13 0x173411285aa9e17 0x36f2786c8b90ba2 0x29242944f0f89f6) (w 0xc144cc89609e23 0x26644ab4f138fa6 0x3c5e1cd8f15935a 0xf5c47582cb13fd)))) (q (q (q (w 0x255a78cc7a10e2e 0x3bca789c9ad1e26 0x260c1658dab083a 0x1c2a779c957135a) (w 0x53c0be4f1b82ba 0x3c7e4c189709e3b 0xe7c41f4f218e1a 0x3c9611a86b29e47)) (q (w 0x284a793c7a10d36 0x2532794c35f06c6 0xc242e685cf1e0e 0x3c3413c82750616) (w 0x1ad2783c3d712ca 0x5dc11b80e30042 0x2e5c12a825702ea 0xc4477f4f2b80ea))) (q (q (w 0x1fec1ec8649068a 0x1c5c53b85171e56 0x241c16586c30dc2 0x248c32587a10d36) (w 0x2594786889d1dda 0xf664ab83d711d6 0x1a6c1ec8f2511a5 0x255c44e864b0f42)) (q (w 0xf5c47589651e1a 0xf64724894087b3 0x248c32587951306 0x255c4b28f071dda) (w 0x3bb6099897e87b3 0x192a77fc2cb146d 0xc7a783c9651e32 0x1c5c1e34f198c62))))) (q (q (q (q (w 0x3cae32587a11e4b 0x24ca796c07504ad 0x3cbe32188b908c2 0x2594783cf0711a6) (w 0xc8408c8eea9e63 0x259416583c106b6 0x259452083d711d6 0x3cae1c88f2a9e67)) (q (w 0x23ac4b282cb067e 0xd6c1e44f3587ae 0x55c38b870b1de2 0x192c41f87a102ba) (w 0x259416587fb1d46 0x3cc44a083d711d6 0x5347914ef19e6a 0xf5c4758ef11e66))) (q (q (w 0x3cac1a04ef19e6a 0x23ac4b282cb1de2 0xe446ad4ef187ae 0x3bc677888b89e47) (w 0xc2c3258f130f29 0x9d413c830f019a 0xe6c789c96507ae 0xf5c4758ef111a6)) (q (w 0x3cac2df83d89e57 0x3cce793864a9e57 0x3bc44698f2b113a 0xf5c475896512ae) (w 0x3c9c23588d29de3 0x25944ab889d0c96 0x16fc77883d711d6 0x356c46943d987b2)))) (q (q (q (w 0x3341c8839b1de6 0xf644b0830f1e26 0x192c3ca879d0f12 0x23ac4b2827904ea) (w 0x336798894107ae 0x96602682590491 0x2f4a187c05b1c39 0x1e5452280cd045e)) (q (w 0xf664ab89230c96 0xf661ec8f071281 0x13c412c8407089d 0x16c13a830b0612) (w 0x33413c83d90492 0x38841ec427587ae 0x33613a80cd04b6 0x3baa12dc05b0869))) (q (q (w 0x17ec50940cd819a 0x72e0e583ba84eb 0xc82066c0cd12c9 0x131c4ea43098232) (w 0x19ba1ecc55b07af 0x156c09c839b10b2 0x2f4e4c18e6a88d7 0x156c78585b31505)) (q (w 0x11ae09c839b08d6 0x356e4d683911331 0x31e43d78a7112e1 0x131c4354c798ab6) (w 0x344668883c890d7 0xf2270ecaf50d15 0x29d45a44e2199b6 0x3bc63b78db894eb)))))))) (q (q (q (q (q (q (q (w 0x1452779c41d14e9 0xe6c6994f0787ea 0x2ad655a8aaa9e17 0xf2452787171829) (w 0x15421a4c15898e 0x3cae0358c009e27 0x23aa798c0330459 0x383279ac9651df2)) (q (w 0x4ac0b84e0d8ab6 0x19240b08b2a9e6f 0x258477e88ea9e73 0x18043344efd92ca) (w 0x3bf479a4f3b8abe 0x10742b2851a9dfb 0x134e3a184d29e6b 0x13fc18c81571639))) (q (q (w 0x2c762de86228e87 0x248c06685cd0b9e 0x11fc6404f3d92c2 0x9540bb8041003e) (w 0xb6c03780cf01a2 0x163c3e985330abe 0x3cf425a84f10b22 0x1b0c37086ad13ca)) (q (w 0x171c32587a10f3e 0x253477e889d120e 0x258474789690ce2 0x7e49187fb12ca) (w 0x174c1ca89730785 0x11e42c840418b9a 0x50a23cc4bf088e 0x33141cd84210d1a)))) (q (q (q (w 0x21ec1e483c30886 0x198c289835b07ea 0x3b9449984fb0082 0x171c2e98e491282) (w 0x1e544c187170b9a 0x5d40bb80e301e2 0x1e7c55887a10d86 0x7c44e80750c96)) (q (w 0x25343fd8efd12ca 0x258474789690ce2 0x3a3c4b48ea712ae 0x1062df8f0c803f) (w 0x1ac03186830df1 0x1044b0414385ca 0xe54335401f803e 0x11fe249851a8083))) (q (q (w 0x17342e983870cc5 0x17342e986628d07 0x1e8438b83c906b6 0x227416e89650c96) (w 0x1a364b28ee1003e 0x39264b286751df1 0x111a267c06f099d 0x39247704ef980ea)) (q (w 0x25344b2868d11d6 0x39263658c088d1b 0x22e2306c60d0cd1 0x3a9c331867d16a6) (w 0x182c2e682790ba6 0x1a344b4801f0b0a 0x1a3a346c9650c82 0x255a770c12d026e))))) (q (q (q (q (w 0x1e544d6801f1692 0x1bb277ec9650c96 0x3c6c4bc4f0d8bfe 0x17462e885d3162e) (w 0x184a58bc9d70f29 0x250278dc6170506 0x26b45a44f2f9e5e 0x192c79fc7951e7b)) (q (w 0x192a7a1c9651e83 0x260c6d04b17962e 0x11cc23e86129b43 0xe541e482d91d6e) (w 0x241c2e38667073a 0x1e243d08717003e 0x3bf44b2864b0f3a 0x192c3d087170786))) (q (q (w 0x1734331835b12ca 0x3a9c33a88eb0ba6 0x632239c94d12d2 0x3c40d6817101ca) (w 0x206c2e8862f0a1e 0x22e4188868311ea 0xf2416c86f10d8e 0x171c1c8839d072a)) (q (w 0x1b0c38b868d003e 0x1fec32587a10d9a 0x15a441f856512ca 0x1734331835b1dfa) (w 0x3a9c33a88eb0ba6 0xd6c47584730786 0x24cc75386630cea 0x25a42e685d31dca)))) (q (q (q (w 0x192c3d08717129a 0x121447541ad92ca 0x6b44698ea70cea 0x259432587a10d36) (w 0x6b64a689690ff6 0x19242818e110e15 0xf0c78b870c88e7 0x23ac23988d30736)) (q (w 0x198c33a8f0f06b6 0x3b944998ea709f6 0x17342e981ad1282 0x25a477e8551003e) (w 0x15042c841ad929a 0x6b42ad8efc88e7 0xd6c33e8ee28b8f 0x182c1de839b0786))) (q (q (w 0x198a00fc01f0b0a 0x234c00f88eb16a6 0x174c2e3894108c2 0x1e8438b85cd04f2) (w 0x3b9449989650c96 0x190445c81ad12d2 0x1264220401f92ca 0xe5437841ad892a)) (q (w 0xec41f14279873a 0x38bc780818088c3 0x171e00f841d1246 0x16ec2e8ca451bf5) (w 0x2582341c9650bee 0x25042e386831ad2 0xcfc324822f12ae 0x20fc0a681e912f2)))))) (q (q (q (q (q (w 0x17342e98391073e 0x3c543ca45c7803e 0x1a0e2e389650c96 0x19c4771835b0785) (w 0x1e8438b868312c2 0x23ac2e389650c96 0x25a433a8efa8b8f 0x174c4b983c08d07)) (q (w 0x2444e143c18b9a 0x22743e98e15003e 0x1a6c1e082dd05c2 0x1a0c47589690e2e) (w 0x174e65d89648783 0x1a6c1e089ab107d 0x171c469839b0ba6 0xf0634188eb12d2))) (q (q (w 0xf044b086711d4d 0x20bc77543c192d2 0x259400f83c11282 0x2c4200fc9650c82) (w 0x7c45c43c1823a 0x8bc2dd401f929a 0x194c1bd8f028b8f 0x174c74789688ba7)) (q (w 0x2c74507801e8ba7 0x17342e789711246 0x27943ca8983019a 0x3d0c4b0864b0f3e) (w 0x259400f855b12ae 0x33624b8a12803f 0x3cba24bc4bb1699 0x259200fc965003e)))) (q (q (q (w 0x23ac00f88d31caa 0x3c0a00fc8b90ba6 0x7c1ad89650c82 0x173625a844e803f) (w 0x16222e7c2890c31 0x13c29745d3898e 0x1e544c18e788d07 0x18409b81728d1b)) (q (w 0x1c2e1b082788d8f 0x19a23e9c68b04f1 0x146a3fdc51b0936 0xdec73845f18be2) (w 0x31f401981249037 0x1bc12b483f98ea 0x22e63388e4a913b 0x2ba41f286751071))) (q (q (w 0x2fb442248d386f6 0x184c4af48eb91b2 0x94c3578254920f 0x248e14282568d5f) (w 0x24ce00e843d07f9 0xcd24a0c19103a1 0x19a219ac66b0b66 0x20439f494d8b66)) (q (w 0x17842de862892af 0x25960888a3092c3 0x107411a875107f9 0x106476443fd9266) (w 0x19d41f2475187f6 0xb7460c493386f6 0x1b6636c86ec92d3 0x2a8a4b9c01f1795))))) (q (q (q (q (w 0x85413d49ab8c56 0xd0c1a283ab075e 0x6c64f4a31803e 0x6c01082569547) (w 0x2f2e0ff8932963b 0x19b21d8c3b107bd 0x17bc2d74bed8742 0x327e05c805c9833)) (q (w 0x32ee3f28c750fcd 0x1bb2725c34d0cd9 0x16c2738c2d5059e 0xf0a747c5e10b7a) (w 0xac405b4ea786ba 0xfdc20f87508563 0x19c433988e48ea3 0x107c03284429dc7))) (q (q (w 0x3bae11a85ba9dcb 0x23344728c7d1165 0x54439f4efb92a6 0x3c0631985a89dfb) (w 0x1e9213dc01f04f5 0x7c4e247a5803e 0x25f600f897c938b 0x2b421bac01f06e9)) (q (w 0x7c54f4ad1803e 0xdb600f836c953f 0x2dc25b4c01f16d1 0x7c5164b71803e) (w 0x2df600f8b7c945b 0x2dca5f1c01f17c5 0x7c5444b73803e 0x2f0600f8bc09513)))) (q (q (q (w 0x2892004c01f0011 0x7c17d4a25803e 0x3e00f800e85f7 0x33ea009c01f0025) (w 0x7c2c04cfb803e 0x2d0e00f8b428b03 0x245a68bc01f1a2d 0x7c5524917803e)) (q (w 0x330600f8cc0954b 0x1eaa2cfc01f0b3d 0x7c48747ab803e 0x36b600f8dac921f) (w 0x39d24fec01f13f9 0x7c66e4e75803e 0x3ae600f8eb899bb 0x306a427c01f109d))) (q (q (w 0xa14619401f803e 0x30ce0a2873e9837 0x1e4a6cfcd9f04a5 0x57419f4f038012) (w 0x3c5e63688cc9e2b 0x1bc2797c2dd0c31 0x4c3b44f43872e 0x17dc6f24f458012)) (q (w 0x3d26009873e9e8f 0x138426a8e750012 0x4c007877e9e97 0x8046ed4f4d8012) (w 0x3d3e1208a9e9bb7 0x3c0e009800f1e05 0x3d4610b82130645 0x98a7a9c1270301))))))) (q (q (q (q (q (q (w 0x27f41ed4f558b7e 0x1e2430a4f57938a 0x3d6e1b789fc9eb3 0x3d7600480130e69) (w 0x24cc7afc85313f9 0xf7c1d589fc9ec3 0x74c0ec4f6387ca 0xe20e9c14b018e)) (q (w 0x17046c54f65814e 0x3c7a44d8b844a 0x17842d84f498012 0x107c28f4f678b7e) (w 0x3dae12182669ed3 0x9a27b4c13f1ed1 0x394a182c3050b86 0x2fc06a4f6d86be))) (q (q (w 0x28860a88a209edf 0x3dc617682f904f5 0x9ea7b9c2251585 0x11821dac3b7076a) (w 0xedc54444619eb6 0x163c02f85cc9eb7 0x3c00a45cd82ee 0x1e8a7bac0090026)) (q (w 0x1fc048808b0afa 0x3bf677e88d89eef 0x3d127aec00f1eb9 0xeac13d4f45801e) (w 0x17ee2fd86169ef3 0x32ee3f48cbb1001 0x3afc770849308b1 0x156c07e858f1862)))) (q (q (q (w 0x6447ab4f7b87d6 0x31d44a94f578372 0x31f44424f7d919a 0x55c39e4f7f8426) (w 0x9041db833f02ba 0x215447c8c6d1512 0x3c561228f149f03 0x1cf407380e903a9)) (q (w 0x2a6c10f83b51e2a 0x3e0e18888551586 0x28ca230c4611ec5 0x3e161c28a89076a) (w 0x11827c3c05f04c1 0x9aa230c67503de 0x89442985c113fa 0x1fc0a5817c9f13))) (q (q (w 0x3e0c7ad8a209f17 0x41408a873d10aa 0xf9417a89c49443 0x27f45f1487390e6) (w 0x21cc1bf836f1eb7 0xebc7bc4f838cea 0x3e3668c8f609ef3 0x3b6a134c5bf04d1)) (q (w 0x5743c84edb87f6 0x3f43474f8f82ae 0x17fc3354f9181ea 0x2b0c10f83b49f27) (w 0x3e5e1db8a329f2b 0x270a7caca891f29 0x3e0c4604f99812e 0x3e0e0f48f829f37))))) (q (q (q (q (w 0x3e7633884db0b31 0x9ea552c6771549 0x23c255cc3b51572 0x3e6a7cfc6770ce2) (w 0x18527cdc1e910a2 0x261428d4fa18bfe 0x17847804985883a 0xdb27d1c99d0b7e)) (q (w 0x2da67b18b6905d2 0x5347b1c1e90301 0x25f60a6897c9f4b 0x3e9e0ae81571225) (w 0x3ea640f80fb0ffd 0x146a7d5cad30c2d 0x1d544f2851d1ef6 0x2b545188bc09ef7))) (q (q (w 0x354c54f4fad8622 0xc0a881249aa7 0xc446a94faf81ce 0x1a5634a8b389aa7) (w 0x256c4b5872b0fad 0x39dc2df82cb05d6 0x39c3ff81251d4a 0x2f5e1208e6117ae)) (q (w 0x256c421841d0d29 0x2a241c38bd71f0a 0x31f447788811ee6 0x39c19f4695844a) (w 0x98c13382b9173a 0x398412685c11d4a 0x249a5ebc241044a 0x3dcc5448bd70d2a)))) (q (q (q (w 0x36e234ac88112de 0x39ac2fb87530ee2 0x190c32286949cef 0x2f5c54446958a0a) (w 0x22044b789271ee6 0x8861108ae697af 0x1a5632186951179 0x244a182c0950609)) (q (w 0x3d5a752c1450296 0x1eb250ec379143a 0x36ea7abc4dd09d2 0x359475246978d2e) (w 0x36ee49387ff03d2 0x16727c2cdcd1085 0x3e627d8c67109e6 0x1eb26ddc9271b76))) (q (q (w 0x15d47ce4f998aea 0x36ee0b58dba9f3b 0x29427d9c6070c49 0x1fc4894fb58ab6) (w 0x156c6e2851c9f6f 0x1514511881e9b8b 0x371609c8dc49f73 0x9827ddc04d1225)) (q (w 0x8943eb8f7705d6 0x5f404589129eef 0x10646d84f8b9f16 0xdf44ad4db1893a) (w 0x22045448f77045e 0x16fc2d5437d9b76 0x39ac4ad4dbb8bc2 0x2de61c38b789eef)))))) (q (q (q (q (q (w 0x7627dec5ef04f5 0x1fc4e14fbf8572 0x7a47c581151226 0x2b9c13d4f8b8afa) (w 0x3d860ff8f609f83 0xf1438689831eed 0x36ec4b5837d05c2 0x4541938ba906b6)) (q (w 0x8947c581271d4a 0x22047b088ef0736 0x210c09e8bd486fb 0x22047b088ef06fa) (w 0x3f021bec8d7124e 0xadc5448e671746 0x17045eac26704d6 0x256a7bbc225012e))) (q (q (w 0x22047bb89271b1e 0x8945bc881f0a8a 0x22047bb837d12a2 0x3ea41cd8cd686fb) (w 0xd6c1bd838711de 0x39dc4ad4cd78ffe 0x335c5d18dbb12d6 0x190c3ff8139044a)) (q (w 0x249c322896f11ae 0x2e747b54d8f8c86 0xc5401a83ed04f6 0x2e8c18f85ad15ce) (w 0x22041268e67064e 0x335c573c5c1044a 0x4e4322896f1b1e 0xdf432188d70ffe)))) (q (q (q (w 0x1a54321864512de 0x22c03f873e86fb 0x44456883268d2b 0x363e38b878e99af) (w 0x28fe1128a3f17a9 0x8425eacedd0ead 0x8462d685ab006a 0x399e31686310646)) (q (w 0xcde211823b066d 0xc9c189821f04f5 0x223c1f64e778642 0x202a447cf511b16) (w 0xf1a6c5c7690212 0xe044534edd9b1e 0x190c45e4f6b9012 0x5d21bec37d1f17))) (q (q (w 0xb441e34adf95be 0x3f0e2b38eda9f83 0x2da27e2c72d0889 0x3dfc42a4b6983f2) (w 0x3f2608289129f8f 0x36ec045807f07e5 0x8942be85bf147e 0x249c20e895a9f97)) (q (w 0x178c20185b09f9b 0x203e4078e6a9f9f 0x5ca7d0c2d11f41 0x52c6194fd180c6) (w 0x3f4e77084589867 0x244a5c1c3f51705 0x3bc43d74fd5831e 0x16444f383c89de3))))) (q (q (q (q (w 0x2d2e5a585b693cf 0x92a4edc9db07dd 0x57439f4fd7856e 0x13342c8415782ae) (w 0x3f6e5dd88d69fb3 0xf0a7eec4e70b39 0x64c0db4cdb99b6 0x84c10a8262836f)) (q (w 0x3f8617083c69fbf 0x25427f1c60b0cf9 0x3f9647786750ab6 0x12d421f8455124d) (w 0x29bc2c7805f082e 0x1b0c4c1876102ee 0x1d363a6874713be 0x249a7f3c4b50881))) (q (q (w 0x1eb27f4c95116da 0x3d0a6b0cd610ade 0x371c3ff4f438726 0x18cc6dd4feb92a2) (w 0x3fa46b04fed9bb2 0x1ffc0f489271fd6 0x15a47694d6192a2 0x100c780865c9fd3)) (q (w 0x3de41ee4feb8bda 0x3fc626484449fdf 0x13341708fab156d 0x4dc211810e9fe7) (w 0x3fd60998170821f 0x2b4e3098ad30b1d 0x3fde1098dbb10f9 0x156c09e8b8f1885)))) (q (q (q (w 0x310e15c8a24971f 0x2e9a7fcc2cb04ad 0x2d144e24ba780e6 0x1a82499c93307be) (w 0x25d41074ffb8f12 0x2f5428e4ffd956e 0x3b6e1f48eda97ab 0x3ffe1a086871ce5)) (q (w 0x3202800cb4911cd 0x219c61880610976 0x3f40ba8a510b1e 0x260c3af87570d86) (w 0x2712801c55b0a3a 0x197e32f83dd0bd2 0x8b2802c1ef104d 0x31413d50078526))) (q (q (w 0x402e2a2881ea013 0x40360f98111173d 0xf945a289c51f09 0x3e161bd888107be) (w 0x3e146e681e71085 0x13242c5851ca01f 0x7ec42187d7027a 0x15142ad8f8503ce)) (q (w 0x162e440900d103e 0x210a7c2c64312b5 0x2044895011827a 0xc840be822b062a) (w 0x8ac2d65013864e 0x7428450158816 0x7c26b8628a02f 0x16a43268d170806)))))))))) (q (q (q (q (q (q (w 0x26d4466401f8b56 0x22ac319801e8c53 0x31d200fc5e1172a 0x220400f501981e2) (w 0x406e49385bd124e 0x403a80ec7b51691 0x2204806881f0a8a 0x403e6b08bbaa01b)) (q (w 0x403645e87ff201a 0xcfc0fd86870619 0x8a47bc83dd07be 0x31d463e81150fda) (w 0x403446b501f9102 0xdf480d88bd203e 0x130c1fe500d8ffe 0x1d1c3af85090b12))) (q (q (w 0x207c2a28f3d0dbe 0x4ec80980f10222 0x29bc28e8423024e 0x2e3c42181e714e6) (w 0xff61be88a10bee 0x3cf440f875f15e5 0x22f41fe88d712ca 0x25ac49387ff0fd6)) (q (w 0x3f9433a89510ce6 0xff63218f85201a 0x1d1e0f3814d179d 0xff45c7c37b1179) (w 0x3de446b43fd8c86 0xc7c4a882290b16 0x345c31b83dd1796 0x162e44088ab172a)))) (q (q (q (w 0x235c421813d101d 0x2d146d68391138a 0x25440ff8bcb07be 0x22042c5896b07b2) (w 0x1ffc1fe8f85117a 0xf644a8458b971e 0x162c339867512d6 0xff632183fd1f0a)) (q (w 0x2eea2c5c55b1365 0x31d45cf88d703c2 0x2f2e44080f11f52 0x2b43d684d9177d) (w 0x6e40df8193031e 0x235c09c90029b5b 0x258c32980f118ea 0x4e42c5500d9222))) (q (q (w 0x1eac574839111ae 0x1f5c0f588811842 0x6440ca81248b17 0xc4c1ac8a9b0642) (w 0x210c2c5864f075a 0x5ac2828ed31ffa 0x7a1acd00d032b 0x200c199401f8b7a)) (q (w 0x7c4b5858b8bee 0x22041fe8139046a 0xf7c76989ca9007 0x8a44b58f79032a) (w 0x2f2c63e8881003e 0xec20cac3fd02d6 0x156c2b488431396 0x22f440188d7032a))))) (q (q (q (q (w 0x228457388bc832b 0x2b9c4504195832a 0x3f941fe88bd06b2 0x19d44a8867312d6) (w 0x656493895b032a 0x6521acc4ed12c1 0x3c39c4195971e 0x6521d8c0130012)) (q (w 0x5ac5e541958c86 0x200e09c807517aa 0x156c4a889cb0b2d 0x3e2c40185510ad2) (w 0x345a401c3fd032a 0xb2c65649619156 0xdec1148f7907ba 0x31f410d80751102))) (q (q (w 0x5ac40188d71796 0xff67c5819507fa 0xff4401c37d1141 0x2b9e779895a87fb) (w 0x19cc7f28ae992d6 0x656321819507fa 0x188a1fec4031529 0x190c4774a9585da)) (q (w 0x9ea0cac195171f 0x220c13d45e98bd2 0x2c26584817c9107 0x2f2e2b48e7b1d65) (w 0xa2e737828b0b55 0x188a610c64d0cc5 0x107434c4e7b856e 0x146c09b8fc28d33)))) (q (q (q (w 0x76228fc7510a3e 0x1db42dc4751876a 0x12f625e858e8edb 0x220a759c64f1f79) (w 0x220e33185ef076a 0x9e27dec5ed0cb9 0x18cc7374fc38dea 0x17dc7ac4fe58cba)) (q (w 0xf1c08187d29eb3 0x1f4e361871705ba 0x2f5609b806117a9 0x2a0677a8a811451) (w 0x125a806c4750ef1 0x40c2c6858f1dc2 0x1c5435e89e502e2 0x1840ba44978e22))) (q (q (w 0x1a2c4918278a027 0x4dc0b683c70792 0x3f480187150dca 0xb743298f7b01ea) (w 0x16d2801c55b032a 0x4b428c87d30eea 0x407e03a8d1ea037 0xdd43308eb30cc9)) (q (w 0x407e263901e9d67 0x3882806d00d1bc9 0xa4c2d74e2180ea 0x408e3338616a043) (w 0x12e424e85fd16bd 0x2c745598b8a96bf 0x17e413a4ab38036 0x1394056848e84eb)))))) (q (q (q (q (q (w 0x67a2fcc5ed0806 0x1e24797419f8a6e 0x1960328254a04b 0x30f2813c0791225) (w 0xadc12c4c3d8062 0x23d618888f484b3 0x3f3a742c3111d09 0x78c5964fcf8b7a)) (q (w 0x3fde10c8ff6a053 0x3c421acc67106b1 0x1fac0a04f118c92 0x4063f581008283) (w 0x39da552c1f91549 0xca447e4e779a32 0xfa61f48a8e91fb 0x2222547c3eb1ddd))) (q (q (w 0x31d47c04eef9f36 0x74e00581d29f03 0xcda439c1e710e5 0x172c13a4337827e) (w 0x2f067a88bc084eb 0x26aa6cdc2391b35 0x12e46d849ab8c6e 0x125624a847e9b63)) (q (w 0x2afa6d6c1df1b59 0x28847c04abf9916 0x3e061c38a169443 0xe1c08f8e9d0641) (w 0x3e361bd8f8c9d3b 0x28720e9c46503a5 0x4cc6e54a1d83c2 0x220e1ba88829b97)))) (q (q (q (w 0x11327cdc0751bbd 0x27ea815c3f5082e 0x265a4fdc3870222 0x854544502d931e) (w 0x13040368ec8a05f 0x199432785e880db 0xdd61ba85e98cc2 0x18cc327822104f5)) (q (w 0x29c453750319106 0x1c40bb50338f5e 0x39a6734861ea06b 0x40de31586370691) (w 0x198a7ccc56f1f31 0x3c0433150398c66 0x14248158afe9e03 0x40dc1618e7aa057))) (q (q (w 0x193c42f83b504f6 0x308467886630c66 0x178445e8881070e 0x83c3eb4e7b8b7a) (w 0x40ac3b584f10d86 0x39ec40f85451b92 0x156c46b85bd0e9a 0x256a3a6cfe91086)) (q (w 0x1ae44c18e7b92e2 0x1d34493807502ee 0x1f4c3b5474d8ab6 0x34da815cdc906c2) (w 0xadc81b895b1f72 0x63c0c88bbf04f6 0x1eb426c80c103a2 0x31540ef88810bf2))))) (q (q (q (q (w 0x34dc80f89269a6f 0x40ac40f826f04fa 0x1f5c1c8834d073a 0x3ff424b83c70792) (w 0x1d344b5867d05ba 0x268c4218127025a 0x194c3ff8fe917aa 0x22f41de891112c6)) (q (w 0x6544a8855b11ae 0x1d362de89e0892f 0x25c42fb892712d6 0xe444bc862d12b6) (w 0x26b4284866d07ea 0x1d7c09389df1306 0x37244e98a510ec2 0x22f44b2881f0a8a))) (q (q (w 0x10ec5eb49e18ab6 0x34de45088bd0ca6 0x3f341c3900b15fd 0x228469b88bd1ee6) (w 0x235c4a889e1092e 0x9ec319885e892f 0xaf454488ab172a 0xd642f085bd0c3e)) (q (w 0x19c445e888109da 0x326c45049e1892e 0x110a7dcc7ff1a6f 0x1d420e8d6d0a3e) (w 0x1cb473d856512b6 0x3ee435c86bf1306 0x249c48889631142 0x3fb228fc7ff13c2)))) (q (q (w 0x8a44b949e1844a 0x3ee61888b95063e 0x3ee41c289731339 0x278428f8e850fda) (w 0x235c45e88810ce2 0xa2430a451f892e 0x1e247e6c3c913c3 0x1ed43d887170fa6)) (q (w 0x4b44ad85f70cd2 0xb7448889631346 0x2f540ca851f12d6 0x194c21d8bd71142) (w 0x1f4e3ff88bd11ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877308237277976117252),(2,963857191877664901),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,77380587593315588282744994),(19,6936696433977102352517),(32,210014103412795),(35,129659876868988179732037639),(40,262470492037476332793527459884),(50,10920801280799883444231),(54,153825243944825769812522872142641324171270),(59,178283314408939000453610389508),(79,900812294652559497),(80,123160269340830),(101,68009715161149554038136982),(102,2251609936497483573855380341899308),(119,968373436022988947),(128,1033125767164584837124),(129,1261054627659587589),(135,463918592052854791),(160,16321605477540953080250372),(161,152458630924802334858062705820768063848457),(171,9297983259302731743356),(179,1724940787072729168),(189,1491011),(202,139094060081216),(207,1004404982089474194),(213,29319587378408007435190284),(214,1477232909882040388),(215,837758051981418645),(217,62870636581021727692275848),(218,4138077076589425978151056727736452),(219,8080394567646874599564),(225,3468267139272943026198),(229,8228112653018759282849),(233,67103020661321796974485639),(262,20871757886),(263,1261030437329993745),(264,8560307180278673342613),(270,160531650748420),(272,1139538264241578153),(278,810742502202318980),(286,10847144907794660253702),(287,10847144912193109417990),(292,95668787273862),(293,100067236438150),(300,11879637129),(301,113263121064103),(308,1085464278562291848),(311,37480611392548597035008028),(314,279808000370424893023302664236),(316,1819512527936544812),(317,102266259734690),(325,8707908162161353302184),(334,1067448230181314708),(338,210013029539887),(342,170427993677839),(344,9961593115210722435078),(346,128452426897000134244352014),(349,557135889458790364289495687303),(363,1441187618913361937),(381,869296994543485073),(386,1085478022457639057),(388,959370086871089305),(391,1108003719927357575),(406,2398355982998929981462),(410,115463853218432584549589014),(411,463918594536169479),(413,3006791),(414,231454580465702),(415,104465886920854),(419,1589797059492626440),(427,1017926228882333860),(428,1139543211977023664),(438,869298643609600157),(442,9445872508947844579485),(446,11342110805),(465,210013029621791),(472,981897982156275784),(474,860288145685758111),(476,549703412597448901392638066830),(480,14295474309),(491,508963389252026441),(492,508963389251969097),(499,80273342496835),(500,32039854985043498058162180),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(510,1139538264241840329),(511,1459212463857246212),(512,117112082899145),(516,959381083329708165),(522,954875284611965060),(530,12027664488512367419398),(531,12027736546106405347334),(532,12027736550504854511622),(537,117661570236615),(538,113263121064070),(539,117661167575174),(540,117661570228358),(556,15053020595190753755202),(558,923326993851793540),(560,76472859994753809337565343),(561,932334193106534532),(563,1860034478551121945),(564,986377388634980484),(565,3800466176181140906009),(566,119860593524899),(569,1585320400853270605),(572,12987985061900783788040),(575,1540282755446349903),(576,126034501605920164077404172),(577,1153060607123661005),(578,1396163717603188761),(582,138554573168781),(586,188022327484495),(587,76472822772450106924253204),(590,1860048774350102601),(591,1612482187558133839),(592,14430150852),(606,1585320401457242129),(615,6815127335798129937043953392230409),(616,2271892346101135253292025345753104),(617,2271892347914856037619194541916176),(641,122060220588179),(655,76473449961748613049008148),(659,122060220711062),(662,1013428127551529110),(683,1585320401323122719),(688,1585320400517718047),(702,99517144965267),(703,1008928925903593630),(704,8892344073304956797065),(709,508963386432995350),(719,1013428127148482695),(739,1612380483202375750),(742,7140101487663216031230540560670740),(743,13577312588992682000429),(744,2941049),(745,12987016787982040137801),(750,1639378441600868396),(751,1639378441399271468),(756,9445872508948784201890),(760,846849518089057877544653094918),(761,815235655193903188),(764,1139523419156750481),(765,13577312601638340788271),(770,13503521126143398363182),(772,16040706222),(774,1720437187378135121),(788,1008906378532282399),(803,222109671293012),(815,5192923331761461956805540697096351),(831,1751936540138848260),(832,1396146123605008409),(833,74357129229057799958372487),(834,1787965337157812228),(835,1153027620096827559),(836,1751958533056086060),(837,1823994134176776196),(838,207264452108310),(839,1842008532686258180),(840,7748447747163028619411),(841,1878051627853185044),(842,9297920205609078169724),(843,3800421130838347137049),(844,31133418915280305019871273),(845,3547447),(846,227052842434582),(847,1769972931565568044),(848,13577312605487772540976),(850,3318031),(851,15089787958356128948230),(853,3481873),(854,3547409),(855,10921787565269785313284),(856,117112082702493),(857,170428664832038),(858,212945636025492529259076435972),(859,1153060608666992819),(862,3449113),(864,3514649),(865,3547417),(867,10330568516986596392967),(868,3350811),(869,1842030525603495980),(870,3547421),(871,423372451913875478),(872,3547423),(876,262474118076966323544475885574),(878,3350823),(880,3547433),(881,3481897),(883,12101573072442572193800),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,12876304794493026664514),(888,1819512527466643500),(889,14430150804),(890,14942340130748496445506),(894,2287643989510520619016),(895,3449143),(898,99136086609449551411879961),(900,118211795656861),(901,14905446628856175239197),(907,3547457),(908,3252549),(910,3252551),(911,3318085),(913,3318087),(914,7932924198398115102855),(917,34155954825245761330159633),(918,3481929),(919,2941257),(921,80273342496875),(922,756685010740740136),(923,14610298737421724516418),(924,900800198816596040),(925,954843394345042004),(926,864771401797632064),(927,1134987379439861884),(928,1080944183911415920),(929,959367336615452819),(931,9445602261084432228505),(932,2793793),(933,188029843783767),(934,1139543212044132548),(935,2810177),(936,549700692145365843807275499662),(938,3514711),(940,20605184100368234344513846969725632540),(941,12950091770787864870978),(942,963850593599782998),(947,1932106369059242001),(948,819735405523927094),(950,163284389511206),(951,3449191),(952,3481959),(953,609133602644441524198700105860),(956,37480722203628425615786028),(958,465524889391372461626040720308648997437444),(959,80273342496870),(964,3481969),(965,684627416702812184),(968,1008886589873487968),(969,98965845491844),(972,954875284611965077),(973,118209782243481),(977,657604719426961424),(978,4422080338314117699579800034803847),(979,3121473),(980,1085491219550249096),(981,58337681405932862709162129),(982,119860593524856),(988,62129319690278),(989,1085491218744410245),(994,1153060608667197636),(995,7268841412844082880644),(1001,5131947327563274127448962387853332),(1007,210021687107687),(1013,548888),(1014,824242854582845560),(1021,1720563080452825167),(1025,65976536834088),(1026,1396163717603188767),(1031,3800421132488084480022),(1037,1139514621720789020),(1041,1585320401322975249),(1047,118211795656857),(1048,711649014467035166),(1055,626461740068109465145184551058),(1059,117111478722707),(1061,968374537145360519),(1063,58337607564905675761115289),(1065,106115422920873),(1067,116010624778388),(1068,210560637919254),(1070,77379812613877415105822880),(1071,1139538264241643693),(1073,6235720156976914792583),(1075,1585329197751640141),(1077,12987016787981905879113),(1079,9445602264932789985425),(1081,77378373745318368619258009),(1082,140752589545632),(1084,99516809379987),(1085,175926223011871),(1087,8892402629997260054577),(1089,76473782286916550269329565),(1095,7416406362082459566212),(1102,10920688686960572833809),(1109,1153060609002537147),(1116,1139543211976859805),(1121,14430150857),(1122,109963243085895),(1129,626455997301522404234647830558),(1134,16107602031),(1141,76169447826614099730939934),(1146,959367338091946117),(1148,824258248953725061),(1150,7932991765037983121540),(1152,1153054010859307215),(1154,7859263343234412232836),(1155,13577884562641187070032),(1156,7859128216003533652100),(1157,34156139337704901708029969),(1159,9335065917328345809041),(1161,80273342496888),(1163,9335137974922383736992),(1169,10920747237604623458312),(1177,5192923324203904674261184871137439),(1184,57430876234641815261855886),(1190,1720431688813174823),(1195,76169742915970285777748092),(1200,77380587593311189900599458),(1202,1139511323186667673),(1204,1657386792460492841),(1208,1540287703718486089),(1209,76473819180408546650243222),(1210,2892057),(1211,3579091739243838603272),(1212,1107989974220185750),(1213,210013029589023),(1214,74355690229871275607793812),(1215,3468379737509561810952),(1216,3579060201952221798408),(1217,3383639),(1218,3800452665382795771912),(1219,31133308234815862963617800),(1220,31133308234815862091358230),(1221,3383607),(1222,247718872306884616),(1223,154485544902678),(1224,279253415144636436),(1225,170980568129567),(1226,3416445),(1227,1261055728110739476),(1228,210014305050686),(1229,117112082432069),(1230,140754468946161),(1231,140754468872411),(1232,1108003719927685270),(1233,423386195406536724),(1234,9076622340864584368191),(1235,16846069908),(1236,1153060608667197588),(1237,1720513058646966366),(1238,3383679),(1239,7822108621017824526366),(1240,999917328669024391),(1241,51682885484566),(1242,5838921759),(1243,959382182841196677),(1244,34155954825241364089143327),(1245,130304208502896),(1246,1067469668241768532),(1247,140754468921580),(1248,9297884160865784561694),(1249,1013397337601654920),(1250,869299742987010207),(1251,2547833),(1252,117112082702489),(1253,725145517147291678),(1254,6715326459403781218327),(1255,1441187618913329169),(1256,3579091736498750930966),(1257,60479649857628),(1258,508963389252026448),(1259,27716730942),(1260,51681409089596),(1261,74356280534697629862477956),(1262,27717787758),(1263,3416405),(1264,13577312605485356417069),(1265,436900847076171846),(1266,3514721),(1267,3579082725450198777904),(1268,176478126587984),(1269,53331683164191),(1270,999917328266420359),(1271,210013029670967),(1272,1044959372659425413),(1273,210560839303216),(1274,60477502111792),(1275,176475777458214),(1276,84122639433756),(1277,1139546507558756505),(1278,869296994543542434),(1279,175926222970928),(1280,9445818439364976648352),(1281,1153054010859135136),(1282,900804048113533000),(1283,4169459608299785142320),(1284,819739254820864054),(1285,84122639728724),(1286,140754468872380),(1287,193528073035870),(1288,1080948033208582228),(1289,262470492037476332793191841836),(1290,15053034108739421585474),(1291,103366241001619),(1292,117110606307475),(1293,7933005284632488460420),(1294,58337349278957948676317332),(1295,1153060609606557877),(1296,42041338537054265271732960408642986048),(1297,1153060609606459549),(1298,9445872479810987868322),(1299,193520556761168),(1300,1720437186975481918),(1301,207262304362544),(1302,105015844151461),(1303,1153060609002676412),(1304,9076667379610442629270),(1305,855784546259771542),(1306,495447640419844144),(1307,51681409089584),(1308,7859218302291611558036),(1309,810736453881167936),(1310,7822144650911939199040),(1311,1139538261221646472),(1312,2629753),(1313,1085491218744549509),(1314,3383655),(1315,9445872508952140120272),(1316,116010759012502),(1317,1139534415481462938),(1318,4169428083102393548848),(1319,508963387104280624),(1320,436900847076171798),(1321,436900846740570134),(1322,869294244422164616),(1323,689133764974657566),(1324,968374537145335958),(1325,9334921796642577686697),(1326,53332153073686),(1327,9445872482559699689625),(1328,35738154885158),(1329,175926223011895),(1330,7416311777694326096017),(1331,117112082432133),(1332,176475978784806),(1333,2629929),(1334,1044959372659728548),(1335,188022998622278),(1336,3449175),(1337,188573828309086),(1338,508963389050642502),(1339,175926222913567),(1340,3449161),(1341,532378595771699729860166623240),(1342,3579082725450735730696),(1343,3579091732649990471688),(1344,4169428083101185531945),(1345,51681207705638),(1346,900803498021822473),(1347,2150190453584585897409895756611588),(1348,1139514621721690274),(1349,3449129),(1350,7047444454062500708488),(1351,262474119257666047147497807878),(1352,100617461989524),(1353,9224371956382669463709),(1354,72846562344937562890952873),(1355,23690199102),(1356,53331683188767),(1357,103366241173637),(1358,1724931989905834064),(1359,869298644079460514),(1360,15237879902978077622366),(1361,1333088032240345093),(1362,8892344059559316570269),(1363,194068164886588),(1364,3579091739246523301948),(1365,1585329197751697481),(1366,391851654179504150),(1367,3468379737511575207958),(1368,3514697),(1369,279803768023152502811975131141),(1370,34155733486834873408847880),(1371,1585329197751713809),(1372,4503148070659668846165739286274198),(1373,1261030437330010129),(1374,117658348167263),(1375,115456548303288441397321772),(1376,9298059812248247607377),(1377,103366375415972),(1378,6936818032816711508108),(1379,103366375415981),(1380,3579082725450735714312),(1381,1108007568822427798),(1382,12101392913613734617113),(1383,8264789916147530276873),(1384,851279847053607069),(1385,4169459615997507649616),(1386,99517749108884),(1387,180871340670984),(1388,71333560125763489279221905),(1389,34155733401264832295149588),(1390,103908211351590),(1391,2398355979149095649288),(1392,756683907134595081),(1393,154487894016080),(1394,3579082725447514095624),(1395,540494084000374857),(1396,1080929887575531593),(1397,2287643984011888607240),(1398,3579051193653321211926),(1399,163279154626568),(1400,391851654179397652),(1401,1585320401457291293),(1402,1261038134985170951),(1403,761196308224704645),(1404,2629913),(1405,2398346971949840908308),(1406,11437274089914821238809),(1407,53332488675398),(1408,8855256872091256037399),(1409,1261048029516038149),(1410,1261048030589820950),(1411,193520556802135),(1412,732908865935109015773110386724),(1413,62870636653085369849487502),(1414,72845455256526777146785932),(1415,67102504256071074493677710),(1416,14295400581),(1417,53330676514847),(1418,963862685744357416),(1419,8120942654),(1420,563003285842878534),(1421,63475173286816934754680979),(1422,1333091880732368901),(1423,8855139752659871146012),(1424,176478126571600),(1425,4868332964281059952614886513688712),(1426,1135024764445753439),(1427,14295400595),(1428,8080520668986331078804),(1429,1108007568553975958),(1430,1013428127618302111),(1431,1337609226201628680),(1432,1013428127551512736),(1433,1661854653530554376),(1434,118211795779732),(1435,1441220604597764125),(1436,210012559908895),(1437,163279154610184),(1438,2693440830086247030804),(1439,10920801280799883444249),(1440,12618036865012607475737),(1441,9445602259984048185489),(1442,1153060604975915181),(1443,12101573059248230899720),(1444,210014305050718),(1445,60480052248614),(1446,123314344747336099095494722),(1447,968374535333118072),(1448,10920936384940078211079),(1449,869298644079460476),(1450,6936800029962537058424),(1451,6936754985170774499476),(1452,33551491928950896100589612),(1453,9445602264932722991264),(1454,20771479608898944531284343423091736617),(1455,508954591950872624),(1456,91819959591047),(1457,815249399827603589),(1458,210012559826975),(1459,196820165517382),(1460,77379554359464781218594973),(1461,1657386792527913008),(1462,1153045213423935648),(1463,9335115466820724105365),(1464,77380144655277888233537695),(1465,1139516821281816738),(1466,9445818456958974943392),(1467,87971199107205),(1468,1139510222534189209),(1469,1585335794821480533),(1470,9445602263832338882705),(1471,905298849701363728),(1472,1153060604975751316),(1473,127554355568709),(1474,544983388365709337),(1475,66526762426390),(1476,1139548159779283132),(1477,12101573072442572177416),(1478,75564874335441879278280861),(1479,12885598272),(1480,103366240837765),(1481,16913170553),(1482,1153060609606951100),(1483,10920936392637465042952),(1484,131955623321684),(1485,8855401035659521876039),(1486,7416248718502241697832),(1487,77380587377131808972079252),(1488,959382182505652377),(1489,124807187701924),(1490,1477288985042165768),(1491,12101573059248096878609),(1492,124806717800596),(1493,968391031027835033),(1494,9445872500153832145056),(1495,9445818464106471563440),(1496,14942159953224739758086),(1497,14228103288),(1498,12101424440460393652241),(1499,31133049917342388060471318),(1500,13208364209365737611302),(1501,86869472370743),(1502,67102393539577835217404049),(1503,515043811359123902082040602744),(1504,9076662876011016405140),(1505,9298023808193663434908),(1506,99517748904069),(1507,1108016912255041711),(1508,1107986125795221654),(1509,47832447107103),(1510,8191178623676855869590),(1511,9445602261084432236694),(1512,6936718953624775065733),(1513,1860043276791914518),(1515,6752323575427304980552),(1516,1153060605445644453),(1517,8855121781692070961176),(1518,117112082866324),(1519,8855391997672062066729),(1520,8855337954475728314409),(1521,77379554359460933129224351),(1522,954848893111279751),(1523,98966650478679),(1524,1135011022027219100),(1525,959382179284066437),(1526,210013029621815),(1527,9445872493555621470356),(1528,47833118277663),(1529,9297978755151536250903),(1530,9445818439364506919072),(1531,138004548583588),(1532,1153060608667058340),(1533,7896021713497137275014),(1534,3579051193653321211912),(1535,141303352131649),(1536,14647012062339038109700),(1537,1612349146650828841),(1538,1612350795918270505),(1539,210013231210558),(1540,123314603042287727034376258),(1541,64079746868077093224218708),(1542,139104060145843),(1543,1130538760830238870),(1544,1261023840260128773),(1545,2292152473992968654439164059787272),(1546,34155954870281758745002032),(1547,1441214007528095785),(1548,1139534963693428900),(1549,49187399125023567013976758931119480838),(1550,1139531116677685405),(1551,968373436358566035),(1552,139104060399804),(1553,53332622934078),(1554,53332421550142),(1555,1396149973036507155),(1556,968380035039142047),(1557,7932969245937045520414),(1558,3088681),(1559,193520556793885),(1560,193520556793941),(1561,9297875169613139968124),(1562,1585320401255964703),(1563,1261054626988498963),(1564,1333140809469730852),(1565,140754468438203),(1566,108313439338637),(1567,1261038134314082312),(1568,13577312605486161862673),(1569,9445872481460993532066),(1570,7674777890300112208007),(1571,117112082702469),(1572,1004420928095117432),(1573,74356870952119471957000312),(1574,1153060607123431581),(1575,981897982156210240),(1576,62871559003799854209179781),(1577,1657454962584436816),(1578,1153060607526084765),(1579,119996218156275477900419097),(1580,13577312604388126752847),(1581,1396149973036556313),(1582,170427993546777),(1583,12987016794579311231025),(1584,968361341193584760),(1585,25635987503),(1586,63472786966907651102848931733105393708),(1587,277330607695589446404865884176),(1588,594245072100710509292062048272),(1589,170428262178854),(1590,103366375415956),(1591,7379562373944026071057),(1592,9298127387684947132540),(1593,869298644079050780),(1594,1139516820879220884),(1595,2302073),(1596,495452590369857609),(1597,980480551227314684194674253890),(1598,1139516820879220900),(1599,9482446177196128600118),(1600,168797668150216573936684183442075429158916),(1601,1157493281471881280),(1602,6653437517734143567478510690828294),(1603,9445872479811256221844),(1604,9445872482560035291284),(1605,25636462686),(1606,210013029670971),(1607,72846562344937562421198993),(1608,12101424440460527869977),(1609,210030344020047),(1610,238052656554043),(1611,25389877308238377689071620),(1612,108312969494662),(1613,1261048030589820948),(1614,12101501001654058819601),(1615,59847953106111429574983815),(1616,2433145),(1617,968378385771700374),(1618,76170185763930494244798588),(1619,66522131382292),(1620,1265537886321950728),(1621,4464440855001540362257),(1622,1771072098453726330888),(1623,118211795853513),(1624,65893578449967793822720146),(1625,968391031027835037),(1626,66524816048176),(1627,74356870862035935812698271),(1628,118210788319255),(1629,5608476799326570856472),(1630,210013231112254),(1631,72845418376549429549342860),(1632,65894390187793823386845316),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1635,1139527815861141661),(1636,981902380337037398),(1637,9445602263833748308143),(1638,2398355979150169522184),(1639,1153060606586691772),(1640,968389382095954055),(1641,238048629997628),(1642,1333157301674344456),(1643,6678505071188846551193),(1644,227055459901495),(1645,2398355985746165399560),(1646,9335115446478148223133),(1647,154485074944022),(1648,176475777458198),(1649,292768064330924054),(1650,959372835784401053),(1651,3800344553700622368776),(1652,10920936392636995239944),(1653,279253415144636424),(1654,122060220317767),(1655,122060219670551),(1656,1085487370991116408),(1657,117111478493331),(1658,1477295581642145800),(1659,1134993975838253151),(1660,2398355975300804935697),(1661,633901773896662832675353378978),(1662,1477288984572379144),(1663,1153045213155164305),(1664,170428664832022),(1665,227053513662486),(1666,154485746229270),(1667,2941239),(1668,14942340134597927993410),(1669,14610298741271156064322),(1670,238048428613670),(1671,1337604827618181168),(1672,3579091739246523285552),(1673,8855446076609772716231),(1674,1585335794821480477),(1675,1085473625552068770),(1676,12617949347),(1677,9076798001593969074199),(1678,524941287118118364878981972100),(1679,3579091732646768836616),(1680,959366236432547868),(1681,869294244891959444),(1682,1080983771162443888),(1683,7859209291242790887558),(1684,968391031363379333),(1685,8892375589155761168519),(1686,1044949476249747589),(1687,495449289687171103),(1688,959382182505652371),(1689,31132238211059700178690056),(1690,999917328266616967),(1691,10330933351990343966740),(1692,7564011834922329342097),(1693,72845455265533977341075596),(1694,176478999076902),(1695,122602929266780),(1696,53332488470559),(1697,7895918079571503816727),(1698,1400642026651025416),(1699,2287643985662028578824),(1700,1261048029516054535),(1701,1108007568553951303),(1702,196819494248527),(1703,77380144848956864486310063),(1704,7674638256168252850309),(1705,74356059200793093166407842),(1706,3088737),(1707,1585320401457192977),(1708,515044718053547161499015979150),(1709,227061969854567),(1710,104465885880343),(1711,9445746397715132653728),(1712,9445449104057183043608),(1713,122609909424262),(1714,905323041642455173),(1715,76472859994752709356159124),(1716,1139548160853377249),(1717,609124534630761649470730125462),(1718,12618036865012607426579),(1719,31133418946813199999639560),(1720,9076622340863711936647),(1721,58337718276893112024162344),(1722,207264452165712),(1723,815239503753126021),(1724,1396149423549374502),(1725,13577312604388260708369),(1726,63778253305456582278062212),(1727,122608969900166),(1728,720663361822457991),(1729,87421443252359),(1730,4169459609949858037808),(1731,968361891083722887),(1732,87971199090823),(1733,55012803184930330922893340),(1734,139104999669933),(1735,3023169),(1736,5903665252851260727429),(1737,6752265023136403062824),(1738,1108003720128938134),(1739,14295834772),(1740,7859128219301800099880),(1741,1612345295138857007),(1742,9076653868811761860776),(1743,89467521238471766490513416),(1744,1860038328989442073),(1745,56826646987983072070380302455355416580),(1746,53198824209243672341971077),(1747,14295908553),(1748,12101573059248096747537),(1749,227054990180374),(1750,497708721800214830688769286264),(1751,7010587004059492991110),(1752,508954591950872584),(1753,67102393575606632236368007),(1754,99517748977797),(1755,9445818456959444656288),(1756,1612349146651091017),(1757,1139543212043870372),(1758,14295908485),(1759,887312492832915590),(1760,1441187618577842207),(1761,12544222866020157857817),(1762,436896996973273113),(1763,1153045214564442265),(1764,1585320400987529245),(1765,436899747228540953),(1766,436899747228737567),(1767,2695489),(1768,1013424279260496031),(1769,1153054010859307209),(1770,117112082473093),(1771,9335178530954368524343),(1772,139105000104161),(1773,9445818456959444590737),(1774,103366241099924),(1775,10330568524683177787400),(1776,129757943062724),(1777,1013431975842226336),(1778,13577312605486631624745),(1779,1697897196391268360),(1780,117111478722713),(1781,7416311777694326096007),(1782,8560239617486827618436),(1783,905316444102901908),(1784,1153060609606557853),(1785,66525352976425),(1786,66526292205590),(1787,1697904892972556313),(1788,1139548159779283125),(1789,3375225),(1790,16040706225),(1791,210014103412791),(1792,139104999809212),(1793,1013416029299327124),(1794,3579091739246523244575),(1795,11843246591219194896409),(1796,292768064666525718),(1797,1441187619047546897),(1798,12618009843414642122777),(1799,1720437186975244343),(1800,1108007568553951367),(1801,14295908557),(1802,170434436251703),(1803,999917328669073543),(1804,1139534415682609305),(1805,1139543212446990500),(1806,1002816059063748984961352482820),(1807,140752588628049),(1808,22065294554938933353062420),(1809,188022998622275),(1810,1720428389808480311),(1811,196820165517379),(1812,118211795820692),(1813,74357129229057803783684231),(1814,905311496300576903),(1815,905324141154082951),(1816,1153060609002479789),(1817,140754468626620),(1818,2891897),(1819,139104395993276),(1820,3137657),(1821,1153060609002578077),(1822,138003609215111),(1823,9445872513894774448283),(1824,1013428127148531847),(1825,936861435925414024),(1826,495449291633590334),(1827,77380144848956864553558185),(1828,2292174757820739162940200808988716),(1829,210013029638203),(1830,7932955736241568268438),(1831,959366238378950809),(1832,1540282755445891091),(1833,66524816064572),(1834,66524816048183),(1835,103911969529911),(1836,905316444572688534),(1837,999917329071923353),(1838,9335011874132817518745),(1839,75564874335441879278280851),(1840,100617462030484),(1841,981901280825409620),(1842,8560113501852780404871),(1843,9113736524087724253348),(1844,633898146602654637722290430148),(1845,1540287703248609302),(1846,8560113505701406646407),(1847,8707908162161353261224),(1848,14610330271413866733609),(1849,9076653868811560534184),(1850,1013429776953188487),(1851,846776247426293908),(1852,188022998622230),(1853,1540297049567322185),(1854,423386197889835039),(1855,227054990139423),(1856,176477455261727),(1857,968373436425642131),(1858,100617461899397),(1859,1013416029299310728),(1860,31133418915280303409061913),(1861,4169401060404648001544),(1862,103366241173677),(1863,1139543210366369956),(1864,9076766473646994022553),(1865,188022327074841),(1866,1139516820879220905),(1867,188022327271455),(1868,138553498476640),(1869,15033409632),(1870,139102516584605),(1871,117110136447129),(1872,1080973868241920017),(1873,47833118138393),(1874,716156463525953656),(1875,1441187619047694365),(1876,26296571794549288422514692),(1877,7464233777429770583498205906436162),(1878,117110136447123),(1879,122060220457095),(1880,122060220211335),(1881,1153060604506030237),(1882,210014103625815),(1883,262472003526792244406432153644),(1884,1013429776952729733),(1885,140754468946093),(1886,124808865546388),(1887,193520556818509),(1888,252559716987521837668862312452),(1889,210560839303228),(1890,8892402627796626940069),(1891,1008926177124515936),(1892,262470492037476332790507159556),(1893,122113314174702019414515753),(1894,140754468831411),(1895,1153045213625196697),(1896,8191322755910046236806),(1897,423386195809214484),(1898,864795044384989340),(1899,119687567288493311217205314),(1900,13503521126143398363185),(1901,262470492295739760873408970758),(1902,202864257908784),(1903,117111478493317),(1904,15089828501747556081668),(1905,1157564208629153856),(1906,12101455965657785245703),(1907,959374484917608601),(1908,959370086870941849),(1909,13208364209364596613161),(1910,3468379737509964488712),(1911,626465668671086741277997711400),(1912,1724939137335353417),(1913,508963389050642505),(1914,1396172513494884393),(1915,227056735281214),(1916,12101424440460393652249),(1917,8264880003536931782710),(1918,76167972019532010070442038),(1919,97313087823934),(1920,1139540463667675324),(1921,119860593524916),(1922,968391028141875336),(1923,14295400517),(1924,7342691439533838475398),(1925,3800322043399738040328),(1926,14610330274165867102252),(1927,14430150789),(1928,999917327058518166),(1929,113263121064079),(1930,855784545857036423),(1931,8264988121267559989302),(1932,135802303979684),(1933,1657386792661942317),(1934,7932820615056929751176),(1935,1860043277261791305),(1936,1445712111543705673),(1937,100616454529047),(1938,238048629997616),(1939,1697913688730034217),(1940,2535563670948496279326200072478766),(1941,119988581118654520838250505),(1942,10920801280799883427865),(1943,13577312604387119996969),(1944,810742502202318997),(1945,544992184123187241),(1946,1540287703517159497),(1947,1261038133911388179),(1948,999917329071923359),(1949,210013633912911),(1950,227056735281246),(1951,207265525981278),(1952,66528037625950),(1953,14905446628856175190060),(1954,981897982156128310),(1955,13577312601638340927529),(1956,1135026966690889852),(1957,9298172442926567202940),(1958,119860593524838),(1959,58337644489923968843964578),(1960,12148039828),(1961,87971199090711),(1962,1085464278562291876),(1963,1013429776952729720),(1964,1914091971288031280),(1965,633893309312749000191349375135),(1966,981897982156013608),(1967,869294245764472994),(1968,76472859994752709825937561),(1969,1013397337601654932),(1970,59243416400319521383055493),(1971,1139543210030604452),(1972,1540278906215915527),(1973,1139514621653680156),(1974,563016478237376571),(1975,53199193144132843315757192),(1976,1085469776657326242),(1977,103366375415977),(1978,981897982155915292),(1979,9334957824339279626393),(1980,869299743725289634),(1981,1062184593820167800035664404501),(1982,67706967156864590407270454),(1983,869295345544487036),(1984,139100368904339),(1985,76472859994746112286384281),(1986,835669),(1987,792726454291169289),(1988,7416460411876467294344),(1989,1474645),(1990,9335065917328211648672),(1991,8264965591174996852832),(1992,15089819494548301324294),(1993,210014304714799),(1994,626455392838612595821153370271),(1995,824254950418931862),(1996,1013432525396369528),(1997,84628017435285879810891796),(1998,9335137992516180377759),(1999,1157557610485874752),(2000,1657386792527601711),(2001,1153060609002602665),(2002,1013410532143866004),(2003,824246153117728888),(2004,702645112807268373),(2005,1589832798251384880),(2006,9076622342513583374484),(2007,7822243731756700311687),(2008,1139543211976687761),(2009,77380144848943670346776751),(2010,53332488675350),(2011,6235688627930359955576),(2012,633901773564382746919063273622),(2013,752181411314696312),(2014,140754468946125),(2015,67101913924231918769062030),(2016,1441214007528112175),(2017,262470492037476332793661743148),(2018,1914073826997092360),(2019,824258248550875200),(2020,6678410487348455309432),(2021,1139543209023971481),(2022,111232981829720293580865581),(2023,132504910110884),(2024,10330505457795518857223),(2025,2150158273491163044391430960373764),(2026,5866771765802279403640),(2027,100067437764742),(2028,1585329197751697425),(2029,100066162311255),(2030,1153054010859167904),(2031,127555161366691),(2032,1441214007528112145),(2033,141302278127729),(2034,77380587570814631703576744),(2035,1477295581642145860),(2036,47830836387860),(2037,1153060608398696649),(2039,77378373745326066140283042),(2040,12101501001654192971784),(2041,4169459609949992132625),(2042,1261055726500126740),(2043,139099563647088),(2044,1333162799232483336),(2045,15680241429890661425200),(2046,34155733495824480477544465),(2047,633899656173320000190058741928),(2048,1720480618355867712),(2049,42039127541455785109083388437286035477),(2050,8301904120267162320926),(2051,851279296895164548),(2052,6862963503626974257287),(2054,500916249433740749381948322464486266339369),(2055,77375680106307355289247768),(2056,711634717661126679),(2057,1261030437330010119),(2058,1044959371854258309),(2059,12544200348018799616005),(2060,1139516820879220757),(2061,84566687735253076836796723214348212492389689499770886),(2062,237502095745118),(2063,34155733495842073737371668),(2064,1062973770028261549),(2065,13577312597240294400048),(2066,15680241428790008881193),(2067,5645361291824506896504),(2068,1013428127618293917),(2070,3210012722240606617620),(2071,1139514621721690279),(2072,626467784328232117823553659037),(2073,210562986991686),(2074,1261048029516038161),(2075,1130507972356915350),(2076,139104060465340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612671,get4 s2612671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae61da8bbd1571 0x13bc2fc8f990b29 0x1c5c3c28fcc977b 0x406c2da8775148a) (w 0x17dc08782dd0a32 0x11d41448fc2821f 0x1c546f28615078e 0x2bec35f86c10f12)) (q (w 0xb742fb810f02e2 0x1f4c4ad85650ace 0x194c21d8bd71142 0x22f40ca891112c6) (w 0x1ffc28f896b11ae 0x1f4e5738926821f 0xa146f284c11d6d 0xf241ca839d0cce))) (q (q (w 0x32b43c48715078e 0xb7403a86bf0d82 0x24444b188a11a6e 0x25ac0ca87d306fa) (w 0x43c49387ff0a3e 0x249c28f8ae8821f 0x2ddc7178fc88fa7 0x2b9e0a681e91f4a)) (q (w 0x28d4574c5f712b5 0x2f5c45082dd16ef 0x10ec28f896b0ca6 0x125c5738843073e) (w 0x65445e88d7021e 0x22f457388430ad2 0x1f4c087849711ae 0x8a41da8db28a3f)))) (q (q (q (w 0xc8454d81051226 0x7a45e68a89063e 0x15442b48843029a 0xc4424b810f0a3e) (w 0x43e45e888111ae 0x1ffc09c839b2059 0x162a24bc10f032a 0xcec302451f846a)) (q (w 0x37ac7ea81b88677 0x7a40888387004e 0x2a0c11a895a804f 0x22f47bb88a10736) (w 0x156c08784971102 0x19c4807458b832a 0x5ac21d858b12a2 0x222c5c10f092e))) (q (q (w 0x7340c980af1bc6 0x9c0df81b91d4a 0x9e0f48111070e 0x26b40e6c99912b5) (w 0x18161cd83c70e1a 0x2f564b587d385ba 0x162c4408f771142 0x65408788bd092e)) (q (w 0xcbc68385b88b17 0x256c20e8bd7846a 0x25ac24b8fcb1142 0x654087839b117a) (w 0x27ba24bc58b124e 0xb74087839b13e6 0x110a4f9c497032a 0x1cc2036c44100da))))) (q (q (q (q (w 0x146476d806d1e4a 0x338c16e813b027e 0xb745af89f30aca 0x125c1cd891112c6) (w 0x162c493810f032a 0x1a7435c410f9006 0x125e0fe8fb08277 0x2b7a2c5c23514c1)) (q (w 0x392c137480380de 0xf0c16682d313e7 0x33141274adf878e 0x4dc1a4868b045e) (w 0x198a127c12702da 0x1342127c24f0c56 0x19a455d858f0c02 0x14ec2a086c30ebe))) (q (q (w 0x147452887571306 0x10ec4ad824f0ab6 0xe4437280f501fa 0xe6c46b8311072a) (w 0x3dec38a87b315be 0x22f4329855b01f6 0x654801896b0bc2 0x93e4b18911021e)) (q (w 0x163477084b71699 0x1b0c3af81750b1e 0x1d473d87571306 0xc9c10d824f124e) (w 0x3ea407e88bd070e 0x258c08780f10ffe 0x93e2ad88a11222 0xe7c1d18cc50789)))) (q (q (q (w 0x26b402281410d16 0x1d7c57f8a510e2e 0x37242a2835b0ed6 0x207c19080ff01ee) (w 0x3c419489650622 0x156c4888963021e 0x351a0a0c16b032a 0x8400d895b046a)) (q (w 0x5ac08781a10202 0x156c1cd89b3027e 0x860ca814111ae 0x1c5c1ae8cc5078d) (w 0x1514345876b1552 0x3fe2ad80ff1b92 0x207a080c69912b5 0x244407180ff0042))) (q (q (w 0x26cc087813f12c6 0x5042ad88d70736 0x254412788bd032a 0x2c847f040219142) (w 0x3b6c03640ff899a 0x50611a8bb680db 0x28d2127c39b1501 0x3efc1dc43c58bfe)) (q (w 0x165c2738f988773 0x166234cc1e90b3a 0x22f2540c1e31f32 0x43c0788fa91702) (w 0x1d5e686875695bf 0x1a6656f86990041 0x2c454084dd0f59 0x19940df822b0bda)))))) (q (q (q (q (q (w 0xe1c62a8271190e 0x3bca540c8811d66 0x256c5e68aff8aa2 0xc440a683211512) (w 0x14640364b819102 0x3da4198866d0aca 0x262c4c189ad14f2 0xe6c1e3870d0e22)) (q (w 0x3dc036cb8111ae 0x22f45af8a81103e 0x65434c896b05ba 0x43c07881e91ac2) (w 0x24444b180210b0a 0x1a6656f816b1142 0x2b543f689731bb1 0x2a0644083111d0a))) (q (q (w 0x2a0446b82351795 0x8408780f112b6 0x1a644218adf1142 0x26e44ad4a81917a) (w 0x235c188832106b6 0x2a044b582dd136a 0x228408780f1032a 0x65645e86991086)) (q (w 0x2ef481b8e010161 0x22047d383b5048e 0x1eb2058c1e3070e 0x1f5c2fc8dad0576) (w 0x235c1cd81391006 0x244c13d8e750162 0x6fc0c9818f0322 0xb7444081e30372)))) (q (q (q (w 0x1d3c28e40b1870e 0x4cc2b4839f078e 0x76457f895a8d33 0x1d3e4408fa7076a) (w 0x262c3a7848511ad 0x9ec12b80c50dbe 0x63c0c880751226 0x78c05881b9124e)) (q (w 0x8a411586991086 0x3ea41c383270436 0x220408780f10ffe 0x228433a88ef05ba) (w 0x840ca867112d6 0x275c36f40b1917a 0x12164d98ea9163a 0x3b6c00d8b2f1639))) (q (q (w 0x5040718ea90a32 0x12142b2895b066e 0x210c013892716be 0x259446b89b50736) (w 0x24444b1810f0342 0x228433a88ef05ba 0x840ca867112d6 0x235a013c0b1117a)) (q (w 0x23bc16e8ae70c0a 0x2d7c03641419142 0x3c40f48141124e 0x23bc16e891112c6) (w 0x19c44b588a10cea 0x2c445e8021032a 0x43c013881f01ee 0x15a41cf8b76804f))))) (q (q (q (q (w 0x23bc16e80271086 0x19c44b588a10cea 0x1b2a010c021032a 0x39da013c2d905a2) (w 0xdf4010406d9512 0x2c62b785968043 0x8207bc4d51ba1 0x66429c40218c86)) (q (w 0x2a2461d827a821f 0x30bc24984d08283 0x1bc20cacebf0b1e 0x268a19bc279078a) (w 0x13fc58d43c5825a 0x15be39185f0890b 0x17c62b781370a39 0x163a302c4fd0f59))) (q (q (w 0x42c59346999f56 0x1b0c3b58a268e9f 0x25d40b849a382ee 0xce01985149367) (w 0x275e1f082ef1449 0x19844d5c55b1355 0x289e63b8176944b 0x15747694a8180ea)) (q (w 0x2b9e21f8a6e95bf 0xe041ba82f107c1 0x2bfe06081d886eb 0x10342d74b1b8aea) (w 0x21844eb4b278bda 0xf92597c67519fe 0x9ea5afc3df1886 0x3f1435f4b778572)))) (q (q (q (w 0x2ede16c82789703 0x2ef61ae83610de1 0x2ede1e18bb70791 0x48a5e5c07b193d) (w 0x145431a84ff1be2 0x30ee20386751b4e 0x3682621c10b0f25 0x34140b84c558ab6)) (q (w 0x3c00983ec99c7 0x33fe209840d08da 0x25fa1f5c3eb0a35 0x1df2682c063083e) (w 0x368c75a8c07073a 0xffa3bec55b096e 0x131c6ba4d078e36 0x4dc8094d0d8c96))) (q (q (w 0x341609b8d049a6f 0x1e526a3c1391cf1 0x131c5294d039a06 0xd7419b4a538ab6) (w 0xcde5db82dd06c2 0x394a6b0c3951989 0x13f467f4d7586b6 0x266e4cd84429b43)) (q (w 0x2aaa4e6c1391399 0x14726aac64b1aaa 0x176c7864dad8aca 0x39c426086190c2e) (w 0x30bc63d45db8e6e 0x2aca63dcebf0b1e 0x15245094ab38046 0xb7417087bc9b67))))))) (q (q (q (q (q (q (w 0x53459c88389b93 0x38642b4882c9ba3 0x2e406b4de38aa2 0x392e1cf8e529bd7) (w 0x352738c08b1f6d 0xe9c73e4e7b8176 0xfc41f6850c9cfb 0x24009846d1d4b)) (q (w 0x21d44cf84e7001e 0x3f92754c6710b3a 0x37845ee4eb386fe 0x37862f084070b7a) (w 0x5c275bc4fd0a19 0xc0c1ee4ed38276 0x3c3678f875e9db7 0x18dc792c21f063d))) (q (q (w 0xc0c76d865f138a 0x262c402465f86f6 0x1f5c0388926900b 0x1e9602787a49ed3) (w 0x3dee0f38119173d 0x3c1f881230a25 0x33fc23680130012 0x3de47ff4fab8bda)) (q (w 0x2e065c081769f63 0x33fa56bcad70889 0x3e8e4ce8fa30c9a 0x14327dbc1ff1d51) (w 0x12bc3124fbf8c6a 0x16bc79885129f87 0x2dcc68b8fb29e63 0xdec5064fb386de)))) (q (q (q (w 0x189426f87ce9f8b 0x17a27e4c2cb05b6 0x353c13d45e996e6 0x18cc32782211ee2) (w 0xc7a110c5bf0bc2 0x353e109821706f6 0x3f361da8f150e79 0x30c25987a5086d)) (q (w 0x3e8a21bc46508b6 0x8d434b42218442 0x8d420e86968f4b 0x39ee03c8e7a9fab) (w 0x13dc08382fb08d2 0x143c61e836f16e6 0x37c475d8da71b7a 0x193427e8eb70cc2))) (q (q (w 0x1674241887d1a4a 0x37e445d4fe183fe 0x18d47984fed8c9a 0x19741bf837b0c66) (w 0x349467f85ed0cca 0x7fc43a4fed9fda 0x402e1bd88baa007 0x145c11a8b9b0d2d)) (q (w 0x2e6c7d888d49737 0x18d431b8da712b2 0x199433085ef0c56 0x227c43e87fd2016) (w 0x18dc18f4b9ba006 0x3ec61bd8a1f044a 0x48a805c4d50b25 0x402c302500f81ce))))) (q (q (q (q (w 0x13842c946059b4e 0xbbc73d83eca027 0x36f45b98c3d020e 0x198475d8df10a1e) (w 0x1eb432684fd1d6e 0x400c2ce848309ee 0x6f2083c88103fe 0x182431241bd9962)) (q (w 0x37c62a889709963 0x1f1667f8fab0f89 0x3c73dc46d07e1 0x1d3c1e086351f7a) (w 0x1d3e67f87c50a1a 0x5ca3e2c1ff122d 0x38c40a0491781e2 0x3bb62b48eec9f57))) (q (q (w 0x3562063c0c70965 0x3b2a801c27105e6 0x15242c84ecb977a 0xf1a815c4bf2037) (w 0x3b2c1cb903b859a 0x40f607c8ee09d97 0x35f2753c3951d4d 0x3b7c287817f09fe)) (q (w 0x40f681e820e9afb 0x279455d81951c19 0x1e543cf86c31306 0x65609c855b0f42) (w 0xabc24d833b084d 0x19bc1978a6f0b66 0x156c73c839b027e 0x284c1b082d6827f)))) (q (q (q (w 0x4fa157cc9309a2 0x4fe4c58983135a 0x163c75f8c2f055d 0x1e843cf871713ca) (w 0xabe2ad89ad191a 0x221a16bc39d2075 0xcee4458a0d06f6 0x189445688c51fcd)) (q (w 0x3cc468b85bd07ea 0xdec1bf884d1fca 0x18d43198a0d0bc2 0x1f0a24dc99d0c9e) (w 0x187c17985bd18de 0x3eac2c784b50c4a 0x17d424d8855114e 0x26b42ad85e10cd2))) (q (q (w 0x1e7c4f28ab10f2a 0xa646ac449b8c96 0x3ecc781461f81b6 0x372462c37b109a) (w 0xc742894c6f8596 0x283c3124e0d97f2 0x32d43cf82cb13ca 0x26b433485f50c96)) (q (w 0xd6c2f0864b0f2a 0x126e24d855b141a 0x283e24d8fc51165 0xf227d9c2f304f5) (w 0x192c3d087171f92 0x2a247068cff0c0e 0x267431a864d1166 0x239444b886d0bc2)))))) (q (q (q (q (q (w 0x28341ad849b141e 0x283e0fd89d68937 0x3f1646a8e971081 0x3f263fe8ab70f6d) (w 0x24c3a5c74b089d 0x183c75a86f49fcb 0x207281dc3c9176e 0x1bd281fc8bb189a)) (q (w 0xcde75f8337185e 0x15bc13786db1835 0x306e537851d008a 0x2e9240dc81b1ed5) (w 0x8b45fc4ba5898e 0x7ac30f8d510bda 0x3a4c3f2422d817e 0x39f445283af10de))) (q (q (w 0x8b4414486f85de 0x12d43df82ef10de 0x260c4f2858f156e 0x22b43ca879f080e) (w 0x21346868b730c96 0xdfc1c0855b1176 0x3f92116c49b06f6 0x26b4800486f880e)) (q (w 0x23b42ad864b0f2a 0x8b624d822d17f3 0x2222773cee70611 0x156c73e8adf2032) (w 0x1e7c3b387bc9ed7 0x3dac413864b16fa 0x101c4438ee70fc6 0x212444f8d0d1122)))) (q (q (q (w 0x369c75047678ab6 0x19b41c88a0f0faa 0x27942c786610c6a 0x21f43ca879f135a) (w 0x2c040ba4b7d8c96 0x1e8407886c318ea 0x249432580751502 0x31a4078820e9603)) (q (w 0x3afc6178c751926 0x26b44f288d50b1e 0x1e543cf81950d86 0x257c486855b0f42) (w 0x2074580843b0c96 0x2df43fe88bb189a 0x126c11687670ab6 0x218450787c8832b))) (q (q (w 0x1d9e33086351b4e 0x7ac0788adf1075 0x1fdc48f89d717ba 0x198431a87d110e2) (w 0x2d2433683910ece 0x1e7c4d689e5156e 0x654686864b0f2a 0x19820cac22d0ab6)) (q (w 0x17c7fc422d9f7e 0x275e68c884c8ecf 0x65624d819517f1 0x3afc6178c930de9) (w 0x1e543cf89ad13ca 0x394c32582d304f2 0x2074507c55b196a 0x24341ad88bb189a))))) (q (q (q (q (w 0x65424d889f12be 0x224425a886e95bf 0x32d2437cd0d0b1e 0x2df64438b0185ba) (w 0x163c61782d91c91 0x26b44f283c9191a 0x1e843ca879f0e2e 0x2a2440382a10c96)) (q (w 0x226c2ad8b7d189a 0x654580888d1092 0x26aa56fcadf06b6 0x27bc46a8e79024e) (w 0x126c56f855b0cc2 0x192c3ca89ad1306 0x17c45de49ab832a 0x3e846268b49100e))) (q (q (w 0x183444387e32076 0x3afc2c7886f0976 0x1c5c44d888d1a1a 0x1e544d689830f42) (w 0x2adc3de879d0f12 0x156c325879f13ca 0xcdc5b58c1a8be3 0x163c1cd84bb0c1a)) (q (w 0x2c0416b8d0d146e 0x1b8438b82dd0ca6 0x1e243cf89e50f42 0x32344c18e230f3a) (w 0x192c3ca89ad1916 0x6544d585f10ab6 0x6541bd88b2832b 0x17c61ad8cb4866f)))) (q (q (q (w 0x253c19b88e505ba 0xcde0ca88970936 0x18360f58acf02e9 0x192c4a48f590f39) (w 0x20e2437c6650baa 0x4647bd8f7d136a 0x25224d5c86d0ca6 0x26ac3fa81390a3e)) (q (w 0x3de46ae817093df 0x86c11480f104a2 0x27bc4668efb1efa 0x1b84361886d0ca6) (w 0x26ac3fa864b0f42 0xcc24f7c8e51166 0x20e430683e10722 0x1b0c34d81391d2e))) (q (q (w 0x192c3ca89830f42 0x3fba306c9ab0fea 0x18344668efb0452 0x194c45989ef0596) (w 0x126c4a7889710da 0x18360ca88e5066e 0x3c5a4bec11912f9 0xcdc43749ab8232)) (q (w 0x126c4a7860d05ba 0x3d0a0cac195112e 0xcde1e483c305b2 0x126e65a870b078d) (w 0x18365738c111b45 0xabc1ce82a5078d 0x3afc2c78c930c1a 0x145c3058b15185e)))))))) (q (q (q (q (q (q (q (w 0x1b0c38b889b111a 0x1e544d689830f42 0x6a2385c79f13ca 0x1b0c07c81770032) (w 0x130c80d40198d9a 0x153e377854e8353 0x116473c903d09a1 0x3afc2c78c930c1a)) (q (w 0x239a366c55b185e 0xa5c42746ef92e2 0x5f2437c2fb0cc6 0x1b343fe49ef80f2) (w 0x1a46084acf92be 0x2b9e4d68c9295bf 0x2df63cf89e50f2a 0x400a4b4c96912bd))) (q (q (w 0x30bc6324bf9817e 0x1c5c4d689e505ae 0x1e543cf8b7d06c2 0x156c3258a0f0f42) (w 0x324c2499032941f 0x1fea249c55b0b1e 0x124c3af8983135a 0xb4c55f44938ab6)) (q (w 0x2a043be8971163a 0x26b43d086e10926 0x4b43cf89e50b1e 0x1e544c1855b0a3a) (w 0xb4c1e4477d8c96 0x3cf444c47fb86c2 0x145c58a864b0f2a 0x6544458673113e)))) (q (q (q (w 0x19cc4534c118b0a 0x3c7a60dc585032a 0x237c4738c8d8ab6 0x19cc3ca8c1b1bd2) (w 0x306e3258585032a 0x188c228821b0ecd 0x237c20385bd1d1e 0x146c2fa84170dde)) (q (w 0x1fa436687591d6a 0x16342c784b51836 0x320c474855b16fa 0x194c30586730bc2) (w 0x30442c281950042 0x260c3d086e10d86 0x1e7c4f28795135a 0x21bc7e246cd8c96))) (q (q (w 0x397431b8313064e 0x22ec508837b0612 0x260c01084c90faa 0x21f4476864b0f2a) (w 0x1d04040874a8ddf 0x24942038edf19e6 0x12d43ca89830dde 0x192c3cf89e50b1e)) (q (w 0x14740228a8e8ddf 0x12ec6458f410a36 0x14fc377874b9a1a 0x26b44c1858d0b1e) (w 0x192c3cf89e50f2a 0x14fc3a546ef8ab6 0xfac2c6858f159e 0x26b44c187a10d86))))) (q (q (q (q (w 0x192c3cf89e50f2a 0x2562377c55b0dde 0x163c263874b92e2 0x260c366879f13ca) (w 0x35f23b3c64b0f2a 0x22ea3eac11303e6 0x1ff409c8c7f19ca 0x207443e89250faa)) (q (w 0x22b23eac1270ca6 0x2062437c8111d3a 0x21bc20385150226 0x8fc0348254951f) (w 0x2a3c3fb81391dc2 0x15bc21386db0e4e 0x1d9c3ea8b490c1e 0x146c28e82b3008a))) (q (q (w 0x19f43ac8c071d6a 0x16342c78c8b16fa 0x1b84010865307d6 0x1e544d689830f42) (w 0x1bbc325879f13ca 0x16140ca8c110d9a 0x156c75f423f8ab6 0x192c3cf89e5047e)) (q (w 0x86c2e285b0847f 0x186412b83f50baa 0x10ec16f8073176a 0x109e33f871a8567) (w 0x15be4458673113d 0x2262307c6390b5d 0x1e544c1861992e2 0x26b411f8c8b141e)))) (q (q (q (w 0x40ac0b587eb0f2a 0x156c325879f13ca 0x154c29f858c8d9b 0x279475f8a0e8db7) (w 0x156c490864b0f3e 0x5ac3f586cd1122 0x13343a046cd847e 0x113c04980810f46)) (q (w 0x37b428d85bd082e 0x12d476f8da71bd2 0x27943ca89830b1e 0x156c67984070f3e) (w 0x1b3632586cd0ddf 0x2afc16989231969 0x146c4b8843f1132 0x260c3d086e1096e))) (q (q (w 0x163c11f8795135a 0x1d9e325879f13ca 0x4fc46389651159 0x192c3ca87671022) (w 0x3f8c2ad823f0d9a 0x8fc1de8585032a 0x368a09fc64b0dde 0x257c3fe84b715be)) (q (w 0x1e843618925113e 0x1b363ca898307d6 0x322c507870b0fc5 0x1b6c4d686cd0ddf) (w 0x1e7c4f28ebf0b1e 0x192c3ca898307d6 0x31a47708aba8d9b 0x2b7c23f895f08b2)))))) (q (q (q (q (q (w 0x1e84361889f0ffa 0xfac75f858f0db6 0x1e7c4f287951306 0x1b34377843b0c96) (w 0x26b44c18ebf07d6 0x1e7c4f2813f0f2a 0x3f8c2ad823f0c96 0x8fc1de8585032a)) (q (w 0x186630c889088ff 0x18b431d82590691 0x16f42d4862308a2 0x49c20b8619080e) (w 0x147428d83910bea 0x1d644448c071d6a 0x227c2f084931a8e 0x84329889b0fc6))) (q (q (w 0x12d44c183eb135a 0x1fbc4b887f684b3 0x3afc3be46199306 0x322c3cf89e507d6) (w 0x192c3ca8983135a 0x1ac431a86628d9b 0x1b3440888ad070e 0x192c3ca85e10c32)) (q (w 0xc740bb87e48c33 0x3af402f866301e2 0x3a3c2d484510c66 0x105c30c84070b7a) (w 0x1e8436185e10a36 0x163c25a87951306 0x19f4325879f13ca 0xef42c2819504b2)))) (q (q (q (w 0x1e5475f847f027e 0x27942c7823f0b1a 0x6547f1864b0f3e 0x156c11f83bd0b0a) (w 0x14fc2a48c80827f 0x163429f8c08847f 0x17dc75a42598b1e 0x11fe1d4866e863b)) (q (w 0xcdc5de83971f81 0x391a28dc6f5072f 0x25c445a46198ce6 0x3f2c32587951306) (w 0x34343a546cd827e 0x1b3432587951306 0x1bbe78f87948d9b 0x22b2385c5c108ad))) (q (q (w 0x1b3609f86cd1d3e 0x1c2e20380970e15 0x27942c784b50d9a 0x1b3609f864b0f3e) (w 0x186431084a71f45 0x16fc253c6730606 0x284473046198bc2 0x231a3a5c8d51176)) (q (w 0x172c48347679cc2 0x2ef419b477d8b92 0x110400e83fe8fab 0x18e41fe4907888a) (w 0x248e0d4851a87fb 0x153a366c55b0d99 0x27942c8861308fa 0x25c63ce87890f3e))))) (q (q (q (q (w 0x2a82507c6730cbd 0x283c7e481eb0602 0x1f744f287e506f6 0x192c73e87950f3e) (w 0x156c3f087e9027e 0x1a343254a8f8d9a 0x2a3e547868d8272 0x192c3ca89ad1c49)) (q (w 0x3a543f24a8f951e 0x2a3c3f3813f0fd2 0x101c2284aa18d9a 0x170451f44518b82) (w 0x17c4c287ee957f 0x3d9c51f83f5080e 0x4fc3f282250b7e 0x1b343fb86cd0ffa))) (q (q (w 0x28fe04a8abe930b 0x17dc3f78ff30f6e 0x1f944c287f71de6 0x156c55086cd027e) (w 0x186630c813e8f6f 0x25453a841708a1 0x163c55b84b50f7e 0xf644568f3d0ebe)) (q (w 0x4fc45386191176 0xa9424d4451916a 0x1c5c36d82af0dea 0x260c1f589ad0f42) (w 0x1e7c4f28ebf0f2a 0x40c2157c4930c96 0x213432989bb152a 0x1d6475a85f51176)))) (q (q (q (w 0x22ec2e182af1012 0x22942c6858f096a 0x194c01089ad0926 0x3c7c4568ea31052) (w 0xfac3cf89e51d7e 0x3cfc32587951306 0x26b4547813f1916 0x1edc228864b0f2a)) (q (w 0x10da1f5c55b116a 0xb1c2f38f45060a 0x38c4332864d0d0e 0xc0c4288a1f0bd2) (w 0x297425a837b1db6 0x313405089cd040a 0x31fc1bd8a0f1402 0x194c42888c111aa))) (q (q (w 0x1b3409f85850a2e 0x2861f587b7151e 0x3dc412082251ea9 0x194c7e383731512) (w 0x81609f83eb1ee6 0x4fc1028e9511d9 0x3e22050c3eb0142 0x214455b87c1012a)) (q (w 0x8161ec88c71182 0x814163cf3d0ebd 0x2841f58a8f027e 0x4fc74a83ea840b) (w 0x237c51f87c2860b 0x163c26384cd060a 0xfac102813f0142 0x28e2050c0a1058e))))))) (q (q (q (q (q (q (w 0x231c405811f070e 0x322c5478f1f055e 0x2843258795135a 0xcfa102c13f07d6) (w 0x394c1c88a33205e 0xc167b982c786b6 0x49c1828b490409 0x192c3ca89ad170e)) (q (w 0x2861f5813f0142 0x3c52102c5c114d9 0x156c0504305876a 0x28454788ce8143) (w 0x1b6c30682ae886f 0x260c3d086c30926 0x279475f858f0f2a 0x239a157c64b0f3e))) (q (q (w 0x4fc1f580a11d2a 0x322c157881888a3 0xabe3258795135a 0x2e1c09382c71449) (w 0x26b4157860b0cfa 0x11441de864b0f2a 0x3a7405087b70b0a 0x156c09f83eb086e)) (q (w 0x3a3a050c0a11206 0x20143ca413f880e 0x3c1fe8400855f 0x3adc22984a30872) (w 0xb1e20380970e16 0x143a1f5c5e1094d 0x3b8a1fec4ff021a 0x65444b88cd1e66)))) (q (q (q (w 0x3aa2200c0a11292 0x1f9420080a11476 0x20cc7ea883a886f 0x3cc47ce8cfe88a3) (w 0x1144453837f03de 0x260c74b84370676 0x18cc332864b0f2a 0x35a431a8da70c9a)) (q (w 0x229420086710bc2 0x237c7ea87e8886f 0x272444588c111ce 0x19c4332843706f6) (w 0x17846b486351b4e 0x395c33244378802 0x2b32228c5e10ce2 0x1144452449387ea))) (q (q (w 0x2b32228c4370802 0x231c3f3849b883a 0x2ac472a8889119e 0x38341fa864b0f3e) (w 0x369c21b84511392 0x19946b4835b0c6a 0x10062f084010ce2 0x188a21bc0a11165)) (q (w 0xb0c1fa85a51fce 0x2a2419f8513056e 0xc842f0862f076a 0x393c6e8897d15aa) (w 0x26b4188886d0232 0x192c3cf8ab10f2a 0x114605081951dc6 0x1454253c0f11501))))) (q (q (q (q (w 0x1fd403a844307ea 0x39fc558883908a2 0x192c20e87950f3e 0x6547718897123a) (w 0x3582228c4370142 0x5dc72983c91762 0x192c3d086c30e2e 0x205c08f8de08c1b)) (q (w 0x252c47f860d0c33 0x65477187f5112e 0x4b40b846cd8142 0xe546628bb10d16) (w 0x1b0c38b8e530792 0x1864385c64b0f42 0x252c47f86cd00d2 0x65477187f5112e))) (q (q (w 0x16f478046198142 0x18641ad85e1080e 0x2d4410d813e8c33 0x4fe32587a10dc2) (w 0x1862366c68b1779 0x28444b87f5027e 0x252421b84511bd2 0x35aa09fc4010142)) (q (w 0x3b54315864f02f2 0x38dc6ec8ecd1352 0x136c46241798bc2 0xdfc798840d19fe) (w 0x18cc71b85e10ce2 0xdfe6ec864d0c6a 0x26a2228c13f114e 0x46472785150b4e)))) (q (q (q (w 0x124a30cc3110ce2 0x237c3f48e0d083a 0x376419d837b0c6a 0x1e7c55885e11c6e) (w 0x100422886190c96 0x239a19dc13f0ce2 0xdfe09f833b06fe 0xbc41bf837b1995)) (q (w 0xcec43888e70bd2 0xcee09f86710802 0x3aa40f481f502f1 0x2a120bcc3bd0ce2) (w 0xb6c3e4437f83da 0x20cc7ce81ed0792 0xd6c1fa8cff0936 0x11466ec864d1c6e))) (q (q (w 0x2062249d0211e61 0x3b947ce860d03c6 0x255448f883b00ea 0xfd467f84511206) (w 0x2ce444387e50926 0xd6c31986350c9a 0x2ac42f08e371bb2 0x1e543cf8717135a)) (q (w 0x10040bc864b0f42 0x18920bcc33b027e 0xed481b8607056e 0x21244138d931f56) (w 0xdfc22144939c62 0x1fdc3ee841d1f3a 0x3b94306437f8fde 0x255448f881900ea)))))) (q (q (q (q (q (w 0x124c1bf84511206 0xfd42098cff09b6 0x18d43268e0d1672 0x178471b8dd906b6) (w 0x1e7c38b89ad1562 0x186432587a10f2a 0x100419d8179189a 0x222a0bcc13f0ce2)) (q (w 0x16f4734433ba00a 0x5e427685e1080e 0x4fe28b813f0ce2 0x1fd20bcc5d11dd5) (w 0x3df44d580f11502 0x17dc21b837b02f2 0x107444b865311ca 0x253c5ff80a1123a))) (q (q (w 0x4fc0508949032a 0xdfe2fb8db882f3 0x192c3ca8401948a 0x7fc6f88596886f) (w 0x11441bf87fc88a3 0x192c3ca8983148a 0x2e6c7f64451915a 0x175475986648927)) (q (w 0x15442cc84b50c26 0x3a4c41981ef1e7e 0x1e2424985f7086e 0x192c3ca879d1306) (w 0x371c6f1445188a2 0x237a2f4cef30aa2 0x1144306c8ed086e 0x5e409f85c5116a)))) (q (q (q (w 0x19d430688e688a3 0x5e409f84510c1b 0x186609c851e88a3 0xcec413839103ad) (w 0x2d04064866b0aa2 0x36640a085f71de6 0x21244488f5d0fc6 0xe4410083e08193)) (q (w 0x2dac33582cb17b6 0x80459743e18bee 0x2dac3358be10722 0x3241f084a70bee) (w 0x17bc249810d033a 0x193c6268bef0bda 0xdec33285d50c9a 0x1e243ca89ad1306))) (q (q (w 0x18d44e4864b0f3a 0x4fc0bc84511bf2 0x49c7bc89788193 0x3c47cd8173119e) (w 0x1fdc03a8bef0bde 0x32444c8871123e 0x272432587a10d86 0x37e4332862b0c6a)) (q (w 0x326228817906f6 0x154441681ed0b31 0x132c3e18ef31682 0x17a43f48c91096a) (w 0x1e543cf89831562 0x23b446f841d0c96 0x4fc064888b11ce 0x5e409f860d02f2))))) (q (q (q (q (w 0x29141bf889e8193 0xf86770872086ff 0x114656f817507fe 0x1ff445d81191f49) (w 0x14522ccc8d51082 0x22ec228881d023e 0x126c64883f508e2 0x1074010859900ea)) (q (w 0x1e7c55887a10d86 0xdfc7938e7f1be6 0xf222ccc64b0f2a 0x11d42f4c7790512) (w 0x17dc5b58eb51bca 0x37cc2cc82dd093a 0x1c5c4d6878906fe 0x192c3d087950f3a))) (q (q (w 0x12542f4437f8ca6 0x3ad45b58de508ea 0x1c5c4c189ad0f12 0x192c3d087950f3a) (w 0x249424ec5f705ba 0x194c1bf889111e6 0xdfe0648179027e 0xaec0dc4599916a)) (q (w 0x374059830b070e 0x1e40fe84dd01ae 0x2e9c48487d1017a 0x1034209885f19fe) (w 0x145431c84fd07ea 0x1fdc2cc81191392 0x226406483bd0b8a 0x1e7c558895910e2)))) (q (q (q (w 0x5e41bf891f0c96 0x2e0c77c4179827e 0x2ec45de42bb9e5e 0xf2416b8ee50617) (w 0x331c40c84511502 0x86c15d84c1116a 0x1e240bc807504ae 0x1c5c36186e11562)) (q (w 0x192c3d0879f0f3a 0x25544ac891f05ba 0x3241bf88991206 0x32609f80210b8a) (w 0x5e60648de9110d 0x3a4c2a8833b0b2d 0x26b44c1889f1692 0x222c33a864b0f2a))) (q (q (w 0xaee3f180a1112e 0x3da19dcb6f110d 0x2dac7ae8dc903da 0x209c19d85d50bda) (w 0x365c75b80f11fea 0x1e2415d84071b4e 0x192c3d0879d0d86 0x225c44f81790fc6)) (q (w 0x3de09f80c90142 0x1fd40508de91165 0x95a0bcc0a10192 0x1bac1438745099e) (w 0x185c23a84950ef2 0x260c3d086e116d6 0x17dc75a879d0f12 0xa1e3258795135a))))))))) (q (q (q (q (q (q (q (q (w 0x22cc46986191199 0xb2c16f87cf03d6 0x23947498839050e 0x252c47f843b0ca6) (w 0x192c3ca89830142 0x2844a7819517fe 0x3dc09f80c902f2 0x3cfc70f861682f3)) (q (w 0x6562fb879d0f12 0xaee22b804f0899 0x1ff433a8b9b1fc1 0x654325433b91da) (w 0x12d43ef8592832b 0x1e744d687890c26 0xdfe2fb864b0f2a 0x369c31a865d0baa))) (q (q (w 0x37a4453433b8676 0xcee19d86750fd2 0x17541bf849311d9 0xdfe6d386350cba) (w 0x7b42ca85511e79 0x20b416f87c309de 0x23a44768e93050e 0x260c1bf867511b6)) (q (w 0x194c19d864b0f2a 0x1ff219dc43b0142 0x198a1bfcd971422 0x3c2f68b27200e) (w 0x20473a844f085a 0x3adc76f8de90f26 0x13fc31c8635080e 0x12741bf44519b4e)))) (q (q (q (w 0xcec01086530fd6 0x91c0ae834886ff 0xf044418741076e 0x1b3438543c190fa) (w 0x5c456f82d7025a 0x3c9c46a83c1103a 0x1b1c38b890d1082 0x25a43d086c31fea)) (q (w 0xf06325879d0f12 0x31a143ce27050d 0x31e2fa842d0aea 0x25a41e082dd050d) (w 0x1e543ce8a450f12 0x3c419d837f0c96 0x18bc31a863d09fe 0x3dc0bc8da71b2e))) (q (q (w 0x10ec09f80a10ca6 0x37e445a40f78192 0x3dc4a48da70c6a 0x31a0bcc0c90142) (w 0xfc430a8f4d1cea 0x2dbc09085d50bda 0x1e247fa883b116a 0x192c3d0879d0d86)) (q (w 0x239c16e84510fee 0x3adc27f80f102f2 0x25642038da71b2e 0x3dc4a4889910e2) (w 0x31e050813f0192 0x1e2a064cd4f1099 0xcd46fb40f78242 0x1e8434d81390736))))) (q (q (q (q (w 0x1b209fc795135a 0x3e3c3c88a33021a 0x5e643688f51e2a 0x21b40bc83b71f29) (w 0x4dc211852082f3 0x5c45d887d4850f 0x87c1828740866b 0xd6c6368ac3021a)) (q (w 0x22ec42088f51ca6 0x376219dc87d11aa 0x8863058ff70442 0x16ea163c5c1058d) (w 0x882195cdab0656 0x3e0c7e2437f9dc6 0xcaa1e0c87d11da 0x3e0c419432b948a))) (q (q (w 0xcaa228c8df10c2 0x114420e83c10bee 0x31c1bf8517058e 0x260c1d383290142) (w 0x886338822086ff 0x3f2c48e8437129d 0x31c3fa88b3058e 0x37ea1e0c5170142)) (q (w 0x23b21bfc3c106fe 0x114643e88bb1ec2 0x17dc1bf8ef10cd5 0x31c1e0822108a2) (w 0x21847b088de86ff 0x28844534493915a 0x378c70c81e91dde 0x124c779837f0aa2)))) (q (q (q (w 0xf04110824d08a2 0xdfe28b80c7058e 0x26645088f631f89 0xe6c1948e6b024e) (w 0x89442b89c888a3 0x1142249c8ad140a 0x192c3ca8983135a 0x114421b874a88a3)) (q (w 0x84163837f0926 0x31c1e082210a2e 0xdfe33a8fb0858f 0x11466d386390409) (w 0x11443f784370ff9 0x88416387e5044a 0x3e1a163c0c70782 0x1b0c34b8ddf045e))) (q (q (w 0x192c48e87a1083a 0x37745d180f1040a 0x214c1bd8efb13fa 0x194c47288b3044a) (w 0x2332102c0a110da 0x3a8c09f883902f2 0x284102864b1166 0x30ec113845082f3)) (q (w 0x3bcc2308be6840b 0x3241bf88bb114a 0xe147e6882c8783 0x23d47b98569021a) (w 0x229c4608ef31cc2 0x2e141e0885511da 0xf060bc8221083a 0x229c46f822508a1)))))) (q (q (q (q (q (w 0xdfc10288ac886f 0x5e40b583c1086e 0x22b2102c0c7058e 0x1d021e0cd970ece) (w 0x23d4730810d1e2a 0x235442088bb0722 0x3c40b8433b8676 0x16d428c8f3c886f)) (q (w 0x17dc20083c1086e 0x2914751813f0676 0x192c3d087950d86 0x81406381790442) (w 0x3a7c45a413f858e 0x5e609f80c70fee 0x43410f83050efd 0x3e5c544806d1586))) (q (q (w 0x49c09c88cf11ea 0xdfc45a406d90e2 0x31c050813f1292 0xe6c7c98334840b) (w 0x3c40318e61119e 0x2554481817102ea 0xb1c74e8818858f 0x8940368451123e)) (q (w 0x26b4751883b116a 0x1e843ca87170d86 0x256410288e70c96 0x252406381790442) (w 0x5d2036c0a1027e 0xb7c44e40a18266 0x2a245ec8140818f 0x2ec4581868a827f)))) (q (q (q (w 0x5e624486628283 0x28aa102c5a70649 0x23ba163c64b05ba 0x1a2437b43058ce6) (w 0x184211897e866b 0xe545094061826e 0xdfe1cd88888677 0x1df21e0c68f04b1)) (q (w 0x2f12211c95f098e 0x13ec29244378242 0x1186321893088a3 0x1182244c6491656) (w 0x58c0ad87331e1e 0x258c468893f0912 0x122667f84a088c3 0x15b44b186431262))) (q (q (w 0x118649f84610ae2 0xe4441e81610685 0x172c645866b0ac6 0x192c3ca89ad0c92) (w 0x252c188893f12c6 0x11864688461116e 0x254c49c87a91251 0x14ac2bc84348927)) (q (w 0xdac68b44958a52 0x12765fa8b7117c6 0x66a15fc2bf16b5 0x72407583550362) (w 0x244a267c66101d7 0x14667208449202a 0x117c232899f09ed 0x14641c545219b4e))))) (q (q (q (q (w 0x149c31686611d76 0x133c0cb81991596 0x7bc0f1864d1496 0x14821c5c5930b2e) (w 0x148649b851989fa 0xe2c2cccdd909ed 0x11942908021128a 0x7b42c9864d08be)) (q (w 0x11942cc438b8b2e 0x1982290c64d08be 0x13b449a82e10be2 0x1b447087cb0b32) (w 0x193422f84650042 0x165c0f685208bd3 0x405445745f18b26 0x2b2c293862d0892))) (q (q (w 0x39040cb81c908d2 0x17a4432892b1496 0x165c0f781ed0716 0xe2a0cbc5930be2) (w 0x7b428c81970c86 0x60a0cbc5970b26 0x112c3308355035e 0x193452584cf0a4e)) (q (w 0x7262cb8593032e 0x66c293800b0869 0x3ae330835501d6 0x19342cb8e3f1495) (w 0xe2e0758a4a8337 0x165c326846501d5 0x3ae0cd8a4b032e 0x66e3218021128a)))) (q (q (q (w 0x80c224ca1f1179 0x251452586610362 0x165c326819b09de 0x190c01081970b26) (w 0x840e489448337 0x25120d8c19b0c86 0x66c0fa81b10716 0x193423280210c86)) (q (w 0x16620cdc1970b2e 0x193422f846503fa 0x238a0d8c5930b2e 0x6ba0e4c8e100da) (w 0x143c458853906e6 0xe2e326806d09fa 0x1fc4225cea31255 0x1934330838b106a))) (q (q (w 0x6c429082010392 0x3ac2cb8593032e 0xd540d740eb8336 0x193427e850f0a72) (w 0x19340758661126e 0x3ae0cd81970b2e 0xf2444990250e25 0x287c45741af9eee)) (q (w 0x288c45741b18406 0x6bc45741b18362 0x17540d88a3d05c2 0x1934330865d06b6) (w 0x1f2c25a85970b0a 0x146449a8865032e 0x164c07584ed09de 0x346c22240eb8336))))))) (q (q (q (q (q (q (w 0x1e7c3618ab102ea 0x4bc34741978f42 0x18fa0cdc4590252 0xd220d7c2170432) (w 0x15b407541b180b6 0x22c2101c67501d7 0xd2603688af0042 0x19341018a1f1161)) (q (w 0x1c448c438b8cea 0x193422444cf8f96 0x287c1c583490cea 0x80e33a864d0406) (w 0xe2e03680210e75 0x1ffc49b8fb7020d 0x1b445e41078cea 0x3de41ef4449915e))) (q (q (w 0x112463e837b0452 0x1b444045198cea 0x169c116452190ca 0x19d463e837b0cca) (w 0x135425484088b33 0x116c33a86051876 0x1c420e897e8b4f 0x1d3c4ad85a7124e)) (q (w 0x1ffc10186750b32 0x8bc19e459980da 0x15a42cc433d8f5e 0x272c3ff87d70266) (w 0x8041de858500da 0x11222ccc5210a32 0x1b8c06345a79d2a 0x3ee40b789350d7e)))) (q (q (q (w 0xdec07880e70436 0x112463a883f18fa 0x4cc2d3889300de 0x16643f888350f96) (w 0x14640f7820103f2 0x2e22224c6750a42 0xc3434383410c56 0x8a47bc83dd12c2)) (q (w 0x31f4188837b0cea 0xc363298f7f121e 0x143a28cc42b0a49 0x148627d8f0f0246) (w 0x7e4667887508d9 0x219425085210702 0xe0633a801110d2 0x22ba290c5712015))) (q (q (w 0x140c3b94599861a 0x3c3c3a7857108a2 0x22c4228c64909f6 0xe042cc86750406) (w 0x16662248203061a 0xe042288e951161 0x112410186751d2a 0x56c51843818b32)) (q (w 0x11461888a5b107e 0x21943248b69115e 0x11242cc83811256 0x192422843818cea) (w 0x114632189128893 0x19d45b484491f15 0x2132224c3810a0a 0xef432984491f8e))))) (q (q (q (q (w 0x166625586248893 0x25122d3c6430ffd 0x17c601085e98c86 0x39ba224c4490702) (w 0x146214ac5ab052a 0xc3445e45198ae2 0x34b41f8430d8892 0x10ac28c8d350a06)) (q (w 0x11262b8864909aa 0x357a0d3c1a701a1 0x190c18646058ae2 0x1e6c434430d8702) (w 0x21a401088648703 0x33243248e908c1b 0xfc42868e630042 0x4c00483ed07de))) (q (q (w 0x38bc5b6887508da 0xc340ff82030cea 0x2f3c0aa85828c33 0x13dc5d68b730e8e) (w 0x19d42cb88750b3a 0x1f1430c81ff0406 0x1832101c30d121e 0x183618682030f36)) (q (w 0x41c101806d0701 0xc340b5860d0a0a 0x3c21a41078c32 0x190c46b42038946) (w 0xe0603986fc861b 0x4c23683ed0941 0x13a475c8e63001e 0x3aa424184f68c1b)))) (q (q (q (w 0x21d42b6860d115e 0x19d47c58ecf0b2e 0x275c5af448383fe 0x19d40ff848306f6) (w 0x14343218e628907 0xfc43d683ed09ef 0x24007801308da 0x18140758b6d0c33)) (q (w 0x120e33a81ff0906 0x13da31fc57302c9 0x118c3d6867501d6 0x13de33a80eb07da) (w 0x3a363c643115d 0x3ac27b86cd8a42 0x7bc0b244f78cea 0x3423686050a5a))) (q (q (w 0x13dc36683f08dfb 0x3ac24181070dfa 0x12c72144f78cea 0x303a366c42f09c2) (w 0x17b432e86fd8c56 0x1b3421786750e17 0x84c64487928d9b 0x7e409286cd08ba)) (q (w 0x19d427b8caf16da 0x3ac00980090906 0x17f433741f98cea 0x405c0bb44f78abe) (w 0x277c3b586c301fa 0x56c1f646cd8ec2 0xe6c704471382c6 0x72e0e58f108e43)))))) (q (q (q (q (q (w 0x27f419f82b91cb2 0x5543248345062e 0x72c0c247458f36 0xcfc15c89fd04be) (w 0x19241a283170f36 0xc5c5168e6502aa 0x55419f8649068a 0x72c3a28d7e8397)) (q (w 0x1d1633e86648397 0xdbe327836f1cbd 0x1d1e1158ba913e1 0xcba3a5c53d08b1) (w 0x18f4292474f8546 0xfc429247678c62 0x190439f477387de 0x1e6e321873a8efb))) (q (q (w 0x1ede46580211191 0x177a159c4cb0565 0xc822efc6cb0ef6 0x1dee1ad836513f2) (w 0xb6c0398d0f04ad 0x1f3e18b8d168f8b 0x29fa3eace7307c6 0x2f4c35c48058992)) (q (w 0x84036892c907b 0x354c7928f78907f 0x39da428cca30622 0x3d7c130485f953e) (w 0xd261a488b09107 0x1dfa44ec3031fbd 0x13ec0d748b18bee 0x23163218864835f)))) (q (q (q (w 0xe2c468c6411109 0x15aa46dc86911a7 0x85c727456b8eb6 0x35fc295475b8426) (w 0x13ec32481551cb6 0x353420d844091ff 0x1cec727884c9207 0x1c0088213042e)) (q (w 0x1f844408643001a 0x84c2f085ae921b 0x10842dd490f8432 0x16f453649558476) (w 0x352a10cc2190426 0x128c21a495f8aa2 0x26647918daa92d3 0x3b74350497d935a))) (q (q (w 0x216c6848278930b 0x184c16c847d10ee 0x343426386670d42 0x192c3ce87891aaa) (w 0x3400880071226 0x195c62c8a129353 0x21dc42d8f6d0a8e 0x1e743c485331ca6)) (q (w 0x1c5c1e382d105b2 0x5da16cc64b0f42 0x3c46c581711e56 0x2ef442683251586) (w 0x1c10b86f50e6e 0x21dc42d8213001a 0x25c232bc35b121a 0x195c2a485411162))))) (q (q (q (q (w 0xf1c16882d90abe 0x1e8429987170d86 0x394c3258d0d1aaa 0x216c00680070022) (w 0xb6644084c710ee 0x1c3232bca290efd 0x32dc412485b9dee 0x441cd839f0ed2)) (q (w 0x8540068007042e 0x26a416c48778722 0x22c6320891285b3 0x25c60068011000e) (w 0xb8a469c8d31225 0x3cf43bf4335866a 0x25c64b888849353 0xb644d5c0c910a9))) (q (q (w 0xe8433542d992e2 0x1c008845093af 0x2182500c865001a 0xe2c3ae82d91186) (w 0x3400880071226 0x440038913118a 0x4448988d1001a 0x32b216cc00d000e)) (q (w 0x1c2c236486185ba 0x15cc2b88165086a 0x34008890d02d6 0x654436416581d6) (w 0x44003891305b2 0x13742c94195801a 0x3ac2038cff02ca 0xc9456181250942)))) (q (q (q (w 0x84c00382170022 0x394c4df887682cb 0x84c25082630b42 0x244c1c5875d042a) (w 0xd6c0068011000e 0x1e8c42481651a3a 0x65416582e105ba 0xb644368213042e)) (q (w 0x244c0b5838b0eba 0x1c008800d121a 0x1da20b2c9ab10e2 0x1d740d786491caa) (w 0x3400880070716 0x346432d8d1d06b6 0x19d439e890d02d6 0x21b4109821702ca))) (q (q (w 0x44006891305b2 0x165a0b2c971000e 0xb841e441958ada 0x5943848a00835f) (w 0x44003891311b6 0x1c0068793001a 0x13bc59641658022 0xb660b08ab8842b)) (q (w 0x1cea277c9990efd 0xfbc295445188a2 0x1dca385c16507e2 0x1bfc19847a38aa2) (w 0x1e8e0b287a28dff 0x13ba436c64b1225 0xe6c4368795135a 0x195e71c865690db)))))))) (q (q (q (q (q (q (w 0x21b43b486490f45 0x20c40b0870a8f47 0x244c3d18657073e 0x195e43687690c92) (w 0x1da2385c4a10e75 0x145c0aa8a57074e 0x244c7a0877e8f47 0xfbc3d185270aa2)) (q (w 0x3f6417147a382ca 0x171437c8a15049a 0xa0c2d4869f0d96 0x131c35086130baa) (w 0x1ccc1f9860b0e72 0x17dc0b283ed07ce 0x1e743c4879f13ca 0x157c489877f0c96))) (q (q (w 0x111403882e290db 0x1a7c24c86f91922 0x185c23e828300a2 0x17dc1d283a10c26) (w 0x1e743c4879f1562 0x15aa171c5330c96 0x14cc17184c10972 0x3f434542e3874e)) (q (w 0x10f42da40fd81ea 0x3dd221ec50902e6 0x3c407d8793143a 0x11742318469087a) (w 0x1b0c4ef8a450e16 0x1e5c3ca82e30e6a 0x192c436851f0f42 0xfb41f387330876)))) (q (q (q (w 0x118c32b8c4f0a2e 0xe941d0845d08d2 0x17dc48987a30f16 0x1da41d388310efe) (w 0xfbc29381270c92 0x114a07dc55102ca 0x5941f783ed0b82 0xb8c02f817485c7)) (q (w 0x147c3d087350d86 0xfbc29381270c96 0x3ec1d8855102ca 0x59422e846908c6) (w 0x1e8c3c586490ed2 0x1e544d4877f1226 0x149207dc9130c96 0x244c325879513ba))) (q (q (w 0x3ec0b283f107de 0x407207dc77f0bee 0x216433642e38d36 0xf7c51683e48763) (w 0x26b407d84ee887b 0x3ee489864b0f2a 0x1df223ecd531ee5 0x154c7e9438b8716)) (q (w 0xa4c5ab44b98976 0x3322149c29d0b5e 0x117423180fb0716 0x3ee489816508d2) (w 0xa762ba81e903a5 0x38421c5c5711c21 0x19144b744698ada 0x982284c02109df))))) (q (q (q (q (w 0x19044004575848a 0x5e631981788caf 0xfca336c1170a21 0x14a470881491baa) (w 0x1d7234fc6390c5a 0x1d7237cc14702a2 0x1d72385c08500f2 0x37aa3b4c07f0116)) (q (w 0x1e9c60b477d80fa 0xc823c5c3650cb2 0x95a32dc6370cb6 0x151c2c8479795de) (w 0x351419947a3897e 0xce01b80328f4f 0x273a42cc5771595 0x2742436c4c91642))) (q (q (w 0x5d2438c559096e 0x4ee031823b0276 0x8ee518831704f5 0x17362e68cb902e1) (w 0x12be25584af0a4d 0x1a1243bc07519d1 0x236e031806b01c2 0x10e031804302e9)) (q (w 0x25c62a88075032d 0x34c2428c64910a1 0x176432c49a989fe 0x345c33c436786ce) (w 0xf7e1ed83df0626 0x2b2a1ffc47107fd 0x15dc67f45d98ada 0x26fe08985149357)))) (q (q (q (w 0x15b4074862b0a71 0x3a627d86f30bb2 0x61c287802d1209 0xb60fa89bf1b12) (w 0x36f480780e90245 0x22f2074c5010a1e 0x129427c49058c82 0x3304215800889f3)) (q (w 0x163c4ba8b04937f 0x152c4fc850e93bb 0x103428a49f98a0a 0x54c0a487929403) (w 0x28560f388a6941f 0x1c3250ecd8f0c29 0xb8c1994a2199b2 0x3bdc3af42e3846a))) (q (q (w 0x32fc30443338b22 0x13245719034944b 0x48e00181229457 0x1caa516c78d18a5) (w 0xe7c527472b85c2 0x28ee32088be9473 0x1cbe382872f0b75 0x26aa3e7c7cf07b9)) (q (w 0xd2451d49ab8af2 0xbc45b98960947f 0x26ce4d9859092c3 0x158c6864a4b824e) (w 0x297632089ba94b7 0x297253ac2a51425 0x3ccc4534a858c16 0x1cc3df80d503f6)))))) (q (q (q (q (w 0x8d410d876d04a6 0x229414a85ab0516 0x1a7c758841700aa 0x22d476885271cb6) (w 0x104c5078a85110e 0x229a02ac407115a 0x267c339835b10f6 0x16344fc88bf0cc6)) (q (w 0x1e843cf871713ca 0x22cc414828b8c96 0x15442b685770a6a 0x33fc27d8a8500aa) (w 0x13ec253850e80ab 0x1543f28887052b 0x2a8a02ac407115a 0x3c428744a7929a))) (q (q (w 0x101c14a88ac8a6b 0x80c2934295910e 0x16ac7378ec5094a 0x2a144d084af0c5a) (w 0x119414a87e5141e 0x103420984fb00aa 0x9747824055880e 0x1e4c52e85ab0c46)) (q (w 0x182c25789b10946 0x283c293869f00aa 0x35d433142958826 0x1a7e1cd8a3b0c9a) (w 0x23fc18781cb1cd9 0x13ec3248e5b11fa 0x229434f8cfe8397 0x101c02a8a0f0396)))) (q (q (w 0xfac51d41cb8826 0x297402a81cb114e 0x3bfc45341cb8c16 0x22fc4dd83eb0c46) (w 0x229441483a70c82 0x19242a88579094a 0x72c4d084af052a 0x104c30584fb141e)) (w 0x5580aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877308237277976117252),(2,963857191877664901),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,15975150599754777567237),(15,77380587593315588282744994),(16,16979255381),(19,15089945617330784911409),(22,8301994188960907337876),(25,14295539845),(32,210014103412795),(33,1261048030455603207),(35,129659876868988179732037639),(40,262470492037476332793527459884),(42,596757224566150267723224129657),(48,3800452665380647936007),(50,10920801280799883444231),(54,139102516093015),(59,178283314408939000453610389508),(79,900812294652559497),(80,1261055726500126728),(88,1153045214363123871),(99,10920981420936351916049),(100,16980123811),(101,68009715161149554038136982),(102,2251609936497483573855380341899308),(116,68010157995618205814718616),(117,1153060607929049303),(119,968373436022988947),(123,64381978300462753186365464),(125,80273342496881),(126,14942245541958624911366),(127,4169401060404111065105),(128,36271353648642479012372521),(129,1261054627659587589),(131,139103321989303),(135,9224371956382669693087),(145,6641530511650192507015),(157,3800358072195213344775),(159,9445872475962495770786),(160,1002816059322052934992117514246),(161,152458630924802334858062705820768063848457),(171,9297983259302731743356),(178,1335409),(179,1724940787072729168),(188,1139535514053419196),(189,1491011),(202,1153045214363574432),(203,7647077554179324191286885519400968),(205,2150158270771006118226982751887364),(207,1004404982089474194),(211,673467491848306707434458718216),(212,1585329197751574557),(213,29319587378408007435190284),(214,1477232909882040388),(215,1441214007528095761),(216,74356280566225577106915463),(217,62870636581021727692275848),(218,4138077076589425978151056727736452),(219,8080394567646874599564),(222,4422043195277604745055464609431692),(225,3468267139272943026198),(228,9335016377178527531072),(230,210014774894654),(233,67103020661321796974485639),(252,76472860093845647872565441),(257,981899631423717575),(258,8744644003431160627348),(262,20871757886),(263,1261030437329993745),(264,8560307180278673342613),(266,8302003217600840196241),(268,132505446981795),(270,160531650748420),(272,1139543211977121961),(278,1153060607123554492),(285,74356059173766546995822742),(286,10847144907794660253702),(287,168797668231353639991157475904853425307652),(292,95668787273862),(293,100067236438150),(295,4169428083101386858537),(300,1010265461698437987236542169117),(301,113263121064103),(308,1085464278562291848),(311,37480611392548597035008028),(314,279808000370424893023302664236),(316,1819512527936544812),(317,102266259734690),(323,12618036868861837647879),(325,2787921221234707928154893426306511083194269727),(329,8338811121962176454804),(334,8301967165713808564359),(338,210013029539887),(342,170427993677839),(343,1697904892637011999),(344,9961593115210722435078),(345,7464738912278951770777726516273169),(346,128452426897000134244352014),(349,1044949476249731207),(351,1153027619224346784),(355,544997681681326121),(363,175926222905385),(364,4503227301542266204636248473313425),(369,4169428083100715655190),(381,869296994543485073),(386,1157564208629350464),(388,959370086871089305),(389,2150098845719558013830939430526982),(390,12214509622),(391,1108003719927357575),(398,1720437186975457367),(405,124825649622825273462874167),(406,2398355982998929981462),(409,4169428084752466444350),(410,262462633281657466569179332624),(411,122113314206249757130063927),(413,2150158270771006118245676999884844),(414,210567684800615),(415,104465886920854),(419,1589797059492626440),(420,139102583685241),(427,1017926228882333860),(428,1139543211977023664),(435,14020088508101261893661),(438,869298643609600157),(439,76471679389624492671361171),(442,633901773564405268764215738525),(446,11342110805),(447,819747495520755752),(448,22065183851956492959006737),(453,9076811512392852299911),(459,122113314206249757130022941),(465,210013029621791),(472,51681207705622),(474,860288145685758111),(476,549703412597462412191520178318),(480,58488323989294119294436829104760209412),(482,423386195406520339),(491,508963389252026441),(492,508963389251969097),(495,5111721875595502203127977202696352),(496,11990775497364351410180),(499,80273342496835),(500,32039854985043498058162180),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(510,14295670931),(511,1459212464192790532),(512,1860048775423909961),(516,959381083329708165),(522,954875284611965060),(529,1657456611449118793),(530,12027664488512367419398),(531,1463706163987136516),(532,12027736550504854511622),(537,117661570236615),(538,113263121064070),(539,117110136520837),(540,117661570228358),(542,9445602263833949544608),(548,70125999540869394259697826),(549,7896161272852541333529),(552,116558031536260),(556,15053020595190753755202),(558,923326993851793540),(560,7181353014),(561,932334193106534532),(563,1860034478551121945),(564,9076811514592211124359),(565,3800466176181140906009),(566,119860593524899),(569,1585320400853270605),(572,12987985061900783788040),(574,9076667379610643931298),(575,1720435537103675423),(576,126034501605920164077404172),(577,1139534415212847257),(578,64381867651527906635710611),(580,119861197578446),(582,138554573168781),(585,76171218578922891496816712),(586,74356870952117272933744774),(587,1139543211976630417),(589,99135717629532080812924953),(590,633898146196650609570183643295),(591,1612482187558133839),(592,14430150852),(595,945875654325134669166414045189),(604,153825244086837302079562842845804893495300),(606,1585320401457242129),(615,7822320286348798533641),(616,2271892346101135253292025345753104),(617,2271892347914856037619194541916176),(631,16912416853),(635,1720437186572705854),(636,8855446084306689687696),(641,122060220588179),(644,8053776469),(652,9076811512392852299977),(653,53171412006152339592386521244270780445),(655,508963386433019926),(656,1153045214095073481),(659,122060220711062),(662,1013428127551529110),(666,14295908373),(679,2515281262251981731506388558430236),(683,1585320401323122719),(688,1585320400517718047),(693,2150173131189928875084353894891550),(695,9482765956958927716392),(698,6752301057431852613767),(702,99517144965267),(703,1008928925903593630),(704,8892344073304956797065),(709,463906499774046249),(716,77380144848943670346965168),(719,1013428127148482695),(723,10201243672),(739,1612380483202375750),(742,7140101491894567089407810211094548),(743,13577312588992682000429),(744,2941049),(745,12987016787982040137801),(748,1108009218089869462),(749,65804249997893968256935446047940362281),(750,1639378441600868396),(751,37480722275684918933962796),(756,14362001493),(760,16980295765),(761,815235655193903188),(764,1139523419156750481),(765,13577312601638340788271),(770,9445746393866841956512),(772,16040706222),(774,68010121102127861117100116),(775,129756533653668),(780,14631420108),(783,515044718533180521813973803150),(788,1008906378532282399),(799,557140423225784329681402740870),(803,222109671293012),(811,138548666638360),(813,1157564209300938900),(815,633901773564405263816883191967),(822,959382182505422981),(831,1751936540138848260),(832,1396146123605008409),(833,74357129229057799958372487),(834,1787965337157812228),(835,1153027620096827559),(836,1751958533056086060),(837,1823994134176776196),(838,544988887064698905),(839,1842008532686258180),(840,7748447747163028619411),(841,1878051627853185044),(842,9297920205609078169724),(843,3800421130838347137049),(844,4169459609949992255536),(845,3547447),(846,227052842434582),(848,13577312605487772540976),(850,3318031),(851,15089787958356128948230),(853,3481873),(854,3547409),(855,10921787565269785313284),(856,117112082702493),(857,170428664832038),(858,212945636025492529259076435972),(859,1153060608666992819),(862,3449113),(864,3514649),(865,3547417),(867,14228553849),(868,3350811),(869,1842030525603495980),(870,1589821251701121029),(871,423372451913875478),(872,3547423),(876,262474118076966323544475885574),(877,1585320401255981085),(878,3350823),(880,3547433),(881,3481897),(883,12101573072442572193800),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,1697913690676453449),(888,1819512527466643500),(889,14430150804),(890,14942340130748496445506),(892,7896030706402270937174),(894,138003139313814),(895,231451358846998),(898,99136086609449551411879961),(900,118211795656861),(901,7895895594564756512854),(905,7932987261437885997188),(907,3547457),(908,3252549),(910,3252551),(911,3318085),(912,35738154885142),(913,3318087),(914,7932924198398115102855),(917,34155954825245762471010321),(918,3481929),(919,2292184663154700393794776561139737),(921,80273342496875),(922,756685010740740136),(923,14610298737421724516418),(924,900800198816596040),(925,954843394345042004),(926,864771401797632064),(927,1134987379439861884),(928,1080944183911415920),(929,959367336615452819),(930,9335133494965008072892),(931,1044952223686230149),(932,2793793),(933,1010196854899879905402200621122),(934,1139543212044132548),(935,1396149973036703791),(936,549700692145365843807275499662),(938,3514711),(939,188570405363750),(940,20605184100368234344513846969725632540),(941,117110136397977),(942,963850593599782998),(947,122060220711091),(948,7895967656007152246870),(951,3449191),(952,3481959),(953,74357129229031411410845828),(956,37480722203628425615786028),(957,54710461067571678857928765),(958,62871558931741709610090631),(959,80273342496870),(964,3481969),(965,37783101313557161721536541),(968,1008886589873487968),(971,1771072098453726347272),(972,954875284611965077),(973,954843394345042041),(977,1585335794821341257),(978,3800421130838347161625),(979,2029326516585909895176),(980,1085491219550249096),(981,58337681405932862709162129),(982,119860593524856),(987,1139528367697477686),(988,62129319690278),(989,1085491218744410245),(994,22065294563952729677660177),(995,7268841412844082880644),(999,633898145016045481903590367394),(1001,540494082053955625),(1002,42540285934625242860782817722070483104),(1007,210021687107687),(1013,548888),(1014,824242854582845560),(1021,1441187617906696221),(1025,19647332181198187853430801),(1026,3579091728801498013704),(1031,3800421132488084480022),(1037,139100905013276),(1041,1585320401322975249),(1047,118211795656857),(1048,711649014467035166),(1054,1265568125979009046),(1055,1139533859148005463),(1059,117111478722707),(1061,968374537145360519),(1063,58337607564905675761115289),(1064,64986884071757018981220502),(1065,106115422920873),(1067,116010624778388),(1068,1108005919286091926),(1069,176479200403518),(1070,77379812613877415105822880),(1071,7121258459653295325332),(1072,34154552665510234036535304),(1073,6235720156976914792583),(1075,1585329197751640141),(1077,12987016787981905879113),(1078,29319845655362830996938769),(1079,1139527817135456284),(1080,3579060206902843064342),(1081,77378373745318368619258009),(1082,140752589545632),(1083,89464311009554755215458329),(1084,99516809379987),(1085,175926223011871),(1087,8892402629997260054577),(1089,58337349278960148035158152),(1095,7416406362082459566212),(1102,1085495066498506915),(1109,1153060609002537147),(1112,80273342496893),(1116,1139543211976859805),(1121,14430150857),(1122,14228414585),(1128,16912769145),(1129,734167012603887703),(1133,14647376863807211249673),(1134,16107602031),(1141,76169447826614099730939934),(1146,959367338091946117),(1148,824258248953725061),(1152,1153054010859307215),(1153,13209345994083967508548),(1154,1474685),(1155,99143871076905710380458054),(1156,7859128216003533652100),(1157,34156139337704901708029969),(1158,1335320),(1159,139104395755683),(1161,80273342496888),(1163,1261089810957910024),(1169,479170744036687511012086748975743252226077),(1177,5192923324203904674261184871137439),(1184,57430876234641815261855886),(1194,13208364209364797939719),(1195,76169742915970285777748092),(1199,1108003719926767687),(1200,9445872508949119770786),(1202,1139511323186667673),(1204,114912388505734),(1208,7647077552063519021606590220673049),(1209,76473819180408546650243222),(1210,2892057),(1211,3579091739243838603272),(1212,1107989974220185750),(1213,210013029589023),(1214,124828343131201107447701574),(1215,3468379737509561810952),(1216,3579060201952221798408),(1217,3383639),(1218,34156213124698790678741040),(1219,31133308234815862963617800),(1220,31133308234815862091358230),(1221,3383607),(1222,247718872306884616),(1223,154485544902678),(1224,279253415144636436),(1225,170980568129567),(1226,3416445),(1227,1261055728110739476),(1228,210014305050686),(1229,99139776467212283102674952),(1230,140754468946161),(1232,1108003719927685270),(1233,3579060207449377243144),(1234,9076622340864584368191),(1235,16846069908),(1236,117111143178387),(1237,1004420928699408543),(1238,3383679),(1239,7822108621017824526366),(1241,3579082725447514112020),(1242,5838921759),(1243,959382182841196677),(1244,34155954825241364089143327),(1245,130304208502896),(1246,1067469668241768532),(1247,8043748802220925706402),(1248,9297884160865784561694),(1249,1013397337601654920),(1250,869299742987010207),(1251,2547833),(1252,117112082702489),(1253,725145517147291678),(1254,819741999438700567),(1255,1441187618913329169),(1256,3579091736498750930966),(1257,60479649857628),(1258,508963389252026448),(1259,210014103363639),(1260,51681409089596),(1261,74356280534697629862477956),(1262,29319919473868719998050326),(1263,3416405),(1264,13577312605485356417069),(1265,436900847076171846),(1266,3514721),(1267,3579082725450198777904),(1268,176478126587984),(1269,53331683164191),(1270,999917328266420359),(1271,5903647236803349586055),(1272,1044959372659425413),(1273,945823670625571699056936583196),(1274,60477502111792),(1275,176475777458214),(1277,1139546507558756505),(1278,869296994543542434),(1279,175926222970928),(1280,14295867540),(1281,1153054010859135136),(1282,900804048113533000),(1283,4169459608299785142320),(1284,819739254820864054),(1285,84122639728724),(1286,140754468872380),(1287,968372886200049796),(1288,1080948033208582228),(1289,262470492037476332793191841836),(1290,810736454284288064),(1291,103366241001619),(1292,117110606307475),(1293,7933005284632488460420),(1294,1445717610175758384),(1295,1153060609606557877),(1296,176477925023799),(1297,1153060609606459549),(1298,596759338747312894847092924556),(1299,66522131365896),(1300,1720437186975481918),(1301,3579082721599223398417),(1302,1927670940226666576),(1303,1153060609002676412),(1304,9076667379610442629270),(1305,855784546259771542),(1306,495447640419844144),(1307,51681409089584),(1308,508963387104165919),(1310,7822144650911939199040),(1311,14362771577),(1312,2629753),(1313,1085491218744549509),(1314,3383655),(1315,9445872508952140120272),(1316,116010759012502),(1317,5571353610007043317780),(1318,4169428083102393548848),(1319,508963387104280624),(1320,436900847076171798),(1321,508960090045882390),(1322,869294244422164616),(1323,689133764974657566),(1324,968374537145335958),(1325,544997683828957215),(1327,9445872482559699689625),(1328,35738154885158),(1329,175926223011895),(1330,7416311777694326096017),(1331,117112082432133),(1332,176475978784806),(1333,2629929),(1334,1044959372659728548),(1335,188022998622278),(1336,3449175),(1337,188573828309086),(1338,63472786966907651102848931732635656236),(1339,175926222913567),(1340,3449161),(1341,532378595771699729860166623240),(1342,3579082725450735730696),(1343,3579091732649990471688),(1344,544975689837912084),(1345,51681207705638),(1347,2150190453584585897409895756611588),(1348,1139514621721690274),(1349,3449129),(1350,7047444454062500708488),(1352,100617461989524),(1353,9224371956382669463709),(1355,23690199102),(1356,53331683188767),(1357,103366241173637),(1358,1724931989905834064),(1359,869298644079460514),(1361,1333088032240345093),(1362,8892344059559316570269),(1363,194068164886588),(1364,3579091739246523301948),(1365,1585329197751697481),(1366,391851654179504150),(1367,3468379737511575207958),(1368,3514697),(1369,34155733401252737667211269),(1370,34155733486834873408847880),(1372,4503148070054836992469201363058833),(1373,1261030437330010129),(1374,117658348167263),(1375,1139521218791415944),(1376,9298059812248247607377),(1377,103366375415972),(1378,6936818032816711508108),(1379,103366375415981),(1380,3579082725450735714312),(1384,851279847053607069),(1385,4169459615997507649616),(1386,99517749108884),(1387,2951807853050911178760),(1388,71333560125763489279221905),(1389,34155733401264832295149588),(1390,103908211351590),(1391,1261030437598470149),(1392,756683907134595081),(1394,3579082725447514095624),(1395,227072774250575),(1396,8053989487),(1397,2287643984011888607240),(1398,3579051193653321211926),(1400,391851654179397652),(1401,1585320401457291293),(1402,1261038134985170951),(1403,761196308224704645),(1404,2629913),(1405,2398346971949840908308),(1406,11437274089914821238809),(1407,67103020796430335752716433),(1408,544997681681367081),(1410,1261048030589820950),(1411,193520556802135),(1412,732908865935109015773110386724),(1413,62870636653085369849487502),(1414,72845455256526777146785932),(1415,67102504256071074493677710),(1416,14295400581),(1417,53330676514847),(1418,963862685744357416),(1419,8120942654),(1420,563003285842878534),(1421,68009715161141307633746065),(1422,1333091880732368901),(1423,8855139752659871146012),(1425,4868332964281059952614886513688712),(1426,1135024764445753439),(1427,1139534964834541732),(1428,8080520668986331078804),(1429,1108007568553975958),(1430,1013428127618302111),(1432,1013428127551512736),(1433,1661854653530554376),(1434,118211795779732),(1435,1441220604597764125),(1436,210012559908895),(1437,163279154610184),(1438,2693440830086247030804),(1439,10920801280799883444249),(1441,9445602259984048185489),(1442,1153060604975915181),(1443,12101573059248230899720),(1444,210014305050718),(1445,60480052248614),(1446,123314344747336099095494722),(1447,968374535333118072),(1448,10920936384940078211079),(1449,869298644079460476),(1450,6936800029962537058424),(1452,33551491928950896100589612),(1454,20771479608898944531284343423091736617),(1456,91819959591047),(1457,815249399827603589),(1458,210012559826975),(1459,196820165517382),(1461,1657386792527913008),(1463,9335115466820724105365),(1466,9445818456958974943392),(1467,860289795288826018),(1468,1139510222534189209),(1469,1585335794821480533),(1471,905298849701363728),(1472,2951807853050911162376),(1474,544983388365709337),(1477,12101573072442572177416),(1478,75564874335441879278280861),(1479,12885598272),(1480,103366240837765),(1481,16913170553),(1482,1153060609606951100),(1483,10920936392637465042952),(1484,131955623321684),(1486,7416248718502241697832),(1487,77380587377131808972079252),(1488,959382182505652377),(1489,124807187701924),(1490,12101951383608974974984),(1492,124806717800596),(1493,968391031027835033),(1494,9445872500153832145056),(1495,9445818464106471563440),(1496,14942159953224739758086),(1497,14228103288),(1498,12101424440460393652241),(1499,14906410425567597305916),(1500,13208364209365737611302),(1501,86869472370743),(1502,14905446628856040898589),(1503,515043811359123902082040602744),(1504,9076662876011016405140),(1505,9298023808193663434908),(1506,99517748904069),(1507,1108016912255041711),(1508,1107986125795221654),(1509,59848063818106017361830023),(1510,8191178623676855869590),(1512,6936718953624775065733),(1514,1080929885629112361),(1515,463909248687333417),(1518,117112082866324),(1519,8855391997672062066729),(1521,77379554359460933129224351),(1522,954848893111279751),(1524,1135011022027219100),(1525,959382179284066437),(1526,210013029621815),(1528,47833118277663),(1529,9297978755151536250903),(1531,138004548583588),(1532,596749970605233053198351302801),(1533,7896021713497137275014),(1534,3579051193653321211912),(1536,14647012062339038109700),(1537,1612349146650828841),(1538,1612350795918270505),(1539,210013231210558),(1540,123314603042287727034376258),(1541,64079746868077093224218708),(1542,139104060145843),(1545,2292152473992968654439164059787272),(1546,34155954870281758745002032),(1547,1441214007528095785),(1548,1139534963693428900),(1550,1139531116677685405),(1551,968373436358566035),(1552,139104060399804),(1553,53332622934078),(1554,53332421550142),(1555,1396149973036507155),(1556,968380035039142047),(1557,7932969245937045520414),(1558,3088681),(1559,193520556793885),(1560,193520556793941),(1561,9297875169613139968124),(1562,1585320401255964703),(1563,1261054626988498963),(1564,1333140809469730852),(1566,108313439338637),(1567,1261038134314082312),(1568,13577312605486161862673),(1569,7859123709654858776708),(1570,7674777890300112208007),(1571,117112082702469),(1572,1004420928095117432),(1573,74356870952119471957000312),(1574,1153060607123431581),(1576,62871559003799854209179781),(1578,1860039978256883737),(1579,119996218156275477900419097),(1581,1396149973036556313),(1582,170427993546777),(1583,12987016794579311231025),(1584,968361341193584760),(1585,25635987503),(1586,63472786966907651102848931733105393708),(1587,277330607695589446404865884176),(1589,170428262178854),(1590,103366375415956),(1591,7674566190327676338225),(1592,9298127387684947132540),(1593,869298644079050780),(1594,1139516820879220884),(1595,2302073),(1596,495452590369857609),(1597,980554900497293909559706402845),(1598,1139516820879220900),(1600,168797668150216573936684183442075429158916),(1602,6653437517734143567478510690828294),(1603,9445872479811256221844),(1606,1860043277463117897),(1607,72846562344937562421198993),(1608,12101424440460527869977),(1609,210030344020047),(1610,238052656554043),(1611,25389877308238377689071620),(1612,108312969494662),(1613,1261048030589820948),(1614,12101501001654058819601),(1615,59847953106111429574983815),(1616,2433145),(1617,968378385771700374),(1618,76170185763930494244798588),(1619,66522131382292),(1620,1265537886321950728),(1621,4464440855001540362257),(1623,118211795853513),(1624,77380144848943670279667886),(1625,968391031027835037),(1627,74356870862035935812698271),(1629,5608476799326570856472),(1630,210013231112254),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1636,981902380337037398),(1638,2398355979150169522184),(1639,1153060606586691772),(1640,968389382095954055),(1641,238048629997628),(1642,1333157301674344456),(1643,6678505071188846551193),(1645,2398355985746165399560),(1646,9335115446478148223133),(1647,154485074944022),(1648,176475777458198),(1649,292764214026747924),(1650,959372835784401053),(1651,3800344553700622368776),(1653,279253415144636424),(1654,122060220317767),(1655,122060219670551),(1656,1085487370991116408),(1657,117111478493331),(1658,1477295581642145800),(1659,1134993975838253151),(1660,2398355975300804935697),(1661,633901773896662832675353378978),(1662,1477288984572379144),(1663,119861063303365),(1664,170428664832022),(1665,207262304362518),(1666,423386198627786759),(1667,1747442840008957956),(1668,14942340134597927993410),(1669,14610298741271156064322),(1670,544997683829129289),(1672,3579091739246523285552),(1673,8855446076609772716231),(1674,1585335794821480477),(1675,1085473625552068770),(1679,3579091732646768836616),(1680,959366236432547868),(1681,869294244891959444),(1682,1080983771162443888),(1683,7859209291242790887558),(1684,968391031363379333),(1685,8892375589155761168519),(1686,1044949476249747589),(1687,495449289687171103),(1689,31132238211059700178690056),(1691,1261055727171215367),(1692,7564011834922329342097),(1693,72845455265533977341075596),(1694,176478999076902),(1695,122602929266780),(1696,53332488470559),(1697,7895918079571503816727),(1699,1540284404713578521),(1700,1261048029516054535),(1702,196819494248527),(1704,7674638256168252850309),(1705,74356059200793093166407842),(1707,1585320401457192977),(1708,515044718053547161499015979150),(1709,227061969854567),(1713,122609909424262),(1714,905323041642455173),(1715,76472859994752709356159124),(1718,12618036865012607426579),(1719,31133418946813199999639560),(1720,9076622340863711936647),(1721,58337718276893112024162344),(1723,815239503753126021),(1724,1396149423549374502),(1725,13577312604388260708369),(1728,720663361822457991),(1729,87421443252359),(1730,4169459609949858037808),(1731,968361891083722887),(1732,87971199090823),(1734,139104999669933),(1736,5903665252851260727429),(1738,1108003720128938134),(1739,14295834772),(1741,1612345295138857007),(1742,9076653868811761860776),(1743,89467521238471766490513416),(1744,117112150016197),(1746,53198824209243672341971077),(1747,14295908553),(1748,12101573059248096747537),(1750,188022595969046),(1751,7010587004059492991110),(1752,508954591950872584),(1753,17614238568165740544017971682778382365),(1754,99517748977797),(1755,9445818456959444656288),(1757,1139543212043870372),(1758,14295908485),(1759,887312492832915590),(1760,1441187618577842207),(1761,12544222866020157857817),(1762,436896996973273113),(1765,436899747228540953),(1766,436899747228737567),(1767,2695489),(1769,1153054010859307209),(1771,9335178530954368524343),(1772,139105000104161),(1773,9445818456959444590737),(1774,103366241099924),(1778,13577312605486631624745),(1779,1697897196391268360),(1780,117111478722713),(1783,905316444102901908),(1785,66525352976425),(1786,66526292205590),(1788,1139548159779283125),(1790,16040706225),(1791,210014103412791),(1792,139104999809212),(1793,1013416029299327124),(1794,3579091739246523244575),(1795,11843246591219194896409),(1796,292768064666525718),(1797,1441187619047546897),(1798,633901773380027911017065849013),(1799,1720437186975244343),(1800,1108007568553951367),(1801,14295908557),(1802,170434436251703),(1803,999917328669073543),(1805,1139543212446990500),(1806,1002816059063748984961352482820),(1808,22065294554938933353062420),(1810,1720428389808480311),(1812,118211795820692),(1813,74357129229057803783684231),(1814,905311496300576903),(1817,140754468626620),(1818,2891897),(1819,139104395993276),(1821,1153060609002578077),(1822,138003609215111),(1824,1013428127148531847),(1826,495449291633590334),(1829,66524816048159),(1830,7932955736241568268438),(1831,959366238378950809),(1832,1540282755445891091),(1833,66524816064572),(1834,66524816048183),(1837,999917329071923353),(1840,100617462030484),(1843,9113736524087724253348),(1845,1540287703248609302),(1848,761192459464155256),(1849,9076653868811560534184),(1852,188022998622230),(1853,65894242622850078675615876),(1856,176477455261727),(1857,968373436425642131),(1858,100617461899397),(1859,1013416029299310728),(1860,31133418915280303409061913),(1861,4169401060404648001544),(1862,103366241173677),(1863,1139543210366369956),(1868,138553498476640),(1869,15033409632),(1870,139102516584605),(1871,117110136447129),(1873,47833118138393),(1874,959355790870757508),(1875,175926223003677),(1876,1139543211977121952),(1877,7464233777429770583498205906436162),(1878,117110136447123),(1879,122060220457095),(1880,122060220211335),(1883,14698586308),(1886,124808865546388),(1887,193520556818509),(1888,252559716987521837668862312452),(1889,210560839303228),(1891,1008926177124515936),(1892,262470492037476332790507159556),(1893,122113314174702019078856733),(1897,247718871904206868),(1899,119687567288493311217205314),(1900,13503521126143398363185),(1903,117111478493317),(1904,15089828501747556081668),(1905,1157564208629153856),(1908,959370086870941849),(1910,391851652568784904),(1913,508963389050642505),(1914,1396172513494884393),(1915,227056735281214),(1916,12101424440460393652249),(1918,76167972019532010070442038),(1921,119860593524916),(1923,14295400517),(1924,7342691439533838475398),(1925,3800322043399738040328),(1926,1589827299619561545),(1927,14430150789),(1929,113263121064079),(1932,135802303979684),(1933,1657386792661942317),(1934,7932820615056929751176),(1935,1860043277261791305),(1936,1445712111543705673),(1937,100616454529047),(1939,1697913688730034217),(1940,2535563670948496279326200072478766),(1941,119988581118654520838250505),(1942,10920801280799883427865),(1945,544992184123187241),(1946,1540287703517159497),(1947,1261038133911388179),(1948,999917329071923359),(1949,210013633912911),(1950,227056735281246),(1951,207265525981278),(1953,14905446628856175190060),(1955,13577312601638340927529),(1956,1135026966690889852),(1957,9298172442926567202940),(1958,119860593524838),(1959,58337644489923968843964578),(1960,12148039828),(1961,87971199090711),(1963,1013429776952729720),(1965,633893309312749000191349375135),(1966,981897982156013608),(1970,59243416400319521383055493),(1972,900799098364567561),(1975,53199193144132843315757192),(1977,103366375415977),(1980,869299743725289634),(1982,67706967156864590407270454),(1984,139100368904339),(1986,835669),(1988,7416460411876467294344),(1989,1474645),(1990,9335065917328211648672),(1992,15089819494548301324294),(1993,210014304714799),(1996,1013432525396369528),(1997,84628017435285879810891796),(1999,1157557610485874752),(2002,1013410532143866004),(2003,824246153117728888),(2004,702645112807268373),(2005,9445872508948314439842),(2006,9076622342513583374484),(2007,7822243731756700311687),(2008,1153060605781254313),(2009,8892168410377017901201),(2010,53332488675350),(2013,752181411314696312),(2014,140754468946125),(2017,77380144848951916751347888),(2021,1139543209023971481),(2023,132504910110884),(2024,10330505457795518857223),(2026,3800421132487614603289),(2027,100067437764742),(2028,1585329197751697425),(2029,100066162311255),(2030,1153054010859167904),(2036,47830836387860),(2037,1153060608398696649),(2040,12101501001654192971784),(2045,15680241429890661425200),(2046,34155733495824480477544465),(2047,633899656173320000190058741928),(2052,6862963503626974257287),(2054,500916249433740749381948322464486266339369),(2056,711634717661126679),(2057,1153045214564819145),(2058,1044959371854258309),(2063,34155733495842073737371668),(2065,13577312597240294400048),(2067,5645361291824506896504),(2068,1013428127618293917),(2069,1585320400316342301),(2070,3210012722240606617620),(2074,1261048029516038161),(2076,139104060465340),(2079,9445872508400705601564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612671 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72e0b086490a5d 0xa5603580630d09 0x19b21f5ce350b21 0x241a257c41309f6) (w 0xe7c337466d8e32 0x15e4781466f8ac6 0x19cc4b0469f8aee 0x22f446183488e33)) (q (w 0x163a1a4c8bd0d8e 0x116c2bf476d8ac6 0x1014057848e8aff 0x101671a8af2815f) (w 0x1104223803f0851 0xb660ef82d88f27 0x23f62af84b70b11 0x31ea47fc3a71c89))) (q (q (w 0x301c53a49078d0a 0x1e5414089ad0746 0xe7c51b864b1ca6 0x19043ac494d8ac6) (w 0x3e44071868f01f2 0x1d6622c817702ea 0x1d4443824504d1 0xe9c452875900be)) (q (w 0x22ec45b88a9162e 0x192c3d086c30076 0x7dc339837484d3 0x301c40488bf0722) (w 0x26b4134853f0a7a 0x158c426864b0f2a 0x12dc4a688a7060e 0x131c45d88a9116e)))) (q (q (q (w 0x355c3df8ebf0b1a 0x372a134c76d0ac6 0x241445f43758a86 0x2faa3acc8ad0692) (w 0xe9c61148a7822e 0x154453f49058ac6 0x25362958529082e 0x283a4b0c4fb14cd)) (q (w 0x26ec14544af895e 0x33fc3268d0d1176 0x22fc1a488ad0a1a 0x1a7c45988290c82) (w 0x33fc20685510ada 0x152145c4fb0a1a 0x8d446e88870b7e 0x15645a85b90b6a))) (q (q (w 0x149c45284170ba2 0x13ec286828b1cb6 0xf5c459428b895e 0x28521ebc5510ae2) (w 0xe9c41481d91c1e 0x1dc43d8866b0722 0x149c20b84ad0b6a 0x22d445d88dd07ae)) (q (w 0x16a42df888687af 0x22d42dc8055046a 0x174432088bf0bc2 0xf5c3168527082e) (w 0x13ec4d08649114a 0x22fc1a488ad0516 0x2c5a02ac4af0c82 0x15442bc8829074e))))) (q (q (q (q (w 0x268432488a500aa 0x22f425784fb0516 0xa2e08e8c4280ab 0x3c0a1ebc4fb1c25) (w 0x149c71e84311526 0x9a4414869f02be 0x1bcc27d828b0eb2 0x192c3cf89e507ae)) (q (w 0x9a645e80550fca 0x1cda005c00b0245 0x22b4815806b1802 0x22a478189bf0922) (w 0x14e2091c84d116e 0x2294091850d1e12 0x149c294862b0c92 0x30bc1eb84fb109a))) (q (q (w 0x1b0c0bb879f13ca 0x329c093864b0f42 0x22f407887e51012 0x15437982690016) (w 0x22b403589068017 0x20a445f81290692 0x2c2a8869f0c82 0x20246538177007a)) (q (w 0x1e7c36189e504d2 0x22dc454864b0f42 0x3c445e80550fca 0x3c0a005c3d70de6) (w 0x2292091c56d0ae2 0x49c0988b2b0c92 0x4a665380550fca 0x15407888bd0fca)))) (q (q (q (w 0x15465387e484d3 0x7b4598434981e2 0x22b40bb80710f7e 0xd2409385270a5a) (w 0x20a432587a10d86 0x22f402a87e504d2 0x48c3798f0301e2 0x3a41eb800b1166)) (q (w 0x2c45980550342 0x40a4094882881d3 0x2662094c0550fca 0x57c45d8829074e) (w 0x105c3df852709e6 0x2ac4223844100e2 0x192c3ca879f135a 0x22941fa8129096a))) (q (q (w 0x3844324850d116a 0x3a4404828b0eb2 0xf5c00588b30246 0x13ec45e86f301e2) (w 0xf1a005c0550fca 0x340c32540558502 0x48e6858c7a81d3 0xbbc17d836d1589)) (q (w 0x9a625b85608253 0x1052145c39b1c15 0x1cea018c0310916 0x39e07380290096) (w 0xd260a881470e75 0xd461a8828d16ed 0x190449c436d84c2 0x1056272877c87af)))))) (q (q (q (q (q (w 0x77c17d83ad1281 0x105c2e38cb68917 0x58429485270c7a 0x1a243bb85dc895f) (w 0x124e249896c8a73 0x2a620780a9091d 0x2eca207c64312dd 0x19044a3448f8c82)) (q (w 0x16b44f883ec8b53 0x171e07d87408b73 0x192a2dcc5b90456 0x21f22e8c0751bce) (w 0x19044b6416582ca 0x1a7e321896a8bbb 0x104611584110b5d 0xc9239dc2dd1c41))) (q (q (w 0xd5a3a0c229070a 0x2a7c56343578452 0x190c49a47599ef2 0x1df632089288eef) (w 0x23823dfc6431125 0x46c2e347e58c86 0xc42d748098212 0x1fc401087f29053)) (q (w 0x21f61148c18909b 0x221e49b80211289 0x2cda07bc10d01ed 0x26d441a48a585b6) (w 0xdec33a89329153 0x34dc34248ad83de 0x52c4f748b395be 0xc8418a80fa8297)))) (q (q (q (w 0x16aa45bc3270456 0x75a45dc5e10b7a 0x243c0b241d78322 0x86610c816491bb) (w 0x592284c6430a11 0x55437c489d913a 0x243e2b98f388df3 0x3da499c3af1465)) (q (w 0x7b458d40f78232 0x4fe109813e9283 0xdba3a3c1210e8d 0x1404234436f875a) (w 0x8560f6821488d3 0x1d624cfc649196d 0x19cc00f4759875e 0x183626e860c803f))) (q (q (w 0x1c922efc5c90bbd 0x172429c415182a2 0x17267a88fac8a73 0x1272392c1df1571) (w 0x1064438449d8cee 0x4a60fb812890e3 0x1992401c2db1005 0xe943a749b19c1a)) (q (w 0x4ee09a813a8e9f 0x36da159c24d0565 0x280a4ddc67703fe 0x242e349ef83fe) (w 0x27e61388bc293e3 0x3e4247fc56311fd 0x5dc0ba8a0f826a 0x11ce25f8472942b))))) (q (q (q (q (w 0x18c3478f911e6d 0xd0250aca1500d6 0x1f944774a339ef2 0x297608a8af69477) (w 0x105253ac115064d 0x3b0c6ff4415815a 0x15cc2cb4a858736 0x84036892e951f)) (q (w 0x24bc38488b49527 0x2a8632488ce952b 0x256a55bc5df0c25 0x10d255cc93d1526) (w 0x164c71e852509c2 0x2b1631a862b08b6 0x256c55c86431529 0x228c0368892952b))) (q (q (w 0x11141ff84429573 0x154c2ac854e87ff 0x154e1cd880e888b 0x2572407c2e113fd) (w 0x109c1ff4ac7846a 0x190c7148938884f 0x26dc11588569597 0x26a4442873f1a4e)) (q (w 0x13f46d34acd880e 0x17043d288a2959f 0x2b3c7a5840708ae 0x1e964b786431272) (w 0x1e940278acd117d 0x251c4b786431272 0x147c4b647a5882e 0x11342e085bd1146)))) (q (q (q (w 0x1e942038acf1e96 0x4e44b786431272 0x27f413147a5928e 0x22fa566c22510a6) (w 0x1c5c14548bf844a 0x1b0c3b58ae695c7 0x89c1354aef8d72 0x1a1e5f48686844f)) (q (w 0xb8e09c855b05c5 0x3332046c08d12ad 0x25c7c4495785b6 0x2c0e0a38efc95ef) (w 0x2c6e2078e9f1271 0x2b541aa89f904f5 0x13fc18a86911432 0x2fcc4c4895c86ab))) (q (q (w 0x20419f892911b2 0x2626422855d009a 0x262439f8cf30135 0x24e41908437079a) (w 0x380c4a988a3081e 0x6040f381fb0306 0x262431e89c89313 0x262658d840f1272)) (q (w 0x2c862078d971271 0x1d4c3968f071769 0x2c844948ac10a3a 0x254c3ec88450aba) (w 0x24e40ff81fb03ce 0x49c58d88a3081e 0x261c4ae47539312 0x2fec5b18908930f))))))) (q (q (q (q (q (q (w 0x262428b88850382 0x1d4c20789391b12 0x229c31e8b629643 0x2c844228c33165f) (w 0x26242078939030e 0x2c0c46c47538ea6 0x35946c4873e9607 0xe647294b21908e)) (q (w 0x2c0c1ad88451663 0x24e40c08ee91866 0xfaa5a0c96f081e 0x1ab416d89cf034e) (w 0x1e843ec8ac10e2e 0x228c39f864b00f2 0x22144108b1b06aa 0x11120d3c8f100be))) (q (q (w 0x2b042c783eb08f2 0x2ac4494891512ce 0xd56325879f13ca 0xd6c0c78e4b1089) (w 0x1cfc27f8a170d22 0x17c282835500f2 0x69e0d381a111e2 0xd5604280790e7d)) (q (w 0x2b0a222c68d12a5 0x3b5c12c468d96a6 0x1a4600086850d1e 0x2d5e0a981490e7d) (w 0x2722157c2af0c95 0x4645004b5b89fa 0x1f641cc87c496bf 0x24a40fe88d9108a)))) (q (q (q (w 0x228c5a08d71053a 0xcc64c835b080e 0xc2458d88f10436 0x221401687531c9e) (w 0xff45ad8b5f1e92 0x18f431781190a2a 0x254c41789471392 0x15741fa89868f8b)) (q (w 0x30cc4a389a9108a 0x2cbc4948b570e7e 0x61c590812700be 0x1f1408c81811b12) (w 0x60c423808c930f 0x382c3ec408d8232 0x1e8450c871706aa 0x228c598864b06b6))) (q (q (w 0x60c422896f0732 0x20bc4a34b218232 0x262608c8989165f 0x2c864c48b2111e1) (w 0x46475686950305 0x2b046b789468d2b 0xd543248cf712ba 0x262402f83fd1782)) (q (w 0x1a5459088d90306 0x1f1408c808d1252 0x23647428b0286ab 0xd6c6df469586aa) (w 0x251c1e18bab02a6 0x49c08c82af19c2 0x21144b788f10732 0x2d5a157c69506aa))))) (q (q (q (q (w 0x1d4c4a38bab0826 0xabe1aa8119055e 0x3b2c06786a50561 0x1dac38b86ad1c16) (w 0xb6c4e8858f083e 0x2b042ad807310e2 0x23c441089671252 0x7043e28edf0fb2)) (q (w 0x2364619812703ca 0x251c58d88a3029a 0xabc0f381dd029e 0xac42b41dd930e) (w 0x25ba1aac119114e 0x60c0468355034e 0xabc0f387c50232 0x23659781dd130e))) (q (q (w 0x276a0d3ce8110f5 0x7761888115020a 0x24e20a5c1e50295 0x23604682af881e) (w 0x29621ccc1531c59 0x12c2ba441f8622 0xd5a2bac9330e7e 0x4ac6534357881a)) (q (w 0x3b2c34586959762 0x1e843618adf0e2e 0x13dc49146a58c96 0x1bdc513806705ca) (w 0x2ef4344868b1762 0x27944ff8c070e9e 0x4ac38b869b135a 0x1e7c1ae8361026a)))) (q (q (q (w 0x395407487a10f2a 0x24e2172c39b0c96 0x1a2632188bf14da 0x3a409a86a505c9) (w 0x1f42172c32902f6 0x3d3417084311796 0x1bac3c1846f1db2 0x5c36b86dd0efe)) (q (w 0x32f41178ec1047a 0x9bc60e8d790082 0x226460f864112ba 0x24f441d88b51032) (w 0x26b460389831a8e 0x4c409382810f2a 0xca40bd80e9026a 0x309c38b89ff0e9e))) (q (q (w 0x192c3d0839b0d36 0x25da00bc2e51caa 0x8d45a540e980ea 0xb861af8e08847b) (w 0x3eca352cbc71ce5 0xe7c6a046d785fe 0x1bde57187b48dbb 0x1c3438a89e515cd)) (q (w 0xd942a589e68ea7 0x1bde37b8e248f07 0x29fa3e2ca1508b1 0x325a20cc4b70832) (w 0x7bc50147d19566 0x2ac58648718cee 0x22d662b8736914f 0x3e42491c54b0b21)))))) (q (q (q (q (q (w 0xa540bb8175025e 0x24ce61b84590e6e 0x24ca4bbc4b70b1d 0x9a661a847304d2) (w 0x28fa10ec21d16a1 0x22f47c588af0016 0xa8c15485ba8017 0x89e04782268547)) (q (w 0xaa625f83f71df1 0x3f42125c04d0495 0xa0c19a48af826a 0x1e52141c6130c2e) (w 0x12b4789433588ce 0x22f6321892a88cf 0x121c27a84a503a5 0x2e403c80dd01aa))) (q (q (w 0xc54082832083a7 0x37424380b2894b 0xd441628487951a 0x121a162ca9f06ee) (w 0x2832243c27105de 0x24ce1bd84f58ce6 0x3324c3c671148d 0xe8c75f858f0502)) (q (w 0x21ec33782a5180e 0x1e7c38b89ad13ca 0xe7c51b87a10f2a 0xa9654f800a819b) (w 0x2a337c8530015 0xe6c11e498986f6 0x1a340868574847b 0x214c4fe8e6111ea)))) (q (q (q (w 0x28646524575910a 0x214e4428a9f10be 0x1b444285c11599 0x15d45c288d890bf) (w 0x10740468801117e 0x1b44ae885f1252 0x2ab420e895c8aeb 0x200409c8575045e)) (q (w 0xfca42fc06d011a 0x1a24113888f021a 0x90c42f89290b82 0x1a262ba806d05d2) (w 0x13442f8f891251 0x1b4442868910a6 0x91442946898aea 0x15d434488d90482))) (q (q (w 0x1074673457580da 0x3d2c227468980ea 0x35342684853959e 0x30bc75f877104b2) (w 0x1a44f28ee10b1e 0x289c3cf879d00de 0x254c2ad864b194e 0x1a24494840710a6)) (q (w 0x3394410891512ce 0x86c04688011146 0x8bc63680f10d1a 0x1cfc4ae804d00b6) (w 0x2a7c50c83111536 0x55c4754259910a 0x3fa40abc8d9108a 0x31b454d80f104b2))))) (q (q (q (q (w 0x23641888885153e 0x55a12cc08d1002 0xcfc09384371bea 0x124a0abc8d90622) (w 0x39ac2db805f0bee 0x260c52282531cf2 0x192c3d087950dc2 0x16de65082528927)) (q (w 0x141410d849302da 0x2344008157045e 0x236418880f10646 0x1a260f58da48927) (w 0x23641d7849312b9 0x24a2249c2591146 0x20044518075108e 0x8bc2db468d811a))) (q (q (w 0x1a36346873e8b6f 0x1bc34686890fb1 0x228c10d85b700be 0xb04123808d1002) (w 0x43465245b7856e 0x1a242db83228d13 0x21122dbc311048e 0x55c24985b71fd2)) (q (w 0x2344008259075e 0x17dc34c415791b2 0x55e0ab896e84b3 0x1a2419180371669) (w 0x251c188816318e2 0x17241878688806f 0x13ec3248037068a 0x23641888157128e)))) (q (q (q (w 0xe4409c902c806f 0x271454f8e8c82af 0x2642187c8850766 0xe4418788450262) (w 0xc3e078808d1002 0x17c546802f0589 0x263c55d81750fb2 0x2d4c1bc8391110a)) (q (w 0x2344008131079a 0xc8c56a89c5108a 0xdc45188850642 0x3a017c037061e) (w 0x21144e2885906ae 0x264409381311342 0x234400888501e2 0x8a419342c58722))) (q (q (w 0xc3e1d989c5153e 0x2b2c4944357910a 0x4c44c7817500ea 0xd5e1ab8844879b) (w 0x23440082c5079a 0xc3c59242c58722 0x3c40ab43cd910a 0x1c0c3aa851d079a)) (q (w 0xb144a381390662 0x55e1c8808d1002 0x2344008c5b06ad 0x55c34489c70722) (w 0xbc318863b0c7a 0x1cfa017c0371146 0x55e31e8315188e 0x328443b42c5886e)))))))) (q (q (q (q (q (q (q (w 0x24a41e6c95d06af 0x2004162873f108e 0x55c191821b011a 0x55e34488a3006e) (w 0xb16234838b001d 0x26344b6805f0f51 0x390442281310a3e 0x257411a808d1002)) (q (w 0x15cc0ec438b9146 0x4c442289c1018a 0x2d4c0788ca7024e 0xd5c10d831f0646) (w 0x18c44ae838b1252 0x23440088a3077a 0x55c2c2802f006e 0x4c41d3899086af))) (q (q (w 0x15cc287884501e2 0x23440083571c22 0xd5e27d8157006e 0x101c36189e50b99) (w 0x24a43d0879f085e 0x254c0788a810c96 0x20021c5c08d1002 0x48a234c08d1502)) (q (w 0x1e7c55889e508f2 0x3e460084938c96 0x1d448a896708d2 0x254c1c58e291252) (w 0xf7a234c08d1002 0x31cc410832103c2 0x2214098884508d2 0xf7e04688010716)))) (q (q (q (w 0x2004193821b0799 0x1a1424943cd811a 0x31cc65380f301f2 0x24a403a83df079a) (w 0xd5c4a9838b1c52 0x2004451891512ce 0xec0178037011a 0x1114400435782ae)) (q (w 0x1e944ae438b811a 0x251c1c5808d1002 0x176a1e6c03706ae 0x3cc07c85650d0a) (w 0xcc47cd851d0742 0x1a6c36189830f12 0x36c43d087950f3a 0x270424e896d0c96))) (q (q (w 0x24544b383bd108a 0x1d42c28139110a 0x2821d0c08d1002 0x24a403a83a119be) (w 0xec451838b079a 0xd5c4a3813902ae 0x2860468801006e 0x25b43ec86e1018d)) (q (w 0x192c68b82fb0f42 0x234400888507b6 0x1bc56387a682af 0x86c0ab81f70fb2) (w 0x47c19083270626 0x4e40508c731042 0x228c0178357128e 0xbe01b808d1002))))) (q (q (q (q (w 0x2c12050cc6b18cd 0x1e8407c86c31802 0x1d4249864b1502 0xd5e2a2893882af) (w 0x2f021c5c6710b25 0x2a9c55543a18c5e 0xf7e1888e4e879b 0x11161fe8dbd0e79)) (q (w 0x171a234c0811b01 0x14762348145828a 0xf92212c7230849 0x171a1f2c37b0e32) (w 0x342a085c11d0216 0x1914157411d9802 0x17364c98c5c8b6f 0x34922edc54b14a1))) (q (q (w 0x19d40758caf0a42 0x8e46cd82b48d1b 0x1c8e1d282ad0c06 0x180c11c8c630569) (w 0x349211cc3a5055a 0xab60758605175a 0xad603680211269 0x359474183990b8d)) (q (w 0x1d566c485c68c0b 0x25ac3b8c2b50bb9 0xdec33a82ac8f4b 0x2c3d289430bba) (w 0x250a156c96b124a 0x10b422647718ee2 0x250c34685dc8f4b 0x1ddc0f78841136a)))) (q (q (q (w 0xab64b58925055a 0x18122eec77112d5 0x32bc692468d83ce 0x171c4f685790aee) (w 0x2c1fe800b1a52 0x25ac49285dd0eee 0x18142e687fc8f4f 0x1e9c42089250bba)) (q (w 0x1ea600582ad129e 0x308a429c6431421 0x214c71489350a8a 0x20744b583a70ac6) (w 0x253c2e687fd03e6 0x17743d388410f52 0x1dda156c925055a 0x58c0ad85c71a52))) (q (q (w 0x1dc40b287591946 0x3d3c56645dd92d6 0x24942ee800a8ee3 0x72a156c2ad11aa) (w 0x12c40e845dd8af2 0x13422744b183aa 0x16422747a780b6 0x58c0ad85c68f53)) (q (w 0xc0c2e1822690a7 0xcfc343823a844f 0x8ee7bc86491946 0x2fa41c783531ce5) (w 0xe3e3e78ffe86a7 0x1894352831106a5 0x13b433b810707aa 0x112430486268d0f)))))) (q (q (q (q (q (w 0x148430446a589da 0xf2c14d86250f9f 0x13b433b8f79075e 0xbc41ea87d48797) (w 0x1a1c13887ce85e3 0xf8c32484ed0c4a 0x19dc1e582f10cee 0x2a42178caa50c92)) (q (w 0xd4c11587bb0052 0x41c1c782f10536 0x89c0038aa50c92 0x16f4352429b8cee) (w 0xa6c1d583af1a2e 0x1fc214dc0070cee 0x41c5c942f18c86 0x404c438858286a7))) (q (q (w 0x13b421c8408871f 0xf3c6d743ab8006 0x166c0f78005175e 0x19dc6b184ab1376) (w 0xeac113800309da 0xc2de8d2c8007 0x41c14d8b9309da 0x190c4094003855a)) (q (w 0x134025833e800b 0xa6e2ba800a844f 0x190414d80370015 0xa6e1a981070652) (w 0xa6e14d81070b51 0x56c38983ef0899 0xfb4226435382c6 0x17644df800f0026)))) (q (q (q (w 0xd4e324844906a6 0xd4a1d5c4ed118a 0x374a1a9c4ed0b7a 0x13ec28c846d0ada) (w 0xebc2de83aa875f 0x19dc14d864906a6 0x234214dc003055a 0x17ac6584353820e)) (q (w 0x2a9411d827105fa 0x116c2768677020e 0x56c22e423b86a6 0x8ee1a9823b02c6) (w 0xe3a17ec643125d 0xa6c22d845f0476 0x1df415686770006 0x33940054003820e))) (q (q (w 0xa6e67d800a8477 0x2a1a9cc290015 0x2ec164438f9266 0xe3c3be42c9848e) (w 0x1dc47b943ab855a 0xabc2ba802e875f 0x170c1d7402f928e 0x101449c43af910a)) (q (w 0xde19483af006e 0x1d646da8c711945 0xdc41088850622 0x19040178c2919ee) (w 0xde00583ab055a 0x204a1d7c08d1001 0x24b21e5c5430a96 0xdc74c43cf8c86))))) (q (q (q (q (w 0xdec00f40038006 0x2c00180c9006f 0x153a001c3ab055a 0x2a4c49e437b9d7e) (w 0xf5641f893a8757 0x22ca202c0211275 0x44c01644099ca2 0x44e1b186ca805b)) (q (w 0x49c4ee895f15ad 0x29da21cc075129a 0x1e2a22ec56313d2 0x46c605445f8a96) (w 0x43419245199026 0x47c691454f862a 0xe4c17045758016 0x5160a2818085c3))) (q (q (w 0x7621c9c9ad1bfd 0x54c2e3458383d6 0x1016202892c8b37 0x171a2f5ca9b0015) (w 0x2e443aa46879b0e 0x295408883791d06 0x6f40df46a583e6 0xc86190800a837b)) (q (w 0x7946c18d770289 0x1b2e09c8d42828b 0x215a3b8c0091cf5 0x1df662381210066) (w 0x81631e850b0409 0x2ca285c2dd166d 0x2ce06e80d7051e 0x3ed2147c00f13e1)))) (q (q (q (w 0x4c147478b8272 0x1eee50e89fe851f 0x3b223e7c5fd1c89 0x8447147d590ce) (w 0x3c3b8485f91c2 0x2ef409a81408ee3 0x223e1c9870c90e3 0x158c1d38a970ed9)) (q (w 0x804306859c917f 0x231626781748c1b 0x3f62270c4e1051d 0x341a468c20f12ea) (w 0x43443c48eb8dd2 0x1462eb805090f3 0x5660ac815f0e79 0x3fc239ec6d71aa1))) (q (q (w 0x43a3dec7bd15c2 0x2a087c5010aee 0x33fc28648f586f2 0x253654e8b489267) (w 0x257e1148377063d 0xde418983ad1719 0xeb62fb88fe86f3 0x2ae24bac6411141)) (q (w 0x263e320898d8c86 0x283c22c4991912a 0x228c42480369327 0x225201bc00b12ea) (w 0x14144ba8ab91186 0x2a4ddc8a112eb 0x30046a4482f905e 0x329a4e3c0f91902))))))) (q (q (q (q (q (q (w 0x271e4e38a271e56 0x152c4e383531111 0x22340d483eb1a16 0x296c41384c71136) (w 0x1e7c4f287a10d86 0x22844dd88910c96 0x26ee58a85550abe 0x1cf24e3ce9d0015)) (q (w 0x77c16c873504e6 0x2ef2139c8490e86 0xa8e1e183c70546 0x9dc1ff88db0339) (w 0x2ef412481890032 0xe441ce833f03b6 0x1bd439b871b0546 0x222c8158c2f0dd2))) (q (q (w 0x1244232889b111a 0x1e5452287a10e2e 0x192c3cf89e51562 0x2c3a0c4c8071132) (w 0x1ef4139818903d6 0x105c21884a3095a 0x1e7c55881610396 0x13ec28285790c96)) (q (w 0x3746a8809c8313 0x19cc2f08624833b 0x209c2b18d151146 0x12ac251819d03d6) (w 0xdc233816b0862 0xcfc44441db860e 0x13ac10142738b9a 0x7ac0ec80dd0aee)))) (q (q (q (w 0x13c02c8273104e 0xc1c0ed825b086a 0xdc44884670f7a 0x27945588417100e) (w 0x2ae2139c64b0f3e 0x225458a86431a2a 0x1196325879f13ca 0x309c06e829519e9)) (q (w 0x35cc413888903d6 0x13c58b85631a16 0x9cc0ed8391086a 0x223440384652056) (w 0x27943d0869b1136 0x22443de830708ce 0x192c3cf8ab1006e 0x25a20edc8a1082e))) (q (q (w 0x2ac58580d5009e 0x25a40ce40d588ce 0x64c0e8419d88ce 0x80c3b68827138a) (w 0x16406e84b509d6 0x7dc06a819d009e 0x119c3de830703b6 0x5ac42480371122)) (q (w 0x1e7c4f28ab1082e 0x227a01bc8a10c96 0x105c44c803716ce 0x22843258795148a) (w 0x3362b180cc806f 0x222c325889b111a 0x334325419d806e 0x1bd433382a283b7))))) (q (q (q (q (w 0x3a7440341f7a056 0x127c005889303ee 0x226c44686430b6a 0x29143d08717082e) (w 0x192c3cf89e50f2a 0x22642aa88a31116 0x62412d41f7806e 0xe441bf8127067e)) (q (w 0x1bd464082a3194e 0x2234579853f1126 0x226421d84171136 0x1e5452287a10e2e) (w 0x263444a819d104e 0x1634686889f1d7e 0x27940fb858f096e 0xdc445864b0f3e))) (q (q (w 0x75a0c4c06300d6 0xf1c7ae83910952 0x35c16586d7015a 0x201c0ef8c1d01ba) (w 0x119c424805f0312 0x1ef43d087170876 0x67441384171562 0x227c4c688951146)) (q (w 0x7dc2c784b51a1a 0x222c325879f13ca 0x2cd44494037806e 0x5dc1fa80f10a0e) (w 0x7dc2c680370886 0x1b0c20b898d112a 0x1e7c4f28ab10f42 0x228201bc6410c96)))) (q (q (q (w 0xe4c3ca40d78f7e 0x676384800a8313 0xe2a08fc11f0015 0x15644bb41d789ce) (w 0x446088800a83ef 0x3d72139c0b90771 0xc54005437f8af2 0x1dac62f8658862b)) (q (w 0x5c435d86c3132a 0x318c30b438b95f6 0x408c1e343938bfe 0x1e743c487a10e2e) (w 0x259c03689308773 0x124620e8b8488cb 0x197c44982350669 0xf5433a88650016))) (q (q (w 0x145c325879518aa 0x12a601089b5106a 0x147c4c68f8d0d8d 0x194c0f784a9126a) (w 0xf544da88350272 0x24bc325879518aa 0xcd2254c5170042 0x12a442f8dff0b66)) (q (w 0x192c5c28795135a 0xcd6010892f0a2e 0x2a1c1c3830015 0xc7c005421f843e) (w 0xc8e191800a863f 0x2a254c9790015 0xddc005436b86d6 0x46608c800a86ef)))))) (q (q (q (q (q (w 0x2a192c3250015 0x46c0054327864e 0x426084800a8237 0x2a082c1050015) (w 0x454005410d821a 0x486090800a822b 0x2a111c2230015 0xc4c00543118622)) (q (w 0xdc61b8800a8627 0x2a1b9c3730015 0x8a40054225844a 0x8ae115800a8453) (w 0x2a1c3c3870015 0x27240054385870a 0x12b6511800a8957 0x2a273cac30015))) (q (q (w 0x2a44005450795a2 0x199e5c8800a8cbf 0x2a363cba10015 0x2b540054709968a) (w 0x1db6544800a8e7b 0x2a3decbc10015 0x2f2400547bf96aa 0x25e65e2800a91b7)) (q (w 0x2a4c6cba30015 0x30ac00549c99752 0x1ac6358800a93a3 0x2a4f3cc1f0015) (w 0x2e7c00548f991f2 0x2426484800a93d3 0x2a4f6cbfb0015 0x31d400549f19946)))) (q (q (q (w 0x285663e800a941f 0x2a50ecc6d0015 0x26dc0054847908e 0x288e639800a936f) (w 0x2a51bcc870015 0x2d0c0054a3f9a42 0x29566b2800a948f 0x2a52ccde90015)) (q (w 0x287c0054a7f9bba 0x2a266fc800a943f 0x2a077c0ef0015 0x17cc0054a8d9b6a) (w 0x2a465b7800a8be7 0x2a54bcd290015 0x22e4005457d8afa 0x2a6e74f800a9173))) (q (q (w 0x2a54ece830015 0x31340054a9f9aee 0x2a9e756800a954b 0x2a556cd270015) (w 0x3c640054ab99b3a 0x2b0e742800a9583 0x2a4b9c9730015 0x1724005496592ca)) (q (w 0x2b1e7be800a8b93 0x2a565cd530015 0x285c0054acd9f12 0x2b467b9800a942f) (w 0x2a56acf8d0015 0x335c0054ae39ace 0x2c0e733800a95e7 0x2a585cb790015))))) (q (q (q (q (w 0x27ec0054b0d9f96 0x2c3e7c0800a93f7 0x2a58ad0150015 0x3ec400543098612) (w 0x2afe55f800a962f 0x2a4d8c9b10015 0x3eac005413f827e 0x1dee3bd800a9637)) (q (w 0x2a3a3c7470015 0x214400548839106 0x127624e800a90a3 0x2a3adc75b0015) (w 0x196c00543fd87fa 0x26a64d4800a8cb7 0x2a50cca190015 0x22b400547598eb2))) (q (q (w 0x11f623e800a915b 0x2a208c4110015 0x1d0400545b98b72 0x3de07b800a8e83) (w 0x2a404c8090015 0x10dc00548b7916e 0x21f643e800a886f 0x2a590cb5b0015)) (q (w 0x107c0054a5d94ba 0x236046800a883f 0x2a592ccb30015 0x29d4005485790ae) (w 0x7760ee800a94eb 0x2a1aac3550015 0x181400543df87be 0xebe1d7800a8c0b)))) (q (q (q (w 0x2a1f2c3e50015 0x1a340054445888a 0xbe017800a8d1b 0x2a1d0c3a10015) (w 0x153c005430f861e 0x1a26344800a8a9f 0x2a28cc5190015 0x2bdc00544a5894a)) (q (w 0x1a96352800a95ef 0x2a0a2c1450015 0x1df40054205840a 0x21e643c800a8efb) (w 0x2a4afc95f0015 0x22a4495400b86f2 0x2cbe7ed894486f3 0x154425a81671451))) (q (q (w 0x165e2fb85970b3a 0x19d45d68875051d 0x1b401088349453 0x20d401088369663) (w 0x24bc010893c966f 0x135626a84e0927b 0xdc618983710649 0x2ab42dc863917b9)) (q (w 0x26a42268457009e 0x1444246860e889b 0x244c11581210072 0x1bd432340399352) (w 0x278c0fb902b0a7e 0x141448889631a2a 0x25444c1875f083a 0x115e64d892683ef))))))))) (q (q (q (q (q (q (q (q (w 0x2952089c35f0225 0x45c588448d83fe 0x260c35e8408822f 0x9e2204c70d0e22) (w 0x1cdc20483c30ff6 0x152429f855b0dea 0x1a145d883c489c3 0xe5413c86ed1a6e)) (q (w 0xf0c3fd82d715be 0x156c270875315de 0x144675f8c6489c3 0x2bbc4d6876b185e) (w 0xb5c3fd86b90d86 0xf1607983c48c1f 0x258c204860f1165 0x622204c3c51222))) (q (q (w 0xab4476460f8bee 0x1534299856a855b 0x191e19a83d68a67 0x7a3a9c9890641) (w 0x602459c98910ca 0x2954234851d0be6 0x11a64da883503ce 0x293416f8af71125)) (q (w 0x158c3e584cd125e 0x20d451e81fb074e 0x11a4495868d0c0a 0x11a649a83bd10ca) (w 0x722449cebf0e6d 0x20fc03687b7020e 0x243c46c483f8a2e 0x24e44a98845128e)))) (q (q (q (w 0x20b448781c893c7 0x33fa487c10711c2 0x7bc33a80eb10ea 0x232c41588c10942) (w 0x27c243ac90f1192 0x24ec41c88cd02c2 0xba43ac9e310ea 0x20fc017c8f10a2e)) (q (w 0x84207483f90ea 0xe94321883e881f 0xe961c8839d0752 0x12844d085d919fd) (w 0x7f454f43a989f6 0x21d63188322907f 0x49c0b980f10645 0x13ba0b9c5270ece))) (q (q (w 0x91c487c7bf1312 0x11f455c89f10682 0x251432488810eb2 0x11f646b83110a12) (w 0xc4442587bf10a1 0x1efe32488811596 0x251a0bfc15302fd 0x7ec1ed4a3d938e)) (q (w 0x32ac48d42ef85de 0xe3c2d44a4d85be 0xc9c10d8a4d1286 0x28f22d4c8e30232) (w 0x2ec17784870c82 0x16a43e681fb0e16 0x1d7413d8bdd128a 0x8ac114863d0626))))) (q (q (q (q (w 0x21a419383211432 0x238c54d88950232 0x121e320894485df 0x238c1778989128e) (w 0x16a61128b0a85df 0x17dc26682df140d 0x21a64fb828a8e17 0xcea145ca690515)) (q (w 0xcee1e182d70ff6 0x27de1c381110641 0x2512242c3150909 0xb6c6554a3d9c96) (w 0x2f740a5891b0f9a 0x86c115863d0eba 0x46419383211432 0x95a50cc94505de))) (q (q (w 0x273c16d87111516 0x60c0f2805f0f9a 0xd6c17781190302 0x86c1158a571432) (w 0x215c2874a19906e 0x36f250cc1191432 0x60a526c22510ae 0x15f43b48a4d14ae)) (q (w 0x1da608c8a19112a 0xd6c3b48a3d05dd 0xc8431e84aa85df 0x251445e811905de) (w 0x12760f7849c85df 0x1f5c4b782df16b9 0x258c4a2895b11ae 0x17ee16785fa8ed3)))) (q (q (q (w 0x311250cc53f1b65 0x135c3d24a3d89b2 0xfc4286400f801e 0xfc620389a90432) (w 0x3e00784e30575 0xaee58a8639136d 0xaec203800f07e1 0x1b2c465400f8b7a)) (q (w 0x3adc00742bb939a 0x13f43b8400f880e 0xf5474c43f189fe 0x6c602c81b089c7) (w 0x256a27ec07d1479 0x230c4a242e385c6 0x8d4654816e89ff 0x1d6419f46cb8272))) (q (q (w 0x235c5248da68ee3 0x256c3eb82df0d96 0x171c03e804b009a 0x25ac0788029173a) (w 0x3c02f8a590ffe 0x101c28a88c3128a 0x25ba365c4071352 0x15740998a0f0bb6)) (q (w 0x1e9642989f08bb7 0x1d7c1438adf0781 0x3cf453983c50d72 0xa1e4b189110ab6) (w 0x13543d381070071 0x1dc41438951159e 0x8ec40f88a1080e 0x10dc3d2894512b6)))))) (q (q (q (q (q (w 0x1b2c56687590622 0x3c4b58a590ffe 0x1ea401c42878432 0x101c56784d5020e) (w 0x1ae201cc6cb001e 0x176c07881711e7a 0x210c01c89510aba 0x251414381271f4e)) (q (w 0x207c4ad84370f4a 0x25ac11d83110eb2 0x86452c87ff001e 0x6a407986908073) (w 0x1ae43af899715be 0x3c171896a850f 0x296401c88d70ffe 0x1b2c10c8acd1142))) (q (q (w 0x2a5c08685c685c7 0x13fa1e0c00f1c52 0x8043b442e385c6 0x13fe46189110b2a) (w 0x2a2427f8551155d 0x256c11a8da70c6a 0x25142278139082e 0x254456788c309aa)) (q (w 0x228401c88d705c6 0x25ac2038219159a 0x1b2c52c87ff001e 0x8d41cd832c8073) (w 0x276c16e88d70272 0x256c317863d1142 0x113c6d3877d0b82 0x13544d48945089a)))) (q (q (q (w 0x101c10c8acf1186 0x29643ff800f12d6 0xb8e01c88ef0d96 0x3c45248af111ad) (w 0x16402d85150a1a 0x1ffc4618945080e 0x145202cc41714b2 0x101c10c8059155a)) (q (w 0x34442eb84b880b3 0xd9422f87830716 0x1d14034896f0a96 0x244410d85a310c2) (w 0x23bc16e895112c6 0x1a74143438b92d6 0x139c46b8139046a 0x25444b189110716))) (q (q (w 0x236c46b428792d6 0x2bec3b681270272 0xa1c3c1835b12de 0x207c4ad88a105ba) (w 0x18bc2e084b50076 0x113c48980f1023e 0x1454286877d08a6 0x230c4a280591352)) (q (w 0x1ffc20382190a0a 0xb8c4a886cb14b2 0xe4477800f12d6 0x49c29a81708073) (w 0x1f8c32587a10d86 0x165202cc4fb105e 0x2b8425a882703da 0x5c422184410262))))) (q (q (q (q (w 0x143c28680f107ea 0x105c32488891122 0x1b0c27d85270a52 0x192c3cf8ab10f42) (w 0x164461882f0fc6 0x15c42b6893280b3 0x1664c884fb00b2 0xc9201fc03f0d1d)) (q (w 0x15dc1bf42878452 0xdfe2b183a285c7 0xe2e32089c71145 0xef444f856f1419) (w 0xe8e32088a31312 0x201c44889bb1a19 0xe8c02c88970716 0x15440e588888747))) (q (q (w 0x343441382e5006e 0x31ea226c89b14b6 0x5d40e582950aa2 0x222436189e5104e) (w 0xdc3d0879f019a 0x223444d864b05ca 0x1ad4022899a88bf 0x3e4079845f02da)) (q (w 0xb943cf8ab101e2 0x225427d838b100e 0x222c32580cd131e 0x225c448889b0746) (w 0x9ea22fc88d00b2 0x198c13c864f04fa 0x91c44c876d0546 0x2a437a8735193e)))) (q (q (q (w 0x179c07084b7087e 0xb8c35a858f09d6 0x1ac57080630aa2 0x72c0b08ca700be) (w 0x30bc22f81772056 0x1b0c52289e5104e 0x1e7c06688890e2e 0xb9401b87a10f2a)) (q (w 0x222c226889f0c96 0x2234424889b0746 0x228c4c7889509f6 0x16444b88910c82) (w 0x1f8a01bc38b100e 0x263c44a8037105e 0x131c722403792ea 0x2a6761899880b3))) (q (q (w 0xde06b80371141 0x35e053811b037d 0x37a151c4c70c25 0x1e40bf42e38062) (w 0x1e544d6839282ff 0x394a1c5c79d0f12 0x2b14101405580aa 0x80e31a85250b26)) (q (w 0x34221c9c649095d 0x32642d543a38986 0x11361158324887f 0x298a22fc2790785) (w 0x193c00544af9c0e 0x19d42cb892e8017 0x2cdc2ea83a703fe 0x135432680b10cba))))))) (q (q (q (q (q (q (w 0xef4501859d055a 0x17c40ff843b0cea 0x1b43ff40b194b2 0x2c605887f3109a) (w 0x230c25cc5a70fe1 0x7e2058c0b10906 0x7e633a85ed0a42 0x19d427fc9890cc9)) (q (w 0xcd445e41f983f2 0x7e444381f90162 0x2624203822c8163 0x1eb2058c0b10cea) (w 0x4641bc41f98ada 0x17c406488ad15c6 0xda116c48303fe 0xde63f88919160a))) (q (q (w 0xde456a82011189 0x24dc1168c770fe2 0x22b441a43798162 0x1fc443283790262) (w 0x26245144379845a 0x7bc33a8a1f0c9a 0x14864c48675141a 0x2c5a292c9891c6d)) (q (w 0xe9c67545358cea 0x1fcc41b80750576 0x8b405883291236 0x1b45dd42bb8a42) (w 0x148429a80370576 0xb141f642bb86f2 0x12847878ccf07fa 0x18d429281650576)))) (q (q (q (w 0x19d41bc8a1f0c56 0x15c410142bb9312 0x17b414742038c56 0xde64c486750cca) (w 0xfbc3b9863f0df9 0xb14004801308da 0x18d410183790bce 0xca450f86650c56)) (q (w 0x3ac11689890162 0xc543a940098cea 0x2c611183268027 0x116c6ac80c304f5) (w 0x242f882ba8187 0x841cd81c88013 0x100449a42038012 0x80c1e1835b1c6e))) (q (q (w 0x1e843ca87170756 0x2403681c90c96 0x4e42a942038042 0x14543e383a08577) (w 0xf7c08c84ab0066 0xdb61b683408067 0xde639b84d30cd9 0x145c32b806d1099)) (q (w 0xf7e5de845e8743 0x58c12383b71c99 0xff63f0875887df 0xda200c6410ffd) (w 0x1cc4ab445b95a2 0x110400d803e88bf 0x4d433f401b888e 0xd5c410403f8256))))) (q (q (q (q (w 0x190c46443578796 0x1f2c01087cc8797 0x11602286b4888f 0x148603a8b3b10ed) (w 0x40ac0358c010245 0x1b044f2817702e2 0x2408388ca8247 0x16cc7fd86be8a4b)) (q (w 0x1d456d8b3d02ee 0x59c335453585ba 0x836106833082cf 0x17dc44745538bee) (w 0x1f3452089ce8adf 0xd6c725883703da 0x25122c9c671141a 0x176e7548597917a))) (q (q (w 0x238c1108593006d 0x176c45e89450a4a 0x20bc1774221928a 0x176e13580368b27) (w 0xc9c4c48e9b0119 0x2322f8c1150456 0x254231fc9890c8a 0x190449b46578c86)) (q (w 0x19b6247808c8cbb 0x4542f881ff15c6 0x2322f8c593000e 0x7fc2418a9d1162) (w 0x1a7647a83268d23 0x164c2f88691079d 0x17c4348895105de 0x1d643d245f185de)))) (q (q (q (w 0x1b2e37e8a1e8d23 0x24b2040c081157d 0x2322c9c5930cae 0x1d4e4c487358c82) (w 0x14aa3b4c21b063d 0x89401b47738c72 0x19dc2c0859c8efb 0x132c5748a068b03)) (q (w 0x249c01b896b05be 0x235c42183a70b02 0x15cc2b680790fae 0x54403f8eb10aa2) (w 0x7fc1cc8153030a 0x164c241808d0c82 0x1a720a8c2ef0be2 0xc5419144838222))) (q (q (w 0x7622c0c1050997 0x74e05c81d307a2 0x1b2a1e8c1e71e39 0x7740aa89f107a6) (w 0x19240648989143a 0xf4e33983e483bb 0xf9646a89051081 0x74a2c9c17f116d)) (q (w 0x41400941d383f6 0x17c61158a748027 0xf4c00989890d0e 0x22da343c0c903f6) (w 0x2f7c61c469d8222 0x1a740a9817f02fa 0x86c32587a10dc2 0x4440f98b0b126a)))))) (q (q (q (q (q (w 0x5fe4c48037138e 0x1b845588b971909 0x1e843cf871d0abe 0x131c32584931a1a) (w 0x24bc2b1870a8927 0xd4c4f888350722 0x2f7c03984931192 0x24d4498803b0f96)) (q (w 0x20bc48c88130d0e 0xdc0b587eb02a6 0x1904046864302fe 0xc9a0bfc2ef02a2) (w 0x5fc2f985c70456 0x190404680131312 0x2344c484f50c86 0x7c234417f8c82))) (q (q (w 0x20bc06481dd1192 0xf4c302401f9312 0xbbc0bf801f0192 0x7e3218641011a) (w 0x7c3208b0d0119 0x171c0a988628193 0x5fe00989890162 0x20d42638b9911fd)) (q (w 0x166c6f74353926a 0x2042e340b18162 0x4c4c480b1022a 0x28141a98a088103) (w 0x29fc058ca9b0c86 0x2044c481e703ba 0x2634414829e83bb 0x594427821f0bde)))) (q (q (q (w 0x19bc4fe43539312 0x54c42880b106a6 0x7740bf81150b8e 0x59454d80130102) (w 0xbbc00f80c90e6a 0x59457b401f82a2 0x2c603f85c68103 0x79c43982bf0549)) (q (w 0x235c44189051086 0x89433c87bf1ce2 0x5942c286530afa 0x3261778151003e) (w 0x27f41a983ad1085 0x2a6c0b2866f12b6 0x235c4b58927098e 0x204064808d0f7e))) (q (q (w 0x2061778151003e 0x24dc2a285a9103d 0x1a941ab40c99536 0x7c17780810192) (w 0x11f2040c1511536 0x9aa064c545120a 0x15f411285bf1ce2 0x20600f80810606)) (q (w 0x79c40f80c91085 0xc1438c83d314be 0x6d20bfc881077a 0x13c297857f033e) (w 0x5f4114863d0626 0x120c4fd89f70b26 0x1614064881f0222 0x17c4009891302a6))))) (q (q (q (q (w 0x20bc49b817f12d6 0x32440f419f9086 0x24dc421819f03e6 0x2942ef40c9905e) (w 0x35ec34c80d10bfe 0x29626382df00e6 0x2fb405286870fad 0x1d9435689ad0f12)) (q (w 0x1624237876b0ebe 0x274432985511892 0x207c49384c70382 0x67e0e98a46814b) (w 0x10a406786a70e4d 0x17f42fb85ff0d5a 0x16446c28a7d0ed6 0x67c3eb82df00e6))) (q (q (w 0x161440f8545014a 0x7040a9803b1102 0x1a34493896b098e 0x2960a8801f05de) (w 0x1240ec8e011891 0xc3c1e889e90cb6 0x3240f380a50222 0x4c489815302fe)) (q (w 0x2204040803702a2 0xbbc41789370be2 0x20bc5d94013803e 0x2a744894081811a) (w 0x4c04040a58732 0x202009c01f05de 0x7c17780131312 0x7e0aa88da8027)))) (q (q (q (w 0x2060a481531225 0x152c2ad8f5314a1 0x4c0f38a0b103e 0x19144c4896f11ea) (w 0xc82064c98912de 0x150c6e641498c6e 0x103c4a888d71086 0x24b42ae883482a3)) (q (w 0x4f4529891882ff 0x1b415a88c908d2 0x4c28b83d51662 0x6d61ec895a833f) (w 0x6d40e9ca59124d 0x283c0cf893712a2 0x25ac0468013081e 0x2342078a0f033e))) (q (q (w 0x152c1f2419f8026 0x20ea0eec94f103a 0x207a112c8cf16ca 0x1ecc4f2886b0a96) (w 0x89600983d9044a 0x8940a881d3126d 0x67c0ee89510026 0x5460cf8641143a)) (q (w 0x7cc25285f10ea9 0x22a4464415182a2 0x6044f68320833f 0x7fc00985171b12) (w 0xac2e3415182a2 0xc8418a8d89030e 0x546193815103ce 0x22c20eec6291071)))))))) (q (q (q (q (q (q (q (w 0xf4c0468d89094a 0xc9c01581510426 0x152c482402b830e 0x89646b8843103e) (w 0x79c0f981dd0c82 0xae18880130056 0x2e520eec643165d 0x524015808d0ce6)) (q (w 0x2542015c32102a2 0xc4c1904149844a 0xac0ff8677087a 0x27ba015c32702a2) (w 0x262433641518cee 0xac0a885c7108e 0x5460ff8d89091a 0x143c0ee819f0025))) (q (q (w 0x4c28b816901da 0x3b60ff81811b12 0x376c18381cf07c5 0x7fc0c080ed028a) (w 0x73e28b81dc81db 0x3a1c1aa8d890135 0x142432e409b83fe 0x234076809b8136)) (q (w 0x4c0a8802b1312 0x23404d801281db 0x26e0a8802b1312 0x24220a2c6770289) (w 0x67c743808500f2 0x59404d8145039e 0x1e600980ed0cee 0x3a1c55383550161)))) (q (q (q (w 0x2c60e7865c8137 0x19dc04d837d0cb9 0xac4c4808d0026 0x22047ad409b80f2) (w 0x190c1b58377039e 0x2a9c32e40ed8026 0x84c12e8be302d2 0xa920a2c3770a2e)) (q (w 0x2c20a8c89d10ba 0x4c28b8169154e 0x26ba058c989011a 0x2c40e089c50eb6) (w 0x5140a8825f07c6 0x36240c3818114ba 0x262404683770026 0x1e404d80ed03fe))) (q (q (w 0x18fc01540798056 0x2c606489508137 0x2c2064c5090025 0xac4c4808d0c82) (w 0x3c48e40ed80f2 0x1d4c0154145925a 0x23447a814902a3 0x3b403c802b1312)) (q (w 0x3b652a851c80f3 0x26e0a8809b126d 0x29ba0a4c15103a6 0x145c0588abd03ee) (w 0x256c20e88f5103e 0x5240a8802b0136 0x26e0a889510026 0x7fc56187ed0301))))) (q (q (q (q (w 0x23432080790136 0x1cd2015c02b1312 0x8b439a4079820e 0x46432180791192) (w 0x191450540798056 0x46403c8887011a 0x1e600985170056 0xac08c84691191)) (q (w 0xcf43b8409b8c16 0x26c2ad8faf1692 0x3ec2fb8509125a 0x41408c8111022a) (w 0x4c0b5890d0056 0x22cc39a409b80f2 0x26c15680c91416 0x10ec0158119077a))) (q (q (w 0x1f2c7868d568137 0x190404683d303f6 0x282c1ec855b1422 0x26c502816b121a) (w 0x1e40158119125a 0x4e00985090026 0x24ba03cc07f006d 0xac08c80c90026)) (q (w 0xae52c88c68027 0xda03fc5e50c49 0x15dc763409b84ce 0x1644b540b18af2) (w 0x3261d28f9280b3 0xdb207dc4750bbd 0x17ac014876d0482 0x456111831111f2)))) (q (q (q (w 0x1f2a0a4c6431069 0x367a0a8c7d70c86 0x197c39e821b076a 0x1b400241698622) (w 0x4240dc4005902a 0x2e40e84109831e 0x214c6ad84a88303 0x19243058825022a)) (q (w 0xe4442984a8830f 0xb741ad83c70bd6 0x20ec0c380371602 0x192c3d087950e2e) (w 0x210c324860b0622 0x2cc44214187908a 0x61e4228187106e 0x2a04419800f0291))) (q (q (w 0x61c4208843006e 0x58c0ad88308293 0x52407887bd12f2 0x20dc32483bd0622) (w 0x52642288431662 0x56c46d876d15a1 0x52442581151062 0x210c59888370c92)) (q (w 0x4561888845104a 0x52627685bd130d 0x28ba0c3cdf311e5 0x1b43db419f8ce2) (w 0xc3446441cf9196 0x74e5fb866283a3 0x1d320eec1f11b21 0x171c2f085bd087e)))))) (q (q (q (q (q (w 0x15c423641e787e6 0x326420681730ada 0x7ce458873e82e7 0x386c0f941e783ce) (w 0x7ce64c83f30b8e 0x1e8420b86c302e5 0x1d41fa864b0ba2 0x7cc48685bf006e)) (q (w 0x1ce42e3891307da 0x5ce489879b03ce 0xfb40b988d30eb9 0x2154617833a82e7) (w 0xd6c1c38989002a 0x2ac44f2832508f2 0x1e7c20d80f10e2e 0x192c2e88a810f42))) (q (q (w 0x24343bf803700ea 0x1ce432088851b76 0x1e4448984510432 0x32641f6821702e6) (w 0xfcc39985c707ea 0x3a9439f88dd07ce 0x5ce2e18036802b 0x13520f3c40f08c9)) (q (w 0xc6c1b741f389da 0x7ee51f851883ef 0x385a087c651021d 0x15cc05841ff8af2) (w 0x84e0ef84148163 0x28ca10bcb7b081d 0x5942dc42198622 0x8b62ac841882cb)))) (q (q (q (w 0xca12ec0eb0c19 0xbd401b40338026 0x99e17b803684bf 0xda135c2f9006d) (w 0xba401b421f843e 0xba61808036857f 0xda17ac303006d 0x170401b42f78b7e)) (q (w 0xbb6176803685f3 0xda175c2eb006d 0x25401b40918122 0x25e04b8036812b) (w 0xda045c08b006d 0x1ec01b4087810e 0x20e041803680f7 0xda111c223006d))) (q (q (w 0x90c01b42418482 0x23e04780368487 0xda122c245006d 0x98401b426384c6) (w 0xde132803684c3 0x27a124c24d0491 0x9342e2409f849a 0x276126809c84cb)) (q (w 0x1142126c60b0565 0x1d642544015802a 0xc0629e85568567 0x16b200ac8b10029) (w 0x296447043038efa 0xc44184430791be 0xc3617b83028613 0x80e28b820307a9))))) (q (q (q (q (w 0x16ac201862d1895 0x16c42058c610b62 0xc6e2b18e04861f 0x9ae13582ed04f5) (w 0xae612082b9067d 0x1152182c3051419 0x7e20b9c09702e6 0x15cc41a41f98ae2)) (q (w 0x10342d843219256 0x3da45a3433d8bc6 0x109a1a9c9270fae 0x2cfc12b8237004a) (w 0x10745388a8b1ada 0xd5653c849b00ea 0x1f5c1a98dcf035d 0xb2c4dc8842835f))) (q (q (w 0x89c19f82611f4e 0x12406d433f848a 0x1b448c404981be 0x246048818481b7) (w 0x34ca0c2c1070fcd 0xda1abc07505ba 0x4c4106436b8596 0x119c0ec420d874e)) (q (w 0x13c6ca436d8a4e 0x3f5c04d436f8096 0x402400a437d8bb6 0x7540ec818f0322) (w 0xf464c58ef48733 0x2dac30b84c10ef1 0x1df432f43d38bee 0x254428b84e287c7)))) (q (q (q (w 0xb4c7a1832e87cb 0xf9e2518598865f 0x8621f6cfc30a5d 0x8661bb82a50482) (w 0x13413d821f0bb5 0x33fc59a43778486 0x90c1b7826087e7 0x18dc18980150536)) (q (w 0x2b04193831f0242 0xdbe17a89890a9e 0x300a1f3c3e707d9 0x24021f6c795148a) (w 0x41c46344038ae2 0x41c46444158012 0x16c220cc8e10012 0x52213c2f70efa))) (q (q (w 0x262214ca430b3e 0xddc131443d8486 0x11467ee8618887f 0x11420f7c1ef151d) (w 0xa7a228cb75032a 0x99e10f80ab04ce 0x87e2f7821f0b55 0xa4614882970bb5)) (q (w 0x51e0a381050f79 0xa5e122807b04c1 0x107a211c4231241 0x24ea20fc24502c6) (w 0x9c22c446587ca 0x11a614085ce804f 0x52236c77d04c1 0xbb421f85db0116))))))) (q (q (q (q (q (q (w 0xbdc0888af306e2 0xa3a237c77d0b02 0x12406e80ad017a 0x13a426e828e8093) (w 0x8bc5dc40bd8092 0x1c006801481bb 0x61440040078022 0x4625d8560801b)) (q (w 0x3d920c2c5ef04cd 0x8bc1b542678816 0xdae17685da851f 0x3b60f480ed1385) (w 0x7a619c835104c1 0x16e04d805b06f9 0x25617480950bb5 0x19219cc313063d))) (q (q (w 0x9d455b4065846e 0x9d61608248846f 0x219c0088c351169 0x46c5e883248023) (w 0x11f670885c688f3 0x22da143c383050d 0x17bc56c43839012 0x99a241c3870452)) (q (w 0xe0a044c22b0112 0x7ec226426791ea 0x1236188816310a6 0x24b448c8ced0e09) (w 0x1b4c35744938fe2 0xfe551803f02da 0x12a213ac05304e9 0x315c37644a382aa)))) (q (q (q (w 0x1a2c07e8f3689ab 0x38aa07ec32902f6 0x1c40a144dd82be 0x1ec04385c68287) (w 0x13a66cd8bbc89c7 0x13b63be82f7006d 0x10d412d804f08d9 0xbe411185da809f)) (q (w 0x1a540a0408f811e 0xc8c1118c7084b7 0x107c18886890f7a 0x35606a81ca8447) (w 0xa141558a870db1 0x3cb41e38b1d069a 0x2a0416e8c17167e 0x714072818a8557))) (q (q (w 0x37fc23041c5838e 0x40e470d41c78b96 0x10d62638f46869b 0x30445385790ea1) (w 0x1c0ef816109be 0x2d6423f8a1288db 0x13d60c884b088ff 0x1c5435e89e504d1)) (q (w 0x157c3e742698e22 0x8de78d82368a33 0x1ed415386d10389 0x9b4301847f146a) (w 0x12dc3008e44838b 0x1dd424f426d8abe 0x132453d42a78ed6 0x127e49387d71ed2))))) (q (q (q (q (w 0x163c3af89ad1e75 0x1c5225bc4b70abe 0x298a28eca630246 0x288453145578ade) (w 0x9ec18b83428ab3 0x5218bc007076a 0x131c12c456192c2 0x63c00a425985ba)) (q (w 0x2b410980af0376 0x30740ef87ad0bce 0x7c453240af89e2 0x6161c48184831f) (w 0x14042bb80d505b1 0x115a06ac00703be 0x18620ddc3c715f2 0x19c40eb80eb0806))) (q (q (w 0x2460fe809081d7 0x3dba0ebc55712b5 0x17dc0b341f185d6 0x1b0c4f2801082cf) (w 0x52008c7b50f66 0x22fc42141fd89ba 0x42e08585608427 0xb6614a8c0102e9)) (q (w 0x249c3eb8f691009 0x2408388d685d7 0x15b42b884888713 0x14a429b87ac8807) (w 0x7dc00a44899342 0xfec0358bfc83ef 0x279425f859087f7 0x2aa460087151a16)))) (q (q (q (w 0x13761cd8e090786 0x192423688590c31 0x6547ab859c8a03 0x9d472641958402) (w 0x9d623381cb0c7a 0x119e29685d90c31 0x271213dc00704f5 0x1c283452d800e)) (q (w 0xa9600382a48a0f 0xbea29bc0070ed9 0x1c23142fb800e 0xa6e003829a88c7) (w 0x1eaa2abc007137d 0x1c66e4561800e 0x15be0038aac8adb 0xed22b8c00712e5))) (q (q (w 0x1c39243b5800e 0x15fe0038b1a8afb 0x1c4a224c0070891 0x1c3ac4589800e) (w 0x4a600381288b27 0x1c62245c0070915 0x1c1a84599800e 0x166e00389da86a3)) (q (w 0x24222cec0070dad 0x1c24e45a9800e 0xb6003802c893b 0x286a2d6c0070ee1) (w 0x1c15945b9800e 0x30e00380c28567 0x5a2019c0070065 0x1c1cc4169800e)))))) (q (w 0x11be003846e8733 0x7a22dfc0070d21 0x1c13541e9800e 0x10fe003843e84d7) (w 0x8621b7c00706dd 0x219800e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25389877308237277976117252),(1,869295341517537352),(2,1139528363938881564),(3,163),(4,139103321989175),(5,1139516821147476125),(6,8301904111468586385432),(7,16174981321),(8,7768442684687581539294152189272089),(9,1581209),(10,9798992004),(11,299613529804854490137140461593),(12,15975150599754777567237),(13,1012734087004457316413960527890),(15,1108003718115483801),(16,16979255381),(19,2292174755704676234238833057022001),(21,959366786456289334),(22,123709353599129),(23,1134975283939172416),(24,116561655931021),(25,14295687321),(27,8560081975006121230376),(28,14295834744),(31,732880452562295280706835898389),(32,210014103412795),(33,1261048030455603207),(34,212947147625596995554257289220),(35,129659876868988179732037639),(36,4868318109604165922084120947654791),(39,927851487757205544),(40,20771479616327491572077829284180713516),(42,1441218405574623277),(44,72539976890904732408291390),(45,8560185566593643773992),(48,3800452665380647936007),(50,10920936402533069692935),(54,139102516093015),(59,178283314408939000453610389508),(60,84121834545192),(61,79723788034088),(63,9445818464105330507949),(64,968358042658701432),(65,110510113611816),(67,79723788017704),(68,905309846697549957),(69,84121834528808),(70,16912687228),(71,110512730841128),(72,1013394038865403944),(74,8560194579840212541480),(75,110511187370024),(77,1044926384022028328),(78,7379382251952721133609),(79,900803498022608937),(80,51509856729003732233087007804929392656),(82,7933005263191407624312),(84,508963387104280636),(87,42041723959788928522016622960943702136),(88,1004420928095117408),(89,515044717463179285298995593348),(94,4868335443787030466444542472159367),(97,515045625116864774940935815313),(99,10920981420936351916049),(100,14093870985195928944687),(101,68009715161149554038136982),(102,13909322466468246855711),(106,542282724349322731707281154193),(107,846764701413154949),(109,9334953287748799856712),(110,13208620918393862283337),(115,954846144130785364),(116,29319919527911915526496276),(117,1139543211977195735),(118,8855450575808333291656),(119,118207836004499),(123,117107988676632),(125,4575283467173465800748),(126,122414069795498687861932036),(127,4169401060404111065105),(128,36271353648642479012372521),(129,1261054627659587589),(130,10268876947),(131,139103321989303),(132,846764701547470995),(133,8855405546408995078278),(134,14295408787),(135,120410953179295),(136,10537345173),(137,15089999660526313381934),(138,6752219967892903673881),(139,14295441541),(140,14295441557),(141,10537312389),(142,2150175607069490846926199471661060),(143,14295474325),(144,14295408773),(145,8701416192574039760048982419775508),(148,7121240437007643189388),(157,463910897484767239),(159,140754468323493),(160,1002816059322052934992117514246),(161,18610672720312785016853357644136726537),(162,1085490661941739592),(163,1107991073731584147),(164,1139543212849635529),(165,716156463324733575),(168,14228258832),(171,2454434034649325269473229829021721),(172,7932964730244871258176),(178,8855482114753244053638),(179,508966138433634366),(180,89467262875968350680588296),(185,8892267502764704342056),(188,1139535514053419196),(189,1491011),(191,8265096195010676318292),(192,57429880105955486069825671),(194,1139505824017817640),(195,109959283499049),(196,207265324343351),(199,7416298266895443984529),(202,9445746393865901973624),(203,7647077554179324191286885519400968),(205,2150158270771006118226982751887364),(206,14430150813),(207,1139543211977056444),(211,47833118375967),(212,1585329197751574557),(213,29319587378408007435190284),(214,1477232909882040388),(215,495219541471385759545393905689),(216,9076694405056833142919),(217,62870636581021727692275848),(218,540494084201701449),(219,8080394567646874599564),(221,495212285887096527985060290580),(222,539800194736035733280776142988),(225,3468267139272943026198),(226,211027136001348743023440463666500318997117475177619484),(227,210013902258241),(228,9335016377178527531072),(229,8191322758108935544991),(230,210014774894654),(231,1139528365683712054),(232,14228570166),(233,1139540461251690660),(235,540494082053996599),(237,4464589500728956428319),(238,707149264204210309),(243,68177841971287),(244,57733181580107307199561768),(247,1153045214094958751),(248,52896408282395678191190056),(249,123709689569481),(251,9334921798840124227716),(252,1013432526134935672),(253,81922609545244),(254,609133602644441528596545290372),(255,118211392823431),(257,9334597489634342150199),(258,1067470223836750012),(262,60476830769177),(263,1261030437329993745),(264,8560307180278673342613),(265,711634718332420151),(266,1013428127148531857),(267,1585320401457307733),(268,1107991623890296872),(270,732948758642004450779473174532),(271,1139538264241578024),(272,1139543211977130070),(273,623996136670797282224538353704),(274,6715326497341697884257),(275,104465886683271),(276,1417381),(277,1351813),(278,436896997912944648),(283,500916249433740747568559602055239384383534),(284,15681453008141989371951),(285,117110941868189),(286,495452588222111785),(287,168797668231353639991157475904853425307652),(288,100617059360808),(289,96218475716648),(290,100616522227752),(292,95668719894569),(293,100067236438153),(294,111233277801785854546747409),(295,4169428083101386858537),(300,34155954870293304154005545),(301,8215069172473625899897688332378118),(302,77380587521265690825859156),(303,106114751766568),(304,792724804889280552),(305,1044931881714614312),(306,131957033336873),(307,1080970023978188913),(308,794789545334485120562950823961),(309,132503634845736),(310,463924093235306558),(311,37480611392548597035008028),(313,4503170355998412080672933300805767),(314,4503227306680865115360117824544809),(316,1819512527936544812),(317,12483674284),(321,61146779990770190921103793021832724496),(323,97868145991828),(325,292764215100620817),(327,8560027915310200061991),(328,1067480666646577192),(329,8338811121962176454804),(330,14647043593583743614985),(331,6752301054681798467624),(333,9445872513900143394990),(334,8301967165713808564359),(337,13577312605488510935113),(338,12953559214),(339,237501424607311),(340,99135496259598196402364441),(341,29233333421622883981589499376095162668752887234566),(342,131948912115776),(343,16913170556),(344,9961593115210722435078),(345,135252883726486),(346,1139542655241158743),(348,824256050333138984),(349,3800421132488285806617),(351,106114751782952),(354,9076811512392852275335),(355,544997681681326121),(356,71938096854073946101915783),(363,175926222905385),(364,983009018693486864887382687748),(368,562985691509088278),(369,524949448179206132652487876744),(370,36573917189971060633870361),(372,106114751537192),(373,60451604183509974993387545),(374,132503030849576),(375,14362550358),(376,116558434082840),(378,132504104607784),(379,16175145000),(380,15638011944),(381,106115355779217),(382,14228070502),(384,1585335794821455903),(385,127558517030952),(386,1139543209493332032),(387,864775246732394560),(388,117110606323865),(389,2150098845719558013830939430526982),(390,132506319355944),(391,584377824173282956373300338808),(392,1499315),(393,1532083),(394,1466515),(395,9076622338665963839638),(397,436899745752342559),(398,1720437186975457367),(399,12617924772),(400,8302039252440206442526),(401,11946721428),(402,103366039732372),(403,12617810068),(405,124825649622825273462874167),(406,2398355982998929981462),(407,1000349247404609903721594560550),(409,4169428084752466444350),(410,9335007330944328065049),(411,122113314206249757130063927),(412,12617998500),(413,53171269989667405922270528088012300317),(414,1085495067840979108),(415,2118819907804907691140859111506422713775783976),(419,1589797059492626440),(420,7822243730107432730708),(422,9335137998565172281508),(424,12819341489),(425,99139296554613400769445913),(426,8539149485082681995240049668857881),(427,279805581411868421654376161305),(428,1139543211977023664),(435,14020088508101261893661),(437,8892375574859828232232),(438,67103315989388004120846486),(439,633901773564504360602482016296),(440,102815344337044),(441,16980091067),(442,4612122915425703157785),(443,70124560519169266597027880),(444,3657474676673621053970172656489349105731518480),(445,479138177808791629520348145696749822427164),(446,8560108995502494761000),(447,210013230948383),(448,22065183851956492959006737),(449,1080967275199119473),(450,16980091053),(451,16980091037),(452,139103321989240),(453,207265525792815),(455,16980517057),(457,886432171444276624987261878375),(459,122113314206249757130022941),(460,549702807765541161659186462852),(464,83571004596248),(465,122407908677576755488890946),(466,558512880690389039),(468,1108009217821417622),(469,139102583201894),(470,4169428084751660933151),(471,16912449560),(472,51681207705622),(474,105015642783903),(476,13909353990567066345520),(480,118211795820678),(482,423386195674996755),(485,116560447348790),(486,34155733486834876093546556),(487,123159530381408),(488,1860043275114045481),(489,61147003104702564999823967235764256812),(490,1139533865389334624),(491,138552693170260),(492,508963389251969097),(495,122113314174702018474901533),(496,11990775497364351410180),(497,12282134568),(498,15033172055),(499,42540285934638239735802494555430191254),(500,32039854985043498058162180),(501,66526963794000),(502,1697917539570868265),(503,7932924208295196221575),(504,117112150016204),(505,981902930562629780),(509,3579051196402100281349),(510,869299743725125656),(511,99143871076901861686575108),(512,10201571352),(513,123710025162965),(514,1139533865390080096),(516,8052413747579061154962553893527577),(519,8322211925),(520,129757540360325),(522,1139534414206214216),(524,1139534415010627648),(527,118209782013992),(529,1657456617690325089),(530,14942250052158476574726),(531,132506990444584),(532,8892344071655152361618),(537,117661570236615),(538,111225344832630635264221225),(539,14295646341),(540,609131486839280785675740586009),(542,495228912380657396922425835560),(543,8560127016499953066024),(546,959382182236831808),(547,1139528367697166352),(548,8560302678328783478967),(549,7896161272852541333529),(550,103366039601285),(552,1153054010859249824),(555,10331077467176272338964),(556,15053020595190753755202),(557,12617965608),(558,436893148682518559),(559,2693517402824985853969),(560,7181353014),(561,113809252466820),(562,15034138720),(563,9076811512392449597590),(564,1657386790648520749),(565,3800466176181140906009),(566,72845713664078841734471825),(567,132501688492072),(569,1585320400853246025),(572,846774597219229829),(574,74357793343372403699499140),(575,519969071015459071414569056472053036974111),(576,126034501605920164077404172),(577,1139507474359099537),(578,7859029134062751219859),(579,14362320982),(580,74356870952119471688564856),(581,58337201659966613343051918),(582,72543482123606790983286812),(583,1736829),(584,4464575984432985858073),(585,446487688287380552016400161017108548452393),(586,74356870952117272933744774),(587,1139543211976630417),(589,99135717629532080812924953),(590,132506252222623),(591,532378599571954211017546514457),(592,14430150852),(593,1108003718585311385),(594,12617719955),(595,945875654325134669166414045189),(596,135252682399894),(597,14295908505),(598,140754468946077),(599,240186059804080545189710766105),(600,7637807818416556556438),(603,56631359037513),(604,14228324376),(606,1585320401457242129),(613,11007066259),(615,7822320286348798533641),(616,2271892346101135253292025345753104),(617,2271892347914856037619194541916176),(618,46525129998359798723265975957856706585),(622,17614238565684722087987488690446475268),(624,17614238568164833406926900441416704025),(625,1080944184649654312),(627,12617965732),(628,8194979876983737725385889164959773),(630,1085464278360719400),(631,16912416853),(634,62568921770066171340759190),(635,1720437186572705854),(636,8855446084306689687696),(638,932355636938809479),(639,140754468831425),(640,596752086225453407046535921809),(641,122060220588179),(643,12685000861),(644,712789),(645,11806479219254303727645),(648,520009944837184115238220122572245734637612),(652,508960089576169534),(653,53171412006152339592386521244270780445),(654,17614238518640884938042703747144163348),(655,508963386433019926),(656,31132533327431984753090580),(658,1139534415145738326),(659,122060220711062),(662,106115691282591),(665,20771337607270500553677534112361201693),(666,279805582297348167637781389332),(667,16980091054),(668,4575296993365510701100),(679,117110606168211),(681,508963386902896662),(683,981902929958609095),(684,51681409073207),(688,7121298999747663880337),(693,2150173131189928875084353894891550),(694,1139540459775164573),(695,117111344242822),(696,1139548706716352662),(698,117110941712541),(702,67102135271649454511538321),(703,140754468872366),(704,11007107219),(705,67102504287595721525436558),(708,968382234062151812),(709,463906499774046249),(713,12953575607),(715,14363033686),(716,139104395731121),(717,9076694401208206639236),(718,132503634845841),(719,1013428127148482695),(723,10201243672),(724,117108257112196),(726,106115154362518),(731,16913170517),(732,968384434159108228),(735,1080982121022414980),(740,135252212367508),(742,53330005188633),(744,4464440867097980248089),(745,12987016787982040137801),(749,1044931881580167208),(750,7933045821429597528223),(751,4575283464424686731308),(756,14362001493),(764,1139523419156750481),(765,13577312601638340780073),(770,1080982121559097497),(772,16040706222),(775,1697919188838391863),(780,14631420108),(783,515044718533180521813973803150),(803,7821964470642155118617),(811,15033172053),(813,141304224768148),(814,14228103252),(819,12617588869),(831,1751936540138848260),(832,1396146123605008409),(833,74357129229057799958372487),(834,1787965337157812228),(836,1135024214086041724),(837,1823994134176776196),(839,1842008532686258180),(841,1878051627853185044),(843,3800421130838347137049),(845,3547447),(847,16107044949),(848,13577312605487772540976),(853,3481873),(854,3547409),(855,10921787565269785313284),(856,14295908509),(857,170428664832038),(858,212945636025492529259076435972),(859,1153060608666992819),(862,3449113),(864,3514649),(865,3547417),(867,117112082825369),(868,3350811),(870,1589821251701121029),(871,423372451913875478),(877,1585320401255981085),(878,53332488495135),(880,3547433),(881,3481897),(883,12101573072442572193800),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,1697913690676453449),(888,1819512527466643500),(889,14430150804),(890,14942340130748496445506),(891,3579060199205053472785),(892,824242854582845526),(894,138003139313814),(895,231451358846998),(900,140754468348077),(907,3547457),(911,3318085),(912,35738154885142),(913,15681344921750932480047),(917,34155954825245762471010321),(918,3481929),(919,2292184663154700393794776561139737),(923,14610298737421724516418),(925,34154847921514999659569172),(928,139100167708820),(929,959367336615452819),(930,9335133494965008072892),(931,15571001477),(932,2793793),(933,1010196854899879905402200621122),(935,170427993694255),(939,188570405363750),(947,122060220711091),(948,12617924645),(951,3449191),(953,1108010317332922518),(955,131955623403632),(957,6567730009708702474301),(958,1351720),(964,3481969),(965,436899747228737561),(969,812187196989031197201966637124),(971,1771072098453726347272),(972,954875284611965077),(977,1585335794821341257),(979,936859236566360199),(982,119860593524856),(988,62129319690278),(989,4169459615995359846448),(994,46525130010744942251767835077227503641),(1000,153823748441616243491927358086906439180294),(1001,540494082053955625),(1002,479136350120297424051801881389138249302020),(1007,210021687107687),(1010,116561118437440),(1013,548888),(1014,824242854582845560),(1021,1441187617906696221),(1025,2398355975300804952081),(1028,131951932645510),(1031,1441214007528054801),(1037,139100905013276),(1041,1585320401322975249),(1047,14430150809),(1054,1265568125979009046),(1055,123705326968965),(1067,14161313940),(1068,1108005919286091926),(1069,176479200403518),(1071,1139528367697559616),(1075,1585329197751640141),(1076,2398355982998460219409),(1078,29319845655362830996938769),(1079,1139527817135456284),(1080,3122248619648405979245350634697130091508588562),(1082,16577233044),(1083,89464311009554755215458329),(1084,14295531667),(1085,175926223011871),(1086,139103389122733),(1087,8892402629997260054577),(1091,139102583947384),(1097,980554900497293909560847351874),(1106,11806479192864413949969),(1107,72845455256526777952116878),(1109,1153060609002537147),(1111,10330505474288394600455),(1116,139104395993245),(1117,1139543212044132516),(1118,117661972242518),(1119,53331683106847),(1121,14430150857),(1128,34155733486817281222803473),(1133,135252212572310),(1141,262470492258846274375257702404),(1146,12953559197),(1150,1585320401323024457),(1153,13209345994083967508548),(1155,58488181990143065556479054458134773764),(1157,34156139337704901708029969),(1159,7121267454205817192533),(1161,80273342496888),(1163,1261089810957910024),(1169,1585335794821365789),(1177,119861063336142),(1182,139102583947366),(1184,8301967182756440096913),(1190,4169428084752600760400),(1194,13208364209364797939719),(1199,12953469101),(1200,118211795386501),(1202,139100503122073),(1204,114912388505734),(1208,7647077552063519021606590220673049),(1211,1585320401457242185),(1213,210013029589023),(1214,124828343131201107447701574),(1215,3468379737509561810952),(1216,3579060201952221798408),(1217,3383639),(1218,34156213124698790678741040),(1220,16980123837),(1221,3383607),(1222,15235252388),(1225,17614096571487847502513097820594167829),(1226,3416445),(1228,210014305050686),(1230,140754468946161),(1231,7932955736241568268447),(1232,1108003719927685270),(1233,3579060207449377243144),(1234,9076622340864584368191),(1235,16846069908),(1236,14295793811),(1237,1004420928699408543),(1238,3383679),(1240,9445872506201683148996),(1241,3579082725447514112020),(1242,5838921759),(1246,1067469668241768532),(1248,9297884160865784561694),(1251,16980287645),(1252,15235055764),(1253,725145517147291678),(1255,1441187618913329169),(1257,60479649857628),(1258,508963389252026448),(1259,210014103363639),(1260,51681409089596),(1262,29319919473868719998050326),(1263,3416405),(1264,13577312605485356417069),(1265,76166901860644766840438814),(1266,3514721),(1267,118208171581587),(1269,53331683164191),(1273,945823670625571699056936583196),(1274,60477502111792),(1275,139100167577753),(1276,1135012671898640540),(1279,175926222970928),(1280,14295867540),(1287,139101174423700),(1290,139101174423716),(1291,12617752723),(1292,2150175606465101724096830399414301),(1297,106115556671516),(1298,596759338747312894847092924556),(1299,66522131365896),(1301,3579082721599223398417),(1302,1927670940226666576),(1304,9076667379610442629270),(1307,1153060605445570708),(1308,508963387104165919),(1309,14228652096),(1314,3383655),(1317,5571353610007043317780),(1319,508963387104280624),(1324,14295834777),(1325,544997683828957215),(1328,35738154885158),(1329,175926223011895),(1331,117112082432133),(1332,176475978784806),(1333,2629929),(1334,1044959372659728548),(1339,175926222913567),(1340,3449161),(1342,3579082725450735730696),(1344,544975689837912084),(1345,51681207705638),(1346,60477502095415),(1349,3449129),(1350,11946664069),(1352,1139540462258389141),(1353,139096341921879),(1354,16979828838),(1356,53331683188767),(1360,135804115271734),(1362,140754468642973),(1364,3579091739246523301948),(1365,1585329197751697481),(1368,3514697),(1369,34155733401252737667211269),(1370,34155733486834873408847880),(1373,1261030437330010129),(1374,117658348167263),(1376,16577429668),(1377,12282175621),(1379,8265010621122144370742),(1380,3579082725450735714312),(1383,14698586313),(1385,4169459615997507649616),(1387,2951807853050911178760),(1389,34155733401264832295149588),(1390,103908211351590),(1391,1261030437598470149),(1394,3579082725447514095624),(1395,227072774250575),(1397,2287643984011888607240),(1398,3579051193653321211926),(1402,1261038134985170951),(1406,11437274089914821238809),(1407,67103020796430335752716433),(1408,544997681681367081),(1409,1112516665538052260),(1410,1261048030589820950),(1411,193520556802135),(1412,732908865935109015773110386724),(1413,139099228053657),(1415,16979828883),(1417,53330676514847),(1420,563003285842878534),(1422,1333091880732368901),(1423,8855139752659871146012),(1424,14698586265),(1425,4868332964281059952614886513688712),(1426,118211795779741),(1427,1139534964834541732),(1428,8080520668986331078804),(1429,1108007568553975958),(1430,1013428127618302111),(1433,1661854653530554376),(1434,118211795779732),(1436,210012559908895),(1438,2693440830086247030804),(1439,10920801280799883444249),(1444,210014305050718),(1446,123314344747336099095494722),(1447,968374535333118072),(1448,10920936384940078211079),(1456,91819959591047),(1461,1657386792527913008),(1471,905298849701363728),(1472,2951807853050911162376),(1477,12101573072442572177416),(1479,12885598272),(1481,16913170553),(1482,1153060609606951100),(1483,10920936392637465042952),(1484,131955623321684),(1490,12101951383608974974984),(1496,14942159953224739758086),(1497,14228103288),(1499,14906410425567597305916),(1501,86869472370743),(1502,14905446628856040898589),(1503,515043811359123902082040602744),(1510,8191178623676855869590),(1514,1080929885629112361),(1515,463909248687333417),(1522,954848893111279751),(1526,210013029621815),(1528,47833118277663),(1531,138004548583588),(1532,596749970605233053198351302801),(1534,3579051193653321211912),(1536,14647012062339038109700),(1538,1612350795918270505),(1539,210013231210558),(1540,123314603042287727034376258),(1542,139104060145843),(1545,2292152473992968654439164059787272),(1546,34155954870281758745002032),(1547,1441214007528095785),(1550,1139531116677685405),(1552,139104060399804),(1554,53332421550142),(1555,1396149973036507155),(1558,3088681),(1559,193520556793885),(1560,193520556793941),(1566,108313439338637),(1567,1261038134314082312),(1568,13577312605486161862673),(1572,1004420928095117432),(1573,74356870952119471957000312),(1576,62871559003799854209179781),(1579,119996218156275477900419097),(1584,968361341193584760),(1585,25635987503),(1591,7674566190327676338225),(1592,9298127387684947132540),(1596,495452590369857609),(1597,980554900497293909559706402845),(1600,168797668150216573936684183442075429158916),(1606,1860043277463117897),(1607,72846562344937562421198993),(1608,12101424440460527869977),(1609,210030344020047),(1610,238052656554043),(1611,25389877308238377689071620),(1614,12101501001654058819601),(1619,66522131382292),(1629,5608476799326570856472),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1636,981902380337037398),(1638,2398355979150169522184),(1640,968389382095954055),(1641,238048629997628),(1642,1333157301674344456),(1645,2398355985746165399560),(1649,292764214026747924),(1655,122060219670551),(1656,1085487370991116408),(1660,2398355975300804935697),(1662,1477288984572379144),(1663,119861063303365),(1664,170428664832022),(1666,423386198627786759),(1668,14942340134597927993410),(1669,14610298741271156064322),(1670,544997683829129289),(1673,8855446076609772716231),(1674,1585335794821480477),(1679,3579091732646768836616),(1685,8892375589155761168519),(1687,495449289687171103),(1691,1261055727171215367),(1692,7564011834922329342097),(1693,72845455265533977341075596),(1694,176478999076902),(1695,122602929266780),(1702,196819494248527),(1704,7674638256168252850309),(1707,1585320401457192977),(1719,31133418946813199999639560),(1730,4169459609949858037808),(1734,139104999669933),(1739,14295834772),(1744,117112150016197),(1747,14295908553),(1748,12101573059248096747537),(1750,188022595969046),(1752,508954591950872584),(1758,14295908485),(1760,1441187618577842207),(1761,12544222866020157857817),(1762,436896996973273113),(1771,9335178530954368524343),(1772,139105000104161),(1778,13577312605486631624745),(1790,16040706225),(1791,210014103412791),(1796,292768064666525718),(1797,1441187619047546897),(1799,1720437186975244343),(1800,1108007568553951367),(1802,170434436251703),(1805,1139543212446990500),(1806,1002816059063748984961352482820),(1808,22065294554938933353062420),(1810,1720428389808480311),(1812,118211795820692),(1817,140754468626620),(1819,139104395993276),(1821,1153060609002578077),(1822,138003609215111),(1826,495449291633590334),(1833,66524816064572),(1834,66524816048183),(1860,31133418915280303409061913),(1861,4169401060404648001544),(1863,1139543210366369956),(1873,47833118138393),(1875,175926223003677),(1877,7464233777429770583498205906436162),(1879,122060220457095),(1880,122060220211335),(1883,14698586308),(1886,124808865546388),(1893,122113314174702019078856733),(1897,247718871904206868),(1900,13503521126143398363185),(1904,15089828501747556081668),(1905,1157564208629153856),(1910,391851652568784904),(1913,508963389050642505),(1915,227056735281214),(1916,12101424440460393652249),(1925,3800322043399738040328),(1927,14430150789),(1933,1657386792661942317),(1935,1860043277261791305),(1936,1445712111543705673),(1937,100616454529047),(1939,1697913688730034217),(1940,2535563670948496279326200072478766),(1942,10920801280799883427865),(1945,544992184123187241),(1946,1540287703517159497),(1949,210013633912911),(1950,227056735281246),(1951,207265525981278),(1953,14905446628856175190060),(1970,59243416400319521383055493),(1972,900799098364567561),(1986,835669),(1992,15089819494548301324294),(1993,210014304714799),(1996,1013432525396369528),(1999,1157557610485874752),(2002,1013410532143866004),(2003,824246153117728888),(2004,702645112807268373),(2013,752181411314696312),(2014,140754468946125),(2023,132504910110884),(2026,3800421132487614603289),(2028,1585329197751697425),(2037,1153060608398696649),(2046,34155733495824480477544465),(2054,500916249433740749381948322464486266339369),(2056,711634717661126679),(2063,34155733495842073737371668),(2067,5645361291824506896504),(2069,1585320400316342301),(2074,1261048029516038161),(2079,9445872508400705601564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612671 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aa003c00706ed 0x2ccc35040eb8806 0x24ca1bbc5f7046a 0x170627d89a110b2) (w 0x3faa2e1c27503b1 0xba413045c585f2 0x52c0ee891285d3 0x7762f08c208297)) (q (w 0x5ce26b842b02e5 0xa0a215c9d70de1 0x8cc59944d793ae 0x170a167c5fb059e) (w 0x318c12a45c382c2 0x57c2e042338466 0x118e0ff84628b83 0x29144d687df0725))) (q (q (w 0x92c2ed43938bee 0xbfc2be424b84c6 0x25f206ac57701aa 0x10742fb8a4501ba) (w 0x15de284893681bb 0x12c4164819104f5 0x229c6a88fa71226 0x2512164c4df0182)) (q (w 0xedc06544b18aee 0x19e033868a876f 0xf0a0dac1b512d5 0x35ba2e3c55b1e42) (w 0x409a2e7c0730992 0xb6c22e4085810a 0xac3f3445d8992 0x26b419589988057)))) (q (q (q (w 0x40345b5432b8bee 0xc7616e85f7063a 0x13f675b84fd0c31 0x163226cc4d90c31) (w 0x12fc53e437b86f6 0xd5438845d98a8e 0x26743198e1a8bc7 0x2ac51286208bcf)) (q (w 0x17ae13882ff0bca 0x8601084190809 0x1016194817b0245 0x27822f8cc010d89) (w 0x945c542818502 0x15440cb45f380d6 0x25c468641979aae 0x1c9a2fdc4c70c96))) (q (q (w 0x257200dc7930036 0x9743e043ab8756 0x9762828675020e 0x128412e83f51b51) (w 0x37fc00488e884bb 0x172e2e5846112ce 0x322292c52511c5 0x24e2064c795135a)) (q (w 0x14944a344198832 0xf861f083fe8a4b 0x184c30a84b518dd 0x5b60b683e08bfb) (w 0x41e004810711a9 0x3600680091001 0x128478785890751 0x13240cb43a98c92))))) (q (q (q (q (w 0x5d40228442832f 0x27940388196808b 0x1e8c23f40718f3e 0x65e79d85630602) (w 0x1a2c14a842107fd 0x2ac437886ed0e3e 0x2362180c64b0f3e 0x15cc2e141cf839e)) (q (w 0x34244bb86f487c3 0x28c2221d02b185e 0x56e324815b0632 0xc664ae8a951031) (w 0x1b0c0b8803d144d 0x15aa01ec64b0f42 0x149449d419b8336 0x149620c892c88ff))) (q (q (w 0x247c1d588c3125d 0x17fe1da899e8ad7 0x1362306c57915fd 0xb5c26a44d989ca) (w 0xb7c26680d089ab 0xc46344e580de 0x79c230462191be 0x25844d581fc8c53)) (q (w 0x17720fec4fb19fe 0x3f3c31c86190aae 0x79c49f45dd9c36 0x237c20a891c83cf) (w 0x172e2e5894a882b 0x11fc321806d0831 0xe9433543d587aa 0x4b403343a58c06)))) (q (q (q (w 0xf60b88177007a 0x231a033c2211285 0x246a301c9190752 0x1f402440db81b6) (w 0xbec024cc51002a 0x151c3a5463f89b2 0x12626c80488ca3 0x119e0b0864908cd)) (q (w 0x251a224c4491bf9 0xeea110c4650442 0xd141a1864f048e 0x143a1a2cc0d0cc6) (w 0x9ea1ddc5151b42 0x137c45383b509ea 0x34e430c44d98182 0x60400a44df9652))) (q (q (w 0x6dc05580a7076a 0xa4a0c0c7430326 0x15ec67f857d1d7a 0x2ef419d41818302) (w 0xfb432541938886 0x5542e441b78bee 0xa4e1c3866282ab 0x81614983870409)) (q (w 0x20bc046806d05dd 0x1df442b84aa87db 0x40449344ab8232 0x5a2080c4ab14b2) (w 0x3c7c0be86df00be 0x171c1cf884303ca 0x173c3eb8ac30fda 0xd6c0b4c55b12b6)))))) (q (q (q (q (q (w 0x249c08088d70612 0x25142558a590232 0x235c14e8bba8203 0x45c2d48033040a) (w 0xeec28a850f134e 0x251408c810108ca 0x23441783ed11de 0xb9446c40338026)) (q (w 0xf0408f8cd11042 0x259c01988011c52 0x33f2046c94709f6 0xc340a189d70b66) (w 0x18ec631826f0d66 0xc944ff8055184e 0x1c5c34d89ad1562 0x1e843ca879f06b6))) (q (q (w 0x245432582e51ca6 0x24a4019880112ce 0x1df41cd860b011a 0x40408f88208203) (w 0xcc400895d05ca 0x21dc4ae410192ce 0xd6c37083270436 0x192c0788e530f42)) (q (w 0x20041cd81011502 0x40604689290066 0x58423680d507e5 0x1ad436a821c81ab) (w 0x208456f87fb0886 0x1f640ba80e301aa 0x1b0c37089e5022a 0x33403880f10e2e)))) (q (q (q (w 0x1d454087a10f3e 0x19244ae82230c96 0x259c48a810111b2 0x13ec0198801077a) (w 0x3560468929128e 0x5e1cd8999002d 0x5c46c86490445 0x1e541dc89ad05ba)) (q (w 0x25b432584c71a1a 0x251c046892901aa 0xcc40083bd12ce 0x192c6468794802f) (w 0x23628b83ab1252 0x3c3258f3f12d9 0x145c2ad83ab011a 0x309c4384017802e))) (q (q (w 0x1b0c4ff874f0662 0x394c3d087170d36 0xc02046c39b0c96 0xd7456f8a8101e6) (w 0x1544ae822318c6 0x19241cf8a7710f6 0x278c38b86c3135a 0x2343d0879511b2)) (q (w 0x230c41089290c96 0x20042828947033a 0xef40198967122a 0x12441d54017802e) (w 0x5c28b800f1252 0x192a02ac0331002 0xeac06ac5f70312 0x5c28b805512da))))) (q (q (q (q (w 0x329c1228f2280ab 0xd6c07886890786 0x1e8438b845b07c6 0x145c02a81cf0c96) (w 0x1560198801002e 0x10740ba802302d9 0x1b0c03a849b1502 0x192c3cf8ab10f42)) (q (w 0x185c6a6831c8203 0xb745b585f70512 0x24a4007896d182e 0x26b43c480550202) (w 0x1e543ce8717148a 0x145c1d5864b0f42 0xcc4008505002e 0x132c00a4017922a))) (q (q (w 0x98c2ed804d0d12 0x1df417b82f50e8e 0x6a41c58236809b 0x1e7c4f284c7185e) (w 0x1562fb879d0f12 0x3c6c08bc4b51659 0x50c12d86f08287 0x1544a989c10192)) (q (w 0x8344aa89d7108a 0x259c48a88010bee 0x29143d086c31042 0x1e743c48795135a) (w 0x15d446189290c96 0x1344b689470efa 0x136019801711e2 0x2364324821908b5)))) (q (q (q (w 0x5c478895d009a 0x1c4050404d928e 0x288c08f83250c62 0x259c48a81571042) (w 0x8d434d84fb11e2 0x86c3ca89ad0466 0x1d45cb887704fe 0x15632587a10dc2)) (q (w 0x1544a98f9f03dd 0x23c411a8681108a 0x192c3d0869b0c16 0x2004007892912ba) (w 0x1340198947002e 0x25740db896c80ab 0x31c2026c04d00aa 0x192418882b3086e))) (q (q (w 0x23c44a3804d11b2 0x5c017404d802e 0x20c2294017809a 0x101c1e082f9085e) (w 0x298c27483c6805f 0xdba026c39b0886 0x1343f480558ce6 0x1f6c38b8a4513ca)) (q (w 0xa4c3d087950f3e 0x1fd43fb86330c96 0x3ac2f082f71c36 0x1fbc3fc87eb0efa) (w 0x13603687f3005e 0x1dbc1988cef0b69 0x2863da87af0d36 0x192c3f4860f0fed))))))) (q (q (q (q (q (q (w 0x110c37841438ffa 0x17dc1c589d71e36 0x1e7c4f28795135a 0x5b6263879d0f12) (w 0x1fd44e387db0fee 0x1ff43258143001a 0x1fbc3fc87eb009a 0x5c03687f3005e)) (q (w 0x3dc1f1404d8066 0x1fcc02687e7083e 0x13600b806d0066 0x2044172805511bd) (w 0x386c0a286330526 0x141407585e105ee 0x248400b804d0efa 0x35448f40f7805e))) (q (q (w 0x5206ac02f124a 0xc9c41981210b82 0x26242e6854f1582 0x3dc06a88df082a) (w 0xbc026877d002e 0x1c6c14a83fe81ab 0x14bc3748737082e 0x30bc81580f901e6)) (q (w 0x10144d581591206 0x20b45228ab113ca 0x192c2e687950f3e 0x206c47488e711ca) (w 0x5ec27d85051caa 0xfd431680eb0652 0x198c4c4835b0826 0x109c17b8e1b0c66)))) (q (q (q (w 0x205a07bc77d0bc2 0x20620acc67d154a 0x2340ce881d0c1e 0x192c3ca89ad038e) (w 0x3dc194817b00da 0x5f602680d5002e 0x3cc2af88eb0035 0x5b46178d0d01f2)) (q (w 0x2a9440681a9080a 0x1414476867d098e 0x2ac4194817b00da 0x1614325879f13ca) (w 0x8e426384d68037 0x101440c881d0bee 0x2b04193807101e2 0x108c00d8989138e))) (q (q (w 0x1a6c01784fb0efa 0x1e7c3ca89ad0f42 0x6e325879d0f12 0x38420b6c2bf04f5) (w 0x17dc10688390162 0x2b044a784fb1292 0x48400a898d164e 0x1df44c4854f064e)) (q (w 0x45c14140b191ca 0x1f0c064882d03da 0x17dc6d4820d13ae 0x128447388ed07ea) (w 0x6c2e580b10012 0x2ac43ca89ad00da 0x192c3ce87890f3e 0x13406a801701ee))))) (q (q (q (q (w 0x162446d401b82fa 0x90c03d84ec8163 0x64022407b85da 0x1cdc3648295031a) (w 0xe548158c2f08b2 0x1e8436180cd1ca6 0x23043cf89e51562 0x240c03d801501c2)) (q (w 0x1e7c3e08a451562 0x233432580710f2a 0x5ec46388cf1016 0xd6c4c485370162) (w 0xfd420982930cc6 0x386c213862d0c66 0x1b407585e105ee 0x6601784fb0efa))) (q (q (w 0xf8c21b810d0029 0x2eda022c311083e 0x202c1688443177a 0x19f42c78aa50772) (w 0x23540bd8585098e 0x1e7c4f287a10e2e 0x14c40cd40b1877a 0x110467f81ad0982)) (q (w 0x1ac20b84311692 0xb1451385271542 0x10340b88015024e 0x3c4086840307ea) (w 0x23343798f0f0942 0x1b40bd84fb0162 0x1e544d687a10d86 0x2354325879f1562)))) (q (q (q (w 0x1544689852e80d7 0x343427181270166 0x329c00a81eb0172 0x3c4090882b0f82) (w 0xc9c52d8b2700e2 0x153c4e3898d1582 0x230412e8989119a 0x192c3cf8ab100d6)) (q (w 0x6402288c711aa 0x13ec017801b0c52 0x66026877d002e 0xbe453686390a19) (w 0x1df428280db080e 0xc9200dc0170032 0x47c1c386b10c7a 0x1b447d808d000a))) (q (q (w 0x3c420240058efa 0x26244e38327102a 0x1e7c00281c907aa 0x1b4282801b0c96) (w 0x79c026877d002e 0x3c8c65340058032 0x3c4120801b9ca6 0xf8c0e4835b0a6e)) (q (w 0x140e78a1508b6 0x14143be804d0032 0x230c3f74005802e 0xb9443740198066) (w 0xe3c46f404d9242 0x3ac0078145009a 0x230c02640718a0a 0xc9431881fc809b)))))) (q (q (q (q (q (w 0x153c60e811f164a 0x147c08e8f3c8163 0x247c059c32902f6 0x32640881a915be) (w 0x1e7c4f287950162 0x173441989891242 0x192c3d086c31186 0x137c0af860c81ab)) (q (w 0x32408f89e70216 0x31c29687c903d6 0x20cc06a821b0452 0x248446f85cd1312) (w 0x1b0c37089e51186 0x1e843ca879f055a 0x136038864b009a 0x1054325860f0ad5))) (q (q (w 0x1c402688c3124a 0x1400b85050032 0xac66883c08033 0x82a015c4fb0fde) (w 0x279c15b8c3d01b2 0x25a400a809d0492 0x72c2e182750362 0x192427d84131356)) (q (w 0xc442ff83b502c2 0x1d04038cb35009b 0x26ac70840c98622 0x434090801509f6) (w 0x198c114857081ab 0xfbc29b80d503a6 0x3240868121002a 0xc066811502c2)))) (q (q (q (w 0x18a430585e10c42 0xc44324891d11e6 0x1414301864b118e 0x64019802b1186) (w 0x177a015c017000a 0x2c045b584c30502 0xb740208de505ae 0x1e544d687a10e2e)) (q (w 0x17dc325879d0f12 0x38609085be81b3 0x249406c88df141e 0x231c48e891f0056) (w 0x141400c88c30c06 0x1fa200cc005002e 0xae3fb8f33071e 0x1e545228c050fed))) (q (q (w 0xae01587fd0c96 0x19cc2cc898907b9 0xf7a07bc7e707fa 0x47c3ed84430ff6) (w 0x33416b87dd0192 0x1fac21d80f70fd2 0x1e8438b85850ff2 0x1f9c325879f13ca)) (q (w 0x38465d40f78056 0x3dc3fe84350fd2 0x1e2401587e70fee 0x6400b864b0f3a) (w 0x1f9a015c033000a 0x341d480eb0286 0x5c019802b0fea 0xfc11a8818801b))))) (q (q (q (q (w 0x2a045828157138e 0x10ec0c3806d038e 0x26b43d086e10d86 0x2032015c64b0f2a) (w 0xe3c47489c702ae 0xae21d81870056 0x10ec01980c90229 0x3c41de80170b0a)) (q (w 0x1400c800d1502 0x2ef413c8e5281ef 0x10ec0c384430ff6 0x1c5c16b879f13ca) (w 0x202a085c64b0f42 0x42c07b8115938e 0x192c21d8187019a 0x64006802b0c52))) (q (q (w 0x207bc017000a 0x241a000c1a1094e 0x1744000880d15be 0x38c0978b3507ea) (w 0x158c5408b0501e2 0x1b0c21d81870a0a 0x1e544d687a10dc2 0x6325879f13ca)) (q (w 0x20b454080f10191 0x10ec46088e70002 0x18a407b802b0b0a 0x34019802b071e) (w 0x600b8019000a 0x19f44ff8aa5163d 0x2102015c585077a 0x2c9405883f51716)))) (q (q (q (w 0xa8c23d80b28163 0x20742fb8b8b0be6 0x1d443b821b0162 0x1e7c55886e10f2a) (w 0x1c5c015881b0b9a 0x1e2421181570f42 0x10ec0c3864b0f3a 0x2e2c1fa8b248057)) (q (w 0x55c01589591032 0x1e7c558818700ea 0x1e743c4843b0846 0x17ec81f402b8c96) (w 0x1ac085867d0c92 0x108c2c284fb077a 0x192c3ce87890876 0x19242fd40b18056))) (q (q (w 0x32627d88ed1182 0x8ec5928ba511a9 0x123432482b281ef 0x296c35a41179016) (w 0x1abc507804311aa 0x2c1436a80f101c6 0x45c56f84431502 0x2c4064898901ee)) (q (w 0x1d403685050056 0x1e8437086c3030e 0x108c3cf89e51562 0x192c3ce87890876) (w 0x6400680170002 0x271c40b4001800a 0xae21d8187011a 0xac4728ee309fd)))))))) (q (q (q (q (q (q (q (w 0x21fc796402b8bc2 0x181c10d85a51df2 0x15b419283f519fe 0x17841c38b251842) (w 0x3a9c18040438e82 0x10c40b8adf0ff6 0x2a040ba80f101c6 0x10ec0c380750a0a)) (q (w 0x1e8437086c30e2e 0x2524325879f1562 0xf72021c31101d6 0x2c62cc89890b26) (w 0x233402188e51dc6 0x3ac4a483a50056 0x1e544d680010b96 0x1400c800d0c96))) (q (q (w 0xc62015c01700da 0x2340ce881d1dee 0x172c21d81870736 0x1b43258795135a) (w 0x3be430885fc8087 0x2e5c41681ed0172 0x111475883f50bee 0x239c61f87c30806)) (q (w 0x23b4472824d0942 0x1b84361807509f6 0x1e243cf8ab10f42 0x2522046c64b0f3a) (w 0x234004894f036e 0x6400680170086 0x10e0158001000a 0x2360ac83a90229)))) (q (q (q (w 0x38c180835d182d 0xb5c56f8949129e 0x1fec1d48a8102ea 0x61c03a850500d6) (w 0x1e8436187170876 0xea4472406b8c96 0x1ae046806b1182 0x23646680e1158d)) (q (w 0x1ac046825d020d 0x172c3cf8ab10086 0x192c3ca89ad0002 0x1b40028019001a) (w 0x2052000c02b002e 0x23ec3f98157138e 0x269c149400d80da 0x2a0440a80f10033))) (q (q (w 0x2c2015c06d0216 0x73c01581c90ce6 0x1b43f98005001a 0x141406d85e103ce) (w 0xcc000800f002e 0x2b7c05983aa801b 0x79c4e388150352 0x27943ca87a10d86)) (q (w 0x344a1864b0f3e 0x1b400087f3000a 0x2af2007c033002e 0x2d2402985510b06) (w 0x1f340b881270b5a 0x3c408680c7002a 0x283c2c9821b0456 0xeac06c81c9142a))))) (q (q (q (q (w 0x1e8437086c30a0a 0x250c3258795135a 0x43f98005001a 0x36019801700da) (w 0x4006800f039d 0x26b470783aa801b 0x19c16e89ff0e1a 0x3423f893b000a)) (q (w 0x3e00b806d0002 0x86c3258c2d1e59 0xe1c6cb832501b6 0x2692015c505023e) (w 0x1c5c2278e0b0096 0x13f43c7842d0f9a 0x17b43d38b6b1992 0x2a4431780150baa))) (q (q (w 0x369c0f989a90242 0xb742038acf1b2e 0xaaa021c31100ce 0x3cc38b86e100ca) (w 0x36c3258a810f42 0x205402182dd11f6 0x73c18883ab0056 0x11fc03382dd001e)) (q (w 0x1fcc0f3800d1276 0xcc28280050002 0x1a0a000c01700da 0x2b4c13085510096) (w 0x9ec2ea82bf0486 0x18dc5608d8d181a 0x1df44c4831f0626 0x36000896e800b)))) (q (q (q (w 0x3e00080330ffd 0x301c81582d90e6d 0x3e44d686bd13ca 0x1c34388871501e6) (w 0x207c1ad83c30a3a 0x18cc13682930cc6 0x178417b8e1b12b6 0x258c477896b0736)) (q (w 0x249c022817b0efa 0x5e02288d7005e 0x3202015c62b0cc1 0x1c8407c8549026a) (w 0x10e1ad851d079a 0x17dc02c85550056 0x1464305896312b6 0x2a9440f84c70736))) (q (q (w 0x48c51681d28057 0x131c51b80f101aa 0x17dc02c85550086 0x210c28c896312b6) (w 0x207c263839b13d6 0x161433e802b154a 0x235c47780170c16 0x5ec007802f124e)) (q (w 0x4006877d008a 0x256c2fb8004802f 0x1544b584c709f6 0x484489802f124e) (w 0x1df44c4854f064e 0x160068001002e 0x168401b82cb0f75 0x2a200bc77d0baa)))))) (q (q (q (q (q (w 0x17dc00b866306b6 0x23bc71e839b12b6 0x100c7588eaf12d6 0x3ac004810d1226) (w 0x25443798f0f0942 0x402288d7000a 0xc2c5304005801a 0xb34193821b0a42)) (q (w 0x8d457581351e16 0x1da200bc0750736 0x5c0788521181a 0x298c535803e802f) (w 0x207c00b835b0a3a 0x8d41cd8aeb138e 0x23bc03a891112c6 0x344ad85e1001e))) (q (q (w 0x140008039124e 0x12d42ce8622802f 0x210c2b18a99093e 0x1eb4026856d0c0e) (w 0xc9420685a50c9e 0x2c941498c21050e 0x1614019811f070e 0x342f0800f11de)) (q (w 0x235c18880050072 0x30a015c001002e 0x2a643d6859d096a 0x2cd4326864f081a) (w 0x11743eb85e10cc6 0x140198843040e 0xe449388ef0b0a 0x235c18887410056)))) (q (q (q (w 0xde0068001002e 0xdc021c04d0a25 0x1427d80330e82 0xc4400685850072) (w 0xde000801711ae 0x8cc617902b0325 0x1b8c38a876b054e 0x1afc36086c3135a)) (q (w 0x9b411f404b8d72 0x158c1cf812f1552 0x1340218842809b 0x3c43a0803706b6) (w 0x12c56f8177160a 0x235c188802b103e 0x13ec019895b002e 0x1d44888963001a))) (q (q (w 0x3c4778585000a 0x5e0008039124e 0x15240d287170675 0x157c2aa8d850f1e) (w 0x14d412c85f7086a 0x207c4ad84c705ba 0x24444b1867d154a 0x249c4b588ef0b0a)) (q (w 0x8c450c402b8072 0x2b941ae83610932 0xb7439d8adb167a 0xde26380751826) (w 0x400680170055 0x256a00bc00f000a 0x235c4b5839b06ae 0x5c4a883a901d6))))) (q (q (q (q (w 0x401c892711de 0x3e0078005001a 0x5e4c483bd0609 0x1b7c5d889ad0855) (w 0x14ba015c8770a42 0x594593815f1892 0x10e27d86310c76 0x15542a4878d1d55)) (q (w 0x3c480f8ab5080a 0x86c2a78043064a 0x105c20d84210056 0xeb416a872f1086) (w 0x258c4c48377046a 0xb3c2fb82651222 0x271c40f8075098e 0x254400b896b12b6))) (q (q (w 0x1ffc01c89270712 0x34002800f0066 0x8ac2df40058002 0x1446b402b942a) (w 0x3400780170056 0x10fc48940058002 0x14dc1b9810d05da 0x116c1f182f7086e)) (q (w 0xf6446b896b0622 0x1df401c892708d6 0xbdc2f3400d92b6 0x2f32007c77d0ce2) (w 0x7b421b85371f4e 0x235c421831108b6 0xaec3eb85510ad2 0x249c4ad872b1de6)))) (q (q (q (w 0x2544007896b0072 0x251401987ff001a 0x23bc000896f000a 0x47c00c400d8002) (w 0xc2c13c89d88033 0x1fec16b81770282 0x31ec3b587170d86 0x156c6828409078a)) (q (w 0xae03a891112c6 0x249c2f08019103e 0x1f444ee40198072 0x156c01589a31a0a) (w 0x131c16e80751222 0x249c282801912d6 0x251401987ff0072 0x4477896f000a))) (q (q (w 0x178c1e44019801a 0x181c31282cb12b6 0x19344d88cff09b6 0x37642bf835b0c6a) (w 0x14142f086711c6e 0x1ffc01c89271222 0x23bc00289450066 0x25bc00c8951001a)) (q (w 0xa2460b40198002 0x1c443c3861507a6 0x3bcc1aa85f70aca 0x36c416e891112b6) (w 0x144a2850500ea 0xcc3ff8039124e 0x23bc006801912d6 0x5c0da400d8002))))))) (q (q (q (q (q (q (w 0x2514006838912a2 0x44b78039124e 0xdcc4554001800a 0x3617787f2800b) (w 0x92c2ed82010879 0x19dc228874704c6 0xbc3be82f705ea 0x20bc2004017905e)) (q (w 0x156200cc001001a 0x1904477402f8ab6 0xc9c1ad802f0067 0x10043be80010232) (w 0x60a017c0190002 0x5403c826100ae 0xc4c1c68413051a 0xc8c01685810d8e))) (q (q (w 0x194c08c832710ae 0x1194200877d0002 0x6428b8001005e 0xb64c685aa8033) (w 0x64017c0130801 0xd942c540198002 0x13632080008087 0x674029c043103d)) (q (w 0x121c000864112b6 0x401980190002 0x464242814a80ab 0x49c4f28d15103e) (w 0xec43d988430fae 0xe6c71286410dee 0xcc00089b50ab6 0x404429140338002)))) (q (q (q (w 0x7d42ca85511f32 0x107411a875700a6 0x136c493839b12b6 0x1340008b210c32) (w 0xf9408c8a0114b2 0xce0268bd50066 0x154019804d11dd 0xbc00084010032)) (q (w 0xafc15240198002 0x3ac47578ac104c2 0x44c328402f9c22 0x104c0438f648067) (w 0x17ac13d807b002a 0x47c4f3837103be 0x1a3a029c2f70efa 0x21d202ac45901f2))) (q (q (w 0x15e59585270ade 0x2b24398865519a5 0x40d464b8023193a 0x14c3eb8f690992) (w 0x5ec28281311086 0x207c1cd80010652 0xe44ad89270276 0x210a02cc019009a)) (q (w 0x14c4f287b5032e 0x3da4381869b06c6 0x5d41708d011c12 0x258c194817b00b2) (w 0x44ad8039124e 0x13440f839b0032 0xf0c3d18f2880a7 0x1c543b58723180e))))) (q (q (q (q (w 0x1b0c4c58a45135a 0x14c35c86bf0d82 0xe6c4b1832902f6 0x4493895b096e) (w 0x1372029c04d0072 0x152c1b2851d01f2 0x194c1de867b00a6 0x249c4b1832902f6)) (q (w 0x254400080390032 0x160c04c4053809a 0x1c1608c611892 0x176c11282770766) (w 0xbd412582630e8e 0x402988ef0aea 0x644a8816b0652 0xbdc19e804d0072))) (q (q (w 0x1e026896b0efa 0x15543da8c95004d 0x293c4ea89990bae 0x14644b1895b02ce) (w 0xca40bd839b098e 0xe449380070002 0x142029c04d12a2 0x3cec4cc86130aaa)) (q (w 0xca40bd85f713aa 0x26544d6878906ce 0x248c3b0875f0eca 0x15d440f895b0a96) (w 0x1c263805311de 0x258c3be800112a2 0x1e0268039124e 0x16ac2ea85330cb1)))) (q (q (q (w 0x49c0988b2b0c5a 0x1614194817b0002 0x180438789950e42 0xe6c54283c313b2) (w 0xbdc19e81f912c6 0x23bc1b280190efa 0x207c0008329002e 0x25ac4ad8007033a)) (q (w 0x75a00bc04d128a 0x67440f800106ca 0x14600b804d128a 0x210c2b9802f00ad) (w 0xbe27d81270262 0x272c2b98c6106d9 0x16141c883a71086 0x256c017855300a7))) (q (q (w 0x3c3c00b805111de 0x1df400c8945000e 0x98a003c04d0072 0xbd43a385db1f76) (w 0x5e3be887905ee 0x249c00382bb0031 0xbe026895b0072 0x5d41a9805f05d1)) (q (w 0x8bc19586b90e52 0x249c4ad841d0d2e 0x23bc00b896b0272 0x13401c8007005e) (w 0x207a003c0190efa 0x345200bc04d033a 0x1b944f287a31a16 0x5dc56f803f1802)))))) (q (q (q (q (q (w 0x8d403a832902f6 0x132437d82e6805f 0x9542c8844304fe 0x1b8c3b5823310ee) (w 0x1ae435f86c3135a 0x8d403a832902f6 0xfc0178174807f 0x4021854b00ea)) (q (w 0x249c00c801712c6 0xbe003804d0072 0x2ec437086d50d5d 0x2b243b584210046) (w 0x131c5558e8b15ca 0xca40bd8235005e 0xe4003892700ea 0x42a58019009a))) (q (q (w 0x1344a2895b002e 0x2d421080468047 0x3e435786d30cfe 0x1b8c360816f01e6) (w 0x4c434087010e06 0x7bc0ca88430fae 0x1d4194817b0cee 0x1ee44b5402f846a)) (q (w 0x10c4778053005e 0x640008927046a 0x3c3c00b8039000e 0x1344a2802312a2) (w 0x256a00bc04d12b6 0x1c00c80171faa 0x1e0268039124e 0x5e324811902a9)))) (q (q (q (w 0x98c04d8351044d 0x27c02e4019848a 0x91c062843309be 0x6e40c8827b076e) (w 0x8e0ae81e3023e 0xa9411382bf04c1 0x91422d877d0b26 0xe40b48926805f)) (q (w 0x2514184835b07c6 0x4c4778119002e 0xfe026800711ae 0x210c01f8fa508c9) (w 0x23bc184835b034e 0x46400b89450026 0x1343ff800711ae 0xcfc1a88296802f))) (q (q (w 0xbdc477896b035e 0x244c20e8019005e 0x21e421b894506b6 0x249c3be804508b6) (w 0x235c4ad83110072 0x6600b804d000e 0xd7c36481c50225 0x2c4c2a3853d0ca2)) (q (w 0xbe2b1839f0dba 0xa1c01780711085 0x24444b1881f023e 0xef400c816b0622) (w 0x4493895b096e 0x1c46b83a912a2 0xbe0268039002e 0xbfc03f83e70c11))))) (q (q (q (q (w 0xc4412485ff0bca 0x168c312403f8c92 0x17fc19282c30c4e 0xfc13889f905e6) (w 0xec2108a7d096a 0x3c407986b5024e 0x2b7c58288430fae 0x12c589886d02ee)) (q (w 0xbc0d083650a96 0x24444b186530cf6 0x249c00c80750622 0xe400b84fb12b6) (w 0x25141d48951077a 0x4026800711ae 0x3612017c04d12d6 0x17dc60a84b70066))) (q (q (w 0xb7426382cf098e 0x24444b18001005e 0x256c493801900ea 0x235c4a283a912a2) (w 0x13401c8017000e 0x28c421b8b4e805f 0x192401788ef12be 0x13446b8311128a)) (q (w 0xbcc164402f800e 0x12140c083b509b2 0x49c0ef811f050e 0x25fc17585f5103e) (w 0xc442ad8c790056 0x260442185850a2e 0x1c46b895b083a 0x249c00c8075005e)))) (q (q (q (w 0xae02680170072 0x131c5598ee115ad 0xac4b582dd0a6a 0x2c6411685d908b2) (w 0x1d448889630002 0xbc20e80170032 0x1344ad8039124e 0x8c23c89128057)) (q (w 0x8e0f187430622 0x32c1cc83f11b79 0xce08f8a0103c6 0xcc093883d02e9) (w 0xed47cc80230a0e 0xc4408f82871402 0x6403a816b12b6 0xe40178517124e))) (q (q (w 0x254400388d7002e 0x1eb2011c04d0056 0x178c45240338332 0x2504019403f85b6) (w 0xce7cc81ed03aa 0x26542a684750cb1 0x1aec2b3856509a6 0x10e0ba897f15ae)) (q (w 0xce1da803304f5 0x37c1f88a670139 0x187c14c80b90182 0xcc11482ff064a) (w 0xc4401c8a0117f2 0x5ac003804d11ae 0xce0f684f3002e 0x35341bc83f90935))))))))) (q (q (q (q (q (q (q (w 0x2914396868b1e6a 0x1afc1ca8cc51306 0x336c7108b810d72 0x4dc01980f102ee) (w 0x1f5c0218127025a 0x8c40f8365007e 0x42828eed1086 0x6403a891112c6)) (q (w 0x249c017841d002e 0xac4a8895b0072 0x1e5a015c60b009a 0xc94421821b0266) (w 0xd6c40f811f0046 0xd543888c170a16 0x1414015896b05ba 0x1d418889110002))) (q (q (w 0x235c4ad89270032 0x13401c802f000e 0x1540744023802e 0x2c642ec8061078a) (w 0x1d42a5855b096e 0x3bb4421402b883a 0x33542d64033893a 0x3e9c23888eb004a)) (q (w 0x1ca4421849b1922 0x3742b285690dbe 0xcc4b58ef31b62 0x4282802b12a2) (w 0x6403a891112c6 0x249c017841d002e 0x8ec40f895b0072 0xc4401188ef086e)))) (q (q (q (w 0x6003804d11ae 0x10fc00a81050971 0x14dc1b9803505da 0x386c213898d1392) (w 0xbdc3be80010bc2 0x2d840878208800f 0xdf430c8d2b04d6 0x3f3c02d85db0136)) (q (w 0xbdc3be8173012e 0x1dcc108401788de 0x16c13583130646 0x2c0c03c81530bb6) (w 0xef400b82f70efa 0xdf200bc0010b0a 0x5c00cc0150116 0x100417b877d0b02))) (q (q (w 0x1e0068007075e 0x115429380d309f1 0x6402d85db02a6 0xbe404b86050b8a) (w 0x9ea00bc77d0b02 0x1c2412185370672 0x6403c85db0136 0xd7401340238b02)) (q (w 0x261472985550a92 0xe6c722851907d6 0x23244098b99098e 0x5ec4988919126a) (w 0x9e0008643004b 0xe6c26385450665 0x235c4b5881f124e 0x5c013895b126e))))) (q (q (q (q (w 0x1df400083af1616 0xef4003867d001a 0x424740078b0a 0x425c8007002f) (w 0x9e0008b92800f 0x158c293814f1069 0x2f5c20b8a830aa2 0x190c497839b046a)) (q (w 0x41e5802b8002 0xce2218eca805f 0x122429580ef0b71 0x18b431c840b0102) (w 0xd645d8fcf1d1e 0x2040c7828b0fad 0xc9201cc0350456 0x17840888387181a))) (q (q (w 0x167430e82e2807f 0x1adc70d85af010a 0x431d83150626 0xfdc34940438bc2) (w 0x3b2c01986f50ec2 0x1161cd8c250a8a 0xc92023c0f114d2 0x7940238add0086)) (q (w 0x1b74421845f0fae 0xfc40f854504da 0x449b839b12c6 0x120201fc927046a) (w 0x1d840d183f7097e 0x1141ae86f50a72 0x3b2c3fd803305ae 0xe6c612854514c6)))) (q (q (q (w 0xb6c1a388228067 0x45d9404380e6 0x8d40888038808b 0x12942dc403992b6) (w 0x24c278835b08aa 0x16140e0820914c2 0x21a43eb404d877a 0xe4026884303ca)) (q (w 0xe6c4ad80a5046a 0x1141d780350456 0x19141d740358b7a 0x4003802f126e) (w 0xe1c60689f68073 0x2a2c584404d8bc2 0x1f5c040871103ca 0x8ac01980471086))) (q (q (w 0x9b436e80430436 0x258c3058235007e 0x15141cd8653124e 0x13440f8001126e) (w 0x235c01a803912b6 0x165c003817b005e 0xbe00084b90002 0x4003802b05e1)) (q (w 0x41e58001117a 0x235c5ea80068057 0x1f92003c02f0056 0xbc4015c0010026) (w 0x1c015402f8002 0x157c2c38eaa8057 0x3432019c5f71e7a 0xac17840358aa2)))))) (q (q (q (q (q (w 0x4c477402b8002 0x1c01580398ffe 0x1e41b58536800f 0xbdc70d8019131a) (w 0x2e4c015c77d0b02 0x2a4a021c001007f 0x1904157864b1e4e 0x10c00083cb0002)) (q (w 0xbe40124043800e 0xabc20780231616 0x8e320877d0002 0xabc15a824f1525) (w 0xf2c2ad80010c82 0x1614021867d0046 0xe8400083bd000e 0xa440164023800e))) (q (q (w 0x963be85db051a 0x1c00080230aed 0x1c01c802f000f 0x386c3198dd6800f) (w 0x43208939137a 0x190c17b877d0c16 0xf2a011c0010796 0x1f40d9402d9b8a)) (q (w 0x314278859d005f 0x2a042b687cb1232 0x3c40fd822919f2 0x3034327865b063e) (w 0x6841c386650cc6 0xb9440940398002 0xe6c49880390087 0x182c32089bd1272)))) (q (q (q (w 0x8c00085cd106a 0x324c76c4023800e 0x331419789d7046a 0xe63c081c713fe) (w 0x41e586430045 0x18642bc847c8047 0x28dc31585ed0236 0xe1c25687451c66)) (q (w 0x10c023c9e7183a 0x24c42c283bd0cfa 0x173441a86411272 0x24d4163877d0002) (w 0xe2021c0011256 0x10a01cc9ff05ba 0xb401183cb0c86 0xf5a011c001000e))) (q (q (w 0x44708001071e 0x320468584bc805b 0x2bd455d820f1802 0x8c321802c8087) (w 0x285c3338014805b 0x133c513404d91ea 0xf6c0f08125011e 0x14b413d8561057e)) (q (w 0xc9c078816b0002 0x1df418f8313062a 0xa7c17c803080a3 0x87c2f7825f10fa) (w 0xf5c4c4898d00a2 0x42e688350efa 0x2aec58e8c968063 0x124a028c2df041e))))) (q (q (q (q (w 0x122c0248919006a 0x24d42c28c1d02be 0xdea01ac0b903c2 0x4e42ad8ae71b5a) (w 0x35c00a80351256 0x5ac57a80510f96 0x1e8437086c31262 0x279455887951306)) (q (w 0x194c49a864b0f3e 0x20d40f081090342 0x9c01889890b9a 0x24ba01ac00111c2) (w 0x204c29f85490066 0x1e743c48795006a 0x9c32989350c96 0x1c000802d0046))) (q (q (w 0x113400a403382f6 0x1d9c093815f122e 0x1b9c2a884170926 0x12448c80750ba6) (w 0x5ac2c28c1d13ce 0x2c17d8001126a 0x329a01ac1eb1312 0x342c600868501e6)) (q (w 0x6a456f8af50b1a 0xcd449580351026 0x9c0198fd90f96 0x1e7c3618ab113ca) (w 0x20d4018864b0f42 0x24c449a88e10b9a 0xb4011800102f6 0x10a011c643000e)))) (q (q (q (w 0xb62a0853b0206 0x5b2018cc310f89 0x20c18985db004a 0x1df447a8267063e) (w 0x2c31f402585f2 0xce0f089e7183a 0x8e00080230795 0x25bc2f083870699)) (q (w 0x1df400089370a86 0x20c108403585ee 0xc9c4c685db009a 0x1df400088f505ea) (w 0xc3c3cc404385ee 0x5e418d83251086 0x386c213863b0c72 0x25bc4a285e1070e))) (q (q (w 0x10c4778045081e 0x24dc3be82f7006a 0xba01ac96b0002 0x26b44f9402f99e2) (w 0x1ae41698cdb0aa2 0x115c0dd80751c7a 0xbcc05d802f124e 0x33e42b687d70542)) (q (w 0x2a340788229002a 0x30341cd865b063e 0x2c3c61086650cc6 0x25bc4a285e1070e) (w 0x449b8543081e 0x112017c1a112c6 0x264c67c40438046 0x22aa024c4c51006))))))) (q (q (q (q (q (q (w 0x304259859d0c36 0x17e40578bbf0aae 0x15442af80490fae 0x30944b1858d0b22) (w 0x33c400089370736 0x1261c385e11842 0x27fc57a80fd065d 0x1b3438b869b0d86)) (q (w 0x256c11a80490ed6 0xc6c4218963126e 0x1c5401c40498002 0x1ae4360898b135a) (w 0x23f423980311a12 0xaa468540318b1a 0x3f4662868517da 0x29e44ff8c2715ea))) (q (q (w 0x1c5c34d86c3135a 0x1dac3af87630d9a 0xe6c02489270062 0x103c4b78945161e) (w 0x449b802f0086 0x235c01a896b12c6 0xbe011800702f6 0x8c00084ef126d)) (q (w 0xc43398e3a8063 0x8c4b5802f11de 0x22ec31c830e805f 0x19144b780318bc2) (w 0x251400089370efa 0xd64b585bd0f16 0x3940c680690be1 0x2ff457684af069e)))) (q (q (q (w 0x134423b84710356 0xc6c2c685910abe 0xe6c67c8c250a8a 0x3b2c6138e1c8073) (w 0x1b3438b869b0d86 0x10ec01a80390ed6 0xc6c421839b12c6 0xd600089370a8a)) (q (w 0x318c3768c011a01 0x1ecc1b0835d13fe 0x48c28e87150e06 0x258c01a892707f6) (w 0x13ba01ac001126e 0xd4477896b071e 0x5ac00089371f52 0x1c46b802f103e))) (q (q (w 0x338a017c02302f6 0x28dc42180f10262 0x150c4b78387008e 0x37144a285850cfa) (w 0xd6000893711de 0x210c277877d008d 0x19f43be80350636 0x37144a285850c16)) (q (w 0xe64778001126e 0x219c6e187490a35 0x4d403b86cd003a 0x15140b881770256) (w 0x1dac433851a803b 0x7436086c30e2a 0x7425d8518803b 0x207c7d4854501fe))))) (q (q (q (q (w 0x23bc1cd8c250072 0x258c000893702d6 0x19644b7401d8876 0x26342ea835b1312) (w 0x370c1fa83030b62 0x3f643b089df132a 0x207c04a85450fae 0x182c0008937004a)) (q (w 0x5ec00e82f90efa 0xbc01188d7000e 0x13dc08187d4803b 0x26b435e89e5184e) (w 0x1c4438a803b1316 0x27fc61283830e1a 0x24dc0bd82dd0736 0xbc30589630002))) (q (q (w 0x9601188d7000e 0xe62b1801112f5 0xec05b82b11f25 0x33c05181bd1012) (w 0x26b435586a301a2 0x1ae435f855f0dd6 0x83c7fe853b0a82 0x1bc16f84cd11a2)) (q (w 0x279c00580330fae 0x24dc01c8843183a 0xe1c30589630002 0x1b240c581c28077) (w 0x446128c0917da 0x4c41d388bf0ac6 0x1af43b2802c8023 0x28c27286a90d56)))) (q (q (q (w 0x28c0de402d837a 0x3f643b586ad01a2 0x1bc16f84cd005a 0x279c00580330fae) (w 0x3d40088843183a 0x94477803b01e2 0x103c4b78945070e 0x258c000893702f6)) (q (w 0x74017860b11ae 0x1140d08023000e 0xe449b40118046 0xfa2019c9630002) (w 0x13dc6e181030352 0x26b44ef86bd13ca 0x1c3438787110e2a 0xb741cd89ff184a))) (q (q (w 0x207c21d896311de 0x235c017801d0022 0x8c0008937000e 0x49c69f85288073) (w 0x256c2fb82351da6 0x262418f86310c7a 0x3ea440f8545128a 0xee0b58001126e)) (q (w 0x2fc05c81f704f5 0x17dc4e9855103b2 0x8ac2968c6112b6 0xe40f5803b0452) (w 0x1f5c207896f128a 0x1514019884311a2 0x24dc0088fa9103e 0xbc00e816b0002)))))) (q (q (q (q (q (w 0x8c0bd800711ae 0x8c00089370c8a 0x131c10988d68023 0x8c0178011124e) (w 0x2c8c0538462803b 0xb2c13d80bf03e2 0x3d0c1b483c70696 0x77c383833708d2)) (q (w 0x4ac600868b030a 0x5c445787d700be 0x182c4b18a2b15ca 0x6844b784c70b0a) (w 0x1b34207894513ce 0x1b0c38b8001126e 0x2aac3b287890ed6 0x38546254033924e))) (q (q (w 0x251433e839b1f7a 0x23bc0008937081e 0x18c431b863d12de 0x1a6c01980f1064a) (w 0x7401a8aab0ed6 0x182c46b817b070e 0x1c0178011124e 0x23bc3be896f0b0a)) (q (w 0x1c5c1cb401d8046 0x18c095876b0d16 0xfec57289b31556 0x7440f8fa90a8a) (w 0x1c0b5817b11de 0x235c4b18001126e 0x8c0088927098e 0x2b4094401d805e)))) (q (q (q (w 0x312420b804f05d6 0x38440ff852b0aa2 0x103c4a2826702be 0x43058ac1126e) (w 0x25bc4c4831f0c7a 0x292c24a40338efa 0xcc40f8be50a8a 0x3c431e88bf1086)) (q (w 0x2624193831f1582 0x1c0b588d7003a 0xbc0088927098e 0x24dc207894512de) (w 0x763be80230002 0x744b783870049 0xda012c02311de 0x23bc012881f1f52))) (q (q (w 0x258c000893702f6 0xbc008892711ae 0x8c003816b003a 0x149c23c8c60804b) (w 0x2e042a884170ece 0x210c0f080751a3e 0xce2638989117e 0x31842968c4906d9)) (q (w 0x1f5c05380ab015a 0x2c4b1802d037e 0x210c60e81e113ce 0x3c42638989117e) (w 0x24dc20789450066 0x2e493800112de 0xc94318863d0871 0x256a016c989124e))))) (q (q (q (q (w 0x31841cc8551129a 0xb4114822b0a5a 0x78401980f10016 0x25144b788bf1086) (w 0x131c0008937081e 0x151455a400b924e 0x94005881f1f52 0x5ac0bd801d00ea)) (q (w 0x235c0008937000e 0x8c0178011124e 0x1fc2003c023008a 0x23847998001007e) (w 0x24bc00087f10026 0x2e0008935126e 0x1c015800f0fe9 0xbe42cf80188023))) (q (q (w 0x1a7a00cc77d0b02 0x4600583af0022 0xc54082874104f5 0x5242148005057a) (w 0x7632b867106b2 0x125c3eb82db0701 0x7432b8643124e 0x103c11082350736)) (q (w 0x441d780070016 0x169c0058013171e 0x1914005869f0016 0x3e1400540118016) (w 0x41e7400b8022 0x460038951000e 0x44007802712dd 0xe6c09886fe801f)))) (q (q (q (w 0x3e00b800e803b 0xd6438482bd04f5 0x5e33880050292 0x5c22b83d10d71) (w 0x24dc4b788b91f52 0xe6c0b580011e66 0x190c000892e8047 0x8e011895b0046)) (q (w 0x2c008800f0c82 0x3c01180011766 0x1492005c00b0022 0x1c000800f8c86) (w 0x13ba011c00b0c82 0x24dc00588ef0012 0x2e00880010046 0x1dda011c0010961))) (q (q (w 0x2c4b580010016 0x9600081d08017 0x2443e5400b8016 0x1e241988c41024e) (w 0x383c3da87b10d36 0x24bc00c8b991232 0xe6c00580110c16 0x43f884190002)) (w 0x13c6430022 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,213),(1,869295341517537352),(2,140754468872379),(3,1491041),(4,139103321989175),(5,1491056),(6,14362001432),(7,954831298844426304),(8,1835190),(9,1581209),(10,9798992004),(11,139104395993289),(12,8302003217602316541992),(13,55314481111373049380413460),(14,1896051180942123033),(15,1108003718115483801),(16,9335016388171966111808),(17,1753208),(18,1490998),(19,64986477977642026355982360),(24,626470506219291835139775258744),(30,1002816061093034962001374380049),(32,210014103412795),(34,1024120),(37,46691283542408124350247060861570228232),(60,84121834545192),(64,968358042658701432),(68,905309846697549957),(72,1013394038865403944),(75,110511187370024),(77,1044926384022028328),(80,115762838550803870455939127),(94,4868335443787030466444542472159367),(102,13909322466468246855711),(107,846764701413154949),(115,954846144130785364),(118,8855450575808333291656),(125,4575283467173465800748),(128,299612622557028914557601783833),(133,36573917189975459351568413),(141,10537312389),(159,140754468323493),(160,1002816059322052934992117514246),(163,1107991073731584147),(164,1139543212849635529),(168,14228258832),(173,968380035039068307),(189,1491011),(191,8265096195010676318292),(207,1139543211977056444),(211,47833118375967),(221,495212285887096527985060290580),(230,210014774894654),(237,4464589500728956428319),(238,139104395944124),(244,57733181580107307199561768),(257,9334597489634342150199),(262,60476830769177),(266,1013428127148531857),(267,1585320401457307733),(276,1417381),(277,1351813),(286,495452588222111785),(288,100617059360808),(304,792724804889280552),(308,794789545334485120562950823961),(310,463924093235306558),(311,37480611392548597035008028),(313,4503170355998412080672933300805767),(317,12483674284),(320,1657386792661786669),(327,8560027915310200061991),(333,9445872513900143394990),(338,12953559214),(343,16913170556),(348,824256050333138984),(351,106114751782952),(355,544997681681326121),(363,175926222905385),(376,116558434082840),(380,15638011944),(382,14228070502),(387,864775246732394560),(389,2150098845719558013830939430526982),(392,1499315),(395,9076622338665963839638),(400,8302039252440206442526),(402,103366039732372),(406,2398355982998929981462),(418,5132058767556908778118676583989383),(420,7822243730107432730708),(428,1139543211977023664),(442,4612122915425703157785),(447,210013230948383),(450,16980091053),(451,16980091037),(457,124829523830946702581178471),(459,122113314206249757130022941),(465,122407908677576755488890946),(471,16912449560),(474,105015642783903),(491,138552693170260),(496,557138004820778824051820060713),(497,12282134568),(503,7932924208295196221575),(519,8322211925),(520,129757540360325),(524,1013426472713093184),(530,14942250052158476574726),(547,1139528367697166352),(548,72241878024652421569372337),(549,7896161272852541333529),(555,10331077467176272338964),(557,12617965608),(560,7181353014),(562,15034138720),(563,8302003219252859297951),(577,1139507474359099537),(590,132506252222623),(593,1108003718585311385),(596,135252682399894),(600,14363033720),(618,435607954788799593032101071948848629538841),(624,17614238568164833406926900441416704025),(625,1080944184649654312),(627,12617965732),(640,596752086225453407046535921809),(641,122060220588179),(644,712789),(648,520009944837184115238220122572245734637612),(659,122060220711062),(667,16980091054),(694,1139540459775164573),(696,1139548706716352662),(704,11007107219),(713,12953575607),(715,14363033686),(717,9076694401208206639236),(718,132503634845841),(723,10201243672),(726,106115154362518),(731,16913170517),(732,968384434159108228),(749,1044931881580167208),(750,5132046386948549457000218536214687),(756,14362001493),(764,1139523419156750481),(767,7932924208294994952351),(780,14631420108),(803,7821964470642155118617),(814,14228103252),(845,3547447),(848,13577312605487772540976),(862,3449113),(864,3514649),(865,3547417),(871,423372451913875478),(877,1585320401255981085),(878,53332488495135),(880,3547433),(881,3481897),(887,1697913690676453449),(888,1819512527466643500),(892,824242854582845526),(894,138003139313814),(907,3547457),(928,139100167708820),(951,3449191),(957,6567730009708702474301),(958,1351720),(964,3481969),(972,954875284611965077),(1001,540494082053955625),(1013,548888),(1021,1441187617906696221),(1031,1441214007528054801),(1055,123705326968965),(1069,176479200403518),(1071,1139528367697559616),(1091,139102583947384),(1097,980554900497293909560847351874),(1116,139104395993245),(1117,1139543212044132516),(1118,117661972242518),(1133,135252212572310),(1157,34156139337704901708029969),(1159,7121267454205817192533),(1182,139102583947366),(1194,13208364209364797939719),(1199,12953469101),(1202,139100503122073),(1231,7932955736241568268447),(1238,3383679),(1246,1067469668241768532),(1255,1441187618913329169),(1257,60479649857628),(1266,3514721),(1267,118208171581587),(1274,60477502111792),(1290,139101174423716),(1308,508963387104165919),(1309,14228652096),(1314,3383655),(1319,508963387104280624),(1339,175926222913567),(1344,544975689837912084),(1377,12282175621),(1395,227072774250575),(1406,11437274089914821238809),(1411,193520556802135),(1436,210012559908895),(1438,2693440830086247030804),(1439,10920801280799883444249),(1446,123314344747336099095494722),(1447,968374535333118072),(1448,10920936384940078211079),(1461,1657386792527913008),(1471,905298849701363728),(1479,12885598272),(1481,16913170553),(1482,1153060609606951100),(1484,131955623321684),(1502,14905446628856040898589),(1528,47833118277663),(1531,138004548583588),(1547,1441214007528095785),(1550,1139531116677685405),(1552,139104060399804),(1554,53332421550142),(1555,1396149973036507155),(1568,13577312605486161862673),(1579,119996218156275477900419097),(1606,1860043277463117897),(1607,72846562344937562421198993),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1638,2398355979150169522184),(1656,1085487370991116408),(1687,495449289687171103),(1691,1261055727171215367),(1693,72845455265533977341075596),(1694,176478999076902),(1730,4169459609949858037808),(1760,1441187618577842207),(1772,139105000104161),(1799,1720437186975244343),(1802,170434436251703),(1819,139104395993276),(1833,66524816064572),(1860,31133418915280303409061913),(1873,47833118138393),(1915,227056735281214),(1942,10920801280799883427865),(1949,210013633912911),(1950,227056735281246),(1951,207265525981278),(1992,15089819494548301324294),(2004,702645112807268373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612671 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x24200cc0190ffd 0x31043eb883f0102 0x17dc4938ef70f0a 0x1ffc00c895b0016) (w 0x2401388ef0736 0x190400cc011075e 0x28200cc019008a 0x8343218e0f0642)) (q (w 0xbf41cd85170bee 0x40058011001e 0x9e3208019000e 0x23bc40782150fad) (w 0x383c477402b8012 0xa3a016c96f0012 0x203c6e08afd16fe 0xb43da87170d36))) (q (q (w 0xb64b7800911de 0xb4421885b0055 0x25bc00488ef0736 0x9c49b895b0c8a) (w 0x1df4005800105f2 0x2a015c0190022 0x24477839b039a 0xb6013801112de)) (q (w 0x138c00a82730179 0x30744f380d71c2a 0x7b42b98009070e 0x207c0a08396805f) (w 0x1f5c00e8843005e 0x1dbc4078c2712aa 0x1ebc38b869b0d86 0x23bc1cd802d0f6a)))) (q (q (q (w 0x182c0bd896f0012 0x256c2fb801912c6 0x2c0158027124e 0x9c49b86450022) (w 0x2e6411e40198002 0xb1c005401d925e 0x1c000800f0032 0x643e9800a801f)) (q (w 0x244774019801e 0x44007801912de 0xc1a007c6410013 0x6600087f10026) (w 0x3c49b86450011 0x4f419640098002 0x26c41a82cb045e 0x25c1cd80ed0bb6))) (q (q (w 0x24ac3be82f10032 0x191c000891905f2 0x182c32180011256 0x3e00480110016) (w 0xaba00cc001126d 0x243228027910e 0x3e00780190002 0x44305801d0831)) (q (w 0x1904000800f0016 0x2e00480230c86 0x3e00080091179 0x400782031725) (w 0x4258800b000e 0x42cb40078012 0x1e00380248013 0x9a005c2dd1471))))) (q (q (q (q (w 0x160400a400f8c86 0x46003877d1586 0x7a200cc0010cb9 0x236c1a08b4f0052) (w 0x190c4b785370482 0xf8c22d877d0622 0x7632280070c92 0x236c1a080e703d1)) (q (w 0x1df418880010482 0x8e00383e308b6 0x24dc011853707ad 0x1c324845b0002) (w 0xae4130401d803a 0x2b0c008834900f2 0x1c120877d0002 0x4400d87f08023))) (q (q (w 0xd6c29b8241126e 0x1c1f180f108b6 0x197449c40118002 0x3a008c0010022) (w 0x1914008801d0002 0x285442f400f8022 0x3c3be80070002 0x39c2d64011803a)) (q (w 0xa9415f824104c2 0x116c3be800111c2 0x3e007800707c6 0x3c00080110b6d) (w 0x8a418b8344801f 0x7c00a853709ce 0xef456186f9028e 0x4600386490a2e)))) (q (q (q (w 0x24642de8c210bb9 0xc4419280f11502 0x20d43f88007001e 0x1094662401b8002) (w 0x17d402085bb1e76 0x246427885bd0c46 0xb2c16d80750f96 0x17fc117825104a6)) (q (w 0xc4410d822916a2 0x3c194851708c2 0x760038001125e 0x42c48c85bd191d) (w 0x17fc15b82c30f96 0xe1429b89cf1026 0x7400d835b070e 0x1b8452289ad106a))) (q (q (w 0x1e843ca80cd0e2e 0x24b400887f10c96 0xca428b84610622 0x1c000800f11ee) (w 0x166c37e829a8023 0x2b0c37c8147003e 0x1c32485170622 0x4200dc671000a)) (q (w 0x58446d40119c6e 0x14dc729839f106a 0x1c324801106b6 0x449c8935137a) (w 0x293a008c001126e 0x1c32484a30722 0x3ea00ec00f05ba 0x10430b8b6b0502)))))) (q (q (q (q (q (w 0x26b43c48c1705ae 0x1e843ca879d0e2e 0x8e2fb800f05ba 0x24bc00889370c96) (w 0x190c008c0190002 0xed436e8842804b 0x14dc2a284e70452 0x2594251801f103e)) (q (w 0x254400380110c92 0x1864303856c8053 0x188c3eb85f90906 0x178400782cb05b6) (w 0xe1c0ee8cf10b7a 0x279462b88928057 0x1c4438a86010d7a 0x30942b18a771a5e))) (q (q (w 0x151436e402d873e 0x3c016802b103e 0x44194851708c2 0xae003895b1222) (w 0x9ea017c5bd0061 0x279c00a83ef1986 0xed41a140318622 0x210c0b0802f0452)) (q (w 0x1c32483110056 0xae01487ff12a2 0x1b0c0978f9108ad 0x1b743da86cf169a) (w 0xf0c2b1837f069e 0xe7c488892704d2 0x1354025826e805f 0xb5c1e182d3005e)))) (q (q (q (w 0xe7c134802d04da 0xb649380751222 0x13ac0568d3b0ad9 0x178428081df0906) (w 0x115a017c00702c2 0x24447d4881f0096 0xce3ff892700ea 0xb2c16d802f0fad)) (q (w 0x1d042ff402f801e 0x33340dd822f01e2 0x1c49380750622 0x8ac0184035801e) (w 0x115c0788741064a 0x8bc59f86e50d82 0xbc01a8391133e 0xb44218033070e))) (q (q (w 0x3c188802b124e 0x256c194851708c2 0xa43ff8951000e 0x944b5801112de) (w 0xae1da83e08053 0x5241ac85bd0891 0x10442dc402d800e 0x149c28185ed0c72)) (q (w 0x58432484670a52 0x19aa017c573000e 0x13cc31285f5073e 0x19c416582db0fae) (w 0x115c35c89ad0bc2 0x6c3ff88b91f52 0x3c0168011077a 0xde3cc8bf68067))))) (q (q (q (q (w 0x86c0cf8b95064a 0xcc1df8f2d06b6 0x19c41888001073e 0x1afc37189270bc2) (w 0x3ea422b86c10e2a 0xef400d87ff1172 0x3c003802d0022 0xe140f6802a8067)) (q (w 0x3c16d8e370fae 0x67c01b402b800e 0x9c41c287410536 0x3cb4117821b0bfe) (w 0xcc421802b167e 0x249c22b86bf0dc6 0xb47d480050ffe 0x22e433885e10036))) (q (q (w 0x4012896b12de 0x4400383bd0622 0x139a00dc00f0052 0x192400f8537027e) (w 0xef4305867d000e 0x17dc16e89f4803f 0x1f5a014c00f12b6 0xc4485811b0112)) (q (w 0x9bc13e8289050a 0x25bc194851708c2 0xae0d0800f000e 0x2ef46c283a313a5) (w 0x1184015881f0a8a 0x244400883290a2e 0x7c3ff8d2f1086 0x17dc00782dd12a2)))) (q (q (q (w 0xe741c8800712b6 0x944b78029072a 0x17dc69e402b8036 0x305c1ad802a805b) (w 0xe444cf822f005a 0x34bc42183110052 0x17dc00782dd12a2 0x6c012800712b6)) (q (w 0xe441c987848053 0xa449380350d42 0x7c3ff8d2f1086 0x3c4b782dd12a2) (w 0x1c012895b0bee 0x3ea459e401f8036 0x267c1f0822f03c6 0xbc49380350722))) (q (q (w 0x743ff800b1086 0x944ad896f003e 0xb7400880070622 0x42005c00f0036) (w 0x76a005c00b0c8a 0xabc20788871262 0x119400687eb0002 0x85c32e40118016)) (q (w 0x459c87b313ca 0x2c232800d0aba 0x1bbc32540118022 0x24d42b480171232) (w 0xabc207893d110e 0x44005800d0002 0x1fc43bd81a68023 0x2c00683110002))))))) (q (q (q (q (q (w 0x2c0068509000e 0x2fc400640118022 0x3c00882dd0016 0x112c00585e8801b) (w 0x3a8c000800b001a 0x2c004400d801a 0x2b9c36d85108013 0x139a008c9ad0ab6)) (q (w 0x37642b88229070a 0xb5c3fd8011125a 0x1e543cf871713ca 0x2594409864b0f42) (w 0x3c49a89310012 0x40068835029a 0x24dc3f88b93000e 0x2428487eb0002))) (q (q (w 0x95c0378446801b 0x188c10d82cb0b3a 0x18cc32785f51176 0x3c00086630cd2) (w 0x138440940118b7a 0x12d4008835b070e 0x24c42ad8b070b1e 0x1b8447b81011232)) (q (w 0x27943ca89ad0f42 0x24bc005864b0f3e 0xf2005c00f0002 0xf240a886f10616) (w 0xb2c2ce87fb0082 0xd6440980050bea 0x24b445c86710292 0x24c415789bd0016)))) (q (q (q (w 0x23dc0808919126a 0x1c5c16b8795135a 0x192c3d086c31a6e 0x240008937125e) (w 0x142400c800f001a 0x190401140058012 0x24bc49b864b000a 0x1600485090002)) (q (w 0x447080130fe1 0x4c5c74009800a 0x2600485a7000a 0x541158a151725) (w 0x56c32484a902c6 0x24ac49b859312be 0x1c188800111c2 0x58c487400b800a))) (q (q (w 0x25142c986490952 0x14003864311de 0x3cfc001400b8016 0x24b40bf8e890c96) (w 0x449788e1106a 0x190c0078005000e 0x9c1ba8950801b 0x400689371086)) (q (w 0x2600585170012 0x1614006c0211725 0x12c40008517000a 0x400585170012) (w 0x140008a3a8013 0x1274646892c801f 0x3c00489350006 0x4497864b0f2a))))) (q (q (w 0x32001c00b000e 0x1e540018f3d0ab6 0x145c002892f0c96 0xe321800b0002) (w 0xc49b85090015 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h26 h28 h44 h52 h58 h59 h63 h64 h92 h108 h110 h114 h115 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612671 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z823,Z1749,(R u63 Z2823 63)⟩,⟨⟨Z176,(R Z4012 u124 124),Z176,Z176⟩,(R u21 Z1078 21),Z1931,Z3318⟩,⟨⟨(R Z480 u26 26),Z4086,(R Z480 u26 26),(R Z480 u26 26)⟩,Z1225,(R u121 Z2102 121),Z3577⟩,⟨(R (R Z614 u92 92) u108 108),Z1542,(R Z2433 u127 127),Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z922 114),Z1775,Z2907⟩,⟨⟨Z193,(R Z4031 u124 124),Z193,Z193⟩,Z1129,Z1983,Z3351⟩,⟨⟨Z505,Z4108,Z505,Z505⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3641⟩,⟨Z671,(R u63 Z1566 63),(R u114 Z2579 114),Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3977,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R (R Z1839 u44 44) u52 52),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z335,Z4050,Z335,Z335⟩,(R u85 Z1167 85),Z2023,Z3437⟩,⟨⟨Z533,Z4128,Z533,Z533⟩,(R Z1389 u92 92),Z2340,Z3680⟩,⟨Z724,(R (R Z1628 u28 28) u64 64),(R u114 Z2689 114),Z3902⟩⟩,⟨⟨⟨Z149,Z3994,Z149,Z149⟩,(R Z1036 u92 92),(R u101 Z1892 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,Z1202,Z2048,Z3510⟩,⟨⟨Z557,Z4155,Z557,Z557⟩,Z1514,Z2391,Z3759⟩,⟨Z806,Z1656,(R u114 Z2790 114),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3944 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z827,Z1753,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z180,Z4018,Z180,Z180⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z3323⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,Z1229,(R (R Z2139 u41 41) u44 44),Z3602⟩,⟨Z618,Z1546,(R (R Z2456 u44 44) u64 64),Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3964 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z927 114),Z1791,Z2911⟩,⟨⟨Z286,(R Z4036 u26 26),Z286,Z286⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z3394⟩,⟨⟨Z513,Z4112,Z513,Z513⟩,Z1341,(R Z2219 u108 108),Z3652⟩,⟨(R Z692 u16 16),(R u63 Z1573 63),(R (R u114 Z2588 114) u122 122),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z985 u115 115),Z1850,(R u121 Z3041 121)⟩,⟨⟨Z345,Z4054,Z345,Z345⟩,Z1180,Z2029,Z3449⟩,⟨⟨Z542,(R Z4134 u115 115),Z542,Z542⟩,Z1393,Z2344,Z3708⟩,⟨Z751,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3906⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,(R Z1040 u92 92),(R u101 Z1898 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2052,Z3517⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,(R Z1525 u26 26),(R u63 Z2401 63),Z3763⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),Z2794,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z842 1) 21),(R u114 Z1757 114),Z2875⟩,⟨⟨Z184,Z4022,Z184,Z184⟩,(R u85 Z1106 85),Z1958,Z3328⟩,⟨⟨Z497,(R Z4097 u124 124),Z497,Z497⟩,(R u121 Z1265 121),(R (R Z2167 u108 108) u122 122),Z3616⟩,⟨Z647,Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3968,(R u65 Z68 65),(R u65 Z68 65)⟩,Z941,Z1809,(R u121 Z2938 121)⟩,⟨⟨(R Z296 u69 69),(R Z4040 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1999 101),Z3417⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2276,Z3660⟩,⟨Z700,Z1585,(R (R u114 Z2593 114) u122 122),Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1011 u28 28) u52 52),Z1867,(R u121 Z3150 121)⟩,⟨⟨(R Z379 u16 16),Z4059,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1191,Z2034,Z3467⟩,⟨⟨Z546,(R Z4138 u124 124),Z546,Z546⟩,(R u85 Z1475 85),Z2382,Z3719⟩,⟨Z771,Z1641,(R u101 (R u85 Z2745 85) 101),(R Z3911 u115 115)⟩⟩,⟨⟨⟨Z159,(R Z4004 u115 115),Z159,Z159⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z3304⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,Z1217,Z2056,Z3524⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1532,Z2413,Z3789⟩,⟨Z814,(R u101 (R u65 Z1703 65) 101),(R u114 Z2798 114),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3954 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R u65 Z875 65) 85),Z1770,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z189,(R Z4027 u115 115),Z189,Z189⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z3337⟩,⟨⟨Z501,Z4103,Z501,Z501⟩,(R u121 Z1277 121),Z2188,Z3620⟩,⟨Z660,Z1559,(R Z2485 u110 110),Z3860⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,Z954,(R Z1817 u115 115),(R u121 Z2942 121)⟩,⟨⟨Z331,(R Z4045 u26 26),Z331,Z331⟩,(R u85 Z1157 85),Z2017,Z3432⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,Z1384,(R Z2325 u110 110),Z3666⟩,⟨(R Z720 u110 110),(R Z1601 u127 127),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3898⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z402,Z4063,Z402,Z402⟩,Z1197,Z2044,Z3501⟩,⟨⟨Z551,(R Z4150 u115 115),Z551,Z551⟩,Z1496,Z2387,Z3746⟩,⟨Z775,Z1652,Z2768,Z3916⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z470,Z4082,Z470,Z470⟩,Z1221,Z2061,Z3546⟩,⟨Z592,Z1538,Z2426,Z3816⟩,⟨Z819,Z1725,Z2812,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,Z824,(R u114 Z1750 114),(R u63 Z2824 63)⟩,⟨⟨Z177,Z4013,Z177,Z177⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z3319⟩,⟨⟨(R Z484 u26 26),(R Z4089 u115 115),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1226,(R u121 Z2106 121),Z3578⟩,⟨(R (R Z615 u92 92) u108 108),Z1543,(R Z2434 u127 127),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3961,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,Z1785,Z2908⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z3384⟩,⟨⟨Z506,Z4109,Z506,Z506⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2196 u41 41) u59 59),Z3645⟩,⟨Z688,(R u63 Z1569 63),(R u114 Z2580 114),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3978 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R (R Z1842 u44 44) u52 52),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z336,Z4051,Z336,Z336⟩,(R u85 Z1168 85),Z2025,Z3439⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,(R Z1390 u92 92),Z2341,Z3689⟩,⟨(R Z747 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2692,Z3903⟩⟩,⟨⟨⟨Z150,Z3995,Z150,Z150⟩,(R Z1037 u92 92),(R u101 Z1894 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1203,Z2049,Z3512⟩,⟨⟨Z558,(R Z4156 u124 124),Z558,Z558⟩,Z1515,(R u63 Z2392 63),Z3760⟩,⟨Z807,(R Z1657 u92 92),(R u114 Z2791 114),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z829,(R u114 Z1754 114),Z2859⟩,⟨⟨Z181,Z4019,Z181,Z181⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z3325⟩,⟨⟨Z492,Z4094,Z492,Z492⟩,Z1230,Z2152,Z3613⟩,⟨(R Z643 u5 5),Z1547,(R (R Z2457 u16 16) u44 44),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z929 114),Z1796,(R u121 Z2935 121)⟩,⟨⟨Z287,(R Z4037 u26 26),Z287,Z287⟩,(R u21 Z1140 21),(R u101 Z1996 101),Z3395⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,Z1358,(R Z2220 u108 108),Z3654⟩,⟨(R Z693 u16 16),Z1580,(R (R u114 Z2589 114) u122 122),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3983 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z988 u115 115),Z1851,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,Z1182,Z2030,Z3454⟩,⟨⟨Z543,Z4135,Z543,Z543⟩,Z1447,Z2345,Z3710⟩,⟨Z760,Z1634,(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,(R Z1041 u92 92),(R u101 Z1901 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4074,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,Z2053,Z3519⟩,⟨⟨Z565,(R Z4162 u124 124),Z565,Z565⟩,Z1527,Z2404,Z3764⟩,⟨Z811,(R u37 (R u1 Z1672 1) 37),Z2795,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z862 65) 85),(R u114 Z1758 114),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z185,Z4023,Z185,Z185⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z3331⟩,⟨⟨Z498,(R Z4098 u124 124),Z498,Z498⟩,(R u121 Z1268 121),(R (R Z2168 u110 110) u122 122),Z3617⟩,⟨Z648,Z1554,(R (R Z2482 u108 108) u110 110),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3969,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R Z1812 u115 115),(R u121 Z2939 121)⟩,⟨⟨(R Z298 u69 69),(R Z4041 u26 26),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),Z2009,Z3424⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u37 Z2278 37),Z3661⟩,⟨Z708,Z1587,Z2613,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1013 u28 28) u52 52),(R Z1868 u108 108),Z3158⟩,⟨⟨Z399,Z4060,Z399,Z399⟩,Z1193,Z2035,Z3488⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,(R u85 Z1478 85),Z2383,Z3721⟩,⟨Z772,Z1642,(R u101 (R u85 Z2746 85) 101),Z3913⟩⟩,⟨⟨⟨Z160,Z4005,Z160,Z160⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z3305⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,Z1218,Z2057,Z3525⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,Z2415,Z3791⟩,⟨Z815,(R u101 (R u65 Z1704 65) 101),Z2803,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1771,Z2894⟩,⟨⟨Z190,Z4028,Z190,Z190⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z3339⟩,⟨⟨Z502,Z4104,Z502,Z502⟩,(R u121 Z1280 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3632⟩,⟨(R Z665 u69 69),(R u63 Z1560 63),(R Z2486 u108 108),Z3861⟩⟩,⟨⟨⟨Z88,(R Z3974 u115 115),Z88,Z88⟩,Z956,Z1818,(R u121 Z2943 121)⟩,⟨⟨Z332,(R Z4046 u26 26),Z332,Z332⟩,(R u85 Z1158 85),Z2019,Z3433⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,Z1386,Z2330,Z3668⟩,⟨(R Z721 u110 110),(R Z1603 u127 127),(R (R Z2619 u52 52) u59 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1022,(R u101 Z1889 101),Z3188⟩,⟨⟨Z403,Z4065,Z403,Z403⟩,Z1199,Z2045,Z3505⟩,⟨⟨Z554,(R (R Z4151 u115 115) u124 124),Z554,Z554⟩,Z1500,(R u63 Z2388 63),Z3752⟩,⟨Z776,(R Z1653 u92 92),Z2769,Z3918⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z472,Z4083,Z472,Z472⟩,Z1222,(R u121 Z2093 121),Z3550⟩,⟨Z602,Z1539,(R Z2429 u127 127),Z3817⟩,⟨Z820,Z1727,Z2813,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,Z825,Z1751,Z2829⟩,⟨⟨Z178,Z4014,Z178,Z178⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z3321⟩,⟨⟨Z488,(R Z4090 u115 115),Z488,Z488⟩,Z1227,Z2117,Z3579⟩,⟨(R (R Z616 u92 92) u108 108),Z1544,Z2435,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3962,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z924 114),Z1787,Z2909⟩,⟨⟨Z261,(R Z4034 u26 26),Z261,Z261⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z3388⟩,⟨⟨Z507,Z4110,Z507,Z507⟩,(R Z1339 u122 122),(R Z2217 u108 108),Z3649⟩,⟨Z690,(R u63 Z1571 63),(R u114 Z2583 114),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R (R Z1843 u44 44) u52 52),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z343,Z4052,Z343,Z343⟩,(R u85 Z1169 85),Z2026,Z3445⟩,⟨⟨Z539,(R Z4130 u124 124),Z539,Z539⟩,(R Z1391 u92 92),Z2342,Z3690⟩,⟨(R Z748 u16 16),(R (R Z1630 u16 16) u64 64),(R (R Z2698 u115 115) u124 124),Z3904⟩⟩,⟨⟨⟨Z151,Z3996,Z151,Z151⟩,Z1038,(R u101 Z1895 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u1 Z417 1),Z4070,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1205,Z2050,Z3514⟩,⟨⟨Z559,(R Z4157 u124 124),Z559,Z559⟩,Z1516,(R u63 Z2394 63),Z3761⟩,⟨Z808,(R Z1658 u92 92),(R u114 Z2792 114),(R Z3923 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,(R u114 Z1755 114),Z2862⟩,⟨⟨Z182,Z4020,Z182,Z182⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z3326⟩,⟨⟨Z495,Z4095,Z495,Z495⟩,Z1231,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3614⟩,⟨(R Z644 u5 5),Z1550,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,Z930,Z1798,(R u121 Z2936 121)⟩,⟨⟨Z288,(R Z4038 u26 26),Z288,Z288⟩,(R u21 Z1141 21),(R u101 Z1997 101),Z3399⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,(R (R Z1362 u25 25) u28 28),(R Z2221 u108 108),Z3656⟩,⟨(R Z694 u16 16),Z1582,(R (R u114 Z2591 114) u122 122),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3984 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,(R Z1865 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,Z1187,Z2031,Z3458⟩,⟨⟨Z544,Z4136,Z544,Z544⟩,(R u21 Z1449 21),Z2349,Z3715⟩,⟨Z763,Z1635,(R u101 (R u85 Z2736 85) 101),Z3908⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2054,Z3521⟩,⟨⟨Z567,Z4163,Z567,Z567⟩,Z1529,Z2409,Z3784⟩,⟨Z812,(R u101 (R u65 Z1692 65) 101),(R u114 Z2796 114),Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z868 65) 85),Z1760,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z186,Z4024,Z186,Z186⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z3333⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,(R u121 Z1271 121),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3618⟩,⟨Z656,(R u63 Z1557 63),(R (R Z2483 u108 108) u110 110),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3970,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R Z1814 u115 115),(R u121 Z2940 121)⟩,⟨⟨Z305,(R (R Z4043 u26 26) u115 115),Z305,Z305⟩,Z1154,Z2011,Z3427⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3663⟩,⟨Z718,Z1591,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1014 u28 28) u52 52),(R Z1869 u108 108),(R u58 Z3177 58)⟩,⟨⟨Z400,Z4061,Z400,Z400⟩,Z1195,Z2042,Z3495⟩,⟨⟨Z548,(R Z4148 u115 115),Z548,Z548⟩,(R u85 Z1481 85),(R u63 Z2385 63),Z3722⟩,⟨Z773,Z1646,Z2753,Z3914⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z3306⟩,⟨⟨Z463,Z4080,Z463,Z463⟩,Z1219,Z2058,Z3540⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1536,Z2417,Z3792⟩,⟨Z816,Z1712,Z2806,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z908 u26 26) u50 50),Z1773,Z2902⟩,⟨⟨Z191,Z4029,Z191,Z191⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z3341⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,Z1331,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3635⟩,⟨(R Z669 u69 69),(R u63 Z1562 63),(R (R Z2487 u108 108) u110 110),Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3975,(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,Z1822,(R u121 Z2944 121)⟩,⟨⟨Z333,(R (R Z4047 u26 26) u124 124),Z333,Z333⟩,(R u85 Z1159 85),Z2020,Z3434⟩,⟨⟨Z531,(R Z4126 u115 115),Z531,Z531⟩,Z1387,Z2332,Z3670⟩,⟨(R Z722 u110 110),Z1606,(R u114 Z2685 114),Z3900⟩⟩,⟨⟨⟨Z139,Z3992,Z139,Z139⟩,Z1027,(R u101 Z1890 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z404,Z4066,Z404,Z404⟩,Z1200,Z2046,Z3506⟩,⟨⟨Z555,(R Z4152 u115 115),Z555,Z555⟩,Z1503,Z2389,Z3756⟩,⟨Z804,(R Z1654 u92 92),(R Z2775 u50 50),Z3919⟩⟩,⟨⟨⟨Z174,Z4010,Z174,Z174⟩,Z1076,(R u37 Z1913 37),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z474,Z4084,Z474,Z474⟩,Z1223,(R u121 Z2096 121),Z3572⟩,⟨(R Z612 u92 92),Z1540,(R Z2431 u127 127),Z3821⟩,⟨Z821,(R Z1735 u50 50),(R u63 Z2814 63),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z826,(R u114 Z1752 114),Z2842⟩,⟨⟨Z179,(R Z4017 u26 26),Z179,Z179⟩,(R u21 Z1083 21),(R u101 Z1935 101),Z3322⟩,⟨⟨Z489,Z4092,Z489,Z489⟩,Z1228,Z2135,Z3601⟩,⟨(R (R Z617 u92 92) u108 108),Z1545,Z2437,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3963,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z925 114),Z1788,Z2910⟩,⟨⟨Z284,(R Z4035 u26 26),Z284,Z284⟩,(R u21 Z1132 21),(R u101 Z1987 101),Z3390⟩,⟨⟨Z512,(R Z4111 u124 124),Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),(R Z2218 u108 108),Z3651⟩,⟨Z691,(R u63 Z1572 63),(R u114 Z2586 114),Z3874⟩⟩,⟨⟨⟨Z113,Z3981,Z113,Z113⟩,Z979,(R (R Z1844 u44 44) u52 52),(R u58 (R (R Z2972 u26 26) u50 50) 58)⟩,⟨⟨Z344,Z4053,Z344,Z344⟩,(R u85 Z1170 85),Z2028,Z3447⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,(R Z1392 u92 92),Z2343,Z3707⟩,⟨(R Z749 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2700,Z3905⟩⟩,⟨⟨⟨Z152,Z3997,Z152,Z152⟩,(R Z1039 u92 92),(R u101 Z1896 101),(R u63 Z3231 63)⟩,⟨⟨(R u65 Z434 65),(R Z4072 u115 115),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,Z2051,Z3515⟩,⟨⟨Z560,Z4158,Z560,Z560⟩,Z1520,(R u63 Z2399 63),Z3762⟩,⟨Z809,Z1659,Z2793,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),Z1756,Z2869⟩,⟨⟨Z183,Z4021,Z183,Z183⟩,(R u85 Z1105 85),(R Z1957 u110 110),Z3327⟩,⟨⟨Z496,Z4096,Z496,Z496⟩,Z1232,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3615⟩,⟨Z645,Z1551,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,Z1800,(R u121 Z2937 121)⟩,⟨⟨Z291,(R Z4039 u26 26),Z291,Z291⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z3412⟩,⟨⟨Z517,(R Z4117 u115 115),Z517,Z517⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2222,Z3658⟩,⟨Z698,Z1584,(R (R u114 Z2592 114) u122 122),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1010 u28 28),(R Z1866 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R Z378 u16 16),(R Z4058 u115 115),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1189,Z2033,Z3465⟩,⟨⟨Z545,Z4137,Z545,Z545⟩,(R u21 Z1455 21),Z2354,Z3716⟩,⟨Z769,Z1640,(R u101 (R u85 Z2742 85) 101),Z3909⟩⟩,⟨⟨⟨Z158,(R Z4003 u115 115),Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z455,(R Z4076 u124 124),Z455,Z455⟩,Z1216,Z2055,Z3522⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4165 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1530,Z2412,Z3787⟩,⟨Z813,(R u101 (R u65 Z1698 65) 101),(R u114 Z2797 114),Z3928⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R u85 (R u65 Z873 65) 85),Z1765,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z187,Z4025,Z187,Z187⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z3335⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,(R u121 Z1274 121),Z2170,Z3619⟩,⟨Z657,Z1558,(R (R Z2484 u108 108) u110 110),Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,(R Z1815 u115 115),(R u121 Z2941 121)⟩,⟨⟨(R Z326 u5 5),(R Z4044 u26 26),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1156 85),Z2016,Z3428⟩,⟨⟨Z521,(R Z4121 u124 124),Z521,Z521⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2317 101),Z3665⟩,⟨(R Z719 u110 110),Z1596,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1015 u28 28) u52 52),(R Z1870 u108 108),Z3178⟩,⟨⟨Z401,(R Z4062 u124 124),Z401,Z401⟩,Z1196,Z2043,Z3500⟩,⟨⟨Z550,(R Z4149 u115 115),Z550,Z550⟩,(R u85 Z1487 85),Z2386,Z3724⟩,⟨Z774,Z1647,Z2767,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z164,Z4007,Z164,Z164⟩,(R u85 Z1066 85),(R u37 Z1909 37),Z3310⟩,⟨⟨Z466,Z4081,Z466,Z466⟩,Z1220,Z2060,Z3545⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1537,Z2421,Z3810⟩,⟨Z817,Z1723,(R u63 Z2811 63),(R Z3933 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3958 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z920,Z1774,Z2906⟩,⟨⟨Z192,Z4030,Z192,Z192⟩,Z1128,(R u37 Z1972 37),Z3347⟩,⟨⟨Z504,(R Z4107 u115 115),Z504,Z504⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3639⟩,⟨(R Z670 u69 69),(R u63 Z1563 63),(R u114 Z2573 114),Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,Z1825,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z334,(R Z4048 u26 26),Z334,Z334⟩,(R u85 Z1166 85),Z2022,Z3436⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,(R Z1388 u92 92),Z2333,Z3672⟩,⟨(R Z723 u110 110),(R (R Z1627 u16 16) u28 28),(R u114 Z2686 114),(R Z3901 u26 26)⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,Z1034,(R u101 Z1891 101),(R Z3206 u122 122)⟩,⟨⟨Z405,Z4067,Z405,Z405⟩,Z1201,Z2047,Z3508⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,Z1504,(R u63 Z2390 63),Z3758⟩,⟨Z805,(R Z1655 u92 92),(R Z2778 u50 50),Z3920⟩⟩,⟨⟨⟨Z175,(R Z4011 u124 124),Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1914 37),Z3317⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,Z1224,(R u121 Z2100 121),Z3575⟩,⟨(R Z613 u108 108),Z1541,(R Z2432 u127 127),Z3823⟩,⟨Z822,(R Z1737 u50 50),(R u63 Z2815 63),(R Z3937 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
