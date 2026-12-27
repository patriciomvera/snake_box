import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449576) (lf 155653) (lf 155653)) (lf 368677) (lf 8191327264458147414166) (lf 3277077)) (node (node (lf 86321394720901) (lf 14362116182) (lf 86321394720901) (lf 86321394720901)) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3408201)) (node (lf 47832447000599) (lf 1859779) (lf 1925227) (lf 3539315)) (node (lf 88521156264080) (lf 6375989319) (lf 8523833403) (lf 117658213859356))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 6376104027) (lf 3178789)) (node (node (lf 14161207443) (lf 17046683748) (lf 14161207443) (lf 14161207443)) (lf 483355) (lf 52232641437727) (lf 3473749)) (node (lf 118209782145159) (lf 47833655336967) (lf 1135037413930401964) (lf 3473791)) (node (lf 55528088969221) (lf 44535388905489) (lf 140754468831452) (lf 14227767326))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 97318457409680) (lf 51133398294557) (lf 3227955)) (node (lf 46732801122309) (lf 1564735) (lf 1585320401457348688) (lf 3375457)) (node (lf 88520954912905) (lf 745549) (lf 2105521) (lf 15771762704)) (node (lf 56628540137479) (lf 6107586579) (lf 9445881518900173848766) (lf 1335363))) (node (node (node (lf 1122313) (lf 15033172040) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 139103322218715) (lf 3375425)) (node (lf 99516339626117) (lf 140200551866551) (lf 9445746397715736690848) (lf 3457383)) (node (lf 1286173) (lf 5436448781) (lf 2089207) (lf 10201366552)) (node (lf 876603) (lf 990910679573217428) (lf 3260675) (lf 16912449571)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 11879686285) (lf 9076798001593970114710) (lf 3408153)) (node (node (lf 113811198713999) (lf 138552827412566) (lf 113811198713999) (lf 113811198713999)) (lf 7010591510958326464662) (lf 69825498701915) (lf 3539273)) (node (lf 47830836371463) (lf 55531042054213) (lf 1007723) (lf 3219847)) (node (lf 303139) (lf 14966989007) (lf 16980598971) (lf 10469859356))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 14967087323) (lf 3375401)) (node (node (lf 46730922074131) (lf 17046683750) (lf 46730922074131) (lf 46730922074131)) (lf 12819325107) (lf 105785658223678075989245982) (lf 3408215)) (node (lf 963870385950048390) (lf 98530627489893313900199942) (lf 13503516619794991923246) (lf 85771570872336)) (node (lf 88255274414894044026257412) (lf 15101206735) (lf 1720444884832075838) (lf 835614))) (node (node (node (lf 2617434119) (lf 1597540) (lf 2617434119) (lf 2617434119)) (lf 3557187603) (lf 53332555767837) (lf 3473717)) (node (lf 86321931657363) (lf 4228309039) (lf 193520556818512) (lf 3490145)) (node (lf 119309428072601) (lf 1679555) (lf 1007667) (lf 10200793112)) (node (lf 100066766635142) (lf 14698602707) (lf 2105599) (lf 14227767331))) (node (node (node (lf 40134925950983) (lf 1925192) (lf 40134925950983) (lf 40134925950983)) (lf 101716973625493) (lf 139103053766813) (lf 3522881)) (node (lf 6641530511650192507012) (lf 139650796044462) (lf 55531981545509) (lf 3244397)) (node (lf 88521223348365) (lf 14027432133) (lf 17114783927) (lf 138548666662936)) (node (lf 1925293) (lf 1761367) (lf 3416479) (lf 12080021544)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 1062946280693858444) (lf 15101272279) (lf 3522841)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9076653869361651826838) (lf 53332690001951) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 55531042021381) (lf 2056427) (lf 3441021)) (node (lf 1351843) (lf 13893165199) (lf 2072701) (lf 286750))) (node (node (node (lf 10000375941) (lf 15772074038) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 16846151899) (lf 3506473)) (node (node (lf 29139004497941) (lf 17047576702) (lf 29139004497941) (lf 29139004497941)) (lf 1024059) (lf 140202833862871) (lf 3539287)) (node (lf 1261021641035644936) (lf 113263053914246) (lf 1144045712696787118) (lf 100065222246416)) (node (lf 1368103) (lf 123709085556881) (lf 141304358887615) (lf 17046683678))) (node (node (node (lf 10134560903) (lf 1597547) (lf 10134560903) (lf 10134560903)) (lf 12282405043) (lf 68725718556749) (lf 3408183)) (node (lf 117108525670547) (lf 8523341871) (lf 123710025113761) (lf 3391845)) (node (lf 7969822186296669536392) (lf 1925327) (lf 1666398938913718322) (lf 98966247473176)) (node (lf 26940786647049) (lf 51132995510293) (lf 17249050849) (lf 15033172003))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (lf 99517749035156) (lf 139103322218701) (lf 3293509)) (node (lf 17044108140563) (lf 1597507) (lf 1603340847750348836) (lf 3244399)) (node (lf 990879889489035404) (lf 15906480325) (lf 2105529) (lf 10940022812)) (node (lf 1532067) (lf 1540278906820018198) (lf 3514795) (lf 589864)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 3288719375) (lf 123709622493337) (lf 3326235)) (node (node (lf 1812127763) (lf 835684) (lf 1812127763) (lf 1812127763)) (lf 12416639129) (lf 69825364451415) (lf 3211601)) (node (lf 100615582834823) (lf 1630279) (lf 13429720636300764741676) (lf 3359103)) (node (lf 1351717) (lf 1712209) (lf 1153060609606910172) (lf 12214255646))) (node (node (node (lf 13221666949) (lf 1597512) (lf 13221666949) (lf 13221666949)) (lf 3288703017) (lf 53332555817045) (lf 3244331)) (node (lf 46732801155093) (lf 368669) (lf 1008928926708973774) (lf 3277149)) (node (lf 153933305774088) (lf 1477224663142154308) (lf 2105581) (lf 123154966773776)) (node (lf 30239321546759) (lf 6107603027) (lf 9445881521099734106334) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 17046683715) (lf 13355835527) (lf 13355835527)) (lf 12282388627) (lf 105181121531399715726917660) (lf 3522871)) (node (lf 117108525703317) (lf 34638307647519) (lf 9445746397716005191888) (lf 3539301)) (node (lf 10404224882845128286226) (lf 1679437) (lf 2056403) (lf 10201137176)) (node (lf 1333091880732491784) (lf 1531274456545656852) (lf 3187075) (lf 835619))) (node (node (node (lf 84122371432583) (lf 15772319828) (lf 84122371432583) (lf 84122371432583)) (lf 34638307581975) (lf 121510330736797) (lf 3227975)) (node (lf 30238650343447) (lf 811075) (lf 1612349146651181094) (lf 3482023)) (node (lf 88521223381137) (lf 5436465223) (lf 8523849851) (lf 10469531676)) (node (lf 3288703013) (lf 119311441748119) (lf 3383707) (lf 819240))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 9076798002144061571222) (lf 3211543)) (node (node (lf 112710479126669) (lf 14362132566) (lf 112710479126669) (lf 112710479126669)) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3424585)) (node (lf 47830836371475) (lf 1613893) (lf 893035) (lf 3252619)) (node (lf 123156108116120) (lf 7449731143) (lf 8255135803) (lf 123155772080156))) (node (node (node (lf 4630683653) (lf 12214403126) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 6241869851) (lf 3227941)) (node (node (lf 1220629) (lf 876646) (lf 1220629) (lf 1220629)) (lf 1007675) (lf 69825364418591) (lf 3490133)) (node (lf 819738705199775878) (lf 56629748359175) (lf 1957999) (lf 3506559)) (node (lf 55528894341157) (lf 53331750363153) (lf 2089087) (lf 14362001438))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 68725718605853) (lf 3277107)) (node (lf 83417800140907063963435012) (lf 4228341815) (lf 1585320401457348688) (lf 3408225)) (node (lf 101715631349909) (lf 876623) (lf 1153052362329948336) (lf 138548129792016)) (node (lf 88858040197222780681601030) (lf 14430150867) (lf 17249067261) (lf 1597603))) (node (node (node (lf 13745036271623) (lf 819272) (lf 13745036271623) (lf 13745036271623)) (lf 3557072917) (lf 123709890977949) (lf 3408193)) (node (lf 117108525670533) (lf 140200551833775) (lf 9445746396616225063072) (lf 3506535)) (node (lf 1946378261) (lf 6241755205) (lf 2023639) (lf 10201382936)) (node (lf 10994736881380318609442) (lf 972894631594852500) (lf 3293443) (lf 16912769148)))) (node (node (node (node (lf 1597573) (lf 12080185396) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 123709622509781) (lf 3424537)) (node (node (lf 7674566190327676371080) (lf 139652339056726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076653869361651925158) (lf 53332690034719) (lf 3162443)) (node (lf 47832447049751) (lf 46734143692805) (lf 1941739) (lf 3375485)) (node (lf 319523) (lf 16040730831) (lf 17114816731) (lf 15771861020))) (node (node (node (lf 10000343173) (lf 12214632502) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 16846135515) (lf 3408169)) (node (node (lf 46731190509587) (lf 16912449643) (lf 46731190509587) (lf 46731190509587)) (lf 1126004372998078618) (lf 123710025195735) (lf 3424599)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 13503584176538449985582) (lf 9663922192)) (node (lf 98967590576290) (lf 123709085573265) (lf 1720444884831944766) (lf 876574))) (node (node (node (lf 4764917767) (lf 835651) (lf 4764917767) (lf 4764917767)) (lf 3959873587) (lf 68725987057741) (lf 3506485)) (node (lf 99516071190675) (lf 4228309023) (lf 193520556802128) (lf 3514795)) (node (lf 6789122479188201341064) (lf 1794253) (lf 811091) (lf 10200834072)) (node (lf 26940786663461) (lf 14430134419) (lf 17249067233) (lf 14228414548))) (node (node (node (lf 22541666164741) (lf 16912449608) (lf 22541666164741) (lf 22541666164741)) (lf 101167217918116) (lf 123709890928845) (lf 3547567)) (node (lf 7822122132367603810436) (lf 139650796011694) (lf 1603340847750594628) (lf 3309933)) (node (lf 121506840682645) (lf 14832771277) (lf 16577650871) (lf 139648178307096)) (node (lf 1433763) (lf 52232641372183) (lf 3449251) (lf 12214255656)))) (node (node (node (node (lf 1335443) (lf 12080414772) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 123709622509721) (lf 3244315)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 9076653868811560468630) (lf 69825498701903) (lf 3293515)) (node (lf 84023517546408279781031942) (lf 97926090784102505085681668) (lf 1941613) (lf 3473789)) (node (lf 1368227) (lf 16040845519) (lf 8389501021) (lf 1335326))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715618958) (lf 14967070875) (lf 3522857)) (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 434221) (lf 140202833862863) (lf 3359067)) (node (lf 153933305790484) (lf 40136939708425) (lf 1958125) (lf 9664266256)) (node (lf 30239724216359) (lf 15101206673) (lf 141304358756543) (lf 327715))) (node (node (node (lf 11208302727) (lf 1925315) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 51132995575837) (lf 3424567)) (node (lf 117110136283283) (lf 8523341855) (lf 141302345490593) (lf 3424613)) (node (lf 7969822190145161576584) (lf 1794243) (lf 2056439) (lf 100065759117336)) (node (lf 1333091880732508196) (lf 1531274456545771588) (lf 17249050849) (lf 15033720928))) (node (node (node (lf 40133852274697) (lf 14227898452) (lf 40133852274697) (lf 40133852274697)) (lf 101167217803412) (lf 123709890863261) (lf 3342661)) (node (lf 30238247673875) (lf 565315) (lf 61029808365639) (lf 3285391)) (node (lf 10551960982613777399830) (lf 13758931085) (lf 1777849) (lf 10469310492)) (node (lf 1925307) (lf 1540282755446259734) (lf 3522821) (lf 14227767336)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 14564368537) (lf 3359007)) (node (node (lf 3422740499) (lf 876644) (lf 3422740499) (lf 3422740499)) (lf 12416622745) (lf 52232909938719) (lf 3375445)) (node (lf 118207768879239) (lf 47834058006599) (lf 13429788191944845393964) (lf 3383707)) (node (lf 55528357437477) (lf 53331750412361) (lf 140754468946156) (lf 548894))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 3288670225) (lf 68725987057755) (lf 3260715)) (node (lf 29139004465157) (lf 1024045) (lf 1144037465621479630) (lf 3293533)) (node (lf 101715094462613) (lf 1477220814650114056) (lf 1941713) (lf 9664495632)) (node (lf 56628540153895) (lf 5704933395) (lf 9445881521099734106302) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 105181121517887267174711324) (lf 3244349)) (node (lf 99516071190661) (lf 69823216672815) (lf 8302034753247350751392) (lf 3359079)) (node (lf 10404369013426366930962) (lf 5436448837) (lf 2056371) (lf 116558433779736)) (node (lf 385069) (lf 121510599237781) (lf 3195139) (lf 1335398))) (node (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 1396149973036711974) (lf 139103053717661) (lf 3293511)) (node (lf 47830836387863) (lf 1614019) (lf 13208364209366475784230) (lf 3359091)) (node (lf 123705863938201) (lf 6376005711) (lf 8389615707) (lf 13087506460)) (node (lf 401453) (lf 122610110881943) (lf 3326221) (lf 835624))))) (node (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 892973) (lf 9076770979996205891734) (lf 3277079)) (node (node (lf 918828892453707908) (lf 14362173526) (lf 918828892453707908) (lf 918828892453707908)) (lf 101717107957911) (lf 1826911) (lf 3457353)) (node (lf 47832446984211) (lf 46734412161093) (lf 909419) (lf 3449251)) (node (lf 123156108116112) (lf 7449862223) (lf 17114833147) (lf 10469802012))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 6376087635) (lf 3227943)) (node (node (lf 15944596496403) (lf 1925222) (lf 15944596496403) (lf 15944596496403)) (lf 4228341811) (lf 69825364353055) (lf 3539285)) (node (lf 963853893275631750) (lf 56630687948871) (lf 69826438291535) (lf 3539327)) (node (lf 55528894275589) (lf 12396576851988690042896) (lf 69826438225983) (lf 15033171998))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 53332555767885) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 4228341791) (lf 193520556818524) (lf 3440993)) (node (lf 119307817394325) (lf 12175328519692063703106) (lf 1007715) (lf 139647641436176)) (node (lf 100067236438178) (lf 14698586323) (lf 17249067261) (lf 589859))) (node (node (node (lf 22541666164743) (lf 835656) (lf 22541666164743) (lf 22541666164743)) (lf 1387137825643986964) (lf 139103053766869) (lf 3440961)) (node (lf 117110136348821) (lf 105015844192430) (lf 6913040483) (lf 3539303)) (node (lf 6241361947) (lf 7315497029) (lf 2023607) (lf 10201423896)) (node (lf 1433773) (lf 990909030104334484) (lf 3326211) (lf 17046683683)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 14564384981) (lf 3473689)) (node (node (lf 7674638247921714299016) (lf 15033204832) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653869361651925142) (lf 53332690001999) (lf 3195211)) (node (lf 47832446984199) (lf 55530236715013) (lf 1958123) (lf 3391869)) (node (lf 417827) (lf 14966972615) (lf 17114816699) (lf 138548935098396))) (node (node (node (lf 11074084997) (lf 12214648886) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 14832853147) (lf 3424553)) (node (node (lf 46732801122323) (lf 16913358972) (lf 46732801122323) (lf 46732801122323)) (lf 483381) (lf 140202833862875) (lf 3473751)) (node (lf 13745439023113) (lf 98531217821735768159698950) (lf 17114718415) (lf 9664004112)) (node (lf 94569074278532) (lf 14027448465) (lf 1720444884026638398) (lf 1925150))) (node (node (node (lf 4765048839) (lf 1597542) (lf 4765048839) (lf 4765048839)) (lf 3691405331) (lf 53332555702301) (lf 3522869)) (node (lf 117108257235091) (lf 8523341879) (lf 141302345490653) (lf 3539297)) (node (lf 7969714099905612644488) (lf 1695939) (lf 811059) (lf 10939990040)) (node (lf 22542605918217) (lf 8043744303020015894674) (lf 17249067233) (lf 14362001443))) (node (node (node (lf 40133852209157) (lf 17046683720) (lf 40133852209157) (lf 40133852209157)) (lf 101167217918100) (lf 139103322218709) (lf 3178821)) (node (lf 7822230220957683957892) (lf 516145) (lf 1603340847750594596) (lf 3342701)) (node (lf 121506572181645) (lf 15906513101) (lf 2023609) (lf 10469228572)) (node (lf 1532079) (lf 1540282755446358086) (lf 3457285) (lf 548904)))) (node (node (node (node (lf 1597587) (lf 12080431156) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14564384921) (lf 3277083)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 101717107974297) (lf 53332689936415) (lf 3342667)) (node (lf 100615582834835) (lf 112163408068740) (lf 68726792429645) (lf 3506557)) (node (lf 1466531) (lf 14966972559) (lf 1711436586065690716) (lf 327710))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 9224371956933029675162) (lf 3162411)) (node (lf 29138736029701) (lf 434205) (lf 140202699612375) (lf 3391835)) (node (lf 1261021641035644936) (lf 44535120453641) (lf 1958097) (lf 116557896908816)) (node (lf 25841275035655) (lf 1728595) (lf 140204578693311) (lf 1335336))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 68725718556701) (lf 3473719)) (node (lf 86321931657349) (lf 69823216705591) (lf 123709890961569) (lf 3457381)) (node (lf 7969822190145161560200) (lf 1925339) (lf 2023635) (lf 10201096216)) (node (lf 1333088032240467976) (lf 1531274456545771540) (lf 2105569) (lf 819235))) (node (node (node (lf 40134926016521) (lf 14227914836) (lf 40134926016521) (lf 40134926016521)) (lf 1499191) (lf 139103322218653) (lf 3162439)) (node (lf 47830433718291) (lf 581699) (lf 61029808136231) (lf 3309935)) (node (lf 10551960982613777399822) (lf 14832738445) (lf 140753998905528) (lf 98966515908636)) (node (lf 1053944579064430754) (lf 12617996332616565440534) (lf 3547567) (lf 14362001448)))) (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 15101272217) (lf 3490079)) (node (node (lf 5570224147) (lf 1925220) (lf 5570224147) (lf 5570224147)) (lf 101717040857240) (lf 69825364451359) (lf 3391829)) (node (lf 118209782161559) (lf 56630151028807) (lf 16980484301) (lf 3408255)) (node (lf 29139809902597) (lf 44535523123217) (lf 140754468946140) (lf 1597470))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 11879702673) (lf 53332555816989) (lf 3309867)) (node (lf 46731190509573) (lf 1024029) (lf 1843297) (lf 3211615)) (node (lf 88520954929289) (lf 1477224663142154248) (lf 1941681) (lf 9664512016)) (node (lf 56627600613383) (lf 6107619411) (lf 9445881521099733975230) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 14227767368) (lf 13355901063) (lf 13355901063)) (lf 3557187621) (lf 105181121531399715324264476) (lf 3277117)) (node (lf 117108257235077) (lf 69823216672799) (lf 9445746397716005191840) (lf 3408231)) (node (lf 119857237680274) (lf 6241787981) (lf 1728691) (lf 117657945423896)) (node (lf 483373) (lf 121510330671253) (lf 3227907) (lf 1335403))) (node (node (node (lf 83572078723204) (lf 139652204838996) (lf 83572078723204) (lf 83572078723204)) (lf 1396149973036711958) (lf 139103053652125) (lf 3342663)) (node (lf 30238247673863) (lf 1630403) (lf 1612345298024710182) (lf 3391859)) (node (lf 123705863938193) (lf 7449747535) (lf 8389615675) (lf 10469572636)) (node (lf 3288702989) (lf 122609976631495) (lf 3293455) (lf 876584))))) (node (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 9076798002144061472918) (lf 3375385)) (node (node (lf 9961593105863934074886) (lf 15772336214) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 105015777091735) (lf 53332690034775) (lf 3490121)) (node (lf 30238650327047) (lf 55530505183301) (lf 876643) (lf 3187075)) (node (lf 1335331) (lf 14027448519) (lf 16980599003) (lf 10469818396))) (node (node (node (lf 78582687194285503361908741) (lf 117659958689846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468943) (lf 104576584825608357357961242) (lf 3309863)) (node (node (lf 29138736029715) (lf 16912449638) (lf 29138736029715) (lf 29138736029715)) (lf 8254906427) (lf 105784551419033653416149022) (lf 3359063)) (node (lf 963870386017198226) (lf 56630687883271) (lf 69826438291503) (lf 83572547584016)) (node (lf 88253503491431971867082756) (lf 12396644407632502292496) (lf 1720444884832075870) (lf 819230))) (node (node (node (lf 2617368583) (lf 819267) (lf 2617368583) (lf 2617368583)) (lf 3959857203) (lf 68725987057749) (lf 3391797)) (node (lf 83418980840616371454885892) (lf 8523341883) (lf 1585320401457348688) (lf 3473761)) (node (lf 101715094446217) (lf 1695949) (lf 1007699) (lf 85772107743256)) (node (lf 95668720124038) (lf 14295916691) (lf 141304359002337) (lf 1335368))) (node (node (node (lf 40133852209159) (lf 876616) (lf 40133852209159) (lf 40133852209159)) (lf 101716973740181) (lf 121510733455517) (lf 3506497)) (node (lf 117110136283269) (lf 139650796044470) (lf 128658095751330) (lf 3178861)) (node (lf 6241361941) (lf 7315628109) (lf 17114783959) (lf 15771828248)) (node (lf 1532077) (lf 990910679573102740) (lf 3350935) (lf 17046986878)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 119311441764505) (lf 3490073)) (node (node (lf 7674638256168252850316) (lf 15033221216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9076626847213796245654) (lf 69825498701911) (lf 3244363)) (node (lf 84022336846697872777953286) (lf 55531042086981) (lf 1925347) (lf 3416479)) (node (lf 811043) (lf 16040714439) (lf 9372081034554964132026) (lf 139648446742556))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 14967070931) (lf 3457321)) (node (node (lf 15944596496389) (lf 17046683755) (lf 15944596496389) (lf 15944596496389)) (lf 483357) (lf 123710025162959) (lf 3490135)) (node (lf 1261021641035644936) (lf 118211393151111) (lf 17114718383) (lf 98965710602256)) (node (lf 98967120789636) (lf 15101206733) (lf 14093884496544365527102) (lf 16912449566))) (node (node (node (lf 79187223900077411688054791) (lf 1925187) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 92484965266054652776169490) (lf 68725987057693) (lf 3359031)) (node (lf 99516339626131) (lf 4228243487) (lf 123710025212065) (lf 3375461)) (node (lf 7969822190145161576596) (lf 1794255) (lf 679987) (lf 10200875032)) (node (lf 26940786663433) (lf 1744981) (lf 2105597) (lf 14362632278))) (node (node (node (lf 40134925950981) (lf 117661971955796) (lf 40134925950981) (lf 40134925950981)) (lf 828761849185206420) (lf 123709890928797) (lf 3227973)) (node (lf 1237015) (lf 21475344432) (lf 1603336999258325028) (lf 3211631)) (node (lf 990878240020267148) (lf 14832738501) (lf 2105561) (lf 10469269532)) (node (lf 1925295) (lf 1540282755446358038) (lf 3482023) (lf 1597480)))) (node (node (node (node (lf 873787397950718084) (lf 12080472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 15101272277) (lf 3293467)) (node (node (lf 5570207763) (lf 139653010145376) (lf 5570207763) (lf 5570207763)) (lf 12416639157) (lf 69825498701855) (lf 3178833)) (node (lf 118207768879251) (lf 116561454579844) (lf 68726792429613) (lf 3539325)) (node (lf 1859747) (lf 8781650092566125265038) (lf 139105067180253) (lf 12080021534))) (node (node (node (lf 11074183301) (lf 589891) (lf 11074183301) (lf 11074183301)) (lf 3288719401) (lf 1810525) (lf 3195179)) (node (lf 46730922074117) (lf 1024053) (lf 140202699579599) (lf 3178845)) (node (lf 153933305790472) (lf 44535120437257) (lf 1958065) (lf 117657408552976)) (node (lf 56628003282983) (lf 5839167571) (lf 140203773386943) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 12550856883) (lf 105181121531399715726983196) (lf 3506487)) (node (lf 99516339658901) (lf 69823216705567) (lf 123709890896033) (lf 3506533)) (node (lf 32437673631771) (lf 1053962173398220994) (lf 2023603) (lf 13087473688)) (node (lf 1333091880732508168) (lf 1531270608053633044) (lf 3162371) (lf 1335396))) (node (node (node (lf 40134926082057) (lf 14227955796) (lf 40134926082057) (lf 40134926082057)) (lf 30239992635415) (lf 139103053717709) (lf 3211591)) (node (lf 17044108140551) (lf 680003) (lf 1612349146651181126) (lf 3342703)) (node (lf 10551960982613777367054) (lf 1695823) (lf 2056315) (lf 100066027552796)) (node (lf 1417261) (lf 122610110882003) (lf 3358983) (lf 15033172008)))) (node (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 1008925627905638552) (lf 3522847)) (node (node (lf 10134659219) (lf 16912449636) (lf 10134659219) (lf 10134659219)) (lf 516155) (lf 69825364418639) (lf 3424597)) (node (lf 118209782145171) (lf 56630687899719) (lf 16980484269) (lf 3441023)) (node (lf 55528894308389) (lf 53331750395977) (lf 139105000063196) (lf 589854))) (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 11879686289) (lf 68725718605909) (lf 3326251)) (node (lf 46732801187861) (lf 11658900732827557789724) (lf 53332690051153) (lf 3318163)) (node (lf 101715631349911) (lf 1477224663142137864) (lf 2105553) (lf 9664552976)) (node (lf 56628540203047) (lf 5839151123) (lf 9445881521099197104318) (lf 1597475))) (node (node (node (lf 13356032135) (lf 14362001480) (lf 13356032135) (lf 13356032135)) (lf 3557187605) (lf 123709890978005) (lf 3350935)) (node (lf 117110136316053) (lf 69823216607263) (lf 9445746397716005126304) (lf 3424615)) (node (lf 119859250946194) (lf 7315529805) (lf 1126035161941164210) (lf 123155503644696)) (node (lf 483375) (lf 990910679573217476) (lf 3252619) (lf 1925283))) (node (node (node (lf 9887797121271134814221) (lf 123159664394326) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1396146124410372118) (lf 9298167940976811344076) (lf 3375433)) (node (lf 47830433718279) (lf 1728707) (lf 1612349146650951718) (lf 3506547)) (node (lf 123705863905425) (lf 5436465167) (lf 8523833435) (lf 116558702215196)) (node (lf 7315267629) (lf 9076798002144061571270) (lf 3178773) (lf 1925160))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb245ac31f07d9 0xa4245bc325091a 0x1b12144c2890aae 0x22e630582918e0a) (w 0x94414648bb898a 0x22fe2bc85aa917b 0xedc1f748c185ba 0x16542a383d29187)) (q (w 0x231e2a385aa918b 0xfca464c70f0da1 0x232e30385f90d4e 0x233e24888cd826e) (w 0xffa468c49107e5 0x1a9a469c567096e 0x235e33f88d58e36 0x195c27e854d04fd))) (q (q (w 0x1abc2f785f10dc2 0xc7c0dd83f30d5a 0x236638d864e8bdf 0x4cc13e88db8c0e) (w 0x237e05c88dd848a 0x1c32470c4971181 0x165436188e38e1e 0x145422588e5898a)) (q (w 0xdcc1b7816e91cf 0x194035800291d3 0x23b6080813291d7 0x23be2aa85590b71) (w 0xf7c1f080390629 0x235430348f1878a 0x9f247ac3ef11e7 0x195c47bc5ab0a92)))) (q (q (q (w 0x1abc2f585f10e3e 0x153c1f748f98d56 0x16642ac83e091f7 0x42c122827c91fb) (w 0x24062c2859891ff 0x100a481c3b707a9 0x1c6c38c49058ace 0xedc08583f0920f)) (q (w 0x128c47c83ee9213 0x101a485c3b70216 0x2342200c4010aaa 0x170c480440781f6) (w 0x243640d881d11a3 0x2172487c4e509ed 0x2182488c7590836 0xf82489c759083a))) (q (q (w 0x1c6c34d491581be 0x158443649178d4e 0x1c2434649198aea 0x24762c2859c9237) (w 0x1c6448fc71b0d81 0xf5a491c4c91243 0x1bec2a84925922e 0x1be435646fb8bf2)) (q (w 0x152c27749278dc2 0x24ae387869c9253 0x247c353492d8d86 0x1b2636586c8923f) (w 0x1b24263492f8cce 0x1b0c26349318e46 0x1a7e382869e9267 0x130a49ac5470b4d))))) (q (q (q (q (w 0x1fa2261c3d9125a 0x16142cd49378536 0x24ee16685aa9273 0x247249ec71b0cc1) (w 0x180c087493f8b8e 0x180e46c8660821f 0x1dfa4a0c2ef04f6 0x1e5a4a1c77501be)) (q (w 0x155c136494581ae 0x2526327827a928f 0x222a4a5c24504c9 0x21f24a6c5610ac6) (w 0x1a4a4a7c81d01be 0x78c1a2863d0d7e 0x254e2b1857492a3 0x15942ba495590be))) (q (q (w 0x256612a826c92af 0x179c31f495b81a6 0xf0c1f0463f83c6 0x257e2b4828c92bb) (w 0x20324b0c8c707d9 0x250e4a180d701b2 0x9b24b1c47b07c1 0x1c3c323496584a2)) (q (w 0x25a628e85a092cf 0x1b2c325496b88fa 0xf5c132896d8d46 0x25c620a885e92df) (w 0x25ce36a86f90d41 0x132a4bac4ef07ae 0x3941364977925a 0xb8617081f492f3)))) (q (q (q (w 0xf6249ec93d0e31 0x1b2c351497792ee 0x25f6223876892f7 0x1e92269c4d30b39) (w 0x144c2d0497f82f6 0x260e38d86da9303 0x15fc2d549858d9e 0x15542ae828e930f)) (q (w 0x262e23884d89313 0x78a4c6c54f07ad 0x15842ba463d8c7a 0x10b621684dc931f) (w 0xfba4c8c4750b39 0x1e7400b4993918e 0x15ac14747938f26 0x64c0ca87bd0f3b))) (q (q (w 0x17e4327827e932b 0x1d6c14d880c932f 0x1d4414b87529333 0xa6414d88049337) (w 0xa64412499b9336 0xb3413d499d8eb6 0x26862e4887c933f 0x268e31687050cc9)) (q (w 0x17c438f86af12c1 0x9ec32986570bd6 0x1aaa2f5c2cd091e 0x1aae38f85f18e0a) (w 0x153c49d896187da 0x17ae24785eb0a92 0x1a0a4d2c2d305dd 0x269e36286838e0a)))))) (q (q (q (q (q (w 0x26ae26489a9867a 0x194a4d6c5850b71 0x9ec329c71f0e0a 0x1d439349af8b56) (w 0x26ce38185dc9363 0x18b24dac0030c72 0x26cc34749b78e0a 0x13b24d9c3450006)) (q (w 0x94413749b98a8a 0x26f624783ec9377 0x26fe34e870f0d01 0x25224a0c2cd1281) (w 0xb3417749498bf2 0x270e2a6827a9383 0x13ba4e2c24504f5 0x24842d549c7833e))) (q (q (w 0xb4c24b84c91393 0x17962f385e49397 0x13aa2f3c0a312ed 0x1b441e989cd8a96) (w 0x1a04368c5e90d3a 0x238424b8930939f 0x274636184c49263 0x195c4e9c6cb0d5d)) (q (w 0x275e36084c493ab 0x1a9c1f649d9888e 0x27661db89d90bf2 0x25924edc19f03a5) (w 0x17e44eb49dd81c2 0x27861f689df8d4e 0xf5a4f1c2cd1389 0x161c2af49e58a96)))) (q (q (q (w 0x27a61db83ec93cf 0x157a4f5c9d507e5 0x16340fa42a98552 0x27be4ea827e93db) (w 0x27c6080824507e6 0x1a1a467c0fb119d 0x27ce31886878d96 0x4e4308c5f50c21)) (q (w 0x27de03b833c93eb 0x1dd24fcc30907a5 0x1a7c38849fb8166 0x177c2ee800293fb) (w 0x2806304813893ff 0x245c4de4a038bd2 0xf52502c3b707aa 0x22ec09c4a078a9e))) (q (q (w 0x282603b81389177 0x26f2505c4970f2d 0x2762506c48f13be 0x3bc14049d9891e) (w 0x284603b833a941f 0x284e40583091025 0x208a50ac63f0ded 0x165250bc82b0612)) (q (w 0x8d41774a1986ca 0x1dcc03b877c9437 0x287e128826a943b 0x18b2510c3a30e5d) (w 0xe8c0eb84cb0522 0x18b62fa86328523 0x252a319c5f50cb1 0x17d432646598172))))) (q (q (q (q (w 0x19364da81e28beb 0x132a4a5c2971375 0xadc3f449b5934e 0x288e2e4881c9377) (w 0xd1231cc63903c5 0x269c19c468f8d1e 0x173c4594a258996 0x156c1384a278b92)) (q (w 0xb92515c59d1453 0x3e43d74a2d83ce 0x191c3878608945f 0x28c646486808c8f) (w 0x18aa519c0b30ef9 0xdc1364a359192 0x28e624b8794946f 0x1a1251dc0b904c9))) (q (q (w 0x28f630686858df2 0x4e24fdc0b913f5 0x26fc1eb4a3f947a 0x267c2a4893a937f) (w 0x1b042fc864f0e32 0x2040b845f98992 0x290614b8a1e8c9f 0x1cb2521c66505dd)) (q (w 0x132a522c07700e6 0x292609c8a479172 0xa02525c2971179 0x15242d54a4d81f2) (w 0x4da528c99f149f 0x29561408a5391b6 0xf4a52bc92b0c11 0x175c0014a59888a)))) (q (q (q (w 0x1dc0ea45d78bb2 0x296e18c8a108bb3 0x4da52ec2dd1499 0x1be43174a5f8c0e) (w 0xfc2531c60d14c3 0xedc08088ed11e6 0x299e22484c494cb 0x28ea534c9ef07e1)) (q (w 0x14444f64a6b8bea 0x29b652b813293db 0x63451d4a6f87aa 0x3f409b4a3b8312) (w 0x1774475800314e3 0x1c1430545dd8bbe 0x1e5a305c6650bbf 0x28c09948eb85a6))) (q (q (w 0xa0253ac0ef14e7 0x16142dd4a778596 0x40407c87a294f3 0x29f61db89bc94f7) (w 0x1e6253fc4490eed 0xb1c50a4a8181f6 0x169c2d582250a52 0x4e43238264942b)) (q (w 0x2a1603681389507 0x4da543c54f07e1 0x1c342ca4a898c16 0x2d409c45e98bd2) (w 0x2a2e0cf81d48e1b 0x1322546c4910f5d 0x4da547c3f3123e 0x3ec3cf4a3d947a))))))) (q (q (q (q (q (q (w 0x1e7c03b87949523 0x2a5603b8a8a9527 0x2a5e3fa848f1005 0x131405189f50d99) (w 0x2a6638d867e93eb 0x13c254dc4491419 0x22a54ec6cb0dae 0x173c43d4a9f80f6)) (q (w 0x2a8e38d86289543 0x2712552c2dd1215 0x277c1f94aa78596 0x16aa554c49113bf) (w 0xf0c2014aab85a6 0x2abe2f883ec955b 0x1af61a2891b0d79 0x20454f44a98952))) (q (q (w 0xa0c4ea83f09237 0x2ac646383d2953f 0x24ea050c0a10799 0x2ad62478ab38af2) (w 0x180e17786030501 0xcea501ca030d39 0x1dc18481d713e6 0x2ade31681d293e7)) (q (w 0x18bc37c860d026d 0xf8a55cc1d70c5f 0x1c6c3674abb8786 0x2aae2518aaa957b) (w 0x2afe132854d09d9 0x294e07c8a531499 0x1dc0eb4ac1859a 0x214c050855e9587)))) (q (q (q (w 0x28628883550a1e 0x214e009800f0249 0x254a562c0b30eed 0x11541ea49538822) (w 0x1c6655e8718958f 0x15d2564c7050e3d 0x79c1744acb882e 0x140924acd83ca)) (q (w 0x9440934125800e 0x214c0d7826d04aa 0x28dc5204127824a 0x12ac1ff485384a2) (w 0xf2c2024a378792 0xf5a567c56b023e 0xf52568c3091252 0x1cca569c8c3122e))) (q (q (w 0x1e8256ac07700e2 0x18440984ad781f6 0x2b6e49383f095b3 0x79c12981ad04d5) (w 0x2b7e38786dc95bb 0x2b8602e805f051d 0x2542571ca310675 0x13f2572c5250a4e)) (q (w 0x235c19d4ae78a96 0xa3411581c695d3 0x9ba575c55d1312 0x2bb606d8155005a) (w 0x1ab4141854f07e9 0x1b8c27e42838caa 0x2a7c357854d0d96 0x128c14146af87e2))))) (q (q (q (q (w 0x1b4a141c2dd0216 0x1b2c36b46d38e0a 0x2bbe4b984ea953f 0x1b7a578c5130b35) (w 0x1be43704ac99592 0x1a7656f869c8dc3 0x2b7e1db8a1307ad 0x1382579c3a909c1)) (q (w 0x138a57ac3a9095e 0x137257bc3af08e6 0x1b6a57cc4ab08c6 0x128c3d74aa39546) (w 0x1a8a57dc8891166 0x3bc14746a3953a 0x1be436a4a9d8362 0x54c015814e8dab))) (q (q (w 0x2bfe06b827295fb 0x1674580c55b04d9 0xf4c1eb84370146 0x156c57884f09607) (w 0x2c16139826d0332 0x9ca583c40b1559 0x220a584c02b005a 0x1a9a585c875076e)) (q (w 0xfc427786a7957a 0x2af6272831f0612 0xf0c586c0df07c5 0x2c461b684e2961f) (w 0x10022f2c5e50005 0x1d419f4b138962 0xedc18f86ae962b 0x20d443e888b10da)))) (q (q (q (w 0xb8617182e0962f 0x16ec116c22d0515 0xb8e2b4858505c6 0x94445e822b051d) (w 0x2c6e49e85ac9633 0x241258ec4e509f1 0x140944b1f8962 0x26fc19d4b21800e)) (q (w 0x19a633586689647 0x2c9618f84e509f9 0x128c55586ab07dd 0x183a594c579164f) (w 0x2a6419d4a9f953e 0x1407546db8db6 0x16c1454a99801a 0x2cb656485ac9657))) (q (q (w 0x2b4a36fc7050dbd 0xbc1f14705876e 0x1c7c2518aae95a7 0x187e335861e955f) (w 0x16a2351c6a307a5 0x15e45554b2f8af2 0x2cce15e87769663 0x14bc4f64b359066)) (q (w 0x1e1a4f6c5c10b7a 0x1df259bc8a7057a 0x2cee4358b39857a 0x15dc13e82c10b79) (w 0x42c4194b3d8a92 0x154c2e04b3f8f5e 0x42c41645bf8b7e 0xc2444f45c18f52)))))) (q (q (q (q (q (w 0x128c45f4b4190d6 0xcc10581ac9687 0x64c0e440338322 0x7160c981c48393) (w 0x14c2105c5110b1d 0xbf419845318a1a 0xc0618084e68663 0xc521e6c2ff0799)) (q (w 0xbec18b431585f6 0x71e0c981c6862f 0x6b2273c50b0a41 0x6440d741ad8322) (w 0x6ae0c881aa835f 0x2c3a290c5651495 0x140c28d458f881e 0x146628185188a37))) (q (q (w 0x93a0e1c18b0385 0xbd4194424f831a 0xcb617a832c8653 0x69a195c2f50655) (w 0x141429541a78312 0xc4e17983128a57 0x6a2294c5050a51 0xa5c42941a98312)) (q (w 0x246e0bc891a9497 0x2b72587c10b14ed 0x15545754add83e2 0x23c61a988f095d7) (w 0xa572c50515c9 0x176c00145e38bc6 0xe2f080028bb7 0x9a2f0c5ed004d)))) (q (q (q (w 0x17dc02740278be6 0x17b631a81e2809f 0x78a2f9c63703c5 0x190412741e38c76) (w 0x93e321824e8bef 0xd1231ac68b0689 0x1a441a246378d1a 0x190634983448c77)) (q (w 0x109a1a2c6950689 0x1ad421346438d66 0x1a2e37e8550884f 0x1542346c7010aa1) (w 0x1c6c30d45518dfe 0x13e38d804e8c37 0x109a321c71b0c85 0x1c3c34544278e1e))) (q (q (w 0x178637c85e08d17 0x1872307c6cb0c1d 0x19ac013461d8d96 0x19ae3838674804f) (w 0x18d22f6c7070bd9 0x1c242ed46358e0e 0x17ce38485f28bb7 0x188a31bc7090c6d)) (q (w 0x1c0c31246238e06 0x19be381866e8c4b 0x17da33ac7030cf1 0x1bcc00145f78e06) (w 0x78e37981e28007 0x17f231dc6f30c75 0x1afc30b45fd8d7e 0x19c635f86708c2f))))) (q (q (q (q (w 0x1aea33cc6bf0cf5 0x1afc2f1467b8d7e 0x190635f86408bc7 0x17ea30cc65f0c31) (w 0xd3400b45fb8cbe 0xbfe17f8016869b 0x5a17dc2fb002d 0x214400b465f8f7e)) (q (w 0xbc617880168d23 0x5a17ec2fd002d 0xd4c00b43498692 0x1a4e3f7801686a7) (w 0x5a34ac849002d 0x20f400b46b39072 0x1aee42b80168d6b 0x5a35fc85b002d))) (q (q (w 0x208400b46cb9082 0x1be642680168de7 0x5a37ec757002d 0x202400b46ff908a) (w 0x5e3bd80168e03 0xd5a00ac01506ad 0x2c1ab47038f86 0x4600883568017)) (q (w 0xc021abc7df0e05 0x61c32f4301832e 0x197e3ee8690830f 0x1a4a178c7c105e1) (w 0x1f5c34a46918f6a 0x1a563e386b28d27 0x1aea35ac7cb0d69 0x1f9c35f46bb8fc6)))) (q (q (q (w 0x1b2e3e786ca8d7f 0x1be2379c7bd0de5 0x1d3437e46f98fb6 0x1bfe3e986fe8dfb) (w 0x5a380c7b90e01 0xd2c47840178ee2 0x1c1e0cf8abe8e07 0x1c2615a82b70f19)) (q (w 0x1c3e08c811505f5 0x1c6e165810b04f9 0x1c943abc63304f9 0x7fc1b289508ef7) (w 0x1efe27684ef0a06 0x1f0e405831f1029 0x26b42de823105c9 0xc844ff47df8b0a))) (q (q (w 0x1fbe1f783f3077e 0x2026450830910d9 0x208616982cb1069 0x1dd241cc2450e35) (w 0x136241ec2b7057a 0xf1c17d48418752 0x208a422c3e7122a 0x230a424c79f0596)) (q (w 0x1b54276484d91f2 0x11ec2d048518c92 0x216e21b84c490af 0x9aa478c0ef0809) (w 0x2b741298abf806e 0x19b6336831295bb 0x2d16139803302e1 0x2d1e1dd83b91365)))))))) (q (q (q (q (q (q (q (w 0xf625a4c0b307b1 0x2d3609c8b4b94ae 0x2d462248b4f8166 0x19324dac9b5067d) (w 0x148441182c901e6 0xbbc09982c101de 0x1f1441b86690c22 0x6642774b5390ce)) (q (w 0xf4c051854b04e6 0x2d5649588c907b2 0x2d5e2b1840d0ae9 0x2d660db81bd0c99) (w 0x6b25adc5850b79 0x9ac1368037041a 0x2d762d0859d0ab6 0x2d7e1298add04d9))) (q (q (w 0x261a5b0c0f313fd 0x156420249878912 0x2d96057813896c7 0x13125b3c1bb1639) (w 0x9e40eb4b698916 0x92c3264b6b826e 0x2db60ea827b0342 0x2dbe0c5818903a5)) (q (w 0x2daa5b8c4390689 0x18125b5c62d0c22 0x124089c1130006 0x4dc0eb80b70152) (w 0x18b45b786110272 0x2a407e85e496e7 0x2dd609c8137016e 0x2dde07980a90265)))) (q (q (q (w 0x2de603580650bc9 0x13125bdcb7716ea 0x12244c38b7d9242 0x3cc13e4b7f8872) (w 0x6cc31f85e50496 0x75c0d0819b0372 0x93413e4b8183b2 0x2e025c2c0f31707)) (q (w 0xf4a5bccb8516f2 0x12242624b818872 0x2d6a5c4c439170f 0x10dc4c04b8b8ace) (w 0x9dc274868a971b 0x9de09b81d903ae 0x4ca274c43916d1 0xf525b4c0a901e2))) (q (q (w 0x1b044958907118e 0x2e3e21b84c50d86 0xf545c8c54f04f9 0x1824303892b11b2) (w 0x16725c9c0f90266 0x78c32e4b958b12 0xc30041e3857e 0x8406380fd0c03)) (q (w 0x4e409b81d9170a 0x18b4308863316d6 0x2e1e21e8b868cbb 0x13f21b9c3730109) (w 0x2e662728b978376 0x2e6e16e84970b59 0x2de25cecb790689 0xf825cfc6330c5a))))) (q (q (q (q (w 0x2e8e23d8ba181ca 0x132436686691349 0x2942f14ba5892e 0x2ea62a4827a974f) (w 0xcfa5d5c44512a1 0x1afa5d6c0770612 0x2ebe458800b0022 0x178216bc2d70b55)) (q (w 0x68403580b70622 0x19407b81369763 0x2d8607e8b609767 0x287a5dac077026d) (w 0x23c409b4bb78332 0xf8453a840291e3 0x132c2648437090a 0x3e413e4a758786))) (q (q (w 0x1c9430f81729773 0x23de48388f69777 0x2ef636686c10c66 0xf825dfc4470995) (w 0x14242ca4bc18146 0x85c10d85a89787 0xbdc17983d2978b 0x2f26373851a978f)) (q (w 0x7fc1af8bcb8c6a 0x140c5e54bcd8a06 0x13c25e7c1ff1797 0x18d434b4bd18046) (w 0x146a5eac3a517a7 0x17943394bd783fe 0x2f6617980230626 0x28425edc5c51359)))) (q (q (q (w 0x13b25eec2f505e6 0x17145c54bdf8a0e 0xa942fb863897c3 0x2f8e2a684fc8bef) (w 0x1a2a5e1c5031785 0x6240ea4be589ca 0xc3c3684be78316 0x18040634be98a2a)) (q (w 0x180602584fc818f 0x2fae10d82151639 0x2fb603580b70271 0xf541ec830f168d) (w 0x13c3034bef978e 0xe041c284f6809f 0x4dc04985e497e3 0x2fce0e881a10272))) (q (q (w 0x2f5a300c0490c01 0xb0413d4bf586be 0x2fe627284ea97ef 0x2f425fdc15b02e9) (w 0x543794bd18342 0x13c25fec00b0022 0x2f3a5ffc36306ce 0x18fc3764bcf86ce)) (q (w 0x169a600c50317ae 0x16aa601c5090a0a 0x13aa602c2c70b02 0x13943004c0786ce) (w 0x302e28985989813 0x124c264837d0b4d 0x2f7e2818bde981b 0xcf2607cbdd106d)))))) (q (q (q (q (q (w 0x24c0634c118736 0x30561bf84c89827 0x2fea60bc03b05f5 0x147c0d64bfb8432) (w 0x306e07c87a69833 0x752538c06514e1 0x2741ea4c1d8042 0x44349409d8152)) (q (w 0x76260fc00b002a 0x1672610c1a100d6 0x4ca611c5850b8a 0x298c0ec4c258c1e) (w 0x15146064c278272 0x30ae16085aa9853 0x13c260bc191182d 0xd7c3684c2d8332))) (q (q (w 0x1bc42944c2f86b6 0x30ce16782ee9863 0x30d6281850709d5 0x9fa61bc5810b51) (w 0x14b44d64c3981f2 0x30f628f89389877 0x231261fcb5f03e9 0x26ca462c35b06be)) (q (w 0x2fb42748bb316d2 0x190437585189367 0x310e37b85289883 0x2fb45d98b690c99) (w 0x8e411b86110562 0x23141bd8950988b 0x132c26284e90562 0x311435286cd0e2e)))) (q (q (q (w 0x23162238239046e 0xb3c622c2bb0c99 0xac45f68bb316d2 0x1b34334861105de) (w 0x4da623c447098a 0x312e2628c499172 0x313611b82390c79 0x1b2a627c5c51879)) (q (w 0x221c00a800b0022 0x13244d3833e98a3 0x314e48385aa934f 0xaec16782b112a1) (w 0x26cc2ef866505de 0x268c0eb44a98952 0x6cc16489a385de 0xac46268b9e9367))) (q (q (w 0x19041a2833f0d12 0x112c1668493097e 0x313262ac0770876 0xe6c32e86410562) (w 0x315e49d89a70e4a 0x6840358bd10bc1 0x132c4ff835b06c2 0x1b4c3648b8514e2)) (q (w 0x1c4c38a86330c22 0x14542ca87170e22 0x8dc11c863912a2 0x2de428a834486c3) (w 0x236447189b70b2a 0xbbc33086630cca 0x15e4249848906c2 0x24ea1b0c2b1059a))))) (q (q (q (q (w 0x1b4e1b085e196fa 0x171461e82e10b79 0x26a426547138b0a 0x1adc157845a8e2b) (w 0x254231ac63512a2 0xee41e946b7980a 0x1a3c5c285dc9353 0xc3418386330c22)) (q (w 0x1dc26589b50d9a 0x1c943088b7a8bbb 0x8dc35b83450c6a 0x26dc5ce4b798472) (w 0x182c09c4b9d91b2 0x301648385ac97a3 0x2fb258dcb1b05dd 0x236447b4c598c22))) (q (q (w 0x316e55181d691ef 0x31763068685067d 0xcea62fc1370746 0x28d40ea4c61861a) (w 0x318e27281bb09de 0x2d9c33a8a710659 0x169434786111306 0x177418386cd0d82)) (q (w 0x1dc38a89b50996 0x14a22d2c4890926 0x21c2d785fd0dea 0x11c0dd81b30a92) (w 0x241c0bb8a5d04fa 0x4dc303861b11b2 0x2d32023c2dd01f2 0xe0c27e4087816e)))) (q (q (q (w 0x17760dd84e516ce 0x92c12682d90c99 0xb6607c8c390502 0x74c2fec1ff09d9) (w 0x18b446482d90336 0xb6637286dd0c66 0x30e607783190801 0x125c632c8c5188d)) (q (w 0x47c52582fc98cf 0x103420183ff0242 0x2d4a634c5630786 0x7dc5f786a50562) (w 0x292c13681ad0146 0x94443387c5143e 0x311c24a8863052e 0x1940358447118a))) (q (q (w 0x1dc41b88670f8a 0x28c5c785a096a7 0x292c13681ad041a 0x2e3e14b8251143e) (w 0x1c4c436849705a6 0x2a4c5a9886b0b9e 0x217403b88690f8e 0x1dc3e3856318d2)) (q (w 0x10c45af820a96a7 0x173c2e483010abe 0x2fbe2b18b570786 0x2c6461f8c3d1599) (w 0x173c2ba83fb0a42 0x158c5498c6510d6 0x20dc3e388670f8a 0x2d4c5f7885d090a))))))) (q (q (q (q (q (q (w 0x1dc4348251052e 0xf8c1b7831496a7 0x1c0698c3f87c2 0xffc02e8123188f) (w 0x158c1e1840d0806 0x2cf428a859498d7 0x27fc46c88e30d1e 0x2a433086630b92)) (q (w 0xbbc245849510da 0x23146328c671726 0x20dc43387c5088e 0xb645b34b3d81f2) (w 0x148c43284e50376 0x20dc43387c5135a 0x31be00a869498db 0x18cc17781cf14b9))) (q (q (w 0xdf45ea41cf8cd2 0x13142648b9b088a 0x2dfc0e786cd0e4a 0x173c636886d092e) (w 0x2a4c4248b3d10d6 0x219c038806500d6 0x297603b8823106e 0x2e1259ecb7d117d)) (q (w 0x27fc5bd88db91b6 0x21725bdc68f068a 0x158c0958c6b14ba 0xe9252ec07710c6) (w 0x29d4262869706ba 0xca430786c90cd6 0xa0427e85dd0cae 0x219427281bb05b2)))) (q (q (q (w 0x20dc43387c50ac6 0x1ac03b840d01f2 0x167216cc07100ca 0x446374329886e) (w 0x28742ce847d0016 0x12dc1948b930166 0x19ae4348585096a 0x131449d85770651)) (q (w 0x21b40e786cd0e4a 0x319443585cf0cd6 0x2a4c42482d910ba 0x208c41b88670f8a) (w 0x2d4c52e848500ee 0x31a20e7c07710c6 0xb66128829717de 0xa2c2978121038d))) (q (q (w 0x19ae12885bf117a 0x199405185df0271 0x19ac16082ef04da 0x1724389886b118a) (w 0x1f1c43387c50ac6 0xa5c128883710d2 0x21ac2e78b8e8d2f 0x21b424b82d318ce)) (q (w 0x219c3e2879f0d2e 0x21a416c885d106e 0x162417446978f8e 0x157c2908b190b0a) (w 0x15d41fb83fb0602 0x1214632886b0b9e 0xb6442e879f0d2e 0x20dc4118251052e))))) (q (q (q (q (w 0x1f1443387c710d2 0xba414542d98ac6 0x64e0c981eb03e2 0x31a43d0849710f9) (w 0xa5c12885630326 0x8dc5db87be83d7 0x232433282b105de 0x28c09c86090bbe)) (q (w 0x21ec27282c104da 0x122c24a88750cd6 0x1f2c3d0883b0e26 0x17245ab87c910f2) (w 0xa5c128856303d6 0x252c0518b4c83d7 0x7545d68199097e 0x4dc3068a610d0a))) (q (q (w 0x22f414580ef0362 0x7c6184829704a2 0x111c5a680a304d9 0x1ebc24b88b28d2f) (w 0x173c2e48697143b 0x4e252ec29704a2 0x28c2778a75953e 0x139450f826d0332)) (q (w 0x24e2549c251114e 0x2a4e54989ad0a66 0x2d4e4ee81ad143d 0x2d4c3b684970f1d) (w 0x297434b8a93159a 0x7ac1848b5103e2 0x7ae14b82510ac6 0x48408f8a4b0d69)))) (q (q (q (w 0x259456e82e883e3 0x7c452ec5211632 0x158c2e4819318d2 0x7520c9c29704a2) (w 0x4e43068a61176e 0x9b414780a30362 0x2d5c128856303e2 0x289a0c9c193052e)) (q (w 0x8e421c84470d6e 0x75c5ee84c5046e 0x1a143628c3517ce 0x177c464890714c2) (w 0x4dc30486070c1a 0x22f414580ef0362 0xe7c1cd829704a2 0x6b20f8c309134e))) (q (q (w 0x2b7614b8a1f1496 0x17240f88b53959a 0x94434b8a9283e3 0x71c0f28adc8d2f) (w 0x158c45e828b0242 0x1b4245ec251052e 0x2d4c45e46d18a26 0xc240f88697117b)) (q (w 0xa5c2b181eb0326 0x227c63388a08327 0x1f5444d85cf0b92 0x2f4417741eb908e) (w 0x9b446280a303e3 0x19ac38982c1113e 0x226c44e87d704a2 0x314a335c8470faa)))))) (q (q (q (q (q (w 0x4dc2af86070aee 0xb4c52e80ef07f2 0xc0433588a1092e 0x31a443981eb0aea) (w 0x64c3eb889d0f4e 0x64e14b82510ac6 0x166a0f5ca6303a9 0x48a1fcc1f50a3e)) (q (w 0x19ae20183ff00ba 0x17244198c671069 0x20bc40f87bb0b9e 0x12541cf86408d2f) (w 0x319431e89b50916 0x27b441981f7088e 0x208416282cf1716 0x207c3de87bb0582))) (q (q (w 0x1b242544713905e 0x122c24a839f0cce 0x231463289b505de 0x5417f44a9888e) (w 0x11f42af800b0022 0xc04129852d08d2 0x1f7c2c289ad1846 0x1eec2d184a91066)) (q (w 0x20bc40f87bd1062 0x1a5c3898b510eee 0x12a62b181930f32 0x2ecc5b48bed13fd) (w 0xbbc5e784c4918b 0x232433286c509d6 0x1a3c46286090bbe 0xe7c41684e516fe)))) (q (q (q (w 0x319c531c9a70736 0x1c4c2548835092e 0x31ac4128a170d2e 0x1eec2b1812b0f32) (w 0x64c415882f103e 0x1b020c9c1cf05b2 0xee45c481590c86 0x18f44a886170912)) (q (w 0xaec054839b073e 0x111c2bc8b4d136a 0x6d40eb44a996a2 0x19941e989b7168e) (w 0x8dc5b982ef0d4a 0x2dc254839b073e 0x111c5a682b1136a 0x185e2e48574836b))) (q (q (w 0xc0429085b50abd 0x17242ba83f707f6 0xfee14b82510ac6 0x144428783f70abd) (w 0x158c2e483fb0aea 0x22f41fbc29704a2 0xf8c21b89f487f7 0x4460b464387be)) (q (w 0x2cd4072827111d2 0x20c42af858d02be 0x2c18a46978b22 0x1a5c49c88328e27) (w 0xdc41b783e104ce 0x2d5c18086430e26 0x158c2e484b5096e 0x10346238831090a))))) (q (q (q (q (w 0x39459a46978786 0x48c20248bd87c6 0xc541c6800511d3 0xf84214836f0976) (w 0x12f445e8b3501ca 0x23c245ec3c3188e 0x12ec392838d0c22 0x12142bb84310b56)) (q (w 0xe540e482328863 0x10a418a8713000a 0xf8c28e853d0a66 0x2d5c133859b0b3a) (w 0x157c12982e707f2 0x22f42e783010862 0x1e6434b88351042 0x20c42b184bd0256))) (q (q (w 0x72620683c30f7a 0xf841f1836f0e25 0x308c23e8bfc8467 0x10c641884b5096e) (w 0x10c441a882114c5 0x1eec2428c651066 0x2d443bb882f103e 0xac416884a88863)) (q (w 0x10c43cc41b5836a 0x20ac0e48825142e 0x73c16c819307f6 0x4ac13a8c6a8327) (w 0xa040dd88748393 0x3e409b860711b2 0x18cc37242d98596 0xb6616c87a087f7)))) (q (q (q (w 0x10c624984890c81 0x7521b0cc5506c1 0x18b45cf8a7117e6 0x8dc4d944a98c22) (w 0x124c244868e8d2f 0x18b462682768f7b 0x1c742a7824b0c22 0x15fc4c389af0e4a)) (q (w 0x1ef42fc839b0d1e 0xc341838b610bc6 0xb3452a80fd01e6 0x18b411c8b6c84ef) (w 0x1134344865d0c66 0x1a5c1cf85a5067e 0xb3452a80fd01e6 0x318c19645a584ee))) (q (q (w 0x12a40d086890676 0x1ef41a2867516c2 0x3f424984890b4a 0x12a613b82cd14aa) (w 0x2324277819b16d9 0x1c742a686330c5a 0x16962d589af0e4a 0x15fc4a081fb12a1)) (q (w 0xe7c2d285490b02 0x9dc25485f90736 0xb3452a80f301fa 0x236c09b44a98d2e) (w 0x31322d2cb6113fe 0x19fc5cf8907186e 0x14a41968a110d12 0x1ef41a286f50cea))))))))) (q (q (q (q (q (q (q (q (w 0x122424982cd0862 0x73c0e482d88bf3 0xbb45b541c98326 0x148c58e86e505b3) (w 0x19760dd82c10b7e 0x197452a80f90f3d 0x19762e488650376 0x1ef62c0824b135d)) (q (w 0x5da45ec4970f3d 0x177c30d86c5182a 0x236e07c81370c0e 0x11c2ef823b1485) (w 0x11e07c88db026e 0x21b416688bd0f3e 0x2dc622465d8cba 0xc242238b4d0152))) (q (q (w 0x23c65b08136917b 0x66c37286390c22 0x148c6318b1d0342 0x1ec45c585bf114e) (w 0xb0418488bd144e 0xb2416582c3059a 0x26ce1dc8b809283 0x31341cd839f0c82)) (q (w 0x298434281d7175a 0xc24304860d1256 0x27d4538894093eb 0xb6436c49418586) (w 0x318c3ec42d9986a 0x148c27d4a638312 0x17242df89831096 0xbe45ee88590cfe)))) (q (q (q (w 0xb64531894105ea 0xb6618482c1059a 0x22f634b82b11179 0x1a142758bf51759) (w 0x9ec32886551192 0x169437486390496 0xc242728c630342 0x1ea44a0ca5501fa)) (q (w 0x1a5c4d18239117a 0x298e52a80fd01f2 0x92c4a4c9490c51 0x66c4a0863903ae) (w 0xc2463181a10b4a 0xafa4a0ca5501fa 0x169432d894103be 0xc2463181a10336))) (q (q (w 0x298a0efca5501fa 0x173c51542bf85b2 0x66421b844710aa 0x4e40ea8bc70146) (w 0x1a04308862d1256 0xcb22d2cbdd0d12 0x2dd419d867d163a 0x1b5c30889830d0e)) (q (w 0x141461a86d90d9e 0x3f418482bf0686 0xafe2d282d914aa 0x63c5f38a3509dd) (w 0x66c0ec42d98312 0x19dc33c85f3189a 0x2eb419d839b065a 0x4dc3068a610d0a))))) (q (q (q (q (w 0xc2416c82c304f2 0x9e60dc81b30376 0xd0e18482d91179 0x10dc49c86d10c11) (w 0x229c07c8c23026e 0x2de22f9c5c90f52 0x11142fc89a70736 0x196e1a1830905b2)) (q (w 0xe6c1cf80b716f5 0x19de5bf89b5169a 0x1984332839b1739 0x196c2fc82ef134e) (w 0xb645bf8677088a 0x545d745f98612 0x17e4454465b9162 0x6cc0dd83430be6))) (q (q (w 0xb6415f82790372 0x72c27745f38612 0x1a0433488c905de 0x17cc17c8bdd0d12) (w 0xc2416c82bf04f2 0xb6415f81bb1146 0x4da15fc65d0612 0x188c5b081a903d6)) (q (w 0x6a418580868353 0x227c0fb84470c72 0x22842e48b8b13da 0x158c16082cd0586) (w 0x211c3ea889b0fae 0x6a660d8a54810f 0x21e12d8697010e 0x218a0f5cac10f4d)))) (q (q (q (w 0x30143604087810e 0x21c0dd889883ef 0x64c0e781c9057e 0xf0c2068642810f) (w 0x308c15e87ae8393 0x8cc07283dd0eda 0xf0c25a84b70f5a 0xafe24281c9081a)) (q (w 0xb2c1eec7a10f62 0x241c52845f3859a 0x10341f045f991b2 0x21dc25446438786) (w 0x303c321885d0f92 0x4e426280a3086e 0x17e4303867f0d82 0x17cc52a80f907ba))) (q (q (w 0x1e9a1eec48504b6 0x6a60d4865d8596 0x5943c343dd87ba 0x1b140728173098a) (w 0x181c2ef82330c36 0xafc07c8137114a 0xf0c24284b5096e 0x21d42f988a9081a)) (q (w 0x8e442a8634857f 0x261c45f8c03098a 0x19a448386c705de 0x18d6344867f0d0a) (w 0x14a433bc7250b59 0x3bc37881370c22 0xc6419684050cea 0x16040b381e28a53)))))) (q (q (q (q (q (w 0x16ac60184c50472 0x1b1c2c882ef0272 0x18d43348611120e 0x2844344867f0d0a) (w 0x269c1cd839f0a52 0x10340e4879f0606 0x12142b1825b0786 0x6e415f804710ea)) (q (w 0x6ec2f9818b0366 0x22fa023c48507ba 0x1a1452d41c9920e 0x64c0e78046857f) (w 0x232461a4047810e 0x2844626868107bb 0x178c33e832d13e6 0x29c45bb8bed16ea))) (q (q (w 0x27d2294c30905b2 0xb64294860907ba 0x273c50843dd8612 0xd141968bd70872) (w 0x14a6184867d0dda 0x179403f8bb10c19 0x22f429485fb16ea 0x29544d180f301fa)) (q (w 0xf740ee81e10586 0x77618482d916a2 0xb644fa88f10c71 0x3f41a141e18612) (w 0x7841618a5503be 0x318c0d0819b0f56 0xe8c1cd839f03ba 0x2d444d3869705b2)))) (q (q (q (w 0x96c3cf83090b4a 0xb2c52941dd890a 0x13120eec1dd03bf 0x14a421c82ef125e) (w 0xe6c1a18b7516f6 0x2fb418489a7073e 0x9e40dc81bb0316 0x10e45e784f083c3)) (q (w 0x1b1417784c50396 0x18242ef88c90cca 0xe6c3cd834303c2 0x1eac1848279134e) (w 0x7860dc84850f3e 0x111c2248bdf03c5 0x131411c81cb0542 0x1994362817305de))) (q (q (w 0x181c2ef88c90c36 0xb2c07c81370c12 0x7740c581b303c2 0x2eaa0eec48504b6) (w 0x131427482390542 0x1994362817305de 0x181c2ef81b30c36 0x3e446d813714aa)) (q (w 0x1f54423865d0f4e 0x77624281dd1136 0x11a0f0c5cf12d5 0x73c0c9808703ba) (w 0x6ec62d84fc808f 0x170c49c408789ca 0x5cc0b284c48327 0x181c2ef861b0d8a))))) (q (q (q (q (w 0x73e22384c482cb 0x22c20eec44f0989 0x9aa13cc5110b72 0x9e2150c1950322) (w 0x156c13742798a1a 0xd0e37b852a85b3 0x10220b5c16b01d5 0x13221eec0ef0632)) (q (w 0x20ca294c1391172 0x39c00b45a5888e 0x15e436945f381ca 0x197606982fc8c6b) (w 0xd5a2f9c0d30be5 0x19d600b82fd08ce 0x181c33cc2cd11ed 0x1b4e2ef8a428da3))) (q (q (w 0x12140778bbd0991 0xc0245ec3ff080a 0x6ec30143018a1e 0x268a478c2cb11b7) (w 0x24b41ea48f78376 0x9b24f9c4c5139f 0x24842d349f5957e 0x15e42d34a43898a)) (q (w 0x20e041817094a3 0x240628e84771201 0x1e02529c29712c9 0x294c0728a5b857a) (w 0xa5c2ba841f1112 0x17242b084bd0256 0x77c3d14a63808e 0x298c549c8270376)))) (q (q (q (w 0x11c441885f00ee 0x30f456e8a9294c7 0x172403b888314c6 0x252a531c04710be) (w 0xaf43c080e5024e 0x49e14b856514ba 0xaf403b836118ad 0x10ec22584470af2)) (q (w 0x319c0da43618c6a 0x21ba0dac0770612 0x1f3409581b5024e 0x220442f8885107e) (w 0x11c4138a631116 0x3bc0b28136824f 0x1e8c52e849705a6 0x298c445885f00ee))) (q (q (w 0x1e0414b8565008e 0x173c2ba841f12f2 0x94414b81271112 0x12f409588270aca) (w 0x25042544127808e 0xb340dd827706c2 0x96c44181270d2e 0x1dc442883f0f9a)) (q (w 0x298c445888110be 0x8345204047808e 0x170c2c28add0b36 0x125c1698b1a824f) (w 0x6d649088be82cb 0x166c4fa8c1904d5 0xcb213bc5530aae 0xe04264432d8cfa))))))) (q (q (q (q (q (q (w 0xbba1b0c39b0672 0x145427544a997d6 0xb2c13e4635860e 0xc641ff469781f2) (w 0x25061b883149243 0x5da531cbf10991 0x9ea549c0f90596 0x9fa55fc2c9037e)) (q (w 0x178c5b08b538382 0x13da5b5c63d0c72 0x298c5b6c37d06f2 0x2dce2958b1c94c7) (w 0x20da5bac6ef0a55 0x2dde17a82f30672 0xffa5bcc4950991 0x80c0d34b7b896a))) (q (q (w 0x29de07c8a7696fb 0x2e0618880b707b1 0x15d25c5c38f0661 0x2125c7c563082a) (w 0xa604780910052 0x15d2047c0d704d9 0x7b41754b9b8ba2 0x172c4c742e785ce)) (q (w 0xdd40b6808485d7 0x22c04882090062 0x22e2b48a788063 0x16620b6c4cf09a5) (w 0x15945cd42098ba6 0x11b41f344d3883a 0x2e765c585b8931f 0xbaa5cfc0550661)))) (q (q (q (w 0xc7c4d54bab883a 0xa3c0298150975f 0x2ece2a383ee9763 0x247e262891f07dd) (w 0x214114853f0119 0x2b340c282e90696 0x95c14485b30976 0x2b84197805f00b2)) (q (w 0x1661e184050806 0x552042c11d0805 0x173c2ba418580f6 0x4744c4840484af) (w 0x14fe248891e865f 0x100c566c38d0661 0x158c1e58405176f 0x1840778150979f))) (q (q (w 0x2fbe21b891e97a3 0x2fc60a7805102a9 0x1a8a5f9cae71169 0x124426446a38612) (w 0x22d448b89f897eb 0x2ff646a83ee922f 0x1012116c2310459 0x33c34842318786)) (q (w 0x39c0698690980b 0x15945958520981f 0x151c5fe4b2b84a2 0x2ff626489cb0d82) (w 0x150a60ac9831649 0x2d2260cc5130732 0x27242624b498612 0x306e1018bca9393))))) (q (q (q (q (w 0x1fbc07a80ff0bc9 0x13da61bc68f068a 0x1a3a61ec3f3124e 0x314e0d38c458c46) (w 0xfcc62ac92709f9 0xa3414580ef0362 0x316e2b08b5a98af 0x3196272830912e9)) (q (w 0x1682633c40b12b9 0x2b242d44c6988da 0x31b657783d698d7 0xf62637c1210461) (w 0x13942764c718612 0x30160708c0498e7 0x121c63ac3bd123d 0x63413d4c778876))) (q (q (w 0x4041f84c798316 0x192e612864a98f7 0xf825a8c07716a1 0x4ca612c3df0072) (w 0x175426e4b4b9696 0x31fe2238bc698fb 0x9cc1368255182d 0x320e05881329903)) (q (w 0x1362642c2cb05dd 0xb3447c4c878baa 0x2e5c3f64c89891e 0x1b8417c82f51096) (w 0xbdc17a8c7a9917 0x299e2478a66991b 0x14fa647c455178d 0xecc26f4c918216)))) (q (q (q (w 0xbdc17a83f09927 0xbe417989c6992b 0xbe417a8b96992f 0x326e23d859e9933) (w 0x211a64ec7570d61 0xf4c35086d5192e 0x1b6264bc2f305ee 0x17444c84ab7956e)) (q (w 0x327e1d584e09323 0x3286201838d0809 0x328e2b1840d0805 0x9b2652cbbd0989) (w 0xe3425d4ca78536 0x170c62d4ca9880a 0xf841b783e298b7 0x192436a84ee9957))) (q (q (w 0x32be64c87ec995b 0x1e6a658c4b71945 0xbba659c85911c2 0x2b2427b4cb58476) (w 0x1b8c3438a10996f 0x32ee16685a89973 0x1e6a65ec5f504c9 0x6ec372863314ee)) (q (w 0x1742014cbf9932 0x32644254cc187fe 0xf0c2068cc09987 0x187432b4cc58ac6) (w 0x1a5c1658173198f 0x16c2024cc981f2 0xcec46b8c7a9997 0x914166827c91af)))))) (q (q (q (q (q (w 0x1ab43708cae999b 0x323620e8755191a 0x4da657c51d0629 0x18cc4cf4ccf80e6) (w 0x6ec2f54cd18dca 0x335606c896299a7 0x167266bc3c3081e 0x14b42df4cd98ab2)) (q (w 0x154c2ac8cc099b7 0x5cc663827c99bb 0x2c4658885a099bf 0xf82216c4330859) (w 0x162c21a4433878e 0x1a2c3284435895a 0x1d5465f87ec99c3 0x26144e34cbf8536))) (q (q (w 0x201c42387ed1932 0x212c17c82f3197e 0xa0c3cd4cbf903e 0x254c175883f10b2) (w 0x1fb464c81bb0dc2 0x207c17a884b197e 0xf246604c998baa 0x33606682f0997f)) (q (w 0x1992671c53b0b31 0x32344254ce58d06 0x326440f8411107e 0x3266248879a991b) (w 0x16b233bc6330ced 0x3740664ce79246 0x15842f58858819b 0xbd45c78575107e)))) (q (q (q (w 0x212c0dd8c8d1086 0x23244e388070536 0xbe440f8cc30dba 0x33a617988470fda) (w 0x173c2e48cb310a9 0x330c370872119d2 0x3234421881f0fda 0x33a606c86429967)) (q (w 0x27e434384bf16ed 0x1a8435686e3116a 0x322c661884b108e 0x20dc646884305ee) (w 0x105441f841b1076 0x12fe3f6881f1966 0xbd403b86db1985 0x12fc3aa881f05e6))) (q (q (w 0x131225fc7ed106e 0xcc41ff46db8922 0x2dde077827e903f 0x257606f840f12b9) (w 0x100a645c2c10525 0xa6425f4c8d8792 0x235464c83ec9967 0x2ec608c8bb09933)) (q (w 0x154266805902a5 0x4642b28c6f198a 0x13360bd814e80b3 0x15d2661c56b0525) (w 0x106c2ba4ceb8b86 0x13ac21b8c0a99db 0x21542c28bc71817 0x1724676883b18fe))))) (q (q (q (q (w 0x12fc2b282f905e6 0x1a2a677c6cf0d36 0x201c2bb8cf184c2 0x144c0cc894b0b32) (w 0x13bc21b80a310aa 0x2f1c1eb8c7f09d6 0xbcc17b8ced1076 0x2f1e25f856505f2)) (q (w 0xb04345824318ad 0x173c42a88bf0af2 0x1aa44e98723178e 0x33bc42c848f137a) (w 0xbdc17a869b0d9e 0x326425f856505f2 0x212c42cc2f705ea 0x12fc14c8bc7908e))) (q (q (w 0x31fe02f833098af 0x15742018405071a 0x111c42a438d851a 0x15ac3f68c9704ae) (w 0x20fc6598415097e 0x172452e4c9798ae 0x201c64cc11d0ad6 0x12fc2b58575192e)) (q (w 0x20fc659883b082a 0x1640664c9798ae 0xf8c1ef80dd01b2 0x32cc25f8b570786) (w 0x325c62b883f082a 0x15942ea857480b3 0x16442180cd883a 0x20da02cc4bf0532)))) (q (q (q (w 0x5ec0aa80610676 0x76262bc2f305ea 0x11b41ef4c978476 0x33ce06f826e99df) (w 0x33d6017803902a1 0x15ac0298055065d 0x33e61a584ba99ef 0x2592556c56b1559)) (q (w 0xadc15e88071286 0x32ce65983cf097e 0x33ee14c841b04ad 0x215425f8cfd8aca) (w 0x33d418b4cb39966 0x3406659805919ff 0x340420e8bc71085 0x211a5e3cc9501de))) (q (q (w 0xe462b485990b2 0x3404647870f0ef2 0x210c269841d10aa 0x24ac342884b10b2) (w 0x1f045e386a90d5a 0x32cc41d8059097e 0x47420a8cfe8073 0x32cc02c8039107e)) (q (w 0x12c42dc4039897e 0x1c3e2598c3a80b3 0xe625f82990071 0x1ad23e0c8fb04fd) (w 0x21e4008800b002a 0x32c06d86b490b3 0xc7c0e6833a978f 0x15e44724c3b964a)))))))) (q (q (q (q (q (q (q (w 0x8840e14c57888e 0x290a0e1c4f709fa 0x1792647c4470af2 0x1bf264ac0ad0182) (w 0x1d9c0058011002a 0x22e170808a9967 0x236408088fb04f9 0xf245bd4cff91aa)) (q (w 0x29dc3c84b7b8ace 0x17aa680c62911b2 0x15843f287d9063e 0x1c6c3c84d038316) (w 0xc2427786d90c66 0x63c0c4818d0faa 0x105420d87cd0f92 0x195c4e988c29a0b))) (q (q (w 0x1eda47fc8ff0216 0x173c3f04d07856e 0x9446534d09856e 0x34362ea89529a17) (w 0xedc55e4d0f8fa2 0x2c9449383f2957b 0x3ec3c84d11863e 0x345605189649a27)) (q (w 0x754318860f0272 0x6240c587b300ee 0x61a68bc7c5052e 0x2cac525826d013e) (w 0x346614b82510a42 0x4540c380db04d9 0x2c6468b874b0232 0x61e14b856504a2)))) (q (q (q (w 0x61c14b8b5f05d1 0x13f20c3cd19024e 0xc7c4674adb95b6 0x8ec0f84d1980ee) (w 0x5a404641f180e2 0x125c26241698122 0xc245aa86a89a37 0x111c3ec87d5116a)) (q (w 0x1f343e28491076e 0x15946768b8f0f92 0x1e440c387e1052e 0x13f23c8cd170e96) (w 0x34760c7818b063e 0x1f423c8c5c90f21 0x1d2c14b87911756 0xa5c06647919a2e))) (q (q (w 0x347e20d8b0c819b 0xed418183090f92 0x634464868b09de 0x2e3a690c18f0312) (w 0x1b7468e87cd1932 0xa5c3ea87c51a42 0x1f842bc8d170e96 0x1e443f287d9030e)) (q (w 0x1e4608e8404830f 0x17660c4818b0bb1 0x62464cc30909dd 0x24d41f74d17831e) (w 0x348e0388138926b 0x2e3a692c51d1271 0x1f12693c29b0ba2 0x1f646688d299a3a))))) (q (q (q (q (w 0x6340c582eb0fca 0x61c3dd8d270f9a 0x34ae2ae826e9a4f 0x349e20e829b1a4d) (w 0x1f1403b8d0103a9 0x349c3a581890316 0x9fa680c1870f76 0x34043d94d278202)) (q (w 0x34b603b87c49a03 0x19545308d2f83aa 0x6340c5810104fe 0x61c3dd87b30312) (w 0x34a669487d89a63 0x1f12699c6550dc2 0x1f942b085751a0a 0x34cc0c6818b133e))) (q (q (w 0x1d2c14d81870f76 0x11c3a54d059a62 0x34043e88b8f1a63 0x34d668287cd0f66) (w 0x341469a829b1a61 0x340668087d10f66 0x3402682c99f0fc9 0x2cb427c4d018b9e)) (q (w 0x34c614d8b8e965b 0x3bc3f283191625 0x260c13f899f09fa 0x63c0c6818b11b2) (w 0x34d43148d2e9a6b 0x6240c584110fb2 0x1d2c3d981870f76 0xfa40234d2f8536)))) (q (q (q (w 0xa6c3a58d2f0fa2 0x11c3d94d2f8f66 0xfa42e48d310e96 0x34de20882ea9a6b) (w 0x34bc69b8d350fa1 0x11c690874a9a6b 0xfa43d987d50f8a 0x34043f087e50af2)) (q (w 0x34d43f2899f0ca2 0x62c0c681870f76 0x3412680cd2f1a1e 0x6340c5841d05d6) (w 0x1d2a682c1870f76 0x6340c58d051a4e 0x34043e681870f76 0x341668087cd1a66))) (q (q (w 0x19545308d2d17cd 0x1ecc3a5810104fe 0x6340c58d050536 0x34043e681870f76) (w 0x341614d8cec97cf 0x172408087c90e96 0x23243f2827f1a2e 0x1b9436e85eb0c66)) (q (w 0x1f543ec8d1d063e 0x1eec0c6818b1a06 0x2f9c3e887c5030e 0x169a0c3cd010f9a) (w 0x240a2f5c579091e 0x61c68347d1888e 0x2c944c28d168fcb 0x62c3e287d50fb2)))))) (q (q (q (q (q (w 0x1f1468b87d49207 0x2dbe1768b6e97cf 0x31e6319862d18f2 0x278a269c29909a5) (w 0x27c2680c6e50c66 0x4da4f8c48f063e 0x340e03b860f1a26 0x176668186310bb1)) (q (w 0x1f22318c55907c9 0x1f943f0890319f6 0x17643e247e58aca 0x17663d987e50e96) (w 0x1ecc2ec8c790f75 0x17643728d288bb3 0x1f9623d859c8bb3 0x1a2a481c38909c5))) (q (q (w 0xd7422d4c798afe 0xde42a389bc99f7 0x25b41ea4d03981a 0x192436a8be69a0f) (w 0x18b45b789c497cf 0x1f1468b86d90c66 0x2e3c14c87bb0faa 0x62c5f38a3b0e96)) (q (w 0x1edc3d985d90f9a 0x61c3db8d09030e 0x13bc19984fc8e97 0x260c53086d503aa) (w 0x6240c586450c92 0x258c3b7418b831e 0x9943f082b50146 0x1f143ec818b056e)))) (q (q (q (w 0x1edc0c4818d0faa 0x1f2420683c3030e 0x1ecc2ec87cd0e96 0x62628f85a0830f) (w 0x13820c5c4711621 0x1d520c6c17f0766 0xa5c59540398072 0x17661e18ca2831f)) (q (w 0x33aa3a5c0df178d 0x2f7401c47558ac2 0x1ece1e18cb08edf 0x1c0a3dbc56b18dd) (w 0x11445f4470388ca 0xcbe2b5832e8f77 0x21123e2c00d179d 0x123c5fe47c981be))) (q (q (w 0x1f5614b8a5c8f9b 0x34923ecc3c7188d 0xd7461747e18b86 0x1f562b287d4908b) (w 0x5ae002800d02d5 0x2d1c64a8b7107a5 0xcec1cf839b00d2 0x28ee0c380c10672)) (q (w 0x297621c84450689 0x2e9a588c4e5138d 0x6b2595c187015e 0x156410683e50076) (w 0x3942ce8a2b0b42 0x26c43ac4b6f88f6 0x33c41eb49b195aa 0x24c300864c96e3))))) (q (q (q (q (w 0x74c1328217053e 0x18b42fa89c504fe 0x61c0dd82450c66 0xa7c0fd81d2853f) (w 0x74a14fc1bb0c5a 0x6ec5f582251292 0x24c2f1464d96ce 0x13bc13f80230c02)) (q (w 0x259c46488d904ca 0x12fc122862b0c52 0x6ec0cf84e504ea 0x6c1324949830e) (w 0x12fc12285f5053e 0xeec346429f84ea 0x2f5c2f183130af6 0x1efc00f833306ca))) (q (q (w 0xa7c36c84ef09da 0x25240ea81d3008a 0x18f42f686710dce 0x13f42ee8275097e) (w 0x91432684e50376 0x61c5b38505033e 0x160c1e0868c8c9b 0xc4c5a3868c8783)) (q (w 0x1a3c5e5866f0afa 0x19b22bec18706ca 0xf0434685d70772 0x7fc326857d0b06) (w 0x13bc276833306ca 0x9d425f829f0db2 0x74c5b385050bba 0x6ec27e81d5008a)))) (q (q (q (w 0x992199c18709ca 0x1940ea43c1834a 0x1734649457d837a 0x19b60dd827e8b07) (w 0x6b40b7800702bd 0x11a42ce466f8066 0x1a7459246718b0e 0x1a7661d84ee8d1b)) (q (w 0x1a844c186850daa 0x13941db89f90d36 0x25261b885a08f7f 0x15d24abc29712ad) (w 0x106c14d80df128e 0x236446a87c0974f 0xefc07a83f08f83 0x8d460c4bc7863e))) (q (q (w 0x1b540ec833d09da 0x9925e7ca610d0a 0x23cc4614bdd995a 0x270c27c48f38266) (w 0x85e10d82171387 0x13da5f3c03b0629 0x2fa627284f7863e 0x307a5f5c1010269)) (q (w 0x15a42af4bfd913a 0x11c45fe4c198b0a 0x2ff6387893f08c2 0x3b260fc0f507dd) (w 0xfc2076c00d000a 0xfec13f4c2f863e 0x39c32e4c47964a 0x414126827e8cbb))))))) (q (q (q (q (q (q (w 0x114450c83d298df 0x30a50cc8e31256 0x30e0c385d70bfe 0x9b20c2c0db0309) (w 0x12444454c9381be 0x123c3d84ca3892e 0x146a651cca30f46 0x152c27784eb0406)) (q (w 0x240e48184dc995b 0x404082810d0185 0x33ae2058cee9963 0x442678c8c90e0d) (w 0x44613e827b0092 0x16e02d805f0801 0x342602880550801 0x343e16e810b0501))) (q (q (w 0x126e07d849b07dd 0x2542195c67d0655 0x19f60c38499093e 0x1312689c0fb026d) (w 0x285268bc4c906ba 0x61c5724a15830e 0x2d660c38b5895cb 0xa2ebc1870bad)) (q (w 0x61c2ed4003830e 0x2d1e0c38b468bb7 0x27fa2f2c1870bc9 0x61c2f149ff830e) (w 0x18f60c3863c8bc7 0x18e231fc1870c7d 0x61c2f64639830e 0x1fbe0c387ee8bdb)))) (q (q (q (w 0x1ada089c1870225 0x61c4a846b7830e 0x17de0c385f692a3 0x78a626c1871899) (w 0x61c46241e3830e 0x31e0c380c6918b 0x2f62609c1871825 0x61c6004bd9830e)) (q (w 0x2d860c38b609803 0x30da5b5c18716d5 0x61c64a4c37830e 0x32561cd8950830f) (w 0x95a68ec0d10d21 0x106c3ae4d218ac6 0xc1c2754d27881a 0x10543ad4d2992a2))) (q (q (w 0x18ec35c4d2d90de 0x12ea67dccfb1a5f 0x178c31e4d338852 0x34b66938d2c9a6b) (w 0x34e6440819f0fe9 0x34ee43583a30e85 0x27fc31e861317f5 0x15845ed4bfb8bc6)) (q (w 0x34fe2088b9a9a7b 0xd126a0c5611151 0x12c1bc8d438bca 0x1304011830f0126) (w 0xf541e983ed1186 0x1c8c49585f10d92 0x123c1db871d0e3e 0x11f42348cb29a8b))))) (q (q (q (q (w 0xe6c18d83389a8f 0x9fc2a684f89a93 0x35363198d4b9306 0xf2c2b5811f0805) (w 0xdbe1b789489a9f 0x1dfa4a4c19f04c9 0x13aa6a8c0b90162 0x4745564ae395c6)) (q (w 0x354e1c38330955b 0x23ca087c5db021d 0x24c0614d5581f6 0x1234243868e9aaf) (w 0x356e1828d429ab3 0x9f26aec56504ad 0x166a6afc2450202 0x2c326b0c50b0a22))) (q (q (w 0x2fc41368c810aba 0x42c3574d6381be 0x35866b088ac9acb 0x350a4e2c1bb1389) (w 0x29326b3c105021a 0x12745724a4d8376 0x207a24ec5a9117e 0x35a62b18cc50786)) (q (w 0x19326b5c54d09ed 0x23644e282d5040a 0x232427686291306 0xb56272819f0c56) (w 0x22d255bcab709d9 0xc243df4d6d924e 0x320e3078c829adf 0xcaa16ac2d503a5)))) (q (q (q (w 0x326c3c5432b8bca 0x14442cc478b915a 0x3bc3ab4c9b8a16 0xf4c0118cb08eaf) (w 0x123c64483f29ae3 0x19a44d287ac9ae7 0x358615b8d609aeb 0x30c22084530d1d)) (q (w 0xf0c6754d7793fe 0x11b41e18c2499d7 0x26264c484029af3 0x144415a82b70f15) (w 0x814276478b8a16 0x159c02c42018402 0xa3a02cc50d0a22 0x2862b282510142))) (q (q (w 0x35ee15682b30c7d 0x235448388c71169 0x326e64d88ac9afb 0xb560dd819f05a9) (w 0x35fe123824916b1 0x2eba6c0c0771345 0x149c31c4d83891e 0x361e1848b109b0b)) (q (w 0x36260f981ef05c9 0x326a5f9c31f17e5 0x12e264dc437088e 0xd541a88299171e) (w 0x143428885610b72 0x16ec25e81f305ca 0x1434288856103de 0x67c1fb88189b17)))))) (q (q (q (q (q (w 0x36244db81d90972 0x8d41aa83510cca 0xbbc03b889d097a 0x1d9a1fbc2c1046a) (w 0x16ec2dc83f71b16 0x21a428685110ac2 0x17ba1fbc5410ffe 0x2f8c13d49b78216)) (q (w 0x3626319898317c7 0x20641f686a71b0d 0x2b2c43c80a1076e 0x2332353c887063e) (w 0x1d9c03b8d8b81f6 0x227418f86a70532 0x1eb417287ff10d2 0x15842dd85b9090a))) (q (q (w 0x224c2a08059110e 0x7bc286851107ee 0x30da172c8a503e6 0xef418683070a4a) (w 0x260c1f684ef17d2 0x18ac31486ad1192 0x1dc0cf81d9179e 0xa6414b87671032)) (q (w 0x8d442785010a1a 0x15043ff82e51162 0x21a418f889d09ca 0xa6c3b343f7914a) (w 0xb54043881900ee 0x1eb2280c8a5046a 0x20c41fb884f8946 0x1ffc17288b10a02)))) (q (q (q (w 0x2294434831f113a 0x159442786a68a03 0x283c0a946a787d2 0x1d9c319841d02fe) (w 0x2c9403080770dca 0x20c40dd82cd010e 0x22c411a85010d4e 0x150412087ff05ca)) (q (w 0x7a4434831f113a 0x21e2120c8a503de 0x1a9e53e85018f16 0x14064648d870a01) (w 0x94440c86a70d52 0xc7c6698831051e 0x1a9e45282e51162 0x3bc1f98d750d61))) (q (q (w 0xc7c24782350d4e 0x227445282e51162 0x224c66988310aca 0x1ffc434831f0482) (w 0xfdc45282e51162 0x224c2478cd31062 0x22c4452831f0482 0x90643487ff05ca)) (q (w 0x67c0ec85010c55 0x1d9c40c807707ef 0x229411a8299052e 0x206405c8b4c8a03) (w 0x2274184804700ee 0x1a9c5c787668d4f 0x2d5c43c86a79936 0x21a42a087ff0a02))))) (q (q (q (q (w 0x14061208887113a 0x360440c8d310ecd 0x20c40dd82cd05aa 0x1ffc45282350a02) (w 0x221c44e88690a82 0x140617288b10482 0x20c414c811d0511 0x34c440c82d505d2)) (q (w 0x22c4452823503e6 0x150444e87ff05ca 0x7ce120888703de 0x2274452823507ed) (w 0x1ffc0f9876700ee 0x29343d642e990d2 0xb340eb862911b2 0x15d414b88310376))) (q (q (w 0x1d9c03b82e91032 0x1404449841103e6 0x21a412088870ac6 0x229411a87ff0a82) (w 0x5320f9c2e51162 0x1eda120c405173e 0xb960e381c500be 0x2fca02fc05f1995)) (q (w 0x1bda174c8d51306 0x28d44ed43f78c7e 0x8d4434889d1b0e 0x1ffc0f981b1114a) (w 0x21a46c087668a03 0x1ffc0d882351a62 0x157c1e6818f0582 0x1594287851104a2)))) (q (q (q (w 0x342808819038a 0xd540f981ef038e 0xb92280c541079e 0xa6467642e5881a) (w 0x1b943168ac30ece 0x22741728887164a 0x140443c854110d2 0x1ffc0d888a5046a)) (q (w 0x7cc0f781c50aca 0x276c5518b1c838b 0x23ec3bd85ac83df 0x123c08082cd1912) (w 0xb9646a8c2e83e7 0x14060e185e30c4d 0x35cc47d84f5135d 0xb340f9848f1912))) (q (q (w 0x33b43b341f38202 0xc541ef450f90f2 0x22d42a584f68a83 0x17ac38f85f10dbe) (w 0xedc1e945eb891e 0x1e2e24b87ac8c4f 0x14442b084b90b71 0x12f41aa83510a1a)) (q (w 0x29f44fb850e8a23 0x1b0436288d50d06 0x20c42b284c90ffe 0x14444588cd3091e) (w 0x14342a183990ffe 0x221c18f81c50a16 0x2062287c8a510d2 0x75c6c381b10142)))))))))) (q (w 0x1a24340862d1192 0x2b2c43c83090672 0x8ec04388310aca 0x224c1d9874100ea) (w 0x1ffc443831f0a1e 0xe6444e88a510d2 0x714285850d0a86 0x143)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,130868728892618215167950853),(20,515044718053547161499015979150),(24,66800826099900788803485832),(25,1351821),(28,548888),(35,815204864639705113),(39,84929621543246900267909127),(44,1153061708111814871),(45,999917878961823879),(47,9076770979996205637767),(65,8117490718327281189009),(66,74357129233564152391721113),(67,31133566412661804285370376),(69,633902378470239620021729198242),(71,828761849185149081),(78,12544200348019135275027),(80,140753260691640),(97,163423802254450952530827460612),(99,207993875794555023565875363844),(102,123707340529817),(118,954862087519248519),(135,163424406791147737239764647940),(136,6288235297788053268561628361850898),(137,212945636025492529259076435972),(146,117657945956485),(147,140204712583349),(178,572017632325533727),(180,62870636581021727692275848),(181,8154415732221512163463),(182,1139548159779528865),(194,65288783476248604302254213),(195,15089819494550180372486),(196,140754468700333),(197,9445872500154570481824),(198,9445746397715736240273),(199,104465887043719),(201,17114833132),(211,10773132750418941878276),(212,450390201857155080),(213,12081004709),(214,11544076420),(215,12080947332),(218,1589840495839526974),(225,886453927976544622506294968326),(226,1925297),(227,11678310534),(228,1860056473481756734),(231,1585335794821480533),(238,1585335794821480477),(239,247718872306884616),(240,16980222109),(241,37480611379034499618013212),(245,4685923384924083265544),(247,33249260523574189116170278),(248,279245718563225617),(249,38387896242242555199545369),(251,1589840494832894014),(256,195719848542253),(260,1139548160517742812),(261,1144052860663316666),(267,108210298300736012535848998),(278,9076874545743393079471),(280,9076770979996407218326),(281,70730204200766575679750292),(288,4990007617582793573196550827589780),(295,14757656497436332810258),(299,139104731463864),(315,1153060609405157557),(316,1153056760309465214),(321,128150822743997068924469279),(324,855785096552431766),(328,240188175608655739887695306760),(335,71951726636971100703095590799884451849),(336,12349513891),(340,9224480046622017315003),(351,15680628719115703754777),(362,38387195256937462955900969),(363,14093884496543291498527),(364,1130504673687797908),(368,9408893424920318804130),(369,77380661434325732129390767),(370,15237474523479968129046),(371,17047216310),(372,15237474527328594370598),(373,140202833805496),(376,80273342496835),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,227),(393,11953868503918762827780),(394,13691822212),(395,14228693124),(404,140754468946013),(405,252563344724350999821138575364),(406,15053002578593220976646),(407,65289927250955564112724121),(408,13826056326),(409,59488956659663841706005026728650768388),(417,1837537924649435182),(418,15053020595190753755202),(420,923326993851793540),(422,932334193106534532),(425,986377388634980484),(427,119860593524899),(432,12987985061900918005828),(439,140754468577477),(441,887303695062114436),(454,609131789255622022017462886550),(480,11363649242107861958661),(486,981902380739747986),(494,9076798001593969074199),(507,1652879341253935148),(508,77380587633866126401061026),(509,2941239),(512,999917878962077846),(515,12618009843414641926169),(531,126035018123768025208995866),(534,9445746396066468855963),(536,122408425186410819356295234),(537,990910679572709523),(538,9408852908469007302810),(589,12617982821817683009561),(590,519972560685230346670207241320874834755615),(596,13209309965288424849455),(607,1491011),(609,29319919527918515213860884),(614,68010047175511386971357332),(617,139103321907353),(627,138554371571884),(628,1585320401255964703),(635,13208364209366475923529),(640,59485042142221567771490256506192969732),(652,1639370194458083372),(653,1639378441399271468),(656,104465887043734),(660,3579091732646768836616),(661,1648386740299874350),(664,139654017433774),(671,3579082729299630088214),(672,8117540287063797629060),(680,1927607717301207090),(702,10920936384940078211079),(705,9408852909568585629841),(711,968391031027835033),(722,9297978721614351212598),(735,1153061708313116862),(736,100062403944471),(747,1751936540138848260),(748,122060220833942),(749,1769950938648330244),(750,13208332683068297371689),(751,3449113),(752,4686022487209388245047),(753,1823994134176776196),(754,1842008532686258180),(755,5497566633712541106244),(756,1878069772278399068),(757,38388006954235494054682697),(758,1751958533056086060),(759,31133308234815862091358230),(760,3449175),(761,959366236432547868),(762,3547445),(763,262462330902642123870004674578),(764,15237582613717973393446),(765,3350797),(766,13134536697922923634724),(768,1612345298024325127),(769,279253416688271382),(773,2629913),(775,3514649),(776,3547417),(779,140204243091640),(780,3350811),(781,3383583),(782,3514655),(783,3547423),(785,3252517),(786,3252519),(787,1531274456680013892),(790,3547433),(791,163279154626568),(792,1130524467044843668),(793,3547447),(794,13134644785966536564809),(795,14499618272979467206722),(796,1783483730447679532),(797,14794766178158820032578),(798,1819512527466643500),(799,1842030525603495980),(800,14942340130748496445506),(801,120960709206164),(803,2531609),(805,169876224393236),(806,886396201694690895436865437737),(807,8117288054694178070661),(809,3137847),(812,11363577185613537116185),(813,1144034165945630846),(814,7859209291242790887558),(815,80273342496875),(820,3547457),(821,609133602681357536392912240786),(822,11437445226701466705942),(823,66498963696984841738494100),(824,140754468692125),(826,4482939947130961613721524744781852),(827,1400689310483333182),(828,1860056471401062422),(829,3318109),(830,2576128491667288936085707345477676),(833,3449161),(834,3481929),(835,3514697),(837,1878068121400131634),(838,12581143384562709635110),(839,14610298737421724516418),(840,80273342496808),(841,80273342496868),(842,80273342496840),(843,1396146124410314777),(846,59490174161313684644864531690544463913),(847,3449173),(849,32644723786275777512284196),(851,5192878755339843400261590732841001),(853,3137879),(855,255041945254946268964603609110),(857,729663412976517192),(858,954843394345042004),(859,63473212927221098099327446318045315116),(861,1134987379439861884),(862,12950091770787864870978),(863,1143994578694602878),(868,3514721),(869,963850593599782998),(872,1265581320588156950),(873,18858098736),(874,3481957),(877,1585320401323089951),(879,3449191),(880,3481959),(889,819735405523927094),(892,80273342496870),(893,1860053722890649650),(894,684627416702812184),(895,1008886589873487968),(896,810728206269186100),(897,139102919524565),(898,3468402264857574031380),(899,107605761626495690282967060),(900,16912711733),(902,1261037034399662085),(903,9445881522749001441487),(905,1053962173398220997),(906,3579082725450735730696),(908,3137893),(909,1396163716932059167),(933,815235655193903188),(938,140204712853688),(939,1950141655940522034),(951,180324806451241),(957,1724912745834758166),(965,129201139884127),(968,74356907868128918665355417),(969,80273342496798),(974,7932928714643804045462),(985,1148536116775346326),(987,7969961830873688367239),(989,1878069770868924493),(990,4685896367176019271718),(991,255046176864326375480163336233),(992,15237433991081509568534),(993,98961885552692),(994,118761685434515),(996,544758907138954726934582444164),(998,4685909891720205819926),(1000,12544348973408069525524),(1002,139650259132566),(1004,118761551470739),(1007,77380661434359819607163062),(1008,17114833101),(1010,1153060609606721693),(1015,983027757818548728225922727940),(1028,139646433140805),(1039,74357129233564152391909510),(1040,139650191056927),(1052,1396163716932083743),(1054,12080873597),(1056,9445746397716005191887),(1058,1878056575655616589),(1060,12214403135),(1062,38386863152510234679238678),(1064,1391671665264181284),(1065,101167352160389),(1067,1153060608667197597),(1068,981901280825409620),(1069,193528878342238),(1114,12618036868861838114889),(1115,12618036870511105556559),(1116,2892057),(1117,3579091739243838603272),(1118,40878142403238244656329589621535522871),(1119,1720444885033271358),(1120,14093884498192558907423),(1121,1540282755446382614),(1122,119996218156275477900419097),(1123,1720444882952806462),(1124,3416421),(1125,1265563178176659478),(1126,3468379737509561810952),(1127,3579060201952221798408),(1128,140204713017564),(1129,9408812373322977894598),(1130,3383639),(1131,215426352508498191853126098952),(1132,3383607),(1133,3800308532600855928854),(1134,2287643992258225815572),(1135,3136225745947647483926),(1136,14093884498192760234015),(1137,3416445),(1138,4612235516962065334364),(1139,4612235513113774637133),(1140,4990007617582793537179848369389702),(1141,98964569841716),(1142,1261055728110739476),(1143,1153061708313116883),(1144,3800277003554703794198),(1145,3468379745755899019284),(1146,1265563178176757782),(1147,3800308532600855928840),(1148,12655038443398636167190),(1149,1540282755446104086),(1150,77380587570808037050065044),(1151,28412966877252667945951263),(1152,1153061709319676109),(1153,9445746396616225054880),(1154,9408839395470833500310),(1155,3383679),(1156,12617964806318856790047),(1157,4685864854623212724255),(1158,8707854093673433104436),(1159,1612349146651205702),(1160,119302649348120),(1161,119303454654488),(1162,8117540287063797440665),(1163,255046176938135870873455444041),(1164,1153040264211710024),(1165,7674552683927042113669),(1166,140754603188444),(1167,3579091739247999860758),(1168,9076798002144061571143),(1169,210562987049040),(1170,1544781406935744532),(1171,2941271),(1172,1603336998251692068),(1173,3416405),(1174,2892117),(1175,2892097),(1176,38388006895682650443800607),(1177,1873550777609060432),(1178,115465033918161135642271766),(1179,101715093651496),(1180,140754603188460),(1181,1720444884831944759),(1182,3137857),(1183,140204712927452),(1184,15906414724),(1185,689132662241525788),(1186,707149264136339486),(1187,135802035544212),(1188,11363649242107862130708),(1189,100617461989524),(1190,16576921686),(1191,9371635122109512581172),(1192,262470492037476332793191841836),(1193,140752589611192),(1194,1153040264211382344),(1195,140751985369269),(1196,101167217672339),(1197,117110337872019),(1198,990910129817165977),(1199,9408695262688423854230),(1200,1724930340168548422),(1201,9335025395928627650708),(1202,101167352160404),(1203,3416373),(1204,140754468700365),(1205,140754468577437),(1206,2793781),(1207,25692699239112873404039188),(1208,119307279974472),(1209,2924885),(1210,30528992889958886600376340),(1211,3579082728199984545812),(1212,959367887847833757),(1213,3514709),(1214,9297843613625530097688),(1215,725165861937872926),(1216,140754468700269),(1217,3383655),(1218,2941285),(1219,1720444883154198590),(1220,609133602681357522099328303254),(1221,77380587521269540660576461),(1222,1531270607113969684),(1223,9335065929974743072916),(1224,139104999973021),(1225,115465033918152339079282710),(1226,968375085894385718),(1227,1860016886029533206),(1228,954864831465685016),(1229,101708449873944),(1230,954864831465701400),(1231,1396185707164614694),(1232,141301472280660),(1233,279249567927812104),(1234,175930383663135),(1235,3579091732649990455304),(1236,1531274456948449348),(1237,3579091732649990471688),(1238,9445881522749001547998),(1239,38387896201690914952200230),(1240,83572547723273),(1241,1531277205727518788),(1242,3579082725450735714312),(1243,31133308234815862091358239),(1244,1603349094557589540),(1245,12080619560),(1246,12618144956902162448454),(1247,1481731012152557588),(1248,175930383720496),(1249,108210298332287599078989862),(1250,11437445230550093045801),(1251,13134536697924198768681),(1252,4686022487209388245054),(1253,572024229395562527),(1254,1603340847750471748),(1255,1589821251701587988),(1256,228704928907356),(1257,3514711),(1258,2810167),(1259,226505905651804),(1260,4686035998007800537158),(1261,10920927384338698674214),(1262,828762948898103429),(1263,3579091739247999762454),(1264,3579091739247999860806),(1265,1396185707164639270),(1266,1531278304836354068),(1267,9335160511064878760114),(1268,1540282755446382662),(1269,1400671166997774358),(1270,77380661402821425928437922),(1271,1544764912113598486),(1272,2576121064631516120094526006411289),(1273,3579091739247865643028),(1274,101167217918085),(1275,12101424440460527869977),(1276,12544240884268099321929),(1277,810733700538114069),(1278,3121493),(1279,1787965337157812228),(1280,228700096462856),(1281,187468410421256),(1282,38386973855493776128655380),(1283,1531274456545517588),(1284,1261048030589820948),(1285,810717758425391156),(1286,4685909894469455069254),(1287,1396198901773951014),(1288,12101392913613734617113),(1289,98961751318580),(1290,945824577910286286126261583916),(1291,100061262946358),(1292,15385147574503101579341),(1293,21476286526),(1294,1144052852139499615),(1295,101167352160420),(1296,6641476438213530296372),(1297,141299324796980),(1298,3579082725450735730756),(1299,17248010364),(1300,138000857333908),(1301,9445872497403442266260),(1302,105015575691437),(1303,1134975279509479447),(1304,2924873),(1305,702608275946020885),(1307,9076811514592278274246),(1308,69825498701864),(1309,3791573151829844753678697739414803464728158229),(1310,180871340670984),(1311,180871340654600),(1312,12282405028),(1313,4686022494356415168604),(1314,79169736351753),(1315,154487894016080),(1316,3579082725447514095624),(1317,12282404997),(1318,93695551328666361425813529),(1319,1720444882952634419),(1320,1720444885033402462),(1321,12282405012),(1322,2287643984011888607240),(1323,2793753),(1324,12544222866021097775172),(1325,117658214178902),(1326,123314344747336099095494722),(1327,226501073223688),(1328,3481897),(1329,13209454080476299665487),(1330,3210116313280386637844),(1331,12987079838376353505309),(1332,26297162157928486757777430),(1333,15975263202941212065817),(1334,187468410437652),(1335,3394583760612538630164),(1336,1261038134985170951),(1337,153941627314198),(1338,196264503443464),(1339,1396146123605008409),(1340,9445881522749001547966),(1341,117651435364375),(1342,12618144956902162473030),(1343,6715317457704702353462),(1344,819702964561322007),(1345,1955580071587468181512),(1346,1261048029516038149),(1347,1540278906014556182),(1348,176473294159880),(1349,10920927384338228887560),(1350,1134975282328625239),(1351,3579091736498750930966),(1352,47833587851287),(1353,10551960978765486694414),(1354,89464237222577360865640473),(1355,1144031959606616104),(1356,954848893111279751),(1357,38386973832974678278848541),(1358,9076626847213795205143),(1359,2924825),(1360,141301472264276),(1361,2941225),(1362,572004987136565279),(1363,1396146124611698719),(1364,3579082729298824781846),(1365,1720444884831887391),(1366,8191327264458348617881),(1367,14130777965448451899423),(1368,945888953394594157173219557438),(1369,1720444885033271351),(1370,14093884498192760496183),(1371,32644723813277031559643172),(1372,1771072099553237975048),(1373,972895731307806868),(1374,31133566489239492302766102),(1375,1396172513025081391),(1376,4685720713594532995080),(1377,10920801280799883444249),(1378,6715317451105014849557),(1379,12544348966810663755796),(1380,3137895),(1381,1153056759638302904),(1382,14966907014),(1383,972895730301067411),(1384,107606942186582415551791124),(1385,7969952822021810364549),(1386,79167588868105),(1387,954810955395702807),(1388,1950072384023330824),(1389,31133455808773400576704534),(1390,12282405036),(1391,12544596665889882275860),(1392,9076694401758298259591),(1393,32644723813290777401393160),(1394,314470321470415540720478142508),(1395,1612345297018077222),(1396,1544774809060671496),(1397,7785354762053053759622),(1398,65288783476258500376731781),(1399,1535786853340037188),(1400,140754468946029),(1401,9445746397715736682656),(1402,9445746394417134690464),(1403,9445746394416463216797),(1404,77379554476576516559077533),(1405,1144052858179518559),(1406,7969822190145161576581),(1407,828761848245624985),(1408,138001058799764),(1409,841876607301395186338562195524),(1410,881490688558527355139562184772),(1411,9076811516241478590614),(1412,101167217582213),(1413,117661972086867),(1414,7969952822025031950489),(1415,1396163716931960863),(1416,13134545706772720951337),(1417,9408852906269715513494),(1418,12101424440460393652241),(1419,5152261941744122052368617246605334),(1420,9076626847213997645974),(1421,572017632124321840),(1422,1612349146651205670),(1423,9408852906269715611798),(1424,117659959222405),(1425,25692699261640218597556232),(1426,13208332683068834390054),(1427,4686022481711024300054),(1428,4686035992509906411542),(1429,14942159953224739758086),(1430,38387453520385336395939878),(1431,1720444885033402430),(1432,1720444885033213983),(1433,100066028134454),(1434,138550680191030),(1435,16912711782),(1436,10470006856),(1437,16912711752),(1438,4686035998008270356542),(1439,1135007169977704471),(1440,138546787295301),(1441,14093884498192089202719),(1442,8117396154280179900564),(1443,262468981064678267941168398340),(1444,102762421323924269040902169),(1445,3394583752915957235732),(1446,3394583752915957219336),(1447,3394583752916225695752),(1448,29319587400947447055491097),(1449,11437445226701466550279),(1450,126037305911851280644087876),(1451,140751918506168),(1452,2150190453584585897409895756611588),(1453,9445881522749001416894),(1454,1153060607593218229),(1455,12550865077),(1456,14647012062339038109700),(1457,9261373529272213880982),(1458,1261023840260128773),(1459,13208364209366676987945),(1460,1261054626988498963),(1461,3456759802610970293228846808983953707041439748),(1462,1612345298024800335),(1463,1153060607123431581),(1464,8458606640825314068308624958464037),(1465,906280312266797303404293373990),(1466,1765480330611507246),(1467,1396198901304148006),(1468,1585320400517718047),(1469,1148538315999994054),(1470,10773389459995748507652),(1471,572010485097603134),(1472,12544240884268098854917),(1473,1396149973036482579),(1474,1396149973036507155),(1475,1585336894333083677),(1476,1585336894333083733),(1477,16040648838),(1478,140754467790941),(1479,140751918268569),(1480,1396161518378606614),(1481,27808430076882417189330964),(1482,140754468700347),(1483,13208332681418425950249),(1484,13208332683067693391913),(1485,1139545960756215992),(1486,77380661420849020725158022),(1488,8117540287063797440669),(1489,9335025395928627847325),(1490,572010484359102495),(1491,140751784026265),(1492,1396183508611162150),(1493,140202833543321),(1494,99135643833552435346219033),(1495,31133418946813199999639560),(1496,609131788111892360949530787975),(1497,1540298698834763798),(1498,1261048030589820950),(1499,74356907868128918732193926),(1500,11437260579116744433689),(1501,14130629332913430413334),(1502,13023973324872827199510),(1503,1585335794821406800),(1504,990910679573217301),(1505,208915598762076),(1506,1720444884831576111),(1507,12618036865012607426579),(1508,1747464832456163372),(1509,37480722203628425615786028),(1510,37480722203630075017445425),(1512,7969822186296534294537),(1513,12433582936723997425730),(1514,262470492148165809933201719312),(1515,1639378441399271473),(1516,25390246441303524251942918),(1517,1148557009711120606),(1518,30528992813381748808515604),(1519,195720251220004),(1520,1148557008100319422),(1521,108210298300744259745538086),(1522,15385134053259932745778),(1523,13691822245),(1524,13208364209366677250121),(1525,10330568524683177787400),(1526,1261054627659587589),(1527,8153897781426362400790),(1528,7969822190145161560199),(1529,108211478892378172974243878),(1530,1585320400987488287),(1531,1396220891536703526),(1532,1603340847884836932),(1533,214020291254243630300654520572190951052600703864324100),(1534,9445881522749001441380),(1535,1603336998922854436),(1536,37480722140567033904218156),(1537,210015244607582),(1538,815237854217158696),(1539,13134536697925876686916),(1540,1612345298225651719),(1541,881490688558824548731148017732),(1542,14094897809210108289103),(1543,959366236432547880),(1544,12101501004952929615880),(1545,207993875794555024665588318212),(1546,15237474531176885067814),(1547,108312969494662),(1548,9408979012556504359090),(1549,37480722203628425615786021),(1550,10920657160112907026437),(1551,12617996332616565071891),(1552,10920927381589449711621),(1553,17114833116),(1554,990910679573217413),(1555,1771072098453726330888),(1556,14094897809208564785231),(1557,1720480069539807326),(1558,1603372184301772868),(1559,12618036865013211799574),(1560,1783486482179801134),(1561,175925082054687),(1562,195720251220036),(1564,999917878961037335),(1565,7261914757906635710466344683380773),(1566,33249260510085932839911446),(1567,972894631594459268),(1568,269902968788186869195566759980),(1569,1837529677708247086),(1570,10810269458237556883522),(1571,255046176679795867854066466838),(1572,194065480204296),(1573,3579091739243838619656),(1574,1819512527466668073),(1575,17114833069),(1576,981902380337037398),(1577,17614096554156082120610028742137651204),(1578,1544791303614152742),(1579,4686036004055785652309),(1580,1950105370647273477),(1581,140204712902846),(1582,1265555480655724552),(1583,29319144656548039114235912),(1584,12101519016052702380037),(1585,31133566403654604560826376),(1586,31133566480230643780583444),(1587,1013430876867567764),(1588,1153060608667295957),(1589,1616862093402554430),(1590,32644723813297375276466196),(1591,1396163716931960851),(1592,12544240884268099248148),(1593,1603340847884836900),(1594,3579091739248268337174),(1595,563003285842878486),(1596,15385156568508619440178),(1597,12617964804669589348377),(1598,1013431976714764448),(1599,13826056359),(1600,887310293809660038),(1601,1932073379146440726),(1602,175925551824927),(1603,1013431976714764496),(1604,12655038445049581330454),(1605,9076622340864584368191),(1606,9076798003793396162710),(1607,4686036005155297280085),(1608,3579082729299630284831),(1609,959367887847833753),(1610,17614238560735380151456110419145769004),(1611,1333088032106094600),(1612,13134536697925339783204),(1614,1544768760739938326),(1615,77379554490087314904318097),(1616,9076770979996205965462),(1617,139652338819167),(1618,38386973864503722618839062),(1619,99517748945044),(1620,5152341173534926822957440892027030),(1621,972894631594926228),(1622,110025384225213620800815172),(1623,139104127328388),(1624,215421516141055859897210675204),(1625,981897982155882520),(1626,175926021529617),(1627,1724939137335443526),(1628,13245091046183726817305),(1629,1720444884832075831),(1630,1950087779065298964),(1631,9076798003793396162695),(1632,9076798002144061571207),(1633,7932955736241568268438),(1634,122060220833927),(1635,2547999),(1636,3468235611326772363289),(1638,1396185707164639254),(1639,1261048029516054545),(1640,1616862088905768998),(1641,38387195238940657773371433),(1642,9335025395928627650713),(1643,1139528917520195737),(1644,140754468700371),(1645,1153061707239252158),(1646,1130525566757953671),(1647,28412044404934394966654998),(1648,1400686560898859058),(1649,1153060609606779089),(1650,2695489),(1651,4685968444013859700798),(1652,990910129816969369),(1653,1139534415213011140),(1654,1153056758832758937),(1655,9335065929974743187652),(1656,126041880375618785197236244),(1657,7859141737249454194841),(1658,7969880750134456926341),(1659,65289927187904617560219783),(1660,1144037465621381325),(1661,20605184100368234344513846969725632540),(1662,139102516600985),(1663,15237433991081979469849),(1664,1616862088905793574),(1665,945892588104301574292467490895),(1666,1153056758832734361),(1667,1391662868097286164),(1668,999917878961578119),(1669,100617461899412),(1670,15101255864),(1671,11437553330685045162015),(1672,31133566520765789206003734),(1673,1261055726500126728),(1674,101167352160277),(1675,193520556818509),(1676,31133418915280303409061913),(1677,1585336894333091871),(1678,7859020122464376094760),(1679,959382182505652377),(1680,139102718189752),(1681,1261030437329993745),(1682,140754603188429),(1683,119311306506264),(1684,3969679664935280474793129573946818688950059052),(1685,950360688592978068),(1686,119302783664152),(1687,12876304794493026664514),(1688,140751918243993),(1689,1144037465621504206),(1690,262463237744553761983627837444),(1691,140202833797304),(1692,117653515968549),(1693,1134986279256858705),(1694,140204713033950),(1695,1139545960756207800),(1696,16576921702),(1697,262470492037476332790507159556),(1698,63639366426696328461942222926344003650),(1699,9335047910074916995096),(1700,12101501009351378804804),(1701,124833028351988749761298454),(1702,130881457479341079802462230),(1703,999917878961954963),(1704,954848886466486293),(1705,14027382918),(1706,3468379745756301697044),(1707,163423802254450953630540414980),(1708,119687567288493311217205314),(1709,17614096571487847391846150224063021060),(1710,139102717935799),(1711,11437373172956055117849),(1712,17181794357),(1713,7969952807730373984409),(1714,255041945254946268964603609119),(1715,2150158273491163044391432973639684),(1716,999917878962200782),(1717,13208364209365737611315),(1718,13245226167367962869833),(1719,31133566511758590756855849),(1720,462799306899207946952516221462738133770261),(1721,4685909891719534927894),(1723,144295177574126863061208438789530416365572),(1724,9335065929974877429893),(1725,224857241853998),(1726,124826276812127629019258942),(1727,2150190453584401461496005454520324),(1729,38387195238940658444607496),(1730,119688342114800850189107244),(1731,107598198429891477224464425),(1732,130881457447797740938911782),(1733,3468379737509964488712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc1f486a710d1 0x143e0508b5710f2 0x28428789531125 0xadc56e88188143) (w 0x2842e788ad03d2 0x1ffc18f8cd31062 0x175444988a510d2 0x7a605085c91162)) (q (w 0xd541a884bb1ad1 0x2842e485d50ade 0x20620f4c1e9110e 0x131415b86c316aa) (w 0x1e2c4584351888e 0x21e4184835086ab 0x22b444e886903d2 0x175444983550b9e))) (q (q (w 0x1dea050c0a10b92 0x2acc47c81e991f6 0xd56166810106a3 0x143e2ca89fd13f1) (w 0x11c288cd611031 0x12144d5831f0adf 0x150c1cc88a504f2 0x15c42b681c50a16)) (q (w 0x21a403b850d0142 0xc7c6c546a78ffe 0x224c02c88870f5a 0x9e424280770d4e) (w 0x22c445287ff10d2 0x16605085710ada 0x1643b3829b0a21 0x15ba02cc0a10ae2)))) (q (q (q (w 0x14342a183991b06 0x71428580a10ae2 0x1ffc452876700ee 0x23da13cc05910d2) (w 0xa5c288456f859a 0x1d0411d856f1062 0x1dc13c88930766 0x21a42a187ff114a)) (q (w 0x15c40e2850b0a1a 0x1663b380590142 0xa6c40c85711ac1 0xf5a02cc0a100b2) (w 0x29c5b540a18612 0x9e65b08638838b 0x13aa285c0f30265 0x9ea286c4ef16fa))) (q (q (w 0x14942d345118496 0x8c60946a78926 0x1d9e28b8c528e83 0xc243bdc43f1351) (w 0xef424c83ec8f17 0x8e40ec47ad863e 0x2f4c1d347ff8336 0x68418884ee9033)) (q (w 0xcfc1b184ca9063 0x301c265484f873e 0x44a434c39f060e 0x1ac2f1409d813a) (w 0x1dc19f48798272 0x18e40dc89fe910f 0x22761df89fe9127 0x229607a80ff0bc9))))) (q (q (q (q (w 0x132a456c3070671 0xb1c31e48b1888a 0x2e245e548f785a2 0x27f62a284f89353) (w 0x124408588fb0e35 0x28d608689fe91f7 0x13e610e822509f1 0x44608880030c09)) (q (w 0x67c272829f03a9 0x18161848928853f 0x22942f2832707e1 0xc3c60383d29253) (w 0xfb41c18a5096d7 0x1ae422c4a51893e 0x19409b44598c76 0x3ec3ca463b81fe))) (q (q (w 0x2df602681d48d73 0x1e5a5cfc0b90f2d 0xc6c1a24bcf81f6 0x301e3ff88f697a7) (w 0x350a609c0d71a15 0xa3261bc30b0636 0x30ae2a985771856 0x168451585131859)) (q (w 0x307600d8c1c985b 0x314e3b482951065 0x326e28485070df5 0xd1216bc58105ad) (w 0x16b42d583830afe 0x114421f868e9997 0x223423a87849ac3 0x218423a877c9aeb)))) (q (q (q (w 0xb1416786389b03 0x9ec15386fa858b 0x36362a485949b07 0x363e44884750f11) (w 0x30de1828321186d 0x2df26c8c5870cb5 0x1040ea4b7d808a 0x2df65be83f10092)) (q (w 0x1bea6c9c9ff0dd1 0x1a419d425d84ba 0x6ec27f4d958642 0x366608c86ba9b2f) (w 0x7d25c1c1051705 0x16417041f580b2 0x2e02c800a85c3 0x52008c0590021))) (q (q (w 0x1641fc401580b2 0x8ce02c823287f3 0x22a389c0590e25 0x92c6c1405980b2) (w 0xe4049810e8117 0x366e00587009b07 0x1bca6cec2c90c79 0x1aea6cfc00b002a)) (q (w 0x4437c4da1802a 0x27e26d1c00b002a 0xdec19c4da59256 0x446cd43818702) (w 0x6441374d9b802a 0x3bc0a74da7832a 0x2c00a86909b53 0x155c12987de9b57)))))) (q (q (q (q (q (w 0xdb61b6859884a7 0x70a5cfcb9f0e91 0x1141f841c38c02 0x2c0088da0808b) (w 0xab4159863c8c03 0x36b615e87729b43 0x1e4a6d7c32107e1 0x36c6008800b002a)) (q (w 0x1d426d9c4e509dd 0x27ee4fd8747017e 0x204c6dac0b90ec1 0x36e60868dae9b6f) (w 0x1caa4bfc97f0ed9 0x4ca6ddc76d02f2 0x96c5cf4dbd81f6 0x36be0848dae973f))) (q (q (w 0x12e26dfc0c11b05 0x37065ad8a790726 0x1fac3b98c130fd1 0x5400880169b87) (w 0x2b143a94dc58016 0x109e2bd8426958b 0x1ca26cccd991065 0x24fa394c17b02fe)) (q (w 0x446d5493f88ea 0x367e0088d9e9b57 0x350a6e3c4490f1d 0xde41a24dc98622) (w 0x13245c48d17114a 0x372e17a848f016e 0x356a6e6c51309e1 0x2dc2f2430b8616)))) (q (q (q (w 0x2dc4524d5b8152 0x2daa6e7c43f068a 0x3746464892b09ca 0xfb26e9c3a909bd) (w 0x7d26eac31f15d2 0x249c5924dd7841a 0x249c6174dd9985e 0x1e3c059876a9bb7)) (q (w 0x1d24059876c9bbb 0x1e0c059875e9bbf 0x230c6e583ec9bc3 0x372e1db89d30d92) (w 0x273a594c0fb1651 0x273e1db8a670892 0x27c002811901d5 0x2abe5578b309bc7))) (q (q (w 0x2b7e409868d15bd 0x24ac36186db0f2d 0x19f6125867c9bcb 0xedc1eb8a5711d9) (w 0x315662a8c7a9bcf 0x138a536ca6d158d 0x37a62e98ac78766 0x24ac4648b6b1995)) (q (w 0x2f436185450bca 0x123c6a28a0d0b56 0xb344e78a6716fe 0x230a05ec449076e) (w 0xc2a533c48f1912 0x43405e4d45820a 0x37ae0108cb0817b 0xc7c4f084910f4d))))) (q (q (q (q (w 0x37be20e8b9a9bdb 0x30bc19c84871a89 0x36e418f88b5116e 0x25cc5814d45876e) (w 0x6c6bb4973960a 0x27a419d89f90702 0x1b5c46a868712f6 0x13bc082810d0d9e)) (q (w 0x139418f8c65157a 0x2f21c0c309076e 0x223a055c91f0156 0x1e9a05ec787139e) (w 0x2a6c3c24b039922 0x249c5f44a9b911a 0x2c166ad8344924f 0x379a56ccad90d61))) (q (q (w 0xfec58e4d778166 0xedc22480aa9b73 0xb4445f40ab891e 0xb3448587a49bcf) (w 0x37ce2238a6e9be3 0x20543e18ae9185d 0x2bbc1e94ae99016 0x27e46a48a5c95df)) (q (w 0x1ab42f2892b0d0a 0x22d46ea801d0d52 0xf4a6fac3b70702 0x1b4c09b4c0b9816) (w 0x317662e81368da7 0x25ca172c2e50c0d 0xc245774df781ae 0x1b846b5827c9bf3)))) (q (q (q (w 0x30bc35886ad0c66 0x316c5ed82c10a46 0x11c46cd4d6b8ac2 0x24ac5b84dfb88c2) (w 0xedc6178abd0d52 0x13ba55ec4e50612 0x232434583d704c2 0x1aac4f442619256)) (q (w 0x1aae24f831b1566 0x242e166890b0f5d 0xf5c4ba825d0d35 0x127c1928c3c84bb) (w 0x2dc6594879e93d3 0x22d26fecc6b1639 0x2b8417e4927924e 0x380605f89ce9bff))) (q (q (w 0x22d248bc3b7122d 0x24961db8309124a 0x23fa701c3eb09f9 0x3512702c4910596) (w 0x1a6c35088d50d0a 0x114421f89509a8b 0x38261d784e29c0f 0x1c6a705c4731965)) (q (w 0x2a02484c90913aa 0xb2c46f4a818202 0x383622a874691bf 0x350a707c6251ab1) (w 0xcea708c327064a 0x89c35b401d803a 0x1c8c0bb85ad06fe 0xd7435889d30c3e))))))) (q (q (q (q (q (q (w 0xedc3e6853f1186 0x384e1698b7f091e 0x1c726e4c30f1b91 0x32744614c7998f2) (w 0x15342a4825c993b 0x4d212ec2491b92 0x3fc30486a9008a 0x37261598e12808b)) (q (w 0x5d2709c18714b9 0x38560ad86610c36 0x35526cec2c31b39 0x134c4474d558946) (w 0x10742704e17905a 0x24ac4648c0a9c33 0x30bc55e86a90aee 0x2af62728309076e))) (q (q (w 0x232413085771815 0x98627283091256 0x22d40e1839f1c1d 0x1a0435486dd0672) (w 0x260c1994c0b84c2 0x27be4f783ee9c1f 0x386e0cf830912dd 0x2c5270ec2cd1389)) (q (w 0x18b47074b158746 0x67c27686d90d9e 0x22a707c24509ca 0xe4c5ad408b91b2) (w 0x25ca70fc5850b76 0x226440a89738612 0x1a14370869c9c43 0x139435486ad1192)))) (q (q (q (w 0x20444098a13137a 0x1a7618f83b70fd2 0x1efe4098a130f7d 0x365a58bc10b162d) (w 0x2d6c29184851ada 0x2d6e18f85850b76 0x35b60e3809f051d 0x386c6cbc54d12e9)) (q (w 0x2b6656c88c29c37 0x388e0cf83091c35 0x3762185c2f30615 0x201440581bb0202) (w 0xb7464e4e25902a 0x1b543834e278946 0x38a635286a10bea 0x17d446485130e0d))) (q (q (w 0x10dc35886a90b42 0x1c161db870507de 0x31b2715c9810e0d 0x161c2ce4c6d8612) (w 0x38be28f82e09c5b 0x341e0608d070781 0x389e122810b1c4d 0x3041888d971a0d)) (q (w 0x1b8441883329a0f 0x194432a88c914c2 0x38c6122819f09ca 0x1c1a719c577135d) (w 0x24ac46483d5171a 0x4434a4b8d92ce 0x360271ac0150016 0x147c0fa4d81856a))))) (q (q (q (q (w 0x38e66aa87a69c6f 0x5944d282271c29 0xc626863d0c2a 0xab45bf81090bc6) (w 0x123c1698dc90566 0x59605680c11c02 0x208a30aca4f04c9 0x10dc02c8d071c1e)) (q (w 0x1674289851f0a66 0x21b40cf85850326 0x173c3e3886310ca 0x27ca6e4c80b076e) (w 0x5946c14e018172 0x25ec5be88c307aa 0x1b3c36b862d11aa 0x123c70080390db2))) (q (q (w 0x38e43b04d83876e 0x91c69a4db79b6e 0x84c37d82b30492 0x162427681f50d9e) (w 0xc44289851f0aee 0x25d42d0859d008a 0x30aa022cd81171a 0x2e34382871d01de)) (q (w 0x91e2ad848f076e 0x166c12381650f3d 0x13b43ac85130532 0xedc6838d831c02) (w 0x67c41b886704ea 0x91e247886509ca 0x22dc52e818704b9 0x18b446a86fb16fa)))) (q (q (q (w 0x15dc27686d90d9e 0x10e42d0859d0a26 0x219c1db8247086e 0x2194272819f106e) (w 0x1d6405c8044848f 0x1394123886109a6 0x20dc4318865033e 0x173c1db88670f8e)) (q (w 0x38c44e240459b92 0x1d8c12ec2cd048f 0x97441147058ea6 0x3724022886310ca) (w 0x241c6038cca808b 0x229409685e30c5a 0x1b3436080a901fe 0x247c5068311061e))) (q (q (w 0x10dc57784c513e6 0xedc2cd859d0a26 0xa94127412d891e 0x1a2c48380031996) (w 0x2dc07f88a51ba2 0x283436186c10152 0xedc26289f3123e 0x202a001c48f09ca)) (q (w 0x14cc02c4045808a 0x161c234859e849f 0xc3e6aa8794854b 0x93a022c0450fe1) (w 0x2bbe49c824f8a3e 0xedc71187d71142 0x25ec51d4b7d8b9e 0x98418f86d70d02)))))) (q (q (q (q (q (w 0x22a445788091b0e 0x2e401c83b71142 0x1f6c24289169477 0x93c21b8bdb0fae) (w 0x15940c9859d0a66 0xf325c6c5850b9e 0x4c0ca855f085e 0x173c299824f17b6)) (q (w 0x1e12603c5850aca 0x28ea665c7871ade 0x2df62e78b7d171a 0x16ac2d382c715c9) (w 0x160457284f6971b 0x1c8c1598b8d0a8a 0x274c22284390dc2 0xc7c45a8a050d5a))) (q (q (w 0xedc71188471132 0x67c35144f7891e 0x226c0b287a68b03 0xe41db84370b02) (w 0x144c5be84f70172 0x228c0b287a88d47 0x1e9a0b2c0b90072 0x274c13087231556)) (q (w 0x15dc0b288b50d52 0x123c1db86a30b3a 0x1a8e2e78b7d09ee 0x10dc0b2831f1419) (w 0x13dc1db86a30b42 0x24320b2c5cf16fa 0x1efc40e8437180e 0xc040b288150d3a)))) (q (q (q (w 0x1142c883e9079e 0x38143d34165897a 0xedc711869d9056 0x28ec21b891c8d47) (w 0x144c34e83b70b02 0x28ea34ec6a30b9e 0x173c351869d1272 0x22d46a48a148d3b)) (q (w 0x241c64d86870aee 0x1b3c36b859d11aa 0xedc2c084f1086e 0x13c6184819f091e) (w 0x20b434d89071275 0x10dc2bb891713f2 0x13c428985a10b36 0x1a8e18f8cd289e3))) (q (q (w 0xedc12f82b309e1 0x1a8c44c425f891e 0x173c27b825f1056 0x37ac6ec425f8d3a) (w 0x6ec1c0844915be 0xedc40a8e250f7e 0x204c4028817097e 0x596022816504be)) (q (w 0x134c3b5893f13f5 0x1f4c577889684bf 0x2e412f44f18b9e 0x388c5fe88a084bf) (w 0x173c1db84f104be 0x26c419d425f8aca 0x13de70b876289e3 0x36541f684a31b7d))))) (q (q (q (q (w 0x2af413086810d52 0xc2405c84f7063e 0x9d42e783b71c46 0x22342698db684c3) (w 0x160212fc25f04c2 0x64c2ce8513086e 0x240c6c842618b0a 0x11d40bd899112d6)) (q (w 0x1dac44b878f083a 0x389c3d245818b9e 0x173c13085811052 0xedc71180b9017e) (w 0x10dc23a8cca8d3b 0x5ec7138776921b 0x168429d84e312fe 0x1a74382841d121a))) (q (q (w 0x97c2e782610b02 0xedc71180bf0172 0x2ff2130c04502ca 0x1e9a2c0c5cf0ac2) (w 0x22342c088a11c4e 0x11412f82611056 0x3ec574425f82ca 0x134c3a880770f2e)) (q (w 0x9864088a13076e 0x23242eb8bc909d5 0x1b74086810508a6 0x2b7c5928dd91962) (w 0x13940dd819b0342 0x205471287bf0702 0x204c5098261100a 0x59412f8817100e)))) (q (q (q (w 0x5960228591076e 0xc7c55e84e51815 0x1ff42e783b70ff6 0x97e13a83090fda) (w 0x9863088dbd0f29 0xc2405c83d70d4a 0x1fdc269874f076e 0x24243ca425f84be)) (q (w 0x160612287fb063e 0x1fe43f4825f0fd6 0x15d2022c04502ca 0x1e520b2c5650532) (w 0x1c645ef425f8922 0x1c4613469d9806 0x1c662f18da08e0b 0x2b623dfc3b713e5))) (q (q (w 0xfba484c0ff00ca 0x5ec271490d93aa 0x41438c493f883a 0x2756187874e92ff) (w 0xdca502ccff0c0d 0x158c69f4035806a 0x28562078aac86e7 0x1c3a51dc40b1af1)) (q (w 0xbdc5a345c78b8e 0x7fe0ff8c0085ef 0x30a24dc3bd0935 0x10346b440c38072) (w 0x26262b589888e1f 0x355a087c039021d 0xbd41954aad8072 0x93e29c824e8657)))))))) (q (q (q (q (q (q (q (w 0x94a29cc2f5186d 0xbd4708425384a2 0x237e07c88de957b 0x30aa10bc1bf042d) (w 0x67c1994adf8ab6 0xdc461283148667 0x105c2aa8ae987be 0x2b2c2a9846d0b32)) (q (w 0x10dc5374b478ba2 0x1dc5f54b7d8b3a 0x1a6c0e68c149793 0x2fae0508c651646) (w 0xc7c1db88a11012 0x49c454880310da 0x208458b4bfd808a 0x6ec3d8883507d2))) (q (q (w 0xf3c4548803106a 0x16141db8b7c962f 0x34f25bec1010b86 0x1e7a600c4850a46) (w 0x6ec3528633161e 0xca443283b707aa 0x170c2c287f11046 0x20aa603cbfd162e)) (q (w 0x161441683291ade 0x2df65be8c0b8b86 0x18cc46a88fb0f51 0x226405086a50d36) (w 0xa6c5d5888f076e 0x1a340504c158ec6 0x42c3d3468d876e 0xedc5ad82c10d5e)))) (q (q (q (w 0x1a3418f85c30ac2 0x35925adcc150376 0x2df45ad4c158596 0x2f2a5adcb171816) (w 0x80c2468487073e 0x31944928d4518da 0x24961db80a109ca 0x1fe25becc910f29)) (q (w 0xa6c5d587f7124a 0x1fac18f8a650e9e 0x301c5ad87fd0ff6 0x16445fe84bf162e) (w 0xde41954925808a 0x1b245f68a7d0992 0x1c7c39186110be2 0x1cfa195c48f0e4a))) (q (q (w 0x132455e8399011a 0x1b245f68a7d1a2e 0x1c8c19586110be2 0x157c56f87250e3e) (w 0x81c10682a5079a 0xfa41808add0066 0x2dfc02b8053091e 0x3ac50f85210582)) (q (w 0x25941e7812b001a 0x94414781c7000a 0x7c42b282971632 0x3bc07a85210582) (w 0x81e247890911e6 0x1d6460989cf0ef9 0x11d45ae4207840e 0x7940068d6c854b))))) (q (q (q (q (w 0x292c1368add01d6 0x3ae1288565052e 0x3572195cd550f3d 0xa5c103832b1226) (w 0x1162103c925008a 0x2a943cf432b8842 0x81e49282071046 0x370c26989cf0fed)) (q (w 0x2a943ca44218fd6 0xc3c3a784210e7f 0x2494022825b040e 0x28445a8898840f) (w 0x1824303892b11aa 0xc3e1db848f0272 0x20a4210c2971ab9 0xfa41e7841f061e))) (q (q (w 0xa94075430f8256 0x173c09583cf052e 0xa9650b8b2281d7 0xc3c075882d063e) (w 0x14e2075c077076e 0x2e0c63d83d71136 0x24ac46c88d50142 0x2b6430486070932)) (q (w 0x3ac16681011792 0x1a32075c3b700ee 0xc3e1db8c65039a 0x2faa29cc3b71535) (w 0x2f418f85390612 0xfa46ae841f1826 0x3752484c3cf076e 0x285c416848f061e)))) (q (q (q (w 0xedc48488291056 0x2426075825b1336 0xc24187831f1645 0x134c1db876109ee) (w 0x13de48484bd01d6 0xedc415830f0549 0xa9627b882d063e 0xc3e3af86a30ec5)) (q (w 0x38844b986a31119 0x173c12d83b701ae 0x1a3429c44f78536 0x13dc05e81bb063e) (w 0x2f607582a5061e 0x1d8c3b081bb0d19 0xa6c13b8dee8a73 0xa9405e85d10a72))) (q (q (w 0x2843fc40bd81d6 0x123c45a86a91256 0x134c4ea40eb876e 0x1fac3fd80eb0fee) (w 0x81c05e873f017a 0x38da05ec045124a 0x3ae2ce85a10b12 0xa4a103c0730271)) (q (w 0x1a6a149c5530ab6 0x13f2152c6a51b12 0x1bb428d453987f6 0x24e45af8dd68d1b) (w 0xb8e14a82e304d6 0x185239fc9970c0d 0x1984331890712ce 0xb8e12882e28c2b)))))) (q (q (q (q (q (w 0x367c484ccb114cd 0x2cc05b84bf0cb6 0xc2bb812c8cb7 0x20ac4168a5d09ca) (w 0x229441a882f0fd6 0x2cc05b84bf1962 0x10dc1e88c2c8007 0x123c6e5891f0dae)) (q (w 0xedc41a882f1056 0x24243c7412d8146 0x2cc05b84bf0eee 0x2af424c83ee9213) (w 0x194432b8dd113a6 0x1abe0dd86af0502 0x40462a854d14d1 0x1b4e03886d2924b))) (q (q (w 0x25ce44b8df11051 0x22a44cbc1bb1bb1 0x299c401886d1142 0x196c1bb8003025a) (w 0xedc2e781e10ce2 0x1d4a001c25b1212 0x1d643a7876b061e 0xf3c20f84210006)) (q (w 0x107c210897307d2 0x2f41e783e9008a 0x28c4b280448007 0x4b60018299017a) (w 0x22846b78df71b8d 0xedc2e788a91012 0xc3e401886d0536 0x285c6b78df714fd)))) (q (q (q (w 0xedc411882d1056 0x218c1888df68843 0xedc0b084f7155a 0xa6c2e7825b0256) (w 0x2ac43144f7821a 0x226232dc8670efa 0x1a8c45187870156 0xe421084f70cb6)) (q (w 0x2ae14d85cf0256 0x1fe408683091be9 0x1ff43f887fb0fd6 0x4ac01c80930156) (w 0x1082049c48f04b6 0x299c3f540ab94ce 0xa6c2e780930156 0x1140968973061e))) (q (q (w 0x20b2001c0bd0006 0x20ac41183291ade 0xf3c1f4841f12ae 0x36c2049c5c30b0a) (w 0x170c2b089ad0a5a 0x4b624284910157 0x6b4187c0070799 0x327412182710abe)) (q (w 0x7846e082c1025a 0x16141e783e90ce2 0xf3662785c30ac2 0x42c3d38d6f0eb1) (w 0xf3421b85c10202 0xc0413a85850b3a 0x35bc3b144f78b86 0xca619487610eb2))))) (q (q (q (q (w 0x1df43c289970f0d 0x13dc19480b30202 0x161405183b70126 0xc02280bd0b86) (w 0x6b400c8cb08127 0x28c0b08aff079a 0x313c095803904b6 0xe02194c29b0602)) (q (w 0x1df43c38cb10042 0xe0601c87890f0a 0x1e7c3d384491add 0x96c08583810b82) (w 0x6b4217830e8703 0x3274121826f0abe 0x16ec24282c10702 0xca41fc852f0fbe))) (q (q (w 0xfa462784210602 0x15840958585079e 0x170c0518da705c6 0x2f4049829b16be) (w 0x2df2049c003008a 0x49c3f5859d086e 0x170c0228585076e 0x14fa049c0930006)) (q (w 0x1ec0a642e3876e 0x6ec60a87a4861f 0xedc430888f063e 0x24c09388290fee) (w 0x294a001c003008a 0x11405e80938146 0x1624106866e8653 0x264433885a11456)))) (q (q (q (w 0x2b12106c5d108ea 0xc022820d0652 0x2e6a194c0bd0146 0xe0614d841d128e) (w 0x1dca1e6ca330eb1 0x1e1a210c74f0166 0x4043c487850d5e 0xedc05b80b30152)) (q (w 0x42c4868d0e885f 0x1d8c0dd8ddf0946 0x37741668421085e 0xedc10683810652) (w 0x11400180bd0146 0x2d9c60083ee8653 0x195432b86e113a6 0x10bc5878dde885f))) (q (q (w 0x4043c287870376 0x377a217c3b70166 0x1d8c0dd831f182a 0x49c56283cd085e) (w 0x28c1db83810842 0x11419485851322 0x1dda001c003017a 0x2fc3c34045817e)) (q (w 0x18740b18172817b 0x3ec59341638cae 0x18cc3708be28653 0x2afa1c0c6b10d5a) (w 0x10be16685270cee 0x1c6227bc0b90265 0x67c65e453f8182 0x196e15681fe8b13))))))) (q (q (q (q (q (q (w 0x1a143668707109e 0x184411b89671192 0x4e461386090c1a 0x2a0a337c077033e) (w 0x38aa33bc077033e 0x4ca357c9671192 0x1854177470791ea 0x3d432582648c2b)) (q (w 0xb446d0464b8492 0x123c32586150bc6 0x1c1a30ac06b00ca 0x4ca383c3bf01ea) (w 0x259c678484f9196 0x23d60cf8c269197 0x36aa484c23712a1 0x258a486c46508ee))) (q (q (w 0x28024a3c0d1078e 0x22e409949738d5e 0x1dc423d86b49173 0x265e0098009001e) (w 0x26b62f182ad1899 0x21624e7c7e50e8d 0x37124eac46108e2 0x1dfa500c46508ee)) (q (w 0x18f2515c46d08ea 0xc52519c2af0572 0x7c277436986d2 0x29f6068870094cb) (w 0x7624e7c2b5139d 0xbfc1f24a8384c6 0x440058713002a 0xe0c618471386ae)))) (q (q (q (w 0x1fbe1f989350fde 0x2a6e03383211199 0x2a6a556c35b0675 0x8944634ad981fe) (w 0x8963f7893507de 0x333464486531325 0x8923f7c48f059a 0x89652f88d5120e)) (q (w 0x1f9249ac5850fc9 0x2a0a3f2c5850b8a 0x11dc6cd4a5f8c5a 0xef41f74a8388ca) (w 0x175c2ff80c487df 0xbec67740c58072 0x2c00a835705fe 0x240c38183af0022))) (q (q (w 0x174c20c846d09c6 0x2b7e31f8c428bff 0x216258bc31519dd 0xad40c58a2b1206) (w 0x252405d83328317 0x19544b38a610dc2 0x195a05dc2450ca2 0x2c8e0858d5f1906)) (q (w 0x1c6a456c39f1159 0x27ae122810b13d6 0x23ee46c88d511f5 0x89c29582b907ed) (w 0x2d9c0b9817702ae 0x195432b86e10c3a 0xb2c08581bb161e 0x5ce1e2855e82af))))) (q (q (q (q (w 0x65e0ca819706ae 0x443ef82ff0551 0x65c25c80150016 0x27aa113cdc10b0a) (w 0xaa63ca87f1063e 0x218c43381570ef9 0x1b844e98bf30f3e 0x6ec4e286550cae)) (q (w 0xad43c341578552 0x1dda0abc1570553 0x55e0ab83f7856a 0x20543f489b71009) (w 0x11ec0ab880b0f2e 0x14b469e84850b3a 0x3704160822706ee 0x106c0b287030602))) (q (q (w 0x16142d184bd07d2 0x1bca0abc9010ac2 0xb0417080ab1646 0x5400580111966) (w 0x11945008dc10972 0x64c2ce851f08f6 0x161425e83e9032e 0x2ae0ab89010ac2)) (q (w 0x16146e084650b39 0x93404a8cc8832f 0x7960f28a2c812b 0x89e30388d5080d) (w 0x1662203c52d1a79 0x30744a444b995d2 0x31cc36c862d0bea 0x6ec122819f1c1e)))) (q (q (q (w 0x6c40778d108c3b 0x208a145c28b051a 0x18723efc7991a32 0x346443649b795e2) (w 0x16724f5c7b10ed6 0x2a8c54542938526 0x4046234a01964a 0x20d43b5886d048a)) (q (w 0x22844f88760945b 0x7124f8c82b10c6 0x357c09982b30586 0x1ac403686330c22) (w 0x40412283f3119a 0x28f419e41c5863e 0x9fc2a58538947b 0x153c6b5453994d2))) (q (q (w 0x6ec2f78539090a 0x24dc6764a69863e 0x17bc3b14aa38e9e 0x1d6412d8aa30216) (w 0x158468287490922 0x17bc09387528bdf 0x2e9c3b585611a0a 0x90c0b98daa8bdf)) (q (w 0xb04295827d06ee 0x2cac3198a790dea 0x344435885230442 0x2a6c1f98c3d109e) (w 0x9d425f81010b0a 0x1fe42728301063e 0x1584534877304be 0x17bc0808b6f1202)))))) (q (q (q (q (q (w 0x181c0b1813282e7 0x124416588fb14ee 0x1fc43be81bb0f3e 0x17bc0808b6f02e6) (w 0x181c47d87a882c7 0x4043fd8077026e 0x17bc0b1817390ca 0x49c3ef87ea82c7)) (q (w 0x1bd4093882c8deb 0x14e20b1c5ef02c6 0x2d9a37ac9250a9e 0xebc6d547df87f6) (w 0x249603b8d12909f 0x13ba534c1bb1649 0x2c9254dc1a1061a 0x23544c183f3153a))) (q (q (w 0xef445a4aa3863e 0x23f428e871295d3 0xebc26c47138e06 0x11b46128b1695e3) (w 0x1bd608086f4962f 0xc7c37a4b238376 0xed461746f58376 0x2d6e1de8d42964f)) (q (w 0x344a5bec09f01d1 0x223a5c1ccff0c0e 0x106c0b24be38376 0x25042ac8cee97d7) (w 0x2fce0738c690b3a 0x1364271855902d9 0x11b428e853b162e 0x14ee20b816d98d2)))) (q (q (q (w 0x60401783950119 0x14f44a0803509b2 0x23f44c783a91206 0x2fca01ac46d0e26) (w 0x62401a453d88da 0x1c4e15a8784806b 0xd65d3853d0069 0x36f229ec35705fd)) (q (w 0x4d247ec2cb140a 0x128c5c1498f8146 0x128c6c54a05859a 0x171c4ea859c962f) (w 0xa7a5f9c5850ac2 0x1e1a14fc62d0376 0x2ff615a859d08f6 0x147c23d805907ed))) (q (q (w 0x30062c289390b3a 0x301e1cf839b0689 0x132a014c51d0051 0xbba605c39f089a) (w 0x30ae1648c15846e 0x1d464b4c2d9466 0x30de2898c729863 0x1abc2cc80a30c61)) (q (w 0x23e40f489928c63 0x298a0f4c2dd0216 0x1b0436d48f989ca 0x21e2621c8fb187b) (w 0x305243ccb2b0e0e 0x8d42a14c5585a2 0x2aac3cb4c658732 0x7d611e81f498db))))) (q (q (q (q (w 0x2c9a641c6db0f29 0x34bc22d4b2781de 0x2d960358b64992f 0x132264dc06b0e19) (w 0x327648388d51a06 0xde438f85f11379 0x70c1f949bd981a 0x70e45a831f0a96)) (q (w 0x16b2606c39f0689 0x1a9c34742df85be 0x70c2a383bd0c4a 0x300c4c188d5116a) (w 0x2afc6d041c3920e 0x41451a46258bc6 0x14145f488a2946b 0x18dc1108b74997b))) (q (q (w 0x2dd665e8be9164a 0x32f605a80a70bc9 0x299638681a514c9 0x22d2664c31f1421) (w 0x235455584a30a8e 0xefc0874ccb920e 0x33be5958a32821f 0x30ba678c94f0ed5)) (q (w 0xd7c5e54b919722 0x2d4a1afcbf90672 0x367431c85e3146a 0x1b463042c38586) (w 0x3fc19383f296a7 0x307e1df8c1e98c3 0x140618f8bc70a01 0x2a165958a850bc5)))) (q (q (q (w 0x26da595c2b50ee5 0x1a8c4504d038b0a 0x202a682c9b7111a 0x219443187f1136e) (w 0xfcc604810e9a0f 0x1b7438e8aab116a 0x166431885770d52 0x1bc0874599863e)) (q (w 0x76445a83f31812 0x260c6658d7d05da 0x1b64367862d11aa 0x43e247831f033e) (w 0x18c62e781570fed 0x2232697c5cf02ad 0x173c697888f136e 0x55c4084d3f8b0a))) (q (q (w 0x55e2e786311a7e 0x18c61de8c79130d 0x69418383771acd 0x14742768bf91b56) (w 0x31e627287fd0a26 0x31e42d0847b1655 0x1fbc6be86cf0c62 0x1fe440184e5059a)) (q (w 0xfa43fb87fb152e 0x178c6164631848a 0x1b94037878f0cd2 0x4145348a0119aa) (w 0x22844578559021a 0x6ec3518d050a72 0x9140958039063e 0x1b544dc893a98f3))))))))) (q (q (q (q (q (q (q (q (w 0x19163228649120e 0x25242ac85971781 0x914289864517fa 0x33541544597833e) (w 0x123c2cb859b0ab2 0x165e63c88991152 0x225c0dd8d0114d1 0x18c42cb888f111a)) (q (w 0x20722cbc12b0072 0x20443f487c319a6 0x106c3818597102a 0x38ca2cbc1570b9e) (w 0x6ec12282cd091e 0x1fc4405886d1a0e 0x55c2cb886510c2 0x11ec1fb41578b9e))) (q (q (w 0x2a6c18185130b32 0x123c0878b1118e6 0x13940cf8d2f106a 0x20b440287eb1046) (w 0x4ac0ab882b1052 0x55e2e7841b02ca 0x1d4440586f50fd1 0x33fc4e74597902a)) (q (w 0x10dc09684c50d82 0xd3c70f8c230582 0x24042b085850156 0x18c637a8860825b) (w 0x4b444787f70ebe 0x10bc0e2412d82ae 0x1ff43a78a971006 0x9d425f83e90ff6)))) (q (q (q (w 0x28b44f841c5848a 0x191613a81bb0d46 0x1d8c324c1010fdd 0x7160e286451152) (w 0x223c3fb86f50ebd 0x15dc0f941c5838a 0x21843ac886d1a0e 0x55c09681c510ca)) (q (w 0x4b60ab85970b9e 0xfa40cb8e2f0325 0x260c28041978ac2 0x19c03686c111aa) (w 0x71618f89ab0992 0x308c15a89971801 0x4b400180ab0a5a 0xad449a87828157))) (q (q (w 0x229434640ab8156 0x28c5fc81330566 0x29941ef83e10606 0x17c4574450189ca) (w 0x16ac15a871f192e 0x14042b9828b0582 0x16742ac855b0aee 0x1b0436784c5086e)) (q (w 0xe6c1cf81c30c0e 0x200c2728565038a 0x1fb43a787eb152e 0x16443fd87fd0ff2) (w 0x1d1a0e1c00307d2 0x166423d81c5856a 0x13bc54d85130606 0x67c247810f18e6))))) (q (q (q (q (w 0x14063b0876b09ca 0x2d40de81b70e31 0x19bc50080a70b2f 0x1dc25f882b105e) (w 0xbbc32d8c728b33 0x67c6be86610d9e 0x26ac1cf8a01036e 0x2d6a322c077063e)) (q (w 0x10dc23d8a0d0ef2 0x1a7432282c10526 0xe6c1cf80ef13d6 0x67c18f89ab119a) (w 0x19bc05a80a7056a 0x28040de81b10b22 0x1e9c1f48ca300ee 0x16442808d190b32))) (q (q (w 0x3fc10987188527 0x1e1c112847b01d6 0x1dc15a80a7016a 0x22a43b1866f091e) (w 0x212c45187db1132 0x70e2c881c30526 0x1dc112cb170f49 0x225c3af8293863e)) (q (w 0x2ac0e1888f0fee 0x2ae2e7812d02ae 0x219c05380b50e31 0x3ac4b98213106e) (w 0x1f1c15a877d08f6 0x3ac1098da08387 0x29c3be85e308f6 0x20dc3e388670162)))) (q (q (q (w 0x185432589ac8a03 0x219c0e1806b0a02 0x21b43ac819f106e 0xc9c46641c390c2) (w 0x123c0e180ff00ca 0x1d643e3819710da 0x2194096882310c2 0x2ac0ab88630fe2)) (q (w 0x10f44f040ab8b9e 0x2bc4528345077a 0x1ffc5c38ae4815f 0x29843668be9058e) (w 0x183430889831afa 0x2be05781390c0e 0x3fe3f48d190f2d 0x20543a888111016))) (q (q (w 0x14ea055c1570156 0x2ae055812d8ba6 0x1d3a0abcb170f2d 0x14403e4197974e) (w 0x8a40c181250122 0x3ac3938b19045e 0x132421b83990746 0xa2c55186c1098a)) (q (w 0x266c3a982510aca 0x1d342f7848f19a6 0x65c5d3875f0ec2 0x2dbc18f825b07d2) (w 0x58c40140518156 0x2460808d7280fb 0x2a8c360885b16b9 0x1fac14b82510aca)))))) (q (q (q (q (q (w 0x1fe403e848f0122 0x27aa03ec31f0fee 0x1dda048c12b02c6 0x2c8c25f882f015e) (w 0x26ac1cf839b119a 0x1f5403b831f091e 0x168c24788cd01de 0x2ac5b7831f0122)) (q (w 0x89444b409180ee 0x1dc0488829024e 0x14403e831f1646 0xf6c07540918156) (w 0x3bc057cb1912ca 0x49c450848f119a 0x20ac14b89570aca 0x2c8c048888d0fae))) (q (q (w 0x2ac028807d00ee 0x1d8a028c5cf063e 0x1ada03ecba702e6 0x1ffc62a8b870736) (w 0x241c53086670d9a 0x18343078611073e 0x345409c85290c0e 0xa5c09388a9091e)) (q (w 0x228c425807d105a 0x2dbc3c3888f1132 0x1fec5d3876300ee 0x1462e780510156) (w 0x2eca03ec5a302c5 0x123c08081f31912 0x345c16389508123 0x264c3ff8c55170e)))) (q (q (q (w 0x241c53086670d9a 0x1834307861111aa 0x233409b83250c0e 0x21e45194125891e) (w 0x1b34334861118aa 0x2f541be89e882c7 0x58c5c384c91a2e 0x3bc092806500e2)) (q (w 0xa5c4ab8565015e 0x21b424780911046 0x20dc3e3886700fa 0x1df43f8886309ca) (w 0x21845d3875916de 0x173c02888650156 0x2dbc20b803480a3 0x174c028846d0156))) (q (q (w 0x2a6c062403580a2 0x15142fa88c91292 0x1b0c08481030a92 0x2fd43e689cb0d9a) (w 0x1f65de885a80a3 0x2ae40182cd0fd5 0x1df2057cdbb02a9 0x128c0f44109856a)) (q (w 0x58e0be84de824b 0x2c00880150ce9 0xf8465584b5080a 0x17643d983c3081a) (w 0x28c05c80b110ee 0x2f742a7897482e7 0x2d5a0cbc19f0612 0xadc45541c38b92))))) (q (q (q (q (w 0x7ce0cb889a83d3 0x21dc05c88670ffa 0x70e45785070386 0x896442856b0c2d) (w 0x10dc2238c231155 0x28c638889a8453 0x2f0c388869f04da 0x64a114c22904a2)) (q (w 0x8a4455424f849e 0x10344338877049e 0x22440e18817044a 0x221441787dd1a6e) (w 0x5432f41c3915e 0x7ca112c0110016 0x8a643380b90a0e 0xa1436c81730b11))) (q (q (w 0x67c60c8bdf0486 0x1ff42b5889b0602 0xf0c0f48297102e 0x1ff440b822910ee) (w 0x20bc44288af052e 0x205a0b9c7650386 0xa6441741c3856e 0x8a620a875483d3)) (q (w 0x5cc0f485c9171d 0x1eaa0b9c885115e 0xb4c3d541e9892e 0x3482142c9070b52) (w 0xe32163c4150532 0x105414c811d0ad6 0x141c59688a286fb 0xdf416081b10a0a)))) (q (q (q (w 0x228c63584fa871b 0xe3424284010632 0x47428385050a12 0xdf416081b1082a) (w 0xa3c12881c286fb 0xa6416388ab06fa 0xb1e417811d0ad6 0x258a1bec1f3102d)) (q (w 0x21dc3c483c30816 0xe3605180b90162 0x141c4ab837d0ff9 0x135443b80b30ba6) (w 0x1d944178d8f08da 0x12f44428173058e 0x104426c437d90ce 0xea42e9888506fa))) (q (q (w 0xdf42088af486fb 0x30d21bec8850ba6 0xa1438544d58612 0x175426c84370b2a) (w 0x141428485030752 0x5cc1be84111156 0x292c0e14285910a 0xa5c0e1437d9156)) (q (w 0x197c090805b1312 0x22ac208837d1a9e 0x8921bec82f110a 0x89227dc46108e2) (w 0x32342ac822586da 0xf24112436d8806 0x1dc51e42258ab2 0x8941ff831910ce))))))) (q (q (q (q (q (q (w 0x1ff41cc836d01de 0x13ec20885d109b2 0x20bc2b5828506fa 0x22140b982c70eca) (w 0x1c74357889a844b 0x205c169838d0b5a 0x14141b982970ffa 0x70a142c4fb0ba2)) (q (w 0x175414288ab12ae 0x12bc3d584110eca 0x5cc1638225090a 0x1ff20e1c82f110a) (w 0x8963b28891008e 0x121461284371895 0x10141ff865f01de 0xf0c2068acf0f6e))) (q (q (w 0x2e40f942858ad6 0x1ff403b828510ee 0x300a0f9c8170a0e 0x228c2838505196e) (w 0x219c0f9831903d2 0x243c4c28bde83d3 0x7a20f9c505033e 0x1d940e18891044a)) (q (w 0x20bc4428173058e 0x70e0d9889282e7 0x1a3c6b084430189 0x2252062c03913fe) (w 0x152c1f642258baa 0x37f2142cb6d06f6 0x338a163c2db037e 0x118426c858708c2)))) (q (q (q (w 0x3c407b85e485b7 0xc407436d868a 0xc245fc437d901a 0xfb64288948871b) (w 0x16841eb85131399 0x1e42221c92b1192 0xc42c44fb8ad6 0x44198450198a2)) (q (w 0x12bc64f4503870e 0xb6e25582da8a0f 0x48a294c55316c5 0x1dc6244587800a) (w 0x4e400f83d88b13 0x24ac3668611016e 0x47c17d401f8d86 0x6c09945998242))) (q (q (w 0x331c587401b826e 0xfe01f80431526 0x6c09b81cf018e 0x23f430386c1012a) (w 0x10e080849111f6 0x17be15d82b10c71 0xd1230ac55d1955 0x39463346458876)) (q (w 0x155c2ae83fe8cdf 0xbf417f83fe8ceb 0x1a765c583fe8d1b 0xc412469f8822) (w 0x1d2c1364711904e 0xa6409387d50232 0x250c653471984a2 0x124455186c103ba))))) (q (q (q (q (w 0x94412d82990aca 0x334438479190e6 0x21d438c887b0f22 0x16c2d987d48e33) (w 0xa3c2908b8f0e96 0x159414c8251023a 0x4ac4378d2d12ca 0xba44eb405b8532)) (q (w 0x123c550885d089e 0xa3c0d888751342 0x250c06b874b1bc6 0xa642b289571a16) (w 0x334438825104b6 0x1c6402d474b80b6 0x1e843a5812b1222 0xe7c67d89e080b7))) (q (q (w 0x1f344c388c70736 0x274c39182d31662 0x59238cc49107e6 0x2d640ea474b8b92) (w 0x2a6c3148103066e 0x14415982ad1622 0x21f40878ccb0e32 0x21dc41d82b5049e)) (q (w 0x13940cf82750f96 0x34b443a831f10e6 0x357409589110fe6 0x203414c84d310e2) (w 0xadc3d0887b00b6 0x592028c05b101a 0x21f202dc41d0baa 0x10945ba410f9756)))) (q (q (q (w 0x23544c18635185e 0x1824303837b1192 0x13944668137147a 0x1fcc03b8337863e) (w 0x1d6c41d8bf310f6 0x172c2d1887300a2 0x21d4028875b15ae 0x1dc46787a086f7)) (q (w 0x21c443a831f0fe6 0xdee028875b06f6 0xc7c03b8b170f41 0x1d6c1bd887d0fe6) (w 0x1fa21bdc87500a2 0x2034509880b110e 0x65c2a580a0884b 0x12dc25a8d9a89a7))) (q (q (w 0x1e4615b87008e33 0x10543aa82a10fc6 0x1f1e009800f0012 0x16142e189b70fad) (w 0x1bcc14d87010d22 0x3c00487c70532 0x1e423e5c7db0026 0x4c00780090536)) (q (w 0x1e463e387cb0fc6 0x4c37982991329 0x1bcc08e800f0012 0x1f1e00780090026) (w 0x1ee4150c29b0541 0xa6c12b47cb856e 0x1dc23e6c4150ac6 0x1ad405d855919aa)))))) (q (q (q (q (q (w 0x1a4c12e89c5136e 0x1c0434885cf0df2 0xb343e587e30f9a 0x10543c887e70f8e) (w 0x1a4600780090026 0x27143b8c3fb14d1 0x1f1e15b87e28f23 0x2400787010006)) (q (w 0xd43e347cb8026 0x1a443e787cb0d6a 0x2400782a10e02 0x129a150c74d0026) (w 0x2b3420244a78d7a 0xf0c2b5811d142a 0xc7419c4691881e 0xc523a6cb6d0d7b))) (q (q (w 0x30408847c79956 0x2482088c245015a 0x17cc13847cb890a 0x2e426945f38f72) (w 0x134c4b6865889a7 0x12c45834659833e 0xadc15e85f28f9b 0x6460c8800f032a)) (q (w 0x656255845f09b9 0xffa2f9c46f0cdd 0x3672337c5630822 0x3e43c947d78576) (w 0x2a405b85e28fb7 0x1f9e20683e28fbb 0x19ba3f7c40b07bd 0x105c17548518962)))) (q (q (q (w 0x2f2452b80a090f3 0x10740b24893876e 0x24862578cc0919f 0x4e249ac4ab1981) (w 0x37e23a0c1370e82 0x1b2a2a2c5470a8a 0x1b2a08cc1150232 0xbda4b6c07b00f2)) (q (w 0xcfc19d88450646 0x7345b949738612 0x15e437b8621034e 0x40f1863f0bda) (w 0x13e425440018546 0x1bd441a42a389ca 0x12a62b2894d1a82 0x1bde6558be707c5))) (q (q (w 0x111c459497584e6 0xf4a4c9c0031313 0x181649588c90c0a 0x324c4cac55d12e9) (w 0x347a4d0c41b0536 0x26823e3c41b0f8e 0x253e40e887d129e 0x3bc09882270f61)) (q (w 0xba43038130844f 0x222c3d88ca301f6 0x28c113828f0362 0x20d4128829704da) (w 0x225c18f84a91646 0x1dc206888b082e 0x762098c80310da 0x112c26542278c5e))))) (q (q (q (q (w 0x4c445442e9873e 0x1bd443641318ed6 0x265413644a99152 0x11c4f588a88c5f) (w 0x20744a788030ed6 0x26862728ab6932b 0x350441a86f51231 0x2d5c56589571116)) (q (w 0x26860dd89a0935b 0x26b640185d51359 0x1bdc1e184a91115 0x26b414b8269106a) (w 0x1bd46a042699006 0x9a444b49ad929a 0x253c3b58131132a 0x22ca098c87d103a))) (q (q (w 0x1e3c23d8269856e 0xdc0d7494f856a 0xf140af499584b6 0xec4a783e502de) (w 0x6ac0d781e7000e 0x96c15a878f0066 0xc7c29c4033932a 0xe6c547415f8376)) (q (w 0x1cfc09b416f891a 0x1f9a0d5c0670382 0xdc3f341e78786 0x2f7201bc3c30076) (w 0xcc09843e589ca 0xe4c200403390fa 0x119c0054131871e 0x11ac704439388f2)))) (q (q (q (w 0x1f9e1e383e28a73 0x31a21f2c19f07c9 0x25066758a3b1282 0x321a4a7c4ab1919) (w 0x43c43849958752 0x1d541758894821f 0x225c5a388b28eab 0x43e087841b0eaa)) (q (w 0xe043708ae707e9 0x128c40081bb0506 0x592141c31f0216 0x22221fac4bd044a) (w 0x227c45388010f22 0x12f41128b5710d6 0xf3c08782cd168e 0xfd4419410f897a))) (q (q (w 0x43e5a3841d021e 0x43c40d8225174d 0x9b2087cb47097a 0x1a7c2df43f58aba) (w 0x156466e8b1f050e 0x12c420885cb0aca 0x27ec5a644a39a6e 0x10dc23980770d3f)) (q (w 0x203426c880b1426 0x17644a78d9b075e 0x16f42dc82870262 0x34dc14c899b0946) (w 0x10442e5856504ea 0x3052251c7e90962 0xaec4628639058a 0x1b3433486110562)))))))) (q (q (q (q (q (q (q (w 0x201c24281cf0f2e 0x31346194755902e 0xe7c1cd864112a2 0xac415d84cb09d2) (w 0x183c30886670d9a 0xaec28c49b9888e 0x1a3c3c5857b0b2a 0x1ba4223839f0736)) (q (w 0xbba2bdc8e31256 0x1b3433482bb058a 0xac4626857b0996 0x13a4603457b888e) (w 0x17942bd86c30996 0x2fb45da80f70bc6 0x111c4dc88c516d2 0xb8e07d82e28af7))) (q (q (w 0x1ba61a3834f0901 0x10a41c4836b1b35 0x16262c484c89373 0x10dc227894307c1) (w 0x35bc40a49cd879e 0xeac6cd49d79026 0x194c68743ab8762 0x2e3c087837c8ca7)) (q (w 0xe1c20049e99036 0x12bc48184d9027e 0x27c66358b6693d7 0x21c506c05b1009) (w 0x20543e1880b00ea 0x8ec516c7e91026 0x138c0bf8a658e5e 0x172c20e83af0fd2)))) (q (q (q (w 0x202a547c81d101e 0x204c54bc8151ade 0x20343f4880f1547 0x366c547843708d6) (w 0x207425684b10966 0x2a5e54b87e8951f 0x1dc44054ab7901a 0x206a3b8c1bb1a1e)) (q (w 0x2adc236846f107a 0x20f255bc4371026 0x37ec6cd881b08e6 0x10a455b880f095e) (w 0x2b360bf8ac6956f 0xb74559893d1969 0x1e5c3f48a8f090a 0x2adc2ea8acd0e5e))) (q (q (w 0x366a506ca0d083a 0xb6c547c4af12d2 0x283440d85d106fa 0x203a567c41d156e) (w 0x17fc0a18643145a 0x2b34397823b159e 0x27a449b8ab7083a 0x17fe506881b0ba2)) (q (w 0x20724f4c1170e01 0x5945d588050ee2 0x107440a8b8f101e 0x1dc63cb87e91026) (w 0x10742ff818d14c9 0x23645074a0d8fd2 0x75c18c86290802 0x202c0dd8075010e))))) (q (q (q (q (w 0xb2c506880f102a 0x1cbc3b8899b0476 0x4ac0c687e90f2e 0x17fe2ff8813083a) (w 0x17fa3b8c11b13d1 0x18cc58749e98baa 0x31bc1df8ce0941b 0x12dc6cd4a0f849a)) (q (w 0x167429984651a7a 0x170c2c287e11272 0x33fc61e49399036 0x203c01a881a945b) (w 0x128c14e49399272 0x10442ff8b9b0947 0x24e41be85c30ac2 0x101c6cd45ff9036))) (q (q (w 0x101e23e84690e32 0x27e23f0c7e10e31 0x18cc495827b0a9e 0x6ec5b386e50dba) (w 0x1f8469e88150a46 0xb04409880d100a 0x16142ce84370fd2 0x206c1be880b0b86)) (q (w 0x266c1144a659272 0x299413a8b510ea2 0x101c4058a130eea 0x20342e185850b3a) (w 0x204440d893906fa 0x316a114c7e90bfe 0x24e41be82290fc2 0x1dc3f442299036)))) (q (q (q (w 0x204c1848b4d080f 0x2ea44f845ff8892 0x2d9c37286330376 0xfa401a837c8fc3) (w 0x291c10349399036 0x1dc50149f18746 0x27ec2ff880a9407 0x3a22ffc7750256)) (q (w 0xcc41198a47800a 0x158c2028ca10f8a 0xc2532c3c3081a 0xf7c5be802b0306) (w 0xc0c1c8872f03ce 0x27dc19d83310746 0x12f418c805d1aa6 0x183434283c300ee))) (q (q (w 0x1c0c53280ef176a 0x2034206880b0256 0x24e440787e90bfe 0x216c612402b9036) (w 0x24e440783c3081a 0xc45be8c3e8063 0x1b3401583ff090a 0x29940778bb50c22)) (q (w 0x203420683c30e06 0x202c40d812b0bfe 0x1fa449c880f0ac6 0x2014410807c8057) (w 0x1dc408e8797184a 0x282c1e1841501de 0x24e4407802b0ea2 0xc52018c229103a)))))) (q (q (q (q (q (w 0x8a425e84bb0696 0x328454183df184a 0x10541e180310bb2 0x158c40d802b0ea2) (w 0x27e2018c939101e 0x266c40982cd118e 0x1b04495890704ae 0x8a440e84c50d86)) (q (w 0x206c0158751082a 0x202c49c880f0ac6 0x1dd4018880d0892 0x8a4505881c8057) (w 0x1b7c4e1402b8056 0x21a45e540318c66 0x1ffc4d9838d11f2 0x24ac46489830d8e))) (q (q (w 0x1a0433f86850c5a 0x28202ec4e50d12 0x182449588c9195a 0xd143758d5b0272) (w 0x24b44d9407d8c82 0xe7c191807d1712 0x1742128a110736 0x1d44509807700fb)) (q (w 0x201c2068415101a 0x207449c880f102e 0x202c3f488150452 0x284c03e44259026) (w 0x204c40b8807079e 0x183203ec7e900ee 0x166409c8529057e 0x309425c80a30606)))) (q (q (q (w 0xf0c23d864307be 0x1dc14e807d101a 0x8a440e87b90256 0x2054405802b0fd2) (w 0x158c21282570b9e 0x1f640d8939101e 0x2544275808b0d9d 0xe7c5e6832305ee)) (q (w 0x7e419f833b0342 0x13944d1805d18c6 0x804000405d8376 0x232434586e11932) (w 0x9344cf86510caa 0x29744bb400189ca 0xed400085e50186 0x201c18c8335117a))) (q (q (w 0xd7a000c2cd102e 0x1b8c46486870402 0x1a400084fd0dba 0x201c5bf805d00de) (w 0x149c0dd84e5102e 0x284c16687e10a4a 0x1d444cd8cd7101a 0x2074015816100fa)) (q (w 0x204c40587e90452 0x158c2128257102a 0x640d8939101e 0xae2728cb909f9) (w 0x1761d483af1b35 0x1a7a03ec23b03ad 0x1362045c43708ea 0xb6c02e808b151e))))) (q (q (q (q (w 0xf3c509837d0822 0x202c03b881b0ba2 0x440889e90ea2 0xd44a0880e8117) (w 0x20442e8808b101a 0x63f4881b0002 0x24843378d5309c1 0x22e2088563095e)) (q (w 0x7e60d080b7184d 0xeaa114c17d09c5 0xafe26e84e30956 0x118c28384731b35) (w 0x19ba15fc17d057e 0xf2449a84d91aa6 0x34d21afc56308c6 0xaec15880b701ee))) (q (q (w 0x2034103813716d2 0xd7c02e84d908de 0x22fc2d484850a4e 0x198433289070bbe) (w 0x201c2bc82d305de 0x1cbc0398001102e 0x1e5c4f48751057e 0x27a42514073902a)) (q (w 0x1cc11d87e886bf 0xd7c40e82bf0e5e 0x2142039c001107a 0xafe2ac8cdd1716) (w 0xcea1afc4b10822 0x111c3df43ab8646 0x1c5c6a6870a884b 0x12e612581c28947)))) (q (q (q (w 0x29c407e81b90e7d 0xc438f45298a9e 0x1e2a018c5a90e4a 0xc0c0f345999256) (w 0x22e426545df8146 0x1a7e38c89048bff 0x1c5e5bd8cbf0661 0x1cfe036806713fd)) (q (w 0x234a042c56b0109 0x118c41e47bf91de 0x204402e88110002 0xe2c1c387be80bb) (w 0x158429a85b88717 0x20f662187968f7f 0x10ae21589b90f7d 0x125c16981b5098d))) (q (q (w 0xe644e58796836b 0x10ac40e857900ba 0x10dc41e442b8002 0x11fc3a88beb100a) (w 0xdac02e84bd0856 0xffa263c0010b22 0x203c2b187bf8786 0x26e43a8841b098e)) (q (w 0x164402e84bd08fe 0x10ac6cd83870002 0x10343df44c786d6 0x1d0444347bf8ac6) (w 0x202c3f480770c76 0x12040b083cf100e 0x1b1434186cd0c22 0xe1c3df880f0996))))))) (q (q (q (w 0x12f4215847f1b36 0x10dc4dc859106d6 0x402e84c70732 0xe1c3df847e8857) (w 0xbba1c3c36b069e 0x153c50c44c797f6 0xb3465d827d15ca 0x6d451147418af2)) (q (w 0x402e842b0f2e 0x1c3a02ec399086e 0x1e5a0dac34f0956 0xd1c67c442b918a) (w 0x12dc2b38bda907b 0x374460d485b8a5a 0x21a64648c99071a 0x1302443c30514b1))) (w 0x260c4930736 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12080611380),(1,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,153933305790469),(14,12101392913613734584325),(15,1589821251701121029),(19,130868728892618215167950853),(20,5132036476173130536090726915252366),(21,255046176163273530137538510873),(24,38387896273771049448300582),(25,139649050722388),(26,16980287575),(27,118211795525765),(28,548888),(31,28412966742127634680979463),(33,2535541387120651961329219939827737),(34,6715317451105015078933),(35,815204864639705113),(39,84929621543246900267909127),(40,116560514719828),(44,77380661434355418943291554),(45,15100993689),(46,121510062096436),(47,9076770979996205637767),(57,633893310161429839118745542708),(62,1333088032240312328),(65,8117490718327281189009),(66,8191327264458147291289),(67,31133566412661804285370376),(69,9445746393867043332256),(71,828761849185149081),(72,4685936918815998140441),(73,12282404885),(74,3468235600881009205267),(78,462799306878925532512718438117670727499780),(80,12544240880419607224340),(85,139650191056936),(87,534845713204356845767235960848),(93,93997782959210404992327709),(94,702617622667501589),(97,15717068780756244143063044),(98,20771337599837721755763337266649415684),(99,207993875794555023565875363844),(102,123707340529817),(117,1153060607593136290),(118,954862087519248519),(127,54405462348834494539530265),(132,10469572661),(135,1013427026496004220),(136,421964425907086625676175469955228434079750),(137,212945636025492529259076435972),(140,7896030706402270937174),(146,69824827285535),(147,140204712583349),(150,16980386005),(152,1076479072627450006),(171,54406347747504689065959432),(175,31133049917338539434254358),(177,77379554490089513994657937),(178,140751985369241),(180,62870636581021727692275848),(181,8154415732221512163463),(182,1153060607929024725),(183,3579060206902843064342),(185,7181353014),(194,65288783476248604302254213),(195,15089819494550180372486),(196,140754468700333),(197,5192923324204827137582702210482229),(198,9445746397715736240273),(199,104465887043719),(200,14295523453),(201,17114833132),(202,77379554476576516559511712),(203,30528992889953937791459348),(211,10773132750418941878276),(212,450390201857155080),(213,31132533327436931817193479),(214,11544076420),(215,12080947332),(218,123709756727509),(225,2150098843603716459575852614696964),(226,85772107948056),(227,11678310534),(228,1860056473481756734),(231,1585335794821480533),(238,1585335794821480477),(239,247718872306884616),(240,16980222109),(241,37480611379034499618013212),(242,12819284141),(243,118211795779732),(244,64986515123335054932844569),(245,4685923384924083265544),(247,33249260523574189116170278),(248,279245718563225617),(249,3948067158065498464297),(250,837766849014022289),(251,1589840494832894014),(252,30528513107957241065046021),(255,4575283464424686755886),(256,195719848542253),(259,1261048029516038161),(260,1139548160517742812),(261,1144052860663316666),(262,1139534412930850964),(267,13209264929289064030255),(274,141304156618848),(275,1771072098453726347272),(276,77379554481080115716661393),(278,9076874545743393079471),(280,9076770979996407218326),(281,8043753310768959438996),(288,4990007617582793573196550827589780),(291,31133566480219647456485417),(295,140204712583330),(297,9445881522747390468275),(299,139104731463864),(302,38387195256953955764576297),(303,53332690001960),(304,1950106470091792404),(308,139654889193525),(315,1153060609405157557),(316,2150098843603716468584700197396484),(321,5111481694370700262610524202000415),(322,108211478892374324280942662),(324,855785096552431766),(325,40877614983828106289944744062851145801),(328,240188175608655739887695306760),(329,554635524795084800213154865177),(335,1072164276793168497290850508841),(336,1335320),(337,1612464595372122159),(338,12581143367518601535526),(340,10469818421),(351,77078282342441632982040791),(353,3456759802611396243639982158753626492445540356),(354,1783483730783207455),(355,38387896273771052065546287),(362,38387195256937462955900969),(363,1720444882952609823),(364,1130504673687797908),(365,9445872500154771898583),(367,14093884489946221633567),(368,1148522920622260386),(369,3579082729299831414809),(370,10367534088020646502422),(371,17047216310),(372,1585335794821341257),(373,140202833805496),(376,80273342496835),(379,32039670540121858879045636),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,227),(389,262470492295739760873408970758),(391,65287897906426778783719557),(393,11953868503918762827780),(394,13691822212),(395,14228693124),(404,4686022481711024300057),(405,2515281263158860604190494181310492),(406,15053002578593220976646),(407,65289927250955564112724121),(408,13826056326),(409,7261835529744121302002566739337220),(411,20937876489859058136833828505528745992),(417,1837537924649435182),(418,15053020595190753755202),(420,923326993851793540),(422,932334193106534532),(424,38388006882169101574660118),(425,986377388634980484),(426,4686035996358532849689),(427,119860593524899),(431,1148555909729624279),(432,12987985061900918005828),(436,14027366532),(438,2150158270771006118226982751887364),(439,140754468577477),(441,139103322169528),(445,954863732155646025),(446,1139528367697461300),(448,12654930343813439741990),(451,76170591776987287626850511),(453,77380661294731738014687439),(454,13134568225872584286281),(457,995412629462950021),(469,12101528023251822903303),(480,11363649242107861958661),(486,702645110458351637),(494,9076798001593969074199),(498,31133566403653505653219348),(502,267425577478387965482737369108),(503,1540282755714834454),(506,116010826244244),(507,100066027552821),(508,9445872513896452309154),(509,2941239),(512,999917878962077846),(515,810688068590968841),(528,702645110458089493),(530,4612122919274128515092),(531,126035128804232467466305562),(533,983009022641175671103272853529),(534,9445746396066468855963),(535,4685936917164583174191),(536,122408425186410819356295234),(537,990910679572709523),(538,9408852908469007302810),(545,1032519373351505834279147438100),(556,2515281263158786803703400460992540),(589,1540281106178498585),(590,519972560685230346670207241320874834755615),(593,14056914436754229215254),(595,2150173131189928875084353894891550),(596,9371513490829948035097),(604,2150098842696874520912291057254404),(607,1491011),(608,12987079838376689000521),(609,29319919527918515213860884),(611,239478553784129880655393658358516410442643468823085060),(614,68010047175511386971357332),(617,102762421292392473237463065),(618,1603340297994674249),(627,138554371571884),(628,1585320401255964703),(632,99137525667156483243540521),(635,1261054628464893974),(636,1612345298024652847),(637,7969961829224420925593),(640,9335034403677772824780),(641,119860794851527),(643,77379554463065167384281233),(645,1261038133911388179),(646,881501563282706316697627066372),(647,309521886043794948981476966473),(648,1396149973305188390),(652,1639370194458083372),(653,1639378441399271468),(656,104465887043734),(660,373829008393183239),(661,1648386740299874350),(664,139654017433774),(668,9445746394417000456352),(669,140754468741333),(670,65894242622850078675615876),(671,262468980437376362948665163782),(672,8117540287063797629060),(674,4538385486423817625673),(680,1927607717301207090),(695,4685936895723636596744),(701,2535563673064374704558032568967193),(702,10920936384940078211079),(704,3210116314929654308904),(705,9408852909568585629841),(707,819738705199775877),(708,29319919473868719998050326),(711,968391031027835033),(715,2150190453584401416457259327856658),(716,15385147562958632165449),(722,9297978721614351212598),(735,1153061708313116862),(736,100062403944471),(739,1148557009711014095),(747,1751936540138848260),(748,122060220833942),(749,1769950938648330244),(750,13208332683068297371689),(751,118211794739221),(752,4686022487209388245047),(753,1823994134176776196),(754,1842008532686258180),(755,5497566633712541106244),(756,1878069772278399068),(757,38388006954235494054682697),(758,1751958533056086060),(759,217711691776046),(760,3449175),(761,1013428127954018461),(762,3547445),(763,262462330902642123870004674578),(764,15237582613717973393446),(765,3350797),(766,13134536697922923634724),(767,3579082725447514112020),(768,1135026966690889852),(769,279253416688271382),(770,126034243351505880654315556),(773,2629913),(775,3514649),(776,3547417),(778,972894631259168916),(779,140204243091640),(780,3350811),(781,3383583),(782,3984960646211910934569),(783,3547423),(785,3252517),(786,51509735027119074550280006382401929220),(787,1531274456680013892),(790,3547433),(791,972894629849899156),(792,67703646360091814625878041),(793,3547447),(794,13134644785966536564809),(795,14499618272979467206722),(796,1783483730447679532),(797,1261055727171215367),(798,1819512527466643500),(799,1842030525603495980),(800,14942340130748496445506),(801,120960709206164),(802,1010196854899879905402200621122),(803,2531609),(804,4685909891718528278553),(805,3209972179398599802899),(806,886396201694690895436865437737),(807,8117288054694178070661),(809,14130777965446639697951),(812,30528513220554930210021401),(813,4575283464424351211566),(814,7859209291242790887558),(815,80273342496875),(820,3547457),(821,609133602681357536392912240786),(822,11437445226701466705942),(823,1013431976379171014),(824,140754468692125),(826,999917878962077875),(827,30528070408622419048865812),(828,1860056471401062422),(829,3318109),(830,21103644603738430964414112925221240876),(833,3449161),(834,3481929),(835,3514697),(837,1878068121400131634),(838,609133602681357510002217107588),(839,14610298737421724516418),(840,968391030155190406),(841,80273342496868),(842,80273342496840),(843,1396146124410314777),(846,74357756449884806372278406),(847,631414709962848949953109344308),(849,38387195238940657974698025),(851,14093884496543895789647),(853,38388006850642805812437047),(855,1032519373351505834276999733268),(857,729663412976517192),(858,954843394345042004),(859,63473212927221098099327446318045315116),(860,47831440367639),(861,1134987379439861884),(862,12101528027100852330564),(863,1143994578694602878),(868,3514721),(869,963850593599782998),(872,1265581320588156950),(873,2287612460463764455441),(874,3481957),(877,1585320401323089951),(879,3449191),(880,3481959),(884,1135030266232430748),(889,819735405523927094),(890,3800421132487614603289),(891,972894631594598548),(892,80273342496870),(893,1860053722890649650),(894,684627416702812184),(895,1008886589873487968),(896,810728206269186100),(897,139102919524565),(898,1771072098453726330897),(899,423386195406520339),(900,16912711733),(902,1261037034399662085),(903,122060220833998),(904,1139528367697477686),(905,10469802037),(906,3579082725450735730696),(907,77078097798436403283681486),(908,9408843898519966613556),(909,1396163716932059167),(916,1013398437112283152),(927,14647043593583743614985),(928,38094646287240815666656592817443839610492536848406),(933,140202229555353),(934,108210962383546307593183300),(938,552175663795285175241848201241),(939,1950141655940522034),(947,1393944955634461165888940487110925186152833028),(951,180324806451241),(952,7932910683750807928884),(957,1531292598890307652),(965,12544348975607361216585),(968,255046176679795871702692831273),(969,80273342496798),(974,7932928714643804045462),(982,12618144960200965808201),(985,1148536116775346326),(987,7969961830873688367239),(989,1878069770868924493),(990,4685896367176019271718),(991,122060220833990),(992,15237433991081509568534),(993,98961885552692),(994,118761685434515),(995,7859258830838087975044),(996,544758907138954726934582444164),(997,9076770979996205047879),(998,9408947486809692741782),(1000,12544348973408069525524),(1002,139650259132566),(1003,1819522976048472119),(1004,118761551470739),(1005,5387052824444715343895),(1006,14942245541958624911366),(1007,11474370266437979136041),(1008,38387453520386983515840553),(1010,140204712829085),(1011,972894630654935187),(1015,8302025743299115630788),(1023,1333121018059104264),(1028,139646433140805),(1036,262472305868950137102397882384),(1039,74357129233564152391909510),(1040,139650191056927),(1048,13134536697925339521029),(1052,1396163716932083743),(1054,139653010940109),(1056,9445746397716005191887),(1058,1878056575655616589),(1060,12214403135),(1062,38386863152510234679238678),(1063,1013429776953229352),(1064,1148541614467727558),(1065,101167352160389),(1067,1153060608667197597),(1068,981901280825409620),(1069,140204712845519),(1076,567611593147398305938999932030456265515074),(1084,140202833780920),(1091,12544222866021097775177),(1097,250090185208498719256916205588),(1102,14647106653327127003140),(1106,15089828501747556081668),(1110,12101519029247312207942),(1112,1585320400853270605),(1114,12618036868861838114889),(1115,12618036870511105556559),(1116,194065480204308),(1117,3579091739243838603272),(1119,1720444885033271358),(1120,14093884498192558907423),(1121,1540282755446382614),(1122,119996218156275477900419097),(1124,3416421),(1125,15385071001762416369684),(1126,3468379737509561810952),(1127,140752589349017),(1128,140204713017564),(1129,9408812373322977894598),(1130,3383639),(1131,215426352508498191853126098952),(1132,3383607),(1133,3800308532600855928854),(1134,2287643992258225815572),(1135,382836208453279769),(1136,14093884498192760234015),(1137,3416445),(1138,4612235516962065334364),(1139,4612235513113774637133),(1140,4990007617582793537179848369389702),(1141,98964569841716),(1142,1261055728110739476),(1143,1153061708313116883),(1144,3800277003554703794198),(1145,3468379745755899019284),(1146,30527332516336523653840904),(1147,1819524075560099884),(1149,1860039978256883743),(1150,3468379729263627280404),(1151,28412966877252667945951263),(1152,1153061709319676109),(1153,9445746396616225054880),(1155,3383679),(1156,2150158270771006118241827769647145),(1157,9297731038477850157111),(1158,1139532216055480360),(1159,1612349146651205702),(1160,119302649348120),(1161,119303454654488),(1162,8117540287063797440665),(1163,31133566520768538924982345),(1164,1153040264211710024),(1165,7674552683927042113669),(1166,140754603188444),(1167,3579091739247999860758),(1169,210562987049040),(1170,10330568534579856269337),(1171,33249260523596731722121289),(1172,8296352310013454361379438493581316),(1173,3416405),(1175,2892097),(1176,38388006895682650443800607),(1177,1873550777609060432),(1178,74357239927539943622721671),(1179,101715093651496),(1181,1720444884831944759),(1182,3137857),(1183,9445746396615687774361),(1185,689132662241525788),(1186,707149264136339486),(1187,1139529467276009619),(1188,11363649242107862130708),(1189,100617461989524),(1190,16576921686),(1191,9076811514592278274198),(1192,262470492037476332793191841836),(1193,140752589611192),(1194,1153040264211382344),(1195,140751985369269),(1196,101167217672339),(1197,117110337872019),(1198,990910129817165977),(1199,9408695262688423854230),(1200,1724930340168548422),(1201,9335025395928627650708),(1202,101167352160404),(1203,3416373),(1204,140754468700365),(1205,140754468577437),(1206,7895895594564756512854),(1207,25692699239112873404039188),(1208,119307279974472),(1209,567645488522143002771381020164270936096772),(1210,7969952822024226644116),(1211,3579082728199984545812),(1212,959367887847833757),(1213,3514709),(1214,9297843613625530097688),(1215,2150150839503218125311801078890500),(1216,140754468700269),(1217,3383655),(1218,2941285),(1219,1720444883154198590),(1220,9372080965826292457557),(1221,77380587521269540660576461),(1222,1531270607113969684),(1223,1261089810957910024),(1224,139104999973021),(1225,9371513496330056687701),(1226,1013431976714764495),(1227,1139532212699037724),(1228,954864831465685016),(1229,101708449873944),(1230,954864831465701400),(1231,1396185707164614694),(1232,32644797613767974040444964),(1233,279249567927812104),(1234,175930383663135),(1235,3579091732649990455304),(1236,58488607987598038720321357927275839532),(1237,3579091732649990471688),(1238,9113259066101432918041),(1239,38387896201690914952200230),(1240,83572547723273),(1241,1531277205727518788),(1242,3579082725450735714312),(1243,633901773896041289189075361833),(1245,12080619560),(1246,871548175553122928988525305935),(1247,1481731012152557588),(1248,175930383720496),(1250,11437445230550093045801),(1251,13134536697924198768681),(1252,4686022487209388245054),(1254,534854480019500388186961190964),(1255,77380587633854579246276632),(1256,228704928907356),(1257,3514711),(1258,9335065932723455115348),(1259,54405056475427777144061993),(1260,4686035998007800537158),(1261,10920927384338698674214),(1262,828762948898103429),(1263,3579091739247999762454),(1264,3579091739247999860806),(1265,1396185707164639270),(1266,1531278304836354068),(1267,9335160511064878760114),(1268,123707138973748),(1269,633893310309008311802536599705),(1270,77380661402821425928437922),(1271,28412966863738020437475350),(1272,3579082721599223398417),(1273,3579091739247865643028),(1274,101167217918085),(1276,12544240884268099321929),(1277,810733705034899477),(1278,1612356293946564646),(1279,1787965337157812228),(1280,255046176679795866753950859272),(1281,1535767607859421204),(1282,4685864838128457687048),(1283,1531274456545517588),(1284,1261048030589820948),(1285,810717758425391156),(1286,1950106471098531871),(1287,4501446954581060010003),(1288,12101392913613734617113),(1289,98961751318580),(1290,999917329071923353),(1291,100061262946358),(1293,21476286526),(1294,1144052852139499615),(1295,101167352160420),(1296,6641476438213530296372),(1298,3579082725450735730756),(1299,17248010364),(1300,138000857333908),(1301,1139534415614607388),(1302,240188780772717473934726127641),(1303,1134975279509479447),(1304,2924873),(1305,222108462727197),(1306,14647106643980540108804),(1307,9076811514592278274246),(1308,69825498701864),(1309,1139534415213011077),(1310,2951807853050911178760),(1311,180871340654600),(1312,12282405028),(1313,4686022494356415168604),(1314,79169736351753),(1315,6641530511650192507015),(1316,3579082725447514095624),(1317,12282404997),(1318,93695551328666361425813529),(1319,1720444882952634419),(1320,115465033918169381509677135),(1321,12282405012),(1322,2287643984011888607240),(1323,2793753),(1325,117658214178902),(1326,123314344747336099095494722),(1327,15975119085003753037832),(1328,3481897),(1329,13209454080476299665487),(1331,4685909891720541560854),(1332,108202661339699891323461673),(1333,15975263202941212065817),(1334,37782068178760806374227988),(1335,3394583760612538630164),(1336,1261038134985170951),(1337,153941627314198),(1338,196264503443464),(1339,1396146123605008409),(1340,9445881522749001547966),(1341,117651435364375),(1342,64381941429492603098791988),(1343,6715317457704702353462),(1344,100061396803607),(1346,1002816059322052934992117514246),(1347,1540278906014556182),(1348,176473294159880),(1349,10920927384338228887560),(1350,1134975282328625239),(1352,47833587851287),(1353,10551960978765486694414),(1354,89464237222577360865640473),(1355,6641282780681177047092),(1356,954848893111279751),(1357,13134536697924534214661),(1358,9076626847213795205143),(1359,2924825),(1360,141301472264276),(1361,6641242245535617155113),(1362,572004987136565279),(1363,1396146124611698719),(1364,3579082729298824781846),(1365,1720444884831887391),(1366,12101428946259380060168),(1367,4686035992509906731039),(1368,945888953394594157173219557438),(1369,1720444885033271351),(1370,14093884498192760496183),(1372,1771072099553237975048),(1373,972895731307806868),(1374,262474421489161483201370275844),(1375,1396172513025081391),(1376,4685720713594532995080),(1377,10920801280799883444249),(1378,6715317487940734992405),(1379,9445746396616224669841),(1380,3137895),(1381,1153056759638302904),(1382,9445746396616224612497),(1384,107606942186582415551791124),(1385,7969952822021810364549),(1386,79167588868105),(1388,423386198627786759),(1389,31133455808773400576704534),(1390,12282405036),(1391,33551602663459632861003820),(1392,9076694401758298259591),(1393,32644723813290777401393160),(1394,314470321470415540720478142508),(1397,7785354762053053759622),(1398,65288783476258500376731781),(1399,1153061709319430306),(1400,9445746397716005191885),(1401,9445746397715736682656),(1402,9445746394417134690464),(1403,9445746394416463216797),(1404,77379554476576516559077533),(1405,1144052858179518559),(1406,7969822190145161576581),(1407,828761848245624985),(1408,138001058799764),(1409,3689785714489139281975),(1410,2150158272886700134584116373004294),(1412,101167217582213),(1413,117661972086867),(1414,7969952822025031950489),(1415,1396163716931960863),(1416,13134545706772720951337),(1417,9408852906269715513494),(1418,12101501001654058950673),(1419,4685864846374794895368),(1420,9076626847213997645974),(1421,572017632124321840),(1422,1612349146651205670),(1423,9408852906269715611798),(1424,117659959222405),(1425,3800421130838347161625),(1426,13208332683068834390054),(1427,12618523288958749302857),(1428,4686035992509906411545),(1429,10469417000),(1431,1720444885033402430),(1432,1720444885033213983),(1433,100066028134454),(1434,138550680191030),(1435,16912711782),(1436,10470006856),(1437,16912711752),(1438,4686035998008270356542),(1439,1135007169977704471),(1440,138546787295301),(1441,14093884498192089202719),(1442,8117396154280179900564),(1443,139103322153144),(1444,102762421323924269040902169),(1445,3394583752915957235732),(1446,3394583752915957219336),(1447,3394583752916225695752),(1449,12101519016052702519301),(1450,126037305911851280644087876),(1451,140751918506168),(1452,2150190453584585897409895756611588),(1454,1153060607593218229),(1455,12550865077),(1456,14647012062339038109700),(1458,1261030437598470149),(1459,13208364209366676987945),(1460,1261054626988498963),(1461,107606942186589563183054925),(1463,1153060607123431581),(1464,4686035992509906747417),(1466,59485508650031222213458178638443257922),(1467,1396198901304148006),(1468,1585320400517718047),(1470,6641530511650326749316),(1471,572010485097603134),(1472,12544240884268098854917),(1473,28412966773666026614890504),(1474,1396149973036507155),(1475,1585336894333083677),(1476,1585336894333083733),(1477,16040648838),(1478,7748194942240954539450896461873196),(1479,140751918268569),(1480,846844682422641374280125177878),(1481,27808430076882417189330964),(1482,140754468700347),(1483,13208332681418425950249),(1484,13208332683067693391913),(1486,77380661420849020725158022),(1487,684593876161511445),(1488,8117540287063797440669),(1489,9335025395928627847325),(1490,572010484359102495),(1491,140751784026265),(1493,140202833543321),(1494,99135643833552435346219033),(1495,31133418946813199999639560),(1496,609131788111892360949530787975),(1498,1261048030589820950),(1499,74356907868128918732193926),(1500,11437260579116744433689),(1501,14130629332913430413334),(1502,13023973324872827199510),(1503,1585335794821406800),(1505,208915598762076),(1506,1720444884831576111),(1507,12618036865012607426579),(1509,37480722203628425615786028),(1511,810695765172363287),(1512,7969822186296534294537),(1513,1010191111911895880212456988738),(1515,1639378441399271473),(1516,25390246441303524251942918),(1518,30528992813381748808515604),(1520,1148557008100319422),(1521,1008859096780447783),(1522,15385134053259932745778),(1524,13208364209366677250121),(1525,140751784042649),(1526,1261054627659587589),(1527,8153897781426362400790),(1528,7969822190145161560199),(1531,1396220891536703526),(1532,1603340847884836932),(1535,1603336998922854436),(1538,815237854217158696),(1540,1612345298225651719),(1541,1585320400316342301),(1542,1010191112170163810792387452994),(1543,959366236432547880),(1544,12101501004952929615880),(1545,100617461932185),(1547,108312969494662),(1549,37480722203628425615786021),(1550,1333088032240345093),(1551,1540282755445891091),(1552,10920927381589449711621),(1553,17114833116),(1554,990910679573217413),(1555,1771072098453726330888),(1556,14094897809208564785231),(1557,175925551816745),(1558,14906410421715883859997),(1559,12618036865013211799574),(1560,1333105624627838993),(1563,1603411766384828452),(1564,999917878961037335),(1565,7261914757906635710466344683380773),(1567,972894631594459268),(1568,269902968788186869195566759980),(1569,436899747228737567),(1570,10810269458237556883522),(1571,255046176679795867854066466838),(1572,194065480204296),(1574,1819512527466668073),(1575,17114833069),(1577,9297992278594801811480),(1578,175930383654953),(1579,4686036004055785652309),(1580,1950105370647273477),(1582,2951807851951399550984),(1583,29319144656548039114235912),(1584,12618036868861837647879),(1585,31133566403654604560826376),(1586,1153052362328907825),(1588,1153060608667295957),(1590,14094123190074200481844),(1592,12544240884268099248148),(1593,1603340847884836900),(1594,3579091739248268337174),(1595,563003285842878486),(1597,12617964804669589348377),(1598,1013431976714764448),(1599,13826056359),(1600,887310293809660038),(1601,1585320401323089960),(1602,175925551824927),(1605,9076622340864584368191),(1606,9076798003793396162710),(1607,4686036005155297280085),(1608,3579082729299630284831),(1609,959367887847833753),(1610,17614238560735380151456110419145769004),(1611,2515281262251981731506388558430236),(1612,13134536697925339783204),(1613,1261037035473543173),(1614,124834577955048839111696463),(1616,9076770979996205965462),(1617,139652338819167),(1618,38386973864503722618839062),(1619,99517748945044),(1620,5152341173534926822957440892027030),(1621,972894631594926228),(1623,139104127328388),(1624,215421516141055859897210675204),(1625,981897982155882520),(1626,175926021529617),(1628,13245091046183726817305),(1629,1720444884832075831),(1630,15089733919008555704326),(1631,9076798003793396162695),(1632,9076798002144061571207),(1633,7932955736241568268438),(1634,122060220833927),(1636,99135717629532080812924953),(1637,15237582618667453587487),(1638,1396185707164639254),(1639,1261048029516054545),(1640,1616862088905768998),(1642,9335025395928627650713),(1643,1139528917520195737),(1644,140754468700371),(1645,1153061707239252158),(1646,1130525566757953671),(1647,28412044404934394966654998),(1650,2695489),(1651,4685968444013859700798),(1652,990910129816969369),(1653,1139534415213011140),(1654,1153056758832758937),(1655,32038969397186930246066182),(1656,9371617095063800545304),(1657,7859141737249454194841),(1658,7969880750134456926341),(1659,65289927187904617560219783),(1661,20605184100368234344513846969725632540),(1662,139102516600985),(1665,633902378469631560945920024617),(1668,999917878961578119),(1669,100617461899412),(1670,15101255864),(1671,11437553330685045162015),(1672,31133566520765789206003734),(1673,1261055726500126728),(1675,193520556818509),(1676,31133418915280303409061913),(1677,1585336894333091871),(1678,7859020122464376094760),(1679,959382182505652377),(1680,139102718189752),(1681,1261030437329993745),(1682,140754603188429),(1683,119311306506264),(1684,3969679664935280474793129573946818688950059052),(1685,950360688592978068),(1686,119302783664152),(1688,140751918243993),(1689,1144037465621504206),(1690,262463237744553761983627837444),(1691,140202833797304),(1692,117653515968549),(1693,1134986279256858705),(1694,140204713033950),(1696,16576921702),(1699,9335047910074916995096),(1701,124833028351988749761298454),(1704,954848886466486293),(1705,14027382918),(1708,119687567288493311217205314),(1709,15089819494548301324294),(1710,139102717935799),(1712,119688268305299409180672066),(1713,7969952807730373984409),(1719,31133566511758590756855849),(1720,462799306899207946952516221462738133770261),(1722,1139532208471277596),(1723,3210116312180875042841),(1725,224857241853998),(1726,124826276812127629019258942),(1727,2150190453584401461496005454520324),(1728,1139532208202645557),(1730,119688342114800850189107244),(1731,107598198429891477224464425),(1734,1711436585126035507),(1737,1643850149081956356),(1738,12101455965657785245703),(1739,30528513261094473547677716),(1740,76167972019532010070442038),(1741,981897982156111924),(1742,1819512527802261548),(1744,222108462784558),(1745,119860593524838),(1746,15385039471619370270793),(1748,7969822190145161560087),(1749,119860593524776),(1750,10470006824),(1751,12617964804669790478343),(1753,1603338098971279396),(1754,684602124646391829),(1756,1400679964164792358),(1763,9371648620262064889941),(1765,8701468188776658409987367395074069),(1766,1603411766250340388),(1767,170158797617892902265995985950585531850773),(1768,15385048483766427336781),(1769,9445746397716005118112),(1773,13245226163519336554518),(1775,702645110458007573),(1776,8264843990133075779605),(1778,12581490159535329566772),(1779,1720444885033271343),(1780,9335065932173967360145),(1782,31133529640791190387966025),(1785,37782510914158511343714324),(1791,609126650177158998776142250116),(1793,108202661326193491427246103),(1795,2535563671855448907461402672087084),(1797,68010231796101449700802584),(1798,5756068766866458976280),(1801,2150175606465360032561456377667590),(1804,9445746397715199426713),(1805,2048733844561170060473979378106388),(1806,11437553339481138307113),(1811,4685864854622742945823),(1812,12581165902558564524052),(1814,140754468700379),(1816,93997782959226897801060393),(1818,119860593524808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f605b82f707a5 0x15ac12c811f051d 0xb8e22382e2918f 0x149445a889d0d1d) (w 0x374569489d891e 0xc6424289aa91f3 0x21a482c4050806 0x2d5c49b80750476)) (q (w 0xe8c498881d0b92 0x1ba41c8891b0e5e 0x201408d83190662 0x10dc40a8591023a) (w 0x103c1e18c2500ba 0x1e5c4f488110002 0x21e3b8880b1026 0xe54498891b1441))) (q (q (w 0x1c6425d8481103a 0x202c04383ff0852 0x32ac408843700ba 0x158c4f48c250b22) (w 0x37420783c30002 0x47440287970ee2 0x21e245895080bb 0x41e782bd1285)) (q (w 0x17440e869f1956 0xf8206ec40f0786 0xaf41e789431a66 0x27a465080dd0b46) (w 0x17400085630bb2 0x202a02ec3c3081e 0x72206ecb5700e6 0x1e5c30382d3092e)))) (q (q (q (w 0x3bc40587e9176a 0x37440880010bb2 0x2e320e4c05d0ea2 0x1b343ff84c50876) (w 0x1834308890714c2 0xe562bc88e70c0e 0x32841f084290465 0x2ed409c80ef0146)) (q (w 0x1fa44098077072a 0xf0c403880b102a 0x37440885630002 0x724242805d0ea2) (w 0x72641e831481bb 0x131421b8c2507be 0xe5640884850786 0x1b0448388eb0b55))) (q (q (w 0x42bc85a3072a 0xe5624280dd0baa 0x69a240c0e314f9 0x1a0c31184ef1422) (w 0x1b1415886391192 0x131410285270d86 0x13942bc88e51486 0x202c61f80191416)) (q (w 0x17544088001102e 0x204c02e875101ba 0x10dc1f183030632 0x1efc40a83c307c2) (w 0x1ba438741a7872a 0x12045be8c250917 0xe5466285d9034e 0x42c8805d0786))))) (q (q (q (q (w 0x139a06ec0dd0baa 0x27c17e41a7841e 0x27e3df8cc50bb2 0x372107c00d148d) (w 0xdfc4a840dd881a 0x2a4c53b84c9043e 0x184430d88d90d9a 0x4cc15d82b10c0e)) (q (w 0x4321843b0146 0x121421b8817100e 0x12c4408871906b2 0x201402e875101f2) (w 0x87e06e881d0f2e 0x28445a983610ecd 0x1a143668bf909de 0x182430686111192))) (q (q (w 0x101c09c437f89ca 0xc6440a837f0146 0x120418187b71026 0x201c206864307be) (w 0x1c6410f8359102e 0xf0c02e8751086e 0x113c3ba843b1016 0x37440e84b11022)) (q (w 0xdfe2e28900843f 0x207438c821f1036 0x27c321421f81ba 0xe561e1840d184a) (w 0x87e3dc8437043e 0x2de2203c17d09b5 0xa1c14e44818736 0x185c5c585710b7e)))) (q (q (q (w 0x10343df8cc50bb2 0x37440e856700ba 0x139e1668cb489b7 0x16dc2d88d5309b1) (w 0xa161bc82848b63 0x227230bc48f1939 0xfcc18683bd1812 0x1b7c31a84ef116a)) (q (w 0x1c7438f88c90be2 0x17ac18f84e5091e 0x2274186801c8c37 0xfcc31a8049077a) (w 0x186c59288b517d2 0x1c74464848f063e 0x1c7c36f86830be2 0x3dc4ff401d89ca))) (q (q (w 0x152c5ee461b81e2 0x115a311c3d70a9e 0x279a1a0c45d0682 0x2cc443644578792) (w 0x1176435885f0f3e 0x1d7234fca891349 0x1fd2362c75b0006 0x36aa3b3c7f30006)) (q (w 0x27fa44ec45f08d6 0x58a472cb650c76 0x23ae21b81638766 0x1f322c1c17d0b05) (w 0x10ec64a47cd8ace 0x240668b84c50992 0x138245ec8bd07b1 0x275248dc4130956)))))) (q (q (q (q (q (w 0x47408c492188da 0x24b61e489348233 0x27aa1c5c4b70715 0xe241c349318826) (w 0xe262828ade870f 0x1f1a199c2450665 0xc6c0b747c781be 0x1816184860482df)) (q (w 0x1b4a382c23b0e09 0x29c32546d38476 0x24d61ae8cfa8c97 0x90249cc4911459) (w 0x3f40d542419942 0x7e603581f88357 0x4422f7cbc30bdd 0x2e422141118072))) (q (q (w 0x1da405c881a9283 0x206c71387ae9373 0x272e50686b09387 0x1eba170c2e113d9) (w 0xb824eac833024a 0x13ec37942e18ad2 0x21ca27dc2fd05fe 0x2b1a2b4c8810006)) (q (w 0x3f46ad49e78baa 0x22c24f5c139026e 0x356c28548b1873e 0x27ac03680670bca) (w 0x18cc392845c8a17 0x2174001879f1a1e 0x2e9c69889550376 0x21b420e85d50fe2)))) (q (q (q (w 0xc222ec29b1756 0x117443245e5859a 0x10742ea89571046 0x12c4660445d9016) (w 0x11ac71a49558ace 0x174c63449eb88be 0x346068843293db 0x1f7462687d705dd)) (q (w 0x1844334863b11da 0x1ac05b81348867 0x92c15d81c2826b 0x126c34747d7849a) (w 0x1eec30789d3118a 0xc5224dc6510cae 0xd443a436f86de 0x19ba476c8830006))) (q (q (w 0x368c25784d90a06 0x26442d085590a3a 0x27de25789948cdf 0x174420882db0cdd) (w 0x207a337c8ed08ea 0x15642a9834719ba 0x210625788408aa7 0xb3413e87d70501)) (q (w 0x15d23ebc275097e 0x282e00088ed8536 0x117c506c3a90c01 0x3643844a1986d6) (w 0x240c30083c507c2 0x43c14d881b083a 0x288615a878c9207 0xebc4818a2382f6))))) (q (q (q (q (w 0x43c14d881b1432 0x9d414e8d369207 0x2e7250cc12b04b6 0x180451b8cbf0b16) (w 0x137470c836b0716 0x104425885cb0ac2 0x5ec3844a2d8ed2 0x28b63b48a2d148f)) (q (w 0x19742dc86f71451 0xf0c3df8cc51716 0x172c20885630fc6 0x2d3232ec0010962) (w 0x28a643580771682 0x296632e887b1002 0x162c2dc85b10b79 0x158c3008a37197e))) (q (q (w 0x104425884d90716 0x104457845b18b96 0x5ac2d885cb0962 0x1400081ad04e2) (w 0x20cc09181e51432 0x4fc2de8769050e 0x19d469b85590796 0x158c3df840110a2)) (q (w 0x5ae25885cb0822 0x11cc51480b30f19 0x14d426c8801086e 0x10445c58cc510f6) (w 0x172c25885630b72 0x28b450541e582d6 0x172c20885630ed2 0xcc20f2c1e50a6b)))) (q (q (q (w 0xd1c0b581e519ba 0x229a0b5c4b10822 0x1c452a81e58376 0x20cc07c82cb1002) (w 0xbda33ac7af0a6a 0x29841ea81d7037a 0x18340ce83051256 0x81c3828b4d0c12)) (q (w 0xddc45588a710d6 0x14d4038812b1372 0x255c40d88010476 0x1d0c33a85cb0822) (w 0x18041c584e102fa 0x1044237846310f6 0x1c621b84b10b96 0x158c2ec894f0905))) (q (q (w 0xd7c2df419d8822 0x158c69b82870b7a 0x19721afc4b10b96 0x20cc29a84831432) (w 0x12c4038819d06be 0x2cc50c8a588907 0x20cc241845f10f6 0x1c43c6819d06be)) (q (w 0x16c429a84b1086e 0x13741b584e080e3 0x12c4038816b033b 0x1eba038c4110b96) (w 0xb3441980b31726 0x5ae03888b31066 0x5ac3b487091415 0x5ae208878d0ac6))))))) (q (q (q (q (q (q (w 0x1a3c17b873f0755 0xd7e1dc83bb0e9a 0x1c921d5c3b70141 0xed465d84050eae) (w 0x120e166854f0a8e 0x14d616580771705 0x240c235893f1441 0x107450588ff10f6)) (q (w 0x180416585350ed2 0x172c25984ad0f5e 0x14d624288010ac2 0xb343d78283114d) (w 0x22d2141c5351166 0xedc0dd831f0702 0x20043c888a68a6b 0x28143d745b1859a))) (q (q (w 0xcaa32ec80100ee 0x227c5a089f91aee 0xcae1db88551156 0x22ca32ec65d0ed1) (w 0x21ec20e82eb1216 0x227a175c29b021e 0x197414d881b0b62 0x197637a88a68b63)) (q (w 0xbac4e146759002 0x1da2175c6750ed2 0x16c4087865d8cba 0xbae40082eb10f6) (w 0x230c18d88450655 0x40403b88d7175a 0x19444958309076e 0x195c4e986550d0a)))) (q (q (q (w 0x282c52384dc8657 0x10dc1958769083a 0x12f4328892b13f2 0x22cc2e585610506) (w 0xa0e40083b705d6 0x107450588390f5d 0xbac45985cb0ac2 0x227c400865d0506)) (q (w 0x12b423586008507 0x107470c84e30966 0x15845058a231206 0xa0c435432b883a) (w 0x22245d582991066 0xcae195887b00e2 0x16c614c82eb1065 0x20cc59f82dd1099))) (q (q (w 0x222457d88cf0f5e 0x21ec19588b312a6 0x16c4435410f821e 0x43c19588b31112) (w 0x190c0a184e28657 0x4fc65045b1883a 0x117c23586010116 0x10741e189030b62)) (q (w 0x22e1958563021e 0x43c14c817b02d5 0x10dc045887b0656 0x180423987088117) (w 0x22c70c891b095e 0x43c14d881b0656 0x22c49f87088117 0x22e087829b1036))))) (q (q (q (q (w 0x137425583af0c01 0x206c20e8931148e 0x22c195810f0536 0x283457c8a2082d7) (w 0x22c0b5836b09ae 0x43c14d881b0656 0x22e25e8225083a 0x43e0458a2f0ed1)) (q (w 0x14e457a81b50c01 0x5ae25e8225082e 0x5ac44482eb10d5 0x229c37a886a82d7) (w 0x6d645980711112 0x22c3b4880102d6 0x1efc26783e082d7 0x13f409783190146))) (q (q (w 0x195432b86e10c1e 0x227c0dd84e50502 0x22241e1810f114e 0x5ac20b82cd05d6) (w 0x22c3b4880100ee 0x22c3b48801036a 0x2b043d7410f90d6 0x200403b88a70376)) (q (w 0x1c4459808b0ed2 0x21ec43582831112 0x2d41994071821e 0x298432889671292) (w 0x9fc087c6550dc2 0x24e049800082d7 0x1a843428cc9114d 0x227c5a080930756)))) (q (q (q (w 0x22c3b4880110d6 0x105c43d84111112 0x3322049c0711066 0x386a0dac3b7137e) (w 0x2e444f8b41033e 0x222443d83b70126 0x1da44008411082e 0x29aa049c86b0116)) (q (w 0x134c0cb86a50a9a 0x2b42141c0b9033e 0x255a175c92b1192 0x12f41418001044a) (w 0x200443580711066 0x227c049808b0ed2 0x271c5188cc88657 0x190c1f388890606))) (q (q (w 0x1394058878d08de 0x8944ab88a71036 0x22c3b48801097a 0x24c43580711066) (w 0x28c195887b113e 0x255c47a881a8163 0x227c045876900ee 0x20cc049886b1002)) (q (w 0x138a045c0b100e2 0x1e340be83b308de 0x206c11d82b50e86 0x200411289570116) (w 0x20cc049832b10f6 0x25ba038c4bd00e2 0xa9c345408b9b2e 0x175c1258097170a)))))) (q (q (q (q (q (w 0x80c28686210bda 0x13946d98bf90042 0x16cc4af40219192 0x184436686168127) (w 0x32c35d40978c0e 0x316435240b181b6 0x2afc16140cb914a 0x8960cd89a081b7)) (q (w 0x66c2768bd703a5 0x178c14084f90c7a 0x93412586330dc2 0x230c4f786b10d5a) (w 0x18a40dd88551156 0x20c41db869b16d6 0x229c27288010d9e 0x36740cd85fc8497))) (q (q (w 0x66c6ce42a79156 0x6ec45582a703a6 0x229c44f84e51002 0x21aa153c6cf0c52) (w 0x4142f182a70a6a 0x2004367883110aa 0xa9e44f88a709ca 0x27bc125824d1b25)) (q (w 0x6ec1db8855054e 0x139440086cf1062 0x2b6a125c8a7113e 0x1f02153c327021a) (w 0xa9c13a824b167e 0x20040dd889f09ca 0x268a125c3b7114e 0x2a3412542c38476)))) (q (q (q (w 0x2592125c071112a 0x35bc224878d01ae 0x227c453886b083e 0x22541e783e912ae) (w 0x414b880100e2 0x21a2125c24b1066 0x35bc35485250872 0x227c27288b5124e)) (q (w 0x20041db8855114e 0xcae0388895091e 0x92e1258a2710d6 0x23544c188b716e9) (w 0x35bc3678439088a 0xcac453889f1b0e 0xedc42a824b10d6 0x92e4008071112a))) (q (q (w 0x3662195c92b0755 0x15745764115822a 0x454419436b91f2 0x1ebc21b8c42822b) (w 0x2fc41b581150f92 0x106c44a814f02aa 0x92c43d87e300e2 0x1ec03c86ba88d7)) (q (w 0x46c08b86ba89a7 0x92c317887a89af 0x137614d84d71112 0xdac26b846b1111) (w 0xdae06f814f02aa 0xdaa235c0711129 0x256c269436b8536 0x25d227cccb50e86))))) (q (q (q (q (w 0x198447d88890786 0x1ebc23582cb09f2 0x37c14d81511002 0x20cc629896489f3) (w 0x13e606f812b09f2 0x4fc41988530229 0x320208ac36b09f2 0x4fc06f858f0236)) (q (w 0x13721b5c36b09f2 0x13e406f836b1642 0x34aa08ac11504ea 0xdae06f88f9005a) (w 0xc2a08ac41b0229 0xf641ea83b90776 0x13e6128879c89bb 0x130a016c02d0d75))) (q (q (w 0x34ec22484851682 0x2c403c878d1a12 0x53c0a980a301ae 0x105414d8071112a) (w 0x45443d824b1112 0x2c458481548a6b 0x105429a811b09ae 0x21ec12588890536)) (q (w 0xb469540b1822a 0xb62018d090796 0x225469d8b41134d 0x1214030886b00e2) (w 0x2c409e8141005a 0x222414d8563082a 0xb608a887b0496 0x504016895909a5)))) (q (q (q (w 0x1312016c29b0162 0x24ac36185c9143a 0x1c444a889f18e2 0x1c444a844910d6) (w 0x54405180d70f1a 0x222469884150536 0x4f608a887b0496 0x8ec16581e50c05)) (q (w 0x287465241418e86 0x1c444a85c9144e 0x5e43c682cb0892 0x4743d788330282) (w 0x2004016813d01de 0x34c403888950162 0x45443d824b1112 0x2c607c87a8805b))) (q (q (w 0xcfa08ac2dd1771 0x25da09ec1d718ca 0x148c289813d066a 0x1b545b384fd071a) (w 0x1a8431689830d0a 0xc2463886a50d36 0x2fda0a0c1bb09ca 0xb6413785bb0486)) (q (w 0x1e04224814082ab 0x9cc0a0c0a301ae 0x361c277880f0332 0x9ca0f2c4e50daa) (w 0xc2403b8c630332 0x79618481e485b3 0x203c0cc814102a9 0x13940dd8d871932)))))))) (q (q (q (q (q (q (q (w 0x221a19ac1e50caa 0x1bbc2ed86370776 0x74c03782170a56 0x5040aa819903aa) (w 0x13f414f8323101e 0x18b44c18b670bba 0x26cc19a86d90d9e 0x21fc0f286550d42)) (q (w 0x6ec442883f083a 0x13942e485a3129a 0xd7a0a0c8810612 0x2eb41ec80a106ba) (w 0x1b5c4c1868712f6 0x55618484e50d9e 0xf64050836705ed 0x1a1409e41e58612))) (q (q (w 0x79435286a10c5a 0x28c0aa838d0a26 0xc8c18e82d90342 0x1dc015880f18c6) (w 0xc240a0875d0cb2 0x17240dd8885107e 0x7941c6413d9102 0x9cc49588c90146)) (q (w 0x148c1918b670dba 0x22140dd813d0056 0x203c0d081990612 0x2d3209ec573033e) (w 0x2904413414188aa 0x67c4078199027a 0x1bec121826a827b 0x22140f282f70d36)))) (q (q (q (w 0x243a0f2c57909ca 0x85e292831d1972 0x5541c6863503c9 0xa0c4078885107e) (w 0x796184821709ca 0x152c1bc8bcb09d5 0x2843ff8bad1422 0x24ac4648a610d0a)) (q (w 0x182430684530882 0xc2441f8139169a 0x1dc184814100ee 0x79409e888a8283) (w 0x13946d988310332 0x28441918bad06f2 0x17ec03f413d8612 0x18b4610870503fa))) (q (q (w 0x1e2c0138451068a 0x5544bd81a107b2 0xde409e86d90dae 0x1dc1848bad1422) (w 0x20fc442888302c2 0x2d72013c077147e 0x9c44484750ba2 0x4ac20f8283101e)) (q (w 0x5043c04027879e 0x20c417b4027804e 0x152c294837900ff 0x1a140508bad1422) (w 0x1834229892b1192 0xc2409c8b4d0c12 0x1a5c3d1413d80ee 0x152c05086a50c66))))) (q (q (q (q (w 0x144c18484eb0a9a 0xee422c41418b42 0xf64050837906ba 0x1a1c4bd8bad1422) (w 0x1e0423a81410dae 0x9c14b8827027a 0x221441f88890ba2 0xa0c40784bd0612)) (q (w 0x9e1e7812b083e 0x1e2c1bc84511031 0x348c5d68a1107b2 0x1b5c308868712f6) (w 0x13aa0a0c3090db2 0xf64050854b0b26 0x12f40a0830902ab 0x107c501883f110a))) (q (q (w 0x9e01383cf0256 0x50662681c31585 0xac40a08a53104d 0x203c442883f0fba) (w 0x1dc31687ff0506 0x50605b80a90146 0x5045298a71104d 0x1844141880f0146)) (q (w 0x50630880770272 0x1e020e1c6111411 0x70c05180b3041a 0x11c43f81411112) (w 0x21fa0a0c283101e 0x203c3c08047041a 0x70e05180b90166 0xee41bc83a108b1)))) (q (q (q (w 0x1a140508bad1422 0x2d34304860d1256 0x12f403b83090272 0x5840e18885107e) (w 0x5f46f441e59112 0x9c23a81e50e6e 0x255a0f2c8890386 0x1e0409e88270ba2)) (q (w 0x9c023887f03ca 0x203c44288890386 0x1b640aa40278506 0x9c18481410d4a) (w 0x152c31a807e82ab 0x27fc6b089f880ff 0x28441bc804b00fe 0x1a2435286d9175a))) (q (q (w 0x20fc05480b70282 0x12e0138309110a 0x139419186351609 0x70e6ad832c80ff) (w 0x18d4228854b13f1 0xe9c11d8ab883cb 0x1340f286370d32 0x1e2c1bc807f0386)) (q (w 0x1a9436c8bad1422 0x12c0a080470d12 0xa0c407802702aa 0xc24442883f00ee) (w 0xc2403a89b4804f 0x11c3ae89710746 0x1dc45d404b9102 0x32ac051880b00ff)))))) (q (q (q (q (q (w 0x103424287190283 0x37410f881d0bb2 0x556077880d0786 0x2294032804f0c75) (w 0x37ca027c0b71ab6 0x88c02783d50196 0x254462682ef043a 0x12341db83450c82)) (q (w 0x221c405404f890e 0x203440783b71bca 0x1a3c45b881480cb 0x1b040ac88d5084e) (w 0xbbc26282cf0d86 0x18f462686131ab2 0xaec31d87dd13fe 0x201c40b86690c22))) (q (q (w 0x2dc05480b300ca 0x92c15883b707aa 0x32e407837d101a 0x121c1a289291029) (w 0x1ac436681cf091a 0x19440388170196 0x92c1ea80b70152 0x203440783b706fa)) (q (w 0xd146ad81328197 0x13c246848707d6 0xaec31d81cf0562 0x24ac33486110d86) (w 0x92c03280cb0d4a 0x201c40b880d06fa 0x23ec3cb404f901e 0x32e2478de680cb)))) (q (q (q (w 0x18dc39f8aad0679 0x56629586ef0de2 0x13e1e78447009d 0x20320f2c8c50589) (w 0xcda0fec447043e 0x1cc4a9420d979e 0x1454228850e80e7 0x87618d8c10842f)) (q (w 0x87e40286f51029 0x202a111c48f06a9 0x2a1c13e421f843e 0x7d2135c8d911aa) (w 0x1dc0ab41f5847e 0x1f0c3f489e90ea2 0x201c40a8813041a 0x27a43a880770002))) (q (q (w 0x202a0abc80b0fd2 0x203c2ea841100e6 0x1f7431e407382ae 0x8fe483874082af) (w 0x2e72139c4971391 0x7f400042c58ae2 0x9ca0fec0731022 0xb3e3cb827385a6)) (q (w 0x27e1e1809f187d 0xb6640e85790bc1 0x14642f188311019 0x26c6c6810700ba) (w 0x9ec14087510a9a 0x1b9c40a81bb149a 0xbbc62682370bda 0x19a431988c911c6))))) (q (q (q (q (w 0x1b3436182b10576 0x44038817098a 0x1cc40887e903fa 0xd643cb809b8596) (w 0x204416c84850e32 0x12140fe800100e6 0x2ec4139894485b3 0x1574146822b038e)) (q (w 0x47414c832f080a 0x7f42b180731022 0xbde000881d0af2 0x184462a842b0c71) (w 0x81415886cd0cd2 0xbdc3a88c57098a 0x201c40b82bd0eea 0x1fa40fe80731022))) (q (q (w 0x203416c8805090a 0x376000881d01ba 0x1cc40887550001 0xf0c5398caa85ef) (w 0x1d4417b880d02aa 0x131436686110fd2 0x121403988110e32 0x5920aac1fd01ba)) (q (w 0xa64202855d0126 0x201406e8155023a 0x2012049c56305b2 0xd64242874b0136) (w 0x203204dc7970e32 0x26c3a882f70282 0x7f403988110e32 0x24c1fe84850fd2)))) (q (q (q (w 0x1cc16788108127 0x24c40e857903fa 0x19a427340938002 0x23c43cb409b8e4a) (w 0x376077811d100a 0x20340a0c57b0f2d 0x4403881709b6 0x204440580930fd2)) (q (w 0x1d344b9415580e6 0x1a1437089f903a2 0x194432a892b0c0a 0x1e5c0dd82cb0502) (w 0x1dc406e88050032 0x7f440b80ef023a 0x6602e880d09ca 0x20144cd8ae115d5))) (q (q (w 0x27e434d8983172e 0x10042ae83b50632 0x203450980190806 0x13940aa875100ba) (w 0x158c3dc8813102a 0x202c04987e903fa 0xd1c1a7847e8033 0x24e2bc827280bb)) (q (w 0xe0c1c485f717c9 0xac416880f50d86 0x272448f84c513c2 0x123c2bc8a430576) (w 0xaec52886b681bb 0x19a446a890718aa 0x25420aac6cd0d82 0x26f426441fd8562))))))) (q (q (q (q (q (q (w 0x24f462a42cf891e 0x23dc0fe88bf05b3 0x10ec0aa82cf0c82 0x9d4403881701ba) (w 0xaec24788e7043e 0x403988110af2 0x315449e80ca81bb 0x32ac2338d9a8197)) (q (w 0x1ac09c80a307c2 0x18ec158863913fe 0x32c0fe8377012e 0x3741da83bd077e) (w 0x239c15e87750576 0x201c40b8579091e 0x1fa4027880d101e 0x403988110032))) (q (q (w 0x205403b820c809f 0x203c403804f1016 0x204c00080190fd2 0x203c4eb87e8809f) (w 0x204400084470032 0x1e5a035c80b00e6 0x29a43728633161e 0x202c00c880f0376)) (q (w 0x2aac4a180ae812f 0x20742bc801d057a 0x20144cd8beb0b92 0x1d44098815012e) (w 0x1d440008807102e 0x203c4058061009e 0x203403988110032 0x2e5a030c7e900d6)))) (q (q (q (w 0x57c2a6854f1bb6 0x25e223862680d7 0x19fa04dc09b1569 0x203c039881100ca) (w 0x196027899b0032 0xf8c0a689d3164d 0x29a440689430dc6 0x1cbc0bc88131426)) (q (w 0xcf419d83a30606 0x204440a87c300ca 0x18400c880f00e6 0x13c4cd8751126e) (w 0x2032057c80b0eea 0x1e43808a130fce 0xe8c181872f00f6 0x1943e1833d0676))) (q (q (w 0x204440580af028e 0x18400c880f00e6 0x31b2030c04f0ea2 0x205c2bc8815003a) (w 0x203c4058001100e 0x7603988110032 0x20742b085c919d9 0x13c3a8880d003a)) (q (w 0x111c54b401d80c2 0x644078001003a 0xaf440980731022 0x111c55140198002) (w 0x203403988110002 0x6420a880f0836 0x1b0c458401d8fd2 0x1862858344809f))))) (q (q (q (q (w 0x1961cd831b1355 0x2892027c7bb009d 0x278203dc39b063a 0x2dd2057c487077a) (w 0x5043f440cb8dc2 0x7407f875081bb 0x205440580731022 0x201c40b80dc81ff)) (q (w 0x204400e87511016 0x203c206880d00e6 0x6000801901fe 0x356a00cc2370c71) (w 0x1cfc09c813701ee 0x765b483450d1e 0x72039c39b0991 0x7627488b10902))) (q (q (w 0x2af206ac0d5061d 0x13f206ec3f30036 0xed42a5827f07ba 0x12cc57940ff8a9e) (w 0x51e2598dd28283 0x6520aac02710dd 0x112443d41958816 0x8362e9898a83fb)) (q (w 0x12e210fcb010001 0xa54679427f849a 0x92c43d429584a2 0x111c1ea42cf9112) (w 0x5ae0dd816a85ef 0x2712187c0a716b1 0x1092087c245021e 0x9140b5432d891e)))) (q (q (q (w 0x159c25a8c8c82d7 0xcd66408aba865f 0x138a19ec4b105c1 0x346a19fc4e10852) (w 0xb43b4435d8d92 0x111c227877e86fb 0xe2662a8da08707 0xb6a1d3c2b50f01)) (q (w 0x21fa1dec5d10822 0xdec42e43bf8006 0xf761d884e286f7 0x1a221fec4750b41) (w 0x100603a8b1514be 0x2d3430484370885 0x96c14e44258272 0x109e15d863e853b))) (q (q (w 0x1b14437828310bd 0x2d3a214c7671102 0x356c5e9442b88aa 0x31a221cd951422) (w 0x6c09988c3057a 0x235460f86cd0c22 0x190a22cc4c50d82 0xa0c3c2447f88f6)) (q (w 0x1f2c51e44b98efa 0x1dc48280ef0b12 0x13ae141889e89b7 0x22a023c0470001) (w 0x24ca0cbc1970a96 0xdec43744fd8c0a 0x21b4141876a86f7 0xcfc70584e28a1f)))))) (q (q (q (q (q (w 0x14661398748867f 0x65e184819f032d 0x14a6234847d10b1 0x11a1c9c3931849) (w 0xadc3b4452b856e 0x15c61908b048a6b 0x15ee00187d10495 0x2f72114c4750451)) (q (w 0xbfa2c7c245033e 0x1e60a680d500f2 0xf7a06ac48707dd 0x30fa1f7c3c3081a) (w 0x9cc3d143938726 0x12408845b18af2 0x33344f182650093 0x91416686330bea))) (q (q (w 0x299c6b887d08223 0x2ad438e82b71256 0x111c1db8275097e 0x14662bc85188b77) (w 0x91413e804904f5 0x994083853e8093 0x18cc2fa8111199a 0x4461228275097e)) (q (w 0xc2427e82630985 0x130e003858684c7 0x21c229fc9071181 0x9fc14043bf877e) (w 0x161e13a84bf04fa 0x174600180350f41 0x2100c2011a51 0x18143404335866a)))) (q (q (q (w 0x329c00045d7962a 0x17762238b548bb7 0x1786001803510e5 0x17b63f883090fe5) (w 0x181c31981350fad 0x40463d826b0d62 0x14f209ac3b7059a 0x36b4400426b8016)) (q (w 0x17ee09287a48a7b 0x4da09ec0b30279 0x27fc6b089f914ae 0x2a446b831b0642) (w 0x554440431b816e 0xc860be83dc82ab 0x1e521d8c3b1080d 0x101e09983dd81f2))) (q (q (w 0x34d22fec0f9026d 0x31545c28a7117da 0x19a431986110562 0x18061668275097e) (w 0xc6e03b831b1125 0x1e52301c15510bd 0x153c4cf46138086 0x9ae008826a8c2f)) (q (w 0x121e243843d18e9 0x25020fbc1f70989 0x191c1e04621886e 0x1dfa1e0c06d0e1a) (w 0x18be2948627856a 0x1a3a1e0c0b50781 0x22e45df4307860e 0x2e430482068c7b))))) (q (q (q (q (w 0x16f415f85be8c7f 0x12c420885cb0ac2 0x191e15b8000857f 0x28da32ccdb913c5) (w 0x233c3f5465d8ac6 0x23a2c0c5d50b02 0x24dc2ea88ed0aae 0x160620e85810002)) (q (w 0x1ac233ac17d13cd 0xedc35c83f104c2 0x2130c7fb063e 0x98405180b914a6) (w 0x11cc19042618e9e 0x141c57c8dab0643 0x1844203468b8822 0x1fe418483d90d4a))) (q (q (w 0x291462f44078fe2 0x1684400468f8e5a 0xe3421b85130b26 0x2e449588c907b2) (w 0x1a5e5d3800087b3 0x235ccd630001 0x12cc44e46e793ea 0x55a270c4e109c6)) (q (w 0x1e520abc1bf0382 0x38c68e46ef803a 0x150c0d3808c8de3 0x236411f408d83ea) (w 0xaec3048607087e 0x3e415881331726 0x46d680d70e9e 0xb7405187ed056e)))) (q (q (q (w 0x39429e41a78ff6 0x8fe2c882b70002 0x17cc00046fb8fe6 0x69e0d386fa8be7) (w 0x191e6d680d70c8d 0x213a380c4471725 0x237c0008c05125a 0x10442e584d90716)) (q (w 0x1fc21c5c4b10ace 0xe2c3fd87f51722 0x181c21b88d911aa 0x3e440181331726) (w 0x191c3a787010fee 0x69e05181a70596 0x69c3b984551725 0xb2c05186470e9e))) (q (q (w 0x3960728000834f 0x23b20d3c1a70df5 0x5f4345438b8b96 0x29140be853c8c8f) (w 0x20043f68101066e 0xebc106468b8ff6 0x12c442d8dab041b 0x142c1a18b1c8e03)) (q (w 0x198c30486dd0546 0x22f42a781aa8687 0x55c1a1892b13f2 0x17b403d82bb0562) (w 0x255c3f587f9080e 0x168c3fd87fd0fda 0x34c43a787f1088e 0x17243f982b70002))))))))) (q (q (q (q (q (q (q (q (w 0x2e04622850c8687 0x101e49588c90f16 0x101c30486c30ddd 0x1fb42f684e500f6) (w 0x1fc422387fb0ffa 0xadc0008d310e9e 0x1fe42e483590fe6 0xf0c11f8caa880f)) (q (w 0x1e52203c407081a 0x11e41ca450d84e6 0x1b240e7853d0fe6 0xb4c24b88bf0e46) (w 0x12f43da87950976 0x101c401834b068e 0x55c53b43479002 0x14320abc2cb1726))) (q (q (w 0x1fb4309434b8af2 0x143652987ea880f 0x8fc00081dd080e 0x40428641dd8fea) (w 0x235460f80dc880f 0x77436686c10c22 0x8fc2038c770ffa 0x1fd43fd800106b2)) (q (w 0xd1c3fa880104be 0x24dc30a8c9281bb 0x406e874f0836 0x2ba06ec801047e) (w 0x17245f540af8876 0x200415b80dc83bb 0x32444b287ea81bb 0x449b879504bf)))) (q (q (q (w 0x1fcc4008447076e 0xadc1a387f501ba 0x18c1d246139002 0x1b0409b8bbf0e7e) (w 0x1ac446a86990c22 0x35644ff83f10c6e 0x2dc0548abd091a 0x101c5378c77123e)) (q (w 0x1fb4309874f1376 0xedc3fd83590ffa 0x3743f98801088e 0x320a031c3470fea) (w 0x111c2bd892b0d86 0x35c00043a58fea 0x18c05183a487e3 0x20041a380dd0fe6))) (q (q (w 0x406b853c80c7 0x23ba06bc801056e 0x12dc0988ca10b92 0x3762b1832f1b56) (w 0x2d2c31e835b0685 0x111c1e780dd01de 0x3741a5880281bb 0x28c0318801088e)) (q (w 0x200437d80d70e9e 0x4c6290800081bb 0xcbe05183a50df5 0x19a430f84c70225) (w 0xeec1dc82bb0562 0x73c4f986cd003e 0x286c0b44113888e 0x36ac35283ad0cd2))))) (q (q (q (q (w 0x10241da83c905ee 0x15c0b08113090a 0xf454c8ae100a6 0xb0427c8b19038e) (w 0x9d4290829704a2 0xfa405187fd0fda 0x1fcc4dd832f0ac6 0x1e5201ec0ef0e9e)) (q (w 0x1cb401e87eb034e 0x28c3f9844713e2 0xcbc06e840d0fe2 0x200403180d70e9e) (w 0xaec62085e8807b 0xee42f6839b0c12 0x2d2c31e81330a8e 0x1ff43f6803d1be6))) (q (q (w 0x1fcc22387f10146 0x1d3c19780dd081a 0x25da01ec80101ae 0x111c01e8305073e) (w 0x37420687f10fe6 0xf640080a3065e 0x20043f8804f0ff1 0x14c1a1880080a7)) (q (w 0x1e5404988030fe6 0x1fcc4008447082a 0xaec46c815680a7 0x55a02bc2b10c0e) (w 0x7436686330576 0x143422382b100ae 0x26ec3fd87fd0fda 0x14c3a787950fe6)))) (q (q (q (w 0x7601e88010fe2 0x14e1a784b50e2d 0x15e20687b5013d 0x1724046858d0b71) (w 0x12f41c387b50d1e 0xbc1c8838f01de 0x12dc1e188d300ae 0x190c0298dab0f66)) (q (w 0x10340f387f10606 0x18c01e8563003a 0x42e48ba6805f 0xbc3a782b700af) (w 0x2002017c01d1002 0x7432184370696 0x760178803007a 0x25d2017c2550001))) (q (q (w 0x101c3a789370836 0xc7c4f089df076a 0x18e00087fb0fe2 0x24dc20d83f51229) (w 0xfd41f0408d8002 0x35e14c8bb0813f 0xb8c12f8c911335 0x37600083b7088e)) (q (w 0x1244046843700c5 0x1162031c0dd0fe6 0x37624889df064e 0x37422780430a19) (w 0x4031874f080e 0x1e5415b87fb0fda 0x18e49588868087 0xf400e80430fe9)))))) (q (q (q (q (q (w 0x292c000403d9002 0x376085815e8087 0x2089c29b0001 0x9b4000415784de) (w 0x5a614b800082bf 0x206fc0df0001 0x96c07441a784e2 0x386070800081d3)) (q (w 0x2067c0cf0001 0x39c00040d381a6 0x79e128800081cf 0x6ba128c2670001) (w 0x259400041af84b6 0x97e50f800084ab 0x2133ca410001 0x252c000426d93ba))) (q (q (w 0x9c6586800084df 0x214bcb190001 0x2d54000429b9746 0xbde56e800085c7) (w 0x2193c7d90001 0x25e4000432f981e 0x63e0c780008687 0x21a3c7d50001)) (q (w 0x49c000427784ee 0xd2e5a28000824f 0x21c3cd310001 0x614000438f92ba) (w 0xe465b78000830b 0x2076c25b01d9 0x94c00043a59826 0xeb612d89fa84a7)))) (q (q (q (w 0x21dccaff0001 0x2d7c00043bb9a16 0xfd64ab80008793 0x20f4c25b03d1) (w 0x96c5be40cd819a 0x10263e38000880f 0x222cc9750001 0x256c00044c79a3e)) (q (w 0x83e12d820e8a1b 0x212dc4f90001 0x12c000402d805a 0x13e669580008097) (w 0x21b5c36b0001 0xdf40004295852a 0x14865ae800086fb 0x2047c08f0001))) (q (q (w 0x1774000457b91da 0x17765d080008b1b 0x21c5c38b0001 0x3b45f84001813e) (w 0x22fc1c284a6813f 0x220a076c5790b52 0x109a1c2c8750006 0x118c2c144278562)) (q (w 0x2943834463895a 0xc4e1b18312814b 0x178224ec5790939 0xe1c437885d14d2) (w 0x25fa2c1c7f30ba6 0x311c020806f0592 0x9140dd8a010f22 0x1fcc41d887710ba))))) (q (q (q (q (w 0x8ec394818a8083 0x6ec4f182d50176 0x23442e389208317 0xb6c2b1818b10fa) (w 0x1874020851310de 0x1fcc20e85d310e6 0x293c242818c8083 0xb3465a899f0e6a)) (q (w 0x21f433486330e42 0x160c2b086e50dc2 0x1fcc0dd80410af6 0x2e5a020c5d3083a) (w 0x62e4c1827b0a9a 0x159c2c584b50b71 0x42c2488d10831b 0x28ec6578cea8593))) (q (q (w 0xc125458393da 0x162e2ea83868497 0x24222dcc55702ad 0x1b0c177836109d2) (w 0x15ea1b0c6630d02 0x22222dcc1130b72 0xad415b878107fa 0x209a1fec61d0a26)) (q (w 0x1fd42ea83fd00b6 0x15ea1fec8811106 0x155e20e85570baa 0x15d413b8a5b1111) (w 0x10742ab808f0baa 0x27f213bc3fd0226 0xb34018854919a2 0xc437089fc87fb)))) (q (q (q (w 0x6ec2f240318caa 0x9dc2d8887e8a93 0x16e42aa86f68aaf 0x16c61e38c3e8aab) (w 0x19822f0c6d51b65 0x1fd40dd84e70bf2 0xb8c36145e59106 0x10dc4408309098a)) (q (w 0x1a5c290885f10de 0x1e0415a81130b9e 0xb742f2873702f2 0x148613b887f092e) (w 0x2c5439b8179074d 0x9546c386d70d0e 0x25c40a288810612 0x220c0958d5d1a5a))) (q (q (w 0xa643fa827710fe 0x22021d3c521104e 0x5944138521936e 0x16143fa88831416) (w 0x57a2f2c8890b86 0x1b64319827b0486 0x26dc0c98513071a 0x161441381bb0596)) (q (w 0x220444187f50b86 0x34b40a48145049e 0x253409587cf0bca 0x22241d3888b10be) (w 0x163415883608293 0x220402783090576 0x44c34b885f10de 0x20fc44282cb056e))))))) (q (q (q (q (q (q (w 0x172413b887f0fea 0x79c0a2815e86c3 0xadc14c85610af6 0x5242e48361104e) (w 0xd8615b8148828b 0x5141a380430231 0x5e452d404386c2 0x1c9433484e70e6e)) (q (w 0x222c021882711c2 0x9dc43f8149028a 0x1902021c7a30fea 0xe2453189b31162) (w 0x19a44c1897b0d92 0x361c36c86cf0dae 0x217c69684e50612 0x20fc44282571102))) (q (q (w 0x1fd413b887f0256 0x46644185650532 0x222c2e187cf15dd 0x170c29041198232) (w 0x1fd4441888b0b0a 0xcca0a2c119104e 0x9144a48b110046 0x298437088810047)) (q (w 0x194432a89671192 0x209c0dd814513c6 0x4663fa88830232 0x46608c82b71111) (w 0x18141218651133d 0x6642ed81bb086e 0xee41f888270696 0x4640898043074a)))) (q (q (q (w 0x51644088830fea 0x2f2c47b85450b51 0x302c5c3864115ca 0xabc17186c30e3a) (w 0x1e04224807b0572 0x20fc442888b028a 0xc24441827710fe 0x217c34b886f1102)) (q (w 0x46408988890b9e 0x112460e80c2828b 0x93408389f90142 0x25ec13d82810a9e) (w 0x1b6436b86330c5a 0xb040c98513071a 0x14bc0dd8a790f46 0x161409383f9104e))) (q (q (w 0x22041e481450ac2 0x173c34b886f10be 0x220c09587cf1112 0x44c3fa827710fe) (w 0x34b400040c38232 0x113c223894310de 0x9dc43f812b086e 0x34b435c40018226)) (q (w 0x44c021812b10de 0x4640008556820f 0x5162e4857a824f 0x464093888b129a) (w 0xbc4b641278186 0x19b4413414982be 0x176c3fa824303ce 0x19440a4814b01de))))) (q (q (q (q (w 0x12c184858d0e6e 0x408980431102 0x21fc09388830fea 0xfc4061810704ee) (w 0x217c0618a5b0232 0x6ec01889c48003 0x2a0453d88268063 0xf1c1e2826a8087)) (q (w 0x7346bf82648097 0x41e01e87f68187 0x243208cc49705ad 0x48a093cc2310b6) (w 0x1c15a81690b72 0x30fc37b87731942 0x158c1e1847f0466 0x10342e787031a42))) (q (q (w 0x1bc4595832e800f 0x49c4014007800e 0x1fac5de8d1a824f 0xf7c0778121086e) (w 0x20f425d83151942 0x33042428005097a 0x168c1e18563000e 0x1034381879505a6)) (q (w 0x1c2c187f6800f 0x11bc29e4007824e 0x1fdc3da8395024f 0x8ca0a4c007003a) (w 0x52425784ab047e 0x1fdc400840d0786 0x232003c007003a 0x291451e401d81be)))) (q (q (q (w 0x1fc41cc83b3063e 0x1fec07d85d509b2 0x1e5420b80070fea 0x740bd8b2a811b) (w 0x105c63e808d0e9e 0x742368126803b 0x1c01a87f4803b 0x743fb803d011b)) (q (w 0x49e15b8800803b 0x200a0a4c697011a 0x1fac00e848506aa 0x5243a780070fea) (w 0x1fc20a5c08d1002 0x36ac1d784e10d16 0x52c2d184b3095a 0x7400387f50fd6))) (q (q (w 0x23401e87f7082e 0x1e0a4874f0ff2 0x200400382b707e9 0x23401e87f7082e) (w 0x23401e87f70baa 0x761ee874e800f 0xcc2024c0b90091 0x158c208865d125a)) (q (w 0xc141cf8338811b 0x13642a985028293 0x27f20a5c55907fe 0x2320c9cbc5042a) (w 0xad41fa408d869e 0x1fcc0598b930fd6 0xad41c341cd800e 0xb4c0e6874f047f)))))) (q (q (q (q (q (w 0x16ec12541cd8f2a 0x25ac2348daa849b 0x172401e885b1846 0xb5e458835e84cb) (w 0x1d3c21b8b8113f2 0x1fb43fe83870b42 0x173c00387f30bda 0x1fe43fd84e5007a)) (q (w 0x25ec36789830fe2 0x442182c6d70d92 0xa643f58245157e 0x2e4056874f171e) (w 0x18cc1f487fd0c46 0x13bc36b897b0db2 0x1fcc3fc87fb09ca 0x1843f54111800e))) (q (q (w 0x1d3c28f82f71162 0x26cc0888387060a 0x260c4bd86c90e9a 0x1b6436786d70c22) (w 0x17b43f687fd09de 0xf42e780070fe6 0x1fec3f887f909ca 0xd12030c2651006)) (q (w 0x1844364850b1162 0x69a088c6d90dae 0x10dc2ad839f0bce 0x80c2d0859b1796) (w 0x2dfc088838d0a26 0x1d3c1bb87eb0156 0xe1c3388dab04ce 0x17b43f687fd03c2)))) (q (q (q (w 0x173c2c880070fe6 0x1fec3f887f9007a 0x2ae0cc82651006 0x298c5c488b11795) (w 0x1fb41ec86c30dba 0x1fe427280070fe6 0x10c42178d7a8223 0x91428d86ed0dd6)) (q (w 0xe7c51c8262834f 0xa643f581a7088a 0x1ff4088874f171e 0x164400387f30fda) (w 0x200c3fd87f90b9e 0xc6427a84828223 0x36820a4c149110e 0x278c0a482638c82))) (q (q (w 0xa643f58245157e 0x1fb43fe8415171e 0x1fec2b180070fe6 0x2e416b83d68293) (w 0x1d344d981490e9e 0x18cc4c1897b0d92 0xe3436c86cf0dae 0x2ac0d281a30222)) (q (w 0x17b43f687fd00c2 0xf42e780070fe6 0x1fec3f887f909ca 0x69a030c2651006) (w 0x2e3c14c87eb1162 0x80c05583d90e9e 0x2324363838d1b66 0x1fec03086810d0a))))) (q (q (q (q (w 0x200c01e85910b9e 0x1fcc3f687fd04ca 0x1fe400385ed0fe2 0x265423a812680c3) (w 0x2342088dab095e 0x2ae1ac80610fee 0x1fac1d083dd18b9 0x1d3c1fa872d148a)) (q (w 0x17542c584110c8e 0x1c2f687f10156 0x2ae03087f70ff2 0x333c15880b704f1) (w 0x1b7415182bb040e 0x72088c6630c12 0x10441fa87eb0b16 0x7603087f70baa))) (q (q (w 0x31740df839d12a1 0x145c00e82b114aa 0x24ac464877b071a 0xafc40082c10222) (w 0x1fcc3f687fd0e02 0x2ac3fc80070bda 0x1d3c3f88a45011a 0x1fac323872d0b16)) (q (w 0x1fdc2ea841107ea 0x263413e401d80c2 0x70449588d90042 0x29543048607037e) (w 0x2bdc6d54021999e 0x104404685d515ea 0x18fa055c0610fee 0x17b43f887f307b2)))) (q (q (q (w 0x82088c7f9000e 0x743f5882101f2 0x1d3c522811107ea 0x1cb43ca80ab02f6) (w 0x1ff42ea84110c8e 0x17b43f887f30fda 0x1843fb87f9000e 0x1cfc6b0401d8ff6)) (q (w 0xf4c19d874d0152 0x24ac34286e10756 0xedc12586a90d5a 0x1faa010c31f09ca) (w 0x1d3c0108c7b04c2 0x1fc42f68581063e 0x1fec1db87ed0ffa 0x743fa80070fe6))) (q (q (w 0x743b381070ff2 0xc29e401d800e 0x8600e80070fe6 0x200a030c01d0a79) (w 0x1dcc0308701039a 0x1fd40468411003a 0x36aa030c5d50042 0xecc26c84af12d2)) (q (w 0x17b43f88425148a 0x20042ea84370ff2 0x1c3f9806108aa 0x234208801d0ee6) (w 0x1dca030c0210fea 0x1fd42ea801d047e 0x1843a740ab8042 0x2fc1c340618156)))))))) (q (q (q (q (q (q (w 0x175403080ab8842 0x743b980070fe6 0x1fca030c0210fea 0x743b980070156) (w 0x1e52010c0210fea 0x32641018bcb09d2 0xe7c36a86c3071a 0x31c44bb86a11256)) (q (w 0x16442e7807b0042 0x1843fb803d0892 0x1fcc3f687f10bda 0x139400e8773000e) (w 0x25a2003c7f90ff6 0x30e427f401d88e2 0xf637a885c8043 0x21d402086f50d89))) (q (q (w 0x1d6a001c00310ba 0x226a020cd51075a 0xd7a030c86709aa 0x2d24050806d08a6) (w 0x260c343897b0272 0x1b6436786d70c22 0x2ae059830909ca 0xe12083cdcd0b3d)) (q (w 0x4b436281550dea 0xd40014111800e 0xe003811104ee 0x1a82088c0df0775) (w 0x49e63883090bc2 0x52664d85e30711 0x21e4808481010d 0x20920bdc0750585)))) (q (q (q (w 0x7f43c641a58b4a 0x29fc41241a78706 0x7f62098506839b 0x1c42f853b02a9) (w 0x5562e780010eba 0x4e464d830f1515 0x13b436c86110c5a 0xab415985a10a26)) (q (w 0x1dc15a878108f6 0x217c27284291a72 0x20fc4428881008e 0x55443f85cf1106) (w 0x5220aac0010eba 0x19a4308862d0afa 0x5560aa80068407 0x16aa026c04d0675))) (q (q (w 0x15740af42079776 0x2174224877c847f 0x9961fd8b9684c3 0x101213bc3090bad) (w 0x46c0a88055047e 0x25e04b824a80ab 0x1f1211fc19f04ed 0x35ea08bc415022e)) (q (w 0x5a443c427798aa 0x9e013885e84f3 0x11c3d183730f49 0x1ebc0b480070ba2) (w 0x762e9801c84fb 0xd5a151c47b0a51 0xc5a15fc4ab095e 0xdba0c8c2fb0322))))) (q (q (q (q (w 0xbec0c887e30b9e 0xb0e2b58c8a8323 0xf3c15a899707dd 0xfa467586ff008e) (w 0xb5e00381910542 0xb5c17bc0350d95 0x78415f814a85af 0x4f400b84751322)) (q (w 0x10441de81690de6 0x1bfc2e9856306e6 0x197c34a8283008e 0x92c36582a10d26) (w 0x1aec00382d70d6a 0x158c09d8404802f 0x103c55d85cf171e 0x5c17f82fd0322))) (q (q (w 0x4ee35d82f70d76 0x3a201ac0350d75 0x3a61f183df08f6 0x10340748047000d) (w 0x5c17f813b0dfa 0x1aec0c88ceb0dfe 0x1aca01ac0350d96 0x38c45bb40e9802e)) (q (w 0x10140dd8693048a 0xbf420a800709f6 0x158c6d186b505fe 0x1aec1a980350a02) (w 0x4ee00b834d0692 0x13dc5a586210c11 0x368209ec3090172 0xa0c003414b885e)))) (q (q (q (w 0x1bf401a86b501d2 0x1bfa074c6930276 0x92c1b9813b808e 0x173c1c386fd0d6a) (w 0xd4c01a8501000e 0x3a400b834d0692 0x104447442bf8d76 0xafc0b480470dfe)) (q (w 0x158c1c386fd000e 0x140417f82fd0b9e 0xd341a486bb06a6 0xd435a824b002e) (w 0x54135401781d2 0x3a64ec824a806b 0x92a0a3c5cd028d 0x159c029426b865a))) (q (q (w 0xafe23983b080a7 0xcf216bc41d0715 0x159406b42f78b9a 0xb1e29382c681af) (w 0xa9a0e1c2f50385 0x123403242a78382 0xbd6355824a80cb 0x372a0c9c21b0325)) (q (w 0x15b4162421b891e 0x1e60bc8078858b 0x1a17dc23b0801 0x1ab437086851876) (w 0x30bc35488c91b66 0x56217ec309076e 0x261464c41598a0a 0x1a4a182c4e5164a)))))) (q (q (q (q (w 0x1a5435a84471ade 0x107420d86cb0dfe 0x1c37c8017082a 0x93615e824c861f) (w 0x162c2b184bb0d19 0x4ac150834d06a6 0x6844ff4317861e 0xc1450782a71ac2)) (q (w 0xc5c36583b71ade 0x168c2bc85490a4a 0x5c34a865f05e2 0x131c35a869309ca) (w 0x4ac15082ff0322 0xa9e37c80070376 0x1bfa0a2c5610289 0x1bcc6b780cd088e))) (q (q (w 0x1afc18b82a70d96 0x5c26386b5028a 0xa8417f86f90322 0x1a4c18780070256) (w 0x33600b82b70d2a 0x52200bc2b7002d 0x64633186090c76 0xbf4150ca9d0055)) (q (w 0x15940b486930612 0x5c37a86f303ce 0x1a5418f80cd0dfa 0x2af2153c0070df2) (w 0x25c63d8bbf06b6 0x2dc35286b10d9a 0xac46f984330152 0x25e0808c77076e)))) (q (q (w 0x1bf400386f50d29 0x2b2a178c6f9019a 0x34643c942ff8baa 0x1be42b282ff0dfe) (w 0xa9c35a81690d2a 0x5c17886f3000e 0x4ea153c0cd0dfa 0x33437e81691a1a)) (q (w 0x1c15386cb002e 0x4ec3ed86f28277 0x2952153c0cd0dfa 0x1dc1538ab905da) (w 0x4ec37981bb0d2a 0x33437e86f9000e 0x19b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362550358),(1,1139534415144755255),(3,40),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496821),(12,14610298719827592052777),(13,153933305790469),(14,16980385997),(15,1589821251701121029),(16,886432171481282662989432143895),(17,7261984144513478249273217291558953),(19,7895661374394757095449),(20,5132036476173130536090726915252366),(21,255046176163273530137538510873),(22,138548733771828),(23,12013690932),(24,38387453520365542569320489),(25,139649050722388),(26,119860929085644),(27,118211795525765),(28,548888),(30,64076868860713881187983385),(31,28412966742127634680979463),(32,954848893110493205),(33,117659958190103),(34,6715317451105015078933),(35,436896446344929305),(36,767548819398283230912360726549),(37,117112150016204),(38,12101392912512276561927),(39,4612140935321771155529),(40,116560514719828),(41,140202431152343),(42,609131789255594983374919360564),(43,140202027982900),(44,77380661434355418943291554),(45,15100993689),(46,1135030266232471759),(47,9076770979996205637767),(48,23891632213),(49,15385021453372368724041),(50,436896997912944648),(53,31133049917346786107006998),(56,16913277052),(57,1585320401457242185),(60,4381522934052627903213456376086673),(61,3800466178930859647044),(62,1333088032240312328),(63,29319919527911915526496276),(65,8117490718327281189009),(66,8191327264458147291289),(67,479138343962291097193928092543165833510943),(69,30528513261094473681895444),(70,15101288663),(71,828760198508388404),(72,4685936918815998140441),(73,572025878663102495),(74,3468235600881009205267),(75,20771337624602265345217226193586429977),(77,38388006895679899986894865),(78,462799306878925532512718438117670727499780),(79,534854176828846334940351094837),(80,12544240880419607224340),(82,423386195674996755),(85,7241082702925541322193142831882265),(87,563003285842878534),(88,56078784208919),(93,93997782959210404992327709),(94,702617622667501589),(97,419245490406791950403391823703690264518660),(98,20771337599837721755763337266649415684),(99,207993875794555023565875363844),(101,70617793114729892649027562768291143746),(102,9798992004),(103,86321663205428),(104,990910679572783251),(105,117107988783156),(106,1540284404982276118),(107,7969817696441138839687),(109,421967749342211455522458759613479662010372),(110,31133049917338539434254367),(111,117108257234996),(112,86321663090740),(114,117108525670452),(115,117107988668468),(116,572010484829167686),(117,1153060607593136290),(118,519972560685190730473846523740230540312606),(127,7261870235288784176542525006733350),(131,107603733124224153482199076),(132,10469572661),(135,31133566376633007601950745),(136,117110270533684),(137,12416393268),(138,11437553313092523515929),(139,14429659283),(140,1720444883153936415),(146,69824827285535),(147,31133566511757490439618580),(150,16980386005),(152,104465886789684),(154,2576175536713327825010979210862617),(158,633901768398830475037039075350),(160,9445881507353825239200),(162,140202229309492),(163,1148541614803247264),(164,53174799220554466331786296190658822150),(165,1000293939048533692663571324978),(170,16980295766),(171,828760198978109492),(172,446471402992775195278099527827597432135698),(175,101167016345652),(177,9445746397716004708497),(178,140751985369241),(180,12416639028),(181,31133566345106709893292054),(182,1153060607929024725),(183,436896997912944662),(185,7181353014),(189,328796860410282001),(194,65288783381669163299807284),(195,15089819494550180372486),(196,140754468700333),(197,1022632168001088806074351689766),(198,1153061708313092311),(199,104465886666804),(200,8437796863928817633475094720487442),(201,14094924830806597050415),(202,9445746396066402181280),(203,3726625148993387438100),(206,9445746397715736666272),(210,9298113876332685008950),(211,1135023664799686749),(212,450390201857155080),(213,3800358072196891090951),(214,11544076420),(215,11074043957),(218,255041945365640247503338283028),(225,252565763055637102942576877574),(226,85772107948056),(227,11678310534),(228,1144037465621307524),(230,7822239228153448603702),(231,1585335794821480533),(238,140202028228761),(239,247718872306884616),(240,16980222109),(241,37480611379034499618013212),(242,5679337158002905140103077129609241),(243,12282388532),(244,64986514884633278894481433),(245,4685923384924083265544),(247,33249260523574189116170278),(248,279245718563225617),(249,3948067158065498464297),(250,102266460979345),(251,4685968444013859799102),(252,3726625135248686653445),(254,77379554458557166556225681),(255,4575283464424686755886),(256,484580037223544979833145699944680015740974),(257,71947041400352655986627024470765936658),(259,38387896201690913341390870),(260,1139548160517742812),(261,1144052860663316666),(262,1139534415682797773),(263,702645114753835061),(267,37783433323421443952320585),(269,1062190941012775680964485652501),(270,12101501009351378804744),(271,138001058529332),(273,4686035998007800291353),(274,32644797613767974040477737),(275,1771072098453726347272),(276,77380587521266241588404369),(278,9076874545743393079471),(280,9076770979996407218326),(281,8043753310768959438996),(287,250093207781356225953725227025),(288,609131789255712080813857357972),(291,31133566480219647456485417),(293,8322211925),(294,4686035998007800537143),(295,140204712583330),(296,101716839276596),(297,9445881522747390451764),(298,101167351889972),(299,139104731463864),(301,7932928714642998607924),(302,38387195256953955764576297),(303,101167352021044),(304,954848889419833416),(305,32039854985043497655377966),(306,11474338738489728098345),(307,12282265652),(308,139654889193525),(309,572010484829167636),(310,828762947287294004),(311,100616321007668),(312,7969952822025031721012),(313,572024229395660831),(315,15090877874001274118185),(316,1148541614333288500),(318,824226905019629593),(319,262463237633895815541051154436),(321,3726625148993387438105),(322,13209409044479287631951),(324,855785096552431766),(325,40877614983828106289944744062851145801),(328,240188175608655739887695306760),(329,554635524795084800213154865177),(330,959367336950964276),(331,9076626847213594787892),(333,9335025395928627650612),(334,101717040627765),(335,1072164276793168497290850508841),(336,2743242137651021384653579144530397498819420183),(337,1139532215585316948),(338,12581143367518601535526),(340,10469818421),(351,8302034751047588880529),(353,7932924208294592167999),(354,9408965499557860810886),(355,4686022490508392587311),(356,255046177048793809618980880415),(359,138552828133500),(362,38387195256937462955900969),(363,1148553160010440756),(364,210564999929897),(365,9445872500154771898583),(367,14093884489946221633567),(368,9445881505702342918306),(369,126037305551558362182221876),(370,10367534088020646502422),(371,17047216310),(372,1585335794821341257),(373,15385039467770273890324),(378,4685864854624353722423),(379,9408852905717812002978),(381,29319144656563433552125969),(382,3800484190580992712726),(383,135255031455928),(384,227),(386,31133566489239492302782500),(387,980480551374888635134881865794),(389,262470492295739760873408970758),(393,11953909040713455673348),(394,13691822212),(397,11419163618631734486213949890225632587858177105942),(400,9445746394416463192209),(403,118761551192116),(404,4686022481711024300057),(405,15385039468870591127572),(410,65289927318509556174209076),(411,20937876489859058136833828505528745992),(415,5192853996842175082208334248607768),(416,12839492374438441811996),(417,959367887646335028),(418,15053020595190753755202),(424,38388006882169101574660118),(426,4686035996358532849689),(430,1932114065640620063),(436,14027366532),(437,65289853400911828973822004),(438,2150158270771006118226982751887364),(439,140754468511876),(445,117661972750420),(446,138546787024920),(447,140204712829133),(448,12654930343813439741990),(450,139102583947366),(451,140751918014516),(454,13134568225872584286281),(455,990910129816936500),(456,1153060607123234868),(457,7969952822025702842516),(458,999920077985456290),(469,12544240881519320178708),(470,702645110458195989),(476,828752501926993972),(478,139103322202327),(479,1139533865390080096),(480,3726571094802541256709),(486,702645110458351637),(498,31133566403653505653219348),(502,267425577478387965482737369108),(503,120960709206212),(504,86321931657268),(506,140751985369140),(507,100066027552821),(508,9445872513896452309154),(510,572017632728244262),(515,5756068781163868618805),(516,959382179619569716),(530,633901768398830472286380916744),(531,224858517356590),(533,4612068861781056102408),(534,9445746396066468855963),(536,122408425186410819356295234),(538,9408852908469007302810),(545,3657466507238176405808966495660835705779855381),(555,9335160511064878801074),(556,7969952822024226373684),(558,123705326370868),(561,1148541614735728785),(565,16912449632),(575,1139528917520195732),(579,436899197472710678),(581,76170591776987287626883228),(589,423332035787267096031237719812147538812953),(590,63473212974265539158703144723340951583),(593,14056914436754229215254),(595,2150173131189928875084353894891550),(596,9371513490829948035097),(604,5755766986105516425241),(607,1491011),(608,12987079838376689000521),(609,100065759912069),(611,959382182505422900),(614,68010047175511386971357332),(617,9297848144166682435708),(619,9298127371192272715900),(621,4990007617582793082260205609492505),(622,841831266642862133021270769670),(627,1441221703438245905),(629,76166901811098022033301529),(632,99137525667156483243540521),(636,950360687451996212),(638,250093207855174734044836995108),(645,123622995615123215393153049),(646,117110337593396),(647,76772397923236444388106281),(648,1396149973305188390),(652,5608382224286366793752),(661,563003285506957337),(664,139654017433774),(666,138548666081304),(668,9445746394417000456352),(671,15237582630762551107615),(672,8117540287063797629060),(676,4686022494356817502249),(680,1927607717301207090),(682,77380366119803307468947508),(692,139102583947364),(695,4685936895723636596744),(696,144294679154210597713272559296924237373461),(701,1153056759033831476),(702,10920936384940078211079),(705,139103322169557),(707,767554863178799545422083964932),(708,29319919473868719998050326),(709,123709487783988),(710,1032497607963850357529677168692),(711,30528992813382848521510932),(715,2150190453584401416457259327856658),(716,15385147562958632165449),(728,972894627433701508),(732,9445705833429024800820),(735,1153061708313116862),(736,100062403944471),(739,1148557009711014095),(748,122060220833942),(750,8117540287063797243956),(751,118211794739221),(753,1823994134176776196),(757,38388006954235494054682697),(759,1783634368037355566),(760,3449175),(761,1013428127953821748),(762,3547445),(763,262462330902642123870004674578),(765,1008876141962518583),(766,1261038134314082312),(767,3579082725447514112020),(768,8782597832933994735695980168290329),(769,963886874261528601),(770,15385039471619370197028),(773,2629913),(775,3514649),(776,3547417),(779,1396185709043703846),(780,3350811),(781,14647012049144898576388),(782,3984960646211910934569),(783,3547423),(786,51509735027119074550280006382401929220),(787,116558702215221),(790,3547433),(791,9335047913376739655733),(792,67703646360091814625878041),(793,3547447),(794,13134644785966536564809),(796,1783483730447679532),(800,14942340130748496445506),(801,120960709206164),(802,1010196854899879905402200621122),(804,4685909891718528278553),(805,391842307055493139),(806,886396201694690895436865437737),(807,8117288054694178070661),(809,14130777965446639697951),(812,38387453520386983046062118),(813,4575283464424351211566),(820,3547457),(821,609133602681357536392912240786),(823,139103321694310),(826,1013430876934217873),(827,30528070408622419048865812),(828,1860056471401062422),(829,3318109),(830,21103644603738430964414112925221240876),(833,3449161),(834,3481929),(835,3514697),(840,968391030155190406),(843,140751783796788),(846,74357756449884806372278406),(847,4685689184548448026632),(849,38387195238940657974698025),(851,14093884496543895789647),(855,1032519373351505834276999733268),(859,63473212927221098099327446318045315116),(862,12101528027100852330564),(868,3514721),(872,1265581320588156950),(873,279245718563242001),(874,3481957),(877,1585320401323089951),(879,3449191),(880,3481959),(883,101167016222772),(884,1135030266232430748),(890,3800421132487614603289),(891,972894631594598548),(897,139102919524565),(900,16912711733),(903,122060220833998),(904,1139528367697477686),(905,10469802037),(906,3579082725450735730696),(909,1396163716932059167),(934,108210962383546307593183300),(951,180324806451241),(965,12544348975607361216585),(968,255046176679795871702692831273),(982,12618144960200965808201),(985,1148536116775346326),(987,7969961830873688367239),(989,1878069770868924493),(990,4685896367176019271718),(998,1148541614467752086),(1006,14942245541958624911366),(1007,11474370266437979136041),(1008,38387453520386983515840553),(1010,140204712829085),(1015,8302025743299115630788),(1023,1333121018059104264),(1028,139646433140805),(1039,74357129233564152391909510),(1040,139650191056927),(1048,13134536697925339521029),(1054,139653010940109),(1056,9445746396616225120463),(1058,1878056575655616589),(1060,12214403135),(1067,1153060608667197597),(1069,140204712845519),(1097,250090185208498719256916205588),(1110,12101519029247312207942),(1114,12618036868861838114889),(1118,6896281736338326593711902633959430),(1119,1720444885033271358),(1122,119996218156275477900419097),(1123,968375087236694163),(1124,3416421),(1125,15385071001762416369684),(1126,3468379737509561810952),(1130,3383639),(1132,3383607),(1133,3800308532600855928854),(1134,2287643992258225815572),(1135,382836208453279769),(1137,3416445),(1138,983009019209995691254937231378),(1139,4612235513113774637133),(1141,9445746397711776751709),(1143,1153061708313116883),(1145,3468379745755899019284),(1147,1819524075560099884),(1149,1860039978256883743),(1150,3468379729263627280404),(1155,3383679),(1159,1612349146651205702),(1160,119302649348120),(1161,119303454654488),(1163,31133566520768538924982345),(1164,1153040264211710024),(1166,140754603188444),(1169,210562987049040),(1170,10330568534579856269337),(1173,3416405),(1175,2892097),(1178,2515281262251981731508037960089628),(1180,29319845718411576177057817),(1181,1720444884831944759),(1183,9445746396615687774361),(1187,1139529467276009619),(1188,11363649242107862130708),(1192,262470492037476332793191841836),(1193,140752589611192),(1194,9408852906269715611783),(1200,1724930340168548422),(1201,9335025395928627650708),(1203,3416373),(1205,140754468577437),(1211,3579082728199984545812),(1213,3514709),(1214,9297843613625530097688),(1216,140754468700269),(1217,3383655),(1219,1720444883154198590),(1220,9372080965826292457557),(1223,1261089810957910024),(1225,9371513496330056687701),(1226,1013431976714764495),(1228,954864831465685016),(1229,101708449873944),(1230,954864831465701400),(1231,1396185707164614694),(1233,279249567927812104),(1234,175930383663135),(1235,3579091732649990455304),(1236,58488607987598038720321357927275839532),(1237,3579091732649990471688),(1238,9113259066101432918041),(1239,38387896201690914952200230),(1240,83572547723273),(1241,1531277205727518788),(1248,175930383720496),(1250,11437445230550093045801),(1251,13134536697924198768681),(1252,4686022487209388245054),(1253,1544782504635187231),(1254,534854480019500388186961190964),(1255,77380587633854579246276632),(1256,228704928907356),(1257,3514711),(1258,1135007170179334231),(1261,10920927384338698674214),(1265,1396185707164639270),(1266,1531278304836354068),(1269,1013431426489106504),(1273,3579091739247865643028),(1275,1013430876934693071),(1276,12544240884268099321929),(1279,1787965337157812228),(1280,255046176679795866753950859272),(1283,1531274456545517588),(1287,4501446954581060010003),(1290,999917329071923353),(1291,100061262946358),(1299,17248010364),(1301,1139534415614607388),(1305,222108462727197),(1306,14647106643980540108804),(1316,3579082725447514095624),(1318,93695551328666361425813529),(1319,1720444882952634419),(1322,2287643984011888607240),(1325,117658214178902),(1326,123314344747336099095494722),(1328,3481897),(1329,13209454080476299665487),(1332,108202661339699891323461673),(1334,37782068178760806374227988),(1335,3394583760612538630164),(1338,196264503443464),(1339,1396146123605008409),(1344,100061396803607),(1346,1002816059322052934992117514246),(1352,47833587851287),(1354,89464237222577360865640473),(1356,954848893111279751),(1357,13134536697924534214661),(1359,2924825),(1360,141301472264276),(1362,572004987136565279),(1363,1396146124611698719),(1364,3579082729298824781846),(1367,4686035992509906731039),(1368,945888953394594157173219557438),(1369,1720444885033271351),(1370,14093884498192760496183),(1373,972895731307806868),(1374,262474421489161483201370275844),(1375,1396172513025081391),(1376,4685720713594532995080),(1377,10920801280799883444249),(1378,6715317487940734992405),(1380,3137895),(1381,1153056759638302904),(1382,9445746396616224612497),(1386,79167588868105),(1388,423386198627786759),(1393,32644723813290777401393160),(1394,314470321470415540720478142508),(1402,9445746394417134690464),(1406,7969822190145161576581),(1409,3689785714489139281975),(1413,117661972086867),(1415,1396163716931960863),(1416,13134545706772720951337),(1417,9408852906269715513494),(1418,12101501001654058950673),(1419,4685864846374794895368),(1421,572017632124321840),(1423,9408852906269715611798),(1425,3800421130838347161625),(1428,4686035992509906411545),(1431,1720444885033402430),(1433,100066028134454),(1434,138550680191030),(1435,16912711782),(1436,10470006856),(1437,16912711752),(1438,4686035998008270356542),(1440,138546787295301),(1441,14093884498192089202719),(1443,139103322153144),(1445,3394583752915957235732),(1446,3394583752915957219336),(1451,140751918506168),(1456,14647012062339038109700),(1459,13208364209366676987945),(1464,4686035992509906747417),(1471,572010485097603134),(1472,12544240884268098854917),(1475,1585336894333083677),(1476,1585336894333083733),(1478,7748194942240954539450896461873196),(1479,140751918268569),(1482,140754468700347),(1484,13208332683067693391913),(1487,684593876161511445),(1490,572010484359102495),(1494,99135643833552435346219033),(1495,31133418946813199999639560),(1498,1261048030589820950),(1499,74356907868128918732193926),(1505,208915598762076),(1507,12618036865012607426579),(1512,7969822186296534294537),(1516,25390246441303524251942918),(1520,1148557008100319422),(1521,1008859096780447783),(1525,140751784042649),(1527,8153897781426362400790),(1528,7969822190145161560199),(1532,1603340847884836932),(1535,1603336998922854436),(1541,1585320400316342301),(1542,1010191112170163810792387452994),(1547,108312969494662),(1549,37480722203628425615786021),(1553,17114833116),(1554,990910679573217413),(1555,1771072098453726330888),(1556,14094897809208564785231),(1557,175925551816745),(1558,14906410421715883859997),(1559,12618036865013211799574),(1560,1333105624627838993),(1563,1603411766384828452),(1567,972894631594459268),(1569,436899747228737567),(1572,194065480204296),(1574,1819512527466668073),(1575,17114833069),(1578,175930383654953),(1582,2951807851951399550984),(1584,12618036868861837647879),(1585,31133566403654604560826376),(1592,12544240884268099248148),(1593,1603340847884836900),(1595,563003285842878486),(1599,13826056359),(1602,175925551824927),(1607,4686036005155297280085),(1608,3579082729299630284831),(1611,2515281262251981731506388558430236),(1612,13134536697925339783204),(1613,1261037035473543173),(1616,9076770979996205965462),(1617,139652338819167),(1620,5152341173534926822957440892027030),(1624,215421516141055859897210675204),(1625,981897982155882520),(1626,175926021529617),(1629,1720444884832075831),(1630,15089733919008555704326),(1633,7932955736241568268438),(1634,122060220833927),(1636,99135717629532080812924953),(1637,15237582618667453587487),(1642,9335025395928627650713),(1643,1139528917520195737),(1644,140754468700371),(1645,1153061707239252158),(1646,1130525566757953671),(1647,28412044404934394966654998),(1650,2695489),(1651,4685968444013859700798),(1652,990910129816969369),(1655,32038969397186930246066182),(1656,9371617095063800545304),(1658,7969880750134456926341),(1659,65289927187904617560219783),(1662,139102516600985),(1665,633902378469631560945920024617),(1670,15101255864),(1671,11437553330685045162015),(1673,1261055726500126728),(1675,193520556818509),(1676,31133418915280303409061913),(1677,1585336894333091871),(1680,139102718189752),(1682,140754603188429),(1683,119311306506264),(1686,119302783664152),(1689,1144037465621504206),(1691,140202833797304),(1694,140204713033950),(1696,16576921702),(1699,9335047910074916995096),(1701,124833028351988749761298454),(1708,119687567288493311217205314),(1712,119688268305299409180672066),(1719,31133566511758590756855849),(1722,1139532208471277596),(1726,124826276812127629019258942),(1727,2150190453584401461496005454520324),(1728,1139532208202645557),(1730,119688342114800850189107244),(1731,107598198429891477224464425),(1742,1819512527802261548),(1744,222108462784558),(1746,15385039471619370270793),(1748,7969822190145161560087),(1751,12617964804669790478343),(1753,1603338098971279396),(1754,684602124646391829),(1763,9371648620262064889941),(1767,170158797617892902265995985950585531850773),(1768,15385048483766427336781),(1775,702645110458007573),(1776,8264843990133075779605),(1779,1720444885033271343),(1782,31133529640791190387966025),(1791,609126650177158998776142250116),(1793,108202661326193491427246103),(1795,2535563671855448907461402672087084),(1798,5756068766866458976280),(1801,2150175606465360032561456377667590),(1806,11437553339481138307113),(1812,12581165902558564524052),(1814,140754468700379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf542a7854b07d9 0x243a09dc19f1c52 0x1340ea42a78a4a 0x136340862b00d2) (w 0x332034c5c512d5 0x2e00a80110016 0x17540ce8af5011a 0x10444fb40158822)) (q (w 0xbc61e187ee833b 0x332187ca910eb1 0x54c0a78cf70192 0x43a064cafd023a) (w 0x16cc2ba414f859a 0xa642028c7f0512 0x2162b0811d010a 0x232453086e10045))) (q (q (w 0x54e328865512ce 0x15741e380d70199 0x8c65db82308513 0x15520b5c10102d5) (w 0x1bda18bc57b01be 0xa2606f82950512 0xcb66ff87b70199 0xde073803704dd)) (q (w 0x3312137c29d1a41 0xf0c2b181211952 0x38c066432f8e06 0x8c2071c47f128e) (w 0x8ac0e342318786 0x96408f88c7051a 0x8ae2fd8828823f 0xbb4372862d13b5)))) (q (q (q (w 0x9660dd879114d2 0x260c343874d0189 0x1b3c36b88c9009a 0xc2406080ad08a2) (w 0x65c1258d6f1b0e 0x96441481dd10e2 0x21840958891033e 0x2b644784e5000e)) (q (w 0x11543c183f104a9 0x77444a88711ade 0x1c44787d3049e 0x306056811310c2) (w 0xeac41884551961 0x13941258d6f05fa 0x29a436e88c91256 0x31402b8870818b))) (q (q (w 0x210c05680c11052 0x22344308007111e 0xedc55787a480af 0xc7c08888710496) (w 0x15c44b888f10c2 0x15e02b88970456 0x2b644782591119 0xadc44a8cfd077d)) (q (w 0x15c43080ad1052 0x144202bc3e9000e 0x2b611c8c4d1b3a 0x3061688527165d) (w 0x306a062c48f18c1 0x13941c68db30e9a 0x11c4230800a83bb 0xa360c482e08457))))) (q (q (q (q (w 0x1372198c8c90719 0x255440f43338382 0x1da219cc5670962 0x20ca19ec87b09d6) (w 0x137a1a3c8a70dea 0x2a1a4c45f095a 0x14e4005434b8752 0xd3e57a800a869b)) (q (w 0x102c57a81950699 0x15e02b887e832b 0x16fc2ac8cdd0d39 0x8aa1a6c5670b7a) (w 0x3321a9c91d0b8e 0x260098009001e 0x3e2b385cd06a5 0xb82009c96b0015))) (q (q (w 0x2c2d084b50a3e 0x1a42e2885b1a8e 0xa32170c7530ed2 0x1a400584b508d2) (w 0x2a034c5c510b6 0x15c3af428d896a 0xd4e1d7800a80af 0x1714692818d0015)) (q (w 0xb2c3d4418d90b6 0x21e174808686af 0x2f8442d8d250519 0x1a43c2428d8b8a) (w 0x15419a42e9913e 0x2a02ac40f01be 0xddc005433588ca 0x1f603e873286b7)))) (q (q (q (w 0x1e0a1afc37f0015 0xadc15a889519ae 0x5d404c815a86c3 0x371c43e409982ee) (w 0x141465d817282b7 0x361c45041758a12 0x293a0bbc86d1152 0x2972161c2430586)) (q (w 0x9dc1a2437384ee 0x18121c1c489073e 0xb7c4a84389833e 0x11f400542df95ca) (w 0xe8608e87488717 0xacc4b5835b12a1 0x3ac10982ad1c5a 0x187c04c435b8012))) (q (q (w 0xb7c58d87250432 0x339a04cc1db0a4e 0x76e249839b0a4a 0x1b943928c2914c5) (w 0x5cc1ad42198d9a 0x101c107823085bf 0x19ec6268ba4841f 0xe9664b845b0736)) (q (w 0xe9449a8363134d 0x19a4308814886c7 0x1c9407b80f1074b 0x15fc2118987040e) (w 0xb4c15681db06c6 0x322078c49700ee 0x722064c4150532 0xe541f7840d184a)))))) (q (q (q (q (q (w 0x7260048c230786 0x10e4224835b0f0d 0x228c2e784451096 0x229c0e48875086e) (w 0x72615b84bd086e 0x134c0a6864f09ad 0x45c17d874302f2 0x53620a80a310d6)) (q (w 0x6dc2fa821912a1 0x7e461381ef0186 0x16b2061cae5033e 0xbb421888cb0e3a) (w 0x30c11b8c4d03fe 0x30e15982ad15ca 0x1844333821906e5 0x308c43e41ef8c1e))) (q (q (w 0x16d445941f990f6 0x90c4b5855f1986 0xba4450420787ca 0x17c1808315040e) (w 0x36400b829d0242 0x3445ab83030146 0xfbc2068643184a 0x289c0fc83c3072a)) (q (w 0x7e600481610ac6 0x5843ad80f10f41 0x3c642e883b10ee 0x187416a83670cb5) (w 0x3c40958b8f133a 0x2a84075821303f2 0x10dc051864310f6 0x28c32188730012)))) (q (q (q (w 0x241c16140f1886e 0x2c44090805f0d9e 0xc0c00b883307ca 0x3094068814f090a) (w 0xf0c1ca83ef081a 0x242b1887b0ed2 0x38c197826e80bf 0x1dc18983e481a3)) (q (w 0x52464d81390492 0x67c2be82770ce6 0x5d431586090cc6 0x17c2e786af0e3a) (w 0x7240fc83e901e2 0x48621b8007056e 0x1d6a071c32f01c5 0x3461f48d2d01a2))) (q (q (w 0x344090876f106d 0x17c2e786af0d02 0x10dc0fc85a3097a 0x72400382b701e2) (w 0x20943288e1c80bf 0x21ec55080510d5e 0x10dc0fc805f19d2 0x1c15b81c901e2)) (q (w 0x38e20680e280bf 0x3c6137840d10e5 0x227c07880e310e5 0x7240fc85a3097a) (w 0x17c21b8007056e 0x3c4674887281e3 0x83a02fc43700be 0xf0c2068643184a))))) (q (q (q (q (w 0x10dc078c6270ac6 0x28c2c783f68243 0x13941f786430606 0x10542e781650c4e) (w 0x17c38981210e12 0x17e0e48007086e 0x1dc09c81ef1141 0x226c42388630ec2)) (q (w 0x48621b8c231b6a 0x52603b81ef0271 0x30a090c121113d 0x53e0cb8759106e) (w 0x1a1c026874d1c25 0x1b3c36b88c91306 0xf4401c87591622 0x9740b9814f0172))) (q (q (w 0x13940cf84450872 0x10dc1f48c230a1e 0xf942a7808a829f 0xcf4435408b833e) (w 0x4861e78121029e 0x10e421b889b06b5 0x97416f414f888a 0xd6a0bac12b0072)) (q (w 0x308c0a78175115e 0x10e421b83e90b9e 0x4840958039088a 0x2d040a6808a829f) (w 0x4840a7889f086e 0xeb40a487468243 0x52622487890ef2 0x1c4c0b2825d0399)))) (q (q (q (w 0x56c1308149082a 0x4840d38c230b9e 0xadc0e4805f079e 0xc5202fc437000e) (w 0xfbc2068c2512d6 0x3682090c5cf0786 0x3ac109812110ee 0x223a090c0090b9e)) (q (w 0x19ec09041498cde 0x17c21b85910682 0x2341a9412182c2 0x6742ea893f029b) (w 0x56e15b846a829f 0x2232090c05f0242 0x5d643080070506 0x1c414825d1119))) (q (q (w 0x5d43af841502ca 0x173c6118149112e 0x6741de80128393 0x10dc009c5cf0392) (w 0x47a090c12100be 0x56a006c563001a 0x1d7a08fc05f0242 0x74005412182ea)) (q (w 0x5d61de819d003b 0x486090843708d6 0x5320e4c4550971 0x172c25884d9132a) (w 0x7243a3414d8822 0x3c4003812108aa 0x3c608f805f086e 0x1c22090c36110e1))))))) (q (q (q (q (q (q (w 0x486090817582ea 0x2fc43081971119 0x5d20e4c783000e 0x3c409081c9086e) (w 0x17e02f8437023e 0x83416d88410015 0x43c41240f18ba6 0x43e696887510e6)) (q (w 0x21d208fc9810c39 0x1d6a090c8a7088e 0x1dc53a417592fa 0x262443e41c99622) (w 0xe6c49186a6839b 0x7e6706875a83df 0x81e23c84670015 0x1b0c00f892b0139))) (q (q (w 0x8541cf8262803f 0x261c4e084cb0982 0x241c33386cd13c6 0x181c307861111b2) (w 0x281c4a4409d859a 0x346a106c9671256 0x3dc1d2420f9892 0x84e68d820f0d9a)) (q (w 0xfe210ac4b719b5 0x2402c42198012 0x3ae00480ea80b3 0xe52124c009049d) (w 0x240fa424f8012 0x1e6004807883eb 0x1a212ec00905ed 0x2419640698012)))) (q (q (q (w 0x2600482e084c3 0xb744e2835d0cad 0xe7c4d48bf884c7 0x25dc03d86d50d86) (w 0xc240d186a11256 0x1af203dc12718e2 0xf2c03c41a38736 0x12419940798482)) (q (w 0x12616689e303b6 0x1b0c293806312a1 0xacc15681db0a8e 0x9cc5bf84c503ee) (w 0x7a031c49705a6 0x24ac024813900ce 0x1b3436186330c22 0x7e03185ff0996))) (q (q (w 0x1260db819303ad 0x21aa033c60b0705 0x1a7c3d24193856e 0x1ecc04241b781de) (w 0x2161e18415023a 0x229a0ebc0511049 0x2e240614241856e 0x22c10683650d86)) (q (w 0x177c33b408b8276 0x67c122807718c6 0x226414188748187 0x35fc5308a948277) (w 0x19dc18681fb0c1a 0x67c0e48c270272 0x1a9426e41c980ee 0x22341418870841b))))) (q (q (q (q (w 0xb0e141882a84ef 0x1eca16ac85b06bd 0xf0c61f82330986 0x209216dc40d00a6) (w 0x72443942c38586 0xa1c3d942df9076 0x8562e48b57042a 0x17642f184850295)) (q (w 0x4e407780f300da 0x22ac166809d11ba 0xadc12281ab1166 0x52e15b883280db) (w 0x2dfc0ed850b1819 0x2e4166809d003e 0x12fc43d88b31156 0x18c3d7401f84ea))) (q (q (w 0x1fc0338138813b 0x1eba033c39b00ee 0xb8603380a70426 0x19e03b80671491) (w 0xadc42a887b0172 0x149c0df865885d3 0xf0405385e31b42 0x22ac12281ab00da)) (q (w 0x90425f889f1066 0x2e403d406d856e 0x1ee45188771136 0x7e15b801f0481) (w 0x1dc10782b50ed9 0x38c11880ef0212 0x1c2b1826f065e 0x42620684bd00be)))) (q (q (q (w 0xadc26d885505c1 0x17c03b806d03d2 0x64c20683c30ac6 0x9a2036c0070212) (w 0xad441a878f01c6 0x22a443688a10186 0x1b625e800700da 0xb3403380b9021d)) (q (w 0x12fc13782c300f6 0x1ee2c8805f07d2 0x2e405382130f41 0x211a033c07700ce) (w 0x7a4033883b0506 0x1b402f800700f6 0x217405c808a80cf 0x20dc433886510c6))) (q (q (w 0x17c003859100ce 0x5cc174406780da 0xfa40338193003e 0x7e036805f000e) (w 0x21b443e82831141 0x7e003806d003e 0x1e0a033c1490551 0x9bc15a858301c6)) (q (w 0xbfc414406d881a 0x1b40ad407b853a 0x160c0ad406d803e 0x1e146ba80128117) (w 0x72009c873056a 0xa0c15a8a2b1082 0x9dc208808d0026 0x12e2009c5cf000e)))))) (q (q (q (q (q (w 0xecc114801d856a 0x1aba061c4110b9e 0x8ec0ec862b1b02 0x2e406189b10e66) (w 0x2184431885d033e 0x56c2e780070026 0x712009c01f00da 0x12f41e7801301a2)) (q (w 0x1b66508232803f 0x7e009801f0a69 0x4c00f808b0ebd 0x49c0318b9e803f) (w 0x1d6c3b187650072 0x5f41a7408b8eb2 0x2342ea81c50642 0x1c9c045875f0822))) (q (q (w 0x361c36c862d1862 0x1d840cf801f0eb6 0x4c3b187590ed6 0x64a009c05f000e) (w 0x210c0e4401f80fe 0x7c4468861111e 0xce411984850146 0x9d410a81730e1e)) (q (w 0x14c003829d05aa 0xfa41e1840d16ae 0x2c45a5401f8b92 0x20b443a80b90612) (w 0x1892045c8651132 0x4f435280f30c66 0x1eac0d58c710782 0x91446f879f0f4e)))) (q (q (q (w 0xac462640b18172 0x308c42d862e8187 0x2c4161882281a3 0x172425f808b01a2) (w 0x17c0098007003e 0x217416f88748117 0x1a40b98041003a 0x7c1f4808b04ea)) (q (w 0x7602f8013000e 0x740c9852b0679 0x4c00f83e9000e 0x9dc430401d80be) (w 0x6bc1ba82108083 0x14b429b80050022 0x156447782c50a66 0x9741438b1f1626))) (q (q (w 0x12c41a68575053a 0x104208808d029a 0x17c00f801d000e 0x4600985c90ac6) (w 0x103402982d50a69 0xa7c15b8008803b 0xe241d686d90dba 0x1c3b081971b0e)) (q (w 0x1d6c3ac87630eca 0x17c0098011003a 0x20f469985408013 0x1a4450a8ca1000a) (w 0x47420a85630786 0x22cc455809c8023 0x4e453886b10f6 0xad4370864d0f09))))) (q (q (q (q (w 0x271432a82b3055a 0xaa41fb801d859a 0x6ec05d8aa6803f 0x20d43d888a10f1e) (w 0x33545f5801f1152 0x7e1e184150b9e 0x52c15b82630f5d 0x7c00882690482)) (q (w 0x2742008c007097a 0x1ea444c84970712 0x1e9a00fc86510ea 0x8c431887300c6) (w 0x259c4648a610dc2 0xc432886550a0a 0x1e62018c2cd138a 0x5cc411882500c6))) (q (q (w 0x91a00fc01f0062 0x20d43d888a11042 0x59400f88a910fa 0xe420a83e90b9e) (w 0x7e00880070256 0x4ac01c82b70025 0x1b2008c01f0022 0x65417f813f0286)) (q (w 0x10542b1808d0baa 0x53a009c3610786 0x8c446871308ea 0x259c4648a610dc2) (w 0xb344e286510caa 0x5fc0fe822a803f 0x18b46188731159a 0x20ac0cf8d870db2)))) (q (q (q (w 0x7c4148823104a 0x10542e7816500ce 0x1c008801302b6 0x27c57e8016803f) (w 0x5fc08e82990192 0x30c414f8745106a 0x1b3c0cf862d1306 0x225c0bb88a10db2)) (q (w 0x22a4457886d10fa 0x440038013003e 0x2a9a008c117082a 0x6ec3d7889f02a6) (w 0x9040a58013856e 0x14c04282d5000e 0x308a00fc4150022 0x2f4120885b0716))) (q (q (w 0x219443a8899032e 0x44003801f00a6 0x34940054023882a 0x4c02985c910b6) (w 0x8c20a8011000e 0x5c442d805c8027 0x5c1ac80810016 0x68c4d9811b068a)) (q (w 0x1a044bd818700f2 0xe2436b804d02f2 0x67c05180450e62 0x65c11f8a171b0e) (w 0xe42b188231056 0x12f402981170256 0x8c20a8011000e 0x4c0eb83e902e6)))))))) (q (q (q (q (q (q (q (w 0x10540b24013803e 0x14c16a815a802f 0x2fc3c1401f882a 0x2234438847d032e) (w 0x308c007800b10c2 0x1c00f805310b6 0x5c009815b082a 0x17c00480110b92)) (q (w 0xd1465e807e8013 0x1ac2007c39f126a 0x3d400787ad074a 0x123c56c88cd1356) (w 0x1dc032831f0496 0x345c5ec8b108023 0x1ac436686d9018a 0x29c05c819f0406))) (q (q (w 0x5e4b085a68027 0x7e03a83a3175d 0x3582011c2b70495 0x1eb41854031946a) (w 0xedc152838107a6 0x2fac0284041863e 0x136000875c808b 0x352028c1551111)) (q (w 0x3ec3d4405391aa 0x112c1cf871480bb 0x18e12280dc80bf 0x1d6a032c6db0f51) (w 0x124c0f7406983ae 0x2415b805080db 0xad43f2878680f3 0x2445383851152)))) (q (q (q (w 0x2474296833480ff 0x328a040c37f1a7a 0xadc00840858012 0xad4324882d105e) (w 0x19c1204011897e 0x1e4003801100cf 0x22e58b87988023 0x1dc00886f5063e)) (q (w 0x208a008c00700f2 0x219403c80918122 0x2d1c430409d8022 0x92c235885d013f) (w 0xa74008809d056e 0x1fa008c0790256 0x1e6203fc011056e 0x1e403f86f51a32))) (q (q (w 0x2b2c09d409d800e 0x22a46a0888f0b92 0x1ec16140a7800e 0x29c37a88350ac2) (w 0x1e4095829d013a 0x208a008c011000e 0x4403c886302d6 0x3a008c07f000e)) (q (w 0x2ed42c4860700a6 0x17456c82b502de 0x228c24783cf0b22 0x90403c80071096) (w 0x1e9a007c86500ce 0x3c03b831f162e 0xc1a029c079000e 0x27fc66487ad054e))))) (q (q (q (q (w 0x2d434486b10dca 0x7243258203037a 0x1dc029819f1402 0x3c03c831f000e) (w 0x23244e3884680a7 0xbcc17c8cc90d02 0x226a02ec00700f2 0xc7c02e805303e6)) (q (w 0x14e0078079000e 0x11ec32586af0321 0x218c3be819f0026 0x123c029800f0b9e) (w 0x21ac03c8007056a 0x20dc4338053056e 0x15cc0b6400f80a6 0x14c2e7809f10c2))) (q (q (w 0x3e007815b001e 0x3c008800906f5 0x5a007c0790046 0x4e24f8525064a) (w 0xad43c387e50481 0x5e00788a910ea 0x1e12029c00f1141 0xadc15a889f0fca)) (q (w 0x44004837b00a6 0x724325859680a7 0x14c0cf8a0103e6 0x5c18f800700ee) (w 0x34643cd805380f2 0x19c0038079002e 0x5c02e8052802f 0x5c0118078802f)))) (q (q (q (w 0x3e007886d002f 0xad43be87e50325 0x16200bc00f002e 0x308c62782a30a5a) (w 0x172400882b50efe 0xb3a007c017001e 0x2400b800f056e 0x1a2007c0790046)) (q (w 0x3362008c8750d46 0x229c4b185cf08f6 0xaa420d82b701b2 0x30da00bc00f0ec6) (w 0x1b3c3b08857033e 0xad466585cf0e8e 0x3c02687490a6a 0x3352029c0170012))) (q (q (w 0xad43bb847b19b2 0x16620d85cf008a 0x315468b81ff18e5 0x1b04367819f134a) (w 0x332c44f82ad0cc2 0x3c026848f0f5e 0x14c02c82b70012 0x1c00880170d46)) (q (w 0x14e004800f009a 0x11441a82591141 0x22a4004804d144e 0x14c15b800f0ed6) (w 0x108c64b4053800e 0x310c66f86cf17fe 0x1ea42e0837711f6 0xd5c242800b056a)))))) (q (q (q (q (q (w 0x229c1bf80810e06 0x13420d88a30072 0x11441682450012 0x3c3b18899033e) (w 0x1c02985c910ea 0x19e2d880cc80bb 0x17602e85910481 0x5bc356844d0195)) (q (w 0xc7c1f98aa9090e 0x17242c289ce80f3 0x1ee0078535001e 0x13441580630f4d) (w 0x17240228009001e 0x14c003805d00f6 0x20cc3f283f680ff 0x11403f8259056e))) (q (q (w 0x24007804d00f6 0x17400380530b92 0x1a403187a0808b 0x1c02e804500a7) (w 0x116004800f009a 0x1d6202ec9d51165 0x11ec3c24063801e 0x26bc2bb82b50b3a)) (q (w 0x914022886d059a 0x1ee2e780070376 0x21b408f847b0039 0x21400b85cf00f6) (w 0x9d402e8045000e 0x5e0078009009a 0x11400b805900c5 0x5e15b804510d6)))) (q (q (q (w 0xa640c98d031045 0x2464432875910c6 0x244400b85a30b92 0x2174003800f008a) (w 0x5b42354017808a 0x3c02b84170baa 0x5e00b82b70012 0x21d200ec42d0869)) (q (w 0x1c004804d00a6 0x5e00b885d001e 0x13c2022c6c300c9 0x128408181630616) (w 0x22d46178daf090a 0xc7c1db86810d52 0x134011801680a7 0xd2a004c009001e))) (q (q (w 0x1cc320400f875e 0x5e6058b870862 0x1e1a011c4770669 0x129a02cc8a70292) (w 0x92c42e405d86da 0x112c322406390be 0x123414284c880cb 0xfac456407392a2)) (q (w 0xd24005407b9ab2 0x1fe2e681410a72 0xe1a042c0171465 0x15204ec0090b9e) (w 0x15600481130ac6 0x27e00485cf0d2d 0x212053c1250f51 0x241c53086cd0092))))) (q (q (q (q (w 0x181c30686111306 0x219404888608093 0x2463688bb4810b 0x55a058c8d90315) (w 0xbe004802f01a6 0x109a05ac0090221 0x19415886190132 0xb4c139844b0876)) (q (w 0x1ec2032c579092e 0x1e7a04cc1bb03be 0x2e60dd86a31a1e 0x44c0bc8da906a1) (w 0x39405c87630e7a 0x18cc247809b059a 0x26e0048ab50e4a 0x26c59b86a31671))) (q (q (w 0x1bd4053409b8b22 0x2e637a8b3a814f 0x24443b186a300ad 0xc7c03540bb87d2) (w 0x2f646c8d4a80d7 0xd1205fc0930f31 0x17c29380c5884e 0x1dc2f5806d015e)) (q (w 0x22a02fc579063e 0x1b6416831f00ee 0x1bc0ea80250675 0x30b2012c67f0c52) (w 0x8ec148406f802e 0x934125407580ea 0x3260ba85188117 0x5e45f881850199)))) (q (q (q (w 0x1542065c00907e2 0xaec27982d10bee 0x2cf464780a90436 0x15e4247826b01d2) (w 0x142068c009076e 0x128c5e140518496 0x6ec08080970a0a 0x240af40d5888e)) (q (w 0x37600480e481b3 0x39a069c00901a5 0x240f340e38012 0x39e004825081cb) (w 0x97a074c00904a9 0x244cc40f38012 0x40e004826681eb 0x266a084c0090261))) (q (q (w 0x24136410f8012 0x46e00482708223 0xa6a08ec009052d 0x24171411f8012) (w 0x4ee004821e8263 0x78a09ec009064d 0x24063413f8012 0x11e0048046818f)) (q (w 0x63a0a1c0090685 0x2437341498012 0x53e00483868297 0x32c20a9c009071d) (w 0x241c841578012 0x57e004825282b7 0x33c20b2c0090771 0x242f9416b8012))))))) (q (q (q (q (q (q (w 0x5c600483f482db 0x11620bbc0090811 0x244e641798012 0x61600484c682ff) (w 0x11720c3c0090a19 0x2412d418b8012 0xb6004802c831f 0xdaa0c8c00909f1)) (q (w 0x2414a41938012 0x67e004837c832f 0x33a0d1c0090bb9 0x242c640cf8012) (w 0x5a600481688357 0x44a0d7c00905ad 0x241f841138012 0x37e00480de837b))) (q (q (w 0x16e2070c00901c1 0x2404741c58012 0x726004858a811f 0x9e20eac00904f9) (w 0x2414441d78012 0x516004814483b3 0xda0f1c009062d 0x15840d740098012)) (q (w 0x6be3298b42806f 0xc2058c1bb0161 0xb340588041004a 0xedc0dd85790026) (w 0x1ac082810d063e 0x149c29280c48063 0x1e92020c451087e 0x218403b80c583be)))) (q (q (q (w 0x38406641e78376 0x18043ee820c81c3 0x295411c80c301fa 0x30e03b82cd1346) (w 0x181c70384a50cf1 0x17f415881b30472 0x3f607c8ac10d3e 0x3b439282bb0c01)) (q (w 0x10fc22882cd01fa 0xf601e886e81db 0x2492058c3190161 0x62c3ac40fd85ca) (w 0x260c01080bc8367 0xac400c82ee8043 0x36200cc1e5118a 0x66408140bd8146))) (q (q (w 0x7a622380d083cb 0x52e0c3814b0199 0x33606980e30199 0x4ec0cc8437020d) (w 0x23240de81650262 0x4640fd813e81a7 0x194438e8abf134a 0x23c06982430cc6)) (q (w 0xb340ed8065033e 0x892047c1610612 0x1ef409f8239040a 0x6ec0ed852700ca) (w 0x19624b82cd0fc2 0x9cc36185471b49 0x339458a40d39a36 0x3744320410789ce))))) (q (q (q (q (w 0x131451985470d86 0x11241668b7f1392 0x374431986168233 0x5c21886cd0d86) (w 0x76c29381191466 0x5e16687e10376 0x28208cc0a301d1 0x33c07040a18386)) (q (w 0xc444f28830819f 0x260c34281dc81c3 0x326064819e8277 0x36209fca9f1931) (w 0x27241608149019e 0xcc2067c0e50af2 0x93a0b2c71d0b26 0x37461f41878916))) (q (q (w 0x1d1a0e1c3c3081a 0x11c0cf81db857a 0xb615e802c83bb 0x1c02380550eb1) (w 0x5e408984c283df 0x70c1c980091942 0x10341e1856301ba 0x54c3748d3282f3)) (q (w 0x26004826082a7 0x70e206856301ca 0x168c0c3815303b9 0x30941b741dd800e) (w 0x7ce20683c307de 0x2364364866100dd 0x328407782810cae 0xb340dd81f30046)))) (q (q (q (w 0x1d943b187470b9e 0x5a402384bf021e 0x15420683c30ac6 0x1c0bc81dd04ae) (w 0x8e0f7840d0ac6 0x3bc18c82650501 0x1560dd840307fe 0xb3446d8bd10add)) (q (w 0x1bc074882280df 0x6f406587330476 0x44c04e81171676 0x21940238759082a) (w 0x1943a4406f800e 0x1d8c0b087650ec2 0x1d1a032c007008e 0x1d943b18065002e))) (q (q (w 0x12fc3a980f50ec2 0x1c0b48113008e 0x1caa07ac06f0046 0x141439d8735011e) (w 0xe40dd854902f6 0x15e420a81170196 0x4ac0a785cf033e 0xc24083408f859a)) (q (w 0x23c44c88750e7a 0x23e20a81170196 0x23c0348447017d 0x4ac0a785cf033e) (w 0x23e00381bd01d2 0x1c023803900c9 0x49c21b818880cb 0x3cc0518199035a)))))) (q (q (q (q (q (w 0x3242e780e90222 0x1d843b180650ea6 0x23c00380470eb6 0x196011806f01ea) (w 0x69c15e80930ed9 0x4ac0a785cf033e 0x47454c81c6811f 0x34c1d0818f01d2)) (q (w 0x1d1c22480170ea6 0x1d6c3b087650ec6 0x19404780470072 0x158c003806f01ea) (w 0x1c9449d40178046 0xa0402a8633090a 0x22011c2cd0376 0x20a40728169001a))) (q (q (w 0x32842bc80ef0046 0x68c08f820708d6 0x13942b183c3081a 0x1c00b888f111a) (w 0x32c0bd87388013 0x218408b82d30376 0x6f407487a51052 0x5c44784150226)) (q (w 0x79c4144023800e 0x8c3af888f02d2 0x223a032c007002e 0x8c037c75f03ce) (w 0x4fa047c007002e 0x3bc0db81370396 0x1dc44681b1031e 0x2fe1588e068127)))) (q (q (q (w 0x4c433186090031 0xb4c4d18237017e 0xac18e87a50576 0x139444888430126) (w 0xc240038077111e 0x28c2124019911a 0x6444a85cf01d2 0x20a443080770612)) (q (w 0x8c3af8065011e 0x1c446800910e2 0x54c0c34009802e 0x1e0c04e802c8047) (w 0x1bc015c0170012 0x4ea016c007002e 0x181c306844108a6 0x6409c8065969a))) (q (q (w 0x378418480ab00ee 0x340e1887110c2 0x1d7c016882902d2 0x1c00487830056) (w 0x223c4488843111a 0x6ec5604009802e 0x5e0dd83fc801b 0x443f80470eb9)) (q (w 0x50a000c0070012 0x245c411400981ca 0x34200cc82b105a 0x20bc412882d034a) (w 0x7a4439402b8b22 0x9aa016c89b1132 0x3bc5f7406f8232 0xf9c08d8151076a))))) (q (q (q (q (w 0x7dc1578d84811f 0x18e411b8b1a8127 0x113421e82af15ca 0xae42478093091e) (w 0x2fe16c8de68127 0x150a064c09f0eb1 0x8b411781830052 0x6245ca80eb03ea)) (q (w 0x131426484370732 0xa2c1608d7d0d82 0x1d4c39380e50aca 0x1a8c00f815b021e) (w 0x27c3b087630b9e 0x4247819f0192 0x2440424029800e 0x424782750202))) (q (q (w 0x21ac68c81d4810b 0x24a048c8a71066 0x12454288e511ee 0x1dc56c80a50572) (w 0x208c417882d0eee 0x3a2024c48f097e 0x6b4081409382d2 0x5c407183db0312)) (q (w 0x173c0ad80490126 0x401480850122 0x106c05d4029800e 0x1261e780010136) (w 0x20b4065801f0e61 0x23a00fcb331046 0x35c0ec8c170326 0x4f400f80e5032e)))) (q (q (q (w 0x1d1a00fc41b01be 0x1d4c07282bd0286 0x123c024810f003e 0x7e01480070002) (w 0x208c417805f1059 0x17a024c223097e 0x1df43bc87870f12 0x1240b48009057a)) (q (w 0xa40038001003e 0x4437a8824803f 0x14443a806306f6 0xac4039402987d2) (w 0x1c8c2f886df0d92 0x33c21d8b8d0e3e 0x21dc41d88750efe 0xaec05f816900de))) (q (q (w 0xac15e802d11ce 0x15e4000848f0446 0x46008885c8057 0x22c00c810f00dd) (w 0xa40158011088e 0x7c0038001091e 0x6c470188be8023 0x3bc084828f0582)) (q (w 0x260c2b2816901ca 0xa4c4304019920e 0xfa402b888f000e 0x7aa000c0110002) (w 0x6ec431876100ee 0x444080070392 0x5a468640119132 0x444080111056))))))))) (q (q (q (q (q (q (q (w 0x1d8437a88628023 0x44c003882b003f 0x15a45a3889902d2 0x444f801107d2) (w 0x4409287a68053 0x218c01888728057 0x1c20e882b03c6 0x226c423876100b6)) (q (w 0xb644c80010baa 0x21cc1db83290f4d 0x20ac2b281691596 0x42ea85790056) (w 0x460148011005a 0x1332014c1c90001 0x674005402b837a 0xb6046847503c2))) (q (q (w 0x148c2d78ac916cd 0x6042bb823d0a86 0xebc28e84e30412 0x67407584851966) (w 0x1d4c003808d01e2 0x1d8c20885d502e2 0xe5a024c001005a 0xe3404486cf0162)) (q (w 0x166c15585130432 0xf2c0ae859b0a66 0x1540c085590aba 0x8ac1d484af15ea) (w 0x158c2d182e70092 0x5c43a98007011a 0x1d6c3b184e50822 0x401685d50b06)))) (q (q (q (w 0x5f457a833e8093 0x5ec39381db0766 0x6ec166804900e2 0x6cc00387630ea6) (w 0xa42ea841102e2 0xa60088001009a 0x1261e1813d0cd5 0x4bc11b832319dd)) (q (w 0x1b843078ac31732 0x1dc32a865714c2 0x21743bf8a4d0376 0x9d425f887510ee) (w 0x16202fc0f9059a 0x12f43be8077001a 0xae42c340598002 0x232446c80e100c2))) (q (q (w 0x4cc30486071256 0x160c02f80590166 0xb34003802d01f2 0x16600084bd08d6) (w 0x17e09c80ab00c9 0x1dc18487a91bbe 0x1eac2c1879f0f42 0x12f4235812b0eda)) (q (w 0x44003802d00b2 0x425e846b0052 0x17a02cc275097e 0x1ddc5628077142e) (w 0x20b425f8823104a 0xb42c1841102e2 0x12f423585d30022 0x5cc000812b000e))))) (q (q (q (q (w 0x11ac0aa802900b2 0x1272016c001097a 0x238c39285950a2a 0x152432886330082) (w 0x9d425f8579149a 0x1ffc13f4041859a 0x181c242853e80b3 0x28c1b4812f09b2)) (q (w 0x3e417883e1184a 0x17e000840b0786 0xcec2a783790141 0x24ac46c8685022a) (w 0x6e430486070c1a 0x2b0409b800d18ba 0x3618480f900ee 0x18649587bb1179))) (q (q (w 0x219415d82b10081 0x4442e879f10ce 0x18d424e40658052 0x194431988c90e4a) (w 0xaec2728a4d0562 0x12fc43a87a1059a 0x1494061406f84ea 0x1ea407681bb0a92)) (q (w 0x1dc037800d0f56 0xa400884bd00ca 0x413a84bf0af2 0x1c016816d001b) (w 0x15bc3d440658002 0x8d459c807700be 0x82c0f685310a86 0xbc41b880e70abe)))) (q (q (q (w 0x1344267800b0466 0xf0c0ca8049095e 0xa409585a3001a 0x158c13a802d0b22) (w 0x10442ea800712a6 0x1941808001011a 0x1261ce8bac801b 0x199407b868300c2)) (q (w 0xc2465a86d30cc6 0x1a0c02486b680bf 0x19843328221120e 0x8ec0bd8cb51636) (w 0x2e32024c2d30022 0x18621f857902ca 0x172032c17d0105 0x7c402480b7094a))) (q (q (w 0xa400084bd0da6 0x88458d404985a6 0x178c31c8c4d1346 0x17616980f70c36) (w 0x181c49589071561 0xb4c02e81370c12 0x1765a680a9016e 0x2c24282bf0e61)) (q (w 0x11440ce80610092 0x2340b98437087e 0x1e6415d882d097e 0x209401680070022) (w 0x17540b8882302da 0x12600680010822 0x1740be84850029 0x12402f82b10e62)))))) (q (q (q (q (q (w 0x5cc0b688250612 0x1e6415d82d3097e 0x208c03b802d0022 0x1c014800d02e2) (w 0x2cd400084110baa 0x420885d502e2 0x36006802d0b22 0x1cdc20b846f0ce9)) (q (w 0x236c020823b10de 0x415880070576 0x221401680290022 0x10c16e800d1106) (w 0x343d18029104e 0x2b2c30180068083 0x1042ea856502d2 0x296c0008029001a))) (q (q (w 0x67a006c00d005a 0x2e0455e4029857a 0xa04328892b1ba2 0x139459181bb141e) (w 0x19f2016c3b70202 0xaec4cf8ab30182 0x18cc46487210c6a 0x1b9436e86e100e2)) (q (w 0x139453481bb0006 0x78c3b187650ea6 0xfa400884170366 0x1c00085d5001a) (w 0xc3884041897e 0x18d433e8ab28007 0x232439082bb133e 0x1b9436e86e10c66)))) (q (q (q (w 0x139453481bb058e 0x15e4006887510ee 0x141400b40498022 0x12455287a90062) (w 0x1c00081b3001a 0x11540158776802f 0x107417e8d6f01de 0x1d4c034882d021e)) (q (w 0x6cc0018071002e 0xfa400880010082 0x5e25f8007001a 0x68449581570755) (w 0x35bc18286dd08aa 0x1e7a018ca6905fa 0x1c443281bb035e 0x29c1668001025a))) (q (q (w 0x10403688228083 0x10600b8007001a 0xe038800300c5 0x126439988eb0059) (w 0x2e41aa86d3090a 0x175442e886510ce 0x15e42c880070002 0xb3400681010022)) (q (w 0x4d410b8570805b 0x228c58588930932 0x1bd402482f506aa 0x12fc0038011005a) (w 0x1040018579002e 0xb6000800d07d2 0x6d410b80131b9d 0x285c1db82fd1ade))))) (q (q (q (q (w 0x20944178823105a 0x1040018579005a 0x341f480110002 0xe00b84bf000e) (w 0x3a434d80a30755 0x244c27282fd0032 0x4400084bd0ec6 0x4e006824b02d2)) (q (w 0x17540b8805b16e2 0xbfc1bd83b70496 0xfa42b2800102d2 0x19fa00bc00d0006) (w 0x139417e8cc90032 0x44184800d0496 0x4c59480170f52 0x17540b8805b000e))) (q (q (w 0xbfc1bd824b076e 0xfa42b2800102d2 0x52a000c00d0006 0xe0b480e50292) (w 0x16dc005815f08ad 0xa342e2885b1a4a 0x23f2006c567031a 0xb2c248893902ce)) (q (w 0x25400d80c68023 0x4447d88fd0c0e 0x802008c1010922 0x5bc3678593037e) (w 0x310c1648c770562 0x4e272810b11f6 0x12440e089cb18c1 0xfc2fe40178022)))) (q (q (q (w 0x124400888fb0c0e 0x66000886c8023 0x6448881450eb1 0x20dc00b879e8037) (w 0x6c4118007008e 0x2200bc86510c2 0x92459d800982d2 0x48a00bc019002e)) (q (w 0x4f41e187cd12aa 0x12c00e402d882e 0x50429c800f13d6 0x1f2007c5cd00fe) (w 0x2cea00ec00715aa 0x1954530801d02fa 0x208c0dd879f161e 0xb442f800f000e))) (q (q (w 0x4ac20b812d10ca 0x75c00b80190036 0x3e42e8019002e 0x4a200bcc2b000d) (w 0x33d43a280cb0046 0x5dc0bf8075000a 0xbc0cf81bb030a 0x27c20d88a90322)) (q (w 0xcc3b5816b0226 0x1c0008835112e 0x142548046800b 0x1c0008835112e) (w 0x400780330206 0x6620d8144800b 0xb6c02680130ec5 0x1d943af87530e92))))))) (q (q (q (q (q (q (w 0x1f940cf80190ec2 0xa2009c03901ba 0x6ec164804d001a 0x1d1c3a483010ec6) (w 0x643b0875f0ea6 0x1400780070026 0x67c00481da8027 0x1400980b50492)) (q (w 0x4437a87a88027 0x20b2008c007008e 0xd1c008882b066e 0x3c03b80471502) (w 0x660038001097e 0x6e4148be30189 0x1c00780770032 0x1400987e50033))) (q (q (w 0x1ddc03c882c803b 0x44242882b0f32 0x3c0238a810102 0x1c00085c5097e) (w 0x1403b80190036 0x1c009801d001e 0x2bc0ac890e8023 0x2f1c3cd81d50f4e)) (q (w 0x2cdc11b8d19063e 0x181c4c188d505de 0x1a1410e860f0cce 0x1dc02381390c1a) (w 0x36405180070002 0x5a400480030582 0x3ec19b400381ca 0x5a44478b5710fe)))) (q (q (q (w 0x210c3d2846b0b92 0x92403b8003111a 0x4c00880070002 0x9ea001c005001e) (w 0x74c2a7819b01b6 0x178c03d80ad116a 0x1a1c4e98025146a 0x1b8c4c186330c5a)) (q (w 0xc7c082810d0dca 0x514696806b14d2 0x20ec43b887d0eb6 0x1c43a81bb10e6) (w 0x1bd402340058002 0x1643a8005000e 0x1a41bd83e9008d 0xc4388005104a))) (q (q (w 0x712001c007001e 0x1dac0b584190baa 0x4001887d0066 0xec0e284c2800b) (w 0x255406680671576 0x13469383c30f9a 0xdc3ad40098b9a 0x18cc58787488023)) (q (w 0x1d8c0dd8a690dca 0x2401b87610ea6 0xc00780050022 0x65c3b54005800e) (w 0x26000887d0066 0x1400481d70021 0x183c4c740058006 0x3e426786570c86))))) (q (q (q (q (w 0x4ac3d8866b14ee 0x20d445481bb082e 0x65400380010786 0x105c254813d1116) (w 0x1dc41a85d5135a 0x5c2004c001000e 0x21f400485d5082e 0x40028003001e)) (q (w 0x6ec03b81de8013 0x209c44187a3000e 0x162008c12b005a 0x298438d854d1536) (w 0x181c30688c911b2 0x22640ef8d130c12 0x1bd445180770f52 0x10c19b4013800e))) (q (q (w 0x20ac0968071105a 0x4ac01680110026 0x400384bf00ee 0x29dc29187de8023) (w 0xb0402a87a111de 0x6ec20884b1069a 0x209401e856109ca 0x3c008887510e6)) (q (w 0xc00485cd000a 0x75c0044005800e 0x34da007c0050006 0x14007837b02d2) (w 0xf3c001c0030012 0x25442cc86c2800b 0xaec1588017010e 0x7444d340098006)))) (q (q (q (w 0x2424a839b09fa 0x1c0278309190a 0xc9424d40098006 0x1c0018b23149a) (w 0xeac3c58442801f 0x1834422892b0d0a 0x1e3a008cc5d0c12 0x2c543a280cb057a)) (q (w 0x202408b81310d02 0x105445981cd10da 0x11c3b5809d0226 0x1c00088a107d2) (w 0x20d2009c0050006 0x1dac0b880770132 0x10440e485d510da 0x44548013112e))) (q (q (w 0x11c3ac4013800e 0x27e200cc00710c2 0x23644c1892b01fe 0xc0dd86610cc6) (w 0x243a4401d800e 0x67c3a98175003a 0x1d7c3b087650ec6 0x141f48019097e)) (q (w 0x11c03b801a803b 0x642b1801d0037 0x1c1f485c9029e 0x2449781ce803b) (w 0x67c3a9874902ea 0x12fc3af87610eca 0x1a004c0050006 0x7424280090036)))))) (q (q (q (q (q (w 0xfa42e4814f0032 0x5d40f281268013 0x1d7c3b087630eb2 0xbaa00cc0050006) (w 0x1dc09c860903ca 0x64023888d10c2 0x3940b480d90146 0x53c00480070006)) (q (w 0xfa418085c9001a 0xb0402a40098026 0x6600385bf11de 0x22640dd80770351) (w 0xdc41588630ec2 0x2d843a3401b800e 0x17bc4188281057a 0x1b3c2398633002e))) (q (q (w 0xd437286610e16 0x148c2968b670042 0x13940dd801900aa 0xc00384370962) (w 0x1cf402f87a8802f 0x1dc215878702fa 0x228c3b188650612 0x1e6200cc0070006)) (q (w 0x1ddc0be873100be 0x208c50b80770856 0x6400b882f021e 0x10dc01b85630036) (w 0x23469b8169097e 0xd34160814d002a 0xc20885cb0962 0xc040068071000e)))) (q (q (q (w 0x21b2004c0130012 0x222c44b89931ade 0xc00488a11152 0x2262006c001000e) (w 0x22343b08881012e 0x1c00480511136 0x35402340138006 0x2c0a00ac003000e)) (q (w 0x144223804d076e 0x1e7a00bc0030012 0x111c64880171ade 0x1440268057076e) (w 0x5e00380030012 0x4c01380150c61 0x2402880170256 0xc0038275097e))) (q (q (w 0x48462187a88027 0x1644009888f1106 0x14001800900a2 0xedc6f688628027) (w 0x4644f940158006 0x35bc411879f0922 0x43c1db8447002a 0x24028804d00ae)) (q (w 0x5600380030026 0x209c41181a51add 0x107c0b8882b1052 0x1442c880150256) (w 0x4c00685c90012 0x3600280070006 0x5a418481ab0089 0x20b443288990242))))) (q (q (q (q (w 0x4c006888f1106 0xc00480510b22 0x9c440400d800a 0xc0038009009a) (w 0x226401b801e8027 0x1c009800d1142 0xac3c740158002 0xbf46b780ef08aa)) (q (w 0xdc20e81130316 0x4006800900a2 0xc200bc0070006 0xc0dd8275097e) (w 0x21240074019800e 0x340d988670f3e 0x5400c8275097e 0xc00480510026))) (q (q (w 0x144184831a801f 0x9d425f8009076e 0x1d8c08088a3002a 0x3c00688a9006e) (w 0x400180070026 0x3f2007c00f10ca 0x1d8443187a701f6 0xedc006882b00b6)) (q (w 0xc003800f0026 0x28c1958052802b 0x10fc0fc80e90e92 0x1d4c3b28d6f086e) (w 0x2402881b3021e 0x3c00b800d0baa 0x1c0018013002a 0xc7c1504005800a)))) (q (q (q (w 0x3942b2816905fa 0x1c41a886d1012 0x2b8a00cc0010006 0xc7c18480770b26) (w 0x139400480511ade 0x1c0098005002a 0x5400b830f0006 0x28c032401b8026)) (q (w 0x51c242800b11e6 0xc231817d02c6 0x10dc05e8a6e8017 0x76001816901ca) (w 0x1ccc11d81e5044d 0x208c00e800b1362 0xedc00685d5001e 0x2e00180070026))) (q (q (w 0x2c3be83cd14d9 0x1400c801b05fa 0x240288015002e 0xc009800f076e) (w 0x3ec0088924800b 0x219418480770f52 0x226445480370ec6 0x4c002884b1146)) (w 0xc006800900a2 0x1000e 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h116 h120 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4032 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u30 (R u21 Z1081 21) 30),Z2218,Z3417⟩,⟨⟨Z284,(R Z4125 u114 114),Z284,Z284⟩,(R (R Z1366 u28 28) u59 59),Z2379,Z3653⟩,⟨Z522,(R u101 (R u65 Z1704 65) 101),Z2700,Z3841⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1969 37),(R u57 Z3118 57),Z3951⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u37 Z2278 37),Z3488⟩,⟨⟨(R u65 Z447 65),(R Z4147 u114 114),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u30 (R u21 Z1455 21) 30),Z2400,Z3712⟩,⟨Z558,Z1774,(R Z2804 u114 114),Z3884⟩,⟨Z899,Z2024,(R (R Z3210 u94 94) u122 122),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1229 u84 84) u96 96),Z2336,Z3557⟩,⟨Z479,Z1553,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨Z602,(R u37 Z1875 37),(R u120 (R u116 Z2903 116) 120),Z3913⟩,⟨Z956,(R u57 Z2083 57),Z3262,Z3991⟩⟩,⟨⟨⟨Z141,(R Z4105 u100 100),Z141,Z141⟩,Z1296,Z2358,Z3614⟩,⟨Z502,Z1592,Z2486,Z3789⟩,⟨Z671,(R u37 Z1909 37),(R u124 (R u121 Z3026 121) 124),(R Z3932 u114 114)⟩,⟨(R u21 Z1057 21),(R Z2166 u122 122),Z3323,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1105 85),Z2222,Z3433⟩,⟨⟨Z336,Z4131,Z336,Z336⟩,Z1388,Z2385,Z3660⟩,⟨Z530,Z1726,(R u37 (R u21 Z2720 21) 37),Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),(R u121 Z3138 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u101 Z2304 101),Z3508⟩,⟨⟨Z463,(R Z4153 u115 115),Z463,Z463⟩,(R u85 Z1484 85),Z2408,Z3718⟩,⟨(R Z564 u79 79),Z1787,(R Z2829 u56 56),Z3896⟩,⟨Z908,(R u120 Z2045 120),(R (R Z3233 u59 59) u64 64),(R (R Z3974 u79 79) u115 115)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4088 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1245 57),Z2342,Z3568⟩,⟨Z486,(R u32 Z1558 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762⟩,⟨Z610,(R u101 Z1890 101),(R u57 Z2925 57),(R Z3919 u79 79)⟩,⟨(R (R Z986 u84 84) u115 115),(R u121 Z2102 121),(R u124 (R u120 Z3295 120) 124),Z3995⟩⟩,⟨⟨⟨Z151,(R Z4109 u100 100),Z151,Z151⟩,Z1328,Z2365,Z3619⟩,⟨Z506,(R (R Z1603 u79 79) u96 96),Z2551,Z3813⟩,⟨Z708,(R u101 Z1932 101),(R u121 Z3038 121),Z3938⟩,⟨(R u85 Z1064 85),Z2170,Z3331,(R Z4017 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1128 u94 94),(R u124 Z2255 124),Z3439⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,Z1392,Z2389,Z3666⟩,⟨Z534,Z1732,(R u101 (R u85 Z2746 85) 101),Z3876⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),Z3158,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1170 85),(R u101 Z2316 101),Z3514⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,(R u32 (R u30 Z1504 30) 32),Z2414,Z3724⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1814 u100 100) u115 115),(R Z2858 u115 115),Z3902⟩,⟨Z936,Z2052,Z3246,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1265 121),Z2346,Z3574⟩,⟨Z492,(R u32 Z1562 32),Z2470,Z3776⟩,⟨Z615,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3923⟩,⟨Z1001,Z2135,(R u124 Z3302 124),Z3999⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,(R (R Z1339 u94 94) u122 122),Z2369,Z3639⟩,⟨Z513,Z1659,(R (R Z2567 u52 52) u58 58),Z3821⟩,⟨(R Z723 u94 94),(R u101 Z1937 101),(R u124 (R u116 Z3096 116) 124),Z3942⟩,⟨(R u85 Z1069 85),(R (R Z2194 u44 44) u59 59),Z3337,(R (R Z4022 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R u21 Z1132 21),Z2262,Z3449⟩,⟨⟨(R u1 Z417 1),(R (R Z4141 u114 114) u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u124 Z1430 124),Z2394,Z3690⟩,⟨Z546,Z1765,(R Z2776 u56 56),Z3880⟩,⟨Z883,Z2011,(R Z3205 u122 122),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1193 32),Z2330,Z3521⟩,⟨Z475,(R u32 (R u30 Z1514 30) 32),(R Z2430 u79 79),Z3746⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1839 u44 44) u52 52),(R u120 (R u116 Z2896 116) 120),Z3909⟩,⟨Z944,(R u57 Z2070 57),Z3258,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1277 121),Z2353,Z3579⟩,⟨Z498,Z1570,Z2482,Z3783⟩,⟨(R Z639 u5 5),Z1905,(R u121 Z2940 121),(R Z3928 u100 100)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3318,(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,Z1358,Z2373,Z3645⟩,⟨Z518,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3830⟩,⟨Z814,(R u37 Z1959 37),(R u57 Z3106 57),Z3947⟩,⟨(R u21 Z1077 21),Z2200,Z3341,(R (R Z4026 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),Z2219,Z3424⟩,⟨⟨Z288,(R Z4126 u115 115),Z288,Z288⟩,(R Z1367 u59 59),Z2380,Z3654⟩,⟨Z525,Z1712,(R u37 (R u21 Z2710 21) 37),Z3854⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1970 37),(R u57 Z3124 57),Z3952⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4053 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),(R u37 Z2285 37),Z3491⟩,⟨⟨Z459,(R Z4148 u115 115),Z459,Z459⟩,(R u30 (R u21 Z1456 21) 30),Z2401,Z3713⟩,⟨(R Z559 u79 79),Z1775,Z2806,Z3885⟩,⟨Z901,Z2029,Z3211,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,Z2339,Z3559⟩,⟨Z480,(R u32 Z1554 32),(R (R Z2457 u16 16) u44 44),Z3759⟩,⟨Z603,(R u37 Z1880 37),(R u120 Z2909 120),Z3916⟩,⟨Z957,(R u121 Z2093 121),(R u124 Z3291 124),Z3992⟩⟩,⟨⟨⟨Z146,(R (R Z4106 u100 100) u114 114),Z146,Z146⟩,(R u30 Z1305 30),Z2359,Z3615⟩,⟨Z503,Z1597,Z2487,Z3791⟩,⟨(R u30 Z677 30),(R u37 Z1910 37),(R u124 (R u121 Z3028 121) 124),(R Z3933 u115 115)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2167 u122 122),Z3325,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4038 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),Z2250,Z3434⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,Z1389,Z2386,Z3661⟩,⟨Z531,Z1727,(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),(R u121 Z3143 121),Z3956⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4057 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R u101 Z2310 101),Z3509⟩,⟨⟨Z466,Z4158,Z466,Z466⟩,(R Z1496 u94 94),Z2409,Z3719⟩,⟨Z565,Z1788,(R Z2830 u56 56),(R Z3897 u79 79)⟩,⟨(R (R Z931 u84 84) u114 114),Z2046,(R (R Z3234 u59 59) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4089 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1248 57),Z2343,Z3569⟩,⟨Z488,(R u32 Z1559 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨Z612,(R u101 Z1891 101),(R u57 Z2926 57),Z3920⟩,⟨Z990,(R u121 Z2106 121),(R u124 Z3296 124),Z3996⟩⟩,⟨⟨⟨Z155,(R Z4112 u100 100),Z155,Z155⟩,(R (R Z1336 u94 94) u122 122),Z2366,Z3620⟩,⟨Z507,(R (R Z1604 u79 79) u96 96),(R (R Z2562 u52 52) u58 58),Z3816⟩,⟨Z710,(R u101 Z1933 101),(R u121 Z3041 121),Z3939⟩,⟨(R u85 Z1065 85),Z2188,Z3333,(R Z4018 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4042 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2256,Z3445⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1393,Z2390,Z3668⟩,⟨Z538,Z1734,Z2753,Z3877⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),(R u30 Z3178 30),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1180,(R u101 Z2317 101),Z3515⟩,⟨⟨Z472,Z4167,Z472,Z472⟩,(R u32 (R u30 Z1511 30) 32),Z2416,Z3733⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1822,(R u120 (R u116 Z2886 116) 120),(R Z3906 u100 100)⟩,⟨Z941,(R u120 Z2057 120),Z3247,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),Z2347,Z3575⟩,⟨Z495,(R u32 Z1563 32),Z2471,Z3778⟩,⟨Z616,(R u101 Z1898 101),(R u121 Z2935 121),Z3924⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),(R u120 Z3304 120),Z4000⟩⟩,⟨⟨⟨Z159,(R Z4116 u114 114),Z159,Z159⟩,(R (R Z1340 u94 94) u122 122),Z2370,Z3641⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2606,Z3823⟩,⟨(R Z747 u16 16),(R u101 Z1938 101),(R u124 (R u116 Z3098 116) 124),(R Z3943 u84 84)⟩,⟨(R u85 Z1073 85),(R (R Z2195 u44 44) u59 59),Z3338,(R Z4023 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u124 Z2265 124),Z3460⟩,⟨⟨(R u1 Z420 1),(R Z4142 u114 114),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u124 Z1436 124),Z2395,Z3707⟩,⟨Z547,Z1770,(R Z2777 u56 56),Z3881⟩,⟨Z896,Z2016,(R (R Z3206 u94 94) u122 122),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4081,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1199 32),Z2332,Z3522⟩,⟨Z476,(R u32 (R u30 Z1515 30) 32),(R Z2432 u79 79),Z3747⟩,⟨Z594,(R (R Z1842 u44 44) u52 52),(R u120 (R u116 Z2897 116) 120),(R Z3910 u114 114)⟩,⟨Z945,(R u57 Z2074 57),Z3259,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2354,Z3601⟩,⟨Z499,Z1571,Z2483,Z3784⟩,⟨(R Z643 u5 5),(R u37 Z1906 37),(R u121 Z2941 121),Z3929⟩,⟨(R u21 Z1044 21),Z2156,Z3319,(R Z4004 u115 115)⟩⟩,⟨⟨⟨Z178,Z4122,Z178,Z178⟩,(R (R Z1363 u28 28) u59 59),Z2374,Z3649⟩,⟨Z519,(R u101 (R u65 Z1692 65) 101),(R Z2617 u52 52),Z3833⟩,⟨Z816,(R u37 Z1960 37),(R u57 Z3111 57),Z3948⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2203,Z3380,(R (R Z4027 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2220,Z3427⟩,⟨⟨(R Z298 u69 69),Z4127,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1370,Z2382,Z3656⟩,⟨Z528,Z1723,(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1972 37),(R u121 Z3132 121),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u37 Z2287 37),Z3501⟩,⟨⟨Z460,(R Z4149 u115 115),Z460,Z460⟩,(R u21 Z1458 21),Z2402,Z3715⟩,⟨(R Z560 u79 79),Z1782,Z2823,Z3886⟩,⟨Z903,(R Z2034 u56 56),Z3231,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1239 57),Z2340,Z3563⟩,⟨Z481,(R u32 Z1556 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩,⟨Z604,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3917⟩,⟨(R (R Z984 u84 84) u115 115),(R u121 Z2096 121),(R u120 Z3292 120),(R Z3993 u100 100)⟩⟩,⟨⟨⟨Z149,(R (R Z4107 u100 100) u115 115),Z149,Z149⟩,(R (R Z1312 u28 28) u58 58),Z2361,Z3616⟩,⟨Z504,(R (R Z1600 u79 79) u96 96),(R u57 Z2490 57),Z3792⟩,⟨(R u30 Z681 30),(R u37 Z1911 37),(R u124 (R u121 Z3029 121) 124),Z3934⟩,⟨(R u85 Z1060 85),(R Z2168 u122 122),Z3327,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u124 Z2252 124),Z3436⟩,⟨⟨Z402,(R Z4133 u114 114),Z402,Z402⟩,Z1390,Z2387,Z3663⟩,⟨Z532,Z1728,(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R u121 Z3144 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u101 Z2311 101),Z3510⟩,⟨⟨Z469,Z4159,Z469,Z469⟩,(R u32 (R u30 Z1501 30) 32),Z2411,Z3721⟩,⟨Z567,Z1791,(R u120 Z2840 120),(R Z3900 u84 84)⟩,⟨(R (R Z932 u84 84) u114 114),(R u120 Z2047 120),(R (R Z3236 u59 59) u64 64),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4090 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1251 57),Z2344,Z3570⟩,⟨Z489,(R u32 Z1560 32),Z2464,Z3764⟩,⟨Z613,(R u101 Z1894 101),(R u57 Z2927 57),Z3921⟩,⟨Z992,Z2112,(R u120 Z3298 120),Z3997⟩⟩,⟨⟨⟨Z156,(R Z4113 u100 100),Z156,Z156⟩,(R (R Z1337 u94 94) u122 122),Z2367,Z3632⟩,⟨Z510,(R u32 (R u30 Z1608 30) 32),(R (R Z2563 u52 52) u58 58),Z3817⟩,⟨Z715,(R u101 Z1934 101),(R u124 (R u116 Z3087 116) 124),(R Z3940 u79 79)⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3334,(R Z4020 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4043 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u124 Z2259 124),Z3446⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1423,Z2391,Z3670⟩,⟨Z541,(R (R Z1761 u100 100) u114 114),Z2770,Z3878⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64),(R (R Z3963 u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,Z2325,Z3517⟩,⟨Z473,(R u32 (R u30 Z1512 30) 32),Z2420,Z3735⟩,⟨(R (R Z589 u28 28) u44 44),Z1825,(R u120 (R u116 Z2891 116) 120),Z3907⟩,⟨Z942,Z2064,Z3253,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),Z2348,Z3577⟩,⟨Z496,Z1566,Z2474,Z3780⟩,⟨Z617,(R u101 Z1901 101),(R u121 Z2937 121),Z3926⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),(R u124 (R u120 Z3307 120) 124),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z160,(R Z4117 u115 115),Z160,Z160⟩,Z1341,Z2371,Z3642⟩,⟨Z516,(R u37 (R u1 Z1672 1) 37),Z2613,Z3824⟩,⟨(R Z748 u16 16),(R u101 Z1940 101),(R u124 (R Z3101 u122 122) 124),Z3944⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2196 u59 59),Z3339,(R Z4024 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u124 Z2268 124),Z3465⟩,⟨⟨(R u1 Z421 1),(R Z4143 u114 114),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1441 u84 84) u96 96),Z2398,Z3708⟩,⟨Z548,Z1771,(R u120 Z2793 120),Z3882⟩,⟨Z897,Z2018,(R (R Z3207 u94 94) u122 122),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u120 Z1218 120),Z2333,Z3524⟩,⟨Z477,(R u32 (R u30 Z1516 30) 32),Z2435,Z3752⟩,⟨Z596,(R (R Z1843 u44 44) u52 52),(R u120 (R u116 Z2898 116) 120),(R Z3911 u115 115)⟩,⟨Z946,(R u57 Z2076 57),Z3260,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4103 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u30 Z1293 30),Z2355,Z3602⟩,⟨Z500,Z1572,Z2484,Z3786⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1907 37),(R u121 Z2944 121),Z3930⟩,⟨(R u21 Z1046 21),Z2161,Z3321,Z4007⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4123,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R (R Z1364 u28 28) u59 59),Z2375,Z3651⟩,⟨Z520,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3835⟩,⟨Z818,(R u37 Z1961 37),(R u57 Z3112 57),(R Z3949 u100 100)⟩,⟨(R u21 Z1079 21),Z2207,Z3388,(R Z4028 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2221,Z3432⟩,⟨⟨(R Z323 u5 5),Z4128,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1373,Z2383,Z3658⟩,⟨Z529,Z1724,(R u37 (R u21 Z2719 21) 37),Z3866⟩,⟨Z830,(R u101 Z1985 101),(R u121 Z3137 121),(R Z3954 u115 115)⟩⟩,⟨⟨⟨Z61,Z4055,Z61,Z61⟩,(R u21 Z1145 21),Z2299,Z3505⟩,⟨⟨Z462,(R Z4152 u115 115),Z462,Z462⟩,(R u21 Z1462 21),Z2404,Z3716⟩,⟨(R Z561 u79 79),Z1785,Z2824,Z3895⟩,⟨Z904,(R Z2035 u56 56),(R (R Z3232 u59 59) u64 64),(R (R Z3973 u79 79) u114 114)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4087 u114 114),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1242 57),Z2341,Z3564⟩,⟨Z484,(R u32 Z1557 32),(R (R Z2459 u16 16) u64 64),Z3761⟩,⟨Z605,(R u101 Z1889 101),(R u57 Z2924 57),Z3918⟩,⟨(R (R Z985 u84 84) u115 115),(R u121 Z2100 121),Z3293,(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z150,(R Z4108 u100 100),Z150,Z150⟩,Z1317,Z2362,Z3618⟩,⟨Z505,(R (R Z1602 u79 79) u96 96),(R (R Z2537 u114 114) u115 115),Z3810⟩,⟨(R u30 Z690 30),(R u37 Z1913 37),(R u121 Z3037 121),Z3935⟩,⟨(R u85 Z1062 85),(R Z2169 u122 122),Z3328,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2253,Z3437⟩,⟨⟨Z403,(R Z4134 u115 115),Z403,Z403⟩,Z1391,Z2388,Z3665⟩,⟨Z533,Z1729,(R u101 (R u85 Z2745 85) 101),Z3875⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),Z3155,Z3960⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u101 Z2313 101),Z3512⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,(R u32 (R u30 Z1503 30) 32),Z2413,Z3722⟩,⟨(R (R Z586 u16 16) u28 28),Z1809,(R u120 Z2841 120),Z3901⟩,⟨(R (R Z933 u84 84) u114 114),(R u120 Z2051 120),(R Z3237 u59 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z113,Z4092,Z113,Z113⟩,Z1256,Z2345,Z3572⟩,⟨Z491,(R u32 Z1561 32),Z2465,Z3775⟩,⟨Z614,(R u101 Z1895 101),(R u57 Z2928 57),(R Z3922 u84 84)⟩,⟨Z995,Z2117,(R u124 (R u120 Z3301 120) 124),Z3998⟩⟩,⟨⟨⟨Z157,Z4114,Z157,Z157⟩,(R Z1338 u122 122),Z2368,Z3635⟩,⟨Z512,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3820⟩,⟨(R Z722 u94 94),(R u101 Z1936 101),(R u124 (R u116 Z3095 116) 124),Z3941⟩,⟨(R u85 Z1068 85),(R (R Z2193 u44 44) u59 59),Z3335,(R Z4021 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u124 Z2261 124),Z3447⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u124 Z1424 124),Z2392,Z3689⟩,⟨Z542,(R (R Z1762 u100 100) u114 114),Z2771,Z3879⟩,⟨(R u85 (R u65 Z875 65) 85),Z2009,Z3192,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4079 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1187 32),Z2329,Z3519⟩,⟨Z474,(R u32 (R u30 Z1513 30) 32),Z2425,Z3742⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1831,(R u120 (R u116 Z2892 116) 120),Z3908⟩,⟨Z943,(R u57 Z2067 57),Z3257,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1274 121),Z2352,Z3578⟩,⟨Z497,Z1569,Z2476,Z3782⟩,⟨Z621,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3927⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3317,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,Z1355,Z2372,Z3644⟩,⟨Z517,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨(R Z749 u16 16),Z1958,Z3105,Z3945⟩,⟨Z1076,Z2197,Z3340,(R Z4025 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),(R Z2271 u100 100),Z3467⟩,⟨⟨(R u65 Z434 65),(R Z4146 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 (R u21 Z1449 21) 30),Z2399,Z3710⟩,⟨Z554,Z1773,(R u120 Z2794 120),Z3883⟩,⟨Z898,Z2022,(R (R Z3209 u94 94) u122 122),(R (R Z3969 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u120 Z1224 120),Z2335,Z3525⟩,⟨Z478,(R u30 Z1525 30),Z2437,Z3756⟩,⟨Z597,(R (R Z1844 u44 44) u52 52),(R u120 (R u116 Z2902 116) 120),Z3912⟩,⟨Z954,(R u57 Z2080 57),Z3261,Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u30 Z1294 30),Z2356,Z3613⟩,⟨Z501,Z1573,Z2485,Z3787⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122),Z3931⟩,⟨(R u21 Z1050 21),(R Z2164 u122 122),Z3322,Z4008⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4124,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z1365 u28 28) u59 59),Z2376,Z3652⟩,⟨Z521,(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3840⟩,⟨Z821,(R u37 Z1962 37),(R u57 Z3117 57),Z3950⟩,⟨(R u21 Z1080 21),Z2217,Z3412,(R Z4029 u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
