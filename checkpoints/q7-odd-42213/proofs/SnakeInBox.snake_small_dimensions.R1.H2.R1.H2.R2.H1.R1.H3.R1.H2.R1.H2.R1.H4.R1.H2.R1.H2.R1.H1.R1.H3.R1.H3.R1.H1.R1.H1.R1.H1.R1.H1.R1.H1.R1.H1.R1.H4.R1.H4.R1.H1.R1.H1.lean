import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 385069) (lf 51682885550102) (lf 3227943)) (node (lf 918828892453707908) (lf 12550840499) (lf 53332622934096) (lf 98966515908636)) (node (lf 47832447049751) (lf 1432179320012849182) (lf 7315693645) (lf 47832447049751)) (node (lf 1297089471455658000) (lf 6241755205) (lf 2056315) (lf 1297089471455658000))) (node (node (lf 10000343173) (lf 11879686309) (lf 6376087635) (lf 3326269)) (node (lf 26940249612297) (lf 1098977826827436180) (lf 486445941139210276) (lf 125355600674856)) (node (lf 1237141) (lf 1613893) (lf 1648378493358686254) (lf 1237141)) (node (lf 125906229469349) (lf 6375989319) (lf 68726725247036) (lf 125906229469349))) (node (node (lf 4765048839) (lf 7449600047) (lf 53332555767837) (lf 3277149)) (node (lf 14161240211) (lf 31339772813353) (lf 127008828350631) (lf 123159530176596)) (node (lf 51131384569883) (lf 6912860231) (lf 2023669) (lf 51131384569883)) (node (lf 56628540137479) (lf 6510223437) (lf 3252619) (lf 56628540137479))) (node (node (lf 9740061023700435124228) (lf 3288670225) (lf 53332690034775) (lf 3285391)) (node (lf 117108525670547) (lf 12550824091) (lf 8121032805) (lf 138553901154406)) (node (lf 52229017165847) (lf 5436383241) (lf 16712114357) (lf 52229017165847)) (node (lf 26940786663433) (lf 981902380739747986) (lf 3211543) (lf 26940786663433)))) (node (node (node (lf 1106053) (lf 1433773) (lf 14430036119) (lf 3162411)) (node (lf 87420906365063) (lf 837769598330101906) (lf 17248821469) (lf 125354795368476)) (node (lf 10671546515) (lf 12819325087) (lf 68726792429645) (lf 10671546515)) (node (lf 29139809902597) (lf 7315496973) (lf 1702428837122097210) (lf 29139809902597))) (node (node (lf 11074117765) (lf 15906218149) (lf 14832853147) (lf 3326271)) (node (lf 936828446616682632) (lf 34638307581975) (lf 9003074085041039229124) (lf 116560312827956)) (node (lf 17044376608787) (lf 6778691653) (lf 60480388137040) (lf 17044376608787)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 1153060609606975708) (lf 125906229436549))) (node (node (lf 10134610055) (lf 12819226791) (lf 68725718556749) (lf 3342687)) (node (lf 46731190509587) (lf 1405189058262908980) (lf 9076843046387410583718) (lf 1736788)) (node (lf 51131384602653) (lf 6912794631) (lf 2056439) (lf 51131384602653)) (node (lf 127005338443943) (lf 6510223377) (lf 3326211) (lf 127005338443943))) (node (node (lf 9731907717) (lf 97318390276241) (lf 53332689936415) (lf 3187075)) (node (lf 14295474325) (lf 68723570860085) (lf 8121032745) (lf 2064508)) (node (lf 3468267126628559306766) (lf 57179973910536) (lf 16443547861) (lf 3468267126628559306766)) (node (lf 3837174991453258285064) (lf 50583239802948) (lf 3326235) (lf 3837174991453258285064)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 2040023) (lf 3309867)) (node (lf 96217938911367) (lf 33538661720085) (lf 6913040483) (lf 100066161770526)) (node (lf 12282224791) (lf 105015911309471) (lf 139104127590573) (lf 12282224791)) (node (lf 55528894341157) (lf 15906480325) (lf 2072701) (lf 55528894341157))) (node (node (lf 13221798021) (lf 3288719399) (lf 53332555817045) (lf 3227975)) (node (lf 1543675923) (lf 279253966913847318) (lf 9003074083391570215076) (lf 116560447045686)) (node (lf 10404369013426501148690) (lf 55531042021381) (lf 59380607877168) (lf 10404369013426501148690)) (node (lf 1368103) (lf 13893165199) (lf 17249050873) (lf 1368103))) (node (node (lf 13355901063) (lf 16040583343) (lf 139103053766813) (lf 3309923)) (node (lf 46732801187861) (lf 8254890043) (lf 7047274597) (lf 1753174)) (node (lf 86321998758028) (lf 127008023109831) (lf 2056419) (lf 86321998758028)) (node (lf 127005875364007) (lf 5839167571) (lf 3244301) (lf 127005875364007))) (node (node (lf 9887797121270329483268) (lf 1466419) (lf 12913148743045081579550) (lf 3342715)) (node (lf 117108525670533) (lf 68723570810909) (lf 128108608659625) (lf 117108525670533)) (node (lf 999903581552459926) (lf 1695949) (lf 16712130743) (lf 999903581552459926)) (node (lf 97318121824393) (lf 9003002017000365523092) (lf 3326241) (lf 97318121824393)))) (node (node (node (lf 2483200005) (lf 4094009381) (lf 136354475983060) (lf 3211577)) (node (lf 927837190414786694) (lf 270246767524872212) (lf 59930162520101) (lf 1294366)) (node (lf 14429905047) (lf 1556656) (lf 1957999) (lf 14429905047)) (node (lf 99517413531813) (lf 15906480269) (lf 68727664902236) (lf 99517413531813))) (node (node (lf 4764803079) (lf 4228243495) (lf 51133398294557) (lf 3260747)) (node (lf 3422740499) (lf 1107989974220161190) (lf 495453140528414758) (lf 126456051843126)) (node (lf 981871590655615122) (lf 116561924366468) (lf 811091) (lf 981871590655615122)) (node (lf 30239321546759) (lf 663631) (lf 3162371) (lf 30239321546759))) (node (node (lf 1140924423) (lf 3288719401) (lf 139103053652125) (lf 3309933)) (node (lf 10182981059645083369476) (lf 4501284810151336230938) (lf 66527500754985) (lf 1835104)) (node (lf 1302559) (lf 126457663250566) (lf 1728691) (lf 1302559)) (node (lf 1035927981531652230) (lf 5839151123) (lf 3178773) (lf 1035927981531652230))) (node (node (lf 112710479126669) (lf 3959873587) (lf 1843297) (lf 125353990062096)) (node (lf 47830836371475) (lf 1564735) (lf 136355080093864) (lf 47830836371475)) (node (lf 53328528793617) (lf 1679437) (lf 2039929) (lf 53328528793617)) (node (lf 1044931881915957412) (lf 52232641372183) (lf 3260709) (lf 1044931881915957412))))) (node (node (node (node (lf 155653) (lf 483373) (lf 14967038163) (lf 3260711)) (node (lf 1171471) (lf 12148170899) (lf 53332622934048) (lf 100066027552796)) (node (lf 47832446984199) (lf 1432179320012783646) (lf 7315693613) (lf 47832446984199)) (node (lf 1351717) (lf 7315497029) (lf 8389615707) (lf 1351717))) (node (node (lf 11074084997) (lf 11879686285) (lf 8255168603) (lf 3211583)) (node (lf 44533509529617) (lf 134152566636692) (lf 130307497681061) (lf 138549740404776)) (node (lf 1237129) (lf 5704884293) (lf 16040706222) (lf 1237129)) (node (lf 125905424130181) (lf 7449731143) (lf 141304224768221) (lf 125905424130181))) (node (node (lf 9597689991) (lf 4058562945784431820814) (lf 68725987057741) (lf 3342685)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 131407143297191) (lf 125358553464916)) (node (lf 33537319477269) (lf 5302181895) (lf 2056437) (lf 33537319477269)) (node (lf 10847144907794660253702) (lf 794705) (lf 3260675) (lf 10847144907794660253702))) (node (node (lf 9731907719) (lf 11879702697) (lf 53332690034719) (lf 3309935)) (node (lf 117110136283283) (lf 16845856923) (lf 66527500738601) (lf 1884262)) (node (lf 52231030448159) (lf 57179973926980) (lf 16980549861) (lf 52231030448159)) (node (lf 31339370061861) (lf 1744981) (lf 3277079) (lf 31339370061861)))) (node (node (node (lf 1204357) (lf 1532077) (lf 9076798001593970114710) (lf 3195179)) (node (lf 96216999387271) (lf 1482805) (lf 17248821457) (lf 136349911810076)) (node (lf 12282159251) (lf 12819292335) (lf 68726792429613) (lf 12282159251)) (node (lf 55528894308389) (lf 14832771277) (lf 16980599003) (lf 55528894308389))) (node (node (lf 13221601413) (lf 15906218125) (lf 14967070875) (lf 3350935)) (node (lf 936845489248256140) (lf 279253966913945638) (lf 9003074085041039229092) (lf 123157382692916)) (node (lf 32437539397651) (lf 5704818693) (lf 60480388137008) (lf 32437539397651)) (node (lf 810742502202318980) (lf 14966989007) (lf 1153060609606910172) (lf 810742502202318980))) (node (node (lf 11208351879) (lf 11745419407) (lf 51132995575837) (lf 3162467)) (node (lf 46732801122323) (lf 1531963) (lf 9076870067985174806694) (lf 123159664394326)) (node (lf 3394471143134332141580) (lf 56630687948871) (lf 2023651) (lf 3394471143134332141580)) (node (lf 100616656707719) (lf 123159329751244) (lf 3350935) (lf 100616656707719))) (node (node (lf 11342520453) (lf 11879686289) (lf 52232909938719) (lf 3219847)) (node (lf 12147925125) (lf 68723570860061) (lf 860201) (lf 12147925125)) (node (lf 105014032031895) (lf 647245) (lf 16443547829) (lf 105014032031895)) (node (lf 3837174995301750325256) (lf 50583239802900) (lf 3178785) (lf 3837174995301750325256)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 1843413) (lf 3326251)) (node (lf 113810124955783) (lf 270246767524986916) (lf 194620404039779) (lf 116558836432926)) (node (lf 14429708439) (lf 105015642808479) (lf 139104127393965) (lf 14429708439)) (node (lf 55528894275589) (lf 13758931085) (lf 68727732019293) (lf 55528894275589))) (node (node (lf 1105927) (lf 4228259887) (lf 68725987057755) (lf 3162443)) (node (lf 1812111379) (lf 100617327796375) (lf 9003074085041038983332) (lf 117659958689846)) (node (lf 87421711769747) (lf 11953940565911115702276) (lf 1007715) (lf 87421711769747)) (node (lf 30239724216359) (lf 16040845519) (lf 17249050849) (lf 30239724216359))) (node (node (lf 13356032135) (lf 16040452239) (lf 139103322218701) (lf 3342691)) (node (lf 46732801122309) (lf 4228341787) (lf 860263) (lf 125359358771296)) (node (lf 120956816408724) (lf 118211393151111) (lf 2056403) (lf 120956816408724)) (node (lf 127005875298439) (lf 6107603027) (lf 3326221) (lf 127005875298439))) (node (node (lf 9887797121271134789636) (lf 3691421747) (lf 122610245099679) (lf 85771570872336)) (node (lf 117110136348821) (lf 68723570745373) (lf 136904835915945) (lf 117110136348821)) (node (lf 999903581552459918) (lf 1794253) (lf 16577781975) (lf 999903581552459918)) (node (lf 128104984289447) (lf 1761367) (lf 3178789) (lf 128104984289447)))) (node (node (node (lf 4630683653) (lf 3020201997) (lf 6376104027) (lf 3178813)) (node (lf 927837191354310790) (lf 99517749035156) (lf 486445941139456068) (lf 116559507521576)) (node (lf 118209782145171) (lf 2097342) (lf 7449927759) (lf 118209782145171)) (node (lf 95119098552453) (lf 1695823) (lf 68727664902204) (lf 95119098552453))) (node (node (lf 4764852231) (lf 3154436111) (lf 68725718605853) (lf 3293515)) (node (lf 3025491222364862709779) (lf 1107989974220161174) (lf 468430992672604198) (lf 138550679928886)) (node (lf 981886983818403986) (lf 125358017388676) (lf 811059) (lf 981886983818403986)) (node (lf 56628540153895) (lf 6510223439) (lf 3187075) (lf 56628540153895))) (node (node (lf 2751537159) (lf 3288719377) (lf 9298167940976811344076) (lf 3342701)) (node (lf 10537312403) (lf 12819325107) (lf 8121032805) (lf 136354743648356)) (node (lf 52229017165851) (lf 5436399685) (lf 9224480056518695862450) (lf 52229017165851)) (node (lf 1384489) (lf 14295916691) (lf 3227925) (lf 1384489))) (node (node (lf 95118293049477) (lf 3691405331) (lf 53332690051153) (lf 126453501706256)) (node (lf 47832446984211) (lf 34638576148511) (lf 136355080077480) (lf 47832446984211)) (node (lf 53328528777233) (lf 5436448837) (lf 17249018101) (lf 53328528777233)) (node (lf 1044928033423917192) (lf 51682885648454) (lf 3309861) (lf 1044928033423917192))))) (node (node (node (node (lf 155655) (lf 483375) (lf 14430134423) (lf 3309863)) (node (lf 9961593105863934074886) (lf 12550856883) (lf 53332622835744) (lf 116558702215196)) (node (lf 10256632915856606773254) (lf 1432179319744348190) (lf 8389501005) (lf 10256632915856606773254)) (node (lf 29140078370853) (lf 5167947789) (lf 8389615675) (lf 29140078370853))) (node (node (lf 13221568645) (lf 15906250925) (lf 8255135771) (lf 3244351)) (node (lf 2951695233922430500872) (lf 1499191) (lf 130307766132901) (lf 1376296)) (node (lf 1220745) (lf 6778626117) (lf 7449976937) (lf 1220745)) (node (lf 99517413499013) (lf 7449862223) (lf 9445872513900345131228) (lf 99517413499013))) (node (node (lf 11208302727) (lf 11879702695) (lf 53332555702301) (lf 3211615)) (node (lf 1220629) (lf 66524279136297) (lf 9076870068535266394310) (lf 136353669906516)) (node (lf 51129505521685) (lf 6912925767) (lf 2007267) (lf 51129505521685)) (node (lf 10847144912193109417990) (lf 6510223377) (lf 3293443) (lf 10847144912193109417990))) (node (node (lf 92918464454791) (lf 11879702673) (lf 53332690001999) (lf 3342703)) (node (lf 10537312389) (lf 1126004372998078618) (lf 7047258153) (lf 138555109113976)) (node (lf 52231030431771) (lf 57179302821896) (lf 16980549845) (lf 52231030431771)) (node (lf 26940786647049) (lf 51132995625029) (lf 3293463) (lf 26940786647049)))) (node (node (node (lf 1204359) (lf 12483674284) (lf 1761493) (lf 3244331)) (node (lf 96217938927759) (lf 33538661834773) (lf 1153045214564942032) (lf 138548935098396)) (node (lf 14429642899) (lf 12819292319) (lf 13429788191944442740780) (lf 14429642899)) (node (lf 55528088969221) (lf 15906513101) (lf 16980598971) (lf 55528088969221))) (node (node (lf 11074183301) (lf 1062946280693858444) (lf 9224371956933029675162) (lf 3178821)) (node (lf 936845489248256136) (lf 279253966913945622) (lf 8707908163813707907236) (lf 125356405981236)) (node (lf 10404368998033204142098) (lf 6778560517) (lf 495455339618631728) (lf 10404368998033204142098)) (node (lf 1026915284316102788) (lf 14966972615) (lf 1139548161054703836) (lf 1026915284316102788))) (node (node (lf 13355835527) (lf 16040452263) (lf 68725718556701) (lf 3195235)) (node (lf 29139004465157) (lf 4228358203) (lf 1908841) (lf 136353804124246)) (node (lf 3394471141484863324172) (lf 56630687883271) (lf 2023635) (lf 3394471141484863324172)) (node (lf 127005875314855) (lf 114912791199888) (lf 3211529) (lf 127005875314855))) (node (node (lf 11342585993) (lf 11879653521) (lf 52232641437727) (lf 3277179)) (node (lf 14295670933) (lf 33538661785629) (lf 8121032745) (lf 14295670933)) (node (lf 855771350710796430) (lf 745551) (lf 16443416757) (lf 855771350710796430)) (node (lf 3837174995301750308872) (lf 46734747664404) (lf 3211553) (lf 3837174995301750308872)))) (node (node (node (lf 2483101701) (lf 3288702989) (lf 2040021) (lf 3277107)) (node (lf 113811198828687) (lf 270246767524986900) (lf 15504023779) (lf 125354929586206)) (node (lf 12282159239) (lf 860289795624386718) (lf 130307430383788) (lf 12282159239)) (node (lf 10773348923201055662084) (lf 15906611405) (lf 68727731888189) (lf 10773348923201055662084))) (node (node (lf 1543577607) (lf 3288719375) (lf 53332555816989) (lf 3195211)) (node (lf 3422724115) (lf 105015642742935) (lf 1892455) (lf 123157516910646)) (node (lf 102815008792731) (lf 125907840311429) (lf 1007699) (lf 102815008792731)) (node (lf 25841275035655) (lf 16040714383) (lf 17249018081) (lf 25841275035655))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 139103322218653) (lf 3178861)) (node (lf 10182836931262867980292) (lf 8254906427) (lf 7047274537) (lf 126458870415456)) (node (lf 120956816408716) (lf 127008023044231) (lf 2056371) (lf 120956816408716)) (node (lf 819750800968704134) (lf 5704933395) (lf 3244303) (lf 819750800968704134))) (node (node (lf 86321394720901) (lf 3959857203) (lf 122609976598687) (lf 100065222246416)) (node (lf 1237015) (lf 11658617006051033448476) (lf 136904835899561) (lf 1237015)) (node (lf 999903581552427150) (lf 1794255) (lf 16577781943) (lf 999903581552427150)) (node (lf 128104447385737) (lf 52232641470535) (lf 3195173) (lf 128104447385737)))) (node (node (node (lf 4630814725) (lf 7315234853) (lf 8255152219) (lf 3244349)) (node (lf 1187857) (lf 134152566751396) (lf 486445941139456036) (lf 117659019165736)) (node (lf 118209782145159) (lf 17181425840) (lf 7449927727) (lf 118209782145159)) (node (lf 125905692598437) (lf 5436465223) (lf 68727664771132) (lf 125905692598437))) (node (node (lf 2617434119) (lf 7449468967) (lf 53332555767885) (lf 3342667)) (node (lf 10134659219) (lf 1107986125593821334) (lf 495453140528185382) (lf 1490998)) (node (lf 981886983952621714) (lf 1630279) (lf 679987) (lf 981886983952621714)) (node (lf 56627600613383) (lf 6510223437) (lf 3195139) (lf 56627600613383))) (node (node (lf 2751537157) (lf 26941055115281) (lf 8265136760400524181660) (lf 3211631)) (node (lf 12147925139) (lf 12819325083) (lf 860261) (lf 138553766936676)) (node (lf 18144022421519) (lf 4765294601) (lf 16980582645) (lf 18144022421519)) (node (lf 26940786663461) (lf 14698602707) (lf 3277077) (lf 26940786663461))) (node (node (lf 112711552966797) (lf 11289668611578937106450) (lf 53332690051105) (lf 138548129792016)) (node (lf 30238650327047) (lf 34638307647519) (lf 1941613) (lf 30238650327047)) (node (lf 1297054836638056464) (lf 6241787981) (lf 17249018089) (lf 1297054836638056464)) (node (lf 1044931881915957384) (lf 51682885648406) (lf 3326245) (lf 1044931881915957384))))) (node (node (node (node (lf 141838207991812) (lf 163831125229612) (lf 16577716439) (lf 3326247)) (node (lf 9961593105864873598982) (lf 12282388627) (lf 53332488618016) (lf 123155772080156)) (node (lf 10256777031044682629126) (lf 12819325111) (lf 8389500973) (lf 10256777031044682629126)) (node (lf 55528357437477) (lf 7315628109) (lf 8255135803) (lf 55528357437477))) (node (node (lf 10000375941) (lf 11611185293) (lf 14967087323) (lf 3277119)) (node (lf 792713258540826760) (lf 30239992635415) (lf 130307497435301) (lf 100067638165556)) (node (lf 10067542152) (lf 5167947781) (lf 7315529777) (lf 10067542152)) (node (lf 125906229502117) (lf 6375989263) (lf 1153060609606975724) (lf 125906229502117))) (node (node (lf 13355786375) (lf 12819243183) (lf 68725987057693) (lf 3318163)) (node (lf 29139004465171) (lf 66524279119913) (lf 9076870068535266394278) (lf 138552693194836)) (node (lf 51129505521677) (lf 5839052807) (lf 2007219) (lf 51129505521677)) (node (lf 100617059377319) (lf 663569) (lf 3318163) (lf 100617059377319))) (node (node (lf 11342520455) (lf 11879686313) (lf 53332690001951) (lf 3252619)) (node (lf 12147990677) (lf 33539064504349) (lf 991337) (lf 2031736)) (node (lf 2287540397372235497486) (lf 57179973926920) (lf 16980549813) (lf 2287540397372235497486)) (node (lf 3837174995301750325284) (lf 51132995510293) (lf 3244315) (lf 3837174995301750325284)))) (node (node (node (lf 9798992004) (lf 1417261) (lf 1843415) (lf 3260715)) (node (lf 113810124972175) (lf 29140480991253) (lf 1859683) (lf 1277980)) (node (lf 10671546503) (lf 12819226783) (lf 139104127590605) (lf 10671546503)) (node (lf 29140078338053) (lf 14027432077) (lf 138555311210682) (lf 29140078338053))) (node (node (lf 13221666949) (lf 1433647) (lf 1810525) (lf 3227973)) (node (lf 936845489248239752) (lf 252231819058266134) (lf 9003056068993060733092) (lf 1474612)) (node (lf 10404369013426366930962) (lf 55531042086981) (lf 60480119504944) (lf 10404369013426366930962)) (node (lf 1026919682631049348) (lf 16040714439) (lf 1153060609204256988) (lf 1026919682631049348))) (node (node (lf 11208417415) (lf 12819226767) (lf 105181121531399715726917660) (lf 3228003)) (node (lf 46731190509573) (lf 4094124083) (lf 66527500755045) (lf 138552827412566)) (node (lf 121506572181645) (lf 12027736550504854511622) (lf 2023603) (lf 121506572181645)) (node (lf 127004935774343) (lf 1728595) (lf 3227913) (lf 127004935774343))) (node (node (lf 756683911430455428) (lf 797232803100295312) (lf 12913153249393756454942) (lf 3309947)) (node (lf 99516339626117) (lf 68723570810925) (lf 136904835916005) (lf 99516339626117)) (node (lf 999886538786652302) (lf 181425459019852) (lf 16712130791) (lf 999886538786652302)) (node (lf 97318121824421) (lf 50583239688212) (lf 3244321) (lf 97318121824421)))) (node (node (node (lf 4630585349) (lf 7315267629) (lf 2040033) (lf 3309875)) (node (lf 927828394321764486) (lf 252230719546621972) (lf 1876069) (lf 126454441230366)) (node (lf 14429642887) (lf 17248542897) (lf 138554371571884) (lf 14429642887)) (node (lf 10773348927599370608644) (lf 14832738445) (lf 68726792364093) (lf 10773348927599370608644))) (node (node (lf 2617319431) (lf 7449485359) (lf 68725718605909) (lf 3244363)) (node (lf 1812127763) (lf 855784546461073558) (lf 495453140528414790) (lf 125356540198966)) (node (lf 120407194837147) (lf 125908377182341) (lf 1007667) (lf 120407194837147)) (node (lf 56628003282983) (lf 6510223439) (lf 141304157634784) (lf 56628003282983))) (node (node (lf 1122313) (lf 26941189333009) (lf 139103053717661) (lf 3244397)) (node (lf 10182981046450943836164) (lf 8254873627) (lf 8121032807) (lf 138553498501216)) (node (lf 120956816359564) (lf 117661570228358) (lf 1859763) (lf 120956816359564)) (node (lf 1035923583082487942) (lf 6107619411) (lf 3326223) (lf 1035923583082487942))) (node (node (lf 95118293082253) (lf 3557187603) (lf 1008928926708973774) (lf 116557896908816)) (node (lf 30238650327059) (lf 11658900734477227884572) (lf 136355080093924) (lf 30238650327059)) (node (lf 53328528793629) (lf 14631420108) (lf 16577650871) (lf 53328528793629)) (node (lf 792726454291169416) (lf 47834326425623) (lf 3227941) (lf 792726454291169416)))) (node (node (node (lf 2508919334607006007301) (lf 7315365933) (lf 6241869851) (lf 3277117)) (node (lf 44533509398543) (lf 134152566751380) (lf 468429893160960036) (lf 123156577386536)) (node (lf 7896026205551422750854) (lf 2097328) (lf 7449731119) (lf 7896026205551422750854)) (node (lf 99517145063557) (lf 6376005711) (lf 563017030879117372) (lf 99517145063557))) (node (node (lf 4764917767) (lf 4228243471) (lf 68725987057749) (lf 3178845)) (node (lf 12013756563) (lf 1107989974220062870) (lf 128108608413863) (lf 117661971955796)) (node (lf 1286173) (lf 5839118407) (lf 67076786634802) (lf 1286173)) (node (lf 56628540203047) (lf 663629) (lf 3227907) (lf 56628540203047))) (node (node (lf 2751602697) (lf 3288703017) (lf 1826911) (lf 3244399)) (node (lf 99516339626131) (lf 16845889723) (lf 7047258153) (lf 1867876)) (node (lf 34636831121431) (lf 5436399625) (lf 16712114405) (lf 34636831121431)) (node (lf 22542605918217) (lf 14430134419) (lf 3326229) (lf 22542605918217))) (node (node (lf 918828891648401540) (lf 12282405043) (lf 53332689952801) (lf 1179664)) (node (lf 47830836371463) (lf 1432179320012849198) (lf 8389501029) (lf 47830836371463)) (node (lf 1297089471455674384) (lf 7315529805) (lf 1153058410315284712) (lf 1297089471455674384)) (node (lf 1044931881915941000) (lf 47834259308566) (lf 3211559) (lf 1044931881915941000))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfea375c34507f5 0xafa376c34b08ca 0xa8a15bc2b70a9e 0xaea14dc29b0a8e) (w 0x67c14d42bf84fe 0xff2077c0ef0ddf 0x89c0a846f187a2 0x166429a83e88de7)) (q (w 0xca426e84a08deb 0x150c2d546f789fe 0xd1420045ab8b5e 0x12b42a284b28b5f) (w 0x12ce1298098895b 0x1be62a78557098d 0xab237dc53d07f9 0x1bfe08086fd84e6))) (q (q (w 0x3a380c3d107d5 0x3a381c0dd01d6 0xffa382c109021e 0xa7a383c3d10202) (w 0x198430147098a82 0x15842b386e48c07 0x16c42da86d68dcb 0xc24187820c8e17)) (q (w 0x1c362d886e88613 0x1b9a387c66b0c69 0x14e424f47118e1a 0x1c5616182968e27) (w 0x1c5e21282d70261 0x1a0634080ed0d09 0xaaa38cc2670419 0x16b211fc23f0476)))) (q (q (q (w 0x9cc38a471b8732 0x10bc27e85ac8e2b 0x1a9c07686b08e3b 0x171e2e385e48d4f) (w 0x179635780ed0d91 0xdbc30886470c75 0xa0c14f471f840e 0x1c8e0cc829a8e43)) (q (w 0x184e10385cb0c25 0x832392c53b093d 0x3a435447278b1a 0xa7a340c68101ce) (w 0x88410646a984fe 0x1cae288820c8e53 0x15362a685590579 0x81a396c53d07d9))) (q (q (w 0x6640ff46118c22 0x434007472f84ce 0x15dc15e4731822e 0x9fc2b3829e8e67) (w 0x454085800e8e6b 0x156a39cc6bd0e6f 0x91418c45a38b46 0x36c007473b8492)) (q (w 0x10ac23b473d81ca 0x10ae0ba816d075a 0x183439fc6670b7d 0x8a428b4741800e) (w 0x7fa3a1c4a9095e 0x1d1628b82250452 0x18da3a3c58f0ab5 0x1cfe1b780070e7e))))) (q (q (q (q (w 0x10b23a4c2730525 0xaaa09bc13708a2 0x172c2e4442d84e6 0x30e14180c28b93) (w 0x172e1f485390935 0x79a06fc0df0e41 0x137e26f87218316 0xfaa3a5c2850419)) (q (w 0x127a3a6c44101a2 0x1ada3a7c18b09ca 0xf441fd475189fe 0x1d561e184868ea7) (w 0x1d5e13383090635 0x15fa3acc32907d1 0x16fc003475b8ac2 0x157c25445bf8b82))) (q (q (w 0xa5c29e83ea8b83 0x1d7e19486b68ebb 0x1d860e8874b0575 0x156a3b1c27f0539) (w 0xa0c007476585be 0x7260e4820c8ecf 0x1da61e184eb06cd 0x81a3b5c26d0631)) (q (w 0x69c3b147418e82 0x1b7c19483ee8edb 0x1dc61e183628edf 0xaaa306c60d040d) (w 0x14d42cc47738a76 0x14cc24d477587d6 0x18de31b836e8eef 0xa8c14f819f0ecd)))) (q (q (q (w 0x1dee29a859c8ef3 0x1df619484dd06c5 0xa7a3bfc72d052d 0x2fc1444781805a) (w 0x1e1603a81568f07 0x1a3c3c5110955 0xfaa2dcc5bb0b72 0x1cec0ea45bb8882)) (q (w 0x1e2e22086828f13 0x12ba3c6c273055d 0x4cc0a94337866e 0xa5429b859c8f1f) (w 0x1e4e186842a8f23 0x15fa060c0c107c1 0x1c342bf47958b62 0x1c342ae86e88e1b))) (q (q (w 0xa52386c56f097e 0x5dc241479781a2 0x163c060855a8f33 0x10ac0b782dd0f06) (w 0xa2614487468183 0xb8617182e10ab5 0xb840b982db0ec9 0x5ce08483e10512)) (q (w 0xa2628382ef0b35 0x120216dc3c30909 0x1d9621f87478786 0x1c1c34c81730181) (w 0x164423c833d0d7a 0x30636886c90516 0x5ce23c81110f25 0x1d1a3c1c057024d)))))) (q (q (q (q (q (w 0x3040b9869908ce 0xd5c1ba83ad0762 0x1b24208843f0da2 0x14c2b7857b082a) (w 0x1912060c70d0982 0x5ce238836f0e1e 0x5ba04cc24b0131 0x30435743ad8266)) (q (w 0xa7c13f87888183 0x158402987030ef2 0x3443b740c18182 0x11c621f86af0d1e) (w 0xc6c16e87570629 0x130639e8153063e 0x116c26084710d91 0x10441ab837106ea))) (q (q (w 0x1d6c20a857f0abe 0x12fc029856f03aa 0x304386859108f2 0x13060c586f688e3) (w 0x1b2435786df0d4a 0x10542bf855f0ac2 0x1c3425f856f039a 0x104435f44bf8182)) (q (w 0x11c4122831e8d7f 0x1b62060c0c1097e 0x12fe0608471882e 0x1272386c5b50db1) (w 0x1c3e14b849d8a76 0x3443abc44d0e01 0x1de6125809a8eb7 0xa723c4c2210359)))) (q (q (q (w 0xa72252c5a7094a 0x8942d385550442 0x1e6e22683ea8f27 0x15bc27784950991) (w 0xc1c185820c8f3b 0x9fc3c087628f3f 0x1e8619084b08f03 0xa723d1c4910971)) (q (w 0x1e961058281035a 0x1e9e02880530579 0x148a3d4c1830535 0x89c0ab47ab875e) (w 0x1ebe29c84ba8f5b 0x1d3a3d8c1bb0979 0x1ece248874f8652 0x75a3dac35f0a5d))) (q (q (w 0xae415d8245022a 0x1ee627f84a08f6f 0x132a3ddc0e70535 0xf1c1b447bd80a2) (w 0xc723e0c05f0f7f 0x9ac184431d848a 0xa7a3e1c31b063e 0x1ebc1ff47c58aaa)) (q (w 0x1f26183820c8f8f 0x8601080230535 0x12a23e5c13502a5 0x13e404083930732) (w 0x1142a5848b0152 0x9fc0eb87b70096 0x74c38147b784de 0x39c07581ad0f6e))))) (q (q (q (q (w 0x9fc3b1829f0442 0x1d5c341422183b6 0xb1435886bb0d66 0x103c06280e70dce) (w 0x13c02281270826 0xc6c2d9822103aa 0x8860ed873b0632 0x1b243dbc6f70dbd)) (q (w 0x9fc02281d48f9b 0x7523e7c29f024e 0xad612482b5009e 0x1f462d987570d75) (w 0x16a42d5858d0e55 0x1c041f6842f0ebe 0x1f443ab86bb07a2 0x1a9c20786830d66))) (q (q (w 0xa2c3e780c501ce 0x1a9e0ed82b50492 0x1cae3b18729063d 0x8340d387cd0dd1) (w 0x1f3c3b180ed0306 0x1a9c183872b0b66 0x92415a86e7058a 0xa7a15ac1db0442)) (q (w 0x89c05746a78242 0x16cc37440af841a 0x1cae18583070e56 0x1d8c0c181a70f99) (w 0xc1c185872b041a 0xd141ff472b8826 0xada3e7c0f50f9b 0xad413f872b0d4e)))) (q (q (q (w 0x1a9e1238728856b 0x1a2a394c2c50d79 0x1a2e06280e70f36 0xa7c15182810d4d) (w 0x1ca437342a3863e 0x39c3e886828e57 0xad439547d1818a 0x13e2395c417056b)) (q (w 0x60c37b47d38996 0x1f5620b86e68def 0x1d443af87a90941 0x1acc2b587d10d6e) (w 0x104c20782b50d62 0x1f5416284e9082e 0x15142ab829c8ea3 0xa6c0d283088ebf))) (q (q (w 0x1e2414d47a98636 0x47a3e8c31f0f13 0x1f4400580090f52 0x1ea620781db0242) (w 0xf443d4868b024d 0xad436286cd0ad6 0x105c3a88413081e 0xc7c01087888d17)) (q (w 0x17262e480068f13 0xad4092856b0f11 0x1d4420b81db0d16 0x1d4602f83688d17) (w 0x1a2a3c4c3c70a61 0xb1435d468b8e52 0x1a2c39585670dca 0xc2c18e82b88d17))))))) (q (q (q (q (q (q (w 0xdbc21b83e8863b 0x13fc29883b9077e 0xf4436d84e50652 0xad436286cd0ad6) (w 0x19ac31a8413081e 0x105c14582c90c32 0x1f02164c68b054a 0x13a436f867f0652)) (q (w 0x83413586c90c33 0xc7418d831f060e 0xc762b5854104fe 0x2a409c83750ef1) (w 0x1cec106826f05ca 0x55c3cf83190572 0x9fc14d81a50052 0x48c08587370273))) (q (q (w 0x9be0ed8111022a 0xb961da83b10989 0x75c11380ab0ef2 0x114106829b00de) (w 0xc3418383170042 0xaf415f81270492 0x92613f81db04de 0x1864056804b0e05)) (q (w 0x49415e82bf062e 0x1b2413f82490242 0xc74244848b09f6 0x15042a185450ad6) (w 0x76c1648413056a 0xaf2124c68b082e 0x159c374426f83a6 0x92620b8249056a)))) (q (q (q (w 0xada15ac2610cfd 0x8863ea85790442 0x76c2a085430271 0x48c09081150222) (w 0x48414f87370216 0xb9404d410b84fe 0x1bc0d682270156 0x1140eb829b0042)) (q (w 0xaf427d830d0616 0x15042a2856b057e 0x9fc093829f04fe 0x15ac3db85e48137) (w 0x2bc15a40ab8516 0x884183830b053a 0x42c04d81250156 0x15e413f81e303b6))) (q (q (w 0x1f5418f848b0912 0x16cc374824904aa 0x26e1248255063e 0x1b44055c3d10f99) (w 0x1ca43ea40af8d92 0x93415c409b8136 0x4862ba82be8217 0x4e60058009023d)) (q (w 0xc4c15b824b02e9 0xd1424884ba83c7 0x926130867c8443 0xb26022804b014d) (w 0x1aba172c2610cf1 0x1e6a04dc09b058e 0x26c373431d81a2 0xec618682b68137))))) (q (q (q (q (w 0x12c204dc4170135 0xa8c18d448b8aa2 0x1a5c08086b88547 0xa411381ac8c33) (w 0xed61da84b28d17 0xa7a04cc04b0131 0x153c38444b381ce 0x1b162b187868d73)) (q (w 0x88219bc569066d 0x15d43b0422189a2 0x1b9622387988db7 0x1a2e2c5c5000d) (w 0x170c00345bd8b7a 0x170e3048206800f 0x81a304c60b040d 0x185413e42078c1e))) (q (q (w 0x9f630b827c8c17 0xdba307c63306dd 0x18e41b746158c6a 0x18ce31d836e8c2f) (w 0x124a1b7c63d06dd 0x194c24946358c9e 0x18ee32684928c73 0x124a31ec6510925)) (q (w 0x19b42c444938c96 0x193633885888c97 0x170a2c4c66f0b11 0x19a430745c38cd2) (w 0x124e33484928c1f 0x16f22fac66b0be9 0x19ac30445bd8cd6 0x185633586148c13)))) (q (q (q (w 0x173a31dc66b0c75 0x199c2ed45cf8cce 0x17de33385f68bb7 0x18ba300c6670c01) (w 0x199c318462f8cce 0x18d633386348c63 0x1a2fcc6610bf1 0x198410340078cc2)) (q (w 0x185e3308616840f 0x18ca2e2c6470b89 0x18ac31446338c8e 0x175e31585d68c53) (w 0x17a22fec62b0bf9 0x18ac30345e98c56 0x177e31585de8c0f 0x174a310c62b0c41))) (q (q (w 0x18ac2f845d38c56 0x18ae2b087808be3 0xada323c5670f25 0x62c387464f8db6) (w 0x194e0c584a08ca3 0x19860c587250525 0x199e0e685750991 0xb0c334c2730529)) (q (w 0xf641a385be8cd7 0x18ca336c3fd0802 0x1b7a337c46d08d6 0x67c15046718652) (w 0x1b0a36dc56704fe 0x139c3c446c389c2 0x1c3e0c582928e13 0xc6c132826b0f91)))))) (q (q (q (q (q (w 0xc841f84729863e 0x47416482bc8e57 0x93c05347618aee 0xb414e424f848e) (w 0x1e063d282810ef3 0xc6c3238247041a 0x55a3c3c2a3063e 0x1cfa3c4c29b0d16)) (q (w 0xda23c9c3d507a6 0x60c24f47a58786 0xfa406285390536 0x8a428a47a987de) (w 0x169c2d4829d072a 0xa521cac5490a9e 0x894393472d8e5a 0x1d02393c5ab0b52))) (q (q (w 0x1e1a0dec1b7037a 0x8a40d647878ace 0x155414e829f005a 0xa7a016c5ab0b52) (w 0x8320d6c2810f02 0xdba3c0c26b04ca 0x4b23e0c3bb0782 0x1c7429840b7816e)) (q (w 0x118c241471d890e 0x11cc1ee81368f93 0x196428641378b16 0x9ec15644738c66) (w 0x1f4621883e88cb3 0xc0618082050609 0xc1635e830d0d31 0xaba3e4c4310f91)))) (q (q (q (w 0xc3418c47d58372 0x1f661e084868faf 0xb442e1861b05e9 0x1f762db831e8fb7) (w 0x1f7e18182070c4d 0x1f6c2cc47e1859a 0xac19d47db8b42 0x16142ce47e38726)) (q (w 0x12823f3c2eb0fcb 0x8c415847e98036 0x8cc15542b18466 0x1fb610985a08fd7) (w 0x1fbe284832f0b95 0x1e8a3f8c03f0975 0x1fc23d1c2370462 0x124424d47f1807a))) (q (q (w 0x1fa60c687e88fe7 0x1fd61c083870941 0x12822d2c4fd0b49 0x1ddc2cd450b8a16) (w 0x1fde248853e8eef 0x1fb23fcc01903d1 0x15dc15f47ed842e 0x1ff62c1859c8ff7)) (q (w 0x1f423ffc3d307d1 0x148429547d187a6 0x200e27f85309003 0x172a402c43f0d75) (w 0x19da2e5c43f09fe 0x752403c6930f86 0x75626484c5049a 0x16b23bcc779053d))))) (q (q (q (q (w 0xe8424248098452 0xcea405c3b706c6 0x11a4242433b8722 0x12fe25f84c6901b) (w 0x412407c0ed053d 0x202408c0070bc6 0x88c0138397029e 0xa8a013c0a9015a)) (q (w 0x15d413740a98ace 0x88e27f8776829f 0x1a82137c46707f9 0x130c0eb42a389b6) (w 0x18da261c053049a 0xf2429844db867e 0x146c1a084b69027 0x3b42a7829e902b))) (q (q (w 0x5ec1e48486902f 0x92c2ba81d68793 0x206e28885ac9033 0xc6a40ec17905b5) (w 0x1ebc375481f8b6e 0x20862b7857e8f5f 0xfc401884a70675 0xa7c2aa85590b5a)) (q (w 0x131406084c68677 0x129e1e886ea8183 0x208e0728069024d 0x170627784950b81) (w 0x1e72085c2510215 0xf0c298479d83a6 0x13bc24a80c0904b 0x13bc2bf48278ade)))) (q (q (q (w 0xca424f48298ade 0x20b63c083189057 0xfaa417c727063d 0x1a9a210c41b0842) (w 0x20c618f831b05ba 0xa6a3ccc4670f31 0x122418d48338342 0x20c6418829a8913)) (q (w 0x20d62b284570b59 0xa7a41bc06d024d 0x19c0fe48398ac2 0x20f618483189077) (w 0x16a241fc067024d 0x9b418f48418b66 0x211607381529087 0x1692423c43f07d1))) (q (q (w 0xaf22d2c49b085e 0x119c1fd4849839a 0x213621785ac9097 0x15ac0d080dd0541) (w 0x89e11381aa8543 0xa72427c6fb055d 0x1c62428c1a10502 0x15d415c471984c6)) (q (w 0xe1c20d836e90a7 0xc601881aa90ab 0x205242bc4950ccd 0x34c2e4481589a6) (w 0x38c06148598196 0xb7409d40c387b6 0x124088809681c7 0x5ba024c099056e)))))))) (q (q (q (q (q (q (q (w 0x16c4054409781c6 0x9dc00e88108133 0xf9c14a829904e6 0x4ee278885681c7) (w 0x17dc08187d50329 0x5be308860d0b8a 0xbbc149821d0b41 0xabc02083fe87b7)) (q (w 0xd1425d48578206 0x21762b6880e90b7 0x169a36dc0eb0db5 0x1202229c4530a2a) (w 0xe4419c485f885e 0x218e21f870090c3 0x219619484e10f51 0x12ac25783910e89))) (q (q (w 0x21462b5885090cf 0xd5a434c35b0901 0x21b6263886b875e 0xe661cc822b0a29) (w 0x1f62437c3f30831 0x95418f47d9887a 0x21ce02b836890e3 0x2102060c56f0181)) (q (w 0x15041ca48418ace 0xb62b3802c872b 0xa8243ac5b30e51 0x11243f742a18506) (w 0x21de0c587148fdf 0x21e6218843d06dd 0xa5a1ccc39902ad 0xf443ac487b8326)))) (q (q (q (w 0x21fe2b8857e90fb 0x220616682cf0555 0x8dc11987730971 0x1dce1a284b68973) (w 0xfec1b183cf0e55 0x220e29c83ea8e57 0x1854442c64508dd 0x3ec13d82ae910f)) (q (w 0x222e11e85209113 0x22362dc85d901a9 0xcfc3a9839f06cd 0x8461088196911f) (w 0x1bba448c4470791 0x119c36846ef81da 0x111c2d048938d32 0xa0c41d800e912b))) (q (q (w 0x98c076856d053e 0x47c12887bc912f 0x13dc41e81270632 0x98c39d889703ea) (w 0x20cc20a840d0dde 0xa0c2ab854f0d52 0xa6c0cc856d053e 0xa7c140820d01da)) (q (w 0x15b4076829b0332 0x3ec081888c823f 0x8c411e852e83eb 0x14bc10b84728ddf) (w 0xf408347bd8a52 0x120a44bc2ad0556 0x1b32241c48506fa 0x70a242c415081a))))) (q (q (q (q (w 0x5a2366c5c50c0a 0x121435f4899810a 0x1be415e44858af2 0x226e42c836e8d7f) (w 0x22760ca85c50bf5 0x14ba43fc87f0d79 0x1244415489f8786 0x228e2b786e29143)) (q (w 0x2272115c22b02ad 0x229614982950032 0x167429b82950d5d 0xfb414884a0914f) (w 0x18e2270c32909c2 0x22a61a2834710b2 0x18da455c0b11119 0x1d2a456c46508c2))) (q (q (w 0x15c415b82bb038e 0x113406887908e97 0x22c6191873e915f 0x7b2424c5751091) (w 0x13c425548b38316 0x22de1ab84ca916b 0xaaa45cc1190579 0x1bf245dc2730376)) (q (w 0x110424346fd8586 0x60c3d048bd82f6 0x22fe283871e8f43 0xce2460c119056d) (w 0xc425448c3805e 0x39409340318956 0x231e07d83fc918b 0x136028804d02e9)))) (q (q (q (w 0x13e027804b02e9 0xada464c09b0d49 0x44c09348cb8222 0x1ebe1a287ae919b) (w 0x1f1e1a681030f8d 0xa72467c5f70c19 0x75a468c5410a9e 0xd620f8c04503e2)) (q (w 0x10cc240405380a6 0x10ce21f886486b3 0x1ffe19484370ffd 0xef41b48381090d) (w 0x18340dc85be91a7 0x160c20d859891ab 0x1614174859a91af 0x14bc10b852891b3))) (q (q (w 0x23761c3852891b7 0xb62096c12d05b1 0x18242ff48df84ea 0xca433048e18386) (w 0x231603588c491c7 0x16fa472c2410a5d 0x7043e348e78206 0x225c00385e291d3)) (q (w 0x23b621f859c91d7 0x1d1a477c21f0a61 0xca438948f1885e 0x23ce2ac840a8e27) (w 0x16fa47ac0470815 0xb0c3c648f781a6 0xe941cf852e8f1b 0xfec01f88aa91f3)))))) (q (q (q (q (q (w 0xffa47dc3d10de2 0x40c2e448fd8742 0x240620e853e91ff 0x190630b8641089d) (w 0xdba3fec4370ff9 0xcbc1f447ff8ffe 0x1b8c09086bc865f 0x15d43714903860a)) (q (w 0x8c40e24905857e 0x183a483c1e903da 0x3d448149098742 0x240e1d0846d07fe) (w 0xb2485c04103d1 0x80c13e402d8b66 0x8040e24203832e 0x241c108819703d6))) (q (q (w 0x16262c4853e84fb 0x17142ff85fb04f9 0x8440f5490d8b7a 0x1fb43ed421183d2) (w 0x187a3edc53104b2 0x241a103c2f7040e 0x18241d285ff096e 0x7a40f682310e3e)) (q (w 0x1e2607387888c3f 0xca41f647ed8d0e 0x9f2488c3d1121f 0x183c31b85f30c02) (w 0x245607387349227 0x245e29f82a70421 0x18e42f9860704f9 0x107448949198926)))) (q (q (q (w 0x243405c89190a7e 0x17ec20e89169227 0xcfc39f49178c72 0xcfc489491b8656) (w 0xfc1c083d10656 0xf441fd84a706ba 0x171448b44a78de2 0xf44195891b0b92)) (q (w 0xfc07d834506ba 0xf441fd84a70702 0x152442044a78de2 0x9fc15e86d90dd2) (w 0xc7a420c6af0d7a 0x1b6437489138b66 0x247635486bc922f 0x1b7c073891f8ad6))) (q (q (w 0xfb2490c6af0d1e 0x24441e883eb094e 0xd2c0db871e894f 0x1a3c48a86bc836f) (w 0x248e168853e922b 0x14a2492c7890d1d 0x1aba1cec39d0746 0x15e44374925924a)) (q (w 0x129c04d892787c6 0x24a63cf82ba894f 0x33c21c844b0e7d 0x1fe600987f88897) (w 0x24ae009801903d9 0xe72354c56b0d51 0xc8c1b7492d89fa 0x24c612b860c925f))))) (q (q (q (q (w 0xa62499c345120d 0x7b249ac1850426 0x85c0f6493786ba 0x198410f82f6842f) (w 0xca448646618942 0xd74499490d8036 0x24e62de85ff1267 0x18340db8601120d)) (q (w 0x97c30941b783d2 0x24f623c84189277 0x9640f5823d0a59 0x143413a860d0a5b) (w 0x18f420e84370a7e 0x196c1a2891b06b6 0x17242df85c506ba 0xf440c4818b030a))) (q (q (w 0x24e41f6493f8702 0x1bc41e883fb007e 0x10dc17b4939858e 0x170c0db861b0872) (w 0x7a40f689350462 0xa6413a8939002e 0xfb41c0893f052e 0xf441fd803f07d6)) (q (w 0x183a2e1c2c70de2 0xe04227863f067e 0x186c1a28492926b 0x107421b853f05ee) (w 0x18cc31e461b87a2 0x14fc49cc33f068a 0x24fe1c089350b2a 0x197c28685210a51)))) (q (q (q (w 0xd141ad86350cae 0x10dc30d853f040a 0xf4449f836d083a 0x18cc2c4436d8702) (w 0xb9c2c4c33f1272 0x6141b6831d0872 0x9dc14b82950316 0xfac1f683810b86)) (q (w 0x129c16383d107f6 0x97c12c860c86db 0x112421b86368873 0x97612e89308b87) (w 0x71230dc1811131 0x195e10282d10fee 0x1fde1a2835d1219 0x186a486c1b11081))) (q (q (w 0xb541be836900be 0x193416b844f040a 0x5a216bc643083a 0x5a211dc2390476) (w 0x8ec0f382350466 0x24c417f88989263 0xbfc20f812e85ff 0xa3c483805f0302)) (q (w 0x170c16b853f04ea 0xfec19f83451152 0x1754312885907a2 0x17fc2df85ef0bce) (w 0xf9c06880d30b7a 0x8cc0c0816885af 0x2920b4c25d046a 0x8d611d818102ba))))))) (q (q (q (q (q (q (w 0x34c40882c705ad 0xf441fd803f0162 0x8d40f5423b8de2 0x10942c3860d02d2) (w 0x61414780730a7e 0x22a419189331236 0x3441e8835d06b6 0x16fc2f785d11022)) (q (w 0xfc06985bd0bfe 0xb1c11d83e90162 0x1ce37883d107f6 0x107c10282cd0c35) (w 0x1fd4227866100be 0x1d6447185c3120e 0xf4419f83450652 0x62c30e85ef0baa))) (q (q (w 0x16f432185ff00e6 0x34c42c88110b7e 0xdb405882c701a2 0x1bc41e883fb007e) (w 0x5a622583e880e7 0x8d61e8833f0fee 0x23ea11dc4990a51 0xfec01f80b1046a)) (q (w 0x71211ac6f107a2 0xcfc1a2836f0c0e 0x248427f87e8838b 0xfa40d8842f1082) (w 0x4c00d801903d2 0x3d41b68235019e 0x1ce03986f107a2 0x1ce039809b0db1)))) (q (q (q (w 0xe0448d863d1201 0x1c541f583ed0316 0x33e1a283d104e6 0x10b411ac1df06d1) (w 0xbfe168864c85af 0x10e40f3436d883a 0x6cc0f3441f9102 0x34c0c48714884b)) (q (w 0x12642e280ce8933 0xdf416a82d68ba3 0xf9c20e844f0c9a 0x7aa16bc0d10c86) (w 0x5bc0d9842d0466 0xd74191836f0b0e 0xf440c282d707d2 0x24da16bc33f04e6))) (q (q (w 0xdb417b83e90426 0xf4416b829305a2 0xfa2168c0d104e6 0x170c2c182d7925e) (w 0x9cc454853f05a2 0xb4619f861d07a2 0xda21b6c7b503d9 0x14841b681e10a4e)) (q (w 0x170c33082051102 0xca43ac88e30ca6 0xcfc1a282d10316 0x18742e4866507a2) (w 0x174406884990b7e 0xdb616280fb0206 0x5a2293c3830b41 0x1d620b4c1ed06ba))))) (q (q (q (q (w 0xb5429f45d18896 0x5fc38b814a8c37 0x84405282a70a7e 0x112c1f4835d06b6) (w 0x86410d8201010e 0x179c2ea8169032e 0x17142fd85bf0bde 0x8540bf814a810f)) (q (w 0x161c306825d0426 0x6cc153853f0e2e 0xd74191891b0422 0x18f4043844b07d2) (w 0x23ec080833f068a 0xf441fd836d094e 0x17ec2df85ef0bce 0x1bc408180fb0b8a))) (q (q (w 0x1742043c073058a 0x23ec04383d1067e 0xf441fd836d094e 0x1cc37880fb0206) (w 0x29612a8916810f 0xdb425380871256 0x1cc16286f107f6 0x161449d416987a2)) (q (w 0x10dc31a836f0a7e 0xda41be81690b86 0x6c1f4892b067e 0x7a415381bb0366) (w 0x129c04380190026 0xb1437883fb06da 0x2920b4c3d100e6 0x24ac0b487e909fe)))) (q (q (q (w 0xfec1b684a7010e 0xf4403982c50de2 0x21e43483e880e7 0x9dc2c489230529) (w 0x2961e889391236 0x10f443c885907da 0x21c19f83d10862 0xb1c37883fb007e)) (q (w 0x10fc043416987a2 0x1cc1e883fb02d2 0x23ec00987a4810f 0x110404384a707ce) (w 0x21a41fd408780e6 0x21c03983d107d2 0x1abc39a86bc810f 0x16fc30e82f682d3))) (q (q (w 0xcc410f827704ea 0x194414b8299087e 0x1d3416383eb07da 0xcfc43c417f8316) (w 0x1bc401f817f10b2 0x21c3ac83d107f6 0x24920bfc3d100e6 0x1cc21782158882)) (q (w 0x1d640bf8087092e 0x1ba2039c3d1010e 0xd1c052408782d2 0x5fe02581d6814b) (w 0x86e19183471235 0xdbc1ff80ff10b1 0x32c1e883230436 0x242a1b6c46d08d6)))))) (q (q (q (q (q (w 0x3fc1ff84a78072 0x11b4235836f10b2 0xd40f4458787a2 0x129e25383ff007a) (w 0x14c22e8c04902e9 0xa411345d58706 0x1f042ea836e844f 0x29407f83fe8bab)) (q (w 0xa540c482770b92 0x18761b783d10532 0x1ba436f8563105d 0xb9c176871f045e) (w 0x10bc23686410c3a 0x21d42e8422f8702 0x1a6444381110736 0x117c36c83050d7a))) (q (q (w 0x8be1c0822f0dd2 0x1ba42d9c5b30db1 0xfac1f68421045e 0xc1418d422f87a2) (w 0x19fa30ec36d0ba3 0x1af436c88750ea2 0x11ac1f4864106fa 0x16cc2e8861d08da)) (q (w 0xf4411780d10dd2 0xfcc1f18579127a 0xd9a117c2c700e6 0xbb414c461d80b6) (w 0x9dc2e44661830a 0x194414b833110aa 0x1c5e0c583eb07da 0x1d36236881107fd)))) (q (q (q (w 0x1c5c19882770742 0x62c1e883ed052e 0x106c456844e8663 0x190c19483e90fea) (w 0x34c06588590b7e 0x62c253833101a2 0xb1c03983d1045e 0xffc07d85b8845f)) (q (w 0xe0422789350c7e 0x1c5e07d80ba8c7f 0x14fc1d284bd0c79 0x192c067836f0366) (w 0x1c2e285c902de 0x126417381410e2e 0x9cc14a842110ae 0xf441f583ed0702))) (q (q (w 0x33e1638715030a 0x2940a0c0fb07fd 0x33c31f88ad0b7e 0xfac1f684210702) (w 0xf4413988570932 0xb5432640a5858e 0x10b425e86390a7e 0xbfc29f40cf84e6)) (q (w 0x6ec0ef86390526 0xe7c1d28367019e 0x1924139846f0742 0x1b7c2b184ae819f) (w 0x220414981830dd2 0x13e425e851d0606 0x18f425a81bb1176 0x108c29f88a9091e))))) (q (q (q (q (w 0x189c2e28859019e 0xdb419080cb000e 0xffa16ac3d104e6 0xf44067810105a2) (w 0x106c06585bf10b2 0x2942bc82d507d2 0x9cc42b849900e6 0x33e11782c707a2)) (q (w 0x1f64298826102f9 0x21e41f4837b0706 0x33c2338465115a 0x21642dc85bf0bd6) (w 0x1cc05280d10196 0xf4413988570932 0x113a052c22f058e 0xf443ac87f50836))) (q (q (w 0x216432180d10316 0x22b443c832e819f 0x21642df80cf08ca 0x2940c587150196) (w 0x8bc139849910ae 0x296163807307a2 0x172448d874d06dd 0x11ba067c3d104ee)) (q (w 0x18542e4864501f2 0x77c1b3422f86de 0x90a168c639097a 0xc041b381e503be) (w 0x11b416886290c26 0x8bc1cf83a7074a 0x165449f853f07fe 0xa5c14a818505d2)))) (q (q (q (w 0x112421f831d019e 0xb1c1f6842107d6 0x9640f540cf87a2 0x6d638f805b036a) (w 0xe7c1ff803506cd 0x6d417fc3a105ab 0xb1c253818504ea 0x24fc16a81b4865f)) (q (w 0x614197829505d2 0x10fc18e80cf094e 0xfb421083eb0892 0x187a067c3d1058e) (w 0x9d41778231036e 0xa640f481ed0a76 0x40c48017052e 0xfb42108449019e))) (q (q (w 0x33e1e882c707d6 0x161c408893307fd 0x14dc1f3859f0706 0x129c2de85ff051a) (w 0x32c06983d1051e 0x170c40888fc836b 0xf4425385bf0b0e 0x6de22480cb01a6)) (q (w 0xb1c14781b507d2 0x14fa0dac0cf07a2 0xffc10d88a90846 0x32c069836d1022) (w 0x8c606781b507a2 0xbfc30a836d1109 0xa443fe852707a2 0xf441f38231094e))))))))) (q (q (q (q (q (q (q (q (w 0x1cc16380a5019e 0xb5602d8768851b 0x294118828d068e 0x4141ff423180e6) (w 0x178c1d0846d051b 0xf4442c800706de 0xd92197c0cb01a6 0x59a227c34700b6)) (q (w 0x4bc12b82330302 0x18d429f85850e3e 0x1041a6803b03d6 0x17a407f83ff0072) (w 0x1914237836f0be2 0x10fc1e885c30c2a 0x4b201dc4490836 0x18942f3860d0602))) (q (q (w 0x9642c9853f0c6a 0xf40f584bd0a52 0xe9423683ff006a 0xcbc01d83a1073e) (w 0x11240db81850522 0x6d411883e90836 0xc7403980cf0196 0xee1e882c7014a)) (q (w 0x129c19881b70eb1 0x1cc1e8803b0316 0xb4201dc0a5058e 0x3ec1cf83a50b92) (w 0x24fc29f83ff045e 0xa5421f84490b2a 0xfac1f687150842 0x9cc42b8499063a)))) (q (q (q (w 0xd8a067c2c707a2 0x170c096c3a1073e 0x33c06585bf07ce 0x12641e8827310ae) (w 0xa4420f412f858e 0x14fc31c87fd0376 0x126406585bf0846 0x9cc42b80cf10b2)) (q (w 0x18420dac2c707a2 0xa44174825d084a 0x121c1ed85a102fa 0xdbc237837b0706) (w 0x6de3248273058e 0xb1c14981e511f1 0x8cc0f3422f84e6 0xbbc30881b3085a))) (q (q (w 0x14fc2c2822f0522 0xe941b387b10c72 0x6d40db83a1073e 0x17ac09783e906da) (w 0x21642dc85c50b7e 0xc7403980cf0196 0x9cc42b8499014a 0x33e01d82c707a2)) (q (w 0x6cc39082330859 0xba417785c50c22 0x62c38a82930196 0x9cc24c8857019e) (w 0xf4416380a50076 0x1f341ae827c8077 0x172405c80a587fe 0x4be39c8840819f))))) (q (q (q (q (w 0x17ec302832b019d 0xe04210863306de 0x33e1e883eb07da 0x7400b8603120d) (w 0x2e408288110bc6 0xe9423683ff096e 0xfb429d80cf0742 0x17ec10140cf87a2)) (q (w 0xe841cf861c836b 0x425381b50c66 0x10841c080cf000a 0x33e1e883eb07da) (w 0x1ba40dac9150d5d 0x26c36c803b0882 0x1cc06781b78e02 0x3e405d40cf8076))) (q (q (w 0xf41ff40bb8252 0xd1c094c05b0422 0x417f86330bf6 0x7a40d8812e8407) (w 0x1724008801d002e 0x1854322846f0176 0xe04101836f0c82 0xfb421083eb085e)) (q (w 0x12c40c412f87a2 0xec067812e8097 0x243425e40cf80e6 0xffc35780f51206) (w 0x10bc06783a1074a 0xec03983d107d6 0x11040da40cf836e 0x33c37483d107d6)))) (q (q (q (w 0x80c39f40cf8076 0x292097c46b08da 0x29605885fb0c0a 0x6c097866f0406) (w 0x1fdc1ff41b588d6 0x6de00d83d11022 0xc8c1018633014a 0x5a2052c3d10036)) (q (w 0xec06786e9018a 0x4bc13d80ba819f 0x108423686410656 0xf441f583ed0702) (w 0x3ec32c40bb858a 0x1f0c28783cc82d3 0x1b7c34c848d0b56 0x16cc443839b0db2))) (q (q (w 0x5c0f4422f88be 0x7a644485c9003a 0xe042178421045d 0x2ec1e883eb07da) (w 0x32410d40bb8dd2 0x1abc2d980a8845f 0x8c605d80c50153 0xe410842338dd2)) (q (w 0x16f408181b907fe 0x8c406742578bea 0x76c039803b0b22 0x97613c853e8463) (w 0x14a429882370a41 0x17241b7837b0706 0x1cc118846108ca 0xb1400d82570cba)))))) (q (q (q (q (q (w 0x76c01d8591019e 0x86c1ff423787a2 0x33c1e882370206 0x1cc11884610b22) (w 0x186c2c4423783b6 0x5a41ff83231272 0xf4411b80fb016a 0x11842c880cf058a)) (q (w 0x8de0ed80730462 0x8c42308465125d 0x6ec3e381e900e6 0x76c2c880cf058a) (w 0x16443de4237846e 0x22243fc80d48523 0x6ec445829085a3 0x198c2ec82d10523))) (q (q (w 0x11ec21e86330c1e 0xf4411b83e90882 0x164406782c50076 0x1cc118846108ca) (w 0xa440f4423783b6 0x18cc10188790cc6 0xfac1f6847b087a 0xb1401d83d1046e)) (q (w 0x11842328591019e 0x8c60ed80730462 0x49a11bc2791245 0xa4635e88930222) (w 0x10620cbc21d032d 0x11e4493431d87c6 0x107e44587bc8663 0x1ad436986a90d55)))) (q (q (q (w 0x182a293c09b084b 0x17e4249853f059e 0x235c3fe81970be6 0x6c06780a50846) (w 0xec17f84a7000a 0xbfe1e881db00e6 0xffc29f835d1231 0xf440db80b1016a)) (q (w 0x108c00d81db0076 0x76c01d8073014a 0x2c440840a585fe 0xbfc05288fd036f) (w 0xf440ed801b00e6 0x29419181b4814b 0xcc4293807307a2 0x2960ed803b018a))) (q (q (w 0x183c2fc83a10251 0x406a85d90bba 0xe844434001800a 0xa32094c1b707fe) (w 0x181430a85c70742 0x4c00c89070bfe 0x149c00081290006 0x9642984003818a)) (q (w 0xd7c094c5290a42 0x2d41ff853f0b26 0x149c44688ab04fa 0x6d63198663018a) (w 0x6d40098019120d 0x170c2fb86010c6a 0x1124000800308da 0x2941f4844d0836))))) (q (q (q (q (w 0xec1e880cf0a4e 0xcc406281db00e6 0xe1a383fe8003 0x6d61e880a58206) (w 0x10e4094819703cd 0xec153821106c2 0x65e13c81db058a 0xbcc2cf821d042d)) (q (w 0xd7410881b30c22 0x14fc13c819707fe 0x18e41b785f30846 0x17242df85b90b8a) (w 0x95c32e8073036a 0xf440ed803b058a 0x3d43c1888e832f 0x3240cb83a107fe))) (q (q (w 0x3140ed807307a2 0x65e00d83e70002 0x18a418182cd0b39 0x221c211853f0c72) (w 0x2d444481690366 0xffc1d081b5111a 0x1cc1e8819703ea 0xb1419881db0076)) (q (w 0x1ba400d83e70002 0x14ba0cbc3230462 0x6cc17d861104be 0x22240b4835b1116) (w 0x6c337812f0cc6 0x76c039803b08da 0xb140cb810107fe 0x1f6a097c3d10002)))) (q (q (q (w 0x4041ff846b045e 0x8cc097838306f6 0xf9c0398331032e 0xf440ed803b0002) (w 0x221c22486e8825f 0x8c40ed80730836 0xf4409783e90662 0x184c05b82d8832f)) (q (w 0x165c29f86390bd2 0xaa412f85290b26 0x24ac3fc81b3054e 0x106c01d844d03ea) (w 0xe7c09783a507d2 0x1cc0cb83a107fe 0xf4400082c503b6 0x14aa05bc2310dd2))) (q (q (w 0xbec2c9861104be 0x2d605a81690a7e 0x24aa0cbc58504b9 0xb1405a41b584be) (w 0x65c30881b501aa 0x198c168888b0366 0x170c33785db0c6a 0x11b4119844d0892)) (q (w 0xfa4198803b016e 0xf4400082c5025e 0xb52000c1db00e6 0x2d61b785c9068a) (w 0xe0c24381430b41 0x119406480b506f6 0x10fc0ed807308c2 0x2d61e888470036))))))) (q (q (q (q (q (q (w 0x177c3e680b101a9 0x1f6a05bc01b06de 0x2d405b837b0706 0x33c05ac43f108e) (w 0x401d83d1058a 0x76c039846108ca 0xec1e880b4816f 0x1cc23084650002)) (q (w 0x172416b40b583b6 0x1f1c3fc888d0896 0x2d406781bb1112 0xf442328461016e) (w 0x40ed803b00e6 0x26c1628424816b 0x2d406281db0076 0x1abc48f86de8137))) (q (q (w 0x2d606281db0076 0x1f9c155851d0605 0x6ec3d884bb0a76 0x113412b8623068a) (w 0x76c01d87f9111a 0x40dd88890f8e 0x26e1e8809b016a 0x26c1e881010f99)) (q (w 0x49a04dc001016a 0x17cc10880570f9e 0x22243fc87c70b72 0x26c06782c50376) (w 0xec1e880c50002 0x1d5c490400183b6 0x26e00081db0076 0x2d6093805706cd)))) (q (q (q (w 0x3d405a80e70d1d 0x221c1d0839f07fe 0x218c22480730842 0x1d5c0ed83d107d6) (w 0x5940b440b58002 0xffc10d827b0e2e 0x10841f680b50202 0x26c16281db00e6)) (q (w 0xec357800107a2 0x6ec20f409b83b6 0x80c31981e90cc6 0xfb423d843d10f2) (w 0x2ec232846107d6 0xf4404d80cf058a 0x40ed803b00e6 0xaec02581748003))) (q (q (w 0x9fc088830d056e 0x26e2b584b28097 0x2d61e887590001 0x205bc7ed0d55) (w 0x2ee05a83e70446 0x2160c0808502cd 0x7ac04f80a302cd 0x195c042875100be)) (q (w 0x17c417a8205059a 0x221c2eb86070c42 0x2cc1ff83a10ffe 0x106c1e880050162) (w 0x126c29d844900e6 0xf9c2cb84a1030e 0x10fc22680b71192 0xec24b80b5085e))))) (q (q (q (q (w 0x8ea042c00103b6 0x1764307839f074a 0x126c250808501aa 0x106c05d85970fd2) (w 0x4226844900e6 0x2d41f381db0076 0x21600083d1121e 0x27e38f82fb110d)) (q (w 0xca404f81870a15 0x5a41ff81b30742 0xb141e880fb1112 0x10fc00080850fde) (w 0x28e0ed80730836 0x1ee4059c3290001 0x24242ec40b78002 0x640fa80d507fe))) (q (q (w 0x28c05983ed016e 0x1cc1e880b50836 0x2143f781db0076 0x11343ac40738002) (w 0x41e88073010b 0x125c01d821480e7 0x40ed80b5085e 0x125c01686e88147)) (q (w 0x10bc05186d90002 0x1abc0ed8073016a 0x215a000c1db0076 0x2164016c2730586) (w 0x16602c83668077 0x17c442c821b02fa 0x1ce06580d10baa 0x5f2051c0010d49)))) (q (q (q (w 0x11e418e40b384b6 0x21c403940b587e6 0x1d5423f88330d5e 0x119c23284610b6e) (w 0x1b7c062857908f2 0xf4443e80a307d2 0x13c40df86e280e7 0x6c417481f90c1a)) (q (w 0xb421685bf114a 0x83c0ce82c304e6 0xc6441e82f9060a 0x122205bc6990dbe) (w 0x1c6409a81530612 0x1a3c34c80b704ce 0x1abc06880cb06da 0x6c03986d91066))) (q (q (w 0x31437486df07d2 0x28c43e800107a2 0x2cc30640738e02 0x1c6418c40a38bde) (w 0x7fa05bc3090167 0x1c6205dc83d033a 0xc7c18d815305ba 0x2a4068868f08aa)) (q (w 0x2a636c85b3018a 0x1c9c428858d08a5 0x244c13186470e32 0xc1c38c40c98ace) (w 0xfaa067c31f0636 0xf4435283310152 0x5d2039c0730002 0x24e0878093012e)))))) (q (q (q (q (q (w 0xa4a01dc3d10075 0x3562ce80978a6e 0x16b403b80790a29 0x1ec007407982ae) (w 0x54c09a8133041a 0xbbc04f407b82ae 0xec37f866b05fa 0xa01dc36f0586)) (q (w 0x4d4106400381fe 0x27e0ab815300ee 0xfb2097c7a30e3d 0x11bc1c0864910b2) (w 0x6520b2c41b110e 0xe40b241678be6 0x606096836906c6 0x1c542dc82ef02cd))) (q (q (w 0xf9c194832b01c6 0x221c1cf82c30302 0xffc07d84490836 0xea071c8870742) (w 0xee224841b08da 0xa6c35c81991251 0x1a9407780e70e72 0x1cc226868f0002)) (q (w 0x59e35e86af04fe 0x60618983110419 0x5c402481351059 0xc14088839b02ea) (w 0x1af422f8699110e 0x61e09d86e28093 0x3e41ff87cd067a 0xc19586710b7e)))) (q (q (q (w 0xcbc1f641b587a2 0x11b42e181b50006 0x1a9420d83d10092 0x1a3c21f84490002) (w 0x59c35e8073089a 0x19c40c187b88007 0x39c419829b0dbe 0xb401d80e28093)) (q (w 0x106c1e880490d5e 0x10fc22480010d4a 0xc039844d0d1e 0x5c409a80b28007) (w 0x110418281110d1e 0x117c1f984671126 0x16cc067403b8d7a 0x1a9403986bd0076))) (q (q (w 0xee00186e90002 0xa6c2aa81a100f1 0x322024c567053e 0x1a9403cc6d90b66) (w 0xcc400186e90002 0xbe42d9831a8167 0xe341e640c98dfe 0x16cc24687c30b56)) (q (w 0x32434c81650736 0x2cc35782c3005a 0x1ba401d83310db2 0x117c039842f0006) (w 0x160c29f400387a2 0xfa43ac821b1152 0x7bc257403b8b86 0x1104347407383e6))))) (q (q (q (q (w 0x3c15086708167 0x1ac03383c706d2 0x20dc093867f00ae 0x39c3ab868e8193) (w 0x1bc407a80c9018a 0x249c23c80790dd2 0x435280030d5e 0x13fc270877680f3)) (q (w 0x1b8c09d86df0ce2 0x1a941e8833d068a 0xf4435e83fb0002 0x34c2df803a8193) (w 0xcfc07d802d04e6 0x1bc41e880c907f6 0x86a01dc00300f2 0xec1f683eb086e))) (q (q (w 0xf4406480fb07f6 0xee00180790de2 0x7410c83291139 0x3ec38a829507da) (w 0x1af41618273005a 0x1ba42d980a9019e 0x249c23c86f10076 0x1a9400183d100f2)) (q (w 0x147429740018002 0xee3e5820c8007 0x22240b482390385 0x1fc2aa871a80f3) (w 0x55c14f80490332 0x12607785670536 0x54c054c135016d 0x32618c8267016f)))) (q (q (q (w 0xc641cb826d00fd 0x2a418480b702a2 0x19c0878126816f 0x71c0e681f081c7) (w 0x4444658319024e 0x99c1844135861a 0x22c20b2c31b063e 0xd41b241678656)) (q (w 0xa4a01ac34707fe 0x16fc2e14169843a 0xfb41f480cb01a6 0x71e1be8362836b) (w 0x7be279886d0991 0x1eaa0f8c7ab098d 0x123c26441f384a2 0x1be40f9866683eb))) (q (q (w 0xaf42ab82b709e6 0x10fc1f541f38ae2 0x80e279882083f3 0x2da102c19d0d89) (w 0x1b9a077c0ef0e46 0x1b1410642118002 0x7fc12288510ebe 0x105c108421583f6)) (q (w 0x86e21f8758842f 0x1a1a111c6f70f75 0x10fc43e4085810a 0x85c11183d1010a) (w 0x1ac033800e810b 0x72438c81fd0447 0x13cc25982810506 0x60c0cc88a10dc2)))))))) (q (q (q (q (q (q (q (w 0x1d620e4c5610f76 0x1b5c0e4868d0882 0x8441e88217010a 0x1eec0d086de810b) (w 0x20cc36f41c9810a 0xf443cd8686842f 0x85c062841703f2 0x84404281c907a2)) (q (w 0x105c2dd86d68393 0x1eec3468833018a 0x2140e486dd0342 0x22b2042c21107a2) (w 0x26404241c98b7e 0x31448840998422 0x85204cc6df0132 0x13d415082230342))) (q (q (w 0x21604282110132 0x12bc255802f10c1 0xa040cc820c8133 0x22fa10ac29f0536) (w 0x21435742178a0a 0x88e2d88202810b 0x1b32117c5a507d1 0xce43a142318dde)) (q (w 0x8ee213845c8467 0x95e419875f0131 0x169c18d85110611 0xfb4147849e84b7) (w 0xd1c39f425d8a7e 0x7be0e681ee84fb 0x1cb20c0c1810e95 0x1e9c007428d803a)))) (q (q (q (w 0xe440358744851f 0x7ec12281d88543 0x99c18c41d983fe 0x1c3410841818302) (w 0x3240b5815283f7 0x5ae24a88668193 0x7ea0dac1670369 0x8e43f040b5816a)) (q (w 0x762122c2af03ff 0x5ae2af81a302d6 0xf4423284610369 0x44444986f0836b) (w 0x6020ecc3f301ea 0xfcc2338893060a 0x1d940fd4181854a 0x7ec05a81d90302))) (q (q (w 0x5ae27a816a8303 0x5ac0ecc67107d1 0x43c084800f00d6 0x10fc1e883f31126) (w 0x2d40c080f50de2 0xeb4007410983f6 0x38c347806b076a 0x3140688127106e)) (q (w 0x1b7c371882707d6 0x2141e887590156 0x40c0da416b887e 0x1af40b580fb036b) (w 0x2141f9845f1126 0x7ec21f80b50e8e 0x438881810212 0x4262b881ee816b))))) (q (q (q (q (w 0x8420b5c4170da9 0xf4410d818188e2 0x7ee06786b683df 0x2aa0f7c1ef0dbd) (w 0x1bac1f580cb036a 0x157c2bf887f1146 0x2141e881ef09ea 0x60421f8211016a)) (q (w 0xd2c39f40ab8dd2 0x7043a040b5869a 0x6d646781948303 0x8420e0c219040d) (w 0x5aa055c0ab0b62 0xefc320416b8406 0x9742c0822e83df 0x86e1e883290922))) (q (q (w 0x1ad2068c0d10d1d 0x86c042422f882e 0x1b8c05581fb0156 0x1574101887f09ea) (w 0x1c1c34c40858156 0x214055834502ca 0x1864137869683f7 0x80c1e881fb02ca)) (q (w 0x214152855d0156 0x2ac0fd816a810b 0x1c9a042c0850aba 0xa40a8416b848e) (w 0x80e1e2875083f7 0x7661e884ef03b1 0x86e0dd82c10859 0xd1410d884b0609)))) (q (q (q (w 0x1c9c21781d90dc6 0xc7c18d82f9048e 0x15fc1e886a50db2 0x1da20ecc4170aba) (w 0x2140ec421b80be 0xc24080869883b3 0x169c112831b07fe 0x228c35e8345063e)) (q (w 0xf440ec85490ae2 0x21f435641d98aba 0x8942178726844b 0xc6c12387870aba) (w 0xa04252425d863e 0x1abc323820d0b1a 0xc6c18f824704ba 0x892123c55d0afe))) (q (q (w 0x4040574225872a 0x96c45186bd0d32 0xf8c2d4842f044a 0x15c42a4855d07e6) (w 0x2160ec8085048e 0x212057c86b03a9 0x15743ca40858b62 0x228a0ecc085099a)) (q (w 0x2160ec808509a6 0xf441f441d98422 0x8961dd84808423 0x1a92042c0850dcd) (w 0x13a41514247858e 0x976142885284b7 0x1a920fec71903f9 0x139c042426f89d2)))))) (q (q (q (q (q (w 0x139c000408583b2 0x7c60f884c883b3 0x1afa0d0c1a104ad 0x11442d642578aea) (w 0x61414942a38b16 0x3960728784854f 0x2540488253116d 0x25613d87168123)) (q (w 0x682049c00d0125 0x92c04841a18ad6 0x92e0df84b88123 0x712002c00500f1) (w 0x159c06f4079868e 0x159c22b833a81bf 0x2520e2c0f30536 0xbc4457409587b2))) (q (q (w 0x24e1ba809284a7 0x1ae206dc0db0f1d 0x17439f427b81ce 0x13ac1b18365077e) (w 0x6b62b381ac8553 0xb4635284d90dc5 0xb5e2a585570575 0xb6636f84cf0dc5)) (q (w 0x1ce216ec11105ad 0x194217ac2a50db6 0x3c40ab42ff89c6 0x23c0ba407580ea) (w 0xc6c0b5831e811f 0x5ae0e681f281e3 0x13cc08480510ccd 0x7ce24a88b48213)))) (q (q (q (w 0xc0e24a81a3066d 0x64c43d832d0e49 0x9d613a82948327 0x90a070c0e10f1d) (w 0x10420043118dde 0x1ef2189c103055e 0xc9413e431d91ba 0xada13ec36906ce)) (q (w 0x6140b7432f80a2 0x1620b7c2730316 0x176406b4059878e 0x3fc33641858b72) (w 0x6414940ff8b7e 0xf644634331830a 0x6dc1ec83fc866f 0x40c3ea433b830a))) (q (q (w 0x62c24e870e8697 0xd6e3cf864e869b 0x1f821aec2730e1d 0xbf447042ed85da) (w 0xdb6080840086c3 0x7a1bec2c10d49 0x16fc0c6832d00ba 0x10d419f83470c6e)) (q (w 0x1cac2228147028a 0x1114243401f8902 0x50c3aa4147877a 0x50e123834d05fe) (w 0x612043c5e5010d 0x204c33f418d866e 0x74c42942ff856a 0x154c3f183f0869b))))) (q (q (q (q (w 0x3a41cc8157106a 0x3fa1c6c4570aca 0x7a07cc66d01f2 0x51414c401f90be) (w 0x3fe0c587470292 0x21c2f28337003d 0xaec142882c803f 0x7a142c575061a)) (q (w 0x96c2b280850b22 0x16b4114883c803f 0xb6c07f801e8577 0x7e36f83c30d4a) (w 0xc640d8825509bd 0x1af41828111056e 0x3341a585be81ff 0xe4643b8273018e))) (q (q (w 0x18dc1c880ff1125 0x119c230846507e6 0x10bc12a82ba81ff 0xf0c2aa84870e3a) (w 0x1794357880f0536 0x159404283f31126 0x50a15dc14701fe 0xaec23e80ff0a02)) (q (w 0x3c031812681ff 0xc2415681a501ea 0x9c4141882d05f2 0x19fc40781ad0536) (w 0x224c2f286af010e 0x159404283f30b22 0x1a9415d817b01fe 0x7e36f801f04b6)))) (q (q (q (w 0x7c07fc38d0d1d 0x50e19b88fe803f 0x17240a186fb0625 0x11142404143866e) (w 0xf641ff42bb8782 0xd8c02e8332871b 0x11ca1c8c3c30ed2 0xd1409485210402)) (q (w 0x1854316865d0722 0x8061e187bd0c1e 0x11842c88085092e 0x1a9400f82db08ca) (w 0xbfc182882c8723 0x18242de82cb1112 0x7841a281290cba 0x234c1b1844f00ba))) (q (q (w 0x9641c0846706d6 0x121c1c3853104be 0x1a941c884830782 0xa542f2436b89ce) (w 0xcfc1fd872b0a7a 0x10d40a481450402 0xf0c240842f0576 0x174336865e8723)) (q (w 0xc841c387a50252 0xf5c1fb83f10402 0x1cac1a2833f079e 0xe561e18481085e) (w 0x5f429f863b0bd9 0x1af21ccc10104e6 0x27403b839906b6 0x27607a86e30d1e))))))) (q (q (q (q (q (w 0x1d4427e87a103d9 0xad433f82ff00be 0x3e40a181b6856b 0x197c0f2805d052e) (w 0x4a429887a50cca 0x16b410084fd0702 0x27429b8581083a 0x12541ca83fd056a)) (q (w 0xcfc1a383450dc6 0x7140ab872b0d5e 0x16441c8868f01d2 0x10bc24b8565010a) (w 0x13e204ec3c30902 0x60c25884ad092a 0x14c40f6832109fa 0x3e6130805f0ea2))) (q (q (w 0x1a941b5809d003d 0x78425d8128813b 0xe0c2de85310cba 0x1da41b1805d00b6) (w 0x119429c83d907ea 0x132c40b86ae8287 0x4ac04a81b1018e 0x199430485bd03d2)) (q (w 0x14b412f85190cba 0xc9c29885290252 0x1b8c2b287a50706 0x77c1768292812b) (w 0x9cc15682af0366 0xab417c882c8257 0x1abc40782710502 0x2562b280950256)))) (q (q (q (w 0x1af4095c1110509 0xcf41a38495012a 0x2563e683ff0dc6 0xb4c14980d90299) (w 0x10e413c88810556 0x3ec2dc85bf0bb2 0x2e414b40d98a62 0x36404381b71022)) (q (w 0xe0c29881e503c2 0xd8c02e805b070a 0x119c04a83f90ed2 0x8040a183f31126) (w 0x21424b846508c2 0x13c02a40958b22 0x234031810f009a 0x36c04f800f061e))) (q (q (w 0x1a3c22b80e900ea 0x224c07c867f012a 0x27422f847f08fa 0x7c2bc856507e6) (w 0x7e27386a506d6 0x1a941628247010d 0x7e2c88085003e 0x13634781770d31)) (q (w 0x12040a481450cd5 0x13e35782db0786 0x15600f811f01fe 0x19fa03ac0cd0325) (w 0x5dc0bd83050ed6 0x21e00f82db01fe 0x178c1fd803f0209 0x185c29e82770df6))))) (q (q (q (q (w 0x5240a28435052a 0x21a01fc2bb02ee 0x640c2405580aa 0x256198866a810f) (w 0x1abc2f282f5106d 0x13a04ec6bd0cfe 0x1202027c01f023e 0x199429083c3063a)) (q (w 0xd1419f81c30c0e 0xab4020823907ae 0x213c1fe86fb0802 0x125c0ed85910202) (w 0x38c462800e8173 0x1a3c07480c901c2 0xf0c240842f0d32 0x7c02a804f0172))) (q (q (w 0xfec19f803e809f 0x5240a282950a7a 0x27201fc3c30902 0x5ec01f801f010a) (w 0x1af201fc04f05b6 0x4d434b409d830e 0xd1404e40b98276 0x3a4395809d867a)) (q (w 0xf0c240842f0d1e 0xfc02a856501b3 0x1aba01fc01f009e 0x7c161804f823e) (w 0x3fa06dc03f00ab 0x19ea070c2db02ee 0x6c40e6876b0f5e 0x1af434c830d1196)))) (w 0x38400f80db020b 0x36e07f82db02f6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,468430991464464431),(2,88859811269310238687559699),(3,220453289377796),(15,9335011860384760733783),(16,12147826821),(19,8154397711225463095432),(22,4464503924088960884743),(24,604186074354943536044875022504),(26,468422195505823751),(29,8117351113336036761748),(31,626462039642877391634090876984),(36,9335043392732199624852),(37,999899734738272415),(38,86871888371745),(39,14295572532),(41,126457663250599),(42,76472416948589582633869367),(44,57179302404103),(57,73752924623199418436624551),(58,3837377661683833741317),(60,27204041017110589860069415),(61,8117351106189076889734),(66,16979255381),(67,3099219652963989602310),(71,8191286718314182787217),(72,74357461319992923332534415),(73,999912927401312391),(74,20106277307223291023086497530160234502),(75,553975743273934884),(76,73753035317191154599231637),(77,125906229543069),(78,1031417229239443510),(79,8117351106189076889745),(81,119685796184861411815702556),(82,47834259185671),(84,774712055311868059),(85,1157518019946799189),(87,4990064567963310287404147288637574),(89,85768417288277),(90,31133160660864922755940356),(91,6346441157114823082116),(92,69218308907842359708663838),(93,8560320671284265738376),(96,9187550532977523703905),(97,959366236768223379),(100,8117328588190940061844),(103,17181368489),(104,85767611654165),(106,4612100382582213353508),(108,40546099070652708044903582627080355868),(109,626466576508978421098210902103),(111,139100368904339),(113,92919404068999),(114,120956816334981),(119,815244451958202516),(120,140754468896988),(124,5030641765661987278077701222899729),(127,139103523479580),(130,51080953224871611570831376),(132,75264155684703895750516887),(133,1108016912255041711),(143,14295670953),(144,1040435979809628310),(148,110620697459888932457660457),(149,127005875232913),(150,57180980633668),(151,2109625644956564222952354003427372),(155,1139531116677685405),(156,963870386419851397),(157,1040457421293019305),(160,391858252256043027),(163,53331481591837),(167,1040432131183132807),(178,17181253791),(179,3320796782121629925382),(180,4021660454836207239213),(181,1121523313090568342),(183,14456530972583881000257842599520518148),(185,3505286745255513260062),(191,1035923583082487951),(192,255033179546521786635035754500),(194,3099179116718851145732),(198,232759024621528827622867386372),(203,563003834994483255),(208,1044961021859897513),(214,1139536062601142440),(218,30225285519868054475153412),(222,31131979875570177766735876),(224,4575067281746162917404),(226,139102516584605),(227,468425493705179204),(228,29319956398883712532529156),(234,609136625549358428175966994566),(236,8120885333),(241,999899734335545494),(247,37480242601799905454964764),(248,9076843046387410387110),(249,9003074084491282948260),(250,9076843046385531273315),(252,563003285440184340),(253,743180260514889861),(254,1044937379474096264),(255,283760314582097950),(257,468427692124217361),(258,9335097462319832473769),(259,4575067281746162974748),(264,50583374045252),(266,1098977826559041684),(267,4612176960270029504558),(269,53331011903505),(272,56631627538470),(273,1139547611298848937),(274,53332622934095),(275,98967322140813),(277,1067474069576982676),(279,136901412257846),(280,257522358731418487443280674820),(281,623995532835148849703758168196),(282,3837283092687923503141),(283,441397847553171511),(285,8265145769249046364316),(287,252231819058339855),(290,155998883134990099457922809878),(291,92367097372725),(292,1134986279256465449),(293,3837386668883222863919),(295,860283745827127432),(297,562996686424023069),(299,8781695141205171814550),(301,125355600846953),(302,1040435980078080166),(311,11275280489),(314,270248416993779732),(317,16577372317),(318,2109620689871750406034878000857092),(324,68727664451629),(326,25691887528330433782775813),(327,9076694401208206639236),(328,7895873071065839951926),(333,12148048020),(336,9298226493817871474821),(337,1139544861982810269),(339,2213861519564692889641),(340,27203708948694015183831046),(344,252231818991230998),(347,104465886920854),(351,1107989974220185750),(356,792725353370058887),(360,126455112474729),(362,53331011903495),(363,124807321936022),(364,126459139006569),(365,6510329888),(366,124807321936031),(368,9076897086833086128283),(370,1026899886588960809),(374,2324564502004818493469),(384,174826577117214),(385,8560329707623531487365),(386,12818235422),(388,12819202207),(392,33249297322491692162867214),(393,3468379729814993911815),(407,896320791733649543),(411,51682885427219),(413,1906761929699527271409430762143748),(421,3209985700644520271879),(422,1040435979809603719),(428,563003286044237904),(429,127005875339414),(430,3726512549656988655657),(432,2068961777548874065597864459100166),(438,423386198426705951),(439,224306412503116),(446,92362802389045),(454,47833453608979),(462,59380607868999),(472,100616455315606),(484,53332488200209),(493,4612100380382988746797),(528,52232909922324),(533,67707742001203571594543246),(534,279253966913970214),(537,6678284371163511267413),(568,2039904),(569,37480722248671019093557292),(578,16710811732),(581,9261364533069014925476),(588,4464494902046164852741),(598,1062977070777794724),(601,134152566751389),(607,75264709141079201391853767),(608,563005484463202345),(609,131404995559591),(621,1783474936301060167),(678,116010759012502),(721,636377653827673173427274530994),(727,56631157776406),(732,213856219611140),(734,216055242866692),(735,218254266122244),(736,1121526065091354820),(737,1783494178157273166),(738,222652312633348),(740,224851335888900),(741,4612154448320481894468),(743,3252489),(744,17180311582),(745,3350797),(749,3252501),(754,9999908916),(756,3350811),(766,3350821),(768,3252519),(774,217707194990636),(776,222105241501740),(777,224854020571180),(778,216060075294796),(784,3350845),(789,136901480063109),(791,3252549),(792,3252551),(793,222657145061452),(794,218259904036963),(795,217709342736460),(796,224307217989731),(798,222108194734179),(807,1040435979809554582),(809,3984965149812410720297),(816,2066274051777483743252),(819,8560329705973257527465),(820,270246767659229204),(821,544968543952085012),(824,15301517381),(832,81919253839900),(837,125355601207437),(851,105015844151461),(852,125906363785364),(860,16577372308),(865,1026937271394050132),(870,30829305680793252013326340),(882,563003286043746333),(885,56631157776466),(886,463924093772251215),(887,57179973738535),(889,779213455781740692),(890,563009333223923780),(893,51682885394454),(894,544969643463712790),(895,3210012722792375951391),(897,12147925126),(898,10671546500),(900,66527701630993),(901,141303955292256),(905,468429892288667684),(906,544965795038658580),(908,12483698857),(911,3320765255823988736044),(916,17181368465),(917,4949452701289053749914950640992326),(919,1044934630963486856),(920,14429642884),(921,968374537145335958),(922,139100503318676),(923,12282159236),(924,10134519862),(925,1433767),(926,10537312390),(929,76171329691790631067287748),(931,6510329948),(932,270246767659229220),(935,454917444138868777),(937,51682885673030),(938,6510313504),(939,562997787881611284),(940,55531511914578),(941,562997787881807901),(942,3394583746320766631956),(943,15235195044),(944,64986515114354796263473287),(945,134152700993700),(946,68725987065941),(947,99517815898244),(948,53331011903496),(950,1099004215442186413),(951,125350500278292),(952,57181114777668),(953,495453140528414807),(954,563009333223923732),(956,134152566751365),(957,68725651431484),(958,55531042111558),(959,3136252768095167610900),(960,12483698833),(961,10067542025),(964,1026941673467609245),(965,6715317457704702353462),(966,544965795038674966),(968,4612100382582213353492),(969,3136320334185749331972),(971,3136216739298148761629),(972,436899747228540957),(974,9187519006128649724039),(975,12819292332),(978,57181114761224),(980,6678189784575616131140),(981,16040648878),(982,990887036851560596),(983,468430992404308006),(985,463926292661051433),(987,125352714870820),(989,12148048029),(990,307042379040186887255003611212),(991,57179168186376),(994,138005085331604),(996,436899197338517535),(998,56630687973398),(1000,53332421550148),(1001,614092617205154558101236809894),(1003,12282364063),(1006,138555109933232),(1007,283758665448914974),(1008,283760314716356638),(1010,68725651243067),(1011,68725651234845),(1013,2066283061726054572070),(1016,468430992672219143),(1017,486445941273698372),(1021,968378385771700374),(1024,110620697459888932323196974),(1025,563007134804607024),(1026,9297978721614351212598),(1027,1153038058476781584),(1028,9335178535359059697829),(1029,468427692862636064),(1030,436893149621911583),(1033,486445940870610961),(1034,6913015887),(1037,9335178535359664062637),(1038,53332622434321),(1039,138555109933246),(1041,86321730297989),(1042,59380608016432),(1044,1153058410180960485),(1045,468429893161099300),(1048,140749636329620),(1051,92918800089233),(1052,136901345820820),(1053,1044931881915957383),(1054,11812569247),(1055,92918800089223),(1057,17181253777),(1058,120958427046042),(1060,1040432131183288470),(1062,1139548161054703709),(1063,3468379729814993813526),(1064,125906632220841),(1067,3210102794784923336711),(1068,1842018980395655174),(1069,468430992672743462),(1070,14295670962),(1073,563003285574426644),(1074,815218059786289237),(1079,136354475966551),(1081,75323526479940),(1083,4464566959640202780692),(1084,1837521980522930254),(1088,274752016621166630),(1089,54432000286740),(1092,391843957598109715),(1093,1648378493358686247),(1096,68725986533393),(1097,117658348167263),(1098,563009333559263261),(1099,688320656035441644330211852306),(1101,27203967239144242988359686),(1103,60480119644208),(1105,16712130662),(1106,2028389530096798342708507990704134),(1107,6641390867070421762068),(1110,1783478785128718412),(1113,31435797804513967284232200),(1116,1108003718115508390),(1118,436895898468065297),(1120,118210252169382),(1121,116561924366485),(1122,92919269867653),(1125,104465886920863),(1126,118208171507848),(1128,16577372324),(1129,468427692728123400),(1130,143617668984422448746939432964),(1132,68726724976693),(1133,60480119504941),(1135,4501284810151336255514),(1138,468418345939894319),(1139,14647106637931078631428),(1140,468430991934283783),(1141,1744440747405905885262942849515524),(1142,563017030140862524),(1143,468418345805676589),(1144,14831853662),(1145,9076798001593164652694),(1146,74357129229057799958372487),(1147,14647097629632178044934),(1148,57180980633648),(1154,855784546662269030),(1159,55531042127892),(1166,134152566505526),(1172,1107986125593870486),(1174,130299107860551),(1180,3689794720588882346055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c4036826d0175 0x15940bb80d88177 0x36c16d8055003e 0x5ec08240d9807e) (w 0x38c104807a81c3 0xd1405c86910152 0x3a43958153067a 0x120421780e10d1e)) (q (w 0x15400f85650786 0x36401f80db05b6 0x15607d88e6807f 0x31c13e80370b7d) (w 0xab411c82ed0cd6 0x51c4568055055e 0x9cc233846108ca 0x3fc16186df00ea))) (q (q (w 0x7c027803f0786 0xd8c00b833280f7 0x222c15740a986ce 0x1ef405483f9068a) (w 0x22b430a862f0cba 0x2e61e1846108ca 0x10bc07480c9024d 0x51c24380570d1e)) (q (w 0x224c05c83c311a6 0x125c04283f30b22 0xfc00f82730586 0x1ee00f804f00f6) (w 0x6c40e682210dc5 0x1af436f83051196 0x119c00f83f31126 0x36603d80c9807e)))) (q (q (q (w 0xe04054862f1159 0x2141e1848706c6 0x1ec06c809d092e 0xe3203dc03f003e) (w 0xc9445685bf00aa 0xd144748363065a 0x16f41ec81408153 0xd9c00b80610b9a)) (q (w 0x5e1a288e906c6 0x1b3417680c70cd5 0xd1c15782ad0472 0x366161827307f2) (w 0x1540308037055d 0xd9c19288ad0b9e 0x5ec03a80d906c6 0x119c00f81db01fe))) (q (q (w 0x1b7c05482c304e6 0xde01f807b08fe 0xd9c05083830e11 0x5e1a2801706c6) (w 0x5ec34780e9016d 0x2ec10283030cfe 0x5c371849509e2 0x76c04285910172)) (q (w 0x224c03d847f003e 0xb0c139803f07e6 0x7c0278037092e 0xc641908072802f) (w 0xc141d8836305ba 0x119c2b280c9013a 0xfcc449811108fe 0x7c00b803f0d7a))))) (q (q (q (q (w 0x9cc04a401780f6 0x1abc07980ee803f 0x5a01bc6990d1e 0x135c371401789ce) (w 0x7f4183825c807f 0x104c00b86d880c3 0x1ce0588184802f 0x1d600b84150dcd)) (q (w 0x1ee26e83290b95 0x12da04ac4050a99 0xf3c205409d89b2 0x2c60d988d48153) (w 0x18dc2e1843b0309 0x13ac44f40b98b7e 0x1c61c480708177 0x1f4a064c3290fe5))) (q (q (w 0x131206cc33d0a32 0x36e2b7849509de 0xcea070c2ef054d 0xf1c07c40e3831a) (w 0x3fe27784ae81e7 0x744327825104ad 0x160c10b41058412 0x111c3f3859d026b)) (q (w 0x4d62c281348283 0x23aa0a1c381038d 0x51613980cb01a6 0xfaa0a3c0cb11ed) (w 0x121a0a4c0cb07aa 0xfaa0a6c48102c6 0x141437a41538ef6 0x10fc3ba41638646)))) (q (q (q (w 0x6362828598830f 0x148a0b1c44902c5 0x64e26484c5049a 0x6de18d86a7063d) (w 0xa241778191012d 0x8ac3d684b0812f 0x13140e684fa8323 0x14d41ff41c38996)) (q (w 0x166429a8758838f 0x52c1e2807083a3 0xdbc2f485d30262 0x160c3f3848706fe) (w 0x168406a821d0b3a 0xbc445380c7019a 0x11940ac84470516 0x90c29281ea80e3))) (q (q (w 0x6c404186a500ae 0xadc0ba88370522 0x1af418083050222 0x22b431185bf005a) (w 0x5641f986150e3e 0x1f9c282846508be 0x8742ce85830a6a 0x31c06685a101aa)) (q (w 0x111c14582f1114e 0xb6038817b0cfe 0x229401f87f10f99 0xfe37181db092e) (w 0x1b7c16c8509025d 0x1f9c37186ed007e 0x160c29a85330a6e 0x168406a821d0b3a)))))) (q (q (q (q (q (w 0xa2c17888a7018e 0xd40e44071888e 0xf0c19085050902 0x13f424a84b104de) (w 0x6f442d40358ad2 0x1b7c01a86e305a2 0x14d429986a50316 0x168410e81830b3a)) (q (w 0xfec0168892806b 0x1c436f8509016a 0x14dc1f986e3007e 0x16742c185350a66) (w 0x31c01a85a1043a 0xa2c45380c5019a 0x1f9c12986c901aa 0x7ca016c44705e2))) (q (q (w 0xb427f86df0ad2 0x13f406680c7006a 0x3542d088a70306 0x94c17887e70d92) (w 0x1ba2016c28b088e 0x1f1201ac085087e 0x1c4c1f4403f8ace 0x20e20a86c880e3)) (q (w 0x121a05ac33f0c65 0x1b9a06ac3bd0886 0x6ec157412f8106 0x52e20686c88263) (w 0xa4374845702ad 0x3bc3a481af05de 0x83c0c1868f006e 0xab415781ff0d32)))) (q (q (q (w 0x3be214813c806f 0xb4412d81a706b5 0x6ee17480b0835f 0x49a0dec8931039) (w 0x6c43d741c98e72 0x15e42db80ce83c3 0xb0c35e80cf802e 0x1b24209811f0d5e)) (q (w 0x7960a586d1025e 0xd820f4c4130d91 0x213c18982ef05d2 0x9cc3a486ff0b5e) (w 0x1c140e486991126 0x72607a86d103b6 0x33e36880cf0271 0x1d220f9c2450559))) (q (q (w 0x44435e8273006e 0x7240d180cf02b2 0x3a40c180f50246 0x47c357802d0d1e) (w 0x1b6436880170dd2 0x4cc37980b6806f 0x2dc0de8698816f 0x19c036800f0cfe)) (q (w 0x3a401b88c5024e 0x47c357802d0d1e 0x1ba40f281e90db2 0x1b240a586d1002e) (w 0x23c40ab4037825e 0xa2c01682270d1e 0x1a3a05bc0170dd2 0x30c05f84b30dca))))) (q (q (q (q (w 0x207433f8063001e 0x1ba405b86af0ada 0x247205fc699002e 0x91c16286af0ada) (w 0x49a067c6a50187 0xdc44980cf017e 0x52c368812f0d92 0x33e12a87dc817f)) (q (w 0x15e40c184ed03da 0x49c02b80170d4a 0xadc22f81e0823f 0xc1402581af120a) (w 0x91c16286af0d7a 0x1a9405f8159023e 0x4bc36c86c9006e 0x49a025c14b0da2))) (q (q (w 0x1a3a025c04b0046 0x179407482c7005a 0x52c36880170dd2 0xdc352812f0d92) (w 0x1c1444980b6817f 0x52c36880bf006e 0x7fa05bc12f0d92 0x38415682af02b2)) (q (w 0xa9413987490272 0xf640c240e981ea 0x10041fe8297068e 0x8c07482910df6) (w 0x60c01680b70022 0x3d405f80370d4a 0x52c36880170dd2 0x207a008c12f0d92)))) (q (q (q (w 0x247415281390612 0x1b4400b8579034a 0xbe440f402d8ada 0x1ce444986fb055a) (w 0x44357802d0e0a 0x4bc36480170af2 0x12c07a814b0da2 0x1e62008c6d9017e)) (q (w 0x30c008402d888e 0x4bc36480370d4a 0x460f486d9017e 0x7ba01bc37b0665) (w 0x125407f404b8772 0x12fc06d40b78abe 0x95a05fc4951146 0x30e20481050f56))) (q (q (w 0x68c25582a1095d 0x13ac12f853081b7 0x3d62af882881d3 0x14f41ea80b1055d) (w 0x31419183ee81ff 0x1564159840a823f 0xda401c834e825f 0x46c15e413986c6)) (q (w 0x20320d1c577050e 0x94429141af876e 0xac1c98338837b 0x163c1ba85228057) (w 0x15ac3b6879e8393 0x45608a814e83c3 0x53e13f81e10699 0x3a090c1e10241))))))) (q (q (q (q (q (q (w 0x53c09080bd0ef2 0x2f62b5827f0d52 0x1a72090c02b0961 0x11da0a7c69b010a) (w 0x2fa0f0c37106e6 0x1d9c14f40bf89de 0x79614d856b0352 0x2fa0f4c55d0445)) (q (w 0xca403840bf896a 0x70e2ba81c280e3 0x3ca0b7c2c102dd 0x13ac07c40f383b6) (w 0x7be3f581e681f3 0x7f616782cd0559 0x632100c0eb0535 0x90425e418d8702))) (q (q (w 0x139445942058472 0x8761ab8192841f 0x9441ab80510855 0x1463d583af0122) (w 0xdc4048c0090465 0x14424a819303aa 0x7860f0817483ab 0x9fc07580dd051d)) (q (w 0xf4c1ea81668443 0xc22111c3ef07d6 0x1cca113c29b034e 0xe1c3c9422b84fe) (w 0x91619483ef121e 0x892030c1cd00c1 0xe5c0a8422588d2 0xdc41ba845a848f)))) (q (q (q (w 0x94e2b1881a849b 0x1202074c50701d1 0x2a212dc3bb08ca 0x2a63be890f067a) (w 0xe3c1e583ab0125 0x22403180ad014e 0xa0c06e88388127 0x2b41c7808084bb)) (q (w 0x2061048265049e 0x2b63cf8737057d 0x1aba0f7c1b303dd 0x1104363426590a2) (w 0xa7c06e800e84df 0x9e617487e484ef 0xab40fe82390381 0x8e40c0427d855e))) (q (q (w 0x9cc16186fd055e 0x7660ec86c88303 0x69410042398da2 0x10fc2238684834b) (w 0xa2620a86b0850b 0x1044359428f887e 0x74c197879c8523 0x5ae084816a8543)) (q (w 0x5aa018c5170061 0x12540e6813b0186 0x130c061413b89de 0x5ae15083568187) (w 0x10441f0800b0465 0xc410581c90ab6 0x42c291837106ea 0x4ec20a80bd0ade))))) (q (q (q (q (w 0x3d42d884950182 0x872005c55f09de 0x8a40d583710012 0x15bc2e080b70e86) (w 0x2de27784950abe 0x1eac26482b3024d 0xbc01280310412 0x2f42af856f066a)) (q (w 0x16c427784950182 0x148a012c13b01ea 0x8cc39b8371020a 0x105405e80b7004a) (w 0x16c424a80c10276 0x2c2af84ef01ea 0x64c1d9812e804b 0x2c01280c30992))) (q (q (w 0x12542b780c10276 0x55a005c6bd09de 0xdc41ba88c308b6 0x5ac0c940258056) (w 0x12542b78025037a 0x3d42da85b109de 0xd5c1268156804b 0x131c26281d30e7a)) (q (w 0xac3ad8687004a 0x104436480b70d96 0x13bc24a856f082a 0x16d42d880bd0d5e) (w 0x2c35e80f50e16 0x422005c6bd0276 0xadc2ab86670812 0x13cc0e6856f0572)))) (q (q (q (w 0xbe0918060804b 0x1eac33385571092 0x9601284f304a2 0x9412b84f3005d) (w 0x742012c4f3039a 0x2c35b828909fe 0x9435a86bb051e 0x1ba2012c41703d2)) (q (w 0x2c35b808500f6 0xbe1448291045e 0x1b22018c05f041d 0xfb2030c08500ea) (w 0x1ba203ac74f0a72 0x1ec041406180c2 0x10bc078406180c2 0x1b3c2ae85b100e2))) (q (q (w 0x184242818b0982 0x2c36f841109d6 0x2de20a814e80c3 0x1a8c20a807b0d35) (w 0x2c03086a1016e 0x9da030c411004a 0x9fc2b081150c56 0xbc03086af016f)) (q (w 0x1b4c260869e80c3 0x1b2a05bc0b70d5e 0x2dc36b80850822 0x2dc20a86c0816f) (w 0x105c0058025005e 0xca403a400b80c2 0x3d403d86de804b 0x105c36c80850dd2)))))) (q (q (q (q (q (w 0xdc40288192805f 0x2fc44980db0466 0xf0c36f8481092a 0xd4017857b00f6) (w 0xf8c2b784170db2 0x13cc36880850dd2 0x13bc0ea80be805f 0x120436f8893092a)) (q (w 0xa942b783c300f6 0x21437483e30016 0x1b6401a8561005e 0x1ba2028c6d1082e) (w 0x1b62030c08510c6 0x1ba41e8841703f2 0x136a03ac6d1010a 0xf4429f87530b06))) (q (q (w 0xde445680850dd2 0x1d6442c84b50c72 0x1d413980a5028e 0xf4402886af006a) (w 0x2ba028c00b0da2 0x157c02884ef0122 0x1d6436f8495017e 0xf4404283e30ade)) (q (w 0xd400582a5005e 0x20c20884710da2 0x40c1a384008017 0x1460558164805f) (w 0xab4155803d0289 0xbbc0dd407584e6 0x24641c86ae8107 0x296228845906ed)))) (q (q (q (w 0x2be17781690b35 0x2de04287570dd1 0x18da05ec8150445 0x215c2df88a50a12) (w 0x14d42c180c7019a 0xf6c2ce866b0b42 0x2fe12d827305e2 0x88a060c3410751)) (q (w 0x58437e40c39136 0x1204066c487029a 0x2392078c3c301b7 0x1de435740f58562) (w 0x39e07386ae820b 0x122a084c2830d5d 0xefc1b4410b8a86 0x8fc1214123831a))) (q (q (w 0x4ee0cc86ae825f 0x1aba0a2c4b30d5d 0xa7c357414f853a 0x3b607686ae82cb) (w 0x1aba0b4c29b0d5d 0x3ac35740dd81ba 0x5ae2b086ae81d7 0x1aba0c6c5670d5d)) (q (w 0x9fc3574193833e 0x67e14086ae8333 0x1aba0d3c1a70d5d 0xa2c0d541a98352) (w 0x6ee39786ae8357 0x1aba0e4c7630d5d 0x1d7c35740218042 0x74e3d486ae83a3))))) (q (q (q (q (w 0x1aba0eac7fb0d5d 0x20c435741e98e6a 0x83e38186ae8413 0x1aba10ec8450d5d) (w 0x2344357422f90ca 0x95e21986ae849b 0x1aba12dc7890d5d 0x124357409b8136)) (q (w 0x9fe35c86ae8093 0x1aba140c7bb0d5d 0x85435741c5838a 0x6860d086ae842b) (w 0x1aba13dc27b0d5d 0x6b435740df81be 0xa0e42e86ae835b 0x1aba01fc03f0d5d))) (q (q (w 0x8ac35741e583ca 0x80610086ae8457 0x1aba110c2210d5d 0x6943574227844e) (w 0x9de13b86ae834b 0x1aba056c0ad0d5d 0x9cc3cb425d84ba 0x13a413081ec8513)) (q (w 0xa3e104821c8517 0xa36069828d0531 0x15140d880d90959 0x60c27e852f06ce) (w 0xf1c07981eb0642 0x17c3df828b0e12 0x76c273857904c2 0x986209823881b3)))) (q (q (q (w 0x2fe1618447017d 0xaba042c0850dd1 0x27a0dcc1b901fa 0xa2a046c08d014a) (w 0x5d204fc05f058a 0x44415b81e302fe 0x8f4120842c8223 0x964297817f8586)) (q (w 0x96400141e389d2 0xbc422387908007 0xe601c85c8847b 0x49a120c5b70e51) (w 0x802145c063022e 0xcc11142918352 0xf7c08d840a8533 0xf437e411b8aee))) (q (q (w 0x51c111429b885a 0x12e1e1804a828f 0x1a9426681a10d85 0x64c0b441a189da) (w 0xa761ec87cc8327 0x4f214fc2fb0dfd 0x29e0aa80a70112 0x15e407c854101b1)) (q (w 0x134406440f983b6 0xd8c00980388193 0x2014358403986d2 0xa14137868c82ab) (w 0xa863c586b084df 0x5a2153c40d0da1 0x6340b242ab8352 0x15142ab8164855b)))))))) (q (q (q (q (q (q (q (w 0xac620786d882cb 0x11e43ee42b38da2 0xad612a85910af2 0x26c22f854f11e5) (w 0x4940b442b98902 0xad415941258306 0xad409281ec856b 0x13a435282c500ae)) (q (w 0x224434141258d4a 0x8c03482810cea 0x1ec0f286b68047 0x103400786b101ba) (w 0x90403740238046 0x15e423c80230042 0x8bc35b40238b22 0x224415c868280d3))) (q (q (w 0x1ac433a8069078a 0x114023822b02aa 0x8c08b840d00c6 0xacc36881250b22) (w 0x3b414287468047 0x11622f82b301ce 0x88420583cf03f1 0x1a608b80c50aee)) (q (w 0xe9418082590621 0x189c3088177074e 0x1c2e284870902 0x88c19583d5076e) (w 0xbcc17583ef07d6 0xcc034868302a6 0x3b414280c50da2 0x13a410782b301ce)))) (q (q (q (w 0x41c0fe80fe80d3 0x88c00384690bc6 0xfbc019832b0eca 0x3c10f83eb07aa) (w 0x1dd41f585350b3a 0x31403482b3058a 0x3b414280dd01d6 0x5d2003c2b301ce)) (q (w 0x1a60448093062e 0x121c0bb8693100e 0x224433b84790786 0x83c34080e7050a) (w 0x1c107811701da 0x1a9415986d1008a 0x1a540bb8754800f 0x95c21f82ab0d12))) (q (q (w 0xa0410481fa808b 0x15e423c85b7008a 0x43408b800f0b22 0x1160a581270226) (w 0x11203dc119024d 0xacc3688023000e 0x80c2208672800f 0x19e2011c32903a6)) (q (w 0xf0c0118689117a 0x1ba011c2b30d4a 0x233423a802111ea 0x2940a880ef0226) (w 0x9ec12d85590d16 0x39c06f81450502 0x63436881ad0046 0x1fa011c0070dd2))))) (q (q (q (q (w 0x10bc2d681570a1e 0x11c205845f0902 0xf0c0078117024e 0xfc2ac81a9034e) (w 0x37c0a2828104f6 0x19ca01fc18d01ce 0xa8422082c501b2 0x11c205845f0902)) (q (w 0x6a40078117024e 0x5a413f85590212 0xfc1f181e9055a 0x3e433940458786) (w 0x12041508441058a 0x1a9422f8407015a 0x1ba4011803f07c6 0xacc1e186d1000e))) (q (q (w 0x1be3cf81d4808f 0x27e339809f0d05 0x1104243817b0cfd 0x60c0d3806f013e) (w 0x1444426406f8786 0x102c22f80470902 0x15542ac84f906aa 0x744126814f0132)) (q (w 0x374007811700de 0xf8c0c686a501d6 0x1c3748023007e 0xacc1e185790da2) (w 0x1ba401186a5008a 0x8e36882b3000e 0xb7c2d384fd1049 0xc6c18f82550f02)))) (q (q (q (w 0x134243403f831a 0x11e15980458786 0x1be06e81090559 0x1a4013838b0475) (w 0x10bc02381130112 0xa2c03183e308f2 0xfc0378291001e 0xacc00386e90046)) (q (w 0x128c2d640278da2 0x67c17182e1029e 0x1e040b68403080e 0x24c0448069062e) (w 0xa440078117031a 0x2cc023406980de 0x11e401f802700d2 0x1b4400386e90566))) (q (q (w 0x1d8413b40278046 0x6640e481050d16 0xc540458080807f 0x2600480630126) (w 0xa4023c24f0419 0x3c01081a50402 0x1e0418c803f0012 0x11e43688027035a)) (q (w 0x8c037818d0566 0xc62004c0070dd2 0x840d28029008e 0xa2c0cf800f0f02) (w 0x2407381450502 0x1bc0c686d10046 0x52c003c0070dd2 0x1b4420681a10da2)))))) (q (q (q (q (q (w 0x2427480068013 0x39c14740078d4a 0x10bc23c85b704de 0x8607380488013) (w 0x64c0078117107d 0x2cc364402380de 0x7dc0e784f6804f 0x19c41e813b0376)) (q (w 0x10bc0108026807f 0x262bc804f0012 0x8b2010c0e70089 0x4ec28881d10242) (w 0xfe0c6883d007e 0x1c64132876f0d91 0x3ac0078021007e 0x13c0378023018a))) (q (q (w 0x1b7a010c0090af2 0x1c6413286c9045e 0x16dc18f804f0012 0x1c010857908f2) (w 0x1b9a003c2b30da2 0x1e36880070822 0xc7c18d819f0d4d 0x42004c2810136)) (q (w 0x5a4003886f07c6 0x544077825a8043 0x1a3c01a87988047 0x1c00886d90d32) (w 0x210c03f403582d2 0x544014868b072e 0x6dc104820b043a 0x20ea004c1690012)))) (q (q (q (w 0x1c64007873b0afa 0x5ac0048193042a 0xfe048819f04ba 0x8e0b4868b0045) (w 0xdcc09e82470439 0xa4420a857d0466 0x9740cf803f0046 0x5942db816b0122)) (q (w 0x1062011c0350012 0x2401185b1038a 0x2600383f3006a 0x8e00381d90dcd) (w 0x2401ac413082e 0x24414180228013 0x60c14887b68047 0x67c0db85b10dd2))) (q (q (w 0xd401080230022 0x784119403f82d2 0x49c02187b7044e 0x4401f800f021e) (w 0x16c437484150afa 0x4240db80350042 0x240118547033e 0x60c0b2800707e6)) (q (w 0x462f2800982d2 0x31403080b70d0d 0xd4003801101ce 0x19c35240078012) (w 0x1a941be81308013 0x119c2e8401184e6 0xf4400586e30dd6 0xc14088402188e2))))) (q (q (q (q (w 0x117c23388930156 0x1b8c35e86eb09a6 0x2c01083d107e6 0x8601085b50db2) (w 0x18dc02a80510021 0x224c10883230656 0x1bac269846108ca 0x841e883f3000e)) (q (w 0x11c400586e3087e 0x8620886d08023 0x21401040118022 0x4620a86c90022) (w 0xaa2010c2f11129 0x1e341dc803707ee 0x16e404181e30c5a 0xd2c0c4818b02de))) (q (q (w 0xf5c1ec82c304e6 0x2d41b2402385d2 0x184402e801b0246 0x8c38a81ef030a) (w 0xf641eb801f05d2 0x3841a584ed0a6a 0x200200fc2c304e6 0x19940ee853f026a)) (q (w 0x183430988890c6a 0x62c0c4827302de 0x141420d89388047 0x65c335859d01c6) (w 0xba42c2829f11b2 0xd616182730696 0x6cc12c835f03d5 0xd1401a802303c6)))) (q (q (q (w 0xb0c13980e109da 0x8e0c58189003e 0x1ca01ac101109d 0x42c2d640198032) (w 0x1d414d8222806f 0x10e12280c8807f 0xa022c2c106b9 0x2c0e1400389aa)) (q (w 0x11e0c4816e8017 0x1a92024c2670d49 0x66c352404f84d2 0x18613186a480a3) (w 0x1a92031c26d0d49 0x1b4352406789e2 0x1ae03586a480d3 0x1a92032c0650d49))) (q (q (w 0x674352406d839a 0x1ce0e586a480df 0x75a03fc1f70d49 0x76c0d5408183b6) (w 0x2160ed84fa8107 0x29a044c1db09f1 0x8a4041400d801a 0x1432045c4af0952)) (q (w 0xe8c297839d04be 0x24e2bb88b88123 0x20a021c3410085 0x94446040298052) (w 0x1b424a81f1098e 0x1cc08e82b68107 0x26e03183188133 0x6e00e801b0e29))))))) (q (q (q (q (q (q (w 0x13fc04b88d90fbd 0x19a41748046803b 0xba413a40478e2a 0xffc1d083fc812f) (w 0x29e1618748813f 0x1bc03b804f0459 0x24035800e809f 0x1cc032807e8013)) (q (w 0x32c1f3803880cb 0x59c00a87a48073 0x3f407b806b8b92 0xe4335871504fa) (w 0x1f240d7844110f2 0xf0c13982c3090e 0x236c28d836e80df 0x604218843d0072))) (q (q (w 0xf0c0af82fb029a 0x19ac06582c3051a 0x2b628d80c08157 0x58442c848110f2) (w 0x2ac37e829b02ba 0x2ae1e182c30cd6 0x81a059c21311dd 0x21e205ac2fb05fa)) (q (w 0x1dfa035c43100d6 0x21e40b3806b0072 0x3dc2408431015a 0x1bf414d815d02c2) (w 0x5dc05580b3016a 0x1ae1e182c300de 0x541e9804b06d1 0x6c38a83ef07da)))) (q (q (q (w 0x4c38a404b81a6 0x4e00d87a5002a 0x6d200ac511009d 0x19ac38a809705de) (w 0x19c041404f8586 0x4c1e182308157 0x10b40af806e815b 0x2d613982c3055e)) (q (w 0xbf401783370d99 0xbe37f8467006a 0xb6a01ac34700b1 0x200a02cc0d5115a) (w 0x17ec10c81950146 0x171438a866b012e 0x2fc161833701c6 0x3d400e804e812f))) (q (q (w 0x15400286fd01ae 0x1616185db0c02 0x30a00ec34905a9 0x58c00e822508c6) (w 0x237a027c43f0eca 0x96410b813505d2 0x16c3b4804103d6 0x18dc33181470252)) (q (w 0x534231815b0c66 0x121c3b28163044a 0x10627482c70786 0x7fc3f0825903cd) (w 0x10621f8040816f 0xee402d834306cd 0xa4c1f3823480b7 0x30613982c70cd6))))) (q (q (q (q (w 0x10b2061c44101e1 0xf0c05881e305da 0x23b2064c2e7058e 0x4ba065c2e90b0a) (w 0x6cc0bf825905fa 0x183206ac273058e 0x35e0a485bf04f2 0x24411b83e506c5)) (q (w 0xcf40fa40918c7a 0x62c3be80851056 0x195431b8091092e 0x3dc2dc85bf0b8a) (w 0x10c4059820703fa 0x2d406d81b10182 0x126425a85790786 0x9cc16384e90372))) (q (q (w 0x272042c0d50186 0x14e40b9851b0742 0x61c0fc84210a0a 0x1e423083588123) (w 0xff203cc3c30dde 0x404233802d003e 0xd2c0c28046805b 0x2c2023c2c704e6)) (q (w 0xb1421680cb0292 0x9cc070409d887e 0x184402d85c48163 0x843f38141018e) (w 0x861788447047a 0x230436f82530f3d 0x102c01c80530152 0x6bc2bb811910f2)))) (q (q (q (w 0xdd436486990d7a 0xf0c243842f07ba 0x1ba422f81370b16 0x1ac34c405385b6) (w 0x1ba202dc6c90dc6 0x14e029805b026e 0x306243843f0d91 0x14e02980c78786)) (q (w 0x151c004880900fd 0xd6c04981a30092 0x1bc35e811900da 0x162c05281370d32) (w 0x14c1ba86e90d92 0x9c2434053818e 0x14e02980a58786 0xd4c03980950815))) (q (q (w 0xcf408d40958aee 0x15e02b800906ce 0x15c09380950e79 0x5cc03586bd0232) (w 0x1b24371843f087a 0x117c1e1839b07e6 0xf0c16d84870836 0x19c405586bc812b)) (q (w 0x5cc318813900de 0x121c20d843d0c6e 0x12d41e183f305b6 0xecc26540ab8ae6) (w 0x24c2a685570816 0xd442b9811900da 0x1b2406080aa818f 0x2941cd80950786)))))) (q (q (q (q (q (w 0x24a029c05306ee 0x143c03985ad0aaa 0x49c36f873d0ac6 0x15dc08c80570152) (w 0x21e403780390d7a 0x10fc374842f035e 0x1af2037c3c3090e 0x17f40ca87150fae)) (q (w 0x14a446d850d0cb6 0x954195832907ce 0x5cc47c880b074a 0xde41f9806f0d32) (w 0x121c21f843108be 0x14c36482db0786 0x1be186809880a7 0x49a029c0530149))) (q (q (w 0x18dc0a380330e7a 0x704335409588c6 0x47c04a40998e2a 0x1af408c805700f6) (w 0x1cf204ac45f019a 0x15e02b807b00de 0x233406282990e79 0xbe40b881330012)) (q (w 0x15c35e82c3007e 0xfcc04a86990226 0x5441e403f88be 0xc7c05085b70cfe) (w 0x95434c83670ce2 0x23e411283a1025a 0x11f423c8579007e 0x151c151401588fe)))) (q (q (q (w 0x1dc1148093001a 0x1e7c183807300ca 0x3604d806300d2 0x1ac37e80f70159) (w 0xcc00686bd016a 0x1cc417c81270e7a 0x19fc03480e50136 0x10fc374842f02f2)) (q (w 0x18439e803a801b 0xce3eb806f0092 0x1df401e80430271 0x9f40ca88810652) (w 0x19ac38a80b305ee 0x17f431086310072 0x10c41e188790c6e 0x12c13982c3087a))) (q (q (w 0x144c116403b887e 0x81a01ec83d00fa 0x227c106851f0596 0xf412a804900c2) (w 0x19ac38a80b30306 0x233201ec3c3027e 0xf406283e710e6 0x1af401d839b06ee)) (q (w 0x3434c81370066 0xfcc217843f0dd2 0xf0c24083c3027e 0x16f2006c053002a) (w 0x1d42f083ef0036 0x9cc161829b112e 0x3436440158292 0x19fc182809a801b))))) (q (q (q (q (w 0x34347817702f6 0xbe404d401b80a6 0x5dc0bd80150cfe 0x6c1f9868f004e) (w 0x139c3648053001a 0xfa401c83ec801b 0xd0402e879306de 0x1f441b1836906f2)) (q (w 0x20200ac3210672 0xc2c18b80770592 0x155c16b8929057a 0x1ca441180150116) (w 0x15e404485770232 0x19fc371801d0786 0x1af42bb82c701b2 0x34c0484015801a))) (q (q (w 0x13c3b280e901ae 0x542b186e9087e 0x1b8c1e1801d0006 0x1b7a001c3f3001a) (w 0x1e0a00ac6e30f66 0x943d280c50232 0x3400180148037 0x220c00e80bc8007)) (q (w 0xc01380d10dc6 0x45439e4003801a 0xa5c217827102ae 0x1dc11681830eba) (w 0x4641ad826b0a22 0x15e42b180f30cfe 0xa1c2d14015858e 0x1dc007815707be)))) (q (q (q (w 0xd6c39488230516 0x15cc08c8015018a 0x158c079867f092a 0x5635e82c70af2) (w 0x1ba42db80410ba1 0x12d400684790af2 0x19c400d401d8006 0x1af400e80150dbe)) (q (w 0x13200ac003001a 0xf24243867f0256 0xf0c34780270d7a 0xda001c0150006) (w 0x154401581910052 0x562b185ad02ae 0x21200dc18b00e1 0xc0ac805b0ae6))) (q (q (w 0xe8c239401d801a 0x7743b480bb0a62 0x264059888103be 0xf0c0f1866b0e2a) (w 0x24b443c4025858e 0xf9c01c80150ee2 0x4fc36f8025018a 0xf0c21e8431085e)) (q (w 0x2da00ac43f0dd2 0x194c02280750a06 0xb1c0c5832910ee 0xc1f9801d002a) (w 0x56006843d087e 0xfbc21083230049 0x761e184810036 0x44c0ba808f0119))))))))) (q (q (q (q (q (w 0x74062807505f2 0x19fc09f83f30dd2 0x1a6400d86df01f2 0xf0c240845f01b6) (w 0x1f7c04e401b858e 0x78c00d82790162 0x126416383c301b6 0x56001800d002a)) (q (w 0x30c064401b804e 0x1a3c06886610512 0x6c0a48499058e 0xe00a800d0006) (w 0x5603385770105 0x6e18f80490f3d 0x1832008c0110dcd 0xc6a00ec2e905de))) (q (q (w 0x1d2200dc5b70036 0x961398295010e 0xf6c28280a30a61 0x25c23e88ad04f2) (w 0x142f7817d006a 0x9cc00980bf005e 0x1d22013c0110786 0x27c1ff81f30046)) (q (w 0x84023801f01f6 0x9cc016801303c6 0x441e180e9058e 0x1b6400186d0803f) (w 0x1c52001c0110d92 0x86008866b0432 0x2e43b983a50dd5 0x63c0a185330a6a)))) (q (q (q (w 0x29c07d83db015e 0x9cc16188e90042 0xbbc00884d7068a 0x840e380ae8043) (w 0x42010c34504e6 0x8e20786d904c2 0x1fc1aa8051001d 0x6f400480490016)) (q (w 0x23040d1835b0aae 0x1b408c80c70126 0x2e01186d88013 0x3e14980190529) (w 0x4415380170dd1 0x9c00280588033 0xbc05f84e70786 0x16008800b0586))) (q (q (w 0x441618103001d 0x139c009400f84e6 0x16008800b000a 0x6425a83e3054e) (w 0x15e400d86bc8033 0x2c00c84790037 0x22011c011002e 0x8c35e86d1002a)) (q (w 0x4411c80098032 0x44004800b001a 0x5fc10282428013 0xb0c0df823f0496) (w 0x1b82005c01104e6 0x92002c009000a 0x23a4161800f053a 0x152004c01109ae))))) (q (q (q (q (w 0x9cc16181f30026 0xdb2007c01d0022 0x84004800f08ce 0xb0c26b83450016) (w 0x2fc1f18017000a 0x4400b86e90022 0x2620986d8800b 0x5c00d86d1000a)) (q (w 0x1636880110826 0x1600282390021 0x44002840d0019 0xa002c0050562) (w 0x13a41f9840f081a 0x1b42001c011000a 0x4400186e9002e 0x3600186d08017))) (q (q (w 0xf8c006801f0009 0x8e435e800b0012 0x902001c0030022 0x3cc33f40098af2) (w 0x1416385690af2 0x24001400b8022 0x4400680170013 0xc436e400b8016)) (q (w 0x1416382490cfa 0x1e40f5400f8022 0x204c10d805f0a0a 0xc152867905ca) (w 0x4400282c7001a 0xc06788028007 0xf0c0088579001e 0x2400840038db2)))) (q (w 0x3400b800b0006 0x436484130022 0x442748011001a 0x7000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h56 h58 h59 h63 h64 h76 h80 h92 h94 h96 h108 h120 h127 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1044 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501⟩,⟨(R Z298 u69 69),(R u121 Z1268 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3944⟩,⟨Z531,(R (R Z1576 u32 32) u63 63),(R u56 Z2765 56),Z531⟩,⟨(R (R Z803 u12 12) u32 32),(R u37 Z1910 37),Z3105,(R (R Z803 u12 12) u32 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1103 85),(R u37 Z2287 37),Z3604⟩,⟨Z370,(R Z1338 u92 92),(R (R Z2567 u58 58) u178 178),Z4026⟩,⟨(R u108 (R u76 Z595 76) 108),Z1712,(R (R Z2832 u53 53) u63 63),(R u108 (R u76 Z595 76) 108)⟩,⟨Z924,(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z924⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),Z2342,Z3746⟩,⟨(R u65 Z450 65),Z1396,Z2636,Z4115⟩,⟨Z681,(R u36 Z1771 36),(R u121 Z2930 121),Z681⟩,⟨Z956,(R u56 Z2025 56),Z3322,Z956⟩⟩,⟨⟨(R Z162 u12 12),(R u56 Z1201 56),Z2383,Z3823⟩,⟨Z492,(R u85 Z1490 85),(R u36 Z2661 36),Z4152⟩,⟨Z731,(R u36 Z1831 36),(R u121 Z2976 121),Z731⟩,⟨Z995,(R Z2112 u97 97),Z3424,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1060 85),(R u108 Z2205 108),Z3517⟩,⟨Z331,(R Z1282 u81 81),(R u108 Z2473 108),Z3953⟩,⟨(R u76 Z539 76),(R u96 Z1582 96),Z2770,(R u76 Z539 76)⟩,⟨Z897,(R u37 Z1915 37),(R (R Z3129 u53 53) u63 63),Z897⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R u101 Z2311 101),Z3612⟩,⟨(R Z401 u80 80),Z1358,Z2588,Z4039⟩,⟨Z619,(R u36 Z1726 36),(R (R (R u56 Z2880 56) u64 64) u184 184),Z619⟩,⟨Z929,(R Z1983 u167 167),(R Z3207 u94 94),Z929⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1166 85),Z2346,Z3757⟩,⟨Z466,(R (R Z1417 u12 12) u32 32),Z2644,(R (R Z4123 u63 63) u127 127)⟩,⟨Z687,(R u36 Z1775 36),(R u121 Z2935 121),Z687⟩,⟨Z969,(R u56 Z2031 56),Z3327,Z969⟩⟩,⟨⟨(R u76 Z178 76),Z1220,Z2391,Z3866⟩,⟨(R u76 Z498 76),Z1507,(R u56 Z2665 56),(R (R Z4167 u63 63) u127 127)⟩,⟨(R Z748 u143 143),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2980 121),(R Z748 u143 143)⟩,⟨(R Z1013 u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3449,(R Z1013 u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),(R u108 (R u76 Z2259 76) 108),Z3524⟩,⟨Z343,Z1305,(R u57 Z2490 57),Z3965⟩,⟨(R u76 Z544 76),Z1591,Z2797,(R u76 Z544 76)⟩,⟨Z901,(R u101 Z1937 101),Z3158,Z901⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),Z2330,Z3645⟩,⟨(R u1 Z408 1),(R (R Z1366 u59 59) u155 155),Z2592,Z4054⟩,⟨(R Z644 u5 5),Z1732,(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z644 u5 5)⟩,⟨Z936,(R u101 Z1997 101),(R u96 Z3303 96),Z936⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2365,Z3773⟩,⟨Z478,(R u21 Z1456 21),(R u36 Z2650 36),(R (R Z4132 u63 63) u127 127)⟩,⟨(R (R Z718 u80 80) u94 94),Z1808,(R u121 Z2939 121),(R (R Z718 u80 80) u94 94)⟩,⟨Z980,(R u57 Z2067 57),Z3375,Z980⟩⟩,⟨⟨(R Z270 u5 5),Z1235,(R Z2408 u63 63),Z3872⟩,⟨Z503,Z1519,Z2677,Z503⟩,⟨(R Z773 u80 80),(R u101 Z1889 101),(R u121 Z3029 121),(R Z773 u80 80)⟩,⟨Z1021,Z2168,Z3475,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1081 21),(R u108 (R Z2270 u100 100) 108),Z3582⟩,⟨(R Z349 u69 69),(R (R Z1314 u58 58) u154 154),Z2548,(R (R Z3980 u63 63) u127 127)⟩,⟨(R u76 Z548 76),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2806,(R u76 Z548 76)⟩,⟨Z920,(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z920⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),Z2336,Z3666⟩,⟨(R u1 Z420 1),(R Z1389 u92 92),(R (R Z2616 u59 59) u179 179),Z4058⟩,⟨(R Z666 u69 69),(R (R Z1760 u97 97) u100 100),(R u57 Z2926 57),(R Z666 u69 69)⟩,⟨Z944,(R u56 (R u36 Z2017 36) 56),Z3317,Z944⟩⟩,⟨⟨(R u36 Z148 36),(R u56 Z1189 56),Z2375,Z3816⟩,⟨(R Z483 u12 12),(R Z1470 u157 157),Z2656,(R (R Z4140 u63 63) u127 127)⟩,⟨Z724,(R (R Z1814 u97 97) u100 100),(R u121 Z2944 121),Z724⟩,⟨(R Z988 u81 81),(R u57 Z2080 57),Z3412,(R Z988 u81 81)⟩⟩,⟨⟨Z288,(R u57 Z1248 57),Z2435,Z3910⟩,⟨Z525,Z1553,(R (R Z2698 u100 100) u120 120),Z525⟩,⟨Z786,Z1905,Z3052,Z786⟩,⟨(R Z1037 u92 92),Z2188,Z3493,(R Z1037 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1046 21),(R u108 Z2197 108),Z3503⟩,⟨Z300,(R u121 Z1271 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3945⟩,⟨Z532,(R (R Z1577 u32 32) u63 63),(R u56 Z2766 56),Z532⟩,⟨Z883,(R u37 Z1911 37),(R u57 Z3111 57),Z883⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1105 85),(R u37 Z2290 37),Z3608⟩,⟨Z373,(R (R Z1340 u92 92) u94 94),Z2574,Z4032⟩,⟨(R u108 (R u76 Z600 76) 108),(R u36 Z1723 36),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u108 (R u76 Z600 76) 108)⟩,⟨Z925,(R u37 Z1970 37),Z3187,Z925⟩⟩,⟨⟨(R u65 Z115 65),(R Z1154 u151 151),Z2343,Z3749⟩,⟨Z455,Z1398,Z2639,Z4116⟩,⟨Z683,(R u36 Z1772 36),(R u121 Z2931 121),Z683⟩,⟨(R Z959 u17 17),(R u56 (R u36 Z2028 36) 56),Z3323,(R Z959 u17 17)⟩⟩,⟨⟨(R u76 Z172 76),(R u96 Z1213 96),Z2386,Z3824⟩,⟨Z495,(R u85 Z1493 85),Z2662,(R (R Z4153 u63 63) u127 127)⟩,⟨Z734,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2977 121),Z734⟩,⟨Z1000,Z2117,Z3427,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1062 85),Z2222,Z3519⟩,⟨Z332,Z1288,(R u108 Z2478 108),Z3958⟩,⟨(R u76 Z541 76),(R u96 Z1584 96),Z2771,(R u76 Z541 76)⟩,⟨Z898,(R u101 Z1933 101),(R u121 Z3137 121),Z898⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R u101 Z2317 101),Z3613⟩,⟨(R Z403 u80 80),(R (R Z1363 u59 59) u155 155),Z2589,Z4041⟩,⟨Z624,(R u36 Z1727 36),(R (R (R u56 Z2881 56) u64 64) u184 184),Z624⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),(R Z3208 u94 94),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),Z2347,Z3765⟩,⟨Z469,Z1447,Z2646,Z4124⟩,⟨(R Z695 u142 142),Z1782,(R u121 Z2936 121),(R Z695 u142 142)⟩,⟨Z970,(R (R Z2058 u100 100) u120 120),Z3328,Z970⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1222 96),Z2395,Z3868⟩,⟨(R u76 Z499 76),Z1510,(R u56 (R u36 Z2666 36) 56),(R u76 Z499 76)⟩,⟨Z762,(R u37 Z1873 37),(R u121 Z2981 121),Z762⟩,⟨(R Z1014 u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3469,(R Z1014 u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R u108 (R u76 Z2262 76) 108),Z3525⟩,⟨Z344,(R (R Z1310 u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3970⟩,⟨(R u76 Z545 76),Z1596,Z2799,(R u76 Z545 76)⟩,⟨Z903,(R u101 Z1938 101),Z3166,Z903⟩⟩,⟨⟨Z88,(R u21 Z1131 21),Z2332,Z3661⟩,⟨(R u1 Z411 1),Z1381,Z2593,Z4055⟩,⟨Z645,(R Z1737 u33 33),(R u57 Z2923 57),Z645⟩,⟨Z941,(R u101 Z1998 101),(R u96 Z3306 96),Z941⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),Z2369,Z3774⟩,⟨Z479,(R u21 Z1461 21),(R u56 (R u36 Z2653 36) 56),Z4133⟩,⟨(R (R Z720 u80 80) u94 94),Z1809,(R u121 Z2940 121),(R (R Z720 u80 80) u94 94)⟩,⟨Z982,(R u57 Z2070 57),Z3380,Z982⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1239 57),Z2421,Z3896⟩,⟨Z504,Z1520,Z2682,Z504⟩,⟨(R Z774 u80 80),(R u101 Z1891 101),(R u121 Z3039 121),(R Z774 u80 80)⟩,⟨Z1022,Z2170,Z3488,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1082 21),(R u37 Z2278 37),Z3598⟩,⟨(R Z352 u69 69),(R (R Z1335 u92 92) u94 94),(R (R Z2562 u58 58) u178 178),Z4023⟩,⟨Z554,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u56 Z2812 56),Z554⟩,⟨Z921,Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190),Z921⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1141 21),Z2339,Z3668⟩,⟨(R Z429 u137 137),(R Z1390 u92 92),(R (R Z2618 u59 59) u179 179),Z4063⟩,⟨(R Z669 u69 69),(R (R Z1761 u97 97) u100 100),(R u57 Z2927 57),(R Z669 u69 69)⟩,⟨Z945,(R u56 Z2019 56),Z3318,Z945⟩⟩,⟨⟨(R u36 Z151 36),(R u56 Z1192 56),Z2376,Z3817⟩,⟨(R u76 Z486 76),(R u85 Z1484 85),(R u56 Z2658 56),Z4145⟩,⟨Z728,(R u36 Z1819 36),(R u121 Z2945 121),Z728⟩,⟨Z989,(R u121 Z2100 121),Z3415,Z989⟩⟩,⟨⟨Z290,(R u57 Z1251 57),Z2437,Z3911⟩,⟨Z528,Z1565,(R (R Z2699 u100 100) u120 120),Z528⟩,⟨Z792,(R u37 Z1906 37),(R u108 Z3090 108),Z792⟩,⟨(R Z1039 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495,(R Z1039 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1050 21),(R u108 Z2200 108),Z3505⟩,⟨(R Z323 u5 5),(R u121 Z1274 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3950⟩,⟨(R Z533 u12 12),(R (R Z1578 u32 32) u63 63),(R u56 Z2767 56),(R Z533 u12 12)⟩,⟨Z894,(R u37 Z1912 37),(R u57 Z3112 57),Z894⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1106 85),(R u37 Z2296 37),Z3609⟩,⟨(R Z376 u136 136),Z1341,Z2580,(R (R Z4033 u63 63) u127 127)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u36 Z1724 36),(R u56 Z2860 56),(R u108 (R u76 Z606 76) 108)⟩,⟨Z926,(R u37 Z1972 37),Z3205,Z926⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),Z2344,Z3752⟩,⟨Z459,Z1403,Z2641,Z4121⟩,⟨Z684,(R u36 Z1773 36),(R u121 Z2932 121),Z684⟩,⟨(R Z962 u17 17),(R u36 Z2029 36),Z3325,(R Z962 u17 17)⟩⟩,⟨⟨Z173,(R u96 Z1216 96),Z2387,Z3825⟩,⟨(R u76 Z496 76),(R Z1496 u94 94),(R u36 Z2663 36),Z4165⟩,⟨Z740,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2978 121),Z740⟩,⟨Z1001,Z2122,Z3428,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u108 (R u76 Z2253 76) 108),Z3521⟩,⟨Z334,Z1294,(R Z2485 u80 80),Z3959⟩,⟨(R u76 Z542 76),(R u96 Z1585 96),(R Z2778 u53 53),(R u76 Z542 76)⟩,⟨Z899,(R u101 Z1934 101),(R u121 Z3138 121),Z899⟩⟩,⟨⟨(R u65 Z69 65),(R Z1128 u94 94),Z2325,Z3632⟩,⟨(R Z404 u80 80),(R (R Z1364 u59 59) u155 155),Z2590,Z4042⟩,⟨(R Z640 u5 5),(R u36 Z1728 36),(R (R u56 Z2882 56) u184 184),(R Z640 u5 5)⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),(R Z3209 u94 94),(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),Z2348,Z3767⟩,⟨Z476,(R u21 Z1449 21),Z2647,Z4130⟩,⟨(R Z696 u142 142),Z1785,(R u121 Z2937 121),(R Z696 u142 142)⟩,⟨Z971,(R (R Z2060 u100 100) u120 120),Z3352,Z971⟩⟩,⟨⟨(R u76 Z184 76),(R u96 Z1225 96),Z2400,Z3870⟩,⟨(R u76 Z501 76),Z1517,(R u36 Z2667 36),(R u76 Z501 76)⟩,⟨(R Z771 u80 80),(R u37 Z1879 37),(R u121 Z2982 121),(R Z771 u80 80)⟩,⟨(R Z1015 u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3470,(R Z1015 u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1079 21),(R u108 (R u76 Z2265 76) 108),Z3559⟩,⟨Z346,(R (R Z1311 u58 58) u154 154),(R u121 Z2516 121),Z3973⟩,⟨(R u76 Z546 76),(R Z1605 u127 127),(R (R Z2802 u117 117) u120 120),(R u76 Z546 76)⟩,⟨(R Z906 u17 17),(R u101 Z1939 101),Z3168,(R Z906 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1132 21),Z2333,Z3663⟩,⟨(R u1 Z414 1),Z1384,Z2594,Z4056⟩,⟨Z647,Z1757,(R u57 Z2924 57),Z647⟩,⟨Z942,(R u101 Z2000 101),(R u96 Z3309 96),Z942⟩⟩,⟨⟨Z139,Z1182,Z2371,Z3810⟩,⟨(R Z480 u12 12),(R u21 Z1462 21),(R u56 Z2654 56),Z4134⟩,⟨(R (R Z721 u80 80) u94 94),Z1811,(R u121 Z2941 121),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z983 u81 81),(R u57 Z2074 57),Z3385,(R Z983 u81 81)⟩⟩,⟨⟨Z284,(R u57 Z1242 57),Z2426,Z3902⟩,⟨Z512,(R Z1521 u32 32),Z2688,Z512⟩,⟨(R Z775 u80 80),(R u101 Z1895 101),(R u121 Z3040 121),(R Z775 u80 80)⟩,⟨Z1031,Z2181,Z3489,Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1083 21),(R u37 Z2284 37),Z3601⟩,⟨Z353,(R (R Z1336 u92 92) u94 94),(R (R Z2563 u58 58) u178 178),Z4024⟩,⟨Z558,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2813 56),Z558⟩,⟨Z922,(R u37 Z1959 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z922⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),Z2340,Z3670⟩,⟨(R u65 Z434 65),(R Z1391 u92 92),(R (R Z2619 u59 59) u179 179),(R (R Z4064 u63 63) u127 127)⟩,⟨(R Z670 u69 69),Z1765,(R u57 Z2928 57),(R Z670 u69 69)⟩,⟨Z946,(R u36 Z2022 36),Z3319,Z946⟩⟩,⟨⟨(R u36 Z157 36),Z1194,Z2377,Z3820⟩,⟨(R u76 Z488 76),(R u85 Z1487 85),(R u56 (R u36 Z2659 36) 56),Z4146⟩,⟨Z729,(R u36 Z1822 36),(R u121 Z2973 121),Z729⟩,⟨Z990,(R u121 Z2102 121),Z3417,Z990⟩⟩,⟨⟨Z293,(R Z1256 u17 17),Z2439,Z3916⟩,⟨Z529,Z1570,Z2753,Z529⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 Z1907 37),(R u108 Z3095 108),(R (R Z798 u12 12) u32 32)⟩,⟨(R Z1040 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496,(R Z1040 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 Z2202 108),Z3506⟩,⟨(R Z326 u5 5),(R u121 Z1277 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3952⟩,⟨(R Z534 u12 12),(R u96 Z1580 96),(R u56 Z2768 56),(R Z534 u12 12)⟩,⟨Z896,(R u37 Z1913 37),(R u57 Z3124 57),Z896⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1108 85),(R u101 Z2304 101),Z3610⟩,⟨(R Z400 u80 80),Z1355,Z2586,Z4034⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u36 Z1725 36),(R u56 Z2875 56),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z927,(R u37 Z1973 37),(R Z3206 u94 94),Z927⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1157 85),Z2345,Z3756⟩,⟨Z465,Z1409,Z2642,Z4122⟩,⟨Z686,(R u36 Z1774 36),(R u121 Z2934 121),Z686⟩,⟨Z967,(R u56 (R u36 Z2030 36) 56),Z3326,Z967⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1219 96),Z2389,Z3854⟩,⟨(R u76 Z497 76),Z1506,(R u56 (R u36 Z2664 36) 56),(R (R Z4166 u63 63) u127 127)⟩,⟨(R Z745 u143 143),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2979 121),(R Z745 u143 143)⟩,⟨(R Z1011 u148 148),Z2135,Z3445,(R Z1011 u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1076,(R u108 (R u76 Z2256 76) 108),Z3522⟩,⟨Z335,Z1296,Z2488,(R (R Z3960 u63 63) u127 127)⟩,⟨(R u76 Z543 76),(R u96 Z1587 96),Z2796,(R u76 Z543 76)⟩,⟨Z900,(R u101 Z1935 101),(R (R Z3155 u117 117) u127 127),Z900⟩⟩,⟨⟨(R u65 Z70 65),Z1129,Z2329,Z3635⟩,⟨(R Z405 u80 80),(R (R Z1365 u59 59) u155 155),Z2591,(R (R Z4049 u63 63) u127 127)⟩,⟨(R Z643 u5 5),Z1729,(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z643 u5 5)⟩,⟨(R Z934 u81 81),(R u101 Z1996 101),(R Z3210 u94 94),(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1169 85),Z2353,Z3769⟩,⟨Z477,(R u21 Z1452 21),Z2649,Z4131⟩,⟨Z715,(R Z1791 u33 33),(R u121 Z2938 121),Z715⟩,⟨Z972,Z2064,Z3353,Z972⟩⟩,⟨⟨(R Z190 u100 100),(R Z1231 u120 120),(R Z2406 u63 63),Z3871⟩,⟨Z502,Z1518,Z2675,Z502⟩,⟨(R Z772 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3027 121),(R Z772 u80 80)⟩,⟨Z1016,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3471,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1080 21),(R u108 (R u76 Z2268 76) 108),Z3560⟩,⟨(R Z348 u69 69),(R (R Z1312 u58 58) u154 154),Z2541,Z3974⟩,⟨(R u76 Z547 76),(R u96 Z1641 96),(R (R Z2803 u117 117) u120 120),(R u76 Z547 76)⟩,⟨(R Z908 u17 17),(R u101 Z1940 101),Z3178,(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),Z2335,Z3665⟩,⟨(R u1 Z417 1),(R Z1388 u92 92),(R (R Z2615 u59 59) u179 179),Z4057⟩,⟨Z648,Z1758,(R u57 Z2925 57),Z648⟩,⟨Z943,(R u36 Z2016 36),(R (R Z3311 u120 120) u127 127),Z943⟩⟩,⟨⟨Z141,Z1188,Z2374,Z3813⟩,⟨(R Z481 u12 12),(R u21 Z1467 21),(R u36 Z2655 36),Z4139⟩,⟨(R (R Z723 u80 80) u94 94),(R (R Z1813 u97 97) u100 100),(R u121 Z2943 121),(R (R Z723 u80 80) u94 94)⟩,⟨(R Z985 u81 81),(R u57 Z2076 57),Z3390,(R Z985 u81 81)⟩⟩,⟨⟨Z287,(R u57 Z1245 57),(R Z2429 u127 127),Z3907⟩,⟨Z524,(R Z1524 u32 32),(R (R Z2694 u100 100) u120 120),Z524⟩,⟨Z781,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3041 121),Z781⟩,⟨(R Z1036 u92 92),Z2185,Z3491,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u21 Z1085 21),(R u37 Z2285 37),Z3602⟩,⟨Z363,(R (R Z1337 u92 92) u94 94),(R (R Z2565 u58 58) u178 178),Z4025⟩,⟨Z564,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u56 Z2816 56),Z564⟩,⟨Z923,(R u37 Z1960 37),(R (R Z3183 u58 58) u190 190),Z923⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1143 21),Z2341,Z3742⟩,⟨(R u65 Z449 65),(R Z1392 u92 92),Z2630,Z4114⟩,⟨Z671,(R u36 Z1770 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z671⟩,⟨Z954,(R u56 (R u36 Z2023 36) 56),Z3321,Z954⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1195 56),Z2382,Z3821⟩,⟨Z491,(R u85 Z1488 85),(R u56 Z2660 56),(R (R Z4147 u63 63) u127 127)⟩,⟨Z730,(R u36 Z1825 36),(R u121 Z2974 121),Z730⟩,⟨Z992,(R u121 Z2106 121),Z3420,Z992⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1265 121),Z2444,(R (R Z3917 u63 63) u127 127)⟩,⟨Z530,(R (R Z1575 u32 32) u63 63),(R u56 Z2764 56),Z530⟩,⟨(R (R Z802 u12 12) u32 32),(R u37 Z1908 37),(R Z3100 u92 92),(R (R Z802 u12 12) u32 32)⟩,⟨(R Z1041 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R Z1041 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
