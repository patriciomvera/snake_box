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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (lf 125905692598437) (lf 125907840311429) (lf 9003074085041039229124)) (node (node (lf 11342520453) (lf 15771861020) (lf 11342520453) (lf 11342520453)) (lf 483375) (lf 6376005711) (lf 2056427)) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 97318390276241) (lf 1761367) (lf 2040055)) (node (node (lf 33537051025429) (lf 16643981419) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 139103322218709) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 3228003) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 127008023044231) (lf 131407277777063)) (node (node (lf 9961593105863934074886) (lf 136350046027806) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094042157) (lf 1712209) (lf 1957999)) (node (node (lf 117110136283269) (lf 138550679928886) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 1302559) (lf 34638576148511) (lf 53332690001999) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3277179) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 12175328519692063703106) (lf 8121032807)) (node (node (lf 2951695233922430500872) (lf 15033172003) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4228259887) (lf 123159329751184) (lf 1007699)) (node (node (lf 12282224791) (lf 16912449603) (lf 12282224791) (lf 12282224791)) (lf 134152566751380) (lf 8255168603) (lf 563017030879117372)) (node (lf 999886538786652302) (lf 12819325087) (lf 122609976598687) (lf 3211559))) (node (node (node (lf 11208351879) (lf 15771762704) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 7315497029) (lf 136904835916005)) (node (node (lf 3025491222364862709779) (lf 11274838056) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226767) (lf 51132995625029) (lf 2056403)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 1107989974220161174) (lf 68725987057749) (lf 1153058960070918334)) (node (lf 1368227) (lf 811075) (lf 1859683) (lf 3244349)))) (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (lf 99517413499013) (lf 1630279) (lf 9003074083391570215076)) (node (node (lf 9887797121271134789636) (lf 10940039198) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433773) (lf 7449862223) (lf 7315693613)) (node (node (lf 14295408787) (lf 15772057652) (lf 14295408787) (lf 14295408787)) (lf 1466419) (lf 52232641372183) (lf 2023639)) (node (node (lf 51129505521685) (lf 138555109113976) (lf 51129505521685) (lf 51129505521685)) (lf 1126004372998078618) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 5436399685) (lf 131407143297191)) (node (node (lf 96217938927759) (lf 12080021539) (lf 96217938927759) (lf 96217938927759)) (lf 3020201997) (lf 6510223437) (lf 16040911055)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (lf 33538661834773) (lf 2040023) (lf 16980599003)) (node (lf 34636831121431) (lf 1432179320012783646) (lf 52232641437727) (lf 3244315))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 1925325) (lf 66527500754985)) (node (node (lf 97316510998665) (lf 15435874339) (lf 97316510998665) (lf 97316510998665)) (lf 3154436111) (lf 6107603027) (lf 679987)) (node (node (lf 14429905047) (lf 125358553464916) (lf 14429905047) (lf 14429905047)) (lf 1499191) (lf 14967087323) (lf 1153060609606975708)) (node (lf 53328528793629) (lf 12819226783) (lf 1843297) (lf 3326247))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (lf 97318121808009) (lf 14832771277) (lf 136355080093924)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 50583239802948) (lf 1728691)) (node (node (lf 10404369013426501156891) (lf 15772418144) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 68725987057693) (lf 17249050873)) (node (lf 29140078370853) (lf 1859779) (lf 8634112179769926238370) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 6912925767) (lf 61029808365607)) (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 16040730831) (lf 68726792429613)) (node (node (lf 12147990677) (lf 116560447045686) (lf 12147990677) (lf 12147990677)) (lf 3959873587) (lf 51682885550102) (lf 16577650871)) (node (lf 3394471143134332141580) (lf 33538661785629) (lf 9298167940976811344076) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 57179973926980) (lf 9076843046387410583718)) (node (node (lf 113811198828687) (lf 548899) (lf 113811198828687) (lf 113811198828687)) (lf 11879686285) (lf 794705) (lf 7315726385)) (node (node (lf 47832447049751) (lf 15302418532) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524986916) (lf 2040033) (lf 2072701)) (node (lf 52231030431771) (lf 1564859) (lf 15101321431) (lf 3244321))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 26940786663433) (lf 1794243) (lf 7047258153)) (node (node (lf 936845489248256136) (lf 1335403) (lf 936845489248256136) (lf 936845489248256136)) (lf 4058562945784431820814) (lf 14430150867) (lf 2007267)) (node (node (lf 100615985488007) (lf 136353669906516) (lf 100615985488007) (lf 100615985488007)) (lf 279253966913945622) (lf 1810525) (lf 17249034479)) (node (lf 1297089471455674384) (lf 2097342) (lf 53332555735073) (lf 3260715))) (node (node (node (lf 2751537159) (lf 100066027552796) (lf 2751537159) (lf 2751537159)) (lf 1044931881915957412) (lf 15906480325) (lf 1925227)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 14832804051) (lf 16712114389)) (node (node (lf 102815008792731) (lf 15301697636) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 68725718491165) (lf 2105569)) (node (lf 55528088969221) (lf 5167947781) (lf 59930162274341) (lf 3326271)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 56630687883271) (lf 495453140528414758)) (node (node (lf 112711552966797) (lf 125354929586206) (lf 112711552966797) (lf 112711552966797)) (lf 1925307) (lf 13893165199) (lf 130307497500845)) (node (node (lf 14295670933) (lf 126456051843126) (lf 14295670933) (lf 14295670933)) (lf 12550840499) (lf 16577650887) (lf 17249018089)) (node (lf 990878240020267148) (lf 11658617006051033448476) (lf 9298167940976408625308) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 57179973910536) (lf 7047274597)) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 123709085573265) (lf 495455339618631728)) (node (node (lf 10671546515) (lf 1597547) (lf 10671546515) (lf 10671546515)) (lf 270246767524872212) (lf 6241869907) (lf 68726792364093)) (node (lf 87421577519247) (lf 12819226783) (lf 14967070935) (lf 3195173))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 3837174995301750325284) (lf 5436448837) (lf 991337)) (node (node (lf 1812111379) (lf 16912449571) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 14430134419) (lf 2023651)) (node (node (lf 1237141) (lf 126458199326806) (lf 1237141) (lf 1237141)) (lf 100617327796375) (lf 68725718605909) (lf 17248805055)) (node (lf 319523) (lf 1597507) (lf 53332622835744) (lf 3277107))) (node (node (node (lf 9740061023700435124228) (lf 123155772080156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 385069) (lf 15906480269) (lf 1007723)) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (lf 11215841098488869093392) (lf 16443482325) (lf 16980549813)) (node (node (lf 981871590655615122) (lf 15435915366) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341787) (lf 123709890977949) (lf 3162371)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 486445941139210276) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 125908377182341) (lf 9003074085041039229092)) (node (node (lf 11342585993) (lf 136349911810076) (lf 11342585993) (lf 11342585993)) (lf 483363) (lf 7449747535) (lf 1941613)) (node (node (lf 10182981046450943836164) (lf 125356405981236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879686289) (lf 52232641470535) (lf 16712130791)) (node (node (lf 51129237069845) (lf 16644923512) (lf 51129237069845) (lf 51129237069845)) (lf 16845889723) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 963883583311200390) (lf 135805324288167)) (node (node (lf 9961593105864873598982) (lf 138549069316126) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288702989) (lf 6510223439) (lf 7449927759)) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6863008549520194945170) (lf 16711868629) (lf 8255135803)) (node (lf 34636831121435) (lf 34638307647519) (lf 53332690001951) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3309947) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 1695949) (lf 860263)) (node (node (lf 2951695242168969052168) (lf 15033720928) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3288719375) (lf 123159329734800) (lf 1007667)) (node (node (lf 14429708439) (lf 16913031292) (lf 14429708439) (lf 14429708439)) (lf 1098977826827436180) (lf 6376087579) (lf 68726725247036)) (node (lf 999903581552459926) (lf 105015642808479) (lf 14967038111) (lf 3227943))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (lf 97318121824393) (lf 7315628109) (lf 128108608659625)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 51132995624981) (lf 2056371)) (node (node (lf 17044376608787) (lf 125359358771296) (lf 17044376608787) (lf 17044376608787)) (lf 1107986125593821334) (lf 53332555767837) (lf 1153058959534047422)) (node (lf 1466531) (lf 1614019) (lf 6913040483) (lf 3277117)))) (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (lf 125906229502117) (lf 5839118407) (lf 9003074085041038983332)) (node (node (lf 86321394720901) (lf 92369580261406) (lf 86321394720901) (lf 86321394720901)) (lf 1417379) (lf 6375989263) (lf 8389501005)) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 51682885648454) (lf 2023607)) (node (lf 33537319477261) (lf 33539064504349) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 4765294601) (lf 9076870068535266394310)) (node (node (lf 113810124972175) (lf 12080930868) (lf 113810124972175) (lf 113810124972175)) (lf 7315234853) (lf 663629) (lf 16040911023)) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (lf 29140480991253) (lf 16711950549) (lf 16980598971)) (node (lf 52229017165847) (lf 1432179319744348190) (lf 12913153249393756454942) (lf 3326235))) (node (node (node (lf 2617319431) (lf 9663963152) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 1695939) (lf 7047274537)) (node (node (lf 792713258540826760) (lf 15436374118) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449468967) (lf 5704933395) (lf 67076786634802)) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (lf 30239992635415) (lf 14832853147) (lf 1153060609606910172)) (node (lf 53328528793617) (lf 17248542897) (lf 53332690051153) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104984289445) (lf 15906513101) (lf 128108541542568)) (node (node (lf 12013756563) (lf 125355600674856) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 50583239802900) (lf 9224480056518695862450)) (node (node (lf 10404369013426366930962) (lf 136354475212896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 66524279136309) (lf 68725718556749) (lf 17249050849)) (node (lf 55528357437477) (lf 1613893) (lf 1876069) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (lf 8412526040113757855906) (lf 5839052807) (lf 56631493189671)) (node (node (lf 112710479126669) (lf 116558836432926) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 14027448463) (lf 110016824868412175078228012)) (node (node (lf 14295474325) (lf 117659958689846) (lf 14295474325) (lf 14295474325)) (lf 3691405331) (lf 14430134471) (lf 2039929)) (node (lf 121506572230797) (lf 68723570810925) (lf 8265136760400524181660) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 43985163288584) (lf 9076870068535266164902)) (node (node (lf 927828394321764486) (lf 1597475) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906250925) (lf 6510223377) (lf 7315529777)) (node (node (lf 47832446984199) (lf 15435874371) (lf 47832446984199) (lf 47832446984199)) (lf 270246767524986900) (lf 136354475983060) (lf 68727732019293)) (node (lf 52231030431767) (lf 12819292335) (lf 15101321423) (lf 3293473))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 31339370061861) (lf 1925339) (lf 8121032805)) (node (node (lf 936845489248239752) (lf 1925283) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879702695) (lf 14698586323) (lf 2007251)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 252231819058266134) (lf 53332555817045) (lf 17249001711)) (node (lf 1297089471455658000) (lf 17181425840) (lf 53332622934096) (lf 3309867))) (node (node (node (lf 1140924421) (lf 13087506460) (lf 1140924421) (lf 1140924421)) (lf 1044928033423917192) (lf 13758931085) (lf 893035)) (node (node (lf 29139004465171) (lf 136350717116456) (lf 29139004465171) (lf 29139004465171)) (lf 3288703017) (lf 14295916741) (lf 16712114357)) (node (node (lf 120407194837147) (lf 15772450916) (lf 120407194837147) (lf 120407194837147)) (lf 4228358203) (lf 105180088500219139439820828) (lf 17249050873)) (node (lf 29140078338053) (lf 6778691653) (lf 486445941139456068) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 98531217821735768159698950) (lf 468430992672604198)) (node (node (lf 918828891648401540) (lf 126454441230366) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064430754) (lf 16040845519) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 12214689846) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 14430036119) (lf 1153058410315284712)) (node (lf 120956816408724) (lf 11658900734477227884572) (lf 1826911) (lf 3326229))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 647245) (lf 66527500755045)) (node (node (lf 44533509398543) (lf 14228414548) (lf 44533509398543) (lf 44533509398543)) (lf 1062946280693858444) (lf 123709085556881) (lf 60480119504944)) (node (node (lf 12282159251) (lf 1925315) (lf 12282159251) (lf 12282159251)) (lf 99517816152213) (lf 8255152219) (lf 68727664902236)) (node (lf 122606218076311) (lf 1564847) (lf 122610245099679) (lf 3227941))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 3837174991453258285064) (lf 6241787981) (lf 8121032745)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 14698569875) (lf 2023635)) (node (node (lf 1237129) (lf 14362173526) (lf 1237129) (lf 1237129)) (lf 105015642742935) (lf 51133398294557) (lf 16040845503)) (node (lf 417827) (lf 565315) (lf 53332488618016) (lf 3309875))) (node (node (node (lf 9731907719) (lf 125354795368476) (lf 9731907719) (lf 9731907719)) (lf 483373) (lf 8707854109071898083468) (lf 1941739)) (node (node (lf 46731190509573) (lf 13087703092) (lf 46731190509573) (lf 46731190509573)) (lf 11879702697) (lf 14295802005) (lf 16443547861)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254906427) (lf 139103053766869) (lf 3187075)) (node (lf 88255274414894044026257412) (lf 55531042021381) (lf 130307766132963) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (lf 125906229469349) (lf 954875284410613892) (lf 8707908163813707907236)) (node (node (lf 756683911430455428) (lf 138548935098396) (lf 756683911430455428) (lf 756683911430455428)) (lf 876603) (lf 6375989319) (lf 8389501029)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 11879653521) (lf 52232641470487) (lf 16712130743)) (node (node (lf 51131384569883) (lf 16912449643) (lf 51131384569883) (lf 51131384569883)) (lf 12550824091) (lf 123709890863261) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 1035941177349128326) (lf 128108608413863)) (node (node (lf 87420906365063) (lf 11274616867) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 663631) (lf 7449927727)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1761493) (lf 13946297033705294348346)) (node (lf 52229017165851) (lf 1432179320012849198) (lf 53332689936415) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3342715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 1679555) (lf 7047274537)) (node (node (lf 97316511015053) (lf 15301640227) (lf 97316511015053) (lf 97316511015053)) (lf 7449485359) (lf 1728595) (lf 811091)) (node (node (lf 12282159239) (lf 117661971955796) (lf 12282159239) (lf 12282159239)) (lf 1098977826827436180) (lf 8255135771) (lf 9445872513900345131228)) (node (lf 999903581552459918) (lf 12819292335) (lf 14966972575) (lf 3260711))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 3984911095072614285324) (lf 136904835915945)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 46734814781461) (lf 1859795)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220062870) (lf 68725987057741) (lf 1153056760510791870)) (node (lf 1859747) (lf 1630403) (lf 106993846205060452603936802) (lf 3309885)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 6912860231) (lf 1892455)) (node (node (lf 95117487743109) (lf 98966650126366) (lf 95117487743109) (lf 95117487743109)) (lf 1532077) (lf 4058707078566841466894) (lf 8389500973)) (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 51682885648406) (lf 16577781975)) (node (lf 51131384602653) (lf 68723570860085) (lf 139103053717661) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 5436399625) (lf 9076870068535266394278)) (node (node (lf 96217938911367) (lf 12214255651) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 6510223437) (lf 16040714415)) (node (node (lf 30238650327047) (lf 15033983072) (lf 30238650327047) (lf 30238650327047)) (lf 33538930286613) (lf 1843413) (lf 2056411)) (node (lf 52231030448159) (lf 12819325111) (lf 12913148743045081579550) (lf 3178785))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 1794255) (lf 8121032805)) (node (node (lf 936828446616682632) (lf 876579) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228243471) (lf 6107619411) (lf 2023669)) (node (node (lf 118208171532435) (lf 14227955796) (lf 118208171532435) (lf 118208171532435)) (lf 34638307581975) (lf 14967070875) (lf 1139548161054703836)) (node (lf 53328528777233) (lf 1556656) (lf 53332690051105) (lf 3195179))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 14027432077) (lf 136355080093864)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 46734747664404) (lf 16980582645)) (node (node (lf 10404369013426501148690) (lf 138553498501216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279136297) (lf 51132995575837) (lf 2105597)) (node (lf 29139809902597) (lf 5704884293) (lf 59930162520101) (lf 3244351)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (lf 8412490009117514285188) (lf 6912794631) (lf 61029808136231)) (node (node (lf 95118293049477) (lf 117658348077086) (lf 95118293049477) (lf 95118293049477)) (lf 1925295) (lf 14966972615) (lf 139104127590605)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (lf 92484965266054652776169490) (lf 14967038151) (lf 17249018101)) (node (lf 121506572181645) (lf 68723570810909) (lf 9298167940976811344028) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 57179302821896) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 1335363) (lf 927837190414786694) (lf 927837190414786694)) (lf 11611185293) (lf 663569) (lf 60480388137040)) (node (node (lf 10256632915856606773254) (lf 15436636262) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 252230719546621972) (lf 1794139) (lf 68727732019261)) (node (lf 2287540397372235497486) (lf 12819292319) (lf 123710025097375) (lf 3326241))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 1053962173398220994) (lf 66527500738601)) (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14295916691) (lf 2007219)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 279253966913847318) (lf 68725987057755) (lf 17248936159)) (node (lf 1335331) (lf 17181425840) (lf 436900847076114464) (lf 3326251))) (node (node (node (lf 2751537157) (lf 116558702215196) (lf 2751537157) (lf 2751537157)) (lf 1044931881915957384) (lf 15906611405) (lf 909419)) (node (node (lf 46731190509587) (lf 138549740404776) (lf 46731190509587) (lf 46731190509587)) (lf 3288702993) (lf 14295916693) (lf 16980549861)) (node (node (lf 120407060603027) (lf 136354743648356) (lf 120407060603027) (lf 120407060603027)) (lf 4094124083) (lf 105181121531399715726917660) (lf 17249050849)) (node (lf 55528894341157) (lf 5704818693) (lf 486445941139456036) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (lf 25841275035655) (lf 127008023109831) (lf 495453140528185382)) (node (node (lf 918828892453707908) (lf 10604077086) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 14966972559) (lf 1067481769849749676)) (node (node (lf 117108525670533) (lf 15772074038) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 16577650839) (lf 2056315)) (node (lf 120956816408716) (lf 11658900734476825231388) (lf 53332690034775) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 745551) (lf 7047274597)) (node (node (lf 26940249612297) (lf 14362001443) (lf 26940249612297) (lf 26940249612297)) (lf 1433647) (lf 123159329751244) (lf 59380607877168)) (node (node (lf 14429642899) (lf 16643981379) (lf 14429642899) (lf 14429642899)) (lf 99517749035156) (lf 6241869851) (lf 68727664902204)) (node (lf 105014031999119) (lf 1564831) (lf 14967070879) (lf 3260709))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 3837174995301750325256) (lf 7315529805) (lf 860201)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 11745419407) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 1220745) (lf 15772336214) (lf 1220745) (lf 1220745)) (lf 855784546461073558) (lf 68725718605853) (lf 1153058960071049438)) (node (lf 811043) (lf 581699) (lf 15101305041) (lf 3178813))) (node (node (node (lf 11342520455) (lf 126454307012636) (lf 11342520455) (lf 11342520455)) (lf 876589) (lf 1695823) (lf 1958123)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 11879702673) (lf 16443416725) (lf 16443547829)) (node (node (lf 981886983952621714) (lf 136354877866086) (lf 981886983952621714) (lf 981886983952621714)) (lf 8254873627) (lf 121510733455517) (lf 3195139)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 128108474179749) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (lf 125905424130181) (lf 1026932878448541828) (lf 9003056068993060733092)) (node (node (lf 1155085) (lf 10603487262) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 7449731143) (lf 7315693645)) (node (node (lf 12147925139) (lf 12080472116) (lf 12147925139) (lf 12147925139)) (lf 797232803100295312) (lf 47834326425623) (lf 2023655)) (node (node (lf 33537319477269) (lf 16913358972) (lf 33537319477269) (lf 33537319477269)) (lf 16845856923) (lf 139103322218653) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 30239724199943) (lf 1035945575395639430) (lf 131407143526599)) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 6510223439) (lf 13503516619794991923246)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (lf 33538661834789) (lf 1843415) (lf 2072827)) (node (lf 18144022421519) (lf 1432179320012849182) (lf 52232909938719) (lf 3195163))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 1794253) (lf 8121032807)) (node (node (lf 97316511015049) (lf 15302156388) (lf 97316511015049) (lf 97316511015049)) (lf 4228243495) (lf 5839167571) (lf 811059)) (node (node (lf 14429642887) (lf 123159530176596) (lf 14429642887) (lf 14429642887)) (lf 134152566636692) (lf 4501428942933745877018) (lf 1153060609606975724)) (node (lf 999903581552427150) (lf 12819292319) (lf 8265145767599913156766) (lf 3309863))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 128104447402121) (lf 14027432133) (lf 136904835899561)) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 51132995510293) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 15033262176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 53332555702301) (lf 1126035162746568894)) (node (lf 1351717) (lf 1728707) (lf 15504023779) (lf 3326269)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 5302181895) (lf 61029808365639)) (node (node (lf 112709673787525) (lf 100066161770526) (lf 112709673787525) (lf 112709673787525)) (lf 1925293) (lf 14966989007) (lf 68726792429645)) (node (node (lf 10537312389) (lf 13087719478) (lf 10537312389) (lf 10537312389)) (lf 3557187603) (lf 47834259308566) (lf 16577781943)) (node (lf 3394345040695296950284) (lf 68723570860061) (lf 139103053652125) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 5436383241) (lf 8781695141208057757862)) (node (node (lf 113810124955783) (lf 12215148598) (lf 113810124955783) (lf 113810124955783)) (lf 11879686309) (lf 53331750395921) (lf 1076488969238724782)) (node (node (lf 47830836371463) (lf 15301640259) (lf 47830836371463) (lf 47830836371463)) (lf 33538661720085) (lf 2040021) (lf 2056379)) (node (lf 52228882915351) (lf 12819325087) (lf 15101321435) (lf 3211553))) (node (node (node (lf 4764852231) (lf 92368640737296) (lf 4764852231) (lf 4764852231)) (lf 22542605918217) (lf 1925327) (lf 860261)) (node (node (lf 936845489248256140) (lf 1925155) (lf 936845489248256140) (lf 936845489248256140)) (lf 7449600047) (lf 5839151123) (lf 2056437)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 279253966913945638) (lf 9224371956933029675162) (lf 1153060609204256988)) (node (lf 1297054836638056464) (lf 17181425840) (lf 53332689952801) (lf 3244331))) (node (node (node (lf 1140924423) (lf 98966515908636) (lf 1140924423) (lf 1140924423)) (lf 792726454291169416) (lf 14832738501) (lf 136355080077480)) (node (node (lf 7748434236364146507923) (lf 11275165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719377) (lf 50583239688212) (lf 16712114405)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119913) (lf 68725718556701) (lf 2105593)) (node (lf 55528894308389) (lf 6778626117) (lf 55531981545509) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 56630687948871) (lf 495453140528414790)) (node (node (lf 112710479093893) (lf 123155906297886) (lf 112710479093893) (lf 112710479093893)) (lf 1532067) (lf 16040714439) (lf 139104127590573)) (node (node (lf 14295408773) (lf 125356540198966) (lf 14295408773) (lf 14295408773)) (lf 12282405043) (lf 14967038103) (lf 16712114409)) (node (lf 86321998758028) (lf 68723570745373) (lf 9298167940976811278492) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 57179973926920) (lf 1908841)) (node (node (lf 927837191354310790) (lf 1597603) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 6510223377) (lf 60480388137008)) (node (node (lf 10256777031044682629126) (lf 1925187) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 270245118056103956) (lf 6376104027) (lf 68727731888189)) (node (lf 3468267126628559306766) (lf 1564855) (lf 15101321375) (lf 3178789))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (lf 31339370061833) (lf 1679437) (lf 7047258153)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 14698602707) (lf 2056439)) (node (node (lf 7896026205551422750854) (lf 125358687682646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253416822489110) (lf 53332555816989) (lf 17248936127)) (node (lf 303139) (lf 2097328) (lf 53332622934048) (lf 3309873))) (node (node (node (lf 2751602697) (lf 117658213859356) (lf 2751602697) (lf 2751602697)) (lf 1044931881915941000) (lf 14832738445) (lf 876643)) (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (lf 3288670225) (lf 14832804037) (lf 16980549845)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 8254890043) (lf 139103322218715) (lf 17249018081)) (node (lf 55528894275589) (lf 6778560517) (lf 468429893160960036) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 118211393151111) (lf 131407277777095)) (node (node (lf 1171471) (lf 15771877406) (lf 1171471) (lf 1171471)) (lf 3288703013) (lf 16040714383) (lf 1135037413930401964)) (node (node (lf 117110136348821) (lf 136351656640566) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 122609976533143) (lf 8389615707)) (node (lf 120956816359564) (lf 1564735) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 876635) (lf 57731273498665)) (node (node (lf 44533509529617) (lf 14362632278) (lf 44533509529617) (lf 44533509529617)) (lf 3288719399) (lf 114912791199888) (lf 1007715)) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (lf 134152566751396) (lf 6376087635) (lf 68727664771132)) (node (lf 855771350710796430) (lf 12819325111) (lf 14967038159) (lf 3309861))) (node (node (node (lf 10134610055) (lf 126453501706256) (lf 10134610055) (lf 10134610055)) (lf 3837174995301750308872) (lf 6241755205) (lf 8121032745)) (node (node (lf 3422740499) (lf 100066832859176) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 1744981) (lf 2056419)) (node (node (lf 10067542152) (lf 136353804124246) (lf 10067542152) (lf 10067542152)) (lf 1107989974220161190) (lf 53332555767885) (lf 1153058960071049406)) (node (lf 1351843) (lf 680003) (lf 1153045214564942032) (lf 3195197))) (node (node (node (lf 9731907717) (lf 10469859356) (lf 9731907717) (lf 9731907717)) (lf 385059) (lf 5436465223) (lf 1925347)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 11879686313) (lf 9003002017000365523092) (lf 16443416757)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 4501284810151336230938) (lf 139103053766813) (lf 3227907)) (node (lf 95119098552453) (lf 125908377247941) (lf 130307497435301) (lf 3211591))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a392c6790e49 0x1684285498b8822 0x263e3208918931b 0xd761ae86dd06c9) (w 0xcf619e86d5068d 0xcf21b2c31706c1 0x46e08d89918406 0x65a4c9c4c70a19)) (q (w 0x1b042744995856a 0x193c2fc49978e76 0xa6a4ccc68507e6 0x26a4cdc3b10776) (w 0x1b3c3a5499d88e6 0x1b1c1a9474b8e9e 0x1044288474f8c36 0x1814368860a933f))) (q (q (w 0x98e13183cc8c0b 0x18b2305c2e50169 0xd424d0c6dd0dce 0x1b2428649a38d86) (w 0x269e1858350934b 0x1c9c3a249a98262 0x131c27549ab8dee 0x41c08a8020935b)) (q (w 0x4e409f8020935f 0x131c098850e9363 0x26d636683409367 0x26de18f831d02f5) (w 0x26223e2c8350f89 0xa6a4dcc6f30df2 0x185a4ddc3af0772 0x1db43a449bd8bc6)))) (q (q (q (w 0x20fc40249bf8e4e 0x270e1de81be9383 0x23944e2c52d11d1 0x27263938748938f) (w 0x1aea4e5c6f9137d 0x1db44c449cd8c82 0xf1c1ae49cf8ede 0x274e36285f693a3)) (q (w 0x275638583c706c1 0x5b24ebc36b0669 0x1d1a0b6c54506fa 0x25cc14d49d98e4e) (w 0x276e0ef81fd040a 0x1e9a4e4c76b1391 0x1e7409a47a7907e 0x21bc08c887493bb))) (q (q (w 0x27863ce813693bf 0x266a4f1c2ff0535 0xd3a4f2c8bb129e 0x275a166c2cd0592) (w 0x1a0c3a649d78616 0x46446e49e78aa2 0x1bb448649e991ca 0x46448849eb8de6)) (q (w 0x4644a849ed91ee 0x1e1c3d149ef9216 0x1bb437b89508f0f 0x1f4c40c880a8f47) (w 0xd024f8c2870882 0x27d608689f38636 0x1d224fbc1fd0679 0xef41ea49f98df2))))) (q (q (q (q (w 0xa1c3c587d493f7 0x27f638583608fab 0xed44ffc23906b9 0x280e082815e9403) (w 0xf3a502c3bd038d 0x28260fe8a079336 0x17da505c3b707a1 0x1cac14d4a0d8d8e)) (q (w 0x1e7e41d879e941f 0x44c47e4a118fda 0xd024efc9df0222 0x1e2c3d24a13862e) (w 0x2856157829a8f4b 0x24fe46b893f0041 0xa6a50bc23306b9 0x1da438d43bf877e))) (q (q (w 0xa6a50dc7011433 0x7841394a1d8d2e 0x1a0c3a54a1f83be 0x288e26384ec9443) (w 0x13b2512c70b06c5 0x1f4c1434a278d92 0x136c0ba854e8fa7 0xbfc0fe827682eb)) (q (w 0x28162db8a0489b7 0x224644488910041 0x28a60a18147027a 0x22fc49489b11129) (w 0x1c441b149b19452 0xc5c37c83409453 0x28b606888589457 0xf32517c6851291)))) (q (q (q (w 0x10c2518c2db05a6 0x1c9c3ae4a3387d6 0x28de41d877e946b 0x1a7a51cc00d0f9e) (w 0x28ee3008607056e 0x1a7c15982b704ed 0x3451b8806947b 0x1b8c3b34a378882)) (q (w 0x29062018a3a947f 0x201a521c30b0661 0x1afc2fa4a459076 0x5cc2bf854e948f) (w 0x292e34a86029493 0x1e22526c30b069d 0x1cb437547898f16 0x293e36285f28f17))) (q (q (w 0xc743754a5189d2 0x29560f7825894a7 0xc7414d4a578ca2 0x296e39486ea94b3) (w 0x29762b180fd09d5 0x17da52fc1e70669 0xf42530c1ef0cae 0x1a1448b4a63875a)) (q (w 0x299e263850a94cb 0xa6a534c4b10bb5 0xfcc2744a6b8e5e 0x29be379871a94db) (w 0x1dfe3c0877f0019 0x13aa3c0c6ef0c01 0x70a538c3350d92 0xfcc4814a7382e2)))))) (q (q (q (q (q (w 0x29de1f9891694eb 0x7841208a5906c1 0x29ee18b833e94f3 0x10da53ec2370535) (w 0xf3253fc4b10cba 0x28e41434a81860a 0x2a0e1058a7a9473 0x10c2542c3f309dd)) (q (w 0x1f3c1434a878962 0x2a26363834e8f9f 0x2a2e27586c10e75 0x1102546c6bf0be5) (w 0x1b0439f4807900e 0xfcc3278430951f 0x16f40b9854e9523 0x289c19a4a938e5a))) (q (q (w 0x2a5e01f8340952b 0x67a075c0eb0645 0x1a5c30143238116 0x2a6e2af84e89533) (w 0x1de63bd87790019 0x25da3bdc16f0385 0x27ae37789eb03de 0x221454ec56309d5)) (q (w 0x2a862b185d6953f 0x1d9a535c68114d5 0x1c9c3af4aa38b7a 0x2a9e1858352954b) (w 0x2aa628786c906a5 0x1d9a555c4030c0d 0x5bc0cd4aad878e 0x2ac604880ce955f)))) (q (q (q (w 0x2ace19986c30e7d 0x2ad626a831f0dd5 0x2ade085816f01dd 0x12f255cc3c10ecd) (w 0x2aee06580d10126 0x1d7255ec76f0e35 0x125455e86cf0e2a 0x14a403483e50846)) (q (w 0x2afe03f80cc8e2b 0x1c0c31286290e29 0x2b06092815e8e2b 0xe54561c0fd0665) (w 0x2b1e07884ea958b 0x1cea564c1c90bad 0x12542114acb8d0a 0xe1c1c286ea959b))) (q (q (w 0xf9428f8acc870f 0x1a341c9873c959b 0x2b4625885d8959f 0x1584569c4b10ba5) (w 0x2b5e036815e95ab 0x168c5694ad9824a 0x11044e0881695b7 0x22c55f45ad8b5a)) (q (w 0x2ae63978ab89383 0x143a55fc2dd0169 0x15a42e94add824a 0x7bc4cc4adf8962) (w 0x2b8e294894495c3 0x2b9630384710c05 0x17d2573c14106c1 0x26b2574c3350d8e))))) (q (q (q (q (w 0x2bb607e8aeb8ade 0x852577c2dd016d 0xabc1eb4af1855e 0x2bce1a0803f042a) (w 0x143c57ac6c50c2d 0xf4434b899a95ef 0x266a57cc7270e8e 0x2bee1e883d70606)) (q (w 0x1d1c37182af067d 0x12d421b4afd8566 0x2c062b784ea95ff 0x1c0c33085e70c61) (w 0x2c16048819e9607 0x29ea583c6ab0535 0x13b254bc317152e 0xcf2584c3f313a6))) (q (q (w 0x1d82585c3d7055e 0xfac3044b0d8b6e 0x2c462f18618961f 0xcfa3fbc83f0fed) (w 0x2c4e1468319042a 0xd8a579caf3067d 0xcf258ac06700d2 0x1b1430d4b1783ce)) (q (w 0x2c6e111861c9633 0x178c58ec3f314c1 0x2c8621686ba963f 0x2c8e2638a7509d9) (w 0x7841698145048d 0x1cf2592c35f06c2 0x102431a4b278d0a 0x17e2595c6a11653)))) (q (q (q (w 0x4941b14b2d8d0a 0x44419e4b2f8432 0x2cce03386349663 0x1dc59ac4b50871) (w 0x2ce616983d4966f 0xf441eb83031375 0x2cf605482e69677 0x143a59fc2b307ad)) (q (w 0x5c41c44b419632 0x1c2c1db835e9687 0xcc01a833c968b 0x2d260788b16968f) (w 0x25725a5c77107a1 0x16c1224b4d935a 0x2d3e1a0815f062e 0xacc3a38aeb1311))) (q (q (w 0xc6414d877107ae 0x27bc07889830dc6 0x257c0888883064a 0xabc4cd4b518a4e) (w 0xcfc3b8898307ae 0xb6c1258b4f16a2 0xd6c032824496a7 0x2bac490435b85b6)) (q (w 0x1cac50e4b558eea 0x154453b87490e96 0x131c48e89ad09da 0x244c5aa8aeb1242) (w 0x4444f6852710e2 0xb6c1928b4f01e2 0xdb41db824b06b6 0x92c5a5835b16a6))))))) (q (q (q (q (q (q (w 0x27b618b8b4486b7 0x28764af836d1226 0xc5c1b181590681 0x2d3e208850e94ef) (w 0xd6c4f64b53824a 0x260c1b6891c93db 0x2d5e078833c96ab 0x266c1eb8aeb055e)) (q (w 0x2d6629689110ee2 0xc1c22a80a70199 0x1a542bb85dd013a 0x1d2408a815d135e) (w 0xe0c1a08af30e8e 0xb5457e829b0632 0x2d64490877507ae 0x28521c1c90f10e2))) (q (q (w 0x1dc41eb49af85aa 0xd1c18c89af142b 0xdb41c181110682 0x2c0444143838496) (w 0x18c2579c0f10222 0x2d4419f4b5980ba 0x266c1dd83d7055e 0xc644d74b518ee2)) (q (w 0xd1e1eb8341068e 0x2d541c1877116a2 0x149c50e89ed1696 0xe0e298835b86b6) (w 0x26624f6c6350cd9 0x1b9c19f4a1d83ce 0x8244dd4b518da2 0xcf25adc3d1067a)))) (q (q (q (w 0x2d761eb8af195e2 0x440078b5b02ad 0x149c125815916ba 0x2d6c579815e96b7) (w 0x25444af86fd098e 0x2d54296852706b6 0x18d25adc5310ee2 0xb643af4b5d8e1a)) (q (w 0xf5c5a38af096bf 0x1e263c4800c95e3 0x2bc25b0c2b30c11 0x2d6c1ad815d0dfa) (w 0x2bc63b885310496 0xf425adc0770871 0x12d435e4b63873e 0xc0c532885316cb))) (q (q (w 0x197c1e883d71336 0x2bc41b6835b0dfa 0xd6e2988b550ee2 0x1be44dc836d1241) (w 0xd7a1adc35b0706 0x282a1c1c3b31672 0xd6e1ad8af18ee2 0x187259cc24306c5)) (q (w 0xba450a4b678822 0xbdc42b435b86b6 0x2dae2638b4e96d3 0xefa5b6c20f0679) (w 0x83c1a143bf878a 0x1c3c1b24b6f8dfa 0x44007815696e3 0x2dd6350876696e7))))) (q (q (q (q (w 0xf0c1ae82dd038d 0x2dde2f1861a8787 0x82c19f4b798822 0xedc385836496f7) (w 0x2dfe17b886496fb 0x32a5c0c2e90799 0x21725c1c05b00c2 0x78c5a24b8585ee)) (q (w 0x14c446b4b8783c2 0xd6c5c388af06da 0x2e1e092899286b7 0x25425c4c0fd1601) (w 0xdb447b4b8b8a5a 0xda448f4b8d9216 0x2e365c68b8f86de 0xd6e1ad8af10a62))) (q (q (w 0x29162208a450ff1 0xc5c5c8c14113a9 0x228c09889209727 0x2e5e36f8608972b) (w 0x29ac14d83c10ec1 0x1b8c33d87469733 0xd1e1e88341068e 0x1d8e3b186d70ec9)) (q (w 0x1d9644d81311231 0x2e6e57e8a0f0e91 0x8525cec3f312ed 0x182a5cfc03b056a) (w 0xf44ce460b893e 0x2bbe0308aee933b 0x2e7a55fc061157d 0x19f43574b9f83be)))) (q (q (q (w 0x10961f284248d5f 0x108a2f4c3e90bd1 0xf9c26e442387ca 0x10161f1840489bb) (w 0x912203c3e3080d 0x784124424583c2 0x91e0f082468493 0x1a72213c3e5084d)) (q (w 0x19ec34f469d8cf6 0x8560ef82148d3f 0x85a108c1df0421 0x77c109421783be) (w 0x27ae37689ea8427 0x26ba075c38501d5 0x4441a0438583be 0x1a4e3398692935f))) (q (q (w 0x8b24dac6dd1369 0x764118422d83b2 0x8be0ec822e8463 0xff218ac1db0629) (w 0xf7420d43fd87b6 0x1a9e33a86a68837 0x7e22f2c6770bc9 0x75c0fd41f983ae)) (q (w 0x28060a88a0083f7 0x2a62525c6f51495 0x1c145734a998dea 0x2aae37d8aaa95cf) (w 0x29e25bcc63d16f1 0x19ec51e4a798e1e 0x2c4e14b8b12947b 0x2822520c6fb1481)))))) (q (q (q (q (q (w 0x1bd457c4a0983be 0x1e163c2800c95f3 0x323bec77d0019 0x1f2c143400d8f06) (w 0x1f2e3e682868f07 0xc52143c7d1050d 0x1f6c18a47cd8fb2 0x1f464018440862b)) (q (w 0x11023ecc8050881 0x202c22047db9012 0x110640684409007 0x1792402c8210bc9) (w 0x207c2f24809904a 0x203641185e49017 0x1c922f2c81d0bc9 0x2114392481d9082))) (q (q (w 0x1c964218724903f 0x20ba3f4c83d0fd1 0x20f43c14821907a 0x1f4641e87d08f07) (w 0x1ee22f2c83d0bc9 0x20fc3ef47b9907e 0x1df641f877c8fbf 0x1f623e5c83f0f95)) (q (w 0x20fc40547d9907e 0x1e5e41d87969017 0x1f0a3ddc83b0f75 0x20ec3fc47c39076) (w 0x200641d88008ff3 0x1ef2402c83b1009 0x20d400647bd906a 0xa1e41a8286801b)))) (q (q (q (w 0x1eca3edc8350fb5 0x20643fd47b39032 0x1e1640c87848ff7 0x1fc2401c8191005) (w 0x1fcc3c947f18fe6 0x1eae3f987aa8f27 0x1e6a3e4c7f30f91 0x1fcc3f3479b8fe6)) (q (w 0x1ed63f987b48fcf 0x823f9c93b0041 0xf9c010444b8896 0xf8e1f1802087cf) (w 0x8240cc8b30041 0xf6401048239272 0xf961f2802087b3 0x821f4c3e90041))) (q (q (w 0x11440104445888a 0x2096471802088a3 0x82417c9310041 0x250c0104835924a) (w 0x20f649480209077 0x8241fc90f0041 0x24b40104841926a 0x211647d80209087)) (q (w 0x8242ac8550041 0x7c22a402190e6 0x21ce45b8454803f 0x115200ac01508a9) (w 0x234c439401b8036 0x1fce46987f288ab 0x3aa2f4c1e50bd1 0x75440c40eb83c6))))) (q (q (q (q (w 0x208e46888229033 0xfa21ecc8b507b1 0x1bcc54b43e983ca 0x20260ee880890e7) (w 0x1792406c1dd1019 0x77440545e583ba 0x20160ee88049017 0x20ba412c8a71049)) (q (w 0x22ec41a482f918e 0x20ee46d883a906b 0x20fa41ec8bf1079 0x232c420483f915e) (w 0x210e46188429083 0x2152422c8ab1089 0x21ac010484d909a 0x215637c8afc8043))) (q (q (w 0x2cda459ca7906b9 0x1db457c48b78cba 0x23ee0f78ae891c7 0x17e2487c6830c11) (w 0x2834198492583de 0xc3451c492983de 0x7c49f492d861e 0x24c64c180150036)) (q (w 0x24d60a2813b07c5 0x24e60a2813b127d 0x24ee11d870f0c61 0x250e13982af042d) (w 0xcca53cc36b1351 0x2ba61b58a978616 0x2be6102831b0685 0x241257ec3bf13f9)))) (q (q (q (w 0x104c3bf4b378822 0x2e862868511099e 0x2e8e2d485a71005 0x2e960a2813b1049) (w 0x2e9e0a2813b1089 0x18b25d4c65916c9 0xef41e84bab8476 0x2ebe0f78330975b)) (q (w 0x2eba5d8c3eb09fd 0xcfa5d9cb270d86 0x2c4c18c8bb5807e 0x215416a829b1627) (w 0x2ede1a383d707a2 0x2ee619e8b9f033d 0x2eee2fa86bf0e75 0x28de26584c9146d))) (q (q (w 0x17da5dec4b10871 0x1b1419e8bbf83ce 0x2f0627784e901e2 0x11d45e1c2b70d39) (w 0x2f1e2cd8520978b 0x283a513ca270665 0x283e3a587490566 0x89610f82251471)) (q (w 0x2eda5e4c7270ec1 0xadc10a4bb78df2 0x1b8c19f8341007e 0xd025e5c74b0e92) (w 0xa6a589c3191626 0xf325e6c30305fa 0x12b42204bcf873e 0x3740b34bd1894e)))))))) (q (q (q (q (q (q (q (w 0x2f4e34386b481bb 0x175a5eac2231621 0x2f662ab8bd78b3e 0x1ada5edc3191685) (w 0x9625eec6730cea 0x29225efc1d903ae 0x16ee39485bb09ae 0x218a394c5530881)) (q (w 0x292646b8983179a 0x20ae401882b0d25 0x25d25f0c31306a1 0x13a25f1c65b0ca2) (w 0x1c245e44be58aa6 0x2fa62a88a2097cf 0xe9e1d382810755 0xeae1db83bd111d))) (q (q (w 0x24c25ebc55317ad 0x2f9c24d8beb8b72 0xa6a5f6c709154a 0x2940e34bef85b2) (w 0xef45f34bf1927e 0x8525f9c76d0b86 0x88c30d4bf5855e 0x2fe623a874897ef)) (q (w 0x2fb639389d917da 0x1d2423a857b1261 0xd4a5fdc72713b2 0x1db45e44bfd8442) (w 0x300634186b497ff 0x176a601c3b50799 0x19d435a4c05895a 0x17d44624c078ce6)))) (q (q (q (w 0x1b2a604c1d703ba 0x5f40ce44e589ca 0x303634285f29817 0x19cc33c873d1309) (w 0x30463ee8398981f 0xf32609c3770f06 0x1f446084c15876e 0xea414387ee982f)) (q (w 0xedc3b34c1986e6 0x1cec33c8c129837 0xe7c1e94c138e86 0x11cc01e8406983b) (w 0x308633c873a983f 0xe3c611c7210e7d 0x309e3848766984b 0x30a61ef83db09d1))) (q (q (w 0x17e2615c76d13b1 0xf1c5e44c2d805a 0x30c633b85f4985f 0x30ce16082bf06a9) (w 0x308261ac2c1069d 0x75c12d4c218ce6 0xa843a14c3783b2 0x1a3c1fc8a509873)) (q (w 0x30f6546873a9877 0x2c4261fc0530c35 0x17d2620c2c5057e 0x14461f4c438bc6) (w 0x31162e188a2987f 0x17ca623c39f069d 0x7c46164c498bc6 0x312e37c8a7a985b))))) (q (q (q (q (w 0x313622f84630bf1 0x254a627c9cb1309 0x178c61f4c518dfe 0x3156341874498a7) (w 0x30c262bc6910bf1 0xa8439e4c318ce6 0x2a3439e4c598d22 0x3176251843698b7)) (q (w 0x1b2a62fc04307c5 0x291c62c4c618bc6 0xac12d4c598d22 0x7c00d882e98c7) (w 0xa9461c4c65802a 0x314637c8c509873 0x13fa633c71106c9 0x317a634c4d1023e))) (q (q (w 0x19dc2f94c5f83be 0x2c4c14d4c6b8ce6 0x116422e899698db 0x106c400880698df) (w 0x31ce38f873e98e3 0x7c00a801b1079 0x1b7c3b34c7592ba 0x6060c0854698ef)) (q (w 0x284a63cc4c909d1 0x96a63dc6ff023e 0x21cc10a4c7d8446 0x1482439c6f314f6) (w 0x13245f24c7f89b2 0x32062e1889297cb 0x2762641c15313a9 0x1a9c35b4c858ed2)))) (q (q (q (w 0x322634286bc990f 0x176a645c4970ecd 0x1a043ae44af895e 0x78c0ef833e991b) (w 0x323633e8c8c991f 0x14823ffc7ff0835 0x2482648c1250812 0x1a145284c938ac2)) (q (w 0x4840104c958ac2 0x2cec42b4121823e 0x325e45d894f1126 0x32664b98b3b10b9) (w 0x48264dc71f0e75 0x296c22a410d821a 0x4861f483e503c6 0x18c431582df0489))) (q (q (w 0x17a633f85e894b7 0x1aba5dacbb50681 0x2f9c51a8c9d85c6 0x327e5fc8c8497cf) (w 0x1a9a650c093033d 0x1a3c2f94ca38446 0x11c42034ca587de 0x1a3c1fc8996994f)) (q (w 0x32ae11583529953 0x32b6241847f0c2d 0x1762657c4090861 0x1a8430c4cb18b4a) (w 0x1cfc38e86bf0ece 0x18ac38a862c9967 0x109265ac7010e2b 0x2b3230fc61f092e)))))) (q (q (q (q (q (w 0x3a40be4acd80ce 0x16642238594996f 0x166633686008b2b 0x239a65cc5a31115) (w 0xd0265dc5a30e12 0x27a41a04cbd8232 0x21b41928563197f 0x330636686dd135e)) (q (w 0xe423b81950139 0x33606680d10562 0xf5c16a8855060d 0x1dc4585899a832b) (w 0xd1e37c83469617 0x4fc4124cc38eea 0x13743754cc58272 0x332602d8824998f))) (q (q (w 0x332665c7751415 0x6c03d80a70972 0x4541e88825032a 0x229c4788cc3020e) (w 0x29e2c185770eea 0x23741b5853111e5 0x29e66588df014e 0xf441eb82d51735)) (q (w 0x23cc1b588dd0df2 0x229c47880a70a62 0x29e3ba8ccb11be 0x2ce2066c05b048d) (w 0x1a1462d41958e1e 0x271e2e489c68973 0x23741b58af111bd 0x239c575886d0222)))) (q (q (q (w 0x29c47a80f10a4e 0x2ce658583d0814f 0x237c1b588dd0ee2 0x14c447980a715e2) (w 0x29e45388f1138e 0x33224e3c3f30869 0x149c4734b9b863e 0x332e34186049993)) (q (w 0x14325acc05b16b1 0x19344754ccd8b46 0x33463b68a0a999f 0x1a416f8629048d) (w 0x33563b68aa499a7 0x174a66bc4b70d79 0x103430b4cd98b36 0x168c4c94cdb8d46))) (q (q (w 0x337e44588e719bb 0x337a670c1311325 0x337e092813f028e 0xd025b6c11516d9) (w 0x17f410a4ce38dba 0x267c47645fd8086 0x239c44586310b46 0x51c09f806700ca)) (q (w 0x11e434f4ce5824a 0x33a6305876699cf 0x734675c4b70bb5 0x33be159874c99db) (w 0x57a678c1cb15a1 0xc1c04580c9174a 0xf42064c19f0562 0x7345684cf38eda))))) (q (q (q (q (w 0x33de18183cc99eb 0x18416e82471166 0x222c0a081c706ba 0x166c0e681c9109e) (w 0x15a41db85d30bb6 0x334447a84b111e2 0x33a267cc0a711d2 0x30541b08bcd0dc6)) (q (w 0xb740b882470e1e 0x23c40e381c300c2 0x1482674c35d114e 0x1b8c374876719a6) (w 0x168c65d88e706c2 0x23a42cd8ce91116 0x23a425885d306ba 0x32ee67c886d014e))) (q (q (w 0x222c674c5a30ba5 0x32ec0a4814111ce 0x32ee05388e90962 0x8c2058ba1100d) (w 0x22940928ba50a22 0x305267dc8ef11c2 0x104447682410192 0xd740af806d086e)) (q (w 0x50465c8cfa8193 0x149408988e70192 0x15842aa856511ca 0x23a42588cbb0aa2) (w 0x23d467c886d014e 0xedc479865919a2 0x32e62b085d28193 0x32465dc76f1415)))) (q (q (q (w 0x2c6658c898a8193 0xdac26f8cbf11b9 0x1b7438088f30a66 0x32446f80a70d9a) (w 0xc645f78766997f 0xd0419e82af0dc6 0x237408c86ff079a 0x23c4389836b0a66)) (q (w 0x32446f80a7114e 0x1dbc1e84bef997e 0xef45f788f3197f 0x23a447385a31116) (w 0x21b25f7c59b014e 0x1b8c2ed89af039a 0x1d9c42785610d9e 0x1db416c82fd11ea))) (q (q (w 0x33e61dd83d1079a 0x2f3435d86a11571 0x222c1de83cd05d2 0x176c0e681c9109e) (w 0x33ee45388f10ac6 0xabc35d8a6b16e9 0x2f0267ec3cd05d2 0x23ac5dc83f30aa2)) (q (w 0xcf467e899b0416 0x33e467d886d0222 0x23cc32c836b11ba 0x1494294870911ca) (w 0x229c47884b117de 0x32446f80a711d2 0x1c0c38d4bef8b36 0x33ee29488e699f3))))))) (q (q (q (q (q (q (w 0x29c4748bef15a5 0x14bc56a88e499fb 0x1ec672815e99ff 0x13fc41285fd133a) (w 0xd0437386e90636 0x1bfc19e82b50076 0x21b447289e9033e 0x154419285690ac2)) (q (w 0x17fc65345fd9982 0x1ba43a684ff0086 0x27a419e83410dc6 0x17fe37c832511ca) (w 0x57c23c807b0135 0x83c105882519be 0x44419e8bb9033e 0x26bc371831b0e9a))) (q (q (w 0x1be42ff856310da 0x33f42a885fd11ea 0x23a22fec0a711d2 0x23cc5f780a719fe) (w 0x237c2fe88dd06d6 0xacc64240a78192 0x23c445386ed0536 0x222c098850c8bff)) (q (w 0xf5c16a85ff075e 0x29c47a877307a2 0x14bc47388e5098e 0x23741b588f30a52) (w 0x32446f8bef0bfa 0x3262f38602814f 0x57a2fec4c71315 0x2fbe08785ff80fe)))) (q (q (q (w 0x1e0633085e70f01 0x1af2653c065048d 0x16344df4cc18962 0x339617486b699bf) (w 0x1c0c33085e70e29 0x1c0c330871a8e2b 0x33fe15983ce99fb 0x17da680cbcd07ad)) (q (w 0x2f341e64d0387e6 0x341e4e588f49a0b 0x2eea684c76f0ec1 0x293c2764d0b83ce) (w 0x178c31c85f4949f 0x6660dd81989a1b 0x343e29b853f09d5 0x34460ec81db069d))) (q (q (w 0xf5c1e883810709 0x34562f386ea9a27 0x317a614c5611851 0x13fc19e83410636) (w 0xf7431b8a8698bf 0xb940e34d1787b6 0x2b2268cc3bb0ec6 0x19645434d1b8b46)) (q (w 0xcf268ec3db07ba 0x9843164d1f840a 0x348e2d987629a43 0x14b468ecd1d1255) (w 0x34762938d1c9a4b 0x57c03686590869 0xf74493850f024a 0x3c468e83db07be))))) (q (q (q (q (w 0xf6c1ef892309da 0x344c19e4d1d9a4a 0x1bdc2c6874c9a27 0x1a5c37a89d89a4b) (w 0x34a63b983d09a4f 0x57a695c5311255 0x1bcc1a04d2d8106 0x34c635086169a5f)) (q (w 0x181a699c2e91839 0x2502525ca4b080a 0x345c38d86ed1852 0x14bc29889231256) (w 0x1d82614c76f0e06 0x1c0464ec75d193a 0x1c6c377892e9a2f 0x12c421886370c7a))) (q (q (w 0x24cc1ed83dd0e02 0x24be3b78d2b1852 0xf32499c07d04e9 0xe541994c299376) (w 0x347668e893c9a57 0x57a69ac11902bd 0x4641a34d3780fa 0x24be4978d1c9a73)) (q (w 0x34aa68ec30b0d95 0x177a69dc30b06d6 0xae434f4d3d8b6e 0x35062f386069a7f) (w 0x337a6a1c7750e91 0xf742854cdf8dee 0x4440cd4d4587be 0x35262b084e89a8f)))) (q (q (q (w 0x1af26a5c23b04e5 0x1dc42ef4d4d8d06 0x354625085de9a9f 0x186a6a9c0f102bd) (w 0x154462a4d558432 0xedc1ae4c558be6 0x356611d83629aaf 0x356e08c86ff0685)) (q (w 0xd0a67fccff13b1 0x357e18b8d5d8dfa 0x1bf410281070685 0x358e3e182309ac3) (w 0x185a6b2c2b50421 0x1c2c5564d678c8e 0x35a64d28352955b 0x6c00a801f1069))) (q (q (w 0xf045ed4d6b929e 0x41c08a883497b7 0x41408788349adb 0x81418c833e9adf) (w 0x278e17d89e29ae3 0x143a6b9c70f06bd 0x1c1c3154d75898e 0x18bc38684229aef)) (q (w 0x14dc2204d798c5a 0x1c3c5294d7b88c6 0x35f6021821094a7 0x336a49dc5e71275) (w 0x3fc3c44cdb8c86 0xe040bd4d7f81ee 0xac3c48d7a9b03 0xcc439f83330e7a)))))) (q (q (q (q (q (w 0x17c0a080b29b07 0x9ba059cabf06ba 0xcca01fc03f0066 0x36040e0492d925a) (w 0x36160e585d89b03 0x10046c3c6990c11 0x24ee331893a9b13 0x1eec0998bfd03f1)) (q (w 0x362e3e987cf0f0a 0x1d0a6c6c541103d 0x127c3574d8f8556 0x363c1984d9185ca) (w 0x1542874d8f8726 0x1b2a6c9c13306a6 0x2be440c4d95898e 0x144257cc07d0102))) (q (q (w 0x4545b74d978812 0x764208861a9b33 0x1a142fa4d9b83ba 0x367e3428c089b3b) (w 0x1bfc65e4da1918a 0x1bfc18b8cbc9b47 0x75c6814da59172 0x2d2c4604da783ba)) (q (w 0x52444388bd19ba 0x2df409283b71726 0x4ec40c4da59b4a 0x45440c4da9828a) (w 0x1a145dd4dab820e 0x36be3b888c09b5b 0x36c63b3859b0a19 0x22926d9c5631591)))) (q (q (q (w 0x7641a94db58cbe 0x1a743a34db783b6 0x34cc5ef4db98b06 0x14bc45c4d339a22) (w 0x23145bc88c89b77 0x22f40ec86670cca 0x1c045374dbd8a52 0x21544dd4dbd9b7a)) (q (w 0x233c0ea83d707a2 0x238c16c8c6c9b7f 0x215439387010ebe 0x233c0ea839f079e) (w 0x4c41ab8dbd0df2 0x76c0ec8dbf110e 0x22f21abcda5115a 0xd5e1ab8c6d8a52))) (q (q (w 0xd5c6dec65911a9 0x370617483ce9b7f 0x36fc6d28d331159 0x17d434189d89a67) (w 0x36fc37c81dd03ae 0xf3c6b889e29b87 0x34cc4528dc3118a 0x233c0ea8d11073e)) (q (w 0x34ce6d288ad0df2 0x35c469389e3140d 0x36fc4ec86831812 0x2354699836d114a) (w 0x22b446781d506ae 0x14821abc6f91b4a 0xd5a313c6eb0c4e 0x11c420243578eda))))) (q (q (q (q (w 0x1d9c3708520940f 0x7740ed8d949a67 0x7740eb8d9c9b2b 0x36fe1ab88d90c6e) (w 0x370e3308d9b1191 0x22f46df8dc5918a 0x29ba6dfc6370a52 0x36fc6e3c7010ede)) (q (w 0x37262b089ac9b7f 0x2f026e5c7070ec1 0x23126e6c3f30ca6 0x22e42b08dcd1a3e) (w 0x236429388c10a4a 0x36ac6df88d506ae 0x2b6461b4dcf8842 0xdb40ed81d906a6))) (q (q (w 0x36fc46a8da5115a 0x373c4528db51ba3 0x36fc46a84211b56 0x236456a88b89b6b) (w 0x373e2cd852506ae 0x22e46d38b6d1189 0x51c09e85251032 0x1c346da8dcf0a42)) (q (w 0x2be25b6c5271182 0x19645b64db59b56 0x22925b6cdbf11aa 0x3c41a18dd1040a) (w 0x15bc6e688c51602 0x36fc46a89af10d2 0x22e432c835711b2 0x1b4c37484c509a2)))) (q (q (q (w 0x2db66df88d516da 0x367a6decdbf1b79 0xd5c46c88c50c9a 0x21a26e7cdbf11aa) (w 0x46408888b915d6 0x36f46e88dd381e2 0x2db445e835711b2 0xd5c6e988d89b7b)) (q (w 0x2be42388a3c9ba7 0x8146e986030c0e 0x179c6de88a50cc6 0x22f41ab8dcf0dfa) (w 0x1bf46b84a3d96da 0x8d46d58d1e95f3 0x1bf403e8db496db 0x35c45b6826e9ae3))) (q (q (w 0x75457c89e3040a 0x10a42e94b6d919e 0x186c460859b1b57 0x22f4293852109de) (w 0x22e44348aeb0ade 0x46408886dd0dd2 0xcfc032806901e2 0x9bc5b682491a3e)) (q (w 0x36940ee81d91ae2 0x2be44f182050dfa 0xd5c46c88cf03aa 0x23246df88d50c82) (w 0x19246e84b6d947a 0x36fc46a8a3d1192 0x15bc21584ee9ae3 0x46408888b910d2))))))))) (q (q (q (q (q (q (q (q (w 0x30dc30d8d7101e2 0xd5c46c81dd03b2 0x19246d288ad06da 0x28f44648b6d114a) (w 0x23625b6cdbf11aa 0x231431d83571b3e 0x235451e88c916da 0xe5443443579b7e)) (q (w 0x76c0788113066e 0xcde1ab88a903ae 0x28f631684970845 0x20625b6c1451a6d) (w 0x57c1b18081063e 0x30de387823b16da 0x50444385a30a21 0x10242138c37024a))) (q (q (w 0x3672213cb6d0a02 0x232449d88c50ca6 0x50444385a3133e 0x2db60ee81d7024a) (w 0x2db269bc6471b35 0x109e29688c1084e 0x2db609883a91a21 0x1b4452865f04b5)) (q (w 0x75c0ec815f186e 0x35c61748c14986f 0x22926cec65f17be 0x232461b8d9d084e) (w 0x198c6d044279a6e 0x1bc431b8abc9b3b 0x1bc632c88d50e02 0x9fc2138b6d1159)))) (q (q (q (w 0x109c4564b6d8506 0x1e543f48b6d06a6 0x2c00281d90206 0xcc41ca833501e2) (w 0xd5c45481db03ae 0x1645c852f11aa 0xa6c04081ff04ed 0x8e411989e31032)) (q (w 0x27f41ae831f063a 0x109e1db88cf03aa 0x20413b82071b41 0x1123f4c4271b52) (w 0x100c103860519ce 0x2043f482ff1b42 0x22b419b84271b52 0x141b7836b114a))) (q (q (w 0x1bc439883571152 0xcde45c852f11aa 0x22946ce8d371191 0xd5c454800506de) (w 0x22e429788d50de2 0x102456e4005866e 0x1bc61a988ac866f 0x1c6c37789991189)) (q (w 0x1c0400281d70ede 0x18dc4cc8dc48fd3 0x1fa600281d70fd2 0x166c2d08daf0ec1) (w 0xfb43ed840b0a16 0x232427487070fde 0x1c7c6cd87370752 0x19646ca83310e3a))))) (q (q (q (q (w 0x34441a9839f0262 0x7643f488d506d6 0xa0c13f81d703b6 0xd5c45488cd1162) (w 0xd7a3f4c005098e 0x278c11d8819863a 0x196c32088a51192 0x212a458c8cf03aa)) (q (w 0x1af445284b7060a 0xba446088b117be 0xedc1e6870b15e2 0x76c1988d950e6a) (w 0x22b41ab88a903ae 0x221a425c0050fd2 0x221e092814119ba 0xd740af8267084d))) (q (q (w 0x158427580f1110e 0x131c1db8af11182 0x22a41b788a5000a 0x212c3f488ad06ae) (w 0x1465d88d4800b 0x278a002c7e9115a 0x233c0ea83d714c6 0x1fa63298da684cf)) (q (w 0x161c27580fd10d1 0x212e1ab88a90aa2 0x2314434c6f50e91 0x1446c871d0fd2) (w 0x7740ed86cb0eea 0x1446c84c71096 0x229413388ac83bb 0xd5c454836f06d6)))) (q (q (q (w 0x11e415c869c8fd3 0x221e28085329097 0x157c60248b189be 0x23540ee88b0919b) (w 0x231431b8dc303bb 0x1c6a531c6371b4e 0x1bb45318add8e02 0x1dcc00288d903ba)) (q (w 0x77600288d903ba 0x1b8427f4a639b76 0x2d8e5b18d1096db 0x2f7e002876d11b1) (w 0x282c4564c0596c6 0x30225efcbdf180a 0x2352462c8c50c9a 0x278a602ca631a6e))) (q (q (w 0x108c58a8933063a 0x8ec331862d092e 0x754387893b0bce 0x301446441d5919e) (w 0xdbc452850103aa 0x23545ef836b115a 0x7561ab88a914c6 0x232638583b719a9)) (q (w 0x75446286831855 0x23640ee88b90dee 0x1653188d5000a 0xba41eb41d598da) (w 0x52437841dd84b2 0x22f40ed81d9024a 0x10c20246f1800a 0x7543f488d4918b)))))) (q (q (q (q (q (w 0x99c5b188ac8fd3 0x76432d81dc84cf 0x7660ea88d503ae 0x1fa40ec82671149) (w 0x98c06641d98eda 0x30dc0af835d05a6 0xcd407883b7182a 0x75c1ab88a903b6)) (q (w 0xea2066c1d511aa 0x34440d481371422 0x2406688ad1b6e 0x14141827f0016) (w 0x23042b08a690de2 0x149c45c81d911b2 0x2600288bd0a4a 0xedc1ae82650799))) (q (q (w 0x5241b788a5084e 0x1445e836b115a 0x22a40ea88d50012 0xedc4fe400586ae) (w 0x2e2cd8ad08013 0x2012066c3e11019 0xf8440441d587c2 0x7661f085e483af)) (q (w 0x34fa0edc3e11015 0x1bb464241dd88f2 0x9fe3b68d2684cf 0x31a2141c1191ad9) (w 0x18ec5bb43578dfe 0x179631d8b10884f 0x3422378c63b18a5 0x1be46a147e98e02)))) (q (q (q (w 0x20263398d7a900b 0x327a405c56b1951 0x1db4504480d8e4e 0x22a637b8bfa914b) (w 0x2f9a415c6731055 0x231c64c48ad8e12 0x22f637c8bca9173 0x3032460c6ff18bd)) (q (w 0xa7c62c48cf8c9a 0x189e386862691ab 0x130626184430981 0x130e31786d90c65) (w 0x2f52317c31b1ac1 0x1da440646338c7e 0x23662b58c3a901b 0x275a504c56b18dd))) (q (q (w 0x1ca42744a1183de 0x128c0388a371afe 0x3fc21884350952 0x157c2204729800a) (w 0x2fa44924a638aa6 0x67a588c65314da 0x2dde3a58b639096 0xdcc06b8c3f1471)) (q (w 0x96419a83310582 0x88c1858a4d06a6 0xa841984a39800a 0x88c1858a3904b2) (w 0x28e401283349473 0x19d451cc92f0616 0x88c31f825b0c66 0x7dc19a4bcb8bc6))))) (q (q (q (q (w 0x2f7e2638a6c97ab 0x298a5f3c7050e35 0x1453684ed1afe 0x2fee3858c2e97d3) (w 0x30161b98375069d 0xb141608a890c31 0x302620886169513 0x13145d84c2f8bc6)) (q (w 0x372a5d8c50b0862 0x319261bc7270eda 0x1db43a54c3b92e6 0x316636284ea98a7) (w 0x228a62fc04b0459 0x319648689211726 0x1f64634c8170b55 0xfbc34385f298db))) (q (q (w 0x135c2904c6f8d8a 0xc4c1a94c858e12 0xb2c3534c998256 0x1de43ca8100993f) (w 0x120421b4ca9800a 0x7ea673c40b14ce 0x7342ed4d09853e 0x349e2b48cec9a23)) (q (w 0x182469bc1dd0089 0x4644c84d3f8806 0x350e2d18ad09323 0x350a6b0c5690e85) (w 0x1d443754d6d8392 0x72c44847518ea6 0xf344268a691376 0x9d446080830aa2)))) (q (q (q (w 0xc6c3748c8f1266 0xcf40fe86ff0682 0x1d4e17d82950232 0x2cca6bdc6ab0ecd) (w 0x57c1e6815705c6 0x9b40abc6691852 0xa5417d8a310ea6 0x347c29785251322)) (q (w 0x1b9c36e8a13191e 0x7f437f83410636 0x227a3a9c119067a 0x174c2d1815f027e) (w 0x1f425884ff0aa2 0x11244ae87f3080e 0x347c4c887530536 0xc6418d86e9191e))) (q (q (w 0x46419e81fd0682 0x2ea2203c5250dfe 0x55c49947538d0a 0x278c14d807d046a) (w 0xc6c18c81fd1086 0x284c19e86dd0dce 0x46437f8d1f0682 0x149446189691322)) (q (w 0x2c9a0abc52f080e 0x210a203c685148e 0x219a499c13f0272 0x211a4c8c849039a) (w 0x26464c881c90396 0x1c1c31a867d160d 0x5400f884c948f 0x32a2583c8610036))))))) (q (q (q (q (q (q (w 0x28da599c12b0266 0x1a2c27584ef07ea 0x174a6cac0050e72 0x1aea29cc5390a7e) (w 0x2c3229fc2bf0596 0x139c4924b0d877a 0x19543428bbb11f6 0x20aa6cdc1ef06de)) (q (w 0x20ae35a86bb054a 0xd441a78051026d 0x367e32984309b3b 0x13fa3b5c76b17f5) (w 0x175a5fdc6d10dca 0x8926d0c5d908b6 0x143bc4225800a 0x36002800c8ef3))) (q (q (w 0x28da3bec0050ef9 0x143c44a37800a 0x1dfe002877e8f13 0x1f4a3c2c0050f09) (w 0x143ea47d3800a 0x1f3e00287ce8fab 0x1f2a3c1c0050f05 0x1414347cb800a)) (q (w 0x2e860028ba0850f 0x27c2609c0051825 0x1460c49f1800a 0x24b6002892c9833) (w 0x35fa6c1c0051b05 0x146c54d7f800a 0x362e25189f0800b 0x3696297852512bd)))) (q (q (q (w 0x369e4f883ef0be5 0x36a6082810f127d 0x1e146d7c7c7045d 0x36de3c287d29b6b) (w 0x6da6ddc4150c35 0x36945714dbd8142 0x198c3164ae38e26 0x239a6dfc5e70476)) (q (w 0x9ba6e1c95703de 0x12cc4324dc58106 0x373e6bf84409b97 0x37460fc87850f7d) (w 0x8b63e787c30459 0x340a6e9c4b10d75 0x6c4214dd58bc6 0x375e4b4801f002a))) (q (q (w 0x11fc6ecc7890881 0x128c20584309bb7 0xd4c36386189bbb 0x37860f783349bbf) (w 0xd8253ec1e114f9 0x378e37486db0292 0x15ce3e8880f0ae5 0xcc4199802b1ba1)) (q (w 0x2f3404680ca9bcb 0x102c2854de780fe 0x104c6bf81d69bd3 0x1df44ee4deb8822) (w 0x8f4210863093bb 0x35c6544ded8e1a 0x13ac2518a369bdf 0x37c61f683f50bb6))))) (q (q (q (q (w 0x37ce2d0859d100d 0xd7457e823314b1 0x15bc07e8ab294b3 0x37de1df87669beb) (w 0x37e600a87091919 0x3d46fdc3ed1bb1 0x131c57584e901f6 0x35626fec4130816)) (q (w 0x8645944d598e1e 0x148c4cc894e9653 0x3c12286350846 0x19f414781e7042a) (w 0x30ec381867f052a 0x148e227844908a6 0x253c1f98a2312b9 0xef429485c70a56))) (q (q (w 0x148c19e80f1191a 0x19944c38c3b10e6 0x1bcc537874719fa 0x113c2248681051e) (w 0x1c0c1e5867b08a6 0x1d1c57089868a47 0x30ec332871711e2 0x19f43408715196a)) (q (w 0x19ec229844f0892 0x14bc4a7452b8cfe 0x148c48483cb0a56 0x220407e84ee8a47) (w 0x91431a452b8b0e 0x1a0437a87468e2b 0x231430147178cf6 0x19fc33d84490c02)))) (q (q (q (w 0x166c3838c8c90e7 0x18b2462c5610ba6 0x30ec3378a570432 0x261c3a387170d9a) (w 0x1a0417484b1118a 0x114c22784490cfa 0xdbc1e5867f0cf6 0x375c291898311e2)) (q (w 0x26662298449089e 0x121c3438a3717d1 0x374c35e806f00e6 0x24dc33884391522) (w 0x261a039c3f30966 0x1cc4b98717118a 0x26641828b070966 0x113c6eb83cb05d2))) (q (q (w 0x260c32c84530892 0x1d2c4c340738a46 0x231633d85510ac2 0x26664d483bd113d) (w 0xe7c1db891d06d6 0x29be2cd8ad29447 0x86448e836b1499 0x21cc366862d1b7e)) (q (w 0x1af434289730cc6 0xe7c33f867d09be 0x130c1f58cae97d3 0xd3c37d82190c02) (w 0xc2c5d4868512e6 0x19fc33d867d06d6 0x1c3c5d54caf896a 0x19fc33e8caf123a)))))) (q (q (q (q (q (w 0x198c3a98c3a9757 0xba45f4894f1756 0x148c4c18659073e 0x113c1828b07096a) (w 0x14aa5d5c44908a6 0x253c61d807307e6 0x1d1c37b87170aa2 0x2eac4c380738e96)) (q (w 0x114c22784490d02 0x1ca295c3cb0cf6 0x114c22784490d02 0x2572039c3cb0cf6) (w 0x32342cd851514ce 0x19fc33e86350812 0xc2c56083508e2f 0x247420280370082))) (q (q (w 0x1c5c366870f0c12 0x97c12e81e70432 0xe7c33f867b0892 0x1c5e4c184df06de) (w 0x93c0af80f113ad 0xc2c1a88a4d024a 0x24725d5c06d06de 0x1c5c5d58be9876e)) (q (w 0xe7c1748d9b12e6 0x14ac47883cb0cb2 0x1cc4c385231306 0x1494511895c80e7) (w 0x1c5e0f7825e8a57 0x260c039852b129d 0x13d437540738a46 0x1a0418b8a130e1e)))) (q (q (q (w 0xd42511c6ff0cfe 0x79c184825f15b2 0x55c19e834111e2 0x14b437f82e90232) (w 0x2424511891d073e 0x148c4c1865900e6 0xdb40ab88f095b3 0x288c48e852d15b2)) (q (w 0x1cc48485231306 0x19f41358d209447 0x1a43154ad98cfe 0x19fc33e8caf8c5a) (w 0x90c58a86349a43 0x1cf26cdc67f0cfa 0x7ac58085f10732 0x1f8461d898709da))) (q (q (w 0x1dfc37e86f901e2 0x79c013833f067a 0x1b0c36483110626 0x2d541a7825904ba) (w 0xba410c826511e2 0x24dc229844f0892 0x17c648e86371212 0x1be44408aeb130d)) (q (w 0x57c37580f10222 0x174033895d09ba 0x366c2f886350842 0x1a0400b80471a42) (w 0xe7c33f84530cfa 0x10c226ec94f1212 0x15442b089691aa2 0x30ec4c383f31b9a))))) (q (q (q (q (w 0x144c37586fd0df2 0x112434084230a2a 0x18dc33f8453089e 0x39c3f945f18812) (w 0x1a045da83410dd6 0x1d4c58340e78cfe 0x113c22482e9060a 0x17c431a475388a6)) (q (w 0x17c633f867d0c5a 0x366e57581111101 0xd242f887530489 0x1be44c3894f052a) (w 0x137407386fd1876 0x1cc48483cb1446 0x260c227844908a6 0x366a073cbe90a46))) (q (q (w 0x25744c384dd81e2 0x1b3438687470682 0xf2c33d868101ce 0x288c4a780731212) (w 0x23c45aa834e81cf 0x108431a8219047a 0x17c648e867f0cfa 0x227c2f88ce112b9)) (q (w 0xe7c64683bd0b36 0xc24511894f0a46 0x1cc4848317123a 0x148e07386dd0796) (w 0x57c56c851b0e29 0xa5433e8115067a 0xc5c36e8b470cfe 0x39c18d85230fe6)))) (q (q (q (w 0x18d228dc0731212 0x2b6412285f18846 0x1fcc28d8115067a 0x1b7418d83170a46) (w 0x19f4039890901ce 0x1ce33f844f052a 0x253a073c36d04b1 0x88c5bc451b96d6)) (q (w 0x1bfc509891d0a47 0x83c61d820311e2 0xcf4227844908a6 0x1b745da4715822a) (w 0x1c5428d47538d9a 0x31d428b875c8a37 0x57c09287530a36 0x19f43408b47022a))) (q (q (w 0x146e229844f0892 0x1bf430482050b31 0x19fc33d8dcd12e6 0x1cc4c183cb118a) (w 0x1a0437c87468b33 0x10142cc47158cf6 0x1494293894f1bae 0x114c22784490a52)) (q (w 0xf2c039897b0a36 0x15bc5a6894e8b33 0x22040788119129e 0x288e36e89af0682) (w 0x137608c84dd129d 0xef42cd8ce1113d 0x1374509891d191a 0x261c2cc895d1446)))))))) (q (q (q (q (q (q (q (w 0xd3a5a6c3cb0e2a 0x23c45aa8be98446 0x2d344a7852d02ae 0xd045098309123a) (w 0x16644ae839f09ba 0x1cc4bd8715130e 0xef42e34b4d8796 0x3236229844f191a)) (q (w 0x261c5118b4d0a62 0x288e2cc83cb0e2a 0x8545b582691581 0x1bf44a784dd067a) (w 0x16644ae8a230dfe 0x1cc4bd851b051e 0x13761e58715130e 0x269a28dc30b17d1))) (q (q (w 0x5143f9459986d6 0x1c0464649a78276 0x2472511c5310a52 0xef41db889f1366) (w 0x2d36295894f0822 0x174c2cd87090eb9 0x2314258867d0d02 0x2d3463a85271bae)) (q (w 0x113c224852b129e 0x1cc4bd83cb08a6 0x288a039c4dd1212 0x1cc4c144dd8796) (w 0x29bc3b3407389ba 0x1dc426ecdd70ac2 0x113c224867d0d02 0x1bd44a7898708a6)))) (q (q (q (w 0x25cc03986cd0df6 0x1834389866c8a57 0x1d7438c89828ebb 0x19ec12c81e70c06) (w 0x1d7647886450cfe 0x269a462c7190cd9 0x19ec46286030086 0x24741ae860d0cfe)) (q (w 0x10e10c88f10446 0x19ec02188c50c01 0x14ac3ae860d0cfe 0x10e4b9807305d2) (w 0x83c18b89a713f9 0xdbc48486fd14f6 0x10c3b7898316aa 0x10e4b988f100e6))) (q (q (w 0x10e021807307a1 0x31d2295c68d13e1 0x1c043af475d8a52 0xcfc48448c58ede) (w 0xba407381e703de 0x1b74385891d0446 0x23c431f875f0d9a 0x19f403988c51306)) (q (w 0x3302073c0430d02 0x1db44c386850c7e 0x112422787711bae 0x23c402180e708a6) (w 0x88c12e404385d2 0x329c1b040e786da 0x5241ae4b4d86be 0x113c229875c96d7))))) (q (q (q (q (w 0x1b343a3475d8892 0x1cc33d876d19aa 0x2d925f4c6810cfa 0xba45f489870d0a) (w 0x114c2278305160e 0x260c32080430892 0x1a0433e8073118a 0x3236098899e96cb)) (q (w 0x329e4c3876d0e29 0xc44484836b1bc9 0x1ce44a789f102ae 0x4ac09985610aaa) (w 0x24dc338899f0ba6 0x11242278dd70496 0xe345744ce188a6 0x57c4d780f11212))) (q (q (w 0x2d400b807d02f6 0xa6414a81c3038e 0xcc26cdc453089e 0x7e4484836b071a) (w 0x4fc3f980230ea6 0x1b741888d9b0272 0x227c4f887bb0d9a 0x168c2ce8df30ece)) (q (w 0x1a943518ce10b36 0x1af44e6868b0d1a 0x260c12589370ce2 0x12dc340867d118a) (w 0x2c1c1e887711bae 0x1d4e2248453089e 0x166c2e18cf1113d 0x19f434087090ece)))) (q (q (q (w 0x366e089815e99c3 0xd844db894f04c6 0x5044e1856113a2 0x1d9c2cd85c70ba6) (w 0x1d4c48e870b0166 0x1a0433e8ce112ba 0xf443b88dd7096e 0x1124229844f160e)) (q (w 0x1904021830505d2 0x19f403988c51306 0x261a021cb650d02 0x10c2021c04317d2) (w 0x10420242638822 0x112437e833d0c12 0x2b623a9c67f0cf6 0x19ec30286010d9a))) (q (q (w 0x1a146604ad98cfe 0x1dcc3bb89871bae 0x114c227844905d2 0x261a3bbc07307a2) (w 0x1b3430147158e2a 0x7bc316897316cb 0x97412f821903ce 0x2fa633f867b0cfa)) (q (w 0x33863018d7d0c01 0x35f633f867b051e 0x32d46dfc6591305 0x19f433f804312f6) (w 0x18ac1308b649bff 0x12d421884090986 0x19ec33e8ad907d6 0x2c1c021897b0cfe)))))) (q (q (q (q (q (w 0x1124229844f060a 0x2d96292894e95b3 0x18ac20484231522 0x10c4bd823d0e0e) (w 0x2c1c25a867d0cfe 0x37fc56c8c3b060a 0x3806227844908a6 0x174007821704e5)) (q (w 0xa3c70084c31af2 0x25ec33f844f0cfa 0xc946ff8ad90086 0x5246ba895c95b3) (w 0x10241228361024a 0x1bec3158d21129e 0x25cc30186cd0daa 0x86412c8a5703ce))) (q (q (w 0x23c41b7867b052a 0x19f433f8cb51306 0x57c0338d7894af 0x19fc261806d089e) (w 0x30ec50880f10cfa 0x1b343878d7d123a 0xdbc5f48a570c5a 0x260c6ff8ad911e2)) (q (w 0x112433e82e9196a 0x1cc33f8453089e 0x130e192804312f6 0x29fa52bc4cf0d95) (w 0x1ddc61d4ad98812 0x114c22784490cc2 0x1dde31b804312f6 0x2ba25f4c5eb0cdd)))) (q (q (q (w 0x1b439c815f01e2 0x12c453f86bd0ba6 0x10244c38dd7159a 0x291c66a87710b36) (w 0x260c383875f0ece 0x1a0414782e90eee 0x112414c88d30cfa 0x1cc33f8453089e)) (q (w 0x130c31b804312f6 0x166c3b34d2191e2 0x10244ae8d758a22 0xd7431a81250292) (w 0x1a04690891d0e1e 0x25ec039867f0cfa 0x100c3f94d218086 0x253c37d8ab50c12))) (q (q (w 0x9644b981e709ba 0x1dc44c3836f17d2 0x23143af8cd51306 0x113c224867d0d02) (w 0x18dc33f867b08a6 0x43c0af4be991e2 0xba410c8be89af3 0x25ec69086230486)) (q (w 0x2fa603984c30086 0x13744408113129d 0xccc3b88987072a 0x57c078875f19aa) (w 0x113c224867d0d02 0x260c1b7830b08a6 0x2474122806500b6 0x3484311877717d2))))) (q (q (q (q (w 0x25ec039829511e2 0x143226ec4c30086 0x1c1c66a46238256 0x1af4342898717d3) (w 0x18dc1828b07096a 0x13743318c3b05d2 0x113c22484530986 0x19f4039804312f6)) (q (w 0x269c6cc866e8987 0x8ec3bb870f06ca 0x130c48483171ae6 0x1376021897b00e6) (w 0x137431584091ae9 0xd94092814912ba 0x19fc33e86810e1e 0x2424021897b00e6))) (q (q (w 0x1dc42e344dd8986 0x684383875f0ece 0x114c227867d0d02 0x41c08a87f2934f) (w 0x19c03181c6960f 0x35d61ad80a69a43 0x57c088810702f5 0x70c0e380b5018e)) (q (w 0x114c2278299052a 0x108c0a1851500e6 0x130c4844d7d889e 0x1cc4d34d7d9afa) (w 0x35f444f804312f6 0x57a6bec527134f 0x83c1f2813d020e 0xfcc4b986fd0c12)))) (q (q (q (w 0x10dc218806d07d6 0x234c6be89690962 0x2424204867f0cf6 0x1d744c186590986) (w 0x269c5b289a70a02 0x166c690889e8ebb 0x137448e8a671366 0x10844ae840900e6)) (q (w 0x1ce021897b0eba 0x1742618d351211 0x1cc4a7875d00ce 0x1d76032824480e7) (w 0x914032805b02bd 0x19f431a862b04ca 0x10c4bd867f052a 0x242408c84dd00e6))) (q (q (w 0x1bfc08c8ce30986 0x261a4d3c4c31212 0x13ac57585510e9a 0x2204263834101e2) (w 0x1b7438689af12ba 0x338e33d86810d9a 0x1dd437c85930e99 0x112434089870e2a)) (q (w 0x25ca38ac67b08a6 0x13bc3a98d3587e6 0x9640f387150ade 0x18dc26e877716aa) (w 0x18ac13288f105d2 0x253c67186350432 0x19f4021897b134e 0x220407880730cfe))))))) (q (q (q (q (q (q (w 0x57c26189090222 0x994122806500b6 0x242467186350c56 0xa5433e84c309ba) (w 0x1cc021897b0cfe 0xd7a021c9a7129e 0x14241aa4073862e 0xab42fa4245884e)) (q (w 0x50c0af4265854e 0x67401c819a8987 0x6762088b188073 0x137620c81331681) (w 0x1f3a3bbc1050fe5 0x1b7419f49a78f76 0x1f5441c4b198d9a 0x35f635289f099c7))) (q (q (w 0x1a146ccc1ef1a19 0x10c51183d49bff 0x1b146044a238ede 0x18c2124e019316) (w 0x380e2aa85d280c7 0xcc2702c5611b99 0x156463c4e07861a 0x52c55b4e0987e6)) (q (w 0x17da0a5c4d5063e 0x220255bc1f107f6 0x8843bf4e0b8ac6 0x1bd43a64e0d8f9e) (w 0x1c7c29b873a8e9b 0x1c841c6873c9c1f 0x1ad2709c9f11c23 0x1ad270ac6bb054a)))) (q (q (q (w 0x59c1bf4e1788c6 0x3866186837e82cf 0x5a270dc3ef0861 0x1f2c3e0416986f2) (w 0x1cec22d86b486f3 0x1dc43b14e1d8d16 0xde61bc822e9c3f 0x19f4340870b1835)) (q (w 0x388625a853e9837 0x264a711c0430799 0x10c50a4e258b36 0xe7c4cc496992d2) (w 0x2666511898306d6 0x24a250aca231b7d 0x10c60a4dbf87e6 0xd346cb8a469c4f))) (q (q (w 0xa64469828f0432 0x15440cd48d38cfe 0x12be2b284ae9b2f 0xf32714c2cf0d75) (w 0x38b60218e2b877a 0xd4411188d312f5 0x168c0988d69134a 0x38b444f48d392d2)) (q (w 0x389c48e8b5511a6 0x55c44348d39446 0x38b651189690b92 0x23c266ec13119b9) (w 0x234e48488d31c5a 0x18d2716c1330efd 0x30646c14ad995b2 0x26641e64d83959e))))) (q (q (q (q (w 0x234c713891d0086 0x266611584dc91a7 0x38be16382cf0c31 0x38c66ce800d0f41) (w 0x57c29280370809 0x147c31a4e338892 0x88c384876712f6 0x1a04092875d06a6)) (q (w 0x23c433f82950cfa 0x1c3456c451f923a 0x19f410c822312f6 0x234c4ae89690cfe) (w 0x2b662b0873e8ebb 0x9bc2b18a8513b5 0x3c4088815d1102 0x25a40218299052a))) (q (q (w 0x18bc69a843893b7 0x1f443087f30966 0x25a403680810106 0x2e0c0e688609c6b) (w 0x276c440809d1542 0x57c08a8111160e 0x10c224828f1c6a 0x25a42e48157129e)) (q (w 0x38e60f3826e9c6f 0x154407f83f509dd 0x5bc3ce819b0efa 0x35449b889f026e) (w 0xef4564889e9c77 0x4444a788810ac6 0x2b2671189690232 0x1d7437e8a131239)))) (q (q (q (w 0x1b401a825b042a 0x79c478828f02be 0x2df45aa8ac9067a 0x2b2671b8a2311e2) (w 0x14944a78e05194d 0x1fcc19e820f12e6 0x2b240a3813d160e 0x25744b48a231306)) (q (w 0x1db44c3494f91a6 0xe543a689869593 0x112434088810b26 0x25a42e4867b08a6) (w 0x329e15686bc8e9b 0x10c1cf8ac907a5 0x174a564c96915aa 0x102439484e7085e))) (q (q (w 0x93c386863513ae 0x146c10c875d12f6 0x19c433e8ac9149a 0x234c4ae89370cfe) (w 0x25a4713891d06de 0x253c4848a231306 0x178c51c825a8e53 0x1ca45b2497b83de)) (q (w 0x1ca6469895d11e2 0x4941a8839f0a3d 0x174a28fc149123a 0x12cc0828a399c16) (w 0x20c03e88610fe6 0xfc4eb81e704de 0x288c4c1804301e2 0x38ec51c403f92d2)))))) (q (q (q (q (q (w 0x21843f98cf10966 0x57c040808300fa 0xd4410c8051007e 0x10c1e6839f149a) (w 0x288c4c1836b12d2 0x234c713891d0616 0x2d94394894f1212 0xd4201fc8d312ba)) (q (w 0xdac0928043179e 0x24741858a231306 0x234c4ae803f0292 0x2f0201fc94f1212) (w 0x1c24375472987e6 0x19fc34084d90636 0x274a4a7c8d312ba 0x1d7412d49d387e6))) (q (q (w 0x2b2637485209473 0x14823bbc10f0eed 0x1b7437487f300ba 0x85437e8341129e) (w 0x4440af833d168e 0x166c469895d051e 0x1a04613494f807e 0x166c469895d0cfa)) (q (w 0x27cc3f9467d807e 0x7244f04681960e 0x37c44f0c3510efa 0x13bc36484cb07ea) (w 0x234c49b867109d6 0x28e24f9c9690ac6 0x27cc078815f00da 0x79c1078681008e)))) (q (q (q (w 0x38144b986fd0ea6 0x388c1cf84df0e2a 0x22045be891d16aa 0x253c511898312d2) (w 0x166c60d468191e2 0x29345d5875c8e2b 0x288c4c1836f073e 0x1a0448488f11c46)) (q (w 0x2d9401f8715123a 0x57a340c8d312ba 0x1a0408887539c6a 0xe7c10c8a4c8ebb) (w 0x275c0f383cd04de 0x1f438a891d06d6 0x260c02180f10eee 0x18224a7c03f1446))) (q (q (w 0x25cc366887304da 0x10e420483f30a42 0x1fcc25984d9086e 0x204041807d10c2) (w 0x253c719815f00da 0x19fc33d875d1212 0xfc2cd88d312ba 0x9b6340896909be)) (q (w 0x1845c181c11321 0x24dc33889db1be2 0x1a0401f859b0086 0x22042b180f109de) (w 0x274583804712d2 0x5ec1478449022a 0x9b42298299020e 0xfa04ec6810ea6))))) (q (q (q (w 0x1d3469a41c18e2a 0xdac185833309de 0x158c26f8a231306 0x27448480fd12d2) (w 0x247204ec26d1102 0x25745b2809d0382 0x1a2c403409d91a6 0x88439d83130efe)) (q (w 0x2d541aa89a30a3e 0x49449b867111e2 0xe7c01185a50b3e 0x1db44c385610cfa) (w 0x37e45118149123a 0x166c4b48143113e 0x51c09e87f3007e 0x113c469895d013a))) (q (q (w 0x66a0e0c4530892 0x51c14c8cb70eee 0x257404e814308a6 0x344430426d91a6) (w 0x7242ed84a1096e 0x704040826d1102 0x10c26f85610b22 0x261c14a80b70b92)) (q (w 0x1fcc2cd8df90eda 0x11242278147027a 0x25a401f889f08a6 0x234c4ae809d0286) (w 0xfe469895d16ca 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,12282380438),(5,14966071328),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(28,120956816408709),(31,1925224),(49,126457663250575),(57,1107989974220185766),(83,11274756136),(89,927845989125062799),(100,9003074085041173471396),(102,222108194734179),(110,10404368998033204142103),(115,36573843430010865532084232),(117,100067639189659),(134,959366236432547868),(141,99517144998021),(144,42041825443638678169279933591151755396),(165,959367336615452819),(171,123159597981865),(179,46857761528237877659098425386554589202),(180,10404369016175280226331),(182,1270082716897075218),(186,9224371956933029240979),(192,302085782737004513073710735381),(202,1040432131183132807),(204,67405731727066671241920652),(206,468430992404308006),(234,218259904036963),(235,224307217989731),(236,213861857525859),(237,216060880781411),(238,16913375373),(252,10773348923201055662084),(253,10773348927599370608644),(264,810742502202318980),(265,1026919682631073957),(266,1026915284316102788),(267,1026919682631049348),(274,2150190453584585897409895756611588),(278,262460819745340580137078677510),(279,10847144907794660253702),(280,10847144912193109417990),(290,2454426608218827128124894301577254),(291,1035923583082487942),(292,1035927981531652230),(305,468430991934488644),(306,468429893160902701),(307,16980582636),(319,16980418733),(321,99515802632276),(323,1806001728584532012),(358,252231819058339855),(394,14905230450026009223186),(401,990878239617589381),(411,109411541114962),(414,12148048020),(419,1153060604975792276),(427,8117535783463230546077),(429,15099961385),(430,104465886920854),(434,1107989974220185750),(444,262474118076930293647676858374),(449,1153056756819443887),(450,1053947328648847525),(451,9076897086833086128283),(467,174826577117214),(469,12818235422),(479,1053947328447479970),(481,999899734335545494),(492,80273342496835),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(510,11953940565911115702276),(514,116561924366468),(515,563007134804443172),(525,12027736550504854511622),(529,117661570228358),(530,126457663250566),(531,544992186539229222),(544,15053020595190753755202),(546,923326993851793540),(549,932334193106534532),(552,986377388634980484),(554,119860593524899),(599,563003284902903825),(604,563007134804508732),(608,15034097808),(609,118208171507848),(621,1044934630963486856),(622,3837386685925653004295),(626,4501446953482488004629),(653,3800308533151081603113),(657,463926292795285545),(661,2535571103424878000936832075251758),(668,53332421533776),(671,57179973738535),(697,2150173130585465956269840052797468),(714,1135030266232471708),(716,544969643463712790),(726,262472003637517751443241058334),(733,1139531116677685405),(754,544996034964398118),(756,15436906723),(760,609138438938087858917432672390),(766,56631157776469),(767,82473305383045),(770,1062977070777794724),(773,131401304367238),(783,131407277514886),(785,423386199232012307),(787,5071206587893929989214439466221718),(791,125906229469331),(793,495452590638030889),(841,13429788191944442740780),(846,130307430383788),(847,138554371571884),(851,1648378493358686254),(855,131407076245678),(888,544992186538844167),(907,31435797804513967284232200),(914,1819522427433730106),(916,815208713937453141),(933,140754468831452),(935,31435871654542306642804758),(936,9482725463602595774642),(945,140753462083774),(946,8486322015906839584791),(949,1139534415682527391),(956,1751936540138848260),(957,8191210140077953040531),(958,1769950938648330244),(959,1787965337157812228),(960,1121526065091354820),(961,1751958533056086060),(962,1823994134176776196),(963,3318039),(964,1842008532686258180),(965,9076897086833690296498),(969,3350799),(971,3252501),(973,3350805),(975,3252503),(977,139104663568468),(978,3350807),(979,3219739),(981,3350811),(985,3318049),(986,3350817),(988,3219749),(989,3252517),(990,3285285),(993,3252519),(994,3285287),(996,3350823),(997,1769972931565568044),(998,14757656497436332810258),(999,1783483730447679532),(1000,14352044320389790793794),(1001,1819512527466643500),(1002,1842030525603495980),(1004,14499618272979467206722),(1005,14794766178158820032578),(1007,3219773),(1011,3350845),(1012,137455665397950),(1016,3350847),(1019,3219781),(1020,3252549),(1021,3318085),(1023,14462706768234515324934),(1024,3252551),(1025,14942340130748496445506),(1026,1139548159779504309),(1027,14610298737421724516418),(1028,15053034108739421585474),(1029,68726255427661),(1030,139104933019853),(1036,1107989974488637606),(1038,1801508028924248122),(1039,1837536825943212090),(1040,3187055),(1041,80273342496875),(1042,756685010740740136),(1045,2515291169097210980392989583048770),(1047,1026900988382969956),(1050,954843394345042004),(1053,1134987379439861884),(1054,963850593599782998),(1055,819735405523927094),(1056,1035908187637710950),(1057,1008886589873487968),(1058,810728206269186100),(1061,15906668685),(1062,657604719426961424),(1066,1153060604975915181),(1076,1153060609606852828),(1091,136354475966551),(1096,711649014467035166),(1106,9335106443127452672165),(1108,9445872512798752882808),(1110,9445872502903752286414),(1112,136354474942549),(1113,8634116662475879710870),(1115,4563738641),(1116,1153046859603542032),(1118,9445872501804106162344),(1120,8117526774613701460102),(1122,137455665529022),(1124,16980492471),(1126,53332018831392),(1127,563016480653590596),(1130,563007134804353069),(1132,563007134804648013),(1137,139103926263970),(1149,32644834507256671550906388),(1159,9003042556542897651821),(1170,3984965149812410720297),(1172,31435797858561011640344617),(1174,17613609731753707957505723450309787652),(1175,67),(1176,1117012568181407864),(1177,1008893737839919200),(1178,887309742778802308),(1180,1116993323036344440),(1181,1040457421293019305),(1183,1116972980930379896),(1185,574473093641759578005508784260),(1213,2150192940648814773646997491884070),(1221,56631157776466),(1222,436896998114320454),(1223,1035927977974374454),(1224,711654512695975969),(1225,51682885672982),(1226,779213455781740692),(1227,563009333223923780),(1228,468430991934283783),(1229,128655679652002),(1230,108313439240333),(1231,56631157776406),(1232,1071984270166614182),(1233,553976842785579030),(1234,51682885394454),(1235,1319612968828518444),(1236,3210012722792375951391),(1237,1153060608667254997),(1238,50583374045204),(1239,134152566751389),(1240,83021986971678),(1241,391859901523484703),(1242,16577372308),(1243,981885336094474395),(1244,134702322122872),(1245,1053947327709200543),(1246,495453140528439366),(1247,16980541660),(1248,936835043887792261),(1249,87421510402190),(1250,117109263433768),(1251,468429892288561160),(1252,139104597319900),(1253,16980345013),(1254,544996034964226096),(1255,17247993976),(1256,100616455315606),(1257,468429892288667684),(1258,100617260621974),(1259,544965795038658580),(1260,140754468897004),(1262,19949268407121976427069444),(1263,81919253839900),(1264,1081703210230344638482805066916429080836489220),(1265,1053944579265732770),(1266,116561051746388),(1267,1139548161053663325),(1268,756686656652083240),(1269,1121531005711491109),(1270,614092617205154558101236809894),(1271,1116974629257904180),(1272,262470492037476332793191841836),(1274,134154714259603),(1275,99517413531796),(1276,1153060609606779061),(1277,17181311135),(1278,104465887019158),(1279,855784545856962695),(1280,100616656642183),(1281,86321730314376),(1282,123705729663118),(1283,130306356584580),(1284,68725181653069),(1285,2097335),(1286,468429891147554852),(1287,633901773675270397284876402850),(1288,4464566959640202780692),(1289,134152700993684),(1290,1925225),(1291,855784546259771542),(1292,1139547611433173224),(1293,139104933019880),(1294,90718098726997),(1295,127554691555464),(1296,140754468700269),(1298,100617260679318),(1299,3136252770294392332308),(1300,968374537145335958),(1301,139100503318676),(1302,64685205987628932890542096),(1303,1026937271662518356),(1304,1433767),(1305,108308875313222),(1306,1153060609338491102),(1307,262468981064678267941168398340),(1309,623995532908949338447685451972),(1310,609136625549358436973200851078),(1311,1108016365116571827),(1312,623992510520599813130888511621),(1313,270246767659229220),(1314,11990861078954968186946),(1315,69823804902881143901438114),(1316,1116994974048518160),(1317,626471412913719610253556088964),(1318,279253966913970214),(1319,3984965149813551693844),(1320,3984965149814021595204),(1321,75566866777478066511241399),(1322,31435797804513967284232230),(1323,549493036447842323),(1324,70729171034457117501440150),(1325,609136625549358428175966994566),(1326,436895898602479645),(1327,743124728398888980),(1328,454917442998018089),(1329,123314344747336099095494722),(1330,1026920778988101686),(1331,51682885673030),(1332,6510313504),(1333,138000387637410),(1334,55531511914578),(1335,14966071388),(1336,3394583746320766631956),(1337,8191210155471250104470),(1338,1026919676791791668),(1339,1108019661034135718),(1340,4464503913093844607007),(1341,134152700993700),(1342,8634116660276118233255),(1343,53331011903496),(1344,12752068753),(1345,1099004215442186413),(1346,55531511914516),(1347,57181114777668),(1348,31435871591491361701224486),(1349,563009333223923732),(1350,554002134774620228),(1351,68725651431484),(1352,55531042111558),(1353,990912328638914717),(1354,3136252768095167610900),(1355,270246767659229204),(1356,9335097462319832473764),(1357,436895898602676292),(1358,436895898602283028),(1359,76168082578372321199407124),(1360,436900846605959197),(1361,9224480053219691053215),(1362,1153060609338491070),(1363,252231819259592726),(1364,3210048751589394792470),(1365,8560320698775009263749),(1366,1126030763625996447),(1367,990879339733221523),(1368,7674638263315883761806),(1369,4612100382582213353492),(1370,75566940623001156706558099),(1371,3837377684775725506565),(1372,1108016365116547231),(1373,67707446749697457930748040),(1374,136905708437736),(1375,113260906021007),(1376,9933226007),(1377,3136216739298148761629),(1378,4612068855185597153309),(1379,81919790981202),(1380,9076798001593164652694),(1381,68727664844892),(1382,14966907031),(1383,68727664451629),(1384,6510329888),(1385,6510329948),(1386,68725987065941),(1387,10067542025),(1388,563017030140862524),(1389,53332488675359),(1390,140754200461544),(1391,68725987065885),(1392,563005484463202345),(1393,16710811732),(1394,9003056068993060806820),(1395,1121500773102272671),(1396,544968543952085012),(1397,562997787881611284),(1398,562997787881807901),(1399,113260906135695),(1400,1843383),(1401,74960079208566763698167890),(1402,495453140528291910),(1403,4058752127208035762198),(1404,125906632220841),(1405,140753193156753),(1406,8633900483095957880982),(1407,57179302404104),(1408,562996688168656916),(1409,1121523316177813670),(1410,990887036314615953),(1412,468429892288282644),(1413,8634089641427737002132),(1414,1153058960070942879),(1415,9003074083391569952837),(1416,5192923292768438699446070017433641),(1417,1099003665954807976),(1418,1107994922022486151),(1419,12147916837),(1420,16577372324),(1421,4058752127206894788649),(1422,454917444138868777),(1423,463926292661051433),(1424,495453138380521481),(1425,8412525993378942713876),(1426,74357424264358147099336872),(1427,68727664844860),(1428,9076870067985173766183),(1429,9076838540034976899143),(1430,563007134804508708),(1431,1107986125592780823),(1432,12148048029),(1433,215421516141055859897210675204),(1434,57179168186376),(1435,1035926876180766772),(1436,9445786931759301279892),(1437,1153050158340235409),(1438,71938096822548198350643345),(1439,17181810861),(1440,3837386685926659637270),(1441,9224227823600260079773),(1442,12282380454),(1443,12147826821),(1444,12147007509),(1445,1843390),(1446,74357424264358147099312296),(1447,56630687973398),(1448,15235195044),(1449,83020040822866),(1451,12148047893),(1452,9076843046387410083975),(1453,468418346275381265),(1454,8781690634858913120422),(1455,9445859000898815402159),(1456,73752924623199418436657316),(1457,1067478470777610388),(1459,495453140528324646),(1460,954842291477291049),(1461,118210252169382),(1462,9261364524271848161428),(1463,1031423832416747653),(1464,1040435979809628310),(1465,963870386419851397),(1466,1126035161672564847),(1467,9445872501804105965716),(1468,56631627538470),(1469,1099004215307944109),(1470,12282405014),(1471,1134986279256465449),(1472,1556529),(1473,792725353370058887),(1474,1026899886588960809),(1475,83019436843093),(1476,562996688168853533),(1477,136354542321748),(1478,1116992775226073129),(1479,1116992766971650089),(1480,12282380447),(1481,12282405023),(1482,9297978755151536250903),(1483,9261364533069014925476),(1484,633899657686097121724998107295),(1485,55314960938444228576444456),(1486,1135032458745126981),(1487,125355601207437),(1488,14647138180723541983236),(1489,122407650373614628820762655),(1490,824251100920053800),(1491,824257697989820468),(1492,66527701630993),(1494,2097311),(1495,3726512549656854413353),(1496,4949452701289053749914950640992326),(1497,4612140914978859687977),(1498,134152566751365),(1499,77380587561805233492656290),(1500,8412706189046654935188),(1501,4612172464368527310884),(1502,57181114761224),(1503,743151119899574340),(1504,6678189784575616131140),(1505,130307430383781),(1506,130307430523045),(1507,9076766473646993752159),(1508,1153060609338359998),(1509,31133566349611409837727780),(1510,1053944579265675409),(1512,15053020599039849799746),(1513,495453140394049613),(1514,3726494533608875917317),(1515,436899197338517535),(1516,436899193781739549),(1517,1126002723327828125),(1518,7181500464),(1519,55531511930965),(1520,279253966913716243),(1521,136354743525417),(1522,53332421550148),(1523,1153058410180968631),(1524,139104194715838),(1525,9150589481488167305336),(1526,77380587624864426650747000),(1527,86321730297989),(1528,5030587284512900145911517152313464),(1529,16980304031),(1530,1026918033095172228),(1531,3837386691973973729321),(1532,9445872513900345139405),(1533,1022438075987951764),(1534,2066283061725517496327),(1535,139104731513022),(1536,130299510718544),(1537,12282364063),(1538,274752016621166630),(1539,7181500496),(1540,495453140528414807),(1541,66498963696977144620138636),(1542,563007134804754500),(1543,16912310332),(1544,14314948152665208881180),(1545,37782916774036839080493084),(1546,1499312),(1547,17614096554156082120650568836170743836),(1548,3910993503941141299230),(1550,17181311039),(1551,15302434957),(1552,8389484636),(1553,68725651243067),(1554,68725651234845),(1555,1126030763626258622),(1556,1053939081371992223),(1557,16980541676),(1558,3984965149810598518789),(1559,495453140528439383),(1560,58830852235300),(1561,252231818991230998),(1562,2066283061726054572070),(1563,139103724880062),(1564,68725651152941),(1565,1026940575633997924),(1566,4612172464368527310916),(1567,468430992672219143),(1568,468430992873758767),(1569,486445941273698340),(1570,1135029716073283614),(1571,860218318844739622),(1572,486445941273698372),(1573,139100503318692),(1574,468429892825489444),(1575,120958426775659),(1576,134702322122836),(1577,16980476124),(1578,5192923331761572236401782127566916),(1579,4612154448318535409700),(1580,54432000286740),(1581,4612172464368527114300),(1582,468427692862652424),(1583,10846928735012546469897),(1584,549495786166698034),(1585,31434137529985090864611333),(1586,1134975279442591774),(1587,968378385771700374),(1588,14462679751585358790686),(1589,58830852235332),(1590,262472306053458110236139733022),(1591,57181383319629),(1592,2150187984959095415146879673450502),(1593,68725651497020),(1594,981902380337037398),(1595,1108016365452378302),(1596,50583642480708),(1597,117110270763165),(1598,31435871591491361164263432),(1599,9076798001593164415123),(1600,1004420928631373854),(1601,118209782366367),(1602,999919528229519510),(1603,110620697459888932323196974),(1604,563007134804607024),(1605,9224480044422792798398),(1606,463922444504588319),(1607,16376045731),(1608,9076798001593969074199),(1609,9297978721614351212598),(1610,4612154448320481894468),(1611,1153038058476781584),(1612,391843957598109715),(1613,68726725247067),(1614,9445859000901500125390),(1615,1648378493358686247),(1616,990904628500660369),(1617,110620808023233943598080039),(1618,563007134804754509),(1619,468418345805676589),(1620,19949194611137382822494212),(1621,3800281511003225767943),(1622,468430992672694351),(1623,9076870068535266394247),(1624,436893149621911583),(1625,4990022465304342219277384483831846),(1626,1121527164670107874),(1627,981886983952621719),(1628,563003286044188752),(1629,2039991),(1630,134154714259634),(1631,2039998),(1632,59380608016432),(1633,1139534412930891924),(1634,756692158707171368),(1635,5071211541165059919798140304507026),(1636,123706333118504),(1637,1044961020786016365),(1638,436896998113927190),(1639,1026913082138239016),(1640,2072759),(1641,131404995559591),(1642,139104731644094),(1643,486445940870610961),(1644,122602056810576),(1645,6913015887),(1646,436896998315450399),(1647,16980287645),(1648,604186074354943536044875022504),(1649,1652879341253935148),(1650,97314161918056),(1651,468422195707240456),(1652,436899747228942367),(1653,53332488224785),(1654,53332488200209),(1655,9335178535359059730605),(1656,53332622434321),(1657,2072766),(1658,53332622417937),(1659,12752101521),(1660,1153058410180968679),(1661,136900472651816),(1662,1153058410180960485),(1663,1153060609203880109),(1664,1153050159950872721),(1665,468429893161099300),(1666,1053946778892910737),(1667,990891435099127848),(1668,10773348927599706152964),(1669,6087988553658181394524),(1670,59380540940324),(1671,52232909922324),(1672,436899746758762513),(1673,1153050159615271060),(1674,75566940623003906559590578),(1675,9445859002550767567054),(1676,1153043562142883990),(1677,436899747228540957),(1678,549493036112338997),(1679,125906229469332),(1680,999908531435200647),(1681,1153052361591742654),(1682,1139548160517644445),(1683,68725986533393),(1684,16980582590),(1685,4611938249146934468628),(1686,92918800089233),(1687,136901345820820),(1688,1076417492459208774),(1689,74357719556396108056346774),(1691,76171071275208273185276037),(1692,1153060607123431586),(1693,4612230984222426505236),(1694,1153045214430625951),(1695,5111771404078734273024585582575749),(1696,9003056070092773687460),(1697,53332152680479),(1698,6308945987),(1699,120958427046042),(1700,563003285440184388),(1701,8560329682331811217544),(1702,130299107868720),(1703,123709958095056),(1704,1153045214564941905),(1705,10067443733),(1706,752158319288533062),(1707,12282282134),(1708,1040432131183288470),(1709,117110136520868),(1710,1031423832416878740),(1711,1031424932129833108),(1712,563009333559263261),(1713,14647174191377277050886),(1714,810740302977540228),(1715,544996034964373574),(1716,3468379729814993813526),(1717,981901280825409620),(1718,53332152672285),(1719,954849442665644116),(1720,1499185),(1721,1040435979809603750),(1722,15100870713),(1723,1071984270166999238),(1724,86321730224261),(1725,9224480049371601682607),(1726,2251609940426824538008949281472556),(1727,15089819494550180372486),(1728,549711270947250233615007760526),(1729,93547249921231250682651869442343363789887678389043206),(1730,436900846270406673),(1731,73752924623204367514050724),(1732,73752924623204365970473093),(1733,2150175605558518084890695901233196),(1734,1837536825943253050),(1735,4612100380382988746797),(1736,16040902799),(1737,3210102794784923336711),(1738,2535571103424693533490597085741062),(1739,86321998757981),(1740,486445391383273513),(1741,117108525678728),(1742,688320656035441644330211852306),(1743,544991085618315332),(1744,53332622811168),(1745,14295670962),(1746,14295171158),(1747,147019596890410258641206522568857549652012),(1748,1116979029250982008),(1749,436900847076040773),(1750,563007134804705316),(1751,14905428604010761609222),(1752,75566940595959759276490774),(1753,436900846605951005),(1754,252559716987521837668862312452),(1755,262463237744553761983627837444),(1756,633901773896676366566932848812),(1757,468430992672342023),(1758,44863351597381040143491275976083636230),(1759,31435797935122205305643049),(1760,17181425713),(1761,8412679160296561352741),(1762,792726454291169425),(1763,16712007861),(1764,563003285574426644),(1765,1134986279256858705),(1766,815218059786289237),(1767,2150158272886700134584118252052486),(1768,247607956756593339174915981316),(1769,60480119644208),(1770,468430992874053668),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,2150158271677700505475193753354244),(1774,468427693399597124),(1775,33249297426071185527193622),(1776,3726494533608876089364),(1777,118211661512887),(1778,16616688734915021052845882554951286790),(1779,70729023415463032382406789),(1780,51682885648463),(1781,247617931981227830882779701269),(1782,8560329705974398263431),(1783,19949194611138482535448580),(1785,119687567288493311217205314),(1786,4612068857384821760029),(1787,619044377362300580600430821538),(1789,2150158272886700103058918511525892),(1790,2535563671553401960541325353304093),(1791,563006585048571945),(1792,495453140528382039),(1793,563003286044237904),(1794,6678284371163511267413),(1795,270248416993779748),(1796,68726255476821),(1798,17613609726801645310645872814238875652),(1799,68726725271643),(1800,68726724976693),(1801,20771378196846996932004104412875571244),(1802,60480119504941),(1803,495453139857178701),(1804,4501284810151336255514),(1805,468429891953074246),(1806,563017031013433421),(1807,130856985018558),(1808,57177759080465),(1810,122601385664534),(1812,468418345939894319),(1813,1441951),(1814,119989097627488584571437060),(1815,468430992672546863),(1816,14290539747243178506192709895837499396),(1820,792726454290939941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9a021c0ff0efd 0x285401f409d86d6 0x122424086ba807f 0x9b60298dee8383) (w 0x24bc26389930a16 0x940f8825e851f 0xa662db876a852b 0x1e22224c4850a1d)) (q (w 0x1f34365444f8266 0x1b2a229c679050a 0x204c2ba451f8a76 0x10f42ba46718fb6) (w 0x114e33b84528cf7 0x110233ec55918e5 0xfe4274467f9c12 0x1a065be887087f3))) (q (q (w 0x96c12f82bf0461 0x1d3624287d08e2b 0xea23a9c05504b5 0x1dd445e475d8fd6) (w 0x1dde1de8c368ed7 0x1fce0fd827b0629 0x8c2409c7210e79 0x34240fd825d04f2)) (q (w 0x1dc448a48618e2a 0x1c9639286ca90e7 0x1e143e087bf10c1 0x272c49048818efa) (w 0x245c5788962913f 0x96c684825c91a7 0xbb461c8c1291e3 0xb3c1d449098d7a)))) (q (q (q (w 0x6fe0b881be923b 0x223448682991201 0xa1c3f1429991ee 0x1f8e15082878736) (w 0x1c5218ac7850629 0x1f2c24487c10c2e 0x96c12f82bf13e2 0x253e3b58b9c926f)) (q (w 0x21e44aec1111771 0x25ce1f984ec92d3 0x183c3654983898e 0x1edc3e188608c1f) (w 0x28aa4c3c7d1100e 0xd2c47849db8222 0x1f2443049f38d96 0x28560ec81d70f6e))) (q (q (w 0x2854365853b130d 0x27ca4c3c88101be 0x27ce0eb87bf0a76 0x288e1fa840b1bb1) (w 0x131c1fa840b130d 0x17f4215805308be 0x17f64c984c70a16 0x288c3c4878513e5)) (q (w 0x104421584c707ea 0x17f422f80530256 0x264c263850b0bfb 0x27ce5be889e930f) (w 0x27ce4f98d5711ed 0x27ea51cc77507ad 0x28e44518b078ee2 0x2d964e5896c96ab))))) (q (q (q (q (w 0x24bc4c34bab96aa 0x344c5098872930f 0x234c0888d470dfa 0x23da340c03f0d02) (w 0x1a04480887395e2 0x13ac4c384ec8d03 0xe124c3c983098e 0x28e419f83d10e56)) (q (w 0x2c044c288050eea 0x1bf418489af10fe 0x259c48389710d96 0x260c4c386790cee) (w 0xfc26384eb0aa2 0x105c10f89f09307 0x2f3e6b187ce930f 0x221260dc3770d95))) (q (q (w 0xedc1b04c3792ba 0x25744e588849a13 0x11fc24386b49a6b 0x24bc1f985fc9ac7) (w 0x17f6263850b1326 0x79c6f8c42b04b5 0xc2448d83450696 0x1b2c37c89db0222)) (q (w 0x19dc483898510fe 0x15842b185fd0cf2 0x13ac276850b1306 0x2e321a2c4c71326) (w 0x17f669a890d19a2 0x221a4c1c95d10f5 0x826fcc4df0e26 0xd6c6fc4e09828a)))) (q (q (q (w 0x78414d4345868a 0xd841b183ad0766 0x15b46ec43b3807e 0x318a705c0fb0ab6) (w 0xac12f4c63804a 0x19dc3654e23804a 0x1bf45094e278cf2 0x2214490895d1c67)) (q (w 0x38de1f684409c6b 0x38ee3ba8c8f068d 0x28ae51586f9122a 0x14ca71ec2eb0f9d) (w 0x104438a4e3f9472 0x7a415083389c83 0x3916215825e9c87 0xe6a723c2a504bd))) (q (q (w 0x24a62fc8929055a 0x220601683f31101 0x1f04720c42b1c81 0xfcc5884e498efa) (w 0x392e38985329623 0x7244ee4e4d89be 0x35c4978aa101f6 0x261c3e187149c9f)) (q (w 0x1f524c3c25b0f9e 0x1f9c1cd4e5185e6 0x38d44864e5394c6 0x39562e485329c6b) (w 0xbb412e82cb0d71 0x1c2c1848d089caf 0x1f3a72cc91b1c4e 0x1b2c349830d1cae)))))) (q (q (q (q (q (w 0x10a4066853b0ab2 0x10ac41684111446 0x7a43c4877f0f0a 0x24bc26381ed03de) (w 0x3924276482d88be 0x264c263850b00a6 0x15641cd4e4986de 0x1e0c4c387dd0ab6)) (q (w 0x96c12f8e43057e 0xce41868e490052 0x117c497882d066a 0x142c02984eb09da) (w 0x20b61b78993098e 0x15d4407840b0fa1 0x10440ec4e4388be 0x1564365839b0fba))) (q (q (w 0x3323eec4c70a76 0x102c2088e499006 0x390c39b86cb1cb7 0x1a9c35a4e5d88be) (w 0x75441488330d26 0x1b2c14084110852 0x10f429d85590fba 0x117c49784c71cba)) (q (w 0x396c4018724887b 0x156c1c587258816 0x7bc0f4843d1712 0x20b418783350666) (w 0x13ac276845f125e 0x39641b784c70a16 0x131c1a28993024a 0xbcc17687ce887b)))) (q (q (q (w 0x15ac2ac88068fbb 0xbc61788e3c9053 0x20b64b38af11235 0x381a71ec1d31b79) (w 0x31841184e07871a 0x2202630c28106ee 0x19ea440c4110856 0x1dc71e467b8876)) (q (w 0xa041bd845b0872 0x14ec40f837d0aea 0xb240db437d902a 0xb040db42c9858e) (w 0x396616482590586 0xe9672c83a51b79 0x74c1d2853d02d5 0xc34195871500ee))) (q (q (w 0x37ac414837d0d96 0x131c285840b0822 0x1ea43c887ed1afe 0x1df43e0877f0f62) (w 0x3f4416892f01fe 0x74c0db437d89ce 0x6de17882c30582 0xb240e981a70181)) (q (w 0x27741b7837c8587 0x14c49780d701fe 0xb264c984c70a16 0x1f3c0db82c304b9) (w 0x22436585450e46 0x390451181e90656 0x10ac2148deb07da 0x1e3c4ee80fd098e))))) (q (q (q (q (w 0x1df43e0877f0f62 0x24bc06b805301fe 0x20b41b782c909d2 0x2264c984c70a16) (w 0x14f414083731c79 0x31342ba892900ee 0x29b46df88290e2a 0x131c205841107e6)) (q (w 0x1f843d88791125e 0x1f04416808903de 0x27743bf877d102a 0xdbc07e80ff1afe) (w 0x14c21e80d7125e 0x2264c984c70a16 0x102c4408e0b09d1 0x17b435a41b7898e))) (q (q (w 0x3422981b68587 0x14c06b892f051e 0x6de4c984c70a16 0x104422087c90461) (w 0x1a1461642c98816 0x8642a889f30d02 0xb4015825b09d2 0x10f40db80fb004a)) (q (w 0x2244c984c7024a 0x24545be8900836f 0x49404481b706b6 0x33428f40899326) (w 0x13b40f7845f1446 0xc2c71389d709d6 0x10e20dbc411098e 0xe96526837d849e)))) (q (q (q (w 0x14ec21ec377103d 0x30143ee825888a7 0x14f610d82588a3f 0x151607f81ed13ad) (w 0x1e3e2a28785036d 0x207c22d837b0749 0x2054273853b0aea 0xb0412e43a581fa)) (q (w 0x1c8c002821b149a 0x13a421583ed0882 0xc2c26381e9074a 0xa8472243a58816) (w 0xddc229839b09d2 0xc2c26383a50662 0x38dc274437781fa 0xddc414871f074b))) (q (q (w 0xc2c7138deb0d96 0xdde20587e1098e 0x10e229dcb2104bd 0x1a9c29d82510d66) (w 0x20a44948281180a 0xfcc5368dbf124a 0x102c208837703de 0x20e4263830b1c4e)) (q (w 0x15143bf87e10f12 0x4ac099878f01fa 0x11843a1453b86da 0x14ee497853a8f1f) (w 0xd2c2748e271c15 0x249612f82590856 0x382a494cb5512cd 0x27ce1f98a6d18d6))))))) (q (q (q (q (q (q (w 0x223448287071619 0x2d944804b219202 0x2d961bd86ca96ab 0x38fc4b64dbd869e) (w 0x7440b681909b7f 0x23c4060834b0d96 0x382c274842b0852 0xaa413c827d0146)) (q (w 0x1e4449281fb054e 0x1efc3bf87b10f52 0x642051c92f0f0a 0xbc415082a303a2) (w 0x1b2c0b687230f9e 0x288c478821b0696 0x382c274842b07da 0x33405182e91252))) (q (q (w 0xa3c098840b0822 0x131c285853b068a 0x1efc3bf87b10f52 0x4cc497812b0f0a) (w 0x28e044836d1326 0x602060cc4f120d 0x15bc263867d0e3e 0x15bc6108dfd02db)) (q (w 0x14ec1a2828f0146 0x264c49784c70a16 0x102c4f940a38112 0xd1414780a3098e) (w 0x4cc263850b0a76 0x24bc04489930256 0x606361873a8147 0x2eac44687711a79)))) (q (q (q (w 0x140426f87131b7e 0x154471182e90262 0xd14051802d09d2 0xdb44c9850b0a76) (w 0x394213cc4c70112 0x75422086cb0e42 0x116c13c88290ab2 0x24bc20584390942)) (q (w 0x86c01684e91c46 0x96c1a58e270446 0xd14051802b004a 0xdb44c9850b0a76) (w 0xdfa13cc4c70112 0x2c1c446427d873a 0x137c3898dbf1756 0x1a142a882e90a02))) (q (q (w 0x388c2748279185a 0x14ec1a280a3005a 0xdb44c981310a16 0x13a2044c4c70112) (w 0x306c19940a39b56 0x396c511830f0e4a 0x342448d4279898e 0x25e4184830b0e0e)) (q (w 0x9e427642a39c4e 0x154c2af8a631afe 0xa8c051840b098e 0x142c0298125125e) (w 0x131c1b7898b1326 0xa8c2b080a28547 0x28e04484c70a16 0x139c14780251779))))) (q (q (q (q (w 0x2242b180a3068a 0x13a46d5850a8147 0x28e0518089098e 0x13a4285802d04d9) (w 0x9b649784c71326 0x264c28580531c9d 0xe6a151c26d098e 0xc3c186877f0fc2)) (q (w 0xce42b083fb055a 0x13ac27688fb066a 0x7bc52e836f125e 0x35fc2058a628737) (w 0x264c029839b125e 0x7bc61884c70a16 0x131c04480a314da 0x9f606e827c8737))) (q (q (w 0x1f2a1cecc531c69 0x1ebc3d387df04fa 0xe74098834d039e 0x1a0c17b86b30bb2) (w 0xafc15286c70d7e 0xa5455b8c2d04b6 0xa3c63580250056 0x15442a9856309ce)) (q (w 0xd1407880a30112 0x28c53689930736 0x5b46ed427d898e 0x13a413685d307f6) (w 0x9f42b0880b1842 0x264c06b850b00a6 0x28c044892f098e 0x17f20b6c39b068a)))) (q (q (q (w 0xa8c136c5510ac6 0x28c2f580890e26 0x5b41b6839b068a 0x28c2b082a28147) (w 0xe6c1a2816d06da 0x104c13c40898112 0xfb42098a228147 0x71c24f876682db)) (q (w 0x143c0978d7e84f3 0x131c1f6816d0882 0x16a42d3827d81ee 0xa560268752851f) (w 0x11046bf812f0a1e 0xa8e26385a90b4e 0x96a152c099033d 0xa5428780510092))) (q (q (w 0xd1623086bc852b 0x11021cdc03b1ac9 0x2ffa1a2cbd1068a 0x245c1cec70b076e) (w 0x17f639388690a77 0x17f4391ca0b1241 0x34223a9c5510b36 0xc9c36547918dc6)) (q (w 0x1db43b8896c8f4f 0x1d4e26384eb0ea6 0x1c2c3efc3b71791 0x17f42c389148fc3) (w 0x25b22fec7e110e2 0x17f2405c92115e2 0x1d4c07e880b0eda 0x1e443b345fd8b36)))))) (q (q (q (q (q (w 0xf4c3418ce48ea7 0xeac3b186a11856 0x39542fe47918eda 0x22428084df0e26) (w 0x21a603884368bfb 0x19d44b38d510d69 0x14ca492c7750ce6 0xc3c3c449298eea)) (q (w 0x23ec19a83fb1012 0x20260f784eb09da 0x27ce2d489dd0a1d 0x20241fd830f090a) (w 0x24bc26384ed066a 0x37cc2ba43fb83de 0xfcc2748c4d0a6e 0x3dc6bf877f102a))) (q (q (w 0xa541fd80fd01fe 0x131c2fe81ef1862 0x17f61b78089125e 0x203c287812b0ef1) (w 0x202622f85751c86 0x332407c12b01c1 0x86c36584890c3a 0x1440e81b70882)) (q (w 0x203c00687850f12 0x389c2a2838b030a 0xc2c1998d0f1b26 0x131c27584ed08be) (w 0x6de1b789d703d2 0x28c40ec12b0a1d 0x6dc4048df30efe 0x13ac2768d0f08be)))) (q (q (q (w 0xc2c6c98e270a8a 0x207a051c36f098e 0x18740eb86cb06f6 0x1b2a0dbc30b149a) (w 0x93c0eb8331087a 0x122421b81b70446 0xc2c2d584850902 0x1db43b141b79036)) (q (w 0x10f470f896c887b 0x146c30e839f0d42 0x1b2c6f580cd0446 0x35fc2cd81b70a82) (w 0x389c14780f70f0a 0x10f649784c70616 0x6dc09883770a1d 0x3dc3bf8d7f098e))) (q (q (w 0x28c21e84e90a6e 0xc2c6c985450112 0x24bc2fe836f098e 0x1af417b81ce836f) (w 0x13a422c8461119a 0x168c2d08df314c6 0x1de43bf87ad036e 0x28c07e80f71afe)) (q (w 0x389c2a28089125e 0xdbc263830b1b26 0x161c4b240a38bfa 0x1b34383874910fa) (w 0x15d20dbc7270ec2 0x131c5368c4d0a6e 0x35fc40a80fd03de 0x298c1fc4377925e))))) (q (q (q (q (w 0x1dfc1bb85a11be6 0x7bc4eb80f71afe 0x15147138d930146 0x24bc26385fd0616) (w 0x1102051c36f0112 0x1e244168a2313e6 0xdde49784c7061e 0x1e2440b81290b55)) (q (w 0x10da1fcc4410fb2 0x10f60eb861d049e 0x10dc12a824f05a1 0x10f43f887d5074e) (w 0x120424584890b52 0x3974365850f07f2 0xccc0f4838d0e6e 0x2e241bb8e27066a))) (q (q (w 0x343c275856b0ac2 0x131c497836f09da 0x874176825c86ef 0x303a10ec9f100e2) (w 0x12421b45758e62 0x27ce240850f0bfb 0x15d410e8a23890a 0x7a4497830d064e)) (q (w 0x872193c36f052a 0xccc1c68e5d13e6 0xa540f483271c4e 0x15ac2b08b8906ee) (w 0xdbc2768d0f09d6 0x24da10ec4c7125e 0xe4c15f882d130e 0x96c12f86c7061a)))) (q (q (q (w 0x7b401483350672 0x15842b5821d0002 0x24bc27584ed1a1e 0x143a10ec4c706de) (w 0x118415189dd1c82 0x1b0c27387410ce6 0xa543be87c10652 0x3dc07f84c70656)) (q (w 0x27742244327925e 0xa543bf82a31052 0x24bc07b80ff098e 0x158441682a38ad6) (w 0xdbc195832709d2 0x1b2a193c21d098e 0x143c0b68deb0a82 0x3fc497828f13ba))) (q (q (w 0xca62638e2701ee 0xdde38583b70ec1 0xca610e83270651 0x288c3ec828f18d1) (w 0x1e3c2638e27125e 0xca414a832f0cfa 0x874263832709ce 0x15d6044836f0146)) (q (w 0x104c3c7c07114fd 0x22405183290aea 0x15d609a850e8653 0x11043d084850b52) (w 0x24bc2638d7f001a 0x10d249bc0f701fe 0x6d24c3c41300e2 0x5ac17582c103a6)))))))) (q (q (q (q (q (q (q (w 0x754365872113e2 0x15420c804f04ba 0x1eac097850f009a 0x389c49784410f6a) (w 0x20a43ec88170b56 0x15842638e27125e 0x59a027c56b0a6e 0x1fb43d487cf074e)) (q (w 0xbb439986cb03aa 0x14412e861d0d6a 0x12242d4850f0092 0x24dc02784850902) (w 0x15ac15181e9065e 0x389c19484e90a6e 0x22410e80f7064e 0x131c1b780a31712))) (q (q (w 0xfec1518a6c809f 0x13c0f78c31052a 0x28c1b78089098e 0x12243c4843c809f) (w 0x143c1fc812b0902 0x15ac39b8e5d0d96 0x275c68783330ac2 0x15145c484eb09da)) (q (w 0x131c1858d931c4e 0x1204218416786de 0x139c414816b890a 0x59c07b877f1c4e) (w 0x24bc263830b1b26 0x147a10ec36f0a8a 0x75c33e8223065e 0x3dc3bf85410d96)))) (q (q (q (w 0x364c0b38d7f0a8a 0xdbc263830b1c4e 0xbc429e87d28547 0x1d0c0e7832f071a) (w 0x116423085db1b1e 0xdbc49784410b56 0x702175c81b0616 0xc2c1b7833104aa)) (q (w 0x2934160825885e3 0xcbc1c987d30436 0x75c365872105e2 0x120424484371636) (w 0xa3c15182eb090a 0x1dfc3d6821d09d2 0x3dc6bf87790f0a 0x2e24044892f02ce))) (q (q (w 0x364c71385450146 0x13c1b784c70616 0x29541608a4c82cf 0xe4c3c287d30436) (w 0x275c19880f7071a 0x389c6c9816703de 0x28c027830b0a8a 0x13e49784c706de)) (q (w 0x143c5a7842b10c1 0x59e3c480df0147 0x8765a2889f11ed 0x1efc3e383f502cd) (w 0x343c49788030882 0x131c27584ed08be 0xa43e2871482cf 0x4d44ee87a1005e))))) (q (q (q (q (w 0x16a4287861701be 0x24bc0b384850912 0x37e26384ed0d8e 0x21a20b3c7bf0fe5) (w 0x59c40184850902 0x37c0038001052a 0x13ac2768d0f08be 0x240206fc92f098e)) (q (w 0x59e4b689151896 0x9b463286f50f21 0x2242cd87130b46 0x13c2a88b55009e) (w 0x37c136c9ad06b6 0x259a06fc04f0112 0x13ac2a88563124a 0x276c43f859b098e))) (q (q (w 0x22448389851236 0x38206fc0df009e 0x97a0b1c1630252 0x14428742a38556) (w 0x104c175c07111e2 0x451188030f7e 0x27e43ef88f685e3 0xc9e37186dd0eda)) (q (w 0xc9c48683171241 0xa412d8219043a 0x16ac0b18789005e 0x1f6440b859b125e) (w 0x117c17884410ce2 0x13ac2a8892f1c4e 0x37c26384ed1a1e 0x319206fc089009e)))) (q (q (q (w 0x37c2d482991396 0x22426384eb0aa2 0x2dd206fc26d009e 0x1c9c385882b078e) (w 0x1e4210ec8f7111a 0x172c2af821d0df2 0x166c49784c709d6 0x168c632859d0b42)) (q (w 0x37e027808901be 0x24344bb8e331241 0x16a41788dd8843b 0x1f1c051426d8b4e) (w 0xbc4051c0d70f7e 0x169c016826d1746 0x2774440850e864f 0xca6016892f098e))) (q (q (w 0x28ac1fcc7e111ed 0x3c42cd821d0eda 0x200c0518328843b 0x131c01683ed05e2) (w 0x79c14a40a3925e 0x25c406d83151abe 0x3c449782851c4e 0xc5607a8e0a850b)) (q (w 0x37c027821d0111 0x168c1d58cf281bf 0xfee3b683f8843b 0x37c2d1821d18c9) (w 0x58a06fc04f0112 0x2c6a0b1c26d0626 0x1d8c4828b370d42 0x1c9c58683bd0e0e)))))) (q (q (q (q (q (w 0x58c10ec88d0eea 0x241c17883f51012 0x343c2cd892f1202 0x131c27584ed08be) (w 0xfd40b1443d86da 0x343c2d480c10ce2 0x13ac276845f0aa2 0x2f820b1c36d098e)) (q (w 0xa412d451f8256 0x14f664c8789005e 0x13ac2a889cb0879 0x1dc45d6443d898e) (w 0x1ea64b688a30f23 0x58e4978163087a 0x21bc21ec0f502d9 0x1f1648387490b0e))) (q (q (w 0x1f1427485510e91 0x240448186f50e4e 0x1f163b6892f098e 0x323c3efc03f1671) (w 0x1fb637c8e3a8fc3 0x266c1a086dd17fd 0x1be44b188c304fe 0x143c3e287ed007e)) (q (w 0x3c42d384c70262 0x1f823e2c59b02c6 0x25dc4b686fd0ee2 0x58c07887c5121a) (w 0x143c02688f08f8b 0x1ee43be81330442 0x1b1c62387628fc3 0x88c58d861b0d42)))) (q (q (q (w 0x1f7415186b88fdb 0xc4410d8c9f0f9e 0x75c3db86cb11e2 0x10ac3c4877f0ef2) (w 0x10fc2a084130852 0x1f8440b88310b56 0x6da151c92f098e 0xa8c07a851f073e)) (q (w 0x2d3c3b6802d0b36 0x6420dbc4c70a12 0x9640fd82a9054e 0x23c403b81d10fba) (w 0x150c36583110696 0x1edc2d5843f0a82 0x1de43d7881703ae 0x2ccc3f087890efe))) (q (q (w 0x143c3f680d70266 0x166c49784c7036e 0x6463b6802d09ce 0x15dc2c184550fbd) (w 0x11f4299821d1396 0x140426f876d0322 0x266a0c8c0f10b36 0xfc14d41b7807e)) (q (w 0xa6e01f89ba83a3 0x2902151c03f1149 0xfc45942a9807e 0x1ae601f8a3a887f) (w 0xe123f9c03f11c5 0xfc1df4385807e 0x202601f8b3a877f 0x2bf2434c03f1731))))) (q (q (q (q (w 0xfc00a4881807e 0x227e01f8bb6802b 0x283a452c03f15f5 0xfc5e648b3807e) (w 0x6e01f801a91c7 0x2c2a00fc03f003d 0xfc6824925807e 0x266e01f8d12926f)) (q (w 0x278a4ddc03f1a01 0xfc61449db807e 0x27ce01f8df693c7 0x29f2507c03f1bcd) (w 0xfc52c4a3b807e 0x1db44e58b20807f 0x64427485510e4e 0x22402781630f8a))) (q (q (w 0x1cc406f836d0e26 0xea2520c4c70496 0xc4401287f11cae 0x32a4231845b1036) (w 0x31b42d5835506a6 0x137424285091c16 0x290411187ed1932 0x13a42a885370182)) (q (w 0x1c4c263876d0322 0x1f141b6859b125e 0x13c39880df02c6 0x1b2a0c8c24b0112) (w 0xc446de44638622 0x296616286a69483 0x116423086b50d7a 0x16742d087890882)))) (q (q (q (w 0x1f8441880890322 0x1cc406f836d005a 0x131c125892f009e 0x4cc0b6850e94fb) (w 0x37c49784c714fa 0x2240c8859d0e62 0x1fcc4b84a7d8496 0x241253eca7d11a2)) (q (w 0x1c923bbc88d0eee 0x389c1f68e5b16ca 0x4ac06d851f0a1e 0xdb449784c714fa) (w 0x6442ce873101be 0x38da392c24b0112 0x2240c8859d0b42 0x88c49784dd0a7a))) (q (q (w 0x92c39880df06da 0x19d42088b1a94fb 0x1cc406f872514fa 0x1cc441547258496) (w 0x3264631810094fb 0x88c64f8a7c956f 0x20dc3ca8ab714fb 0x157c06088030fa2)) (q (w 0x13a42a885630b96 0x24bc02784c70e4a 0x168439880df06da 0x92c04481910b3a) (w 0x20dc53e853c8e4b 0x30440182f114c6 0x13b42a885cb0abe 0x13c263872509d6))))))) (q (q (q (q (q (q (w 0x1cc406f836d125e 0x2240c8859d0b42 0xc4460d41918496 0x29f60a0815e8e4b) (w 0x14ca0fdc2ab03f5 0x17246fc4afb89be 0x2c1e64f882a95fb 0x2402585c6fd0681)) (q (w 0x2c8648a89631c66 0xdd43e64b3986b6 0x1edc3de81d90d96 0x1504707867d03f6) (w 0x139c06f8c210146 0x288c14a8007005a 0x131c1258089009e 0x1b2c2158a1483b3))) (q (q (w 0xca406b80db0a1e 0xb4125804f098e 0x13c04480a30a82 0x2772051c1d90496) (w 0x246a194c92f01ae 0x1122142c907050a 0x2240ec80a30652 0x92c027802d050a)) (q (w 0xfb419340a3898e 0x131c01682850146 0x2bf459c8089125e 0x28e125804f01e2) (w 0x1f443de848505d5 0x40414287950f32 0x76649780070002 0xca4287848518d9)))) (q (q (q (w 0x12142ba4285925e 0x1f043e387d90f0e 0xc012802b0e2a 0xe0ec892f050a) (w 0x241c4b88e331235 0xe0788b390006 0x1ad435382ed0d79 0x1b2c399842d050b)) (q (w 0x37bc43080db0a1e 0x20dc0788b391952 0xbae497882d1006 0xbac012802b0e29) (w 0x20a43dd87c303aa 0x76400185a9105a 0x13a42b785370ad6 0x131c06f8b390146))) (q (q (w 0x92c044892f009e 0x143a001cafd01e2 0x131c051c1330826 0xa140fd825883b3) (w 0xd2c478842f0fba 0xc44125836d009e 0x1d041558e4683f7 0x23c410d87d3072e)) (q (w 0xc440fd850f0856 0x11043db85410d96 0x1dfc3bc878503ae 0x20c404481d90f12) (w 0x24bc027836d0fc2 0x339a0fdc4c70496 0x1214287812515ae 0x22426380f503f6))))) (q (q (q (q (w 0x139c00180f10496 0xdcc39f41fb805a 0x1b2c0eb87f10752 0x147c10d8c6d0a82) (w 0x76465480db1932 0x7ec599850f090a 0x24bc0278089098e 0xc1b68afd0496)) (q (w 0x139c610802d09ce 0x76657e81910f52 0x7620fdc1391075 0xbcc35d41d987da) (w 0xc9e3b887de85d7 0x86c1d082eb0fa5 0x326428f8429193e 0x24bc5d1826d106e))) (q (q (w 0x22402785a9005a 0x764098850f0496 0xbae263800306da 0x389c4b883091615) (w 0x10f4484442b920e 0x4c428785a7125e 0x10ac175846108b2 0x22457e81d90f8a)) (q (w 0x13c078800309ce 0x1ea20ecc4c70496 0x14dc4978c6d0ad6 0x2bf40c8824b0112) (w 0xbae26381d909d2 0x1eac3ea80dd06fd 0x1ccc39c86cb03ae 0xd2c1a682f30d6a)))) (q (q (q (w 0x2ccc7118c630436 0x14dc497804f0ade 0x12040ec848909d2 0x22417584850a1e) (w 0x131c001836d0496 0x37657e81910f52 0x1ccc3e982f30d6d 0x36c28f86cb0742)) (q (w 0xbae390846281b7 0x36a21ec2f31c45 0x1f4c21e810106da 0x2adc64f821b05d6) (w 0x2e8c3cb81d5106e 0x1f142b7856b1052 0x24bc02780dd0b52 0xdb40ec84e915fa))) (q (q (w 0x92c04484c70006 0x15bc4d7887e8007 0x25c44c283090dfa 0x13a400189071c4e) (w 0x92c02784c703b2 0x10443c740038322 0x1d0a06dc4410f12 0x116423085db030e)) (q (w 0x168449780f501b6 0x158412580890b3a 0x36e2638d49005a 0x1e6c5a780d70201) (w 0x376016892f0882 0x37422c84611211 0x15846a4842b01b6 0x131c1b680df01b7)))))) (q (q (q (q (q (w 0x168400180f1009e 0x37612580890b3a 0x3c402784c701b5 0x2242ce85a10006) (w 0x1e241d240db8496 0x13746318ca91c16 0x37c4c282231932 0x16842ce80dd01b6)) (q (w 0x24bc0278089098e 0x36e00181910496 0x13c1ad836d1641 0x37606d80f10496) (w 0x1d8c0eccd91038d 0xedc1c18b4c874b 0x24521c1c3170e16 0x1bf464783271426))) (q (q (w 0x1b8c592442b91a6 0x1c2c1db837707aa 0x10ac48088f70ee2 0x92c044859b009e) (w 0x36c001860d01e2 0xd3c35283a881b7 0x2c6c30d86c7184a 0x1f843f584110446)) (q (w 0x24bc6318ca90ade 0x326426e824b009e 0x37406d80030446 0x4c45a740dd898e) (w 0x36c06e83a9898e 0x2d4c0af40db8006 0x1de43db88f100da 0x88c64c8c6309ba)))) (q (q (q (w 0xc06d80df06da 0x24bc02784c701e2 0x26bc43c40038496 0x245437e831715d6) (w 0x92c02789631202 0x21c206dc0031b92 0x44408a81071c12 0x1544439842b0d02)) (q (w 0x131c06d84eb15d6 0xc6e4824b009e 0x376036843681b7 0x1e44433442b82be) (w 0x494215811110f2 0x31b424284810a1e 0x15ac0448d0f125e 0x92c26384eb1b92))) (q (q (w 0x2272215c00315d6 0x372421589670f22 0x6c428f442b8006 0x5b20d8c313101e) (w 0x444193443d925e 0x6c421e896710fe 0x323c21581310a1e 0x13b46e489830dfa)) (q (w 0x2bac12580891a1e 0x36c1b684eb0aa2 0x2112215c003098e 0x5cc0b7843d802a) (w 0x28140e184bb014a 0x143c03b812510a2 0x11f42428ce7077a 0x24bc2638c6d111a))))) (q (q (q (q (w 0x241c48080890b36 0x9b2231c24b009e 0x177c1fa84630362 0x2404483886f0ee2) (w 0x2bac2a8856b0856 0xdb427584ed1a1e 0x13c2638dc901b6 0x92c044859b125e)) (q (w 0x88c58340db8006 0x200c29e81b1906e 0x172c2af8a6305e2 0x16842ce84eb09da) (w 0x37c4c2836d02c6 0x13c04484c701b6 0xc0c8824b125e 0x36e37e89ae8007))) (q (q (w 0x37e4c288030361 0x2eea0b1cb45107d 0xa0c8c685162e 0x24020d8c4c714da) (w 0x12e4001426d92d2 0x6d2178c1b109ce 0x6d2050c1d30142 0x1dc12e80bb017e)) (q (w 0xdcc63080a116b6 0x1f9c3da83990502 0x19fc63687930f92 0x35c06c850f090a) (w 0x14dc49784c7000e 0x17cc363856b0112 0x139c39c85f903d6 0x15842b7826d1aea)))) (q (q (q (w 0x13c2f581b10aa2 0x972050c0030496 0x122416140bb8092 0x4043ca87d10902) (w 0x30b42f985f90142 0x14dc49782f10e72 0xc2b7856b0112 0x6c4273824b009e)) (q (w 0x2fe3c18c108143 0xc26380a112e5 0xcf40f38c308143 0x15bc61040d98222) (w 0x28448380d910fe 0x286001824b009e 0x6d64f883a118d9 0xfcc0da81eb18ad))) (q (q (w 0x147c287821b090a 0x24bc263812b1932 0xc05088d906da 0x92c04485370ac2) (w 0xb0e1f9800283a7 0x1e52178c003165a 0x2ccc080850f0e9a 0xb0c27682f10056)) (q (w 0x131c0d8853703a6 0x92c497804f0112 0x28600180a111b2 0x284080c56f14d9) (w 0x2c02050c003098e 0x79c06c887f16ae 0x131c05089071862 0x286001824b009e))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc1fd8b170529 0x24bc2d18df318ca 0x28ac14c40d98b36 0xfe448641d398ca) (w 0x79c0b38771067a 0x169c403877f052a 0x166c49781d30b52 0x1ddc48640d981b2)) (q (w 0x290448e824482cf 0xdb42f186330446 0x319469a83fa83a7 0x15442cd85a30ac6) (w 0xa561fd890c848b 0x3c407a80fb01b1 0x34d44a7856d09da 0x131c5aa8d75052a))) (q (q (w 0x6c412285510b36 0x13c00185eb0142 0x59a06cc24b0112 0x298c3f881d31a6a) (w 0x131c2d185a10ac6 0x17ac2cd892f009e 0x2240d885510142 0x59e00180d90496)) (q (w 0x2e74209831509d9 0x1ea409885a90a1e 0x24bc2638d350ed6 0xc06c80890bd6) (w 0x6c42a8816716aa 0x74e125804f0142 0x3c418a8b7710dd 0x29d44c38b230b52)))) (q (q (q (w 0x74c486876d043a 0x17ac044859b125e 0x59c5aa800301b2 0x13c05081b10aa2) (w 0x7c41f404f8496 0x7c41d4089802a 0x13c1f98c6a8143 0xc9c47440038006)) (q (w 0xdac6c9404f914e 0x59e6bf80d98616 0xc2638ac7009d 0xbfc0db83d08363) (w 0x1c8405f41d387ae 0x7c00d843c843b 0x137c72a81b0848b 0x10da0d8c7130a02))) (q (q (w 0x5b40e7806f80de 0x24bc1a287b51afe 0x173c5c080f701fa 0x16744458a69077a) (w 0x13ac27485a30b42 0x187214cc003098e 0x10a436580cd0452 0xba435d86b70e6a)) (q (w 0x1e143b183d30d42 0xef44d4888a8587 0xe343e982c3073e 0x3646c787851bca) (w 0x1dc457888df0616 0x237407b829911d2 0x13ac274802d0362 0xc26380a711ea))))) (q (q (q (q (w 0x6c64978bdf0b36 0x78c0ef8d5d118d 0x2bf468f89628533 0xb0e0788299064e) (w 0x4fc36e860b1b61 0x70c0e28389024a 0xbfc4ed8a6b02e2 0xef41e682fb060a)) (q (w 0xc5617781ce85e3 0xd1628085c915f5 0x24041fcc77103a5 0xbc443c43fb9156) (w 0x166c0e98771112e 0x9f427442f1898e 0x131c17885a90b4e 0x2bf41fd80fd125e))) (q (q (w 0x9f60d88bdf0586 0xbc61e883bd1121 0x230c3b884e9051e 0x9f400e80130032) (w 0x131c1618afd07f6 0x6c60d8892f17be 0x4c00c81e102c5 0x26b20b1c01d03c6)) (q (w 0xc543e741b18362 0x276c1e6427d8f62 0x2eb444c428f8536 0xa8c18c89da8587) (w 0x1be4647833d0682 0xc5645581d28547 0x7c412442b8eda 0x1db40e9443d802a)))) (q (q (q (w 0x1be464781d288c7 0x118435a44b98eda 0x1dfc3c48df317a2 0xd1c46e80f701b2) (w 0x13ac27480f1005a 0x222c1de87630d42 0xc26388a711be 0x1db43938377125e)) (q (w 0x12ee2ce85a30b36 0x74009801905e1 0x12ec178c76d08c6 0x26fa25dc1b10b46) (w 0x3f443684dd8b0e 0x13ac078832711ba 0x229c47588e90dea 0x137229ec003098e))) (q (q (w 0x230c46380210dea 0x118c00e80130032 0x12e4275842b01fa 0x131c5ef84bb0a7a) (w 0x1cac6dc41b18362 0x21544ed88b315f2 0x12e637c8a3905f6 0xf5c1e883ad13b5)) (q (w 0x2bc6c081c6875b 0x131c0b344bb827e 0x1376045804482cf 0x350229ec6c30661) (w 0x6c05045418cc6 0x184c11740a1802a 0x18ce29e873e8aeb 0xd0e0f181df0685)))))) (q (q (q (q (q (w 0xe9233fc5e30bed 0x21a40e887070782 0x1c1c1e48d7a874b 0x1d0635087628d03) (w 0x266a1d2cd190749 0x1d360888d470ee2 0x1dae3b8886b03a5 0xc4368111009d)) (q (w 0x8142a0404f8ade 0x15443a645418dfa 0x13c3b581b11bf2 0x37e457e81b10ade) (w 0x15440018d06809f 0x236c1fc476b8362 0x1dac3c9c9cb0eef 0x6c42a88df9009e))) (q (q (w 0x1dae4fb83be809f 0x22ac00183f911b9 0x13c0d885611202 0x1e64215890c8f33) (w 0x13e027800311ba 0x210a3ccc14513fd 0x203a3cdc105021e 0xbc3bf851f02d2)) (q (w 0xc2c0b3833509da 0x1eac263836b01b2 0x2440b881d082d3 0x13b23d4c19f0336) (w 0x16ac22f881b1afe 0x20423d5c53718da 0x1eac33d881502d2 0x5a626380d90a6e)))) (q (q (q (w 0x19ee45783f911bd 0x1ed66fc800315e2 0x10e4218804d0f55 0x118c49047ab82d6) (w 0x1ce435a47bd915e 0x1eac24484e70666 0x1eae2b5853718da 0xd4c5a783a31b5d)) (q (w 0x1eac09889a91746 0xc3b885df0942 0x3641b585c90aa2 0x24bc2b5830b098e) (w 0x166c0d8804f0f6a 0x15d436545df9bf2 0x59c3be881f0f82 0x117c27680ff01ee))) (q (q (w 0xd4c28783a30742 0x16a409889a90ce2 0x14dc00185df02d2 0xdac6fc85c90362) (w 0x24bc18584c701b2 0x7e20b3c04f0f6a 0x207c3db86cb0bde 0xe4440787890ef2)) (q (w 0x13b4017838b030a 0x3f42b789d70666 0x364185892f02ce 0x131c02787b506d6) (w 0x13e0d885370006 0x2df20b3c171126d 0x237c0b4c993024a 0x171a0c2c00311ba))))) (q (q (q (q (w 0x6c65e48aa50936 0x23d201fc3bf007d 0x1b2a2bac8df19a2 0x2f543c485ef08a6) (w 0x114e27683350666 0x5400f801b0041 0x245445783f88bbf 0xbfc5c3803e8f57)) (q (w 0x24043b883b707aa 0x5a40c287ab1156 0x222a0b4c1850f56 0x264c3b88131175a) (w 0xa620c2c00311d2 0x14cc27483f907e6 0x140426f89ad01e2 0x21aa3d5c713098e))) (q (q (w 0x1d341fc87930ade 0x140426f85330aa2 0x5a40c287ab0e26 0x6141fd804f15fa) (w 0x5a657e804f02d2 0x78c0f08a25115d 0xfee38f8546830b 0x156436585ef1cb9)) (q (w 0x13ac276850b0e6e 0x17be4eb83331712 0x6a3a6c6f51391 0xac405a819f0b0a) (w 0x5cc1e981d111c6 0x70c3b1849f02e2 0x16dc1de8a051a32 0x229c445886d0ee2)))) (q (q (q (w 0x37ac38f86ca8f27 0x20a42748a6d02da 0x3643bf850b0816 0x13c26387b50616) (w 0x5a407f80f7125e 0x1eae18f8d5882db 0x19ee33d8cd11015 0x4c43c982f10eed)) (q (w 0x5b433d8993024a 0x13c00180f101fa 0x5b66fc816915fa 0x1dc41db82ff07a9) (w 0xfe5c38185007e 0x1ed41b5830b0bdd 0x5a457e804f098e 0x1ef20c2c16d125e))) (q (q (w 0xfe0018575007e 0xbc15384531ba1 0x275c19984eb09da 0xc2c06c89930256) (w 0x5b40c2803f06d6 0x5a40278003098e 0x10f201fc92f1bf2 0x6c044404f8036)) (q (w 0x5a60828c0a8113 0x326428f82c7045d 0x61611d8d7282db 0x10f60e2805f0385) (w 0x10f2147c171051d 0x66a21ec28f0536 0xa3e1e682ff051e 0x70a229c7750971))))))) (q (q (q (q (q (q (w 0x4fc0af40e581ca 0xbfc14d44b980fa 0x114a2bac3d107ae 0x9ba229c6f9191e) (w 0x37ea11ac23500fa 0x12421a45ef87ea 0xcc233dc4130a1e 0x2b5c21c47778556)) (q (w 0x1ed63e188068f27 0x25e222dc45b0861 0x19d410c823b0c32 0xfcc2f947bd8cee) (w 0x30244bc893b12e2 0x23bc33b86750ce6 0x259a3e2c003007e 0x19cc39d856107f2))) (q (q (w 0xa8a3e3c67911a2 0x3044c28551158e 0xc47784c70f8e 0x2892060c03f120e) (w 0x1ef418487c5066e 0x19e4365830b1236 0x23bc0608677098e 0x18c2001c03f0006)) (q (w 0x181201fc665147a 0xb45de40c19a6e 0x22823dec025066f 0x14c448047c58392) (w 0x1f362cd8b748f8f 0x13aa3efc5e10c61 0x199467c47e18ac2 0x4e409f893e8fcf)))) (q (q (q (w 0x7445358bda8fd7 0xc46b83f88fe3 0x203e66e88a09017 0x24c2405c80b1161) (w 0x16f40bd48118b7a 0x1a5e34b81d0902b 0x2be45a88a9903a1 0x206e139827705a6)) (q (w 0x29b240fc5311015 0x2874598482d8ac2 0x406080887890c3 0x131c080856117bd) (w 0x21a63b781d28203 0x40640f88610201 0x2186040807d1075 0xc6c51d89db04ea))) (q (q (w 0x25fc33289af0632 0x2cc40f381fd1baa 0x29b2439c8db0de6 0x25b443988850ac6) (w 0x202c263881f0202 0x4441a188688203 0x22e21a1c80b0de6 0x7340e488990ede)) (q (w 0x14c44b184b10bb6 0x207e68f887b0ade 0x21e2434ca070c05 0x14c43f084c71602) (w 0xd0c263881f01e2 0x25b21a1c80b0202 0x347c0788531153a 0x25dc1028b31110a))))) (q (q (q (q (w 0x202c26381010686 0xd0e3bf8df28203 0xcfc18c89db07ad 0x207e3798773191e) (w 0x99e406869d04cd 0x202c40f81fd0de6 0x287c40d481f8202 0xfa4525481b840a)) (q (w 0x18bc40d808100fa 0x137c40f8667040a 0x406080880b0de6 0x181c3018041140d) (w 0x106620c850e8083 0x242a295c68b0a55 0x207e001881b8a62 0x2402439c1391089))) (q (q (w 0x240c263882d103e 0x3c10b481f8202 0x9cc13a82af007e 0x7a10bc6d10d9a) (w 0x2432458c5790b0a 0x2af240fc101103e 0x1bbc33388b98e02 0x404485881f11a7)) (q (w 0x250c13a481f8006 0xc080881a91b3 0x24263b987e69037 0x1f9c59b84b11521) (w 0x242c40f86ed0ed2 0x240c40d89010006 0x1a84600481b8202 0x24ee3768a1a923b)))) (q (q (q (w 0xc485881b0cce 0x13a2080c101103e 0x14fc6da481b98aa 0x1af424186b6903f) (w 0x1ab635687668907 0x102408c5c51021 0x17da4a1cd1f16a2 0xcae36584ed0656)) (q (w 0x332a0fdc13f03f5 0x364451f494f87d6 0x71c6c8876692d3 0x25a64b481c69307) (w 0xfa4cdc4131bb1 0xbc51349c98476 0xd743ab89a093ef 0xf924d0c23b1ab2))) (q (q (w 0x19944d049ff962a 0xb4e16982489343 0x1dbc001877112d5 0x15ac2ac89f0940b) (w 0x28161a28a048ab3 0x281e1a982c71831 0x29ca502c76f1409 0x1c144e443c18782)) (q (w 0x27245ac82169393 0x85e36887050476 0x1c6a4e4c3c715cd 0x303250ac6670dde) (w 0x259250dc5e307e6 0x230c0e94a1d8a62 0x20b44058a050a62 0x1f0c6f9482d898e)))))) (q (q (q (q (q (w 0xfe381803e9447 0xeb2512c6ef15b9 0x74a1d6c917118e 0x20b6502882d118e) (w 0x20b4512c6671449 0x74a416c80b140a 0x28144168a2791b6 0x28161158db6905b)) (q (w 0x118a4d3c9a703f1 0x161c5bb4a2b91ae 0x28f607880fd1106 0x202a51fc2a7050d) (w 0x2872416c82d0ee6 0x12ac3384a1d8fce 0xcac38e881a8ce3 0xcae26383f30bc6))) (q (q (w 0x79c303481b8dda 0x29ce29889149497 0xeb4416832b0201 0x334448c432b905a) (w 0x1f9c56e86670656 0x2262195c82d0dda 0x206c463857519ba 0xcac080882d144a)) (q (w 0x1d94666889a875b 0x131c1d688cb0aea 0xd24376882d0fce 0x26cc44b43ad8656) (w 0x20b429888c30aea 0xcae19583ad0822 0x28722bac5311185 0xeb4376882d0656)))) (q (q (q (w 0xda41858de08657 0x10660998418875b 0x97a3b2c2d51165 0x15445ef47e785d2) (w 0x22ce2598b5a9037 0x6da4d9c1ef0be9 0x28963b08a1d84fe 0x2a6611183691499)) (q (w 0x99e1eb82b304cd 0x6dc00e81e3198d 0x26fc393857f07a2 0x6dc2a48bc8956f) (w 0x17ec55b886b0b26 0x20344df866b04fe 0x14c4376871b13b2 0x1c6e03b8a7e8bf7))) (q (q (w 0x164c22685491a2d 0x1c9c376880d137e 0x20340bf85fa901b 0x126c5e445fb8a62) (w 0x1a72406c7270ebe 0x19841334ab7967e 0x1bb428089d90bf6 0xcac26f893b0e02)) (q (w 0xf6c2f742678ee6 0xf6e16f835c8657 0x6da2f7ca2111f5 0xf5c4ec83d10566) (w 0x2b1e16f86ae8bf7 0x99c31b86ed1431 0x2b40e842678e02 0x11d42a489309433))))) (q (q (q (q (w 0x2f2440689d9137e 0x1bd446b827f036e 0x2b9e678886295bb 0x25ca57dc2670689) (w 0x25ac44f890b147a 0x235c26385eb15f6 0x227e13380031016 0xc4ba870715b9)) (q (w 0x99c001897d113e 0x28f626384e8913f 0x140426f8929113d 0x129c2e9489f84ce) (w 0x197451588f29253 0x193c4ba4a2b84ce 0x28ae515889e95bb 0x2bee474865512c5))) (q (q (w 0x333a57ec36f014d 0x276c13a4b018cb6 0x19344b14a1f943e 0x2f242a481b0960f) (w 0x1bd43838a1d137e 0x2c56355862c8363 0x346a58bc65b11b9 0x19645154b218ac6)) (q (w 0x1964001489f913e 0x2c8e50e83d09457 0xa592c2d90d5d 0x28744ba4b338c82) (w 0x2ce646b8b1f07a2 0x2ce447986431015 0x22f2405c267113e 0x206e12585eb1036)))) (q (q (q (w 0x235c40d87f312e9 0x23cc32181009037 0x227c405890b1036 0x1dc12e426784ce) (w 0x1cc44e782669017 0x250a133c89f1666 0x28ec58a481b840a 0x24c244fc70703a2)) (q (w 0x66c0cf81730132 0x2c5631f8c429287 0x2ce667082af0c05 0x1a5a59dc6af1549) (w 0x163c3a246978e56 0x16f402747458d2a 0x2d360298328967f 0x1a5e3a486970e95))) (q (q (w 0x74259dc80d1675 0x1a8c6be4b538782 0x5040ec8aac96ab 0x7a419841d9878e) (w 0xc8e087832296af 0x2d660cd813f1b51 0x9725b2c54d02f9 0xb942f84b7580e2)) (q (w 0x35ba058c0b1015a 0x16e464245f18226 0x2e263278c6e970f 0x1d12586c7711619) (w 0xf7c51b47458dea 0x39e32480e6946f 0x27724f9c70b13e5 0x24bc6f749dd925e)))))))) (q (q (q (q (q (q (w 0x1a5e37a86969733 0x396a507c013141d 0x5c25d43e187c2 0x17ee3b685fa8977) (w 0x206a295c6730a55 0x19d45aa481b8dfa 0x2c616e80b096ab 0x5b2544c2291511)) (q (w 0x199410b4007800e 0x85e0f78bca82db 0x10f2164c4130591 0x250406f443d8032) (w 0x2eae31e8c2e81bf 0xf825dbc3951be9 0x113425d43e18cee 0x2f2e0828aae8977))) (q (q (w 0x85a0b6c6ef02d9 0xf741644bcd86d2 0x64632681908593 0x37621eec6731b29) (w 0x2a625edc4ab00ea 0x2adc3a34be1873e 0x1b5c3718366956f 0x10c45ed84349803)) (q (w 0x2fe44ec4bdb8cba 0x304667186a697f3 0x1ab20b9c1730385 0x32d21e4c5c50792) (w 0x1ab62f386610d52 0xd8260dc32b17b5 0x21ea614c6d90dce 0xc7444f4c2f8c9a)))) (q (q (q (w 0x8ec1df8d730dce 0x310e3208904913f 0x8c2439c13f10e5 0x162402742318096) (w 0xedc4064c478af6 0x21ac2c688349897 0x313e00e80130032 0xd8e0f181e106c5)) (q (w 0x742067c8e3019d 0x195447d4c558482 0x1c560f6871498af 0x3186045811d033d) (w 0x35aa632c0ab038d 0x342634c5770b06 0x2ac0e38c6b891e 0xaac14f86bc98df))) (q (q (w 0xf443b283d6853f 0x15ec2c489308ecb 0x32a625586b4990b 0x331e2bd85890bbd) (w 0x332e2f382071555 0x1f4a666c1ff1a95 0x2832667c38b0722 0x7de0fb8bd507ee)) (q (w 0x2e842668b89100d 0xc341994a0d8a1a 0x42e0858aae99c3 0x1442557c53f05a1) (w 0x338e099835300aa 0xf8a673ce171055 0xffc22a801b003e 0xfbc4cd4cf98806))))) (q (q (q (q (w 0xff24cdc439086e 0x7a40024d018fea 0x26845f3400583de 0xc2c00249a18cca) (w 0xe7c4d44005925e 0x5d60ba801e97cf 0x341622184470b8d 0x1432037c4b500dd)) (q (w 0x2d342854d07899a 0x1de43ca8102969b 0x4bc5d04795925e 0xac198412f8efe) (w 0x133c3114d098f2a 0xca4267850c8c47 0x86c52643298f2a 0x1eae09d87aa9a27))) (q (q (w 0x345e08481171085 0x2ff268cc52d1201 0xefc21f4bfd8266 0x3cc07c87849a6b) (w 0x1dc12f4ccf999e 0x2c3e3418b0e9a6f 0x312a69ec30b175d 0x3e45ea4d418e16)) (q (w 0xef44d488a097ab 0x203448f8b8d073e 0xc9438388a91896 0x312e1c88c189153) (w 0x35a26a4c74115ed 0x2cbc2884d4b8446 0x1ba41af4b2f833a 0x4c46a546db8db6)))) (q (q (q (w 0x17be07885ee9a97 0x386a6a8c1310a21 0x7f419f4d598952 0x34e646b8d389abb) (w 0x79422a84d30dd5 0xda40534d5f83c6 0x1b8c5e187469acb 0x350448a4747867a)) (q (w 0x7c41fb85f69787 0x16246eb4d6f8cae 0x46419e457b8af6 0x35f637b89be9af7) (w 0x17141d24d818af6 0xd4c0928131112e 0x88c1b688c30616 0xe9465e8900874b))) (q (q (w 0x1c1c4b286dd0dee 0x350448a88e9101a 0x9fc4618a1d1b02 0x360603b885a874b) (w 0x2dda6cac45507cd 0x88c4bd4dab81e2 0x30c60f78c3112f7 0x1f8e3ca87e31c45)) (q (w 0x36be25485670bb5 0x179658a824d0bc9 0x1a846dcc4b10d69 0x97c11882589b7b) (w 0xf4c1de888a8463 0x1c9c55b4dbf8392 0x35f66be85890dee 0x377a6e8c37113e1)))))) (q (q (q (q (q (w 0x1d8c3508b1b0a12 0x32643ca4dd58446 0x318c1858bfd0446 0x1e526edc22315d2) (w 0x33941e94ddf8c46 0x379e3b18ce58d42 0x1d026f5c5d70b36 0xba444586b70b8a)) (q (w 0x19046f58dbf0392 0x311c406870711da 0x26fc43686830aa2 0x229c50e8cdf13b2) (w 0xba44fd47418dee 0xef43b186a10d6e 0x36fe2a88a6e988f 0x311c4448a1d1bcd))) (q (q (w 0x276434181c91b7e 0x36fe37b87270e92 0x1d8c6a585c510cd 0x1af443e86a10b9e) (w 0x203417487070d6e 0x350450e887107a6 0x99c6df8cc7189e 0x1d242c689d90d06)) (q (w 0x226a627c6f70e4e 0x22240d88a1d1baa 0x311c2cd8501111e 0x175c2cd85a306ee) (w 0x1d242a889d90d06 0x1d0432d86f70e4e 0x58c59141b19afa 0x1d040d8837786da)))) (q (q (q (w 0x196c62741b19afa 0xddc0d88d7d0e82 0x27420d8cd7d0e82 0x90c6b943778282) (w 0x2c8e64788aa8e83 0x2032623c11909fd 0x1c1c48a889717ce 0x2c544b28d4113f6)) (q (w 0x258c34e81ef0566 0x11d447483a50d06 0x1c9c3a4857b13b2 0x24025f3c1b10dee) (w 0x11d434e82b71af6 0x1bdc393874913b2 0x6c45f383a50362 0xadc1b68bc2856f))) (q (q (w 0x1bdc39387490af6 0x32f20d8c1b111d2 0xade37b81190e8e 0x17240d8c76d0361) (w 0x1b8460f84fe874b 0x44c5b1819f1a4a 0x23b22bdc58d0dee 0x4a4097458d8d52)) (q (w 0xc7449b41299742 0x4be38783b506c2 0x2ef23a3c07b02bd 0x113a3a4c07507ee) (w 0x174a227cd450c46 0x143a2b3c4ad0ace 0xc6449b4bc3899e 0x18142f3866c97cf))))) (q (q (q (q (w 0xfac34181e70c12 0x1dc5ad86bd04be 0x186c1424b5b85ee 0x1df435e883104a2) (w 0x10c403a807108c2 0x1b14267850314fe 0xe7c49b4c1f8b42 0x5040974c4f86a2)) (q (w 0x32f63bc87f4825f 0x2224426830513f5 0x6443581c9039a 0x2b44231801d0026) (w 0x2ba22bdc3a50af6 0x12c42e9818d0312 0x1db42bd4cc795a2 0x349608b88448af7))) (q (q (w 0x1e8428580530269 0x1f6c364830f134a 0x6340c485570666 0x14e49785670392) (w 0x2ba23edc02b0f29 0x102c5064d099a12 0x1ef63de8794941b 0x1a9c2588ce70ba5)) (q (w 0x102c11787c91072 0x15416384cd0822 0x14344d2851106a2 0x92c39881311ad2) (w 0x15ec17885eb125e 0x19d402947c9874a 0x1b24285840b1056 0x6242b3892f0666)))) (q (q (q (w 0x12c42e98557031a 0x17240ab842a80a7 0x2b4402983a50857 0x1f242bd85eb0e62) (w 0x337c668887080a7 0x2132029c7c900a6 0x640ef81e11b8a 0x10aa2abc01d0026)) (q (w 0x14e02983a506d6 0x14c66888af08c5 0x113455d4053874a 0x159e0958e2c8857) (w 0x10dc218802907f9 0xe942d182f08af7 0x1fe46f9405380a6 0x159c5e142f18af6))) (w 0xfdc1f78df30efe 0xe9620889990862 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,144294180105450492389471091393669242175492),(3,88859811269310238687559699),(4,12282380438),(5,14966071328),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(28,120956816408709),(31,75264155684703894810968198),(32,73753035317191154599231637),(33,119989023840511190087385094),(39,981897982156013608),(41,9335011834545096630359),(49,126457663250575),(55,57179302404103),(57,1107989974220185766),(68,981897982156128310),(78,544965795038674966),(80,1135026966690889852),(81,47834259185671),(83,11274756136),(88,74357461319992923332534415),(89,927845989125062799),(93,31434137561511938664620039),(95,32038784983802034472189980),(96,623991905946860888497117528197),(100,9003074085041173471396),(102,222108194734179),(103,7674683293264038183052),(108,4464503924088960884743),(109,125906229543069),(110,75323526479942),(111,343025230999858851358525185149656688304167),(114,8191210140077483270291),(115,4464575966839121977352),(117,100067639189659),(128,761165517469425716),(133,990909026681462931),(134,959366236432547868),(141,99517144998021),(144,42041825443638678169279933591151755396),(148,14647138180723542056964),(151,1040432130109464721),(165,959367336615452819),(171,123159597981865),(177,1335350),(179,7010492418570975404177),(180,66498963696977144620163212),(181,57180980633668),(182,75264672216055957754904745),(185,8191340761509711290518),(186,75566055071188231870718099),(192,68726725247027),(194,1040435979809603753),(200,6678387956155306254428),(202,1040432131183132807),(204,67405731727066671241920652),(206,468430992404308006),(216,9335061424722827747415),(218,144295676237479092629783422816950273032236),(219,12819202210),(223,7010605008561659625614),(224,57180980633648),(232,102266259734690),(233,17181253794),(234,218259904036963),(235,224307217989731),(236,1126026365579485343),(237,216060880781411),(238,16913375373),(251,3837377661683833667589),(252,10773348923201055662084),(253,1134994527406293116),(264,810742502202318980),(265,1026919682631073957),(266,1026915284316102788),(267,3800484173536549052457),(270,309522188201282710365987504156),(274,2150190453584585897409895756611588),(278,262460819745340580137078677510),(279,10847144907794660253702),(280,5963285945831437142467741565132836),(282,792729753027379335),(290,981897982156111924),(291,1035923583082487942),(292,1035927981531652230),(305,468430991934488644),(306,468429893160902701),(307,16979255381),(310,68917036850263168278495260),(316,75566940523911518000242838),(318,980480549788283978516755890204),(319,16980418733),(321,99515802632276),(322,110620697459888932457660457),(323,37480611392548597035008028),(327,66497930602750022377513108),(330,999898081644691508),(332,99516742271076),(333,105014904504479),(335,57179973722149),(337,139100369002644),(338,990904629574475924),(340,76170886956420413016080517),(347,9445872501803636588725),(353,140752789995550),(356,262470492369517728868474404903),(358,252231819058339855),(361,1035927981732978822),(373,563003834994483255),(376,144297005566904261862805316873531551170626),(394,140749569335348),(401,120956816334981),(403,123707206156436),(404,1906761929699527271409430762143748),(405,32039855016569794759639046),(411,468427688969830405),(414,12148048020),(417,2150175607069896720337864199553028),(418,136345952116821),(419,1153060604975792276),(427,8117535783463230546077),(429,15099961385),(430,104465886920854),(433,135252212474006),(434,1107989974220185750),(443,12282282143),(444,262474118076930293647676858374),(446,3837283092687923503141),(449,1153047960726446248),(450,105015844151461),(451,9076897086833086128283),(461,98967322140813),(462,16980361399),(466,17614380569795092138529380177107501111),(467,174826577117214),(468,463918596079673375),(469,12818235422),(470,454893802491289620),(473,1107986125593870486),(479,105015642783906),(480,999901932285042838),(481,999899734335545494),(484,1126035160665809055),(492,80273342496835),(493,1076464776828543126),(494,309517956186227376959327993862),(496,3689794720588882346055),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(508,15100879010),(509,4612109407376003186714),(510,11953940565911115702276),(514,116561924366468),(515,563007134804443172),(524,463918595878346759),(525,12027736550504854511622),(529,117661570228358),(530,126457663250566),(531,544992186539229222),(533,67707926365043374379090056),(542,8191129080782352785543),(543,1040435979809554582),(544,15053020595190753755202),(546,923326993851793540),(548,427889798859579414),(549,932334193106534532),(551,15089860038491833032708),(552,986377388634980484),(553,139103321890985),(554,119860593524899),(557,468425493705179204),(561,16979927202),(577,59380607868976),(599,563003284902903825),(604,92919404068999),(605,999912927401312391),(608,15034097808),(609,118208171507848),(621,1044934630963486856),(622,59243416400319521383055493),(626,4501446953482488004629),(653,3800308533151081603113),(655,391847256200241171),(657,463926292795285545),(661,37782953658532082238308398),(668,53332421533776),(669,1139536064949289014),(670,553975743273934884),(671,57179973738535),(672,1040457421158785193),(674,4464494902046164852741),(683,96768365977616),(684,2535563671855448907461402672087084),(691,14647106643980540108804),(697,2150173130585465956269840052797468),(698,16711442528),(701,97926828761958442332684358),(710,1076474121670148136),(714,1135030266232471708),(716,544969643463712790),(726,262472003637517751443241058334),(733,1139531116677685405),(751,981897982155915292),(754,36574064813484140019458089),(756,15436906723),(759,5192923322691123707918055683563561),(760,86321663098964),(765,16980541602),(766,468418346409451527),(767,82473305383045),(770,1062977070777794724),(773,131401304367238),(775,4501505510174121058354),(783,131407277514886),(785,51682885427219),(787,5071206587893929989214439466221718),(791,125906229469331),(793,4612100382582213353508),(824,2515281263158786803705049862651932),(829,468422195505823751),(830,68725584339004),(831,468430992873914404),(832,1126026915335233695),(841,13429788191944442740780),(843,9445872502353861918882),(846,130307430383788),(847,138554371571884),(851,1648378493358686254),(854,136904701681871),(855,131407076245678),(860,76171329691790631067287748),(877,116011228913830),(888,544992186538844167),(906,48851238468251133071118254148711137285),(907,31435797804513967284232200),(909,53331011903505),(913,140754400804918),(914,441397847553171511),(916,815208713937453141),(928,1040435979809603719),(930,9445872513899338244253),(931,82473305383047),(932,468429893093629957),(933,140754468831452),(934,139103590686940),(935,31435871654542306642804758),(936,9482725463602595774642),(937,9076870063034956439702),(942,1765445692438200350),(945,140753462083774),(946,1153060609204125858),(949,7047480494406002557076),(955,4021660454836207239213),(956,1751936540138848260),(957,8191210140077953040531),(958,1769950938648330244),(959,1787965337157812228),(960,1121526065091354820),(961,1751958533056086060),(962,1823994134176776196),(963,3318039),(964,1842008532686258180),(965,9076897086833690296498),(967,53331011903495),(968,1843359),(969,675621314946007108),(970,3099179116718851145732),(971,3252501),(972,104465886945415),(973,1008892638194090080),(975,3252503),(977,139104663568468),(978,3350807),(979,4501446951832683716645),(980,66497340275412816878534801),(981,127005875314835),(985,3318049),(986,10884056434532395089986),(988,3219749),(989,3252517),(990,31435650356648421466718214),(993,3252519),(994,9150296695278269636637),(995,136901278040116),(997,1769972931565568044),(998,1126035159524434015),(999,1783483730447679532),(1000,14352044320389790793794),(1001,1819512527466643500),(1002,1842030525603495980),(1004,14499618272979467206722),(1005,3099219652963989602310),(1006,1783483730447704105),(1007,9076843046385531273315),(1008,563003285440184340),(1009,11327819770381442509541805058016730126481459658758),(1011,6530615807243505139720),(1012,137455665397950),(1013,1116980128896811128),(1014,633892399334489989247419211817),(1016,6678505075586893078685),(1017,16980418722),(1019,3219781),(1020,3252549),(1021,3318085),(1023,14462706768234515324934),(1024,3252551),(1025,14942340130748496445506),(1026,1139548159779504309),(1027,14610298737421724516418),(1028,140748361293969),(1029,3837174995301750325265),(1030,1153060609338237118),(1031,74959230527719588487667767),(1032,1117015316825890936),(1033,68726724984891),(1034,8228085613826795593874),(1036,1107989974488637606),(1037,1044961021859897513),(1038,391858252256043027),(1039,2109623162728739484342333489594372),(1040,3187055),(1041,80273342496875),(1042,756685010740740136),(1044,119688268305299409180672066),(1045,2515291169097210980392989583048770),(1046,1157518019946799189),(1047,1026900988382969956),(1050,954843394345042004),(1053,1134987379439861884),(1054,963850593599782998),(1055,819735405523927094),(1056,1035908187637710950),(1057,1008886589873487968),(1058,810728206269186100),(1061,15906668685),(1062,657604719426961424),(1066,1153060604975915181),(1072,1135000024628928636),(1076,604184865318429938479120285828),(1081,810735354235617332),(1088,824256599887724694),(1091,136354475966551),(1096,711649014467035166),(1103,8560329682332012585122),(1106,17181196433),(1108,5192923331156630202151355097194537),(1110,9445872502903752286414),(1112,1013431426018943123),(1113,468427692124217361),(1115,4563738641),(1116,16712106216),(1118,9445872501804106162344),(1120,8117526774613701460102),(1122,137455665529022),(1124,16980492471),(1126,53332018831392),(1127,563016480653590596),(1129,16711983273),(1130,563007134804353069),(1132,70126110063686956488917124),(1137,102266460979345),(1144,5922721126019670882801484392628228),(1149,32644834507256671550906388),(1156,1139547611298848937),(1159,9003042556542897651821),(1166,131407545172048),(1170,1013414931666845844),(1172,53332622934095),(1174,17613609731753707957505723450309787652),(1175,67),(1176,1117012568181407864),(1177,1008893737839919200),(1178,887309742778802308),(1179,104466088214673),(1180,1116993323036344440),(1181,16980582632),(1183,1116972980930379896),(1185,614084758006465189480156528760),(1191,1044961018638082117),(1198,1026941673467609245),(1204,74357424408477183532851350),(1209,55531042127892),(1213,262474724200294772173705748521),(1217,75566940559948561356415126),(1219,468422194566078471),(1221,56631157776466),(1222,436896998114320454),(1223,1035927977974374454),(1224,711654512695975969),(1225,51682885672982),(1226,779213455781740692),(1227,563009333223923780),(1228,468430991934283783),(1229,144297005587169337887797071298041693143044),(1230,108313439240333),(1231,56631157776406),(1232,9187577554022310420630),(1233,553976842785579030),(1234,51682885394454),(1235,262473513614020486333089488900),(1236,3210012722792375951391),(1237,1153060608667254997),(1238,50583374045204),(1239,134152566751389),(1240,83021986971678),(1241,3984965149814423986217),(1242,16577372308),(1243,981885336094474395),(1244,134702322122872),(1245,140749971931281),(1246,495453140528439366),(1247,16980541660),(1248,936835043887792261),(1249,87421510402190),(1250,117109263433768),(1251,468429892288561160),(1252,136901480038559),(1253,16980345013),(1254,544996034964226096),(1255,17247993976),(1256,100616455315606),(1257,468429892288667684),(1258,100617260621974),(1259,544965795038658580),(1260,140754468897004),(1261,102266461036706),(1262,1992383480595044417540),(1263,81919253839900),(1264,1081703210230344638482805066916429080836489220),(1265,96768567296159),(1266,116561051746388),(1267,1139548161053663325),(1268,756686656652083240),(1269,1121531005711491109),(1270,614092617205154558101236809894),(1271,1116974629257904180),(1272,262470492037476332793191841836),(1273,9224444015624163000482),(1274,134154714259603),(1275,25691887528330433782775813),(1276,1153060609606779061),(1277,17181311135),(1278,104465887019158),(1279,74356280534697629862477956),(1280,100616656642183),(1281,86321730314376),(1282,17614360195764928077432756408097587204),(1283,2150091416870212055037866559127574),(1284,68725181653069),(1285,2097335),(1286,262473817173825625727344754692),(1287,837764648178663557),(1288,4464566959640202780692),(1289,134152700993684),(1290,1153058410315161769),(1291,855784546259771542),(1292,6862963503626974257287),(1293,563007134938996821),(1294,139103590408354),(1295,1044937379474096264),(1296,140754468700269),(1297,89162190343223924555874370),(1298,77380587633872726356902050),(1299,140754401173628),(1300,968374537145335958),(1301,8120885333),(1302,64685205987628932890542096),(1303,1026937271662518356),(1304,1433767),(1305,108308875313222),(1306,1153060609338491102),(1307,32039670540121858879045636),(1308,16980385968),(1309,1040433780048076967),(1310,50583374045252),(1311,37480611392548597034950684),(1312,3615931166055868063782),(1313,270246767659229220),(1314,11990861078954968186946),(1315,69823804902881143901438114),(1316,1116994974048518160),(1317,9003056068993060732965),(1318,279253966913970214),(1319,3984965149813551693844),(1320,3984965149814021595204),(1321,75566866777478066511241399),(1322,31435797804513967284232230),(1323,549493036447842323),(1324,1648378493358686257),(1325,609136625549358428175966994566),(1326,436895898602479645),(1327,743124728398888980),(1328,454917442998018089),(1329,123314344747336099095494722),(1330,1026920778988101686),(1331,51682885673030),(1332,6510313504),(1333,138000387637410),(1334,55531511914578),(1335,14966071388),(1336,3394583746320766631956),(1337,136901412257846),(1338,1026919676791791668),(1339,1108019661034135718),(1340,4464503913093844607007),(1341,134152700993700),(1342,100615985463432),(1343,53331011903496),(1344,12752068753),(1345,1099004215442186413),(1346,55531511914516),(1347,57181114777668),(1348,3837386668883222863919),(1349,563009333223923732),(1350,554002134774620228),(1351,68725651431484),(1352,55531042111558),(1353,990912328638914717),(1354,3136252768095167610900),(1355,270246767659229204),(1356,463904850171043881),(1357,436895898602676292),(1358,436895898602283028),(1359,76168082578372321199407124),(1360,436900846605959197),(1361,9224480053219691053215),(1362,1153060609338491070),(1363,252231819259592726),(1364,3210048751589394792470),(1365,8560320698775009263749),(1366,1126030763625996447),(1367,33249297322491692162867214),(1368,7674638263315883761806),(1369,4612100382582213353492),(1370,75566940623001156706558099),(1371,9445872513900345065676),(1372,1108016365116547231),(1373,67707446749697457930748040),(1374,136905708437736),(1375,113260906021007),(1376,9933226007),(1377,3136216739298148761629),(1378,4612068855185597153309),(1379,131407076245671),(1380,9076798001593164652694),(1381,68727664844892),(1382,14966907031),(1383,68727664451629),(1384,6510329888),(1385,6510329948),(1386,68725987065941),(1387,10067542025),(1388,563017030140862524),(1389,53332488675359),(1390,136354743648361),(1391,68725987065885),(1392,563005484463202345),(1393,16710811732),(1394,9003056068993060806820),(1395,9150233644883486949407),(1396,544968543952085012),(1397,562997787881611284),(1398,562997787881807901),(1399,113260906135695),(1400,1843383),(1401,74960079208566763698167890),(1402,495453140528291910),(1403,4058752127208035762198),(1404,125906632220841),(1405,8412724196295184293984),(1406,92367097372725),(1407,57179302404104),(1408,125355600846953),(1409,1121523316177813670),(1410,990887036314615953),(1411,1026943868463816800),(1412,468429892288282644),(1413,125906229543060),(1414,137455464095903),(1415,9003042556540749717573),(1416,633901769136772302178475221033),(1417,1099003665954807976),(1418,486445391383175204),(1419,810740300024455220),(1420,16577372324),(1421,4058752127206894788649),(1422,454917444138868777),(1423,463926292661051433),(1424,436896998315253789),(1425,16375898164),(1426,131407076245681),(1427,68727664844860),(1428,9076870067985173766183),(1429,9076838540034976899143),(1430,563007134804508708),(1431,609121814252163785768116609094),(1432,12148048029),(1433,66527366406229),(1434,57179168186376),(1435,1035926876180766772),(1436,604186074354943536044875063464),(1437,9445872511700381974702),(1438,71938096822548198350643345),(1439,8228175710559159967784),(1440,3837386685926659637270),(1441,9224227823600260079773),(1442,12282380454),(1443,12147826821),(1444,12147007509),(1445,1843390),(1446,232759024547737348828047777796),(1447,56630687973398),(1448,15235195044),(1449,67101803230257777141325974),(1450,33551491928950896100589612),(1451,2213861519564692889641),(1452,74961518099658103785185400),(1453,5030641765661987278077701222899729),(1454,8781690634858913120422),(1455,9445859000898815402159),(1456,73752924623199418436657316),(1457,1067478470777610388),(1458,1004404982089474194),(1459,495453140528324646),(1460,954842291477291049),(1461,118210252169382),(1462,9261364524271848161428),(1463,1031423832416747653),(1464,1040435979809628310),(1465,963870386419851397),(1466,3837174995301750325255),(1467,9445872501804105965716),(1468,56631627538470),(1469,1099004215307944109),(1470,12282405014),(1471,1134986279256465449),(1472,1556529),(1473,792725353370058887),(1474,1026899886588960809),(1475,120410953269398),(1476,6778675277),(1477,136354542321748),(1478,1116992775226073129),(1479,1116992766971650089),(1480,12282380447),(1481,12282405023),(1482,9297978755151536250903),(1483,9261364533069014925476),(1484,1918587497101152796676),(1485,55314960938444228576444456),(1486,1135032458745126981),(1487,125355601207437),(1488,14647138180723541983236),(1489,122407650373614628820762655),(1490,824251100920053800),(1491,824257697989820468),(1492,66527701630993),(1493,60480052568151),(1494,2097311),(1495,3726512549656854413353),(1496,4949452701289053749914950640992326),(1497,4612140914978859687977),(1498,134152566751365),(1499,562996686424023069),(1500,8412706189046654935188),(1501,4612172464368527310884),(1502,57181114761224),(1503,743151119899574340),(1504,6678189784575616131140),(1506,130307430523045),(1507,9076766473646993752159),(1508,1153060609338359998),(1509,120956950651027),(1510,463926290647785513),(1511,262474118076966323544475885574),(1512,15053020599039849799746),(1513,495453140394049613),(1514,3726494533608875991045),(1515,436899197338517535),(1516,436899193781739549),(1517,2150158270770784766324540019195910),(1518,7181500464),(1519,55531511930965),(1520,860244157368016937),(1521,136354743525417),(1522,53332421550148),(1523,855783447016521873),(1524,139104194715838),(1525,9150589481488167305336),(1526,77380587624864426650747000),(1527,86321730297989),(1528,5030587284512900145911517152313464),(1529,16980304031),(1530,1026918033095172228),(1531,3837386691973973729321),(1532,1153060609606975693),(1533,1022438075987951764),(1534,3209985700644520271879),(1535,139104731513022),(1536,1130507972356915350),(1537,12282364063),(1538,274752016621166630),(1539,7181500496),(1540,495453140528414807),(1541,66498963696977144620138636),(1542,563007134804754500),(1543,16912310332),(1544,33551602663459632861003820),(1545,37782916774036839080493084),(1546,1499312),(1547,17614096554156082120650568836170743836),(1548,3910993503941141299230),(1549,2150158272886700107562519682498566),(1550,17181311039),(1551,2109610787862593411022867629883433),(1552,8389484636),(1553,68725651243067),(1554,68725651234845),(1555,1126030763626258622),(1556,124807321936022),(1557,16980541676),(1558,3984965149810598518789),(1559,1026906485068472348),(1560,31435871794153895091413033),(1561,252231818991230998),(1562,2066283061726054572070),(1563,76170739341910684661153820),(1564,68725651152941),(1565,1026940575633997924),(1566,4612172464368527310916),(1567,468430992672219143),(1568,468430992873758767),(1569,1035926878462746676),(1570,1135029716073283614),(1571,9003002017000365523125),(1572,486445941273698372),(1573,32038858784289677948207133),(1574,468429892825489444),(1575,56221028010212874504257558),(1576,134702322122836),(1577,16980476124),(1578,8523233532201361793186),(1579,36573990994956806045114388),(1580,54432000286740),(1581,4612172464368527114300),(1582,468427692862652424),(1583,10846928735012546469897),(1584,990909026547146885),(1585,3837174991453258162181),(1586,8191286718314182787217),(1587,968378385771700374),(1588,9335065932723455115348),(1589,8228180198764080906376),(1590,262472306053458110236139733022),(1591,62568921720526025079791752),(1592,2150187984959095415146879673450502),(1593,68725651497020),(1594,981902380337037398),(1595,1108016365452378302),(1596,50583642480708),(1597,117110270763165),(1598,31435871591491361164263432),(1599,9076798001593164415123),(1600,1004420928631373854),(1601,118209782366367),(1602,9335169515514951745656),(1603,110620697459888932323196974),(1604,563007134804607024),(1605,9224480044422792798398),(1606,463922444504588319),(1607,16376045731),(1608,9076798001593969074199),(1609,9297978721614351212598),(1610,4612154448320481894468),(1611,1153038058476781584),(1612,391843957598109715),(1613,68726725247067),(1614,9445859000901500125390),(1615,1648378493358686247),(1616,990904628500660369),(1617,110620808023233943598080039),(1618,563007134804754509),(1619,468418345805676589),(1620,60480388137037),(1621,3800281511003225767943),(1622,468430992672694351),(1623,9076870068535266394247),(1624,436893149621911583),(1625,4990022465304342219277384483831846),(1626,1121527164670107874),(1627,981886983952621719),(1628,563003286044188752),(1629,2039991),(1630,1463706163987136516),(1631,2039998),(1632,59380608016432),(1633,1139534412930891924),(1634,756692158707171368),(1635,4464548966682304356381),(1636,123706333118504),(1637,8560329707623531487365),(1638,70126220757664396852920453),(1639,262463237855265752723526688774),(1640,2072759),(1641,131404995559591),(1642,139104731644094),(1643,486445940870610961),(1644,122602056810576),(1645,6913015887),(1646,436896998315450399),(1647,16980287645),(1648,270248416993779732),(1649,3468379729814993911815),(1650,1153052908997935208),(1652,436899747228942367),(1653,53332488224785),(1654,53332488200209),(1655,9335178535359059730605),(1656,53332622434321),(1657,2072766),(1658,53332622417937),(1659,12752101521),(1660,1031444175731146949),(1661,136900472651816),(1662,1153058410180960485),(1663,1153060609203880109),(1664,14315123807345938309124),(1665,468429893161099300),(1666,1008928926440464542),(1667,51683154124822),(1668,20106277307223291023086497530160234502),(1669,6087988553658181394524),(1670,59380540940324),(1671,52232909922324),(1672,436899746758762513),(1673,2287648496959244066857),(1674,75566940623003906559590578),(1675,1008923424519667808),(1676,117110068740148),(1677,436899747228540957),(1678,549493036112338997),(1679,125906229469332),(1680,999908531435200647),(1681,1153052361591742654),(1682,7859123705256610938932),(1683,68725986533393),(1684,16980582590),(1685,4611938249146934468628),(1686,92918800089233),(1687,136901345820820),(1688,1076417492459208774),(1689,74357719556396108056346774),(1690,1040432130780577942),(1691,3837174995301750308881),(1692,9445872512798752678008),(1693,4612230984222426505236),(1694,3726512549656988655657),(1695,5111771404078734273024585582575749),(1696,140754468593847),(1697,53332152680479),(1698,6308945987),(1699,120958427046042),(1700,633892402507334491669111816214),(1702,130299107868720),(1703,123709958095056),(1704,423386198426705951),(1705,10067443733),(1706,752158319288533062),(1707,12282282134),(1708,468429893093924934),(1709,117110136520868),(1710,1098977826827509929),(1711,75566940622994009411387555),(1712,563009333559263261),(1713,59380607868999),(1714,92362802389045),(1715,544996034964373574),(1716,3468379729814993813526),(1717,981901280825409620),(1718,53332152672285),(1719,55531914207237),(1720,1499185),(1722,15100870713),(1723,1071984270166999238),(1724,86321730224261),(1727,15089819494550180372486),(1728,1008885487810977801),(1729,93547249921231250682651869442343363789887678389043206),(1730,436900846270406673),(1731,73752924623204367514050724),(1732,73752924623204365970473093),(1733,2150175605558518084890695901233196),(1734,1837536825943253050),(1735,4612100380382988746797),(1736,16040902799),(1737,3210102794784923336711),(1738,65894242622850078675615876),(1739,86321998757981),(1740,486445391383273513),(1741,117108525678728),(1742,688320656035441644330211852306),(1743,544991085618315332),(1744,53332622811168),(1745,14295670962),(1746,14295171158),(1747,147019596890410258641206522568857549652012),(1748,1116979029250982008),(1749,9445872501804105965589),(1750,563007134804705316),(1751,53331481591837),(1752,75566940595959759276490774),(1753,436900846605951005),(1754,252559716987521837668862312452),(1755,262463237744553761983627837444),(1756,60480388137057),(1757,468430992672342023),(1758,131398888128609),(1760,17181425713),(1761,8412679160296561352741),(1763,16712007861),(1764,563003285574426644),(1765,1134986279256858705),(1766,815218059786289237),(1767,2150158272886700134584118252052486),(1768,463021614547717266309927780396),(1769,60480119644208),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,164713947642983036355234842751035863539740),(1774,468427693399597124),(1775,232759024621528827622867386372),(1776,3726494533608876089364),(1777,118211661512887),(1778,16616688734915021052845882554951286790),(1780,51682885648463),(1782,8560329705974398263431),(1784,31434691058417988664606756),(1785,119687567288493311217205314),(1786,4612068857384821760029),(1791,563006585048571945),(1792,495453140528382039),(1793,563003286044237904),(1794,6678284371163511267413),(1795,562982392772861988),(1798,17613609726801645310645872814238875652),(1799,68726725271643),(1800,68726724976693),(1801,20771378196846996932004104412875571244),(1802,60480119504941),(1804,4501284810151336255514),(1806,563017031013433421),(1808,57177759080465),(1809,3837174995301750185989),(1810,122601385664534),(1811,7181320242),(1812,468418345939894319),(1813,1441951),(1815,468430992672546863),(1816,14290539747243178506192709895837499396),(1817,125906363785364),(1820,792726454290939941),(1828,262474119626695511910847709250),(1829,123159665344633),(1830,123159664599125),(1833,168797668231353642107220548741203415629852),(1834,136353804877921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e343be84cf1039 0x10c421b802900f2 0x1e649784111332 0x34223c6c0f315d1) (w 0x131428647c98616 0x14e32c8052903b 0x12f423584670c01 0x6c629681b088cf)) (q (w 0x6c2457c4d31525 0x14b402988c308c6 0x1d8c2cd8d5080a7 0x18720d8c6a10c2a) (w 0x1442549caf7069a 0x1c3c0394a0d941a 0x35c3ca40738476 0x25f46cc890a9787))) (q (q (w 0x25f2673c8f312ea 0x14c4ba88f30a46 0x1cc44e745238a5e 0x1a0c0298ce69a13) (w 0x37846678bae99cf 0x26ac6a08c849a97 0x148c297891f19ce 0x34e2291c0531a12)) (q (w 0x148e297852300a6 0xade15b85891179 0x148e0298d090a45 0x148c45482b71215) (w 0x342215bc05311e6 0xade29782b700a6 0x325224bc4970d5d 0x1642291c64f07e6)))) (q (q (q (w 0x11a42ee85898a96 0x11a6069819f032e 0x12c44b3877107a5 0x2f7460382e9076e) (w 0x25c22eec91b0cb2 0x12c460348a99366 0x25c60a48b7c917b 0x26024d5c52912b5)) (q (w 0x222eec9ab0bba 0x12640e349ab8daa 0x19d432486189367 0x13142904bdd8cee) (w 0x19dc33a8d66990b 0x339e295873c992b 0x2934684c21b1c19 0x1e526b3c7211a73))) (q (q (w 0x1dfc40388290aba 0x19746e94829925e 0x1204362850a9ae7 0x194435b4cad995a) (w 0x1b745a14d7b8d0a 0x113425f46d78dae 0x102c4cd4d7d888e 0x794375499b886e)) (q (w 0x99c47f4dbf83c6 0x99c3d14dc591fa 0x99c41a4dd592be 0x14c44af4de780a6) (w 0x37be13388ba9bd7 0x27b26fbc3f31891 0x31524f6c4090d42 0x31562f3863503c2))))) (q (q (q (q (w 0x239c4af865512ad 0x31d41338d6a9bf3 0x37ee1cb8c189ad7 0x98a457c57d115d) (w 0x10746bb42638c86 0x1a146f24dfd8d52 0x4044ef4e098d1a 0xa4c1834e0b91fe)) (q (w 0xe4c5ab4e0d851a 0xca66ef832896af 0x136418f814f01dd 0x20d41ab802081df) (w 0xd5e2a885610ad2 0x8763a1821d0e75 0x377e48982671221 0x2f4a70bc4b516b5))) (q (q (w 0x190c59744ad895a 0xa0c1a04b2f8822 0x2cba5e9c3170486 0x2f4c4a585a3062e) (w 0x1c144e4889314ee 0x14c44a386f3062e 0x198430349c995c6 0x56c666883494ef)) (q (w 0x26843d5889f028a 0x272445d866502da 0x1c1455e416d8a52 0x1a8434286b48ccb) (w 0x1bbc65a89490f57 0x24ec4a986650da2 0x197429889470962 0x282a0b6c16d11ca)))) (q (q (q (w 0x14aa0b6c16d0e32 0x309439f86658e3e 0x1c8433247198ad2 0x231424d8ac68ccb) (w 0x241ae86e30fd2 0x267a24dc16d076e 0x50444985a3024a 0x5b44a58149128a)) (q (w 0x5b629889470936 0x27c224dcb550d69 0x12d442d47e9994a 0x14c4a3489f8d76) (w 0x2be4334493b84ce 0x2686137827313b6 0x27262df85b90489 0x282e47f80531b89))) (q (q (w 0x2d7255ec267117d 0x2cea597c1e503c2 0x6723b4c7010ed2 0x1a843b18b5d8b36) (w 0x36fa3b1c4110c3a 0x231a268c4d10dee 0x148c35a8431129e 0x116a37bc1df0962)) (q (w 0x1acc2bd445b88be 0x1c9c26846b38d0a 0x253e3968d5e89a3 0x1a0c3048cf907fe) (w 0x77c0f18d5a97a7 0x134638484d0996b 0x38c226bc4d708a9 0x333618580f701fe)))))) (q (q (q (q (q (w 0x7e411586f106a5 0x22d43e787bb0efe 0x127c69946f191a2 0x2e1a699c7090932) (w 0x115600c8455084a 0x10a699cd33038d 0x12cc3c9404381ee 0x357e26584ea8f27)) (q (w 0x17046994dbf81ee 0x183422a839f1a67 0x132471789f088ab 0x386e46888b50d8a) (w 0x297427585611ca5 0xcd41b982a71c36 0xc2c46888b515d2 0x1e4c650884c9c3f))) (q (q (w 0x4c00e855109ce 0x314a716c0f10032 0x11e62c7819f08f2 0x2d42598cd9038d) (w 0x64009801d109a 0x170c44440b58522 0x1f6426483fa99b3 0x22d42eb81cf0f5e)) (q (w 0x17f41a943fb91a2 0x1ebc3be822b082a 0xfec53481cf0b9e 0x2e466c81c302c2) (w 0x38b423c88db016a 0x110c1cf830b116a 0x21ac07f80f701e2 0x115c3238e1f01fa)))) (q (q (q (w 0x4c41e89b108aa 0x2d64448019003a 0x2d41fdc52911ad 0x7441e85271186) (w 0x10da05ac0130032 0xef466a44558c8e 0x1a841ee88db0e12 0xba46e98ba915d2)) (q (w 0x24fc461826f0c8e 0x77c294852702ba 0x20f411588b503c2 0x4c00e884d1112) (w 0x1c943c144798032 0xfcc0fc8a370f6e 0x1e4c15383f507da 0x11543098ae9066a))) (q (q (w 0x24fc46186470966 0x57c294852700da 0xc2c468884d08f2 0x20f445382290456) (w 0x7400c80131362 0x2e4182855688f3 0x229c1158ccd08f2 0x22d405a8a99149a)) (q (w 0x2d41b583fa816b 0x4c00c801d107a 0x11e62928834816b 0x4c00e883d016a) (w 0x34ac01040b58032 0x309407986f08bfb 0x15a45748a431b1e 0x1bc61858bd5072a))))) (q (q (q (q (w 0x213403684b308a9 0x17c43c1cd2d02be 0x2de411486f110d6 0x229c29688c30822) (w 0x64009801d1862 0x191c02988db09be 0x4c00e87828de3 0x17c42fe47838032)) (q (w 0x64009801d01e2 0x1afc7178d668bfb 0x309439f8de50fa6 0xc2c46885691b1e) (w 0x2ba407980f90f0a 0x230a3c9c8b5072a 0x843c987b78a5a 0x191c00c8013003a))) (q (q (w 0x10443c1479391b6 0x2c6c1678c188f07 0x2a645ab8ddb0822 0x14b44618783104a) (w 0x1bc42fe879302fe 0x14c32388db1332 0x234400c8013003a 0x235a2fec4df0616)) (q (w 0x17f62fe86f18a5e 0x17f43c1c36b0de1 0x1b042678d828bfb 0x8a42088b4f0a22) (w 0x236c1a883531332 0x74297893f00a6 0x234445a80190026 0x17f409287830616)))) (q (q (q (w 0x21323c9c637016a 0x1044182806d15fe 0x88c4538271143e 0x4c00e864706a6) (w 0xa5c0f081df0032 0x4943c187930de2 0xa5e05a830b0bfa 0x2f7c46386ef1171)) (q (w 0x236c29888c30ac2 0xef43b146f184ce 0x1bc431b876f0446 0x7400c8013104a) (w 0x222405a82971176 0x2f7c50a88c68de3 0x230c2b087010ede 0x1d8e13388db0a62))) (q (q (w 0x1bc23c1ca1b105d 0xa5c45d80b50ec6 0xa5c45d8b3311ae 0x2cd442640b5816a) (w 0x4c00e806d0106 0x14a441e42978032 0x64009801d0752 0x14bc41a43a9816a)) (q (w 0x4c00e83a90de3 0x104457b43a98032 0xd4c1cf81b10ec7 0xc2c45f813114f2) (w 0x20d4292836b0c8e 0x6c600c801d0026 0x6400e801308f1 0x22e62d1899e8f27))))))) (q (q (q (q (q (q (w 0x22fc09887711186 0x24fc05a81b10f26 0x6400e80130752 0x174c0d685da8f27) (w 0x2f5c0d185469437 0x2f4470d871f0b3e 0x363c3ea8a1b1412 0xc2c46888b50ac2)) (q (w 0xe8c1d0836b0c82 0x151e21285208347 0x1c7c46d876d07ad 0xcac3098a371a3a) (w 0xa5c22a83f507da 0x155c13784b500da 0x1e4c46881e103be 0xd440968127149a))) (q (q (w 0x2a6445380b50616 0xea449f836b0c8e 0xa5e00c801d0026 0x1a84384876d1469) (w 0x230c6788dd30b36 0x13941ee46138a4e 0x185470486650862 0x236c35d8ba90c22)) (q (w 0xc1442684b50c26 0x4b4114829705d2 0xd4452688a7024e 0x2d418588b51532) (w 0x191c3c98b33107a 0x4c1d4893f06d6 0x230a14bc019003a 0x2ccc41e81a30a4e)))) (q (q (q (w 0xa5c1d4893f0f26 0x4c00c801d016a 0x236c3b68b3a816b 0xa5c1cf8709016a) (w 0x24fc3c98b33107a 0x64009801d0752 0x2d60b1860d0522 0x381446386fd1645)) (q (w 0x356c45d85271186 0x236c0f181df1156 0xa5e54784ea8347 0x22ec59981a31079) (w 0x77c05a88ab1ab6 0x6400e801303c6 0x22ac37c8b228347 0x235c3798c8e8753))) (q (q (w 0x2d445583a90346 0x2ffc1de8888816b 0x2c6a0d1c59b0b4a 0x2d420683dd8d46) (w 0x10c2272c1630c96 0x2854417863d07e6 0x14bc45d84e5114e 0x4c00e87010ede)) (q (w 0x2d420684a30032 0xba435189cc89cb 0x184e0f081df04de 0x1b430983dd1049) (w 0x139449f864708aa 0x128c00c8013003a 0xf760b180b5081a 0x16dc6a444558aea))))) (q (q (q (q (w 0x17f44448125077a 0x20d46ad88450362 0x1dc429388bf1666 0x230c0ef81e302c6) (w 0x24fc323840d07ba 0x2d400e801308aa 0x149c41e40b58032 0x7940ef8ae48363)) (q (w 0x4821eec6030d3e 0x7431a841d09ae 0x7940f080190026 0x234445a8a0c8243) (w 0x115615b8dee883b 0x235a26bc0b51081 0x746f382b7007e 0x7940f080190026))) (q (q (w 0x303446d403f8a02 0x10441fb88cb007e 0x144420e86c5106a 0x17ac327850d1326) (w 0xfe00c8013003a 0x6458186ad0845 0x107626b82b783c2 0x140400c8013003a)) (q (w 0x16de01f88c709cb 0x7940ef828b07b9 0x10e458782848517 0xa2c331882500ea) (w 0x201c4018ba1106e 0x14442e9840b0aca 0x267c28688cb099a 0x22d40f281df0e62)))) (q (q (q (w 0x20d437d84b111a2 0x16dc49f86590006 0x231c00c801d0026 0x379c46d403f807e) (w 0x742db893f007e 0x115201fc0190026 0x1e8c46b8909056e 0x4c00e8de704ce)) (q (w 0x22ea1eec5010032 0x20bc29784558a46 0x64009801d056e 0x232c1ee88db0a02) (w 0x284442242b7816a 0x74417882512ba 0x266a2dbc0190026 0x211405e836b03ee))) (q (q (w 0xba42db81570aae 0x22d441786850d7a 0x1964001883511a2 0x7de00c801d0026) (w 0x2ba418587370d95 0x2ec4422850707c2 0x7dc2f586fb01b6 0x155443587bd0be2)) (q (w 0x174c2a885690aca 0x1964001883515a2 0xf7446d82b7127e 0x4cc09580b51196) (w 0x4c0f1801d007e 0x58c25885c90032 0xfc23c883c807f 0x7de00c801d0026)))))) (q (q (q (q (q (w 0x1a542048a330c11 0x155e37a89be856f 0x16de2a8856111b6 0x17f625881f70ba6) (w 0x35fc30a8e1f1499 0x121c31a84411082 0x64009801d0d42 0x234445a81e503c2)) (q (w 0x314a309c36b0812 0x211430986b50d06 0x1344df86cd0df2 0x157c2a98bbd11b6) (w 0x15441f985231522 0x742fe882f0ba6 0x58c32c80190026 0x20f41fd81f70962))) (q (q (w 0x6400e8013007e 0x1c742b28aca807f 0x1c1c41887670fb2 0x222446586a7077a) (w 0x234445a85a3074a 0x1a84707859b02c6 0x1ad4162803f0912 0x1a14258864f0d7a)) (q (w 0xe96292883c83ef 0x64009801d03ee 0x64009801d105e 0x4c1d241f791b6) (w 0x108a1d2c019003a 0x14042cd80191366 0x18221fdc5a31112 0x1ad4354868319f2)))) (q (q (q (w 0x1a845e986b48bfb 0xfec0e38635093e 0x12c40f281e103be 0x168c44486fb0b36) (w 0x1134223894e87f7 0x77c35085fc8c27 0xd0a2fec6fb03ca 0x1d403884cf183e)) (q (w 0x18d420484370a1e 0xfec09286130bfa 0x2d44658663104a 0x78400c8013003a) (w 0x12c446888b503ca 0x7dc37d828b0c6e 0xfc2d18889077a 0x1c1c26b41f7874a))) (q (q (w 0x64009801d03ee 0x4c00e84d683ef 0xef43b4428b8032 0x14c1ee888911ae) (w 0xa4426888bf0b46 0x11540fbc03f03ee 0x236c2948abc8523 0x4c00e882f0522)) (q (w 0xa460fb88bb0032 0x132c5c480251bb1 0x234445a8a6d150a 0x13401f816b17ca) (w 0xfcc32784391522 0x64009801d105e 0xd0e25881f71176 0x201c40080b50835))))) (q (q (q (q (w 0x10e402683430abe 0xc5f28a9102d6 0x193c1f98291127e 0x64009801d105e) (w 0xfc25888d1116a 0x482148c1f71176 0x22ea090c635056e 0xade14881f70b6e)) (q (w 0x7940f081df0241 0x20ac35084d70dea 0xa442f584b1116a 0x6400e8013107a) (w 0x2d43ff412191b6 0x13426580250efa 0xfb421884e909de 0xadc00188b50242))) (q (q (w 0x7dc45d86590962 0x167c5f988888243 0x7840d1812083c3 0x1964001883d11b6) (w 0x7400981f71176 0x135a090c03f0032 0xc41e81210e1a 0x196400c801d0026)) (q (w 0x2112090c1f71176 0x6ac43580db0b32 0x78c00e8a1b0392 0x68e2ed80190026) (w 0x78e1f6868b132d 0xc46888b50b59 0x14821a1c65903c6 0x1d9c30f83a59362)))) (q (q (q (w 0x18241eec6cf0da6 0x1bdc1f58683077a 0x1224242816b0d6a 0x166c25881e503be) (w 0xc41e8291007e 0x24fc0fb88bb0cb2 0x222400c801d0026 0x1d9c30f852087f7)) (q (w 0x18241ee860488ab 0x2f9434183eb077a 0x22241fd83431c1e 0x20f409087090346) (w 0x7449f86590006 0x7940ef80190026 0xfc2cd81630962 0xadc14881f71176))) (q (q (w 0x484294841c8243 0xa4400c8013003a 0x1394515893e8243 0x22ec00c8013003a) (w 0x16b215bc29103ee 0xd0e46888b51c1e 0x1a0c30486d30749 0x158438481a30686)) (q (w 0xa442cd81e503be 0xfb41f582b7107a 0x10dc24284090872 0x4840b181f71176) (w 0x74009893f0cb2 0x58e01f84b10032 0x20ac3508b2f09ad 0x12140b188db03c2)))))))) (q (q (q (q (q (q (q (w 0x10e421b83ed0812 0x12c445a893f0cb2 0x17ac0fb88bb007e 0xadc41e81210522) (w 0x14a400c801d0026 0x4c00e82b7107a 0x155464d403f8032 0x58e487873a8243)) (q (w 0x15d20d1cafd18ad 0xfc3db41e1807e 0x79451588ba83cb 0x4c00c81e1127e) (w 0x7400981b1003a 0x4e01f88c30032 0x1b142a88a210be5 0x7740cf401d89de))) (q (q (w 0x6c62e18520807f 0x78a0f0c68b0e75 0xe141eb41e38ad6 0x149c6eb41e587a2) (w 0x12c465c883a83ef 0x1494357883519aa 0x5241ae8a170476 0x2bf41b5883f076e)) (q (w 0x16c46eb859b0e12 0x4c22884450896 0x174c1ab883a8523 0xdb441284b108c6) (w 0x21142cd8b7d107e 0x11142d88dd70522 0x4c22883e30896 0x14a449842918a2e)))) (q (q (q (w 0x1114228844b0522 0x347c61d42918026 0xa8c41d85610322 0xdac1b68845104a) (w 0x24fc6eb8835107e 0x149c292814902b2 0xf9414885210a52 0x1114228844b07ce)) (q (w 0x23ea148c7090026 0x20bc5bb82a381e2 0x1a0c41286f517c6 0x314c0e98845137e) (w 0x177c393876d13f2 0x15442b085631076 0x12c42cd82910ba6 0x112c2d88dd70a52))) (q (q (w 0x11e40098451088a 0x2ffc2b0883a856f 0x21121a1c39f1436 0xd44184830b1616) (w 0x56441a883f0686 0x12c429281491362 0x148409282910a02 0x4c1f383e5056e)) (q (w 0x114422581f70e12 0x296a0fbc013088a 0x1db445684630cde 0x375c41a85231076) (w 0x20bc29385250292 0x114422583e903ee 0xadc2908529088a 0x1c2400983e707ca))))) (q (q (q (q (w 0x15542d089f083ef 0x176c2ec82c50aca 0x14f2148c6b50d7a 0xade567839303ea) (w 0x13fa1a1c3bd1501 0x1bfc2a88569021a 0x30ec2a08824821b 0x190c327865d1082)) (q (w 0x111422583e308a2 0x40437843578026 0x7dc63a8357064a 0x4c22884450896) (w 0x168c5c98890874b 0x7dc63a84c71316 0x4c22884450896 0xfee2988dd687bb))) (q (q (w 0x14bc41a884107ba 0x4c225844508a2 0x1a143c08c3a87bb 0x158439d441d8d06) (w 0x1c741ee841d07f6 0xfa438283170dd6 0x20d437983e707c6 0x7dc2978d6b1076)) (q (w 0x4c225844508a2 0x15bc4ae85de87bb 0x296c330873b0aa2 0xf741f283e90e06) (w 0x35ac41d841d074a 0x7dc297883507c6 0x4c22884450896 0x198441783f3151a)))) (q (q (q (w 0xfa4381841d14b6 0xe941ab83e507c6 0x11440fb8d6b1076 0x20d4009844b088a) (w 0x306a1abc3dd0a5e 0x2d3c23cc1330256 0x208c4c585a10b3a 0x20fc20884c707b2)) (q (w 0x21041d2882507ba 0x31d4297883506ae 0x1144225844503ee 0x111422583fb0026) (w 0xfea1abc01308a2 0x4c22884450896 0x84434f8608874b 0xf1c6008aac87bb))) (q (q (w 0xa2441f86af048e 0x199c41283dd08f2 0x208c1f486ef0d72 0x4941ab83e307b2) (w 0x16842cd84110c1a 0x262c2d188910b3a 0x7dc63a84c704ce 0x4c22884450896)) (q (w 0x20ec3218783074a 0x112c0fb8c7504ce 0xe960098451088a 0x25cc2fc832f18b5) (w 0x211432783dd87e6 0x210420e84c706ae 0x31d4133883b074a 0xf8c225844503ee)))))) (q (q (q (q (q (w 0x1ae21fdc01308a2 0xfec61d86ef0cc2 0xf8c1f483a51082 0x112c0fb8c7504ce) (w 0xe960098451088a 0x21021fdc2af16c1 0x1bbc35c8661169e 0x99c26383e307d2)) (q (w 0x111422581f718ea 0xe961d2801308a2 0x20bc327868507b9 0x99c263883b074a) (w 0x111422581f718ea 0xd5c422801308a2 0x1ed411743578de2 0x8ec337422f8816))) (q (q (w 0x375a1d2c6350c56 0x11e62aa841d8a5a 0x1346258859d0ba5 0x20d423c852d1bae) (w 0x379c41d86590006 0x111422581f718ea 0xd5c49f801308a2 0x82c57e884488f3)) (q (w 0xbb429f81d104b2 0x1bac295872f057a 0x1c1c1848375104a 0xf8442086cb0cc6) (w 0x79c2bd84110a06 0x1bec35c86090ff2 0x1a0c34585a11be6 0x1cfc39d85d31876)))) (q (q (q (w 0xf6441183e91596 0xc41a83e707c6 0x31d46f3883b0cb2 0x1144222844b03ee) (w 0x11e41ab893f0026 0x159c41f44d78962 0x37741d2851107ee 0x27c442085cd0816)) (q (w 0xb145aa82910f9e 0x1ad435e8e110d42 0x1b3437d882f0d0a 0x177c56785f109fe) (w 0x15940868569108a 0xfa425884d70aa2 0xf941f183d91046 0x1964001883507ce))) (q (q (w 0x7dc63a8de71076 0x4c22884450896 0x107423c8357127e 0x31d432c8003106a) (w 0x1144222844b03ee 0x4361ab893f0026 0x104457e86631081 0x1fe40f3857b0662)) (q (w 0x37cc37d86b90c12 0x1a0c342868b1876 0xf6441183e90e86 0x1964001883507c6) (w 0x12c42e9810d0d86 0xd5c49f8de71076 0x111422581f718ea 0x38aa1f2c01308a2))))) (q (q (q (q (w 0xf9439a86bd05d2 0x12c42e985a31122 0x379c41d810d0cb2 0x7dc63a8357127e) (w 0x4c22884450896 0x19640018835083a 0x7dc63a8357127e 0x4c22884450896)) (q (w 0x30e4162821c87cb 0x87639a86b50d7a 0xaf4304820b0fe1 0x1a0c34286651876) (w 0x168c448821d0e86 0x12c42e9817f0b42 0x13fc2968dd70b2e 0xf9442286ff0232))) (q (q (w 0xf8c1ec882307d2 0x1964001883507ce 0x24fc6f3883b021a 0x112c0fb8c7506ae) (w 0xf960098451088a 0x37a21f4c6ff188d 0xb1414889f10b9a 0x17d435a86bd03ea)) (q (w 0x375c41784b10aca 0x208c27f852d0df6 0x1b0435f847907b2 0x20ec08687330e42) (w 0x15441f488451bce 0x1964001883507ca 0x7dc63a8357127e 0xf9c22884450896)))) (q (q (q (w 0x1072086c01307c6 0x43408980210ad2 0x20ec001883507ca 0xd5c49f8de70cb2) (w 0x112c22281f718ea 0x143a010c01308a2 0x1b04536410d8d82 0x13463841f78e76)) (q (w 0x12c45488bbd1ac6 0xa461f9855f0aa6 0xd5e08381151079 0xf6609d81451079) (w 0x20f21f1c56f1b99 0x20f21f2c07f00f6 0x188a20ec07d0102 0x13a2222c0071446))) (q (q (w 0x102c401445193a6 0x12a42b285da88f3 0x13961118aa689af 0x145e06984930195) (w 0x74229ec22306a5 0x521d9c3b3063a 0x15ae2c5857d0a2e 0x15d62c5857d0029)) (q (w 0x16c607180e9032d 0x34220bec54b02f9 0x281c1a845b7871a 0x17c62b48d1a8bbf) (w 0x17f6403882918e5 0x19c222cc45907f9 0x179c53b4613894a 0x100c26e463d8dde))))))) (q (q (q (q (q (q (w 0x110c22685968ccf 0x19c617280b68b2f 0x1ab60a3813d1089 0x3712378ca1d1019) (w 0x1bde486852f0a52 0x2a445de80710835 0x2112382c4b10cba 0x39a0a7c155029e)) (q (w 0x148c47e473380ee 0x1d7c59283ce8ed3 0x72c45288508ebf 0x22ac1de888d0bae) (w 0x15841de888d0b46 0x1bdc29788fd07a2 0x242c3e3890b0ede 0xc44684478191fe))) (q (q (w 0x242c29487808623 0x197417986bc8f03 0x1bbe3778cfc8f07 0x19c23c9c409170d) (w 0xc47e4671893e 0x1ed6293852d11fe 0xd4a3dbc5271415 0x1ef636484cb1a12)) (q (w 0x1c8417782f50fd1 0x2b2c35e86bf0e3e 0x103419542f58d0a 0x1fa661f8caa8f8f) (w 0x2892378c7090de1 0x1bc23ffc76d0e12 0xd6429046f18eda 0x339466a43598dd2)))) (q (q (q (w 0x10fe67b843e9047 0x106a415c3ed1535 0x106e2188439009a 0x1e044808c430f69) (w 0x128403c482f847a 0x349c428830501a2 0x23fc5058c43121a 0x92c0bf81230a4a)) (q (w 0x2414030800f002e 0x1e0411c88f7047a 0x19403e815f105e 0x132c26487c69083) (w 0x316427584ef0c36 0x2136231890c8f8f 0x277c62187c70ac2 0x22ac483815f01e2))) (q (q (w 0x19410c807d008e 0x20bc3c0823d120a 0x149447e47c79082 0x21063b6890c905f) (w 0x12e421e85c31c15 0x10f643783cd05fe 0x12c42ed85611081 0x49445c88fe9083)) (q (w 0x23f44ef815f0a4a 0x10f444681cb1082 0x1f41e6830510a2 0x1e046218905062a) (w 0x9bc10081b6887b 0x1f1c03e843d0796 0x236218ac8ab062a 0x3c38983150cd2))))) (q (q (q (q (w 0xc563c087c700fa 0x10f62f386631bd9 0x240c45585231099 0x196408088ff087a) (w 0x213618a88418f02 0x23fc435c1cb1a85 0x2364182843d10a2 0x1f43e3800f04ea)) (q (w 0x233c1fb8a0c9113 0x168c486850d0d8a 0x198c47f8a0b1206 0x223409288890a4a) (w 0x23f44ef84b902be 0x241c47c8315109a 0x1ed218ac07d0f02 0xc5448083f78cb2))) (q (q (w 0x19643c043158f02 0x282c693890c8973 0xc1421e8851109b 0x3c3c0827511b2) (w 0x10f618a87c700fa 0x15a41828e391775 0x213448688510d0a 0x210447e85251416)) (q (w 0x1e0421e86631206 0x12e418a87c700fa 0x1e043898668887b 0x6dc3cc88f69083) (w 0x210410084b100f2 0x2144182827504de 0x1f412588ab109a 0x241425c83150f8e)))) (q (q (q (w 0x10f63c088ff087a 0x51c0af85250245 0x2402091c00f002e 0x12e4091843d0f6a) (w 0xc540bf807d0f02 0xc562cd82948247 0x109221ec59f13e1 0xed4500823b1366)) (q (w 0x1cb464e479993a2 0x21062518cb08f8f 0x73a426c2e1016d 0x1d9a444c25d00ee) (w 0x101228ac5150a32 0x293a01ec03d08e6 0xd7a239c3f30d0a 0x146638587670dc6))) (q (q (w 0x1d0c35f87e91c11 0x190457480f30e7e 0x22461ca836b0616 0x2f6a456c47f1959) (w 0x6fa45ac4cd099e 0x322a0dfc8e3075e 0x361a1d7c423092a 0xefa463c6fd0416)) (q (w 0x652465c6fd1506 0x232c3a04195828a 0x2dc23a0c013062e 0x82467c0131196) (w 0x1d0446780e3176a 0x38e37e83171c66 0x1d06472826711cd 0x21da467ccf90c01)))))) (q (q (q (q (q (w 0x251447f8961158a 0x90c0338d5691a3 0x196432e88f291b3 0x2624562888291f7) (w 0x242a484c9511216 0xc47f47b58f6a 0x233a487c8fd1216 0x99c4af48cf8df6)) (q (w 0x90c6ab494f92a2 0x266e1f98a50932f 0x112e08481170895 0x26ce026804b1551) (w 0x1d1a34dc69b0e95 0xc6c0104747827e 0xcf437e820f0682 0xd4436480a293f3))) (q (q (w 0x280628f85670f0a 0x3452503c013036d 0x15546c54a098df6 0x285e6d085d70bb2) (w 0x1c7435f8d310ecd 0x28860b881c4943f 0x3502511c6ed1ba9 0x16046344a258eda)) (q (w 0x28ce3318cca8b03 0x27d21ecc14907b1 0xa3450749f58dfe 0x293e3678b12941f) (w 0x271a3dac5310f69 0x1c3c62a49c78ca6 0x199e08e866694ef 0x1d22540c3690e2d)))) (q (q (q (w 0x192458d47498cae 0x11461f984509507 0xe92094cd450251 0x18fc4bd43a58e1e) (w 0x161b480048c7f 0x2832358c6b10d65 0x24bc66646b39a8a 0xf7e1ef87bc92f7)) (q (w 0x385a10ecc070439 0x19745ad47bd8496 0x2a36323897e941b 0x206254dc65b11e9) (w 0x540104819877e 0x389c72486ca954f 0x150410288689553 0x23722a0c5e70dfa))) (q (q (w 0x38e32f88df01c6 0x21a638f85370e7d 0x96255ec2671291 0xdcc1a84ac5986a) (w 0x45419e4ae586ea 0x99c029894a95fb 0x78622f81e095ff 0xf3222fc5a30bb1)) (q (w 0x7444ce8b0b85fa 0x67c10584ff140e 0x257419e86e90632 0x1bfc08f89af02ae) (w 0xab43458c16823f 0x2c3e39f873b15ca 0x2c4e47a805311c9 0x2c6e16382cf0c39))))) (q (q (q (q (w 0x2c8e21b84590869 0x2582592c5bd02e5 0x14b429389531456 0x195e32b8716965f) (w 0x363238bcb9d0871 0xebc5234b3b86f6 0x2d6e5158988875f 0x41c41d4b618a62)) (q (w 0xc7c0044b71822a 0x1fc25d0c13b1713 0x1bbc4bb4bd1855e 0x2f5632e88f497a7) (w 0x102452d800f0809 0x1c0c1a484df14ce 0x11c42f38b5b0cc2 0x19842f3863d0c06))) (q (q (w 0x79c4f581ef12ee 0x2eb2202c8f516b6 0x18f63898471939e 0x57c174806d1501) (w 0x3c4092876f07ae 0x27ac5ce84ec93d7 0x354c19a49eb8bd6 0x179c5818a5b00b6)) (q (w 0x4944f589770cc2 0x101453389930812 0xd245ea88f5098e 0x25fc381830b1aca) (w 0x18f45ad440596b6 0x2d844b685a31146 0x27ea202c90d080a 0x18f638982e9139e)))) (q (q (q (w 0x219446d876f1011 0x2e5431e825d00ee 0xd245ea8b5b0a7a 0xc2c6b288f50446) (w 0x30da202c90d080a 0x29b431ec5510ac6 0x25b426386ef12ee 0x2d6c4bf840516c2)) (q (w 0x1c0e3b78b5a880b 0x44454f4405880a 0x2f540ce499381e2 0x101647a84050446) (w 0x10142d184711145 0x2d6c3898b6112da 0x10165ad876f0e46 0x289a391c1ed0f11))) (q (q (w 0x25fa202c405105a 0x1c0c321864f17a6 0x55a202cb5b080a 0x1c0e20289530a62) (w 0x254c0ab8b2f1311 0x30a381c703080a 0xef40e38b7f013e 0x17642cd85a31146)) (q (w 0x21946e581cd10ca 0x20ea04fc06d11ea 0x27c03f807b13ea 0x254c597896d02be) (w 0x27e3818885080a 0x27c061c52f1311 0x344204fc40512a6 0x313c44288651b96))))))))) (q (q (q (q (q (q (q (q (w 0xc644b688db0aa2 0x248447a830906da 0x254c37488c1062e 0xd040078125080a) (w 0x27c381840518a2 0x35b44514703965e 0x2cbc4b6870303f6 0x254c061809f110a)) (q (w 0x1244d9409f880a 0x290c66789d68093 0x11b405040c386d6 0x32c0e380d10b7a) (w 0x1ec41d41fb98de 0x4f441d45bd80fe 0x14b44b64703828e 0xf245e883cc905b))) (q (q (w 0x174c2d188a3077a 0x162c2be80a10962 0x1b7446d811f0aa2 0xcf437f89af0dc6) (w 0x4642928961013e 0x27fa04fc82d0b92 0x1bfe18b8115020e 0x21846e5862f0e2d)) (q (w 0x254c32c806d0106 0x2584381815f013e 0x80c04f8953080a 0x2cbc4b6462f867a) (w 0x14a44c4462f8c5e 0x10144b0862f0e2f 0x7ea317c09f12a6 0x228c18280a5077a)))) (q (q (q (w 0x29a40e681c910ca 0x44444285631076 0x454381852712da 0x2584317810710c2) (w 0x7ee04f8953080a 0x13ac26484cb0655 0x158c4b6462f89de 0x57c0888527110a)) (q (w 0x27c4a9840512c2 0x20ee18b8a28905b 0x10144b089711241 0x27e2430c09f12a6) (w 0x2834432807b16e2 0x1b45de8b9d0dfa 0x27c4a981fb11ea 0xfd44f049718962))) (q (q (w 0x221436484cb008e 0x264c5b885db09de 0x57c41680f10222 0x10144a084b112e2) (w 0x218447a836d0e26 0x27c4a981fb1536 0x2dbc31e8ad2905b 0x25840a38b710e06)) (q (w 0x4941a88309080a 0x218447a836d105a 0x25c604f895303f6 0x25c42cf85a5100d) (w 0x1b24189877f1056 0xd4445180230442 0x4940a1870306aa 0x25844a08985105a))))) (q (q (q (q (w 0x218447a836d080a 0x20ae04f895303f6 0xaac34480df04b1 0x27c425882f30f06) (w 0x6b42cf85a5119a 0x25044c283a30742 0x2a6c43088f506da 0x20ac04f895303f6)) (q (w 0x2843c9843081bf 0x258422b84a907da 0x2dc40af42ab880a 0x1b403b8865014a) (w 0x23d42428481086e 0x50c0e381fb1536 0x10144b080df1146 0x20ac1cf809f12a6))) (q (q (w 0x2b5a240c59b12da 0x10144b088a30286 0xd023c9c09f12a6 0x10dc20485210dd2) (w 0x7ec54d87090f26 0x254c20289610286 0x12c437e88a3013e 0x13245f28993173a)) (q (w 0x34cc15584810b5a 0x166c06f88a30286 0x10144b08941130a 0x27c4a981fb1536) (w 0x37e4b6882b073e 0x1d9c46382e50fe1 0x102429086e10dca 0x10e421b83eb173a)))) (q (q (q (w 0x4440b987930142 0x12c42e98563110a 0x31140a18d33038e 0x258438488db1146) (w 0x254c0fd8a9b080a 0x286415839f013e 0x18f44428be701b5 0x12c456885d30392)) (q (w 0x37c0508cf110ca 0x7ec46d882b073e 0x149c04f895312da 0x27c4a9840512c2) (w 0x254c20289610e2e 0x18ec624409f813e 0x37e66985148143 0x1ffc4818a7514a1))) (q (q (w 0x22ac34184751392 0x1544393852511fa 0x1db44df865913b2 0x169449441fb8f02) (w 0x12dc0e585da8557 0x174c3e686ba85cb 0x2ec42b489de8903 0x23f4258863b8ba6)) (q (w 0x1c4c3c0463d8822 0x241420483a48e2f 0x17d458a84370bc2 0x1af4350825304ae) (w 0x19442f584b10d6a 0x92c6ba8901171a 0x2432129c6850e2e 0x2e34129825799a2)))))) (q (q (q (q (q (w 0x149450542538e2e 0x1edc48643a59216 0x314a3c9c6f71216 0x1a0c1f984ef0aa2) (w 0x17dc38687de8f6f 0x864111824f120a 0x158c5cc83528f9b 0xfcc2fb84510d8e)) (q (w 0x29045aa870488a3 0x121c4038a371002 0x114412a85ed1ae6 0x241c34386890f6e) (w 0x1d245f2850111f2 0x367c20487cd00e2 0x1e4c4808bbd0962 0x95c47b83f304a6))) (q (q (w 0x2434337890b1416 0x194412586f70bd6 0x29446fb829088a3 0x241c3c9890108a2) (w 0xfcc505850111f2 0x1bdc485890d0ca2 0x242c4868a0b105e 0x358c28542918dee)) (q (w 0x17b61f58b2c88a3 0x14044878cc11a31 0x1e0438986850ca2 0x1ed448045f78522) (w 0x23f432885610def 0xa442fb88ff0a4a 0xa4434286511336 0x17dc47f852511fa)))) (q (q (q (w 0x1c1629287688bef 0x24023a4c6510f69 0x137c48787490e0a 0xa443c087130ca2) (w 0x23dc2b383528e0b 0x9343908c150fba 0x2eec565818103e2 0x1a1432888f9120e)) (q (w 0x149447f85f705d2 0x94c148870511fa 0x9546b18a7e8e93 0x1c842fa825593e2) (w 0x194447c89070d7e 0x4842fb82f305da 0xa443a485650d0a 0x86459e888c8ed3))) (q (q (w 0x6dc1a781310d56 0x22ac60a88f706a2 0xdcc1ba809103a2 0x2c9c05f819f06e2) (w 0x15a443789df0ed2 0xba448289071156 0xbdc42882f305da 0x23f429288ff0bee)) (q (w 0x154412982910e0a 0x1c1447e8d190e92 0x2de41278a7e84a7 0x23f429288ff0822) (w 0x19443da89010ac2 0xa4412986851a1a 0x1a142f28d7a86e7 0x1c841f78b5486eb))))) (q (q (q (q (w 0x23e41b98acb0e3e 0x1a1468681eb0142 0xa44129878106ea 0x1a9410f86188143) (w 0x94e2058c5c83d7 0xa460cd8477032d 0xdce221844d0b21 0x355a1bac2431089)) (q (w 0xbfc13745918476 0x2045d345e58476 0x2e9a2f2c5910bca 0x17962c885e503fe) (w 0x291c3558acd0ecd 0x1b8c373831d03a2 0x22ac2f283bf030a 0x6162c8823b0e1e))) (q (q (w 0x2372173c6ab05cd 0x9122c8c1850142 0x179637d8cf91b0e 0x17de0e88a6b14a5) (w 0x142c03a85a713b9 0x22d421a8bdb0a1e 0x21141f580d5130e 0x110c23e82a90d72)) (q (w 0x18b420482430846 0x1c3c47c89071aee 0x243c37d85e711ba 0x282c0c2834901c6) (w 0xaa638b890b11fe 0xaa431284950a31 0x108a154c5911206 0x2112154c2a911b2)))) (q (q (q (w 0x90c211cba71712 0x179c38782a90c6a 0x179224ac5911206 0x1cb453585a7841a) (w 0x49400445e59156 0x17dc18e84c51b62 0x1bec47f85a714ee 0x90424a85e51156)) (q (w 0x243c38782a90c6a 0x6141a4890b01c6 0x164448185e70e2e 0x134c2a484fe8b4f) (w 0x100c2f287670b4e 0x243c37d8495022e 0x6141a4890b01c6 0xaa431a82410e2e))) (q (q (w 0x164448185e70e1e 0x7244e0886e892b 0x24046788ad110a2 0x123c24e85b3111a) (w 0x58a2d3c59b0b8a 0x29ac27f820d0aa2 0x169c3b386e10e3a 0x108c37d88ab0806)) (q (w 0x90412184950896 0x1c3c45582a90c6a 0x243c2f38a0b121a 0x6141a4890b01c6) (w 0x58e2c889030e2e 0x1cb41228699119d 0x90c3108845156a 0x1aa437d85e70e1e))))))) (q (q (q (q (q (q (w 0x179c45585f71aae 0xd24071890f0df6 0x1aac2c88903030a 0x2e9c38b890b02c6) (w 0x13541ba83668483 0x1c3c5d382410dd2 0x164448180e3121e 0x1c5c0c283491216)) (q (w 0x1ad425886f68483 0x100c37d86010d06 0x9143108b44848b 0x243c35085e70dd2) (w 0x242c2c8890301c6 0x90438b81850692 0x1a0c6dc424582c6 0x8343da86091202))) (q (q (w 0x90420182450bee 0x1bec0b186a10d56 0x240c2f380e3121e 0x1c5c48588ab0b22) (w 0x1d9a071c1850692 0x27220b1c5210c52 0x1b5410681631b12 0x378c6ab8d350dc6)) (q (w 0x179c38788ab0012 0x61446e80a11206 0xdd20c2c0e30292 0x53c0048d57063e) (w 0x67a071c0e3030a 0xedc071414f93be 0x144267813481c7 0x11040ce898b0f4a)))) (q (q (q (w 0x187209ac4a90b9e 0x1cea0c2c2bf058a 0x6762b285d308ba 0x267c31e81251355) (w 0x24142a885611886 0x1404505890d01c6 0x2112120c7171216 0x90456942459406)) (q (w 0x33c215fc5a30553 0xb9218ac349062a 0x23f418a83678ac2 0xc5615f88ff0a4a) (w 0xc5442883051829 0x148437180de862b 0x5246f180091aae 0xc5406fc3b70e22))) (q (q (w 0xc5615f88ff0b36 0x23fc2928ad511f9 0x95e12b8315057e 0xa5215fcb811ba5) (w 0xd2429288fd0ac2 0x2de41658c5e852b 0x1fe42bd80a11756 0x172c6f984370f86)) (q (w 0xc1a488f9120e 0x24143238b3708b6 0x90438b890b01c6 0x2c14a424191fe) (w 0x91a005ca690482 0xf0c29080610f32 0x71c3888de306ba 0x54e0718153076a))))) (q (q (q (q (w 0x90612b888d14de 0x267c45684cd0269 0x23e448385d31316 0x241432382570692) (w 0x90447f800b01c6 0xbc209ac7171216 0x1c2c50f8acb03c2 0x4d42cd85cf0862)) (q (w 0x282c0018b37121a 0x23e4483824111fe 0x191c12b888d076a 0x38c48287171216) (w 0x173415441358016 0x54a005c00b026a 0x223400588ff0b86 0x38c62186f704ae))) (q (q (w 0x19b2005c7171216 0x38e3008609040e 0x1b141a98c910c35 0x367209ac6c9098a) (w 0x23c20a9c6c90996 0x1eec3bf822100e2 0x1c5c5c688f711f2 0x1ecc44442418016)) (q (w 0x2fc1cc82ed0fca 0x2e3447b8907180a 0x2b9212bc00b0e2e 0x88410d80bf1732) (w 0x343c1fa818704ae 0x241c63c859f10d2 0x15842e985db11ee 0x1c5c0058b8d0962)))) (q (q (q (w 0x7244d18b0e830f 0x241c2d68a1b0356 0x176c00588f711f2 0x1c843e542958ba6) (w 0x95c0e78ad90f5e 0x12c42b085db120e 0x132c07a84ea84af 0x95c61287d30f0a)) (q (w 0xbb421b807104a2 0x12142d283f505ee 0x61c14a816b0382 0x174c00188f9120e) (w 0x2c5c684b10ac2 0x1e0a07ac7171216 0x12c407a816b8d1a 0x61e37a81fa81eb))) (q (q (w 0x61c48681e301e9 0x2c5c050890f1206 0x2374485890111fa 0x104435340f58e2e) (w 0x200c3fc88370af6 0x61e2d0859d1be6 0x204c41b8ca31809 0x18ea0fdc9f11006)) (q (w 0x15442aa81fb0816 0x1ad416281870ba6 0x137c47c89070d7a 0x12c40b589030df6) (w 0x1c5c0058b8d11ee 0x1d43118cbc83f7 0x94c2d0857b0092 0xe6c0a742578816)))))) (q (q (q (q (q (w 0x2ef42f383eb0c12 0x9042bd8075166e 0x15a4403886f0ff2 0x188c2e985510aaa) (w 0x12c412b8903120e 0x23dc38b88dd171a 0xd520a7c8f90016 0xbb410d8dd3059e)) (q (w 0xf8428482eb0a56 0x37cc3fc857b0a06 0x1a0c12b814f0b3a 0x137c47c890703f6) (w 0x1c5c46e8b8d11ee 0x12c448186fb0016 0x11941f88a00829f 0x1f3c0c587d31bf6))) (q (q (w 0x168c390821d05da 0x174c39d87430d7a 0x53c2b2868b0bb6 0x23e448384b102d6) (w 0x1c5c46e8b8d11ee 0x28429288ff0016 0x28646e890101ea 0x2820a7c7170749)) (q (w 0x3d40a7890d162e 0x174a050c7171216 0x240407ac4a70b42 0x57c0368252829f) (w 0x62e2058511024a 0x15842b489df0cb2 0x1404505890d029e 0x24042d087171216)))) (q (q (q (w 0x133c5a78444829f 0xff20fdc5670f12 0x12421b421d8ca6 0x94e0fd82418826) (w 0x223412bc3bd051d 0x2844558ad10b46 0x15a44ef886f0aa2 0x282c48689010ac2)) (q (w 0xa3e38b890b0a02 0x211410083211475 0x180c31586310ea2 0x1bec2f3812303a6) (w 0xfc59389030cc6 0x22ac28686c1098a 0x21bc47e85510142 0x1c1c2b0856913be))) (q (q (w 0x23dc31187890046 0x110414785cd0016 0x243448085550aca 0x1c5c48585011416) (w 0xfe47c814f120e 0x154405088ab04ad 0x15842b489df10de 0x1404505890d1202)) (q (w 0x4c444687171216 0x1ad212bc00b11ee 0xfc39c8cc114b2 0x2cdc209841104ae) (w 0x159440188370812 0x241c0a788f90aaa 0x282c48686590ba2 0xa3c38b890b0a02))))) (q (q (q (q (w 0xa4227403f9202 0xfc2888431086e 0x110400588f70cb2 0x282c48685550aca) (w 0x241c38b890b0a02 0x17442e6814f11f2 0x3492005c901051e 0x10dc036815f0212)) (q (w 0x12c448785d30a12 0x1c5c48585010cb2 0x48c0058901024a 0x1dec422403f8142) (w 0x7840c3425790e6 0x2bdc131810d0d4a 0x95c5198905166e 0xbd40e6890310de))) (q (q (w 0x48c0a788f9120e 0xc487803f0142 0xef42cd86590bb6 0x24342e985a3111a) (w 0x12c400585011416 0xfe48087171216 0xfc0a7c34310a1 0x12c42e985a3111a)) (q (w 0x2e050800b1202 0x21cc42280e502bd 0x118c56a890c807f 0x240447e80a11156) (w 0x39600588ff0a4a 0x118c486856114d1 0x23f405089011156 0x61e00588ff0a4a)))) (q (q (q (w 0x2a444b984091909 0x50c1de8d3284af 0x22c3568244851f 0x214443783050a2e) (w 0xa3c44682e50392 0x240407281870b9a 0x284091800b11fe 0x2dc1dd83cc848b)) (q (w 0x214443783051576 0x173444682e50392 0x61c091890101ca 0x53a122c2450142) (w 0xfc087886f039a 0x9140a183bd02be 0x240400588ff0b36 0x2840c3812301ca))) (q (q (w 0x21142048c7e807f 0x1b404084370d5a 0x28425c8123007e 0x2c47f859b0e12) (w 0x240407281870b9e 0x1c5c1fb890a8017 0x11343e3400b8016 0x18e24c8062807f)) (q (w 0x12ea050c167032d 0x32c23684bd091e 0x396052807b01a2 0x22fc091c76f1149) (w 0x59e10d8ac4829f 0x2a0c3c0fd1a75 0x160c63a424595f2 0x1cb43b042958aee)))))))) (q (q (q (q (q (q (w 0x158c4a942a98e0e 0xdec3ea8b3a85eb 0xc860298abc862b 0x238c181829b1441) (w 0xd0e2df8bea8537 0xdd62188b2b0d75 0x176a188c3130621 0x4e401043138ac2)) (q (w 0x2584202895286f7 0xfe2dc803e8733 0x308a124c2db0491 0xb1c51f42db871a) (w 0xe6e1a9835115ca 0x16641a982c71409 0xe221d2c30b06d6 0xfc60e88a0714d6))) (q (q (w 0x30ac4e58bc50679 0x108e1878a5687ef 0x111643b8a2b10e9 0x16602d805906b9) (w 0x2a225c395052d 0x82457e444d98f6 0x15842b488748413 0x117657f8958889f)) (q (w 0x255a232c93b12a9 0x7a412d43218642 0x12563b786ee891f 0x244a24cc52f1221) (w 0x124425e44a78a52 0x12e620080148953 0xaa225dc53112d9 0xc7c4fe42a98b5e)))) (q (q (q (w 0x15de00989350042 0x822c1c26712a9 0x7da2c8cc610216 0x11b425441f78d0a) (w 0x99c29184048953 0x129c5398495122e 0x1dc32b44998932 0x21d41338876894f)) (q (w 0x15ce62685728b4f 0x33fa2d7c07f0041 0x1b1427645b3876e 0x90c01045cf963a) (w 0x67c15883068ba3 0x47608e83cd18c2 0x251a24cccbb0931 0x5f40cb45e58a5e))) (q (q (w 0x180e67888568c03 0x10122e7c3f30b9d 0x65a310c2671b92 0x167468345898b12) (w 0x18a63428c3c8c4b 0x18ee3b7801303a5 0x18f609984130a21 0x1ca2328cacf1c25)) (q (w 0x1444bd46998c9e 0x1aae1858351069e 0xf72189c4b30625 0x1a14314847309c6) (w 0x51c01043dd8c9e 0x15442b7826c8c53 0x23a42f58ae103ee 0x12544b146ad8c76))))) (q (q (q (q (w 0x1792356c5310d5a 0x251a2f2c6ad0a62 0x14bc29885290b06 0x12ee2f284bb0b07) (w 0x24bc1a8831106a9 0xd563548d228623 0x352a132c2651b4d 0xc2c497816717fa)) (q (w 0xe4c2db45e583de 0x1bb42fd45b7925e 0x14bc356c9531176 0x35940f78d368d73) (w 0x26bc4dd800b10b2 0x163c55b86e30e56 0x22fc1eb82e90eca 0x3f42e746f792ae))) (q (q (w 0x2c2b186988e0b 0x197437b85a70e0a 0x99c3a086ef12ae 0x137c1cc86ed0ee6) (w 0x12ec31d84990d72 0x19846e344998a52 0x14a44a2852312ae 0x255a2d3c4bb0a5e)) (q (w 0x169c005849515c2 0x14a431d88e7128a 0x2da435e45a78a5e 0x12c400988e50246) (w 0x1264342863b0976 0x14bc25d85230c9e 0x33a4161463b8932 0x18ec4a485610ede)))) (q (q (q (w 0x169c29784bb0962 0x16da161c4950932 0x2ce224ac0f701fe 0x34bc00542b38566) (w 0x5600a8d948933 0x15e425dc01b154d 0x12ea2bcc5851162 0x17845df401f803e)) (q (w 0x12ee11e8ded04e6 0xfcc2398b491659 0x16fc51a44738c9e 0x1b1c6b745858d52) (w 0x522d3c3510622 0x1a340c040158036 0x7a00dc3510622 0x21da31dc57f0b1e))) (q (q (w 0x1f44680464f8ad2 0xe4c3bb873c8cc3 0x99c57584048d73 0x1a14345857a8ddb) (w 0x1bde29788e48ddf 0x222c382c3bd197d 0x262c29888e90b46 0x1bdc16188ed098e)) (q (w 0xba46e946f799f6 0x379434788068e1f 0x3cc07c8d930efe 0x2ba43a186c10e3e) (w 0xc2c1ca8d8f0e7e 0x14ca38bc0f50d1f 0x1ca626f85c90dee 0x24dc174872f0901)))))) (q (q (w 0x12c4693884f079a 0xef45f988f50cb2 0x158c37b88f3114e 0x29a2394c7290e12) (w 0x1ca444581c90ac6 0x213c3a389f88e53 0x27a40c888eb1a4e 0x2b7c2d0868f0016)) (w 0x2c4c2b485f11116 0x23bc05388e111ce 0x149439486f711e6 0x347c72911ca)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,17614035657403322253988199937570127876),(3,88859811269310238687559699),(4,12282380438),(5,1474612),(6,1805979735667294212),(9,163),(10,981900731069595794),(13,2535563671552368803245114481885188),(14,633901768509583003672417697812),(15,14631420108),(16,9798992004),(28,120956816408709),(30,14228693133),(31,1153056759973896407),(32,73753035317191154599231637),(33,14647097636781151133702),(36,391843957597872135),(39,981897982156013608),(41,139102516093015),(44,104465886683271),(49,15436669071),(55,57179302404103),(57,1040435979809628329),(60,31435871731116694447652880),(68,981897982156128310),(78,544965795038674966),(79,16912916604),(80,57429953892933430041256076),(81,47834259185671),(83,11274756136),(88,74357461319992923332534415),(89,927845989125062799),(90,1335399),(93,31434137561511938664620039),(95,32038784983802034472189980),(96,623991905946860888497117528197),(97,2454434025279486026121456887504902),(100,9003074085041173471396),(102,222108194734179),(103,7674683293264038183052),(108,4464503924088960884743),(109,125906229543069),(110,75323526479942),(111,122060220588200),(113,614092012668444265344075858053),(114,8264934065977940910215),(115,4464575966839121977352),(117,100067639189659),(119,968374535534575763),(122,53332488675407),(128,761165517469425716),(133,990909026681462931),(134,67625804152854),(141,99517144998021),(142,66498779247559602865414277),(143,8265132254050037022877),(144,68726725288027),(145,16711434385),(148,1787980734951317508),(151,1040432130109464721),(154,4990022472859353824103123864969254),(165,959367336615452819),(167,136903560142934),(169,688320656884113472759483785246),(171,123159597981865),(177,5071211537235903418585006428446870),(179,31434137593042084462665764),(180,66498963696977144620163212),(181,68724845813801),(182,136903426236500),(185,8191340761509711290518),(186,75566055071188231870718099),(190,995397782834733202),(192,68726725247027),(194,468430990793383983),(195,4612231000715235336221),(197,5460704673511896703055),(200,6678387956155306254428),(202,127005875388551),(204,67405731727066671241920652),(206,563017030140936269),(209,50779349022324551699472404),(216,9076766473646993825942),(218,144295676237479092629783422816950273032236),(219,12819202210),(223,53500944979185885357678734),(224,57180980633648),(232,102266259734690),(233,17181253794),(234,218259904036963),(235,224307217989731),(236,1126026365579485343),(237,216060880781411),(238,16913375373),(240,68727664648261),(241,8389304397),(242,17181393061),(245,468430992672415785),(251,68726255485013),(252,10773348923201055662084),(253,4561042779112421436030262615091053342796857348),(260,12148121733),(264,810742502202318980),(265,1026919682631073957),(266,1026915284316102788),(267,3800484173536549052457),(270,97927455973774946325798916),(274,2150190453584585897409895756611588),(278,262460819745340580137078677510),(279,144296673057056455053546659013461293719558),(280,5963285945831437142467741565132836),(282,792729753027379335),(288,3837314624483391627271),(290,125906632122420),(291,1035923583082487942),(292,1035932929870848134),(297,37364062446490119681307558093573970383435670552580),(298,9866318133052700175065718083663938710701271752741),(299,609133602644171254339820191764),(305,56630687957060),(306,147019596890410258641206522568857751076910),(307,16979255381),(310,68917036850263168278495260),(316,75566940523911518000242838),(318,980480549788283978516755890204),(319,16980418733),(321,99515802632276),(322,110620697459888932457660457),(323,37480611392548597035008028),(325,1884323),(327,14430101663),(328,112710479200404),(330,9335065932723589333078),(331,563000536660934676),(332,99516742271076),(333,67101913865684573723173006),(335,57179973722149),(337,45036471745794748363218985),(338,990904629574475924),(340,1153048513301143742),(341,53332488609823),(345,604184865318429920885592137896),(347,563005482517045293),(351,104460987465825),(353,2040039),(356,262470492369517728868474404903),(358,252231819058339855),(361,1035927981732978822),(365,68725651234869),(370,53332488216593),(371,8523251542751781896334),(373,563003834994483255),(376,144297005566904261862805316873531551170626),(378,9298113844446847803421),(392,262462028744987703457804894212),(393,563003285439774737),(394,37481238784529428497416236),(400,1139536064412590180),(401,120956816334981),(403,123707206156436),(404,232759024621416237632183123972),(405,32039855016569794759639046),(411,468427688969830405),(414,12148048020),(417,1117015317564457080),(418,136345952116821),(419,1153060604975792276),(426,1153048513301045438),(427,963869836059918422),(428,74357129229051205103542439),(429,15099961385),(430,104465886920854),(433,135252212474006),(434,1107989974220185750),(435,563003285439766545),(441,1135030266232471759),(442,609136323133165816120043143216),(443,12282282143),(444,262474118076930293647676858374),(445,87421308944516),(446,3837283092687923503141),(449,1153047960726446248),(450,105015844151461),(451,9076897086833086128283),(460,138552828133500),(461,2515281252579320665372557937180694),(462,16980361399),(466,164714279949929981244350774278580162674692),(467,174826577117214),(468,16979877940),(469,12818235422),(470,454893802491289620),(471,340323245367605081652301209209711591964806),(473,9076622338665963864214),(479,105015642783906),(480,999901932285042838),(481,999899734335545494),(484,1126035160665809055),(492,100615448461398),(493,1076464776828543126),(494,563005484463325237),(495,17613995154482023720002075248344350724),(496,3689794720588882346055),(497,6678284371163511169053),(498,963850594338021462),(499,950348591616016516),(500,990909030104334517),(504,801736402727616666),(507,1139544861445628052),(508,15100879010),(509,9003042556542897758381),(510,11953940565911115702276),(514,138546787311701),(515,563007134804443172),(524,463918595878346759),(525,98531291680774055686422596),(526,963863238788849750),(529,549493036447866899),(530,126457663250566),(531,544992186539229222),(533,67707926365043374379090056),(542,17614238573113873849913672600012554271),(543,1040435979809374353),(544,15053020595190753755202),(546,963886878959804444),(548,427889798859579414),(549,4612100396325907177492),(550,117110270566452),(551,954848891298914397),(552,3984965145965395329103),(553,139103321890985),(554,5071211537840366328392321015660678),(556,11953940565911451246596),(557,57180846399558),(558,1139537163924217958),(559,436896997979717663),(561,16979927202),(562,1139533865389334624),(563,73753035317191155404906702),(564,623985859362232294356269760648),(568,10671325304),(569,99514191749205),(572,122407650351096630683951170),(576,619044375590827612847171305520),(577,59380607868976),(583,31434137584032136026177544),(586,2535563669436711720926666868187157),(587,131407076188334),(588,136901144248372),(589,2190757759855712394223207185858604),(595,3726494533608741871633),(596,131406673617037),(598,495453140394188877),(599,563003284902903825),(604,1031444175261311109),(605,4706091021331335800389771000062020),(608,15034097808),(609,118208171507848),(616,53332488708183),(619,68725986926624),(621,1044934630963486856),(622,59243416400319521383055493),(626,3800281511003427250198),(650,1126030763156365502),(651,932341889620869256),(652,1071978769857044646),(653,3800308533151081603113),(655,391847256200241171),(657,68726255525973),(661,37782953658532082238308398),(668,53332421533776),(669,1139536064949289014),(670,3800281511003225923606),(671,57179973738535),(672,70126220964851420994281604),(674,4464494902046164852741),(675,609136020754357694537386868870),(683,16980418780),(684,2535563671855448907461402672087084),(691,14647106643980540108804),(693,547233879157993619320214716549),(697,144297005587184194982026187192956491169820),(698,995412629462950021),(699,887313592478646404),(700,123709890871453),(701,97926828761958442332684358),(704,1139534415615606868),(705,16980582496),(706,9445872511700449288399),(708,623989487800145833644289851532),(710,1076474121670148136),(712,8117526746574544314502),(714,1135030266232471708),(715,1135030266232430748),(716,544969643463712790),(723,262473815993094384623915704342),(726,262472003637517751443241058334),(727,80274080735366),(728,86321797423244),(729,1153060609203822765),(731,2535563662182935433296210846433284),(733,1139531116677685405),(734,1134987380178100348),(743,454910295165706260),(744,1040432130444902532),(750,7181353014),(751,262461726513532803099247493142),(754,2150192940043835355005619037085725),(756,15436906723),(758,887277853048872996),(759,5192923322691123707918055683563561),(760,563003285573984285),(763,604184562976222496841069330594),(765,16980541602),(766,539028040540329225041730897541738329587716),(767,82473305383045),(768,66800014434158744576344204),(769,7822068058931814105119),(770,1062977070777794724),(773,131401304367238),(775,4501505510174121058354),(777,307041169819187842249151496220),(783,131407277514886),(784,53332153114644),(785,51682885427219),(786,53332421566486),(787,5071206587893929989214439466221718),(788,118207634620548),(791,3911124121526621863942),(793,4612100382582213353508),(797,139103053660317),(798,51682885427207),(799,32040334703961209678766121),(807,7895909093815544946774),(808,20771662155538044358540889757403488302),(811,3726494533608741871624),(816,2150183033198864486649485104529412),(818,4612240021110173220910),(819,69218862224589580804358277),(824,131402243891334),(829,468422195505823751),(830,68725584339004),(831,468430992873914404),(832,1126026915335233695),(839,756658067403505693),(841,13429788191944442740780),(843,9445872502353861918882),(844,99512581062741),(845,1153060607593390253),(846,130307430383788),(847,138554371571884),(851,1648378493358686254),(853,212951378718400715111855800341),(854,136903425753172),(855,131407076245678),(856,97927603565741934511702065),(857,3911164658871674519556),(860,4612235488371809861677),(875,1112493574115811485),(877,116011228913830),(886,47834460299284),(887,97927603565752930164932678),(888,1139536614236217506),(891,16711483432),(895,9076694401208408096917),(897,1135025313731870844),(898,2039967),(903,97314161885281),(906,48851238468251133071118254148711137285),(907,1393961289187992246251251993666124316936568861),(908,309517956628949234728290336797),(909,53331011903505),(913,123615100264526885496700934),(914,441397847553171511),(921,4464575966839121977361),(928,1139528367697362984),(930,9445872513899338244253),(931,87421107708039),(933,140754468831452),(934,139103590686940),(935,31435871654542306642804758),(936,9482725463602595774642),(937,9076870063034956439702),(942,1765445692438200350),(943,9445859000901499994302),(945,495453140528324630),(946,1153060609204125858),(949,7047480494406002557076),(956,1751936540138848260),(957,8191210140077953040531),(958,1769950938648330244),(959,1787965337157812228),(962,1823994134176776196),(963,3318039),(964,1842008532686258180),(965,9076897086833690296498),(966,4464382312055480492051),(967,53331011903495),(968,1843359),(970,3099179116718851145732),(971,3252501),(973,1008892638194090080),(975,3252503),(977,139104663568468),(979,4501446951832683716645),(980,66497340275412816878534801),(981,1076429037398433872),(985,3318049),(988,3219749),(990,74962403858596472123891729),(993,3252519),(994,9150296695278269636637),(996,2454379554104405642466611991560198),(997,1769972931565568044),(999,1783483730447679532),(1001,1819512527466643500),(1002,1842030525603495980),(1004,14499618272979467206722),(1005,3099219652963989602310),(1007,9076843046385531273315),(1008,563003285440184340),(1009,11327819770381442509541805058016730126481459658758),(1011,6530615807243505139720),(1012,31435871780643096209276935),(1013,1116980128896811128),(1014,633892399334489989247419211817),(1017,16980418722),(1019,3219781),(1020,3252549),(1021,3318085),(1023,9335178527112857051298),(1024,3252551),(1025,14942340130748496445506),(1026,1139548159779504309),(1027,14610298737421724516418),(1028,140748361293969),(1029,3837174995301750325265),(1030,1153060609338237118),(1031,74959230527719588487667767),(1032,1117015316825890936),(1034,8228085613826795593874),(1036,9076640358012275703970),(1037,1044961021859897513),(1038,116004785676310),(1039,2109623162728739484342333489594372),(1040,3187055),(1041,9445872511697696948328),(1042,756685010740740136),(1044,2535563671855190644012429787316228),(1050,954843394345042004),(1053,968374537346662550),(1054,963850593599782998),(1055,819735405523927094),(1056,53331615809567),(1057,1008886589873487968),(1061,15906668685),(1062,927846537203146886),(1066,1153060604975915181),(1076,68725852823612),(1077,53332152672273),(1088,824256599887724694),(1091,136354475966551),(1096,2535600813079200218274011338309661),(1103,8264789923848340111408),(1106,17181196433),(1108,68912756696696125531791401),(1111,120410818732189),(1113,468427692124217361),(1115,4563738641),(1116,463924093771833366),(1118,7181500513),(1120,8117526774613701460102),(1122,137455665529022),(1124,16980492471),(1125,1031429330310701218),(1126,53332018831392),(1128,623986465153411262163460751410),(1129,16711983273),(1130,563007134804353069),(1137,102266460979345),(1149,16644374633),(1156,623996741022877986513727455282),(1166,131407545172048),(1170,1013414931666845844),(1174,17613609731753707957505723450309787652),(1175,67),(1176,1117012568181407864),(1177,1008893737839919200),(1178,887309742778802308),(1179,104466088214673),(1180,1116993323036344440),(1183,1116972980930379896),(1185,614084758006465189480156528760),(1191,1139547059529613432),(1198,1026941673467609245),(1204,74357424408477183532851350),(1209,55531042127892),(1213,1744497694461138658196322716393478),(1217,75566940559948561356415126),(1219,468422194566078471),(1221,56631157776466),(1222,436896998114320454),(1223,1035927977974374454),(1224,711654512695975969),(1226,779213455781740692),(1227,127005875159175),(1228,468430991934283783),(1229,486445941139406933),(1230,108313439240333),(1231,56631157776406),(1232,614087779398659011817866805384),(1234,51682885394454),(1235,262473513614020486333089488900),(1236,3210012722792375951391),(1238,50583374045204),(1239,134152566751389),(1240,83021986971678),(1242,16577372308),(1243,981885336094474395),(1244,134702322122872),(1245,140749971931281),(1246,495453140528439366),(1247,16980541660),(1249,87421510402190),(1250,117109263433768),(1251,544991085953859592),(1253,16980345013),(1254,544996034964226096),(1255,17247993976),(1256,100616455315606),(1257,468429892288667684),(1258,100617260621974),(1259,544965795038658580),(1261,102266461036706),(1263,81919253839900),(1265,96768567296159),(1266,116561051746388),(1267,1139548161053663325),(1270,614092617020655560278764544071),(1271,1116974629257904180),(1272,262470492037476332793191841836),(1273,9224444015624163000482),(1274,14295670931),(1275,25691887528330433782775813),(1276,125906229297286),(1277,17181311135),(1278,104465887019158),(1283,1564844),(1284,75566940564456010818404530),(1287,95117487751301),(1288,4464566959640202780692),(1289,134152700993684),(1290,1153058410315161769),(1291,2535563673064706714421764238442528),(1292,6862963503626974257287),(1293,436899746759041055),(1294,139103590408354),(1296,8191210155471250104462),(1297,139104664338552),(1298,16980238519),(1301,8120885333),(1302,64685205987628932890542096),(1303,1026937271662518356),(1304,1433767),(1306,1153060609338491102),(1307,32039670540121858879045636),(1308,16980385968),(1310,50583374045252),(1313,270246767659229220),(1314,11990861078954968186946),(1315,69823804902881143901438114),(1316,1116994974048518160),(1317,9003056068993060732965),(1318,279253966913970214),(1319,1130528863346401448),(1322,31435797804513967284232230),(1326,436895898602479645),(1327,743124728398888980),(1328,454917442998018089),(1329,123314344747336099095494722),(1330,1026920778988101686),(1332,6510313504),(1333,138000387637410),(1335,14966071388),(1336,3394583746320766631956),(1340,4464503913093844607007),(1341,134152700993700),(1342,100615985463432),(1343,53331011903496),(1345,4464607518426269147177),(1346,55531511914516),(1347,57181114777668),(1348,3837386668883222863919),(1349,563009333223923732),(1350,1135033558257049705),(1351,68725651431484),(1352,55531042111558),(1353,33249297426088228964261943),(1354,3136252768095167610900),(1355,270246767659229204),(1356,463904850171043881),(1358,436895898602283028),(1360,436900846605959197),(1361,9224480053219691053215),(1362,1153060609338491070),(1364,2474706541639984282934696663859250),(1365,8560320698775009263749),(1366,1126030763625996447),(1367,33249297322491692162867214),(1368,7674638263315883761806),(1369,4612100382582213353492),(1371,9445872513900345065676),(1372,1108016365116547231),(1373,67707446749697457930748040),(1375,113260906021007),(1376,9933226007),(1377,3136216739298148761629),(1379,131407076245671),(1380,9076798001593164652694),(1381,68727664844892),(1383,68727664451629),(1384,6510329888),(1385,6510329948),(1386,68725987065941),(1387,10067542025),(1388,563017030140862524),(1389,53332488675359),(1390,136354743648361),(1391,68725987065885),(1392,563005484463202345),(1393,16710811732),(1394,274752016621166614),(1395,9150233644883486949407),(1396,544968543952085012),(1398,562997787881807901),(1399,113260906135695),(1400,1843383),(1401,74960079208566763698167890),(1402,495453140528291910),(1403,4058752127208035762198),(1405,8412724196295184293984),(1406,12148048005),(1408,125355600846953),(1410,990887036314615953),(1411,1026943868463816800),(1412,468429892288282644),(1413,12752117905),(1414,137455464095903),(1415,1393962650317358513002607348576780292446191638),(1416,633901769136772302178475221033),(1417,6198664521646495924264),(1420,16577372324),(1421,468430990793498671),(1423,463926292661051433),(1424,436896998315253789),(1425,97926828761958441661038596),(1426,986392782670373014),(1427,68727664844860),(1428,9076870067985173766183),(1429,9076838540034976899143),(1430,563007134804508708),(1432,12148048029),(1433,66527366406229),(1434,57179168186376),(1439,8228175710559159967784),(1440,3837386685926659637270),(1441,9224227823600260079773),(1442,12282380454),(1443,12147826821),(1445,1843390),(1446,232759024547737348828047777796),(1447,56630687973398),(1448,15235195044),(1449,67101803230257777141325974),(1450,33551491928950896100589612),(1451,4611938249146934599721),(1452,74961518099658103785185400),(1454,1004359898421190694),(1455,9445859000898815402159),(1457,1067478470777610388),(1458,1004404982089474194),(1459,495453140528324646),(1460,954842291477291049),(1461,118210252169382),(1462,9261364524271848161428),(1465,963870386419851397),(1466,3837174995301750325255),(1467,9445872501804105965716),(1469,1099004215307944109),(1470,12282405014),(1471,1134986279256465449),(1473,792725353370058887),(1474,1026899886588960809),(1475,120410953269398),(1476,12282151059),(1477,136354542321748),(1479,1116992766971650089),(1480,12282380447),(1481,12282405023),(1483,9261364533069014925476),(1485,55314960938444228576444456),(1486,1135032458745126981),(1487,125355601207437),(1488,1499283),(1489,122407650373614628820762655),(1490,824251100920053800),(1492,66527701630993),(1494,2097311),(1495,3726512549656854413353),(1496,4949452701289053749914950640992326),(1497,4612140914978859687977),(1498,134152566751365),(1499,562996686424023069),(1500,8412706189046654935188),(1501,4612172464368527310884),(1502,57181114761224),(1504,6678189784575616131140),(1505,3099179117818564100100),(1507,9076766473646993752159),(1508,1153060609338359998),(1509,120956950651027),(1510,463926290647785513),(1511,262474118076966323544475885574),(1515,436899197338517535),(1516,436899193781739549),(1517,2150158270770784766324540019195910),(1518,544994385696464934),(1520,860244157368016937),(1521,136354743525417),(1522,53332421550148),(1524,139104194715838),(1526,77380587624864426650747000),(1527,86321730297989),(1528,5030587284512900145911517152313464),(1529,16980304031),(1530,1026918033095172228),(1531,3837386691973973729321),(1532,1153060609606975693),(1533,1022438075987951764),(1534,3209985700644520271879),(1535,139104731513022),(1536,1130507972356915350),(1537,12282364063),(1538,274752016621166630),(1540,495453140528414807),(1541,66498963696977144620138636),(1543,16912310332),(1544,33551602663459632861003820),(1545,37782916774036839080493084),(1546,1499312),(1548,3910993503941141299230),(1550,17181311039),(1552,8389484636),(1553,68725651243067),(1554,68725651234845),(1555,1126030763626258622),(1556,124807321936022),(1557,16980541676),(1558,3984965149810598518789),(1559,1026906485068472348),(1561,252231818991230998),(1564,68725651152941),(1567,468430992672219143),(1568,468430992873758767),(1570,1135029716073283614),(1573,32038858784289677948207133),(1577,16980476124),(1580,54432000286740),(1584,990909026547146885),(1585,3837174991453258162181),(1586,8191286718314182787217),(1587,968378385771700374),(1589,8228180198764080906376),(1590,262472306053458110236139733022),(1595,1108016365452378302),(1598,31435871591491361164263432),(1600,1004420928631373854),(1601,118209782366367),(1603,110620697459888932323196974),(1604,563007134804607024),(1606,463922444504588319),(1609,9297978721614351212598),(1610,66527634972742),(1611,1153038058476781584),(1612,391843957598109715),(1615,1648378493358686247),(1616,990904628500660369),(1618,563007134804754509),(1619,468418345805676589),(1620,60480388137037),(1623,9076870068535266394247),(1625,4990022465304342219277384483831846),(1626,14295670947),(1627,981886983952621719),(1629,2039991),(1631,2039998),(1632,59380608016432),(1633,1139534412930891924),(1634,756692158707171368),(1635,4464548966682304356381),(1636,123706333118504),(1639,262463237855265752723526688774),(1640,2072759),(1642,139104731644094),(1643,486445940870610961),(1645,6913015887),(1646,436896998315450399),(1647,16980287645),(1648,270248416993779732),(1649,3468379729814993911815),(1651,309521885379608565241174507566),(1653,53332488224785),(1654,53332488200209),(1655,9335178535359059730605),(1656,53332622434321),(1657,2072766),(1658,53332622417937),(1660,1031444175731146949),(1665,468429893161099300),(1666,1008928926440464542),(1668,2150098843603716459575852614696964),(1669,6087988553658181394524),(1671,52232909922324),(1672,436899746758762513),(1673,2287648496959244066857),(1675,1008923424519667808),(1677,436899747228540957),(1678,549493036112338997),(1679,125906229469332),(1680,999908531435200647),(1683,68725986533393),(1684,16980582590),(1689,968387732090118294),(1690,1040432130780577942),(1691,3837174995301750308881),(1692,144290690963096147462373815523823667265540),(1693,4612230984222426505236),(1694,3726512549656988655657),(1695,5111771404078734273024585582575749),(1699,120958427046042),(1702,130299107868720),(1703,123709958095056),(1704,423386198426705951),(1706,752158319288533062),(1707,12282282134),(1708,468429893093924934),(1710,1098977826827509929),(1711,50583239294995),(1712,563009333559263261),(1713,59380607868999),(1714,92362802389045),(1716,3468379729814993813526),(1720,1499185),(1721,60479649480745),(1722,15100870713),(1724,86321730224261),(1725,563010433339228201),(1726,14698553488),(1727,15089819494550180372486),(1728,1008885487810977801),(1730,436900846270406673),(1735,4612100380382988746797),(1736,16040902799),(1739,86321998757981),(1740,486445391383273513),(1741,117108525678728),(1743,544991085618315332),(1745,14295670962),(1746,14295171158),(1748,1116979029250982008),(1749,9445872501804105965589),(1750,563007134804705316),(1751,53331481591837),(1752,75566940595959759276490774),(1753,436900846605951005),(1754,252559716987521837668862312452),(1755,262463237744553761983627837444),(1757,468430992672342023),(1758,131398888128609),(1759,50583239565331),(1760,17181425713),(1761,8412679160296561352741),(1763,16712007861),(1765,1134986279256858705),(1766,815218059786289237),(1767,2150158272886700134584118252052486),(1768,463021614547717266309927780396),(1769,60480119644208),(1771,1008926177124515936),(1775,1139528367697477686),(1776,3726494533608876089364),(1777,118211661512887),(1778,16616688734915021052845882554951286790),(1781,123709420404822),(1782,8560329705974398263431),(1784,31434691058417988664606756),(1785,119687567288493311217205314),(1786,4612068857384821760029),(1788,9150611998933997396054),(1790,1044962122311327951),(1791,563006585048571945),(1792,495453140528382039),(1793,563003286044237904),(1794,6678284371163511267413),(1795,562982392772861988),(1796,20771398380212329685436665817771163654),(1798,102816216842384),(1799,68726725271643),(1800,68726724976693),(1802,60480119504941),(1804,4501284810151336255514),(1806,563017031013433421),(1808,57177759080465),(1809,3837174995301750185989),(1810,122601385664534),(1812,468418345939894319),(1813,1441951),(1829,123159665344633),(1830,123159664599125),(1834,136353804877921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124442783031561 0x6dc51a82e5093e 0x15fc027880d0b7e 0x1db445385510b1e) (w 0x1d045f9888b0e12 0x36f451a449199be 0x208a24fc7090eda 0x16e4027869b140e)) (q (w 0x1c24326849f0b7e 0x1bdc4798cdf0e82 0x23ac3b6874b0d06 0x124624889bf0dea) (w 0x18ba206c40d0919 0x5343bd448d9b9e 0xafa0a6c3bd0b86 0x1c243b386a10cb2))) (q (q (w 0x23cc44585c3077a 0xaf460c42bf8dee 0x8344eb81d10d56 0x209425c860903ce) (w 0x348415688eb0d06 0x2b64565873b0016 0x1b8c38e89af0a42 0xafc36786df0dc2)) (q (w 0x23940b983c10ac2 0x170c1478143029a 0x29c44583bd0a4a 0x124447a88a711de) (w 0x1c2428086f711e6 0x166215fc68f10da 0x174c2ed8a1b0356 0x158425cc4b1093f)))) (q (q (q (w 0x23cc29288e50d37 0x1ca624888f50dee 0x286c18481ab06a1 0x12c406d85d30bb6) (w 0x2c088819111d6 0x149447285610e52 0x23cc24888f5014e 0x1a3c43682bf0dee)) (q (w 0x2384646822e857f 0x1b041d1819d11de 0x18942888d6906a2 0x4c44d28ce30a1a) (w 0x29c24888f50b46 0xc246d188e4845f 0x29c2cc800b06a2 0x2c3a394c6f711e6))) (q (q (w 0x306416383530616 0x238439f873b055a 0x38a2395c8ef014e 0x44c56b473d9866) (w 0x21b40928509086e 0x1bdc479800311ca 0x1af461c8c188e93 0x1cf439586650e86)) (q (w 0x12c400187490e52 0x23d447788e10cb2 0x1bdc47980a70922 0x1684347886d045e) (w 0x2b4c15f88e70b3a 0xde460c8a4c8e53 0x1ad435e8b55058a 0x1f2439c838d0726))))) (q (q (q (q (w 0x12c42a8811f0016 0x2384311863d0cb2 0x29c2e488a711de 0x239c11786f711e6) (w 0x23942b28555057e 0x124447a87290ac2 0x10ca08fc68f10da 0x1242098253043a)) (q (w 0x13a024c7f90002 0x2b405781d1054a 0x209466281c70782 0x2f2c02481fb0046) (w 0x172c6f984410226 0x22bc08f859b0b42 0x15542b0856511ca 0x222c1de87290aa2))) (q (q (w 0x23d415f88e7045e 0x2384347886d0922 0x23cc45388ef014e 0x24dc04240498dee) (w 0x57c1e0811d00b6 0x44c0a089d10786 0xedc45385a31116 0x23942b4886d0aa2)) (q (w 0x166c1ce88f50ac2 0x37c473404f91be 0x13e46f859b009e 0x355c0048b9b02bd) (w 0x201c0948023174a 0x44c29288e70316 0x15542b0856511ca 0x7244368cd111ea)))) (q (q (q (w 0x237c47d88ef11c2 0x13c568804f0dee 0x239c0298740809f 0x2b637b88f317e6) (w 0x54405281bf1829 0x21b42a888a70b22 0x23d42b088e50ad2 0x237c027888b015a)) (q (w 0x21401b84fe815f 0x57c02d86d50dd2 0x2bc0898d570012 0x239446f85510282) (w 0x23d42b4886d0ac2 0x13e027888b015a 0x237c0278a6f01bd 0x222c2e28b3e815f))) (q (q (w 0x37e2cd85d70392 0x213c0a0812f1305 0x229c0e481cd1116 0x476534870b076e) (w 0x2e941ca8bb50015 0x1b8c38e80090e7e 0xe7447a811d0d9e 0x3e45a6850c823b)) (q (w 0xc2439f83330d82 0x23d40058009072a 0x7240568b930282 0x166c06f85d71a0a) (w 0x237c2e480a7023a 0x29e05788e7009e 0xa056ccdf0e81 0x1bdc47988e711f6)))))) (q (q (q (q (q (w 0x4a440340df815e 0x1444360847f033a 0x222c2d185d30a1a 0x2e940a086250046) (w 0x47647788e1024a 0x166c208858d0ecd 0x12cc2ba85d3086e 0x2fbc01b884f09fe)) (q (w 0x1b402d88fb104a 0x1b8c36a86e9063e 0x4740048d5702be 0x237c1db870b0226) (w 0x23d437b88e7009e 0x2bc053886d015a 0x9e2027c0df11ca 0x171463240a78b8a))) (q (q (w 0x126024804e815b 0x2712027ca2b1991 0x13c47440af8092 0x239437b88f30092) (w 0x1b3c5b64049815e 0x2be1a3800a809f 0x18ba06fc0031625 0x444005411d8ab2)) (q (w 0x47e18d800a8223 0x2532097c6cf172d 0x35ca0a8c98500a6 0x1db455286a11b82) (w 0x4c42d3418b8e0e 0x287414e88931292 0x22ec1cf81b7077a 0x1b142148a60833b)))) (q (q (q (w 0x143428886b51292 0x4c434186950016 0x224c00f874b100a 0x119458682a90b02) (w 0x2f240c586a10b36 0x1c1c0ce8aa5101a 0x544280876d0e4e 0xdb400180530e62)) (q (w 0x67645d84628317 0x1cc40c580df00a6 0x198c40d40df8006 0x78425584388317) (w 0x7ee16682d0837f 0x2a0fec1fd0015 0xcfc005421d935e 0x94e1b2800a845f))) (q (q (w 0x2a13cc3410015 0xcf400541198232 0x46e08d800a854b 0x2a083c1070015) (w 0x1bcc0054115822a 0xc6e37c800a857f 0x2a19ec6fd0015 0xc5c00542038406)) (q (w 0xcee19d800a862f 0x2a18cc3190015 0x82c0054205840a 0x83e107800a8417) (w 0x84a108c3250421 0x26e40054213864a 0xd0626d800a867f 0x3aa1a3ca7b0015))))) (q (q (q (q (w 0x2df400540eb864a 0xf0e5a3800a86cb 0x2a214c8550015 0x2d44005443395e6) (w 0x136e5e0800a8923 0x2a2accc670015 0x272c005458d9426 0x169e492800a8b23)) (q (w 0x2a2e5cbb90015 0x347c00546259182 0xa0e141800a8d1f 0x2a34acd470015) (w 0x3734005415782ae 0x1bde6e3800a8de7 0x2a37ccb190015 0xc9c00546fd9c0a))) (q (q (w 0x1ca64ae800a864f 0x2a0c8c1910015 0x36c00543838706 0x114e229800a81b7) (w 0x2a395ccc30015 0x26d400547418ed6 0xa6614c800a8e93 0x2a3b0cb310015)) (q (w 0x357400547699b46 0x1ce039800a8ed7 0x2a3bbc9a10015 0xfa4005477b996a) (w 0x1e064fa800a87d3 0x24223c1ca4f0015 0x232c0054793864a 0x15062a0800a8f33)))) (q (q (q (w 0x2a3d2c32511a1 0x20ec00547b593f2 0x27e04f800a8f6f 0x2a3ddcafd0015) (w 0xf8c00546ff8dfe 0xd5e1ab800a87c7 0x2a104c2090015 0x1a6400543f787ee)) (q (w 0xace19282b28d33 0x2a192c4730015 0x62c005447396f6 0x2544161894a8017) (w 0x6f60de884c8317 0x16da3e3c30b1585 0x2ba44eb812703da 0x97a3e6c599149a))) (q (q (w 0x1f7632d87d185ee 0x1f9607880fd015d 0x114e6ba836b08a5 0x18bc057804706ad) (w 0x1dd445f895b0fca 0x161c2228551128a 0x2dd2057c29508fa 0x89c0fc865905da)) (q (w 0xfb440189f10f7e 0x249c4ad862f07e6 0x13ac26484ef005e 0x29c43e382a70716) (w 0x111423e80af01fa 0x114c2a88587052a 0x2be66889451bbe 0x89e3ba831b0ec9))))))) (q (q (q (q (q (q (w 0x3c407e8b770889 0xfcc2f986c512e6 0x89c4a283210ca6 0x1dd43a58683117e) (w 0x1bd43b24227815e 0x2bc3ba88bf044e 0x89e2b7844a815f 0xa5645f83f91ae9)) (q (w 0xf42225c8bf07f1 0x18241058453940e 0x161e3b8833d0bce 0xfac2c3868512ad) (w 0x161e34180af0732 0x13bc2f9c0f1064d 0x304c11189590b0e 0xa04612838d180a))) (q (q (w 0x2bc1cc88bf04f6 0x239c14a89451226 0x3ec684427b8896 0x161c27484ef0996) (w 0x2514493895b017e 0x256410d82ad04f6 0x112c47389130446 0x1f340a984ea817f)) (q (w 0x2bc1cc80bf092a 0x1f4c3c38295128a 0x244c22588e70436 0x2fe13d82ad12b6) (w 0xd3c36485f309d5 0x244c45f80bf149a 0xc9a05fc295128a 0x604078834f092a)))) (q (q (q (w 0x22fc4ad80bf1516 0x251448980af0732 0x2fe22588e7052a 0x1b2a07dc111064d) (w 0x1f340eb879d02a6 0x12540d187d50f96 0xd2c07d86b9071a 0x1cdc14a88bf12b6)) (q (w 0x2fc2b784450e72 0x88c4a280af0732 0x244c22588e70436 0x54c2cc80fa82a7) (w 0x15bc2228913117e 0x25140578399017e 0x54c52680fa82a7 0x22fc05f856f088a))) (q (q (w 0x251448980af0732 0x15bc14b40bf852a 0x3ec193844501e2 0x2bc1cc8945117e) (w 0x138c39f40fb817e 0x34240eb872105d6 0x2d5c69e82210f12 0x2a6457480ff01ee)) (q (w 0x2fc07d830b149a 0x2bc1cc892712b6 0x239c14a89451226 0xe7c5a540af8896) (w 0xe8c3e940af815e 0x1e143d081370742 0x27dc19c40bf801a 0x2bc405740fb81fe))))) (q (q (q (q (w 0x8644f6860482a7 0x1a0c35d84370da2 0x1ef412e83eb03ce 0x2cd43ee8ba9096a) (w 0x196438982f700ee 0x2ca421b41818496 0x43c26e41a384ba 0x15f42c5801e84f7)) (q (w 0x239c10289568503 0x54a14ac65b0c9a 0x37ac4aa834b8a5a 0x112e2e4844592aa) (w 0x15a439f86790e2d 0x15be1ca836b125e 0x15f644982671129 0x161e39783190dd5))) (q (q (w 0x172c15285511a15 0x19401045cb8d0a 0x94c1af811b01d2 0x4c3858741062e) (w 0x257c077893e8be7 0x18e408085f30236 0x94c1af897d00ca 0x1c2c3a0831700e6)) (q (w 0x172c4ba40738026 0x3be08888f317c6 0x4066848b750f09 0x46e1a786c717ed) (w 0x251406f86590315 0x251a129c18b1296 0x99c202435f8a4a 0x46e111811a880b)))) (q (q (q (w 0x247c1a28af112d5 0x36a40af43459456 0x5245c4893e8be7 0x148c15989748c0b) (w 0x8fc1d98c150cda 0x30a44c486d50486 0xedc66880091aae 0x149c4b5871111ae)) (q (w 0x355a11fc1490c0a 0x524302823f0472 0xa34300819e847f 0xecc518835c8567) (w 0xc41598601877e 0x235c0d08da902be 0x1802302c00f0022 0xc4c524460191ae))) (q (q (w 0xa346688c151312 0x181444181c90c02 0x524388852712d6 0x1db42d9423f847e) (w 0x247c11f895e851b 0x4b41a9423f868a 0x50c65b42218442 0x1ef2189c3870a42)) (q (w 0x16ce32f83458e26 0x255204dc03b0135 0x180626f856102a6 0x55a1b2c3d906c9) (w 0xdb40c046058a5a 0xf3416c88c512be 0x6dc0e88b0b10b2 0x82c37183191226)))))) (q (q (q (q (q (w 0xa9413c87490b1a 0x239c08c86fb117e 0xdb43ee458d8c0a 0x2b8a302c1e700ee) (w 0x32ec4af46398a46 0x257c3b78a148e2f 0x1e1e0f38d028e83 0x255c6f5863912a9)) (q (w 0x258231cc74112be 0x1c0445f863908c6 0x1584571463992be 0x1c064af8deb12aa) (w 0x10a416a8e0d03a1 0x1dcc694814f07ae 0x1d064af8639117e 0x1d044b0870119d5))) (q (q (w 0x25540a78859039a 0x257a0a7c95f1bd6 0x239c0a78be1197e 0x257c16189590c72) (w 0x12c44c885d8829f 0x53c65d89128bb3 0x1914405414f92be 0xb0c4ac88e70446)) (q (w 0x18e41eb82e91aca 0x48c42c463992be 0x1dbc4af88bf0c72 0x1dbc0f2412392be) (w 0x8740888319054a 0x1c5c4898123057e 0x48e4af814f10ee 0x1a142e5864f1775)))) (q (q (q (w 0xf5c4ab876d12c2 0x7f41c2820b052a 0x169c152895503ce 0xec40918a07117e) (w 0x15a41ca8632829f 0x1e5210ec12306d6 0x20c26f88fb066e 0xb9402888590a66)) (q (w 0x1b44eb8a4d0b32 0x3542d8855102be 0x87443b82b3033e 0x1db43b8896112aa) (w 0x79c1c282b507ae 0xec4503839f0e26 0x53c1b583bd112a 0x197c5de421d8246))) (q (q (w 0x49c3ca8025005a 0x166411089d7092a 0x22544ad8633149a 0x239c091836b0616) (w 0x34242db8c22852b 0x7b45268599024e 0x249c4ad88e7052a 0xa56091836b112a)) (q (w 0x9bc04182e510b1 0x48c1b58a4d0432 0xa741cf829505fe 0x5fc1de8895140e) (w 0xe34390837e852b 0x200c29f87d3057f 0x19645688a4d0b4a 0xdac185892712b6))))) (q (q (q (q (w 0x58442c81cb096e 0x15940cf819b0122 0xe7c14a85510aaa 0x22540918a07053a) (w 0x58610e814f077a 0x2be091852d015d 0x37e442c82e91a6d 0x239c4dd83d71b86)) (q (w 0x2584231876d04fe 0x22fc057895502c2 0xec450383490e26 0x2be091814f06d6) (w 0x118c0b0c27f1b85 0x251407e87a513ae 0x48c1b5830b117e 0x59415f421d90ee))) (q (q (w 0x7b450e8d0912c2 0x86c09380c31b86 0x239c52685990442 0xe7c49388bf12b6) (w 0xef444a8a07053a 0x596091836b0616 0x9fe0e4856914d1 0x258413f877112a9)) (q (w 0x21dc0b2846303a6 0x225445f814f015e 0x34ec4b040af877a 0x53e09188bf08c6) (w 0xe544b081610669 0xdac43b814f15d2 0x281c08c81130616 0x53e05780f10246)))) (q (q (q (w 0x370c3e68a1d12c1 0xe7c45f895b11ce 0xdac4eb83bd112a 0xbfc20e826e82c3) (w 0x79c526821902c2 0xdac10e89d7020a 0x2bc0788a07073e 0x28b20b0c123029e)) (q (w 0x1842ed84a1096e 0x7f417f841d04de 0xd440d7818e82cb 0x238c06986c9010e) (w 0x12dc42c8a9d07ca 0xdb42ed8aa10942 0x158c0e4816511ce 0x4441ab810710ee))) (q (q (w 0x25140a9895502c2 0x22fc05780f1029e 0xec40918a07073e 0x2932043c3bd112a) (w 0x2be1b582cb059e 0x304433285390c1d 0x1f4c34584871006 0x1b5c44a414f8d1a)) (q (w 0x1bbc30082e50902 0x2bc3e987fb029e 0x255c35d82450616 0x2ea443b86850d1a) (w 0xdc4493895b1a4e 0x255442c8a6b096e 0xba418282ff13b6 0x21c1e883cd0ee2)))))))) (q (q (q (q (q (q (q (w 0x48c45f846312c2 0x5960ab853282c3 0x21c0b082fb0799 0x73a0b0c1230cb2) (w 0x53c3d9859f0e36 0x2b641c687d30a56 0x174c35e81c10cca 0x35cc25880af0bb6)) (q (w 0x196c493895b05d2 0x61c300830b16ae 0x25540b088e706da 0xf3409184df02a6) (w 0x2bc35d4187810e 0x2ef20c7c65b05da 0x21c1e641af87fa 0x53c3fd86ee843b))) (q (q (w 0x216447183710fa6 0x249c45f895b0b66 0x1af435d89450df6 0x21da0a7c65b05d2) (w 0x48c07881131a76 0x2d5c0c7814e84ff 0x2554258836d0616 0x61c4a2821d0a5a)) (q (w 0x48c0b088e712ae 0xba46608954829f 0x1a141e883cd0ee2 0x239c043865b029e) (w 0x25820a7c12302c2 0x53e043814f19e6 0x19c13c8319148d 0x19e3da833d0bce)))) (q (q (q (w 0x255c0c885cb0c9d 0x88c0af895900ce 0x97c12c806d0432 0x79c157895512c2) (w 0xa94193876d05d2 0xdb404383d1079a 0x48c47388bf0cb6 0x25140a98e4c80cf)) (q (w 0x53c0338119010f 0x15ea033c1610246 0x47c13c414f9ac6 0x48c2c6808682c3) (w 0x182415c8044830f 0xe54490421d841a 0x7ac496429590e2 0xccc0f481ed0d8e))) (q (q (w 0x15a455941eb8672 0x21dc4b082b9872a 0x134c00a42bf92aa 0x1b6463b401589aa) (w 0x105c57a850a866f 0x1e221abc5a10d46 0x1bec064404d809a 0x105e2c58ca08193)) (q (w 0x1ad220ec0d7026d 0x51c0af4463894a 0x83c3dd449580f6 0x134e023862e8943) (w 0x14652680510b31 0x165401e846f0b11 0x14e6021862e88df 0x19fa2c4c4b10c25))))) (q (q (q (q (w 0x11fc4e3458b83ce 0x197c5ba447f8872 0x137c13381528b1b 0x257a2cac2671bd6) (w 0x35442be45a7933e 0x6722bec59b0b6a 0x1220cec5270b2a 0x191c2be819d0fda)) (q (w 0x16540a982530822 0xdac29687750a4e 0x149c2c1894e8afb 0x15f629685c90afa) (w 0x4c3ba8a230ec9 0x1d3419045838a4e 0x94c0ce80490c7e 0x160c1b5852d129a))) (q (q (w 0x15f429385950b02 0x10a408c89e4833b 0xea451c872b07a2 0x6743ba85270b2a) (w 0x80e10182a4833b 0x40649781010fa5 0x247a129c4cf169d 0xe844d4432199a2)) (q (w 0x285c420843c8853 0x7ac1128dba887b 0x1b1c186830f03da 0x7ae32583330672) (w 0x10e421880250099 0x8965358480809b 0x62a19ccc931221 0x183416189890ac2)))) (q (q (q (w 0x113c17a88848afb 0x160670887d285eb 0x244a237c46f033d 0x21da2c1ccd100ce) (w 0x18042b48945089a 0xd944b081150322 0x19c489844519a2 0x61e0c389570246)) (q (w 0x9dc02443658a4a 0xc96192896284ef 0x17e2226c20f0549 0x2bec1f984db13ce) (w 0x1b8c0f3820f12c6 0xc6c13c82a50406 0x15441364595822a 0x83c4b186f307c6))) (q (q (w 0x27c08a82a50406 0x251c294896b0b2a 0x61c2938365030e 0x165618d827884db) (w 0x251c13c833d0649 0x41c08f8595013e 0xd9413685271086 0x11d4615426d830e)) (q (w 0x46a192c31b0b22 0x258a08dc64706da 0x194c4b280490016 0x258a23ac6470cbe) (w 0x1b9c13c43e387c6 0x79c3f345958da2 0x197c1b682a5079a 0x57c036807d0092)))))) (q (q (q (q (q (w 0x2b2411745b192d6 0x18d4337833d0eaa 0x1244210870d0c62 0xcf41f1809e8b6b) (w 0x238c6c043e38636 0x8bc10c831904ba 0x12417480190b6a 0x2e1c0bc83f08b6b)) (q (w 0x1ac42d82d7014a 0x96412f821900ee 0x16d40f3833b055e 0x6400b804906da) (w 0xcee4b582e90842 0xfcc117826b0975 0x2c4ed89630632 0xf340ae83e30676))) (q (q (w 0x25ac00c847507a2 0x24542d8811110f2 0x51c4a385290ab2 0xc641f1822e8677) (w 0x216c3b088e310f2 0x39c12c807703ce 0x191c174836d0446 0x1a1c2ad8b5481cf)) (q (w 0x21e434c86bb0d12 0x4444b184b51752 0x57c1b8824510b6 0x12403e89db060a) (w 0x191c1e682e901ce 0x156448a833b12ca 0x25ac0a38019125e 0x74a073c9470a52)))) (q (q (q (w 0xfcc2c5433b8796 0x91418c8963045e 0x1a43ac852087e3 0x1dac37c87770dd2) (w 0xf8c1f881d103fa 0x44443c833b07ae 0x51c00c807d02be 0xfc6306852912d6)) (q (w 0x3c40f38df109d9 0x12ee1f18279045e 0x36c3b0878712c5 0x1b1c36484bb10f2) (w 0x88c08d834f0612 0xe7c1f8804906da 0x1f421f8c52912d6 0x79c25dc85b00da))) (q (q (w 0x4443b0849502be 0x12ec0af455b828e 0x6da24ac147092a 0x3c458489630416) (w 0x125600c81e7092a 0x148410c875b0c69 0x8bc18486e9069e 0x1c341cf8147067a)) (q (w 0x11fa248c4910842 0x15b41a78a37049e 0x2c2426d86c903e2 0x12444b183f312e6) (w 0x21e424a82a501e2 0x259c023836d0ab6 0x11d41f88965073e 0x251c073852912d6))))) (q (q (q (q (w 0x6419d826e83e3 0x79c584433b847a 0x258c078833b08ff 0x12403e800b02be) (w 0x51c1f8896503e2 0x14a44b5847501ce 0x5742ca400b928e 0x1c34210863500d6)) (q (w 0xdb463e41f1828e 0xcee036807d0092 0x46c4b182050091 0x1ac07884091612) (w 0x46e0f3833b02be 0xf8c1a78309045d 0x12443c836d0446 0x46c15282350222))) (q (q (w 0xb8416a81f112ca 0x51c0058a3105c6 0x25ac23a80e7073e 0xd1a005c9470a52) (w 0x44443c847f07c6 0x16c4b1815f01e2 0x2c48a87b70f32 0x25ac0a3801908ea)) (q (w 0x9b407389470a52 0x61c293818706ca 0x166c36e8ac88017 0x2f1a073c5d301b6) (w 0x174c204813d09b2 0x46e2588a7f0042 0x5760f3815d0549 0x1b403d807f0235)))) (q (q (q (w 0x38ac4c8411b8e12 0xba408d84b10bb6 0x46c29282f48237 0x5c2a3411b8e62) (w 0x3b410c862d06e6 0x96c33787290566 0x56c10582b5132a 0x1d643ab81e70a4a)) (q (w 0xf341528a07077a 0x46c08883d70b2a 0x1cc438985c90e12 0xba4024836d00da) (w 0x97a076c00b030e 0xdb403680ed02ba 0x3b6024865b0092 0x1d844298d2710e1))) (q (q (w 0x245a01ac03500fe 0x244408385230f6a 0xd601a8525107e 0x46e0a483b70ab1) (w 0x1bcc48b4035806a 0x349c073887082bb 0x2444429815d0966 0x16c02e87b70672)) (q (w 0xd40a3852500f6 0x2c0c380ed0e62 0x39e2cd8ad4806b 0x44408c844f15a5) (w 0x20fa076c59b0016 0x57608381150236 0x1bfc29084c50fc1 0x51c00c80f10e22))))))) (q (q (q (q (q (q (w 0xe9c1768aae8033 0x1f4c0e4848b0912 0x1e142ed85d30fde 0xfd426584a3001a) (w 0xe3c27784eb0c5e 0x644388297072e 0x17740c3892f008e 0x44408c844f01e2)) (q (w 0x61c32d815d0016 0x4dc57283de8033 0x18bc00685a50f42 0x24bc02383f515aa) (w 0x13ac26584ef0ce6 0x1b0439f8021055a 0x2c1b68a8b09d6 0x41c08a80f10032))) (q (q (w 0x2c0888119089e 0x3941e581c6801b 0x224c64b8019814a 0x172425885db0392) (w 0x4442278d2710ae 0x51c08c828313be 0x61c076800d0506 0x2442006c0490016)) (q (w 0x6a023c5250236 0x20d401184b11436 0x50c09e81471126 0xdb44a6815f024a) (w 0x51c07488348037 0x1d84394815f041e 0x6c2a882f50d2a 0x1cc402480470a4a)))) (q (q (q (w 0x12c43c184808037 0xba40cb819f02fa 0x1d841e6803b041e 0x11e1048299036e) (w 0x21ec44c81c914d1 0x197c2b08047089a 0x51c01086fd0092 0x57c0a1851d027a)) (q (w 0x61c01a800d0036 0xea42fd400d8016 0x36006809f0636 0xe240af80e90c51) (w 0x276c13483190e5e 0x80c0fe81b7079a 0x6e00981110ec2 0x4f40a382030041))) (q (q (w 0x9a40db83cc806b 0xd40af82a503fa 0x189c2f440358026 0x1cbc18c87090b0e) (w 0x37b46c8806a808f 0x1d9c02386e50a26 0x5e2023c72f0e12 0x11a035c5c30b72)) (q (w 0xc64117826104d6 0x107c21086ae808f 0x1d9c02386d30a42 0xc64397838900d6) (w 0xf344ed82fb048a 0x11ca023c0130e12 0x19a4290833d0dd2 0xd04137823d00d2))))) (q (q (q (q (w 0x281c3ac83cb03fa 0x1f402387090e26 0x4540838021028e 0x6c00981d3006a) (w 0x2022006c00d030e 0x344443140198032 0xf4418c83848037 0x41c0b0403587ae)) (q (w 0x1a66768862808f 0x1ae09e8147127d 0x273c3938325156d 0x25d40fb809f067e) (w 0x228400c886281db 0x176c2cd81c9039a 0x12c446b85c915aa 0x11c49f81111106))) (q (q (w 0x664a884a1067a 0x170c1a18b650521 0x220c0af805d0a42 0x744585886319da) (w 0x82c3748319036e 0x1c2400c82a504f2 0x11c49f806b11ae 0x254407684a1067a)) (q (w 0x340c385290a4a 0x28745f640198016 0xcf400c809f139e 0x14944a888d701da) (w 0x660c3800d0a52 0x15442b08591013d 0x14944a8801900bb 0x61c005800d0a52)))) (q (q (q (w 0x3602e85d28017 0x15440cf899d07d1 0x166c00689510ba6 0x292416c84b70ece) (w 0x7444b583cd1616 0x7441dd811111ae 0x1ba418c820b001b 0x36c3b087490dc6)) (q (w 0x1a200cc9ef11ae 0x15a446b81b71616 0x1d2446b800c80bb 0xcf413c86e90dc6) (w 0x14cc3c0893e801b 0x14040b240db8e8e 0x20540e340ed8016 0x15c00680471386))) (q (q (w 0x57c706833d0f6a 0x14043f580db17ea 0xf3415780ed0016 0x2eea006c2a5077a) (w 0x1245f180478ad2 0x15e25089750d0a 0x2f8c02b85cb1105 0x25ac00684a112ea)) (q (w 0xa94076804903ce 0xef41e8876d013e 0x1b3c3718278801b 0x252417a819080af) (w 0x64444c40db928e 0x2c1c61782f51a36 0x2a083c0db0006 0xa940ef8327110e)))))) (q (q (q (q (q (w 0x3ba08dc7690932 0x25d4005840500e6 0x1cc66e891e80e7 0x9e419e8b211106) (w 0xc9c4b5800d1142 0x126400582a503be 0x34407891e80e7 0xc9c0f2876f12d6)) (q (w 0xc6400582a503be 0xf3a039c073062e 0x3be0db81d116be 0x3bc10581fd0cd5) (w 0x77c16186f70ede 0xd415241378632 0x2f8c023896a806b 0x25d434281570092))) (q (q (w 0x65c0be8728808f 0x79c5cf80471106 0x360ab800d054a 0x74400c805d1105) (w 0xd44e7800d0416 0x47c09b896b12a2 0xc9c02b87490632 0x3603982a503be)) (q (w 0x3424c876912a1 0x17c444c400d80e6 0x13fa00cc96310f6 0x41c0c885510bda) (w 0x82c0fe8b010032 0x41a00cc73103ce 0xc9c39881570d1e 0xa940ef800d0016)))) (q (q (q (w 0x2454302885a806b 0x281c0e88b0b0bb2 0x1b5437483170032 0x46c18c800b064e) (w 0x12415281df001a 0x281c3b3859b006a 0x15c3a4800b0032 0x1b5415281df064e)) (q (w 0xd6006811b0dd2 0x65c4ca88e30135 0x1d646828b65079a 0xaca023c1e503be) (w 0x11c3b38a07056a 0x15c3a4800b0a02 0xc6415281df064e 0x3352023c11b023e))) (q (q (w 0x6202ec3f7143a 0x2c50383bd008e 0x17404f86e9064e 0x77c006811b0daa) (w 0xd200cc749054a 0x1b5402e809f008e 0x1d2415281df0236 0xdb45728100806b)) (q (w 0x1cec61082ad14ca 0x1b0426785510e7e 0xc06d8db10c4a 0x8401184a10cb6) (w 0x5ec4e18125027e 0x47c18b86e90016 0x2a8c36a805d013e 0xba402480570e92))))) (q (q (q (q (w 0xabc18382d7057a 0x24dc389832701da 0x46c18c82a503be 0x6401a83cd001a) (w 0x65c0dd815e808f 0x17610a8b9f0786 0x14cc1408cf909fd 0x1714157804700ba)) (q (w 0xd407683cd1546 0x2c28080190ece 0x77c19380570e92 0x1ba436a8713054a) (w 0x214a006c00d0236 0x6648a888f05ca 0x77c0e882d90799 0x3408d8319054a))) (q (q (w 0xd415783cc806b 0x1d5c1eb4035854a 0xc640068035070a 0x22ea006c2a50236) (w 0x16a444b40358ef6 0x3d438c40478b42 0xa02bc5690e86 0x15c4636405d8cb6)) (q (w 0x1b1439f850b0aba 0x2a0c30d86a30d7e 0x258a039c2230822 0xbdc0c08ba90d0a) (w 0x1dc40e983828137 0x1cca06dc0b50c1a 0x2294024885716d2 0x36c488877103a6)))) (q (q (q (w 0x2d400681191456 0x14c44f740db8016 0x36c298843281db 0x3400584c7080a) (w 0x36e00680db01da 0x3408c800b110e 0x1fcc17a8a6881db 0x74c42b866b039a)) (q (w 0x3b43b786f7114a 0x46408889df128e 0x36c05a860d001a 0x18843768878816b) (w 0x2c05a811101e2 0x12205ac00d01b6 0x150447d407d80fa 0x19644be863715ba))) (q (q (w 0x2d40068119022a 0x3b618b819481b7 0x44444180f10dd9 0x2c06d8003001a) (w 0xd43b888a481b7 0x3408c80db110e 0x28bc5d441018016 0x1246ba8b690302)) (q (w 0x40442b870707f2 0x196406f809f110e 0x2444005818b006a 0xa0c05a894b01da) (w 0xd6006811901b6 0xb0c4a586ed10f9 0x44408c80b5006a 0x2e005800d01e2))))))))) (q (q (q (q (q (q (q (q (w 0x2b542d18bad1135 0xb0c3b7853112ca 0x106444e832a801b 0x3dc65f83bd0756) (w 0x168c2ce85a1135a 0x131c005898b147a 0x14f201ac561001a 0x27e18580491aca)) (q (w 0x2c44b813103a6 0xa2c65f83bd0a62 0xd4006876f0586 0x14c465d8914801b) (w 0x2da006c035001a 0xc0c50780d30926 0x48a01ac07f0512 0x1c4c00680b58a52))) (q (q (w 0x3420280b4801b 0x14bc356800d8e26 0x4c43828892816b 0x62c469800b013e) (w 0x48c006816d1222 0x74a04fc7130a52 0x366402482c30516 0x252400580b50d0a)) (q (w 0x34389818b013e 0xe546b0400d8ede 0x36297800c813f 0x75a05ac2730091) (w 0xdac21482eb00e6 0x2f6a039c3950cbe 0x27425284590a0e 0x1de42db818f0fea)))) (q (q (q (w 0x2ff40f681ef000a 0x1334267836b0616 0x11e421a40b7871a 0x1f4c03a802d037e) (w 0x2dc4eb81670f2a 0x133c26687c9071a 0x2ff432f892f0d82 0x2de1b5830b16ae)) (q (w 0x12ac365871f1005 0x10e459681d70816 0x318c0168223086a 0x12ac14240db80ea) (w 0x37e38f87351006 0x1a145658e0f0ae5 0x121406f86cb03ae 0x159c311850f169e))) (q (q (w 0x1f5441c80db0efe 0x290c70387cf0fa6 0x2ff432f89d702ce 0x36e1b5830b16ae) (w 0x9343658665190d 0x1f5464c81d51072 0x7b418580050f9e 0x14dc1f040df83de)) (q (w 0x2ba439f83290d16 0x1c842148e1105d6 0xdac1858bfd071a 0xbb4216825c81db) (w 0x3b406f818f0436 0x2d5c32f892f0822 0x7b405b836b0616 0x4c46b440ed83de))))) (q (q (q (q (w 0x41e0158bc28203 0x446321865912f9 0x377a08ac72717f1 0x7a08cc91300a6) (w 0x22208dc5b90b7e 0x18ba044c58f0afe 0x6c208fc6ab00a2 0x6f2091c7090286)) (q (w 0x10140a8413780be 0x51e36e8358827b 0xc5201fc709007d 0x1c1c2c241518cf2) (w 0x5761b48d3c82af 0x1ffa0b0c07f04f5 0xd8c1d941658e4e 0x5e633a8c1082db))) (q (q (w 0x266a007c00f0069 0x22c2b540358ca6 0x58e383816282f7 0x120bec64d1b59) (w 0x1a2c358400583da 0x2fe49780be830f 0x1220c5c2ff0091 0x7fc02441918602)) (q (w 0x6c617d8048832b 0x1220dbc3050091 0x20c02441bb8cc6 0x20604080488107) (w 0x1220dec2330091 0x8f402441bf846e 0x77e11d804883a7 0x1220f2c2010091)))) (q (q (q (w 0x8e402441f1840e 0x7fe138804883fb 0x122100c26f0091 0x92c123404984ea) (w 0x81612582108407 0xc1a103c24b0425 0x92c33742098496 0x83e125866c8417)) (q (w 0x285a042c24b0109 0x6a41d081b30746 0xc2c54c809d16ae 0xd72108c22306da) (w 0x1bec304421383be 0x358c1798692842b 0x58a117c4870d76 0x378c6ab80090dc6))) (q (q (w 0xda417b865682c7 0x18c189423380ee 0x70c36786df0dc2 0x170c5928983038e) (w 0x2d1211ac1430e12 0x1a8c231423783be 0x8ee252857a8473 0x11ec15a803b0409)) (q (w 0xdac005403b8c12 0x9162088b40847b 0x1c52123cbfb0429 0x1f0c094800100ea) (w 0xccc01581f880eb 0x1f2c1c6830d1c0e 0x65410041298f72 0x7f40aa835c8497)))))) (q (q (q (q (q (w 0x96e09f837a82ab 0x18ec16c869716ed 0x986552880d07a6 0x7f46ab4269873e) (w 0x7c455541fd828a 0x3192135c1bb0bce 0xb4c05a426d8b82 0x6f40e8426f84ee)) (q (w 0x22041df831d06ba 0x5c450c8020837b 0x9c60e181c702de 0x2d2139c239100d) (w 0x100c10a40b583e2 0x9e632a8a5484eb 0x24d41ae82430aed 0x2b429a8cf884f7))) (q (q (w 0x27444b8bdb024a 0x9ec48a83a31932 0x216c0f386090806 0x129412c842f085a) (w 0xdbc12e858d00ee 0x258c37d81bb0bce 0x1adc35d86830d0a 0x25b44b388c31256)) (q (w 0xe7c005850108ca 0x251c16782c70582 0x344b586370006 0x9ec5b3896484f7) (w 0x9ee16782c70c6e 0x344b5864716cd 0xa0e16782c712ca 0xa2e0068a2b12d5)))) (q (q (q (w 0x216c148c1b70799 0xa5e32c86bb096a 0x258c0f386830191 0x196c13c82590d6e) (w 0xa2c4a3829706de 0xb1c167827b0506 0x344b5839f0582 0xb2c52a40c98016)) (q (w 0x225a13cc2ed1af6 0xedc1de89151352 0x17dc106802084f7 0x355c36d81450276) (w 0x96410c821b122a 0xbb415e88c303ce 0x9d401042598bce 0x1adc0a2813b0d06))) (q (q (w 0x9d610c82cb1aae 0x84007c08d001d 0x51409d81410bee 0x82141cd570db6) (w 0x345c0af813b1a7e 0x97403682830486 0xbb415e88c304ea 0x1c1c04d885b0bce)) (q (w 0x9e44b186fb04b2 0x2c1b7865b12da 0x4ec68989148277 0x119402e894704f6) (w 0x25ac1b780c90a02 0x2d9a09dc00b001a 0x259410f86490d4a 0x4ee006896b0276))))) (q (q (q (q (w 0x8646ab81250ec5 0x190410fc6a516ce 0x9664b2800d12d6 0x259400582291499) (w 0x9d412c891484eb 0x19044b242598192 0x9641b58915043e 0x2c006896b12ca)) (q (w 0x62c040824a843f 0x1ba418f85f70042 0x7f40ef86d50dce 0x44c299424b846e) (w 0x3c469d887904b3 0x25ac232896d02be 0x216c32c8e208507 0x166409282830106))) (q (q (w 0x92c48a823d149a 0x2c064813b043e 0x344b588c3057a 0xb44eb40c98a02) (w 0x3064704402d805e 0x1a9c0988e150d6a 0x36d44188a4d013a 0x102c209802d0efa)) (q (w 0x12d459a80d5086e 0x20c421885b0cb2 0x24ac036807d0102 0x8f430680c912ce) (w 0x1404232896d0616 0xbe006896b0016 0x140400581250505 0x1d7209dc02f001a)))) (q (q (q (w 0xadc708821f8f96 0x6ec05a428b8d0a 0xa0c499828b12c6 0x25b411e8967112e) (w 0x2d64b5800b08ca 0x18b417486a1052d 0x1c1c0dd85e70092 0x992141c00d12d6)) (q (w 0x13342888b27008e 0x36402a86c10d8a 0x2c1c34282b706f2 0x684214828312c6) (w 0x2741a8839f016a 0x3244b3892b0276 0x25b4185823d0c1a 0x25ac005850108ca))) (q (q (w 0x21e205ac02f001a 0x57c078879b1a76 0x8640e9809d024a 0x11944b6802f016a) (w 0x344b5800b0a02 0x20a4283823a805f 0x309403987f50d16 0x41c3bc87891c22)) (q (w 0x290c54b81ed000a 0x259c495828b1832 0x2d5c5fe865b0192 0x1404232896d047a) (w 0xbc02e800b0616 0x4ac098800d12d6 0xdfc0c18c24816b 0xe5406180050e42))))))) (q (q (q (q (q (q (w 0x2dc06d40d98616 0x24ac06c81070277 0x1404232896d12ce 0x8f45fe805d0192) (w 0x4ac185800d12d6 0x2a5c1c6800481b3 0x2d406c818393ae 0x8f406489670256)) (q (w 0x2c280846512da 0x2d6006896b005e 0x259c49580c30275 0x324280846512da) (w 0x174185823d17fa 0x2c8a06cc00d12d6 0x1fd434588290816 0x1de43ca8e11184a))) (q (q (w 0x7bc0f68005049e 0x25b44b3892b01b2 0x196c064850108ca 0x174185823d17fa) (w 0x366006896b013a 0x11944b6896701d9 0x344b5805d0a02 0x133c287848501b6)) (q (w 0x24ac06c80f30c46 0x11944b6805d12ce 0x366280800d12d6 0x188c26781c101bd) (w 0x2a5c0c1824d071a 0x2d404e80d913ae 0xc2c017865b16ae 0x3244b3892b047a)))) (q (q (q (w 0x11944b6860d0016 0xbe006896b0a02 0x5e42958ca90881 0xe3424285430faa) (w 0x2d5c199850f0a1a 0x24ac18784cf01c2 0xdbc32d80c912ce 0x25ac280846512da)) (q (w 0x19943d340b5801a 0x35ec35b823103ae 0x2c1b78c1505d2 0x1b0c67340d98cb6) (w 0x36206dc33310d2 0x1f3c0bc80d98f86 0x24ac06d83930faa 0x2c1b7891512ce))) (q (q (w 0x37e1c68ce081b7 0x183406480db0a19 0x2c1b780df005e 0x344b5846512da) (w 0x5e470e40db8a02 0x13345ab89f101c3 0x24ac06d86c90d82 0x196c30680c912ce)) (q (w 0x25b4005836f01be 0x1404006896b08ca 0x1e141fe898681b7 0x1f543e981ed0ffa) (w 0x24ac5ab8de1066a 0xdbc06f80c912ce 0x344b5846512da 0x11244d2413b8a02))))) (q (q (q (q (w 0x36c21d813b0d92 0x196c02e860d016a 0x2d6006896b0016 0x36e28784850a19) (w 0xc7c42d805b0b5d 0x275417b8d5702be 0x245402381c10282 0x344b5865b005e)) (q (w 0x11c2058510808f 0x1102023c0b501e2 0x14ac3458e070e46 0x3844070865080b7) (w 0x13345ab841300b6 0x269428886c1099e 0x5e435a40b58a1a 0xb2424740e182d6))) (q (q (w 0x384255842d13e2 0x21a209dce111c1e 0x1f543e7817901b2 0x24544b3892b0a56) (w 0x21a455440d98d1a 0x1a2c06c838d061a 0x140c09d86650d0a 0x183406489671256)) (q (w 0x2c1b7865b005e 0x25ac280846512da 0x1fe41fe40d9801a 0x16c4038001130e) (w 0x1942000c6850d16 0x1334000873b08b6 0x364287810d099e 0x17432d8047016a)))) (q (q (q (w 0x3244b3892b06de 0x11944b6860d0016 0x6006896b0a02 0xa4c37186e7075d) (w 0x8dc0fe81df0512 0x11e1db87070496 0x90c4218d170bfd 0x246ab885b063e)) (q (w 0x44a381250136 0x2454023836f00ba 0x25b44618707005e 0x1404006896b08ca) (w 0x2d743b340018016 0x1b8c10c8b670d42 0x1c2c1db80091aae 0x25ac00089650c92))) (q (q (w 0x1b14039402f801a 0x41c208878917ee 0x290c54b81ed000a 0x4c40958b571832) (w 0xc2c54c8bfd179a 0x24ac092802f122a 0x192400180c912ce 0x44b2800b06de)) (q (w 0x25ac280846512da 0x1924122402f801a 0x344b5800112ca 0x1a8428c405b805e) (w 0x10442888af70b36 0xedc02d821900e7 0x192401784e5122a 0x2c006896b06de)))))) (q (q (q (q (q (w 0x1ca017c00112ca 0x25941db8d57024a 0x116c39d405b8002 0x1ae40da80738d16) (w 0x144408684cd0912 0x24ac1a88b4f1526 0x1404232896d12ce 0x25ac185823d0192)) (q (w 0x2594208800b001a 0x363c09440b58002 0x16ac22d8ca5102e 0x1414365871f18da) (w 0x11944b689671256 0x324006896b0a02 0x2594208802f0016 0xe3470440d98002))) (q (q (w 0x1ae4039865116aa 0x3644c586c1099a 0x25b44b3892b0d46 0x1404006896b08ca) (w 0x1044017800b0192 0x8f4308800112ca 0x2c4b2822b0616 0x405a81310256)) (q (w 0x16c48a800d12d6 0x6c45a940d98432 0xe541e688790316 0x1afc2cd86b91bca) (w 0x3644de86171c02 0x4c4095827b112e 0x104405a8125069a 0x245411e830b0456)))) (q (q (q (w 0x25b4461892b00b6 0x344b5850108ca 0xbc00089650016 0x344b586410432) (w 0x379202dc00112ca 0x4c464c80a31832 0x259c495823d149a 0x1b1c213802f0192)) (q (w 0x2d3c00586bf159e 0x191c208861b0d8a 0x1404232896d00b6 0x44b2800d12d6) (w 0x1c2c1db8752805f 0x166c092802f122a 0x1a84362898b169e 0x191c02d8b670c36))) (q (q (w 0x2594208800d12d6 0x1c2c40c40018002 0x1a440fa85f4805f 0x2d6000895480b7) (w 0x59408a85b91bad 0x32646181570dea 0x3f443c863b16ed 0x744b940d981e2)) (q (w 0xd7c4b183f301b2 0x7623280c902ae 0x2fc0f68c6313ad 0x88c54c8b570193) (w 0x49c096836b0616 0x3f42b18a7081b3 0x14ea094c1ef06de 0x4ee1b7896f0a36))))) (q (q (q (q (w 0x290a0bcc3b702a9 0x274c58841b586d6 0x3344488423183de 0xaa400f4237833a) (w 0x86404e423b86aa 0x34425480ca847b 0x1a846c889cd05d2 0x1f4040802081a3)) (q (w 0x145c57780ca80fb 0x9dc02482b50103 0x51a065c0830322 0x320c55681550c3e) (w 0x5562e183c713a2 0x13607b84e70099 0x1e2419580271779 0xe6c0968127048b))) (q (q (w 0x298c0268ae913ae 0x176c5eb88410ac6 0x12c4185836b125e 0x3854351844084cb) (w 0xe942a9855f009a 0x24bc0d483a11436 0x3dc1b580fb0962 0x1a8c20640fb95d2)) (q (w 0x35fc2e98a6304f7 0x166402881a70356 0xdac4978ae901f6 0xa8465340fb8962) (w 0xe841d182868507 0x154c1228a628527 0x9140268a94848b 0x154c13d8a630656)))) (q (q (q (w 0x69c0d581270ba6 0xa0c149859900a2 0x24bc13281c901f6 0x10e2026c4b106d6) (w 0x13b401384c90b12 0x3fc01689d709de 0x2c9400f40fb925e 0x3c423741a79a66)) (q (w 0x15841f5803d09de 0x91635f87e88357 0x336c11c873918b1 0x9ee09f860a8473) (w 0xa5e1eb818b08a5 0xb7c5b542998eda 0xa8646483b70d5e 0x166c22a42a5944a))) (q (q (w 0x228c007886519e2 0x62c371827702aa 0x1f40de89fd032a 0x2e840a48de30042) (w 0x25b449083b702f2 0x55600987090532 0x7fa152c2a51231 0x1b8409141ff8432)) (q (w 0x18e0e3898300c6 0x311445183bd0286 0x25b44c2897f009a 0x196438481550532) (w 0xcb439f41558016 0x12c30d86bf18b2 0x201c29c8415086e 0x2b540f182ab0b3e)))))))) (q (q (q (q (q (w 0xaa648a85610962 0x524010807d1af1 0x1f52156c1791742 0x1a9439f8d8f071a) (w 0x186c30e86c70d7e 0x14e420a84370096 0xaac2cf88070882 0x15842588ad503c6)) (q (w 0x211a025c9150552 0x89a154c87906ce 0x3c154422781fa 0x5241568021037a) (w 0x68402581791742 0x2c113892f0026 0x223a025c5010bba 0xaa61d58235055a))) (q (q (w 0x378c14784250245 0xaa4438886702f2 0xab443e41238756 0x89c091804b1232) (w 0x1d3a025c6590016 0x48e20a812d0456 0x3dc0218e0904e5 0xdac185867d15d2)) (q (w 0x1a8c29c87ce82f3 0x2ea435d8739015e 0xba40db885b096a 0x259c0bc838d0726) (w 0x8e408e422b83c6 0xe7c13a87cf0086 0xe4c1c6822b079a 0x78c34d896702f2)))) (q (q (q (w 0x2c1b58123125e 0x5e41228ad8823b 0x8920bcc36b0616 0xf34174818b0362) (w 0x1aac11c811e844b 0x12c40bc8225073e 0x1c2428088bd0ac2 0x78c1b5892f0026)) (q (w 0x5e61de8234823f 0x18a08fc11f112d 0x47c1de81430b86 0x19640058709023a) (w 0x5e444d40638096 0x18c4b2887d0d36 0x2c0aa82270096 0x18e0c58a068097))) (q (q (w 0x32ca025c5270095 0xbd410c839514de 0xab45b5895310ea 0x1c244888299076e) (w 0x4764a58647128e 0x374c53586a1184d 0xf34174818b0362 0x9c01289d6823f)) (q (w 0x1f3a012c02d177a 0x8a43bf879501be 0x1664526829d024e 0x9e1b5839f140e) (w 0x47c0db859b0c05 0x224c0918027079a 0x253445d817f02f2 0xdac14c89531246))))) (q (q (q (q (w 0x191c4a3811d004a 0x2242013c04b1296 0x254c491887505ea 0x251c08e8299004e) (w 0x126a013c04b1296 0xb62aa85650e72 0x2a025c3b707a9 0x9e7258527004e)) (q (w 0x9c08ec771052d 0x48e2658d1c804f 0x55659280ad003d 0x89e2b08a8f0fc1) (w 0x8ae515852702a5 0x1bc401f8745003d 0x8e6009876d0e4e 0x1bd401f8115003d))) (q (q (w 0x916009876d0de2 0x9ce4b28b3312a9 0x69a0a9ca2b02a5 0x9d60488093140e) (w 0x275c06f8393134d 0x1dfa14ec36b15d2 0x27c4403838b0f1a 0x21046d78bd90553)) (q (w 0x180c64042ad8392 0xad6342809e855f 0x145c15d846b0979 0x19c2069c09101a6) (w 0x2bbc31686310842 0xb060418aba8577 0x2daa161c2991241 0xb0c163c3b703be)))) (q (q (q (w 0xd448b42c3804e 0x47a01ac56114ca 0xa5c00987550eae 0x62c5358514852f) (w 0x32c00c42cf879a 0x6ec2b08a07077a 0x6fc1674019804e 0x32e383862d0c56)) (q (w 0x179c0dd8019052e 0x9c0098659006a 0x6601382c70586 0x9c00c82c71229) (w 0xf3c350870e8033 0x374214bc76d17d2 0x2bc24386870d12 0x6c46e986bd03a2))) (w 0x2f941e682e90316 0xa5c4bb8b9d1b3e 0x24bc01380130962 0x587))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,66527433515093),(2,2150150837085366486082543937691666),(3,88859811269310238687559699),(4,12282380438),(5,52),(6,249),(7,95118360191109),(9,163),(10,117112150016204),(12,67707778953200576051462184),(13,74958714018885524955725853),(14,633901773195609960941429194805),(15,14631420108),(16,9798992004),(18,4464580493528963391493),(19,126458065264680),(22,20771297059783058263214789185864417324),(23,842273747176308898),(26,68915486895893173620088886),(28,120956816408709),(29,40546241087151246336802813209815195689),(30,14228693133),(31,140752925188311),(32,73753035317191154599231637),(33,14647097636781151133702),(35,1040449173949005864),(36,1044931881714384936),(37,17181368496),(38,20605488368702962082407080769865818143),(39,1130524467044843668),(40,4464391319804625461255),(41,139102516093015),(43,37782510923156916854439965),(44,104465886683271),(45,4612154448320548741165),(46,66526292647977),(49,12819243048),(51,14362001463),(52,9150233644883486933021),(53,1117010915222388856),(55,57179302404103),(57,563017030610559046),(58,65965048913993410947539735840538566687),(60,31435871731116694447652880),(62,9799016488),(64,6494006101954683568264),(65,9731907624),(66,648593671881523241),(67,117661972242518),(68,9335047910076594757686),(77,609134203786536521246768963601),(78,544965795038674966),(79,563009333559205917),(80,57429953892933430041256076),(81,47834259185671),(83,9224480036175314411670),(86,932349587141869713),(87,544996581498593327),(88,74357461319992923332534415),(89,927845989125062799),(90,15034138720),(91,20771641868170937930747352789853478940),(93,31434137561511938664620039),(95,2150148362716445149295238034014212),(96,623991905946860888497117528197),(97,2454434025279486026121456887504902),(100,90552633044027232747007406293185866712493564706832390),(101,589329584920792353123966664744),(102,222108194734179),(103,7674683293264038183052),(104,591804860277834054322086535248),(105,67706339931546085571567752),(108,170161290184098419232526340617757106888727),(109,47834259382294),(110,75323526479942),(111,562982392772861972),(112,2535568626940779251235034948288553),(113,614092012668444265344075858053),(114,8264934065977940910215),(115,122603935899733),(117,100067571884085),(118,1393961289187789402345454949764603567545819164),(119,9445859000898546925730),(122,53332488675407),(125,2515318404382685719987197917233157),(128,3468379729814993813535),(131,3099219652964123844614),(133,990909026681462931),(134,67625804152854),(136,16644882537),(138,140754468896973),(140,1139528365683712054),(141,14967038156),(142,1843240),(143,67103315944336610925748264),(144,68726725288027),(145,4501446953481548505107),(148,36573732722541318520512541),(151,1130533264211607716),(154,4990022472859353824103123864969254),(155,113262516691087),(157,5132019151058906509578232826077225),(158,68177841971287),(163,8191322751510859112615),(165,959367336615452819),(166,118208171581587),(167,802217790291429186601531072588),(168,4575346525265165926444),(169,1013427578130604117),(170,7527127353424409182353),(171,1153060608331669711),(174,454896551404675113),(176,882795697455374469),(177,8523395679381341266070),(178,1139536614706045090),(179,31434137593042084462665764),(180,66498963696977144620163212),(181,68724845813801),(182,1107986125325435030),(185,8191340761509711290518),(186,75566055071188231870718099),(188,126458266902685),(189,66801010639403517983391877),(190,563016480653541412),(192,9076829475103979151377),(193,170161290184056315065168550072900196139026),(194,468430990793383983),(195,11954053169646232191025),(197,11879686184),(199,4464472384048028049449),(200,97318390079528),(202,95118829854760),(204,67405731727066671241920652),(206,16980385847),(209,40878588655868438485289966192516472840),(211,7933018790483367010454),(213,623989487468036860482436210773),(215,802216581218022108583528824836),(216,11879702568),(218,544968543952085028),(219,11879456808),(221,128108608659496),(222,824253300681654312),(223,127005338427432),(224,57180980633648),(232,102266259734690),(233,127004801294376),(234,218259904036963),(235,224307217989731),(236,1126026365579485343),(237,216060880781411),(238,16913375373),(239,127005875298344),(240,68727664648261),(241,8389304397),(242,125905692565544),(245,2150190453584659738435983528763412),(248,125905155432488),(251,68726255485013),(252,10773348923201055662084),(253,272365549059270748956002738214),(254,12282028072),(255,1044931881579380775),(256,792724804889280552),(257,1035923583015108649),(258,774709854475821097),(259,1026915284113858601),(260,797232803100098601),(261,136355080077353),(263,136355080093737),(264,20771641868175774113564596029335347231),(265,1040435979809374248),(266,8707894651364685938852),(267,3800484173536549052457),(270,604183958513249633632395526277),(271,3910993502291873857566),(272,2066283061725517570055),(274,609123929282052297711797534760),(275,563003285440004116),(277,123709286195285),(278,262460819745340580137078677510),(279,7383104136294711827751480903393321),(280,633901769136785821773651681321),(281,454893802491289617),(282,1035946124547186845),(283,139103322144852),(284,1139537164931621021),(285,1153048513301020862),(286,752167661915774998),(287,9150125539248090554399),(288,3837314624483391627271),(290,139103657828567),(291,71335072956957909446852756),(292,1035932929870848134),(293,1040432130914795560),(297,56630687481875),(298,9866318133052700175065718083663938710701271752741),(299,609133602644171254339820191764),(300,1117015867252777109),(301,10671546500),(304,77380587615827537025015956),(305,56630687957060),(306,20605488368702961860992092197013946399),(307,16979255381),(308,77380587615812143526608959),(309,1040457422299242536),(310,7933032301282249064593),(311,70126183859667699789512744),(312,549702807765550168858441203844),(313,8486511197878789865557),(314,7932816110357589401741),(315,1044931881580167208),(316,37782769240618845543456809),(317,1076447732250574991),(318,980480549788283978516755890204),(319,64685390333463130842521653),(320,121510330744989),(321,57179973853229),(322,110620697459888932457660457),(323,37480611392548597035008028),(325,309517050082090916853647261726),(326,139104596975789),(327,14430101663),(328,12751872040),(329,307041168601558598952308432924),(330,9297978754047796494389),(331,1139537712069279841),(332,2072616),(333,67101913865684573723173006),(334,20771641868174865869614831122021253124),(335,57179973722149),(336,1139537163992023223),(337,45036471745794748363218985),(338,1139537163991171126),(340,11053788194325089048065172304459215672598304178180),(341,53332488609823),(342,1349339380352905402086789681335772350045536260),(343,67405547498309563947139156),(345,6383285104566225485964),(346,563005485268508701),(347,563005482517045293),(348,4612122898381125427220),(349,609136625549358437523426361487),(351,623989487541639150155258568724),(352,67707446749697457930747944),(353,2542573543651320212248223491988479919037784104),(356,262470492369517728868474404903),(358,252231819058339855),(365,68725651234869),(370,53332488216593),(371,8523251542751781896334),(373,563003834994483255),(376,144297005566904261862805316873531551170626),(378,1135023664799686749),(392,262462028744987703457804894212),(400,139104864895030),(401,120956816334981),(404,232759024621416237632183123972),(405,32039855016569794759639046),(411,130857119236286),(412,9298113876332685008950),(418,73752924150270871906623505),(421,123709420413014),(427,468430992605634639),(429,15099961385),(430,104465886920854),(442,609136323133165816120043143216),(443,12282282143),(444,262474118076930293647676858374),(446,3837283092687923503141),(451,9076897086833086128283),(460,138552828133500),(462,16980361399),(469,12818235422),(470,454893802491289620),(480,999901932285042838),(484,1126035160665809055),(492,100615448461398),(493,1076464776828543126),(494,563005484463325237),(495,17613995154482023720002075248344350724),(498,963850594338021462),(499,950348591616016516),(509,9003042556542897758381),(510,11953940565911115702276),(514,8322211925),(515,563007134804443172),(523,959379431109066897),(525,98531291680774055686422596),(526,10256777031044682653702),(529,549493036447866899),(532,3209999211993493839903),(533,67707926365043374379090056),(542,20771337609740637238354826810035011615),(543,1040435979809374353),(546,14362083414),(549,15101247574),(551,954848891298914397),(552,3984965145965395329103),(557,57180846399558),(558,1139537163924217958),(559,436896997979717663),(563,73753035317191155404906702),(564,623985859362232294356269760648),(567,76170591731938093320798348),(568,10671325304),(576,619044375590827612847171305520),(577,59380607868976),(582,2150163226158272814053233936211974),(587,131407076188334),(591,36573585126067982062493727),(595,3726494533608741871633),(598,495453140394188877),(599,563003284902903825),(604,4464548965582792728607),(608,15034097808),(609,118208171507848),(616,53332488708183),(617,4981098332045319979028),(619,68725986926624),(622,59243416400319521383055493),(626,3800281511003427250198),(652,1071978769857044646),(655,391847256200241171),(657,68726255525973),(661,37782953658532082238308398),(668,982956431121395484359301439494),(670,3800281511003225923606),(671,57179973738535),(674,4464494902046164852741),(683,16980418780),(691,14647106643980540108804),(695,309521583406448604964677025821),(698,995412629462950021),(699,887313592478646404),(700,123709890871453),(701,97926828761958442332684358),(702,9298199461219823001693),(704,122106119953543011462660140),(705,16980295766),(710,4464364293807875080199),(715,1135030266232430748),(716,544969643463712790),(723,9150548896857805537302),(726,262472003637517751443241058334),(729,9003042498809140944913),(731,2535563662182935433296210846433284),(733,1139531116677685405),(734,1134987380178100348),(743,454910295165706260),(744,1040432130444902532),(750,7181353014),(751,262461726513532803099247493142),(754,2150192940043835355005619037085725),(759,5192923322691123707918055683563561),(760,563003285573984285),(761,9150292208173934755960),(763,604184562976222496841069330594),(766,539028040540329225041730897541738329587716),(773,131401304367238),(785,51682885427219),(793,4612100382582213353508),(797,139103053660317),(798,51682885427207),(808,20771662155538044358540889757403488302),(816,2150183033198864486649485104529412),(818,4612240021110173220910),(819,69218862224589580804358277),(829,468422195505823751),(832,1126026915335233695),(845,37783396411918896211599391),(846,130307430383788),(847,138554371571884),(851,1648378493358686254),(853,212951378718400715111855800341),(857,3911164658871674519556),(860,4612235488371809861677),(875,1112493574115811485),(887,97927603565752930164932678),(897,1135025313731870844),(903,97314161885281),(908,309517956628949234728290336797),(909,53331011903505),(914,441397847553171511),(926,31435023072789718611910678),(930,9445872513899338244253),(933,140754468831452),(936,9482725463602595774642),(943,9445859000901499994302),(956,1751936540138848260),(959,1787965337157812228),(962,1823994134176776196),(964,1842008532686258180),(965,9076897086833690296498),(967,53331011903495),(968,1843359),(969,623996741022769880327166271538),(970,3099179116718851145732),(971,3252501),(973,1008892638194090080),(975,3252503),(977,139104663568468),(980,66497340275412816878534801),(981,1076429037398433872),(990,74962403858596472123891729),(993,3252519),(994,9150296695278269636637),(995,3136216739298283003933),(999,1783483730447679532),(1001,1819512527466643500),(1002,1842030525603495980),(1004,14499618272979467206722),(1005,3099219652963989602310),(1007,9076843046385531273315),(1008,563003285440184340),(1009,11327819770381442509541805058016730126481459658758),(1013,1116980128896811128),(1019,3219781),(1020,3252549),(1024,3252551),(1025,14942340130748496445506),(1027,14610298737421724516418),(1032,1117015316825890936),(1038,116004785676310),(1039,2109623162728739484342333489594372),(1040,3187055),(1044,2535563671855190644012429787316228),(1054,963850593599782998),(1056,53331615809567),(1061,15906668685),(1077,53332152672273),(1103,8264789923848340111408),(1106,17181196433),(1108,68912756696696125531791401),(1111,120410818732189),(1113,468427692124217361),(1115,4563738641),(1116,463924093771833366),(1118,7181500513),(1124,16980492471),(1126,53332018831392),(1130,563007134804353069),(1137,102266460979345),(1166,131407545172048),(1174,17613609731753707957505723450309787652),(1175,67),(1176,1117012568181407864),(1179,104466088214673),(1180,1116993323036344440),(1183,1116972980930379896),(1185,614084758006465189480156528760),(1191,1139547059529613432),(1204,74357424408477183532851350),(1209,55531042127892),(1213,1744497694461138658196322716393478),(1221,56631157776466),(1222,436896998114320454),(1223,1035927977974374454),(1227,127005875159175),(1228,468430991934283783),(1230,108313439240333),(1231,56631157776406),(1236,3210012722792375951391),(1240,83021986971678),(1243,981885336094474395),(1247,16980541660),(1249,87421510402190),(1255,17247993976),(1258,100617260621974),(1259,544965795038658580),(1265,96768567296159),(1272,262470492037476332793191841836),(1273,9224444015624163000482),(1277,17181311135),(1278,104465887019158),(1283,1564844),(1284,75566940564456010818404530),(1288,4464566959640202780692),(1293,436899746759041055),(1294,139103590408354),(1296,8191210155471250104462),(1298,16980238519),(1306,1153060609338491102),(1310,50583374045252),(1313,270246767659229220),(1314,11990861078954968186946),(1316,1116994974048518160),(1317,9003056068993060732965),(1318,279253966913970214),(1322,31435797804513967284232230),(1326,436895898602479645),(1327,743124728398888980),(1329,123314344747336099095494722),(1330,1026920778988101686),(1332,6510313504),(1333,138000387637410),(1335,14966071388),(1340,4464503913093844607007),(1342,100615985463432),(1343,53331011903496),(1346,55531511914516),(1347,57181114777668),(1348,3837386668883222863919),(1350,1135033558257049705),(1351,68725651431484),(1352,55531042111558),(1356,463904850171043881),(1365,8560320698775009263749),(1372,1108016365116547231),(1373,67707446749697457930748040),(1375,113260906021007),(1376,9933226007),(1379,131407076245671),(1383,68727664451629),(1384,6510329888),(1385,6510329948),(1386,68725987065941),(1388,563017030140862524),(1389,53332488675359),(1391,68725987065885),(1392,563005484463202345),(1394,274752016621166614),(1395,9150233644883486949407),(1396,544968543952085012),(1398,562997787881807901),(1399,113260906135695),(1400,1843383),(1403,4058752127208035762198),(1410,990887036314615953),(1413,12752117905),(1421,468430990793498671),(1423,463926292661051433),(1429,9076838540034976899143),(1430,563007134804508708),(1433,66527366406229),(1441,9224227823600260079773),(1445,1843390),(1447,56630687973398),(1451,4611938249146934599721),(1452,74961518099658103785185400),(1457,1067478470777610388),(1458,1004404982089474194),(1461,118210252169382),(1465,963870386419851397),(1467,9445872501804105965716),(1471,1134986279256465449),(1473,792725353370058887),(1474,1026899886588960809),(1475,120410953269398),(1477,136354542321748),(1479,1116992766971650089),(1480,12282380447),(1486,1135032458745126981),(1488,1499283),(1489,122407650373614628820762655),(1494,2097311),(1495,3726512549656854413353),(1496,4949452701289053749914950640992326),(1497,4612140914978859687977),(1499,562996686424023069),(1502,57181114761224),(1511,262474118076966323544475885574),(1515,436899197338517535),(1518,544994385696464934),(1520,860244157368016937),(1521,136354743525417),(1527,86321730297989),(1528,5030587284512900145911517152313464),(1529,16980304031),(1531,3837386691973973729321),(1533,1022438075987951764),(1534,3209985700644520271879),(1535,139104731513022),(1536,1130507972356915350),(1537,12282364063),(1538,274752016621166630),(1540,495453140528414807),(1541,66498963696977144620138636),(1543,16912310332),(1546,1499312),(1548,3910993503941141299230),(1550,17181311039),(1552,8389484636),(1554,68725651234845),(1555,1126030763626258622),(1556,124807321936022),(1558,3984965149810598518789),(1564,68725651152941),(1567,468430992672219143),(1568,468430992873758767),(1570,1135029716073283614),(1573,32038858784289677948207133),(1577,16980476124),(1584,990909026547146885),(1589,8228180198764080906376),(1600,1004420928631373854),(1601,118209782366367),(1604,563007134804607024),(1610,66527634972742),(1612,391843957598109715),(1615,1648378493358686247),(1616,990904628500660369),(1623,9076870068535266394247),(1625,4990022465304342219277384483831846),(1627,981886983952621719),(1635,4464548966682304356381),(1639,262463237855265752723526688774),(1640,2072759),(1642,139104731644094),(1643,486445940870610961),(1647,16980287645),(1654,53332488200209),(1655,9335178535359059730605),(1656,53332622434321),(1658,53332622417937),(1660,1031444175731146949),(1665,468429893161099300),(1666,1008928926440464542),(1668,2150098843603716459575852614696964),(1671,52232909922324),(1672,436899746758762513),(1683,68725986533393),(1690,1040432130780577942),(1692,144290690963096147462373815523823667265540),(1693,4612230984222426505236),(1702,130299107868720),(1703,123709958095056),(1704,423386198426705951),(1706,752158319288533062),(1707,12282282134),(1708,468429893093924934),(1711,50583239294995),(1713,59380607868999),(1720,1499185),(1721,60479649480745),(1726,14698553488),(1727,15089819494550180372486),(1730,436900846270406673),(1735,4612100380382988746797),(1736,16040902799),(1739,86321998757981),(1741,117108525678728),(1746,14295171158),(1748,1116979029250982008),(1749,9445872501804105965589),(1751,53331481591837),(1753,436900846605951005),(1754,252559716987521837668862312452),(1755,262463237744553761983627837444),(1759,50583239565331),(1765,1134986279256858705),(1769,60480119644208),(1776,3726494533608876089364),(1778,16616688734915021052845882554951286790),(1785,119687567288493311217205314),(1786,4612068857384821760029),(1790,1044962122311327951),(1791,563006585048571945),(1793,563003286044237904),(1795,562982392772861988),(1800,68726724976693),(1804,4501284810151336255514),(1809,3837174995301750185989),(1810,122601385664534),(1829,123159665344633),(1834,136353804877921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c09389731131 0x12c440f42c781ee 0x992167c92f004a 0xdac1a98a4d0352) (w 0x3c412b42d38616 0xb4c4518c450986 0xb0a12bc353024a 0xb5601381bb0c6e)) (q (w 0x1442cc82c7059d 0xe7c1de82c7949a 0x6ec1b5860d05aa 0x6431b88bd004e) (w 0xe7c50e82c685ab 0xdac3068bf3052e 0x6dc16042978cb2 0x127c0e582f510ca))) (q (q (w 0x12c445182bb04ca 0x47a15dc659117a 0xaec2e182c1877a 0xb5438385e71bfa) (w 0x9c00c82970cb2 0xdac12b42bb8026 0x95e25886590616 0x86416180630091)) (q (w 0x2e745de806d04ae 0x22f414b82bb12ee 0x9c38380130cb2 0x164a024c2d50032) (w 0x26fc08a85b90c76 0x55c00986f502ca 0x166c08f40638eda 0xb3a08fc65915aa)))) (q (q (q (w 0x2934028897b1abe 0x47a12bc65906d6 0x4c34d8257073e 0x158428080270c1a) (w 0x62c0f281fe823f 0x7fe1cf8a07149a 0x126024811f0031 0x7632c876d0039)) (q (w 0xf3414882e9113d 0x6ec2f380cb0d42 0x19641b581bb03fe 0x47e1f983dc8197) (w 0x25b408f80cb12c5 0x4c00c8049003a 0x2c1158e4b004e 0x77c5b580468033))) (q (q (w 0xbbc4f84049876e 0x1a1464482b71c22 0x1fe4400841b07fa 0x210426b8555100e) (w 0x12c41b581cb093e 0xb02065c659004a 0x7fe00988931902 0xadc35a82c505f1)) (q (w 0x106c1fe86851912 0x200c3fc88010fae 0xa42115c4b1100e 0x275c078815f026e) (w 0x2aec577820103ce 0x6dc041822b08fa 0x32c2aa856510ae 0x18340ff81a1093e))))) (q (q (q (q (w 0xa644a98923129a 0x94258850106d6 0x1244888659128e 0x4de00c8013004e) (w 0x215c07880830985 0x127c67682b91126 0x12c409b82f510ea 0xdac14c8953128e)) (q (w 0x4c01380491222 0x188c6da41378032 0x168c08083a30c7a 0x104c03741019352) (w 0x1f0c003877e80df 0x135c6f98ad083ff 0x7e413e8c888457 0x2ba406f87bf054e))) (q (q (w 0x188c194878513ae 0x8920fcc56f06d6 0x7fc11581f90b9a 0x196401281010962) (w 0x224c12083bd06d6 0x12c432c80250202 0x248c4a687070c1a 0x9c024891106d6)) (q (w 0xa72112c0190026 0x1664081873d0516 0x1e5c3e18567000e 0x8944a2410386d6) (w 0x251c14c8953026e 0x4c02440198032 0x2c08e80188093 0xf141ed89f28033)))) (q (q (q (w 0x125c0a341378512 0x4dc1ae89fd184e 0x51e1cf8bfe826f 0x8961228b1f122d) (w 0x9064648ac71aad 0x8962df82a10449 0x1e3a0a3c709028e 0x8c409d4257882a)) (q (w 0x64009876d02ca 0x89400c81470cb6 0x219a09dc2a50032 0x1345f988990472) (w 0x1a8430c86c514ba 0x85c5ee839f19aa 0x1c2439882231532 0x99c2c1836f0cb6))) (q (q (w 0x25bc11c887c809b 0x1cc413282310392 0x226c4bc876d0cb6 0x99c2c18bf3009a) (w 0x6413385830276 0xaac2cf848c809b 0x24bc56a81e304ae 0x297c020413b8ac2)) (q (w 0xc2436a815f01e2 0x244328c290b7a 0x6041db81491742 0x2c7c09d89771242) (w 0x6402e85dd06de 0x134389820f0e12 0x8d443840418032 0x4ee490888f176e)))))) (q (q (q (q (q (w 0x51e2cd8ad51889 0x52400486e3026d 0x4c0a383ab0276 0x10400c836f009a) (w 0x39c09b40419c96 0xedc0a480090dc6 0x10448c895912fe 0x6402e804d0026)) (q (w 0x35fc0f489d68083 0x2f5c2eb8a6313e2 0x6a40d98841119a 0x13945ee83a10746) (w 0x88449782231532 0x25fa09dc30b06de 0x64026813b0d36 0x8d4442413b8082))) (q (q (w 0xcbc0b341a99146 0x2d5c65987e11832 0x4d452e81a90ac2 0x2f74384830b028e) (w 0x196c54c839f0446 0x10400c804d06de 0x5e443e41358276 0x4d44bf889b176e)) (q (w 0x641b7804d0276 0x95c01280be826b 0xdbc32d84e51532 0x36fc1858b5700ba) (w 0x25644ad836f0ac2 0x17402081350732 0x33a020c04d0032 0x119c04d885b0126)))) (q (q (q (w 0x37fc43c8963041e 0x7c577896d176e 0x16fc2e185b90482 0x1b8c36a831d026e) (w 0x5245b580091852 0x9cc38480130e26 0xedc00c836f12ca 0x9144b6404d8082)) (q (w 0x3640bc889680bb 0x21e44b2864912ce 0x85c4b1805d176e 0x9cc026891509ca) (w 0xdbc02089651666 0x13629380418032 0x54a02ec2dd0405 0x2dda020c041009a))) (q (q (w 0x4a443880890bde 0x18c3b6891702ae 0x641b7865b0082 0xe3470c404d922a) (w 0x974176852b0cca 0xa140388a7f00aa 0x200c40388370a72 0xaac50d859f034a)) (q (w 0x176c56a81e3125e 0x22632d836f0962 0x744010820d02c1 0xf040e380a9014a) (w 0xeac447814d0286 0x6ac0c088530112 0x17743068013006a 0x1c1c48a83390a02))))) (q (q (q (q (w 0x24845db88710082 0x39c00c836f009a 0xd648a804d1242 0x1b5408a404d873a) (w 0x16e400f876d0012 0xd40a4804d0b7e 0x5241db8162809b 0x355c5f785d08113)) (q (w 0x36cc43288851742 0x2242cd8c4519e2 0x524020804d12da 0x10c496404d806a) (w 0x1c42078436819f 0x2d940cb4071894a 0x90c18e80990f36 0x2e846ab80091a6a))) (q (q (w 0x16e400f8ad510f2 0x2242cd85bf0b86 0xd40a4804d176e 0x641b780410026) (w 0xcc4273837c806b 0x136185836f15d2 0x5d45c384210041 0x5a46504099803e)) (q (w 0x28d206cc4470126 0x1c1c3b68c53123a 0x12c424f85510cb6 0x39e01a80190082) (w 0x26208ac5630971 0x11f406c801f0e5a 0x1c0c093877f100e 0xa1c191859906e2)))) (q (q (q (w 0x157c02682830526 0x63c43285510aa6 0x12c416981cb093e 0x68449780fb04ca) (w 0xc2c1b7865b0442 0x39c08a8885130a 0x26601a80410032 0x18c3b682311131)) (q (w 0x3665f980190082 0x362073c0631131 0x11a206cc0190cb6 0x219413a85bd11c6) (w 0x2ebc07889770302 0x641b7801315d2 0x3ee0a681430616 0x35cc53f85e71655))) (q (q (w 0x2844126824f12ee 0x1444bd821913ae 0x306209ac36f149a 0xf0407d413b8506) (w 0x4d409d87c7110a 0x26140a184b1031e 0x1c1c04c80d91146 0xdbc32d85010082)) (q (w 0x2b6204cc0350032 0x2ea06cc38d0e42 0x27410f80bf05da 0x1a6c06c8d09149a) (w 0x2d5c2b08c211b7e 0x196c49785010132 0xd42a2830b06de 0x75c17540998032))))))) (q (q (q (q (q (q (w 0x33c6bf84e30f9e 0x48c3bf40bb95d2 0xe3439b87cf03aa 0xe8c0fd40bb8176) (w 0xdbc10d80af05da 0xb6c3e740bf8616 0x33e4978dbf0efe 0x28440f784e71659)) (q (w 0x88405f80cf0176 0x196c5ab8545125e 0x137205dc30b06de 0x84200807f041a) (w 0x2a405281d10f36 0x47c04d896310b6 0xf040e3814d034e 0x2ec44b83bd0286))) (q (q (w 0x744b68bb710f2 0x1834009809912ce 0x641b780410e0e 0x13842184099806a) (w 0x26e066822f0e4a 0x82c68184090fbd 0x26c2f581ef1522 0x1dfc3c28827100e)) (q (w 0xa1c57281270ef2 0x86402685530506 0x22f425882d3093e 0x1514497860d0e26) (w 0xc2c1b7865b0442 0x10438380bf022a 0x7c22b80350032 0x13604c85bf0b72)))) (q (q (q (w 0x3c4355826910cd 0x39c3b68a110252 0x1c1c009804d188a 0x641b785010082) (w 0x13604c85c3006a 0x134398869b028d 0x25b2026c099006a 0x259c00e88970176)) (q (w 0xd404c85c3009a 0x7600c80410c1a 0x7201ac5c30111 0x54c725801d8a4e) (w 0x1f3a00ec00b003a 0x10618883a10746 0x4da026c12502a9 0x2437183b70112))) (q (q (w 0x2e0c01040898292 0xabc0498bef11c6 0x166c08d85d3089e 0x2418e84b10112) (w 0x4c5d08b6b0292 0x746688953076e 0x74488801d128e 0x943ca40898a4e)) (q (w 0x378410d81270186 0x2524526859903de 0x4c5ff8165073e 0x251c3848923129a) (w 0x224c1b6865b0442 0x2c185801917e6 0x2522049c089003a 0x1d143418b630546))))) (q (q (q (q (w 0x7242a8887518a6 0x1c9c2588ad1093e 0xdb400e865b0eda 0x2fcc44989470032) (w 0x166c044801d0016 0x30a049c0930236 0x2661b6830b02ce 0x290c083824f0139)) (q (w 0x1a8439c81a315d2 0xdb432d8d730d7a 0x1ce412a409b8962 0x2d5c57489d701be) (w 0x15541b6865b0616 0x1fe40d740bb8aca 0x49c04e804104a2 0x179c04d80bb0f2a))) (q (q (w 0x88401282ad0bd6 0x159405f830b16ae 0xdb432d84b1093e 0x35465780208137) (w 0x1e5419186a10bc2 0x7bc6f086b50bea 0x26c4a4820b0d0a 0xab442b8551089e)) (q (w 0x94065849f1296 0x253438984b10422 0xc2c1108b571246 0x140405f836d0cb6) (w 0x24c4a989470e12 0x7400580890032 0x88c09380c88137 0xdb41108a9909ca)))) (q (q (q (w 0x115c0d740bb8616 0x29340d387fd049e 0x37c60c88750faa 0x25345748d3b13ae) (w 0xef44a9830b16ae 0x63c01288930286 0x24c005809b0962 0x196c044836d128e)) (q (w 0x34a061c019003a 0x744010820d00fe 0x2a41e0814d11c6 0x50c1de81c7014a) (w 0x3cc10f8d388193 0x32443a844f184a 0x17ac0c088570186 0x1c24491894d0026))) (q (q (w 0x224c4a9830b16ae 0x3204258818f004a 0x251c049800b0136 0x7432d808906da) (w 0x35c2db40c38032 0xa2c6f08a4d0b32 0x63c061894902ba 0xc2c04d84b1004a)) (q (w 0x254c4a3894d0016 0xdb400e865b0126 0x22629380890032 0x24e00e823712a5) (w 0x2418e88e31829 0x1a146b186508137 0x22472540c384f2 0x33e2ce8e028197)))))) (q (q (q (q (q (w 0x34e258853f0592 0x143202bc39500ad 0x4c42d185f1016e 0x2ff43ca818281ab) (w 0x32a06bc36f0616 0x18402e40938126 0x5040e381d91802 0x32c578891080bb)) (q (w 0x388c0c14061803a 0x115c5d186230f0a 0x1f4c272894b0476 0x2fc2148131073e) (w 0x1dc45fe865b14f2 0x24c1ad830b16ae 0x25344918089128a 0x66065801d0032))) (q (q (w 0x18400c87911125 0x29e200cc01d0196 0x224a030c2e9183a 0x12c488806113f6) (w 0x1dc41748089128a 0x2c065801d0032 0x761db89208033 0x199a025c30b16ad)) (q (w 0x149400c406183e2 0x24e1288a7e8113 0x3cc3e980710f09 0xae404f8c250e32) (w 0x3282038c3950ad2 0x45c01040cb8226 0x5ac01681ea81b3 0xf32016c0df0962)))) (q (q (q (w 0x1b5467740df8316 0x34d464183cd0dc6 0x71a073c013076a 0x50c650801f0b82) (w 0x4c2dd87a90152 0x2a4136863a8153 0xeb44ba40a98286 0x212c0b48b7681f7)) (q (w 0x127463541158e96 0x47e0ce83208237 0x1404091cda512a1 0x15442ab89888253) (w 0x110c1d8875e826b 0xfc08a818b0d3a 0x1c241eb872718a6 0x158c4418bf3139e))) (q (q (w 0x25ac2a889890252 0xec41e8403f826a 0xf5c393818b01de 0xfc38689cf01df) (w 0x3ba01fc0131312 0x4c4c489cf0e12 0x2a41dc87a881df 0x8cc19a886301e2)) (q (w 0x220c2a8830b06d2 0x2a600981ef0ac6 0x50c05480e7123d 0x2a658f897d0aa2) (w 0x1ac0af806d1779 0xcd443180f10646 0x8fc18583690466 0x15441f980a91142))))) (q (q (q (q (w 0x7bc2b188831312 0x4a409a897517c6 0x48a01fc96b007e 0x25ac01f85010ac2) (w 0x1f3a01fc00d0a4e 0x742054c38d0726 0x4c53540e78026 0x48e00988a4822b)) (q (w 0xf9a09ac01311c5 0x4c49b41378026 0x54e00989e2828f 0x34d20b0c01313e5) (w 0x4c0b241638026 0x59e00985f682cb 0xa6a050c0130141 0x4c13841698026))) (q (q (w 0x11e009804682eb 0x9820c0c0130495 0x4c0de41838026 0xbe009802e832f) (w 0x26a064c0130191 0x6ec12440138026 0x54c0f2820104ee 0x20c0db80e5079a)) (q (w 0x7340e488631142 0x25ac441803f14d2 0x62c0d8816c8137 0x52411f88a11806) (w 0x4a404d83490e22 0x26c54289748137 0x220c01f812901fa 0x4a62808da48137)))) (q (q (q (w 0x25d40b2859b0ba9 0x4a44a880fd0b9e 0x26c5f988a10392 0x25ac2588883007e) (w 0x254407e82268137 0x262444183950252 0x26e293896b0136 0x36a207ec14710c5)) (q (w 0xaac4c080f109a6 0xb94431808302be 0x254404d896b007e 0x20410041298a4a) (w 0xb9443181b70116 0x4a40ad806b03e2 0x14944a881f712ea 0x26c07788a1007e))) (q (q (w 0x2f840c1408192d6 0x1c244be8989139e 0x6b454c408b8136 0x4a62588ad50bb6) (w 0x22c11c80f101f5 0x254411f81291312 0x25f404d803f0a4a 0x26c0bc88a10102)) (q (w 0x49c3bf408192d6 0x149c040408b825a 0x43c06f81748103 0xef40a6807d0986) (w 0x18c206fc09b0b86 0x148c4ba85e70376 0x3ee386842103a6 0x57c04182e510c5)))))))) (q (q (q (q (q (q (q (w 0x37c45080fb1b52 0x14944a88081007e 0x37e4b5809b01de 0x7c4060803d08dd) (w 0x7dc4ba403d8376 0x5640ad806b007a 0x2544077873101be 0x20404d803f0a4a)) (q (w 0x343c0e085ac807b 0x1ae32e86ab15aa 0x7a403582db043d 0xbdc12e825f0436) (w 0x25d4064886300ee 0x2b8448f8b8f08ae 0x262401a81731262 0x2fcc2e1828f077a))) (q (q (w 0xfc28081a10286 0x25ac0408981127a 0x14944a8809b0cba 0x36ac2e74035807a) (w 0x18c0ab89750c76 0x254404d80810eda 0x132c684834e80c7 0x363c19a84eb03da)) (q (w 0x1ae16d830b06d2 0x1ac07f80f71a71 0xda41858d8f05b6 0x25444c0893d007e) (w 0xf7a035c989007a 0x13ac19a81ed0116 0x2063e783690616 0x1f3c04082210085)))) (q (q (q (w 0xe8c1b4830b1b1e 0x24f401f806b0742 0x26244a8803d1302 0xd4450823f00c6) (w 0xd601e852512a2 0xd201ec6a10345 0x2eb201ac00d0a4e 0x117c450403f8eda)) (q (w 0xd44af8989007e 0x1f1444140438962 0x253c0218cdf007e 0x14f2021c0351312) (w 0x712031c30b06d2 0x11dc6c889310a96 0x38c5fd83370b2e 0x7c4201804503ba))) (q (q (w 0x20615a897480d7 0x1cc42e4811700d6 0x294034406b9106 0x57c0e381090042) (w 0x220c2b4806b0fd6 0x64c1c480e680d3 0x1b643738bfb0792 0x25c09780e31262)) (q (w 0x100c02281dd012a 0x101a035c8af03e2 0x25d4334826f03ce 0x57c3f5813f00d6) (w 0x166c39880690226 0x257c08885a31142 0x12c406e406b806a 0x25601a895f0822))))) (q (q (q (q (w 0x1bec3b387ab12e9 0x25403586cd0d9e 0x166c258897d0222 0x181c0f280e680d7) (w 0x13d427d83870162 0x1fac0af81c3038e 0x2560dd826b0bce 0x26e0d881bf05cd)) (q (w 0x26c1e6818b01cd 0x26e1de81b902e2 0x1c1c34086df0161 0x182c55c80e68163) (w 0x2c41e682910316 0x57c09f809b038a 0x25404088830226 0x168c45083bd0b36))) (q (q (w 0x256383803512be 0x5bc44185691a21 0x20c09c88630386 0x26c01c40c180fa) (w 0x57c44180398fd6 0x1bec27c84fd0102 0x12c403580c1012a 0x168c45083bd0b36)) (q (w 0x1ae021803512be 0x762040c0351ca9 0x11c0a083610dc6 0xef4040806b0e16) (w 0x257c2cd85a31142 0x1a8c522406b806a 0x20635e86bb0dde 0x25f204dcb05140d)))) (q (q (q (w 0x32601a895f133e 0x3760af810b00f9 0x2b9a01cc1130072 0x24457340df8522) (w 0x154406f8a07033e 0x2b4c2b488830226 0x15a444180391142 0xe60648ad30aa2)) (q (w 0x1ac01c8ad512a1 0x1c7439f40398086 0x326383806b8ece 0x46c2e3854d0335) (w 0x174031891e81bf 0x5645f8406392fa 0x18ca071c109022e 0x23c02280ef83ce))) (q (q (w 0x1a7c0778214811f 0x1fac201821d011e 0x33b443180e302be 0x2ecc4ba85e70df6) (w 0x1cc418583690f26 0xe41de859b00c6 0x23e02188830ad2 0x38c059c0a70165)) (q (w 0x57c0e385330dc6 0x23c48f81410012 0xef42cd80630e0e 0x23e01c85c9006a) (w 0x31c075875113f5 0x24fc0e381c309aa 0x218c03d807f0fd6 0x179c37d80c919da)))))) (q (q (q (q (q (w 0xda43c98bb312ea 0xef439883490616 0x13fa063c8830ad2 0x1ba429989b70a96) (w 0x70c01980370daa 0x50402c80210012 0x23c063891f1742 0x10c1de859b00c6)) (q (w 0xce01c85c9006a 0x1ba43408b4301cd 0x13e1de84ff009e 0x154414086a90191) (w 0x1fac201821d009e 0x179c08986fb02be 0x18c1b48bb312ea 0x172401a8533077a))) (q (q (w 0x50412c815e811f 0x172401a808f123e 0x39c158819e811f 0x71c1e080b1079a) (w 0x2c608983bd02b6 0x154414086a900d5 0x1ae38383bd0162 0x18c019808f0a66)) (q (w 0xef42e480350b36 0x1faa019c0430072 0x57c4088199012e 0x1ac031408f811e) (w 0x13fa04bc3bd006a 0x25d437d83ff103a 0xd44af83691766 0x5044a18162818f)))) (q (q (q (w 0x169c4be80c7123e 0x23c04b88110b8a 0x15a44a888830226 0xcc56985510ac2) (w 0xce0218039006a 0x23e01a88b912bd 0x1aa43b3872f01f9 0x228438385a319e2)) (q (w 0x1baa04bc03512be 0x54396854f01d6 0xd2404b80cb1262 0x179c67888630df6) (w 0x25f43838bb312ea 0x220c2b08951011e 0x168c56985510ad2 0xd44af83691142))) (q (q (w 0x44c67888630136 0x15a4441856112a2 0x257c2d18ad30aa2 0x218a04bc8a1006a) (w 0x247c49c83231b0a 0x44c0af84b1012e 0x15a4441856112a2 0x257c2d18ad30aa2)) (q (w 0xe1a04bc8a1006a 0x1a7c0cd821509e6 0x37c1818135040a 0x179c37d8cf110c6) (w 0xda45b98bb312ea 0x22842d187310692 0x3414383811312be 0x2b9a063c5c9006a))))) (q (q (q (q (w 0x31c48f893918c2 0x57c047897d012e 0x15844a881130aa2 0x168c56985691106) (w 0x23e01a895f1142 0x135427f83eb1779 0x218c03d807f0042 0x2ecc4ba86fb19e2)) (q (w 0x257c2d1865d06d2 0x58a04bc06d006a 0x8401882b302b6 0x247c5d083b700b2) (w 0x23c2d3897d012e 0x15a44a888830226 0x168c56985510ac2 0xe402180331142))) (q (q (w 0x65a018c03512be 0x2284098891f051a 0x26243d18125007e 0x1f40af4033880a) (w 0xfe08980dc8073 0xc401a803312bd 0x23e1958a3c8067 0x1a200dc0830035)) (q (w 0x254400d815f09fa 0x26044418569011e 0x16742cd83bd0962 0x6e01a895f0b42) (w 0x14cc034c07d1b35 0x166c0e1801b02de 0x6e2e48035077a 0x15a44a8803f1105)))) (q (q (q (w 0x2b4a01fc5510ac2 0x25200dc03f0036 0x3040af853309fa 0x12c401881250b36) (w 0x172401a8033077a 0xfc258801b0ba6 0x4cc09581250066 0x6e01a895f0062)) (q (w 0x1c2c004859b12d1 0xed4109803f15a6 0xc4092801b123e 0x2e84034401b8066) (w 0x254456985691106 0x168c098891f047e 0x257c019801b1142 0x6e0188125006a))) (q (q (w 0xce03d807f026d 0x33e2034c5090e35 0x2aac303802102ee 0x364419b8a4303ce) (w 0x2ecc4ba86fb041e 0x4c423888a080f7 0x23e01a803112be 0xa3451281630481)) (q (w 0x10143d1808f123e 0x49401a895f1312 0x104421b408f8062 0xbdc6a6803a812b) (w 0x135401988630982 0x2c440883ff09fe 0x1b404a897d0bce 0x220c37d811302be))))))) (q (q (q (q (q (q (w 0x15442b0856912a2 0x197425885c9024a 0x2ecc4ba81311142 0xce01a895f06d2) (w 0x218c05280ad00f5 0x166c03481c3038e 0x22841b4812515a6 0xee01a895f0262)) (q (w 0x24c2036c50905e1 0x1b422b80150f16 0x218c0e180ad01d6 0x24f456f8ced0b36) (w 0x197425881251302 0x137c09888a10692 0x25d42f387070df6 0xd44af83691766))) (q (q (w 0x57c537806a802b 0xec00a88830226 0x4c445083bd024a 0x14cc019803512be) (w 0xd42e4801b0062 0xdc2bb4015811e 0x44c0af84ff00b2 0x15842b489511106)) (q (w 0x1ba436a83b70aa2 0x29bc0ec401b8012 0x15242ba89b68067 0x2afc27f89c3038e) (w 0x45c0af807f006e 0x29c01982430042 0xedc3858d571742 0x2437486d50dc6)))) (q (q (q (w 0x2b6c45085330036 0x23c00a891f0036 0x4942e4803512be 0xa0c14340158062) (w 0x32dc170842a8063 0x2440af838101ce 0xce04181b70522 0x220c2a88b59007d)) (q (w 0x288201bc015072a 0x29bc1e0876704f6 0x39c0b886d7006e 0xa440d8818b022a) (w 0xe5444183bd079a 0x218a01bc0150086 0x66c0cf803310d6 0x15442b089510226))) (q (q (w 0x220c56988a10b92 0x168c00a8043072a 0xd44af80371142 0x1dc17b81a28067) (w 0x14e46f940378cba 0x28c2d084e907da 0xfec104403b898e 0x22dc37d82bd07d6)) (q (w 0x24f42b2857d13e2 0x179c43187311302 0xac44ce804e807f 0x1aa401b404f833e) (w 0x44c37d804f0502 0x179c01f803b12a2 0x24f4431823312ea 0x12c41c9838d1302))))) (q (q (q (q (w 0xda41e685a10b3a 0x220c1de80630e0e 0x228400a8043072a 0xcc01a895f0b46) (w 0x36a405040378b36 0x5a41e0805f018a 0xee1de83cd028e 0x218c0198069006d)) (q (w 0x257c2d188a10076 0xe54441859b006a 0x29a01bc0150086 0x240e38abf0dc6) (w 0x247c385814106ba 0x22841de803b006e 0xd44af859b0b46 0x5402183951106))) (q (q (w 0x2b4c39c86bc806f 0x197425880150086 0xf3417480370066 0xba435e403b877a) (w 0x15f4089809b079a 0x2b4c39885510e72 0x267c4be886b10c6 0x220c01d88a10262)) (q (w 0x257c00a8043072a 0xcc32e84b1006a 0x6c2e9403b806e 0x228200dc4b10282) (w 0x6e4af801b10d6 0x13dc504820709b9 0x1fc11f895109e2 0x22846d482030646)))) (q (q (q (w 0x5b45a180651272 0xc0c397802f063a 0x6c4318a491616 0x247c38583b7182a) (w 0xd401980370076 0x5402183951106 0x6e08480d8802b 0x44c0a0814b0071)) (q (w 0x77c20186688067 0x2341008277008a 0x6440418117032a 0x54296896a806f) (w 0x5408e896a8073 0xfe0ee82148077 0x10e00a8b8b12d5 0x25ac11f87911141))) (q (q (w 0x68a027c349002a 0x166383835b0d52 0x11b45a583b11815 0x1e446a78d7d097e) (w 0x12d402c8e250af2 0xba432e80b900ee 0x48c431405f8262 0x5c04285f280c7)) (q (w 0x18c05c805f0022 0x4c429e897d0bce 0x1dc43c883d71142 0x2bb44418ae112ea) (w 0x247c185803b06b6 0x257c01c8951080a 0x4600a896b006a 0x1fac1eb805f1141)))))) (q (q (q (q (q (w 0x220c3b8810f020a 0x14f44be85e715da 0xd44af835b0616 0xe44a88ae112ea) (w 0x262448f8011024a 0xec00a896b023e 0x17c074819a802f 0x5c02c857907ae)) (q (w 0x218c03b82f7096a 0x25f42f387710cba 0x228457089750a7a 0xd6c57688830f22) (w 0xd44af830b0076 0x247c092803912a2 0x25ac008811f1312 0x2e40314011802a))) (q (q (w 0x544b587710022 0x4402780428023 0xcc466783348023 0x360068010802b) (w 0xc2c19987db1485 0x178452583308023 0x11744bf40178d8e 0x22140298876806b)) (q (w 0x1a2c13e86bc8073 0x17346f982db1b1e 0x1ec40e7806f03f2 0x942b781010206) (w 0x34258892f0616 0x177c0768a428077 0x2dc09580db0a1e 0x940c7807101ae)))) (q (q (q (w 0xdbc497830b01aa 0x10e00684b102d6 0x1f62027c55509a1 0x20843d782850d16) (w 0x102c2bd40598f5a 0x1ebc3fb80590876 0x61c46a858080b3 0x20433087f91882)) (q (w 0x10dc01488071006 0x17e03c822c8053 0x244a031c0190019 0x2244ac40658112) (w 0x19cc33b88a880d3 0x30641bc834e80d7 0x1e6044895480db 0x275a03dc1191241))) (q (q (w 0x1fe0068ae9054e 0x262a040c5030861 0x1b044148c090912 0x1ae40f9845b0d7e) (w 0x1fc0da812b1b1e 0x1044185836b1332 0x2161c9800d0c8e 0xc2c042810d0d71)) (q (w 0x2244ab40858822 0x23e09e895a811b 0x91a048c08910ed 0x38442a881e70d06) (w 0x2b3a04ac2db1c0e 0x3204bcb570d86 0x1e429380b50696 0x14b400c4079801a))))) (q (q (q (q (w 0x600680790002 0x1e619881070665 0x8f2050c52500cd 0x6dc0af8201024a) (w 0x1ba051c00d0106 0x36bc6f981ff0cb2 0x28c43281cd19ea 0xccc0f3802b01e2)) (q (w 0xc2c1b5892f0662 0x3409e860d0002 0xf34057870e814b 0x228c09983bd00da) (w 0x196401281010bbe 0x4185836b125e 0xe2c036c00d027a 0x29630680a50722))) (q (q (w 0x54425681db0845 0x1c39e8c9f0f82 0x37cc4198c990a3e 0x7fc3ca80790b42) (w 0x28c432806f0652 0xcc419981e7053e 0x404258813d0616 0x4497836b004a)) (q (w 0xb3c6024007801a 0x177c036812b0266 0x9408080070506 0xe408986590962) (w 0x137c497813d014a 0x14c280830b06d6 0x3430680010142 0xec081822a800f)))) (q (q (q (w 0x4042b786590962 0x34000892f06d6 0xdac09980788077 0x92036c30b001a) (w 0x34000803b0cb2 0x183426f80a10077 0x196445e4007800e 0x1e0068001000e)) (q (w 0x223c0b88d970901 0x39c08a87070cb2 0x6c40c584b10302 0x341d583cd05d2) (w 0x26c148406f8002 0x33c456988530aa2 0x42d18501008e 0x1be003811300de))) (q (q (w 0x57a04dc04710e1 0x299400d826b04b6 0x6dc447809f01ca 0x176c42981c90106) (w 0x15a42e484b11a4e 0x1bc04d80470002 0x2482037c501000e 0x1404029806f008e)) (q (w 0x192023c007001a 0x3400380470092 0x42e48e4a800f 0x34044800d000e) (w 0x2bc58d82d08003 0xdac11482cd1512 0xea003c00d0616 0xee000897f12f2))))))))) (q (q (q (q (q (q (q (w 0xdac03682530021 0x4600686471332 0x24bc2ef80250acd 0x2a4006830b06d6) (w 0x1262d18d50808f 0x1c0428011008e 0xdac3238411192a 0x15bc26f80530076)) (q (w 0xdc46db4047801a 0x6c40c580e7004a 0x24bc2ef83cd0256 0x196006830b06d6) (w 0x21946ac8df319e9 0x3cc051877f1bca 0x4407881e70056 0x24bc03283331486))) (q (q (w 0x344cc830b06d6 0x12445183bd000e 0x372c14140078822 0x15ea032c3cd036e) (w 0x21943fe81cd1b5e 0x3cc05187891b96 0x440f3802b03ea 0x1fc07880651486)) (q (w 0x12445183bd000e 0x2a3404789990822 0x4497803b008e 0x34029836b09be) (w 0xae29680b4800f 0x17a003c067000e 0x2f40c2861b187e 0x1af461c86bf021a)))) (q (q (q (w 0x159426b80731c22 0x2a1c014843708c2 0x24bc02784b106ae 0x448c84111236) (w 0x137c000898f0056 0x21f2014c00d000e 0x217c0e4896f00c2 0x168c4358ad10d66)) (q (w 0x409281411136 0x6c45e815f0046 0x7f45d0802100fa 0x1a846aa85188047) (w 0x2d3c57b859b0d8a 0xc8a01dc411133e 0x49401d404782f6 0x872011c023076e))) (q (q (w 0x65413b86690806 0x65c61486d50316 0x1f401080230012 0x7f45d083b70036) (w 0x2d4000800d0e26 0x3432c80290a5a 0x6c03e8ac08047 0x7f400e8ba10076)) (q (w 0x8c546803500f6 0x3402980070002 0xa62f880b48047 0xfa024c1b7008d) (w 0x7c4201804517f6 0x384402d843c807f 0x178c64486851882 0x12bc2a8803f011a))))) (q (q (q (q (w 0x12442c81cb05ca 0x256c4978033112a 0x1f40fe883d0036 0x244c22284b11742) (w 0x8c0348641000e 0xce398800d0002 0x100c097859b02c1 0x2b4c01b80d103e2)) (q (w 0x15a442c808d0d06 0x21dc69382b5013e 0x20f429687130066 0x12c45d0807d03fa) (w 0x1a40038913088a 0xce00680010046 0x244c0198cd112c1 0x40138023000e))) (q (q (w 0x60068089001a 0x32003c52500c5 0x14c4514023998e 0x9e003800d112a) (w 0x6d44eb80150fc5 0x168c1d18623000a 0xdbc49789a90852 0x34003808f0002)) (q (w 0x160c4b040158616 0x1c11080150067 0x137c006800106de 0x141c53f40158616) (w 0xeb40eb824f0e4a 0x147c3ca878913ae 0xc454c8a4d0b32 0x1c047892f0276)))) (q (q (q (w 0x63c012830b17fa 0x34000836f0962 0x374c383803c8063 0x93412780350bce) (w 0x290c008809d12ee 0x12c4018806d02ba 0x258426f800106de 0x4600a800d000e)) (q (w 0x312c1c5851f0009 0x16006800106de 0x2934353824d1ae5 0x12c40c7836f1532) (w 0x5a018c00d0002 0x98c1078bf707d6 0xdbc389860d0822 0x20200bc00d0002))) (q (q (w 0x33414286cb08c2 0x20cc0188151002e 0x2ba4079877f0f0a 0x16842ce82a9000a) (w 0x1bec2588023031e 0x2644bb81e903da 0x25845fe80110bca 0x23c000836f125e)) (q (w 0x3403d80150616 0x14c2c14005800e 0xac0068007000a 0x1fe40a74005800e) (w 0xe34054873913e2 0xff41ba4011925e 0x10410c824d0ff2 0x445218079013a)))))) (q (q (q (q (q (w 0x9424f85650aaa 0x255c2f380bf0962 0x1c1c185822109be 0x256c02580bb00d2) (w 0x1c006800106de 0x120c049809c8023 0x7844f8808b0186 0x2a439b8121185a)) (q (w 0x9e4596817d1c0e 0x7bc0ae83ad0d0a 0x41b7804b125e 0x56003895b001a) (w 0x5400885690971 0x105c0264011801a 0x34000836f0bbe 0x14403c40158616))) (q (q (w 0x34000836f0b32 0x26c40aa40178616 0x87c04a840307fe 0x1ef442c8015002e) (w 0x12c26f87130df6 0xdbc44a827f12b6 0x3404880070002 0x1443cf841c802b)) (q (w 0xeb414580a90bbe 0x1c400a895702ba 0xef42588025031e 0x24bc4ad8011112a) (w 0xdbc025830b000e 0x15a008c00d0002 0x10c0004015925e 0x4645e84df0022)))) (q (q (q (w 0x5e497877f0bf9 0x1400380110055 0x102c03a88068023 0x15442b28bb10822) (w 0x12c4027802395a6 0xdbc49789170df6 0x168c006891b0002 0xa44388113016a)) (q (w 0x440038913000a 0x9e403a80a8804b 0x168c0128dff1766 0x246c002800106de) (w 0x4400680b51226 0xd5c3ec4025800e 0x15a40e787af00b2 0x24bc5698ad10aca))) (q (q (w 0xa602784b10002 0x1a2c00b86610cf5 0x27c07980f9151e 0x21c414a82b90ad2) (w 0x16840278731125e 0x245c37d87bd0052 0x137c002891b004a 0x34000836f0e26)) (q (w 0x1c0088913016a 0x2ac0b483cc8057 0x22bc0898417003e 0xeac014859b0056) (w 0x245c37d87bd10a6 0x137c000836f0e26 0x2d4489891b000a 0x944478007001a))))) (q (q (q (q (w 0x26344f8401f8022 0xfbc39b80c30d8a 0x5f470381210bea 0x2ecc3428279165a) (w 0x24bc05a801f03de 0x25c00889131236 0x41b78007000a 0x3400c852d001a)) (q (w 0x460038032800b 0x34000836f0689 0x154408a8480803f 0x11c19182e905fa) (w 0x57c0a083d9001e 0x1c2c5d083b707ca 0x2d400284b10226 0x2545e74025800e))) (q (q (w 0x18544ab82cb00aa 0x32246e9825d07d6 0xbdc03b88b30e36 0x12c404b802510b2) (w 0x34000836f0226 0x444ad80050692 0x21c00380b510ee 0x1c2258007001a)) (q (w 0xf9453e8894804b 0x21645d081c901e2 0x12c42d985db057e 0x15a45d989570df6) (w 0x41b784450b92 0x1cc40028007001a 0x44012839502fe 0xac6fa89448057)))) (q (q (q (w 0xdbc0088025072a 0x46003800d0002 0xc0c092881d02cd 0x4460a843f1616) (w 0x2192012c005076e 0x41b787130f7a 0x1bec006801100a6 0x24bc2d180228057)) (q (w 0xdbc06780050692 0x8e00680110002 0x1c2c37180b3038d 0x50401480090b36) (w 0x1ef40118849076a 0x1438984b10056 0x1bec2f581130006 0x41b78011117a))) (q (q (w 0x179c0124003801a 0xec01380350b46 0x16f40af81250282 0x141a4801d1742) (w 0x4400380b500a6 0x9637d8113001a 0x179c17e84f102cd 0x226c00780470646)) (q (w 0x5040ad803b0042 0x2e840098125028a 0x12c401280230756 0xd2437d88bd0006) (w 0x4400380b5000a 0x86401740038226 0x21942538976801f 0x34000836f16fe))))))) (q (q (q (q (w 0x1a2c069825c804b 0x2e1466b871b00ee 0x1ac002834910ba 0x34000836f0022) (w 0xa46b88c888053 0x2d42588005004a 0x3c52a4029800e 0x305417481350606)) (q (w 0x41b7800512ee 0x1684228400f801a 0x381c2fa80e10d8a 0x7bc34282791bfe) (w 0x34008800106de 0xc8c010402f8962 0x1b5427c8009028a 0x50400940099742))) (q (q (w 0xbc00480231132 0x1ac2588029001e 0x400281130006 0x4400380b500a6) (w 0x265c43e4003801a 0x3c400d802d028a 0x24bc2d1802315a6 0x44000836f000a)) (q (w 0xe443f86fb0962 0xc00380b5001a 0x275418e81468013 0xedc00488670282) (w 0x1437d801f108e 0xbc43d40098006 0x2d400180390012 0xe296800d000e)))) (q (q (q (w 0x14fc176858d002d 0x12c400a80f50d16 0x14c01580248013 0x2e42007c00d0022) (w 0x63419980270612 0x2b4c56881890392 0x2d4001800106de 0x4e0068005000e)) (q (w 0x1740af82430035 0x168c013814106ee 0x2e842de80130b36 0xd24000800f003a) (w 0x2d4006801100a6 0x22002c005000e 0x27c60780f901e6 0x141ca85690572))) (q (w 0x41b78007016a 0xc006801100a6 0x196c00680190a5a 0x58001001a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,Z1757,Z2588⟩,⟨⟨(R u76 Z181 76),Z3956,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1050 21),(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z480 u12 12),Z4041,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1220,Z2170,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z677,Z4156,Z677,Z677⟩,(R u85 Z1487 85),Z2367,Z3322⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3769,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1811,Z2627⟩,⟨⟨(R Z323 u5 5),Z3978,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1078 21),Z2011,Z2806⟩,⟨⟨Z505,Z4063,Z505,Z505⟩,(R u121 Z1280 121),Z2222,(R u57 Z3112 57)⟩,⟨Z724,Z1565,Z2387,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3870,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u56 Z2652 56)⟩,⟨⟨(R Z376 u136 136),Z3999,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1131 21),(R (R Z2062 u100 100) u120 120),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z544 76),Z4099,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1337 u92 92) u94 94),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z772 u80 80),(R u127 Z1595 127),Z2426,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3913,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R u37 Z1911 37),Z2675⟩,⟨⟨(R Z429 u137 137),Z4020,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1169 85),Z2122,(R u121 Z2940 121)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R Z1390 u92 92),Z2341,(R u127 Z3260 127)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),Z2488,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,Z926,Z1765,Z2592⟩,⟨⟨(R Z272 u5 5),Z3962,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u56 Z2766 56)⟩,⟨⟨(R u76 Z489 76),Z4045,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1235,Z2188,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z684,Z4165,Z684,Z684⟩,(R Z1496 u94 94),Z2372,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u36 Z1819 36),Z2639⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,(R u21 Z1082 21),(R u36 Z2022 36),(R u127 Z2849 127)⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,Z1294,(R u108 (R u76 Z2259 76) 108),(R u121 Z3137 121)⟩,⟨Z730,(R (R Z1577 u32 32) u63 63),Z2400,Z3445⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3897,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,(R u101 Z1892 101),Z2656⟩,⟨⟨Z391,Z4003,Z391,Z391⟩,(R u21 Z1141 21),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z548 76),Z4116,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1341,(R u101 Z2304 101),(R Z3207 u94 94)⟩,⟨Z781,(R u127 Z1599 127),Z2435,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3941,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R u101 Z1933 101),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R Z642 u5 5),Z4136,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1396,Z2345,(R u127 Z3291 127)⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2537,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,(R u36 Z1773 36),Z2607⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z2771⟩,⟨⟨(R u76 Z497 76),Z4054,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R Z695 u142 142),Z1517,Z2376,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2644⟩,⟨⟨Z346,Z3989,Z346,Z346⟩,(R u85 Z1105 85),(R u56 (R u36 Z2028 36) 56),(R u56 Z2872 56)⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,(R (R Z1310 u58 58) u154 154),(R u108 (R u76 Z2268 76) 108),Z3158⟩,⟨Z740,(R u127 (R u96 Z1583 96) 127),(R u127 Z2414 127),Z3471⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,Z995,(R u101 Z1898 101),(R u56 Z2660 56)⟩,⟨⟨(R Z404 u80 80),Z4007,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1154 u151 151),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,(R (R Z1364 u59 59) u155 155),Z2329,(R u127 Z3239 127)⟩,⟨(R (R Z802 u12 12) u32 32),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z2450,Z3522⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3945,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2700⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,Z1194,(R u108 Z2144 108),(R u121 Z2975 121)⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,Z1447,Z2349,(R u127 (R u96 Z3300 96) 127)⟩,⟨Z899,(R u36 Z1725 36),Z2560,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,Z1785,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z293,Z3973,Z293,Z293⟩,(R u85 Z1073 85),(R u101 Z1997 101),Z2798⟩,⟨⟨(R u76 Z501 76),Z4058,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u121 Z1268 121),(R u108 Z2204 108),(R u108 Z3095 108)⟩,⟨(R Z719 u80 80),(R Z1521 u32 32),Z2381,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u56 Z2648 56)⟩,⟨⟨Z353,Z3995,Z353,Z353⟩,(R u85 Z1112 85),Z2046,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u76 Z539 76),Z4093,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1314 u58 58) u154 154),(R u37 Z2281 37),Z3178⟩,⟨Z761,(R u96 Z1587 96),(R u127 Z2420 127),Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1011 u148 148),(R u37 Z1906 37),(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨(R u1 Z411 1),Z4013,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4126,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1381,Z2335,(R u127 Z3247 127)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3952,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z476,Z4036,Z476,Z476⟩,(R Z1203 u32 32),(R u108 Z2155 108),(R u121 Z2979 121)⟩,⟨⟨(R Z666 u69 69),Z4148,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1461 21),Z2359,Z3317⟩,⟨Z906,Z1729,(R (R Z2567 u58 58) u178 178),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,Z1758,Z2589⟩,⟨⟨(R u76 Z184 76),Z3958,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1053 21),(R u37 Z1961 37),Z2753⟩,⟨⟨(R Z481 u12 12),Z4042,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 Z1222 96),Z2181,(R u121 Z3027 121)⟩,⟨⟨Z678,Z4157,Z678,Z678⟩,(R u85 Z1488 85),Z2369,Z3323⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,Z945,(R Z1813 u100 100),Z2629⟩,⟨⟨(R Z326 u5 5),Z3979,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1079 21),(R u36 Z2016 36),(R u56 Z2812 56)⟩,⟨⟨Z510,Z4081,Z510,Z510⟩,Z1282,(R u108 Z2252 108),(R u57 Z3124 57)⟩,⟨Z727,Z1570,Z2389,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3871,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u101 Z1889 101),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R Z378 u136 136),Z4000,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1132 21),(R (R Z2063 u100 100) u120 120),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z545 76),Z4100,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1338 u92 92),(R u37 Z2291 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z773 u80 80),Z1596,(R u127 Z2427 127),Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3915,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u37 Z1913 37),Z2677⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),Z2124,(R u121 Z2941 121)⟩,⟨⟨Z619,Z4133,Z619,Z619⟩,(R Z1391 u92 92),Z2342,(R u127 Z3261 127)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,Z927,(R u36 Z1770 36),Z2593⟩,⟨⟨Z284,Z3963,Z284,Z284⟩,(R u85 Z1061 85),(R u37 Z1973 37),(R u56 Z2767 56)⟩,⟨⟨Z492,Z4047,Z492,Z492⟩,(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z685,Z1506,Z2373,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R u36 Z1822 36),Z2641⟩,⟨⟨Z335,Z3984,Z335,Z335⟩,(R u21 Z1083 21),(R u56 (R u36 Z2023 36) 56),(R u127 Z2850 127)⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,Z1296,(R u108 Z2261 108),(R u121 Z3138 121)⟩,⟨Z731,(R (R Z1578 u32 32) u63 63),(R Z2406 u63 63),Z3449⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3898,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,(R u101 Z1894 101),(R u36 Z2657 36)⟩,⟨⟨(R Z400 u80 80),Z4004,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1142 21),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z550,Z4117,Z550,Z550⟩,Z1355,(R u101 Z2311 101),(R Z3208 u94 94)⟩,⟨Z786,(R u96 Z1641 96),Z2437,Z3517⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z1028,(R u101 Z1934 101),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u65 Z449 65),Z4026,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨⟨(R Z643 u5 5),Z4138,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1398,Z2346,(R u127 Z3293 127)⟩,⟨Z896,Z1712,Z2541,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,(R u36 Z1774 36),Z2610⟩,⟨⟨Z288,Z3970,Z288,Z288⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z2778⟩,⟨⟨(R u76 Z498 76),Z4055,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u57 Z1251 57),(R u108 Z2198 108),Z3052⟩,⟨Z706,Z1518,Z2377,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2645⟩,⟨⟨(R Z348 u69 69),Z3990,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1106 85),(R u36 Z2029 36),(R u56 Z2875 56)⟩,⟨⟨Z532,Z4089,Z532,Z532⟩,(R (R Z1311 u58 58) u154 154),(R u108 (R Z2270 u100 100) 108),Z3166⟩,⟨Z743,(R u96 Z1584 96),(R u127 Z2416 127),Z3473⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1000,(R u101 Z1901 101),(R u36 Z2661 36)⟩,⟨⟨(R Z405 u80 80),Z4008,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,(R (R Z1365 u59 59) u155 155),Z2330,(R u127 Z3242 127)⟩,⟨(R (R Z803 u12 12) u32 32),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3948,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1039 u92 92),(R u101 Z1938 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z465,Z4031,Z465,Z465⟩,(R u56 Z1195 56),(R u108 Z2145 108),(R u121 Z2976 121)⟩,⟨⟨Z648,Z4143,Z648,Z648⟩,(R u21 Z1449 21),Z2351,(R u96 Z3303 96)⟩,⟨Z900,(R u36 Z1726 36),(R (R Z2562 u58 58) u178 178),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,Z1791,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),Z2799⟩,⟨⟨Z502,Z4059,Z502,Z502⟩,(R u121 Z1271 121),(R u108 Z2205 108),(R Z3100 u92 92)⟩,⟨(R (R Z720 u80 80) u94 94),(R Z1524 u32 32),Z2382,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u37 Z1873 37),Z2649⟩,⟨⟨Z363,Z3996,Z363,Z363⟩,(R Z1128 u94 94),Z2052,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z541 76),Z4094,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1322,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z763,(R u127 (R u96 Z1588 96) 127),Z2421,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1013 u148 148),(R u37 Z1907 37),(R u56 Z2665 56)⟩,⟨⟨(R u1 Z414 1),Z4014,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4127,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1384,Z2336,(R u127 Z3257 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3953,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1046 21),Z1957,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z477,Z4037,Z477,Z477⟩,(R u96 Z1213 96),(R u108 Z2158 108),(R u121 Z2980 121)⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1462 21),Z2361,Z3318⟩,⟨Z908,Z1732,Z2568,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,(R Z1760 u100 100),Z2590⟩,⟨⟨(R Z190 u100 100),Z3959,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1057 21),(R u37 Z1969 37),(R u56 Z2764 56)⟩,⟨⟨(R u76 Z486 76),Z4043,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1225 96),Z2183,(R u121 Z3029 121)⟩,⟨⟨Z681,Z4158,Z681,Z681⟩,(R u85 Z1490 85),Z2370,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R Z1814 u100 100),Z2630⟩,⟨⟨Z331,Z3981,Z331,Z331⟩,(R u21 Z1080 21),(R u56 (R u36 Z2017 36) 56),(R u56 Z2813 56)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,Z1288,(R u108 (R u76 Z2253 76) 108),(R Z3129 u63 63)⟩,⟨Z728,(R (R Z1575 u32 32) u63 63),Z2391,Z3430⟩⟩,⟨⟨⟨Z87,Z3872,Z87,Z87⟩,Z983,(R u101 Z1890 101),(R u56 Z2654 56)⟩,⟨⟨Z382,Z4001,Z382,Z382⟩,(R u21 Z1133 21),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z546 76),Z4114,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1339 u94 94),(R u37 Z2296 37),Z3205⟩,⟨(R Z774 u80 80),(R u127 Z1597 127),(R u127 Z2428 127),Z3503⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3916,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,(R Z1931 u166 166),Z2682⟩,⟨⟨(R u65 Z437 65),Z4023,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),Z2126,(R u121 Z2942 121)⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,(R Z1392 u92 92),Z2343,(R u127 Z3262 127)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),Z2511,Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,(R u36 Z1771 36),Z2594⟩,⟨⟨Z285,Z3964,Z285,Z285⟩,(R u85 Z1062 85),(R Z1983 u167 167),(R u56 Z2768 56)⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z687,Z1507,Z2374,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R u36 Z1825 36),Z2642⟩,⟨⟨Z343,Z3985,Z343,Z343⟩,(R u21 Z1085 21),(R u56 Z2025 56),(R u127 Z2852 127)⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1300,(R u108 (R u76 Z2262 76) 108),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z734,(R u96 Z1580 96),(R Z2408 u63 63),Z3469⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3899,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,(R u101 Z1895 101),(R u56 Z2658 56)⟩,⟨⟨(R Z401 u80 80),Z4005,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1143 21),(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,Z1358,(R u101 Z2317 101),(R Z3209 u94 94)⟩,⟨Z792,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2439,Z3519⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z1031,(R u101 Z1935 101),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1189 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨⟨(R Z644 u5 5),Z4139,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1403,Z2347,(R u127 (R u96 Z3294 96) 127)⟩,⟨Z897,(R u36 Z1723 36),Z2548,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u36 Z1775 36),Z2613⟩,⟨⟨Z290,Z3971,Z290,Z290⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z2796⟩,⟨⟨(R u76 Z499 76),Z4056,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1256,(R u108 Z2201 108),(R u108 Z3090 108)⟩,⟨Z715,Z1519,Z2378,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2646⟩,⟨⟨(R Z349 u69 69),Z3991,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1108 85),(R u56 (R u36 Z2030 36) 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z533 u12 12),Z4090,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R Z1312 u58 58) u154 154),Z2276,Z3167⟩,⟨(R Z745 u143 143),(R u96 Z1585 96),Z2417,Z3475⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),Z2662⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,(R u85 Z1157 85),(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R (R Z1366 u59 59) u155 155),Z2332,(R u127 Z3245 127)⟩,⟨Z830,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R Z2457 u44 44) u176 176),Z3525⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3950,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1040 u92 92),(R u101 Z1939 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,Z4032,Z466,Z466⟩,(R u56 Z1198 56),(R u108 Z2147 108),(R u121 Z2977 121)⟩,⟨⟨Z651,Z4145,Z651,Z651⟩,(R u21 Z1452 21),Z2353,(R u96 Z3306 96)⟩,⟨Z901,(R u36 Z1727 36),(R (R Z2563 u58 58) u178 178),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,Z1808,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z298 u69 69),Z3975,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u101 Z1999 101),(R Z2802 u120 120)⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,(R u121 Z1274 121),(R u108 Z2206 108),Z3105⟩,⟨(R (R Z721 u80 80) u94 94),(R Z1526 u32 32),Z2383,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u37 Z1879 37),(R u36 Z2650 36)⟩,⟨⟨Z370,Z3997,Z370,Z370⟩,Z1129,(R (R Z2058 u100 100) u120 120),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z542 76),Z4097,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1335 u92 92) u94 94),(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z767,(R u127 (R u96 Z1589 96) 127),(R u127 Z2424 127),Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1014 u148 148),(R u37 Z1908 37),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u1 Z417 1),Z4017,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1167 85),Z2112,(R u121 Z2938 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4128,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R Z1388 u92 92),Z2339,(R u127 Z3258 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R u108 Z2472 108),Z3598⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3954,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1048 21),Z1958,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,(R u96 Z1216 96),(R u108 Z2159 108),(R u121 Z2981 121)⟩,⟨⟨(R Z670 u69 69),Z4151,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1467 21),Z2362,Z3319⟩,⟨Z920,Z1737,Z2583,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,(R Z1761 u100 100),Z2591⟩,⟨⟨Z247,Z3961,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u56 Z2765 56)⟩,⟨⟨(R u76 Z488 76),Z4044,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1231 u120 120),Z2185,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z683,Z4159,Z683,Z683⟩,(R u85 Z1493 85),Z2371,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z953,(R Z1815 u100 100),Z2632⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,(R u21 Z1081 21),(R u56 Z2019 56),(R Z2832 u63 63)⟩,⟨⟨Z524,Z4083,Z524,Z524⟩,Z1293,(R u108 (R u76 Z2256 76) 108),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z729,(R (R Z1576 u32 32) u63 63),Z2395,Z3443⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z985,(R u101 Z1891 101),(R u36 Z2655 36)⟩,⟨⟨Z385,Z4002,Z385,Z385⟩,(R u21 Z1140 21),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z547 76),Z4115,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1340 u92 92) u94 94),(R Z2299 u173 173),(R Z3206 u94 94)⟩,⟨(R Z775 u80 80),(R u127 Z1598 127),Z2430,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u101 Z1932 101),Z2688⟩,⟨⟨(R u65 Z441 65),Z4024,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,Z2135,(R u121 Z2943 121)⟩,⟨⟨(R Z640 u5 5),Z4135,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1393,Z2344,(R u127 Z3263 127)⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,(R u36 Z1772 36),Z2606⟩,⟨⟨Z286,Z3965,Z286,Z286⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z2770⟩,⟨⟨(R u76 Z496 76),Z4052,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R Z693 u142 142),Z1510,Z2375,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u36 Z1831 36),Z2643⟩,⟨⟨Z344,Z3986,Z344,Z344⟩,(R u85 Z1103 85),Z2026,(R Z2855 u120 120)⟩,⟨⟨Z530,Z4087,Z530,Z530⟩,Z1305,(R u108 (R u76 Z2265 76) 108),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z737,(R u96 Z1582 96),(R u127 Z2411 127),Z3470⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3900,(R u1 Z101 1),(R u1 Z101 1)⟩,Z992,(R u101 Z1896 101),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R Z403 u80 80),Z4006,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R u121 Z2931 121)⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,(R (R Z1363 u59 59) u155 155),Z2325,(R Z3210 u94 94)⟩,⟨(R (R Z798 u12 12) u32 32),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2444,Z3521⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3944,(R u36 Z148 36),(R u36 Z148 36)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,(R u56 Z1192 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2974 121)⟩,⟨⟨Z645,Z4141,Z645,Z645⟩,Z1409,Z2348,(R u127 (R u96 Z3297 96) 127)⟩,⟨Z898,(R u36 Z1724 36),Z2551,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,Z1782,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z291,Z3972,Z291,Z291⟩,(R u85 Z1069 85),(R u101 Z1996 101),Z2797⟩,⟨⟨(R u76 Z500 76),Z4057,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u121 Z1265 121),(R u108 Z2203 108),(R u108 Z3092 108)⟩,⟨(R (R Z718 u80 80) u94 94),Z1520,Z2379,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2647⟩,⟨⟨(R Z352 u69 69),Z3992,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),(R u56 Z2031 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R Z534 u12 12),Z4092,(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R Z1313 u58 58) u154 154),(R u37 Z2278 37),Z3168⟩,⟨(R Z748 u143 143),(R u127 (R u96 Z1586 96) 127),(R u127 Z2418 127),Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3907,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1006,Z1905,(R u36 Z2663 36)⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨Z564,Z4125,Z564,Z564⟩,(R (R Z1367 u59 59) u155 155),Z2333,(R u127 Z3246 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3951,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1041 u92 92),(R u101 Z1940 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,(R u56 Z1201 56),(R u108 Z2154 108),(R u121 Z2978 121)⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,(R u21 Z1456 21),Z2358,(R u96 Z3309 96)⟩,⟨Z903,(R u36 Z1728 36),(R (R Z2565 u58 58) u178 178),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,Z1809,Z2626⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R Z2803 u120 120)⟩,⟨⟨Z504,Z4062,Z504,Z504⟩,(R u121 Z1277 121),Z2214,(R u57 Z3111 57)⟩,⟨(R (R Z723 u80 80) u94 94),Z1553,Z2386,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,(R u37 Z1885 37),Z2651⟩,⟨⟨Z373,Z3998,Z373,Z373⟩,(R u21 Z1130 21),(R (R Z2060 u100 100) u120 120),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z543 76),Z4098,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1336 u92 92) u94 94),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z771 u80 80),(R u127 Z1592 127),(R u127 Z2425 127),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3911,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1015 u148 148),(R u37 Z1910 37),(R u36 Z2667 36)⟩,⟨⟨(R u1 Z420 1),Z4018,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1168 85),Z2117,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4130,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R Z1389 u92 92),Z2340,(R u127 Z3259 127)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R Z2485 u80 80),Z3599⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3955,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1049 21),(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,(R u96 Z1219 96),Z2168,(R u121 Z2982 121)⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,(R Z1470 u157 157),Z2365,Z3321⟩,⟨Z921,Z1755,Z2586,Z3644⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
