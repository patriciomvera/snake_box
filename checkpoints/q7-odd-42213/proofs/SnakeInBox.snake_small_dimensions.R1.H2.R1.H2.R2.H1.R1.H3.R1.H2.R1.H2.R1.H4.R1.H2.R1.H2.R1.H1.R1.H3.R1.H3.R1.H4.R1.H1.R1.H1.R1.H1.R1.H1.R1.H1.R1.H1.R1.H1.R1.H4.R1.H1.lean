import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2743055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125353990062096) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 1925325) (lf 8892402629997261095088)) (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607917) (lf 8855446076609906966672) (lf 1720444884832075870)) (node (node (lf 47830836371475) (lf 109963377180726) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311925) (lf 69825498701911) (lf 3178789)) (node (node (lf 4362280977) (lf 138553498501216) (lf 4362280977) (lf 4362280977)) (lf 581699) (lf 132506789388457) (lf 3178845))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 15906513101) (lf 1859795)) (node (node (lf 114910844559501) (lf 15033172003) (lf 114910844559501) (lf 114910844559501)) (lf 12550856883) (lf 14765555860) (lf 141304359002337)) (node (node (lf 963870385950048390) (lf 15436611648) (lf 963870385950048390) (lf 963870385950048390)) (lf 139101174472885) (lf 1144037465621479630) (lf 3326251)) (node (node (lf 29140078370853) (lf 16913358972) (lf 29140078370853) (lf 29140078370853)) (lf 125907571875973) (lf 2056427) (lf 3211631))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 16040730831) (lf 2097398)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 14967087323) (lf 3162371)) (node (node (lf 120409073885339) (lf 876611) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956079) (lf 13060772240729089523746) (lf 3309885)) (node (lf 8412490009117514285188) (lf 118211393151111) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 11274616862) (lf 40134925950981) (lf 40134925950981)) (lf 62125695688745) (lf 62128917192721) (lf 68726792364093)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 12685107379) (lf 15101305051) (lf 3358995)) (node (node (lf 86441664369572064459407374) (lf 131954818023496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 864796144299327662) (lf 131407277777095) (lf 3424585)) (node (lf 6715398561535624495238) (lf 114912455614601) (lf 140203773452463) (lf 3506559)))) (node (node (node (node (lf 9518817198302440767492) (lf 131951059927056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368675) (lf 1794243) (lf 1007667)) (node (node (lf 6198790635083801870468) (lf 12214255651) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030800529) (lf 1761491) (lf 14093884496544365527102)) (node (node (lf 47832446984199) (lf 15436529718) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 52232909938719) (lf 3309863)) (node (node (lf 10625612833327407104016) (lf 15772450916) (lf 10625612833327407104016) (lf 10625612833327407104016)) (lf 1630403) (lf 16175145161) (lf 3408225))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 15906611405) (lf 2089207)) (node (node (lf 936845489248256136) (lf 1884195) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 17249067201)) (node (node (lf 1677893641) (lf 138551351017536) (lf 1677893641) (lf 1677893641)) (lf 103915996946589) (lf 1585320401457348688) (lf 3424565)) (node (node (lf 55528088969221) (lf 139654083887216) (lf 55528088969221) (lf 55528088969221)) (lf 8412634141899923931268) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 13893165199) (lf 8523849851)) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036613654) (lf 16846151899) (lf 3252619)) (node (node (lf 981886983818403986) (lf 16107044931) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705567) (lf 59930162274341) (lf 3375425)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 1957999) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 548894) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672337) (lf 123709085573265) (lf 14020088513050138345532)) (node (node (lf 10537312389) (lf 117659824472116) (lf 10537312389) (lf 10537312389)) (lf 12819325083) (lf 14832853149) (lf 3211543)) (node (node (lf 2080579601) (lf 125358687682646) (lf 2080579601) (lf 2080579601)) (lf 4362592317) (lf 9076870068535266394278) (lf 3162443)) (node (lf 26940786663461) (lf 1044949476249747652) (lf 1974385) (lf 9663922192)))) (node (node (node (node (lf 1597573) (lf 10200793112) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 5436448837) (lf 1666398938913718322)) (node (node (lf 112710479126669) (lf 548899) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 14430134419) (lf 9445881521099734106334)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187765) (lf 123710025195735) (lf 3457321)) (node (node (lf 319523) (lf 1884267) (lf 319523) (lf 319523)) (lf 55530505183301) (lf 1925227) (lf 3309923))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 6375989319) (lf 17114783975)) (node (node (lf 10134659219) (lf 1335403) (lf 10134659219) (lf 10134659219)) (lf 103915996995749) (lf 122609976533143) (lf 17249050817)) (node (node (lf 10268885140) (lf 14362001475) (lf 10268885140) (lf 10268885140)) (lf 7084401006900703232156) (lf 141302345474257) (lf 3359031)) (node (lf 99517413531813) (lf 12027628456416746422278) (lf 110016382146554406048989228) (lf 3457393))) (node (node (node (lf 13355901063) (lf 15436316700) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 8781650092566125265038) (lf 8523833403)) (node (node (lf 99516071190675) (lf 125355600674856) (lf 99516071190675) (lf 99516071190675)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 6241624093) (lf 17046683715) (lf 6241624093) (lf 6241624093)) (lf 96114251527134608856825886) (lf 1603340847750348836) (lf 3178821)) (node (lf 100617059377319) (lf 1477224663142154308) (lf 13503584176538449985582) (lf 3473789))) (node (node (node (lf 110510650499207) (lf 15033171998) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446929) (lf 132506252353741) (lf 141304224522429)) (node (node (lf 1237015) (lf 12080472116) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 123709890863261) (lf 3473689)) (node (node (lf 6509813777) (lf 131955757547606) (lf 6509813777) (lf 6509813777)) (lf 106115624304816) (lf 9076870067985174806694) (lf 3342667)) (node (lf 10920688686960707141640) (lf 1044949476249747592) (lf 1657386792662171696) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 7315497029) (lf 2023603)) (node (node (lf 113809185431687) (lf 13422362659) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 14765670596) (lf 9445881518900173848766)) (node (node (lf 118209782145171) (lf 109964048269376) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021045) (lf 140202833862863) (lf 3195179)) (node (node (lf 1368227) (lf 17047535742) (lf 1368227) (lf 1368227)) (lf 13758963909) (lf 1007723) (lf 3457381))) (node (node (node (lf 11074183301) (lf 10469269532) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 7449731087) (lf 16577781943)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 99517749035156) (lf 1108003719927611542) (lf 17248952513)) (node (node (lf 17044376608787) (lf 15301640259) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956091) (lf 1153045214564942032) (lf 3506487)) (node (lf 99517413499013) (lf 127008023060679) (lf 132507057823917) (lf 3359091))) (node (node (node (lf 40133852209159) (lf 138548935098396) (lf 40133852209159) (lf 40133852209159)) (lf 12819226767) (lf 62127843418185) (lf 17114816731)) (node (node (lf 12147925139) (lf 131952670539816) (lf 12147925139) (lf 12147925139)) (lf 9076653868811560468630) (lf 68725987057741) (lf 3547567)) (node (node (lf 990895282651873428) (lf 125357748158536) (lf 990895282651873428) (lf 990895282651873428)) (lf 140200686117047) (lf 1062977070778040516) (lf 3293511)) (node (lf 100617059360903) (lf 1477224663142154248) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 1925150) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607919) (lf 132505178546321) (lf 1139548160517701820)) (node (node (lf 47830836387863) (lf 139650057355316) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3326235)) (node (node (lf 6509797401) (lf 15436873824) (lf 6509797401) (lf 6509797401)) (lf 140750441922736) (lf 15638257865) (lf 3424599)) (node (lf 92919941079177) (lf 12175328519692063703106) (lf 141303419363537) (lf 13087408144))))) (node (node (node (node (node (lf 286725) (lf 15436218384) (lf 286725) (lf 286725)) (lf 1044931881915957384) (lf 1695939) (lf 9445818464106941382832)) (node (node (lf 110511187435657) (lf 11275624488) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 1728595) (lf 1720444884832075838)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311917) (lf 53332690001951) (lf 3227941)) (node (node (lf 6509764625) (lf 139653010145376) (lf 6509764625) (lf 6509764625)) (lf 680003) (lf 15638241481) (lf 3244381))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 14832738501) (lf 1859763)) (node (node (lf 792713258540826760) (lf 15033720928) (lf 792713258540826760) (lf 792713258540826760)) (lf 12282388627) (lf 1761367) (lf 141304359002305)) (node (node (lf 1253401) (lf 12885778496) (lf 1253401) (lf 1253401)) (lf 106115557073053) (lf 1144036915530088654) (lf 3457327)) (node (node (lf 55528357437477) (lf 17046683755) (lf 55528357437477) (lf 55528357437477)) (lf 15369609413) (lf 1941613) (lf 3244399))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 14027448463) (lf 2015464)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711974) (lf 16846135515) (lf 3187075)) (node (node (lf 102265051635858) (lf 1925187) (lf 102265051635858) (lf 102265051635858)) (lf 69823350956063) (lf 15504023779) (lf 3277119)) (node (lf 8412526037914533249156) (lf 127007486173319) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 12080021534) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 123709085573321) (lf 1711436586065690716)) (node (node (lf 10268876933) (lf 12080144436) (lf 10268876933) (lf 10268876933)) (lf 12685107355) (lf 139103322218715) (lf 3391763)) (node (node (lf 2080612377) (lf 138551887888456) (lf 2080612377) (lf 2080612377)) (lf 1144019871287689390) (lf 131407277777063) (lf 3457353)) (node (lf 8486285992611741450374) (lf 128106595147913) (lf 131407143362735) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 483375) (lf 1925339) (lf 811091)) (node (node (lf 7379454313395251101828) (lf 12215148598) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607889) (lf 1794259) (lf 141304358985919)) (node (node (lf 84022336846697872777953286) (lf 12214689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570745373) (lf 69825364451359) (lf 3375401)) (node (node (lf 10625756967207314882576) (lf 131956697071716) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 1728707) (lf 16175145129) (lf 3440993))) (node (node (node (lf 9463472261) (lf 15436283928) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 14832738445) (lf 2023655)) (node (node (lf 936845489248239752) (lf 1884323) (lf 936845489248239752) (lf 936845489248239752)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 141304358904033)) (node (node (lf 1261021641035644936) (lf 139650862661696) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971885) (lf 123710025212113) (lf 3473717)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 16040845519) (lf 8389615707)) (node (node (lf 29138736029701) (lf 109962437656616) (lf 29138736029701) (lf 29138736029701)) (lf 105015642841255) (lf 14967070875) (lf 3293443)) (node (node (lf 119859250946194) (lf 16107724912) (lf 119859250946194) (lf 119859250946194)) (lf 69823216672815) (lf 1603340847750594628) (lf 3408193)) (node (lf 30239321546759) (lf 8486466157489704943750) (lf 69826572574799) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 1597470) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416572945) (lf 123709085556937) (lf 1711436585126035516)) (node (node (lf 12147990677) (lf 123157382692916) (lf 12147990677) (lf 12147990677)) (lf 16845889723) (lf 15101305037) (lf 3293463)) (node (node (lf 4362330137) (lf 15436791894) (lf 4362330137) (lf 4362330137)) (lf 1441187619047702576) (lf 8781695141208057757862) (lf 3195211)) (node (lf 26940786663433) (lf 936859236700815496) (lf 62129856946225) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 6241787981) (lf 2056439)) (node (node (lf 918828891648401540) (lf 1597475) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 14832787653) (lf 9445881521099734106302)) (node (node (lf 100615582834823) (lf 139650191573046) (lf 100615582834823) (lf 100615582834823)) (lf 106115557187741) (lf 140202833862875) (lf 3506473)) (node (node (lf 417827) (lf 1925350) (lf 417827) (lf 417827)) (lf 55530236715013) (lf 893035) (lf 3375461))) (node (node (node (lf 10000375941) (lf 138548666662936) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 7449731143) (lf 17114783959)) (node (node (lf 10403094675) (lf 1925283) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 1108007568553951430) (lf 141304224686305)) (node (node (lf 84122707067016) (lf 14362894422) (lf 84122707067016) (lf 84122707067016)) (lf 9298023808194401632412) (lf 1153045214564942032) (lf 3408183)) (node (lf 125905692598437) (lf 118211393167559) (lf 110016824868412175078228012) (lf 3482023))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 1712209) (lf 17114833147)) (node (node (lf 10268876947) (lf 15436415016) (lf 10268876947) (lf 10268876947)) (lf 1107989974220161174) (lf 1810525) (lf 3416479)) (node (node (lf 121508719730843) (lf 17047249022) (lf 121508719730843) (lf 121508719730843)) (lf 106115691405495) (lf 130307766132933) (lf 3227973)) (node (lf 96218610196615) (lf 12101424440460528091144) (lf 140203907735783) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 15301640222) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 123709085556881) (lf 1153060609606910172)) (node (node (lf 30238247673875) (lf 15772057652) (lf 30238247673875) (lf 30238247673875)) (lf 1548349) (lf 16980353229) (lf 3490073)) (node (node (lf 6510092319) (lf 138552827412566) (lf 6510092319) (lf 6510092319)) (lf 1153027620231151792) (lf 15638257893) (lf 3359055)) (node (lf 1333088032240467976) (lf 1044949476249731208) (lf 1657386792661942320) (lf 100065222246416)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 7315628109) (lf 2056419)) (node (node (lf 113811198713999) (lf 13423108168) (lf 113811198713999) (lf 113811198713999)) (lf 12282405043) (lf 14765670548) (lf 9408965512754617893054)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 140202699612375) (lf 3244331)) (node (node (lf 1466531) (lf 16107044971) (lf 1466531) (lf 1466531)) (lf 125907840344261) (lf 1941739) (lf 3506533))) (node (node (node (lf 13221666949) (lf 10940022812) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 100949364644900102929432590) (lf 16577650871)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 1108007568553853078) (lf 17248821441)) (node (node (lf 10404369013426501156891) (lf 15302418532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738356211759) (lf 140752589668560) (lf 3522871)) (node (lf 125906229502117) (lf 118210990497927) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 40134925950983) (lf 139648446742556) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 62128917192777) (lf 17114816699)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 4228358203) (lf 68725987057693) (lf 3383707)) (node (node (lf 990895282651873420) (lf 15436677192) (lf 990895282651873420) (lf 990895282651873420)) (lf 140200686117039) (lf 1062977070778040484) (lf 3342663)) (node (lf 127005875364007) (lf 1477224663142137864) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 16107044894) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 132506252353681) (lf 1153060608667254972)) (node (node (lf 30238247673863) (lf 105565330604086) (lf 30238247673863) (lf 30238247673863)) (lf 68723570860061) (lf 1826911) (lf 3490079)) (node (node (lf 4362313745) (lf 15033262176) (lf 4362313745) (lf 4362313745)) (lf 140750441906352) (lf 15638257833) (lf 3473751)) (node (lf 97318121808009) (lf 1695949) (lf 141303419347153) (lf 109960827043856))))) (node (node (node (node (node (lf 548871) (lf 9664552976) (lf 548871) (lf 548871)) (lf 1044931881915941000) (lf 1794255) (lf 1007715)) (node (node (lf 110512261177481) (lf 12080021539) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 6107619411) (lf 1720444884831944766)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 68723839311901) (lf 69825498701855) (lf 3211559)) (node (node (lf 6510092313) (lf 15436906596) (lf 6510092313) (lf 6510092313)) (lf 811075) (lf 15638241449) (lf 3318163))) (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 15906480325) (lf 1728691)) (node (node (lf 936828446616682632) (lf 15301640227) (lf 936828446616682632) (lf 936828446616682632)) (lf 1482805) (lf 1540282755446358086) (lf 17249067249)) (node (node (lf 1677910037) (lf 15772155968) (lf 1677910037) (lf 1677910037)) (lf 139101174472877) (lf 1843297) (lf 3375413)) (node (node (lf 29139809902597) (lf 17047576702) (lf 29139809902597) (lf 29139809902597)) (lf 13758931077) (lf 68727060930661) (lf 3285391))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 14966972615) (lf 2097384)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 1396149973036711958) (lf 14832853147) (lf 3195139)) (node (node (lf 119857237680274) (lf 1597547) (lf 119857237680274) (lf 119857237680274)) (lf 34638576148511) (lf 8634112179769926238370) (lf 3309887)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 9298240007368015970476) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 12214255646) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 132505178595529) (lf 1711436586065690684)) (node (node (lf 12147957909) (lf 13087703092) (lf 12147957909) (lf 12147957909)) (lf 16845873339) (lf 123709890977949) (lf 3178773)) (node (node (lf 4362330141) (lf 139651399532616) (lf 4362330141) (lf 4362330141)) (lf 1144019321196298414) (lf 128108608413863) (lf 3490121)) (node (lf 8486322024707295297670) (lf 128107132035269) (lf 8855513644349823500462) (lf 83572547584016)))) (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (lf 483363) (lf 1053962173398220994) (lf 811059)) (node (node (lf 86321394720901) (lf 12885426211) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497320616) (lf 1728659) (lf 141304358887647)) (node (node (lf 84023517438318590189256710) (lf 15772074038) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 95507501207548606221221916) (lf 69825364418639) (lf 3408169)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 15638012073) (lf 3490145))) (node (node (node (lf 10000343173) (lf 10201423896) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 15906480269) (lf 2023639)) (node (node (lf 1543675923) (lf 876579) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 17249050865)) (node (node (lf 84122707067016) (lf 13422362691) (lf 84122707067016) (lf 84122707067016)) (lf 139100905971869) (lf 141302345490653) (lf 3506485)) (node (lf 55528894275589) (lf 47834058006599) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 14966972559) (lf 8389615675)) (node (node (lf 10182728842672787832836) (lf 117659019165736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 105015642742935) (lf 14698569883) (lf 3318163)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 1603340847750594596) (lf 3522881)) (node (lf 10846892702916925472774) (lf 1646665) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 13422362654) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 132505178579145) (lf 139105067180253)) (node (node (lf 12147925125) (lf 125356405981236) (lf 12147925125) (lf 12147925125)) (lf 12550824091) (lf 16980386013) (lf 3375385)) (node (node (lf 6509813785) (lf 14362173526) (lf 6509813785) (lf 6509813785)) (lf 141300197744829) (lf 9076843046387410583718) (lf 3244363)) (node (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 62129722499121) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 7315529805) (lf 2023651)) (node (node (lf 918828892453707908) (lf 1335363) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 14161584277) (lf 9445881521099733975230)) (node (node (lf 118207768879239) (lf 12885450816) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472891) (lf 123710025162959) (lf 3522857)) (node (node (lf 811043) (lf 16108011632) (lf 811043) (lf 811043)) (lf 11953832472922519257092) (lf 909419) (lf 3391845))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 5302181903) (lf 17114783927)) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (lf 103366241173668) (lf 999917328870719638) (lf 141304224686273)) (node (node (lf 10268885128) (lf 15033172035) (lf 10268885128) (lf 10268885128)) (lf 1564735) (lf 123709958095056) (lf 3424567)) (node (lf 99517145063557) (lf 127007486189767) (lf 139104396091621) (lf 3506545))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 53331750412361) (lf 16980599003)) (node (node (lf 99516339626131) (lf 11275165736) (lf 99516339626131) (lf 99516339626131)) (lf 1107986125593821334) (lf 68725987057755) (lf 3449251)) (node (node (lf 846763051944411276) (lf 117661166649416) (lf 846763051944411276) (lf 846763051944411276)) (lf 140200686117051) (lf 130307766132901) (lf 3260741)) (node (lf 100616656707719) (lf 12101424440460528091144) (lf 132507192058063) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 1884190) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849705) (lf 132506252353737) (lf 1153060609606910140)) (node (node (lf 47830433718291) (lf 131953475846196) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026805) (lf 14832738461) (lf 3244315)) (node (node (lf 1946361873) (lf 139652339056726) (lf 1946361873) (lf 1946361873)) (lf 140750441922748) (lf 16175145191) (lf 3359063)) (node (lf 1333091880732508168) (lf 876621) (lf 1657386792527724592) (lf 105562780467216)))) (node (node (node (node (lf 873787397950718084) (lf 105563317338136) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 14027432133) (lf 2056403)) (node (node (lf 113261375774854) (lf 14362001443) (lf 113261375774854) (lf 113261375774854)) (lf 12550840499) (lf 14094467220) (lf 17249067261)) (node (node (lf 819738705199775878) (lf 123158187999296) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115557138605) (lf 140202699579599) (lf 3260715)) (node (node (lf 1859747) (lf 16108052592) (lf 1859747) (lf 1859747)) (lf 15369576645) (lf 1958123) (lf 3539301))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 14027448519) (lf 17181884648)) (node (node (lf 14161207443) (lf 17046683683) (lf 14161207443) (lf 14161207443)) (lf 103366241058964) (lf 6376104027) (lf 141303419248833)) (node (node (lf 10404369013426366930962) (lf 1884227) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356211743) (lf 140752589652176) (lf 3178813)) (node (lf 125906229436549) (lf 127007083520135) (lf 139104396091565) (lf 3473779))) (node (node (node (lf 22541666164741) (lf 286750) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 53331750363153) (lf 9372081034554964132026)) (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 4094124083) (lf 68725718491165) (lf 3293449)) (node (node (lf 990895282651824268) (lf 13422649416) (lf 990895282651824268) (lf 990895282651824268)) (lf 140200551866551) (lf 1044961022799544484) (lf 3375433)) (node (lf 127005338427527) (lf 114912455614661) (lf 132507191861423) (lf 3441023))) (node (node (node (lf 110511187370117) (lf 16912449566) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 8855446076609906966728) (lf 2089087)) (node (node (lf 47830433718279) (lf 12214362166) (lf 47830433718279) (lf 47830433718279)) (lf 35738221977645) (lf 69825498701915) (lf 3211553)) (node (node (lf 6509797393) (lf 15772418144) (lf 6509797393) (lf 6509797393)) (lf 1597507) (lf 16175145189) (lf 3490135)) (node (lf 128104447385737) (lf 1679555) (lf 141303419117745) (lf 117657408552976))))) (node (node (node (node (node (lf 286739) (lf 15771762704) (lf 286739) (lf 286739)) (lf 385069) (lf 1925327) (lf 1007699)) (node (node (lf 110512261243017) (lf 12080930868) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 5839151123) (lf 1720444884026638398)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 69825364451415) (lf 3227943)) (node (node (lf 6510092305) (lf 15301697636) (lf 6510092305) (lf 6510092305)) (lf 1614019) (lf 128108474212521) (lf 3375457))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 13758931085) (lf 1126035161941164210)) (node (node (lf 936845489248256140) (lf 15302156388) (lf 936845489248256140) (lf 936845489248256140)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 17249067233)) (node (node (lf 1677910025) (lf 131954281152576) (lf 1677910025) (lf 1677910025)) (lf 139101174472861) (lf 6510338141) (lf 3391797)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 15369543813) (lf 62129722662989) (lf 3309935))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 7449468943) (lf 16040714439) (lf 2056315)) (node (node (lf 29138736029715) (lf 11274838056) (lf 29138736029715) (lf 29138736029715)) (lf 1396146124410372118) (lf 14967070931) (lf 3227907)) (node (node (lf 119859250954395) (lf 1925315) (lf 119859250954395) (lf 119859250954395)) (lf 69823216705591) (lf 1876069) (lf 3350935)) (node (lf 1368103) (lf 7896134315035445444742) (lf 9298226494919463764140) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 12885426206) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 132506252353743) (lf 1711436586065559612)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (lf 12819325107) (lf 16980353243) (lf 3277077)) (node (node (lf 6509813789) (lf 123159664394326) (lf 6509813789) (lf 6509813789)) (lf 1581121) (lf 9076870068535266394310) (lf 3539273)) (node (lf 1384489) (lf 128106595131529) (lf 9372026984762365821102) (lf 85771570872336)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1679437) (lf 679987)) (node (node (lf 95118293082253) (lf 12886237248) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14698602707) (lf 141304358756543)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 95509714816837451367415836) (lf 69825364418591) (lf 3424553)) (node (node (lf 303139) (lf 139653278580836) (lf 303139) (lf 303139)) (lf 1613893) (lf 8855486620552901755048) (lf 3514795))) (node (node (node (lf 11074084997) (lf 15771828248) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 1695823) (lf 2023607)) (node (node (lf 82814444134824463330082835) (lf 1925155) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136010772) (lf 135804653068487) (lf 17249050849)) (node (node (lf 84122707067016) (lf 13423370312) (lf 84122707067016) (lf 84122707067016)) (lf 139100905906333) (lf 141302345490641) (lf 3522869)) (node (lf 88255274378863047984037892) (lf 47833655336967) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 11879702671) (lf 16040714383) (lf 8523833435)) (node (node (lf 86321931657363) (lf 123156577386536) (lf 86321931657363) (lf 86321931657363)) (lf 855784546461073558) (lf 16846119067) (lf 3326211)) (node (node (lf 6241361941) (lf 16913031292) (lf 6241361941) (lf 6241361941)) (lf 96111964126363120197550110) (lf 1603336999258325028) (lf 3547567)) (node (lf 10846928735012479320070) (lf 44535120453641) (lf 13503521126143666798638) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 14362001438) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 114912724066449) (lf 141304224653533)) (node (node (lf 6641530511650192507012) (lf 15436513332) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845856923) (lf 15101304989) (lf 3408153)) (node (node (lf 4362330129) (lf 15772336214) (lf 4362330129) (lf 4362330129)) (lf 141300197728433) (lf 9076870068535266164902) (lf 3293515)) (node (lf 1333091880732508196) (lf 1044945627757707400) (lf 1657386792662171728) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 6241755205) (lf 2023635)) (node (node (lf 9961593097067841052678) (lf 1597603) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3959873587) (lf 14832672917) (lf 9445881521099197104318)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (lf 103916399665309) (lf 140202833862871) (lf 3162411)) (node (node (lf 1351843) (lf 16913318012) (lf 1351843) (lf 1351843)) (lf 11953940561512599404548) (lf 876643) (lf 3424613))) (node (node (node (lf 13221601413) (lf 10469228572) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 7449862223) (lf 16577781975)) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (lf 103366241173652) (lf 1108007568553951382) (lf 17248952545)) (node (node (lf 10268868744) (lf 15033983072) (lf 10268868744) (lf 10268868744)) (lf 35738356244535) (lf 140752589668572) (lf 3473719)) (node (lf 125906229469349) (lf 113812943986823) (lf 132507057823949) (lf 3539313))) (node (node (node (lf 22541666164743) (lf 131951865233436) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 62127843434569) (lf 16980598971)) (node (node (lf 10537312403) (lf 15771959336) (lf 10537312403) (lf 10537312403)) (lf 1107989974220062870) (lf 68725718605853) (lf 3514795)) (node (node (lf 990878240020267148) (lf 123158724870216) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691372719) (lf 128108474179749) (lf 3342661)) (node (lf 127005875314855) (lf 1477220814650114056) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 110512261111943) (lf 876574) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783057) (lf 123709085524113) (lf 1153060609606779068)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311931) (lf 16980353181) (lf 3293467)) (node (node (lf 4362313753) (lf 125359358771296) (lf 4362313753) (lf 4362313753)) (lf 1153027620231151792) (lf 132506789404873) (lf 3408215)) (node (lf 1333091880732491784) (lf 876635) (lf 141303419363565) (lf 9664225296)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 14832771277) (lf 2056371)) (node (node (lf 1140973577) (lf 14362632278) (lf 1140973577) (lf 1140973577)) (lf 12148170899) (lf 120960373522580) (lf 141304359002353)) (node (node (lf 963853893275631750) (lf 125357211287616) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115557138589) (lf 1008928926708973774) (lf 3309867)) (node (node (lf 1351717) (lf 16912449643) (lf 1351717) (lf 1351717)) (lf 13490495621) (lf 1925347) (lf 3309933))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14966989007) (lf 17181884648)) (node (node (lf 12013756563) (lf 17046986878) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 6376087579) (lf 9482770506746634698944)) (node (node (lf 102814874558611) (lf 1884355) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956087) (lf 1859683) (lf 3277117)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 139104127590605) (lf 3506547))) (node (node (node (lf 40133852209157) (lf 1335326) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622121) (lf 62127843385361) (lf 2072701)) (node (node (lf 10537345173) (lf 100067638165556) (lf 10537345173) (lf 10537345173)) (lf 12819341499) (lf 12839366271999406604316) (lf 3244303)) (node (node (lf 52231030431771) (lf 15772221512) (lf 52231030431771) (lf 52231030431771)) (lf 140200551833775) (lf 1062977070777794724) (lf 3408201)) (node (lf 127005875298439) (lf 110514274869385) (lf 140203773452495) (lf 3473791))) (node (node (node (lf 110512261111941) (lf 17046683678) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766673) (lf 8855378520966094717072) (lf 69826438225983)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 35738221977629) (lf 53332690001999) (lf 3244321)) (node (node (lf 6510092317) (lf 131956428636256) (lf 6510092317) (lf 6510092317)) (lf 565315) (lf 132506789388489) (lf 3539287)) (node (lf 792726454291169416) (lf 1794253) (lf 9445818464107210014928) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3e167861905ad 0x39c0dc83290579 0xb5e14d82d28373 0x26b607381b50579) (w 0xd344d7c6490d09 0xd541ad821e9363 0x26ce303868486b7 0x1eb43cac7cd0f29)) (q (w 0x26de18f82b6936b 0x26e6319851d0965 0x1d744ddc7d90ee9 0x1cc24dfc4ab137b) (w 0x14144d849c18fb2 0x27163e687ca9387 0xb0a4e3c6630f12 0x6bc107834b0392))) (q (q (w 0x1b0c36487010e36 0x1c0600486c10d8e 0x272630b861d0d21 0x126c2da803b0751) (w 0x122c32a86730932 0x2736171814a9397 0xb124e7c15702ba 0x1f7439c86850c12)) (q (w 0x1de43be86d50dae 0x183e30784a68daf 0x19cc4e8c61d0935 0x41c14882c493a7) (w 0x275e329867293ab 0x1f244ecc7d90fad 0x143c333868513b7 0x41c25449dd8c92)))) (q (q (q (w 0x12d430b84ba93bf 0x3b41cf849c896b 0x27864e287ac8977 0xaa24f1c5ef0cc6) (w 0x1a744eb49e58192 0x1ac4357891c93cf 0x260435d892893d3 0x1a8c33b49e993d2)) (q (w 0x39424d49eb8ca6 0x27be3e6874a93db 0x27c6354869d1251 0x27c44d586b11255) (w 0x27ce3e3876a93e3 0x1e1a4fac6530ced 0x1ee430849f78fb2 0x18ac32147b98db6))) (q (q (w 0x18f24fdc57913f3 0x1f0c39449fd8d3a 0x27fe4e087248e53 0x1562500c58d0c89) (w 0x27dc3ba4a038b0e 0x1e363c7878c8eeb 0xaaa502c9ef0e4d 0x12e2503c6d30e4e)) (q (w 0x181c3404a098772 0x1262506c4a51417 0x194c33a4a0f8732 0x284e19f86849423) (w 0x1912085c6e90215 0x39441f46e98b12 0x285e30c82b6942b 0x128213dc27b043d))))) (q (q (q (q (w 0x11d429e4a198732 0x28763ec87aa9437 0x190a50fc0e511bd 0x288e2c68a218c5e) (w 0x23da366c6cd0dd5 0x39447c46eb81ca 0x1c7c3c2876e944b 0x1902513c20f07f2)) (q (w 0x18bc3204a298c5a 0x28b614f82b69457 0x10d621a84391419 0xaf221cc58d0c85) (w 0x1b443904a0d8362 0x122424d4721841e 0x28c631a82d2945f 0x19da519c60d0a9d))) (q (q (w 0x195c10f4a35865a 0x285606f8a14946f 0xada51cc4f70935 0x1f343934a3b8536) (w 0xd761ae821e947b 0x80251fc62913f9 0x19ea520c1970332 0x8bc10f4a438b46)) (q (w 0x291e3278684948b 0x292630b862505a9 0xb52525c65509a1 0x1c7c1074a4d8c6a) (w 0x293e31486408e3f 0x17cc50eca1d0fad 0x131429b4a518d0e 0x29564d984a694a7)))) (q (q (q (w 0x21ae42f886b0039 0x295e43781150222 0x66c445863b05a9 0x1ca43e74a598332) (w 0x296e3e187ce8e53 0x199a52ec7290ccd 0x13d450c4a5f89b6 0x298602a81369433)) (q (w 0x17d2531c0830269 0x5cc4374a658f5a 0x29a624484b694cf 0xb0c535c9c10f91) (w 0x29b6324833f0cce 0xb0a537c4fb1425 0x27bc3e54a71867e 0x1c9c3e6870c93df))) (q (q (w 0x9b415381ef14e7 0x3140994a75834e 0x29e606d813694ef 0x1f5253dc39d0ab9) (w 0x29741534a7d8db2 0x204253fc30909b6 0xcf44084a818a06 0x2a160b988109507)) (q (w 0x173c1fc89f30f41 0x2a1e269849893e7 0x1d823bcc7c30ef1 0x1e2e3c58a898f86) (w 0x29f639d8a7d0cc9 0x1cd2545c6530d21 0xb0c39ac7dd0f86 0x1d841ec4a8d8d0a)))))) (q (q (q (q (q (w 0x41c40846d58daa 0x2a464e18810951f 0x1f9236dc6db0fae 0x1f0436347d780ce) (w 0x1712549c0090e36 0x2a562ac855d046a 0x1c3a54bc32b043d 0x2a5a387c7af0f86)) (q (w 0x271c29443198632 0x199a54bc4d9138f 0x1cc2369c6d30f96 0xe9c54a47cb93ee) (w 0x2a6614882a693ef 0xae254dc6050a99 0x14042524a9d8536 0x16fe2df8558953f))) (q (q (w 0xb0a550c2f3056d 0x2440524aa38522 0xc6c197821e954b 0x2aa60d3854e954f) (w 0x14a2367c6d10d9d 0x2aae3f086d18f1a 0x1ce43bec78f0ef9 0x28b606a8a2c955b)) (q (w 0x87a557c1a703dd 0xcfc55142a18542 0x2ace16b88189563 0x199a55ac6550c4d) (w 0xd345464ab78c92 0xdd255cc6490a0a 0x1f243334abb86a6 0x2afe55684aa957b)))) (q (q (q (w 0x87a560c62b0c79 0x2ab41634ac38cb6 0x3fc14884ab158b 0x2b260b68866958f) (w 0x1d92565c9c50ddd 0x2b3638987658f1e 0x9b422d81f507b2 0x2b462f58664959f)) (q (w 0x1b1e36486c70011 0xb4a364c06907ad 0xa860cc81db0542 0x23ca569c29b0569) (w 0x1b6438a4ad58536 0x1cee36c873a8e2b 0x23842d286b911e9 0x169446c4ad791da))) (q (q (w 0x2b6646288d10d72 0x1a456dc45b07b1 0x2b7e36c872e95bb 0x83a549ca93041d) (w 0x18142a5471b8e36 0x1db63b683f895c3 0x87a571c311043d 0x1ec2572c329062e)) (q (w 0x1a744c747b18f66 0x1a944d34ae7931a 0x1ab44d44ae98d3a 0x1bba574cae91356) (w 0x1d7a393c7270f9a 0x9b45574aeb8f2a 0x2bbe3ca870c95db 0x1d342fa86d90f6d))))) (q (q (q (q (w 0x1ede01c82b68db3 0x1d8a578c231056d 0x11843fd47638f66 0x2340ae4af388b6) (w 0x2bde2e0855a95eb 0x2be60c281791085 0x2257dc6090d09 0x1c42360c6c30d82)) (q (w 0x2b1425446c38f66 0x2b0a388c0ff0522 0x194c3494ac38b42 0x2bfe39382aa95fb) (w 0x2c0606284d30935 0x1572581c56513f1 0x69c0f94b05874e 0x2c2602a80a8960f))) (q (q (w 0x272585c6090ccd 0x1dd454f409d84aa 0x2c361d384a08eeb 0x2c3e466850111b9) (w 0x2c4624682a30c4d 0x218a589c16d10c5 0x1e40524b158a06 0x1cc43ec870a962f)) (q (w 0x2c662468a388e63 0x189a58dc5a50cc5 0x1992176c2ef05da 0x28a58ec5ad060e) (w 0x23458b4b1f84aa 0x2c8e04381369643 0x12a2592c3091085 0xc745714b278eee)))) (q (q (q (w 0x2ca6118833295c7 0x17c2595c4db138d 0x17341308681143a 0x2cbe4ff82a8965b) (w 0x1282598c16b10fd 0x13bc42d4b33871e 0x2cde0b58870966b 0x127259cc33d10e1)) (q (w 0xd0c3424b3b8912 0x18342a64b3d8a1e 0x1e5c5a0c2ab167f 0x1f3c3a787c30e5e) (w 0x1a40fa472f8faa 0x2d1625988e89687 0x2d1e00c8015023d 0xde41ba827715c5))) (q (q (w 0x19d42aa82b49693 0x191432086130c32 0xdec13f835a8aab 0x1aec3204b4b86ea) (w 0x2d3e35b863e969b 0x2d4e3158b518aea 0x2d56108821506c5 0x18ac2b985430ad9)) (q (w 0x34005811e96af 0x2d6e35d8a2896b3 0xcca52dca5b0f2d 0x14542594b5d85be) (w 0xa6c3db8ad296bf 0x123c28884b28f6f 0x2d8e24884b896c3 0x1fea5b2c4890971))))))) (q (q (q (q (q (q (w 0x28aa5b3c06900c6 0xc8c10f4b698d76 0x160c32143138626 0xa740e082b48647) (w 0x1aec3224b6b842a 0x2dbe22385e696db 0x1eba5b8c5790c85 0x1eac2f94b738f86)) (q (w 0x2dde023813496eb 0x38409b802f0571 0x2dee28789b096f3 0xde41bd83570625) (w 0x87c1898aba96fb 0x2aee5be828104f2 0x14f25bfc0e50571 0x1f0c3cb4b8188d6))) (q (q (w 0x1f0e3c7879a8f2f 0x14ea5c1c77b0949 0x45c52c4b8588ce 0x92c08981e294b3) (w 0x2e1e16882d30332 0x199253cc07d14f1 0xeac2b84b898b4a 0xb425c5c1c70b92)) (q (w 0x2e361ac86930ac6 0x2e3e2a88a5b0cd1 0x2e4625c856505a9 0x4c23ccc7b30f31) (w 0x12725c9c135005a 0x2e5e09b8b958062 0xc42504b9981c6 0x2e762b986429737)))) (q (q (q (w 0x15d43224b9f8c56 0xadc16f8b289743 0x39415b4b298572 0x17d45b987609747) (w 0x1d86033845f07b6 0xd4c1ab8281043d 0xb425b9c37506f6 0xd4c10f4ba583b6)) (q (w 0x18d41ac82d0974f 0x2eae1c7854e9753 0x7825bbc04f16ed 0xb3612982cd009e) (w 0x12725d6c0490ad9 0x27842fa4baf81ca 0x188c15a49e18cc6 0x2ece1c783da9763))) (q (q (w 0xf6a5dac0e5026d 0x12245d74bb788be 0x2eee210853c9773 0x2782367c6cf0011) (w 0x19c1ed4bbd8c92 0x2f0613c8ae2977f 0x2b8a5e1c1df05a9 0x2f161bd837906ae)) (q (w 0x2f1e4d4826f1019 0x21ea5e4c26f0ff9 0xd8a5e5c90f020e 0xd0c4ee4bcd85be) (w 0xd761af835c93bb 0xae25e7c21b0665 0x95c1684bd1837a 0x18d4329835f0d26))))) (q (q (q (q (w 0xb5c12982d497a7 0x18e45d242538536 0xb5c1298bcc974b 0x2bc657882b8979b) (w 0x2f56006800b0241 0x2f5e3f0877d0959 0x126a5ecc335059d 0x9ac4044bdb8c2e)) (q (w 0x1d3c3a64bdd84da 0x1d3e22f85f48e9b 0x5725efc35d05ad 0x2f3415b4be1806a) (w 0x18d45ef4be38536 0x1f94137883097bf 0xa6c5e9831897cb 0x12741ce81c097a7))) (q (q (w 0x1f0c3794be78572 0x11c02680a28f87 0x258413787fa97d3 0x2fb602782d097d7) (w 0x2dfa5f7c45f0fc9 0x126a5f8c1970336 0xc5410f4bf389da 0x187c3494bf5864a)) (q (w 0x2fe6137892697ef 0x192459e4bfb8fea 0x265c182885097fb 0x2f145e08b7297ff) (w 0xc74140837a9783 0x1a5c3098698978b 0xa6c14f81208d2f 0x300628789ae8d33)))) (q (q (q (w 0xd601a82330381 0xb3204ec04d0139 0x65c01a42cd8332 0x16862d0865c806b) (w 0x17921e5c3890795 0xe241e445e58b3a 0x15161c685448793 0xea21e3c389078d)) (q (w 0x6640f043a9870e 0x7960cc81e483c3 0x179a0f1c19903c5 0x166c2e145e78b3a) (w 0x17162cd85c48b87 0x7022cdc59b0b8d 0x65c0df41c1832e 0x70e0cb81c2837f))) (q (q (w 0xb5a0e2c1970389 0x18b431e45c78c5e 0x300e317863e8cbb 0x2dba602c62d0c85) (w 0x1adc3744b6f8b3a 0x26de06e89b6980f 0x16c22d9c5930b65 0x6440e745b18b26)) (q (w 0x7360c881cc839f 0xec21cbc37f072d 0xdfc1ca43b18702 0x17462ca85d0872b) (w 0x15022e7c5950b9d 0x63c0d745418b2e 0xa8631c82a0835f 0x272a5b5c21d16d5)))))) (q (q (q (q (q (w 0x143421a49cb8812 0x1d861378760886b 0x1c025c6c6351719 0x1b2c0044701831e) (w 0x2636280088d97 0x2ba362c6e1015d 0x1c5c10740af8dc6 0x1b8e38c820e8dc3)) (q (w 0x922107c71d041d 0x1da41fc42498e46 0x1c663b583f88e2f 0xfe238ec76f07f1) (w 0x1dcc21d43f98ee2 0x15063c885408877 0x1842391c7bb0c21 0x1ef430847698f7e))) (q (q (w 0x1b163ec86c48c23 0x2ba21dc7d90875 0x1f3439140af8f9a 0x9263d982488e47) (w 0x1bea379c78f0de5 0x1f1437046fb8f1e 0x1c5e3e287168dc3 0x1b8a004c7c70011)) (q (w 0x1f1c38c46e38f8e 0x1c0e3e087028e33 0x1d4a383c7c10e0d 0x1e943aa47538f82) (w 0x83e3d2820e8eab 0x1bda36ec7850db9 0x1e143ac46f78f0a 0x1b2e3c286ca8eb3)))) (q (q (q (w 0x1be238ec7850e39 0x251c00e46f98e8e 0x100e201801c8e8f 0x721c5c38b0039) (w 0x224c00e4387870e 0x1dbe4a2801c8ed7 0x721bec37d0039 0xe3400e43898712)) (q (w 0xff61fe801c871b 0x72204c4090039 0x24ec00e47719192 0x1e16497801c8ee7) (w 0x723c7c9170039 0x254c00e4791929e 0x1ece4a5801c8f4b 0x723ddc9330039))) (q (q (w 0x24fc00e47bd91fe 0x1f06410801c8f7f 0x723e2c9370039 0x1fe400e47c791ca) (w 0x76423801c8f9b 0x103200dc01b0819 0x4420647d9912e 0x5e00b840c8023)) (q (w 0x1d1a206c8b30fb1 0x6742a247479166 0x6360c6876a8a8b 0xdf23b5c8b10edd) (w 0x6741c6437d912a 0x15060ca8540871b 0x1dca3b7c8830ee1 0x226c3c24771914e))))) (q (q (q (q (w 0x1e16447878e8ee7 0x1e923c7c8bb0f21 0x22dc3d94791917e 0x1ece44f87ba8f4b) (w 0x1efa3ddc88b0f79 0x20543e047bd9156 0x1f0645187c48f7f 0x1f323e2c8870f8d)) (q (w 0x20ec00e47c78fda 0xa8615082ce803b 0x2d023e6c3ff1395 0x69c2a847d9834e) (w 0x69c51982a68fdb 0xbfc18088588ff3 0xa541498a929043 0x15fc1ce83f2908f))) (q (q (w 0xbc0e0488b88ea 0x1fe2449c2b915e2 0xe1a3fcca3d0f2a 0xa9a44bc113021e) (w 0x1f3c56f8797167e 0x69c2d286650faa 0xcf408382c49167 0x75c31c856c9193)) (q (w 0x1f8c39d82c491cb 0xa441a68b7b11ff 0x146400b4917820e 0x8e433b492f8a26) (w 0x187449bc5c31267 0x126c250893b884a 0xada49fc4ed13a6 0x187c32d8af10666)))) (q (q (q (w 0x6dc14f82b88cb7 0x251e1ae8a30928b 0x252e06980e30edd 0x1d3e13885a50e9d) (w 0x2a2c34a825b06c1 0xebc363494f8ca6 0x254e25384ab090e 0xae24e5c2911191)) (q (w 0xc1441f4a93836a 0x24dc3394b418602 0x30262468386926f 0x1b12605c4a113da) (w 0x2cbc4ea41398272 0xcf619e8c0d8522 0x303e089810f0edd 0x3046089810f0f89))) (q (q (w 0x7dc609c70f0be9 0x3056137806308c2 0x305e39587990a99 0x22cc1538c198c0a) (w 0x2e9a60dc5a5034e 0xdec1ba827704fe 0x30761ab8378974f 0x22ce45986091835)) (q (w 0xad260dcbe905a9 0x2dac14e8c1f8072 0xaf401a815c96d7 0x153430286629843) (w 0xf6a611c795138a 0x8d42e14c2588b6 0x19dc15a8429184f 0x30a630986190cea)))))))) (q (q (q (q (q (q (q (w 0x19ec33b822f146d 0x28de3298694845f 0xadc01c82350381 0x19ec33b861f056a) (w 0xa745b582b69857 0x9fc13b821e96d7 0x30be07986c6985b 0x17c2618c4fd148d)) (q (w 0x7ba619c5930b2a 0x16ca61ac191031e 0xb122d9c71d0f3e 0x3ce0798c378532) (w 0x30e633a84290b85 0x1cfe187820f0e7d 0x30ee19f834d10cd 0x126a61ec03d0751))) (q (q (w 0x310627b8c3f81d6 0x310e06c80ed06f9 0x26e2622c3b707d5 0x13cc5074c478766) (w 0x312e076849a9893 0x4400b801b0f09 0x313e0e582c6989b 0x269400880170f21)) (q (w 0x5b40bc883698a3 0xd261a4868498a7 0x63c0ca854d1149 0x315e01a80aa98ab) (w 0xb1207dc0fb185d 0x16942a540f781ee 0xdfc1c28939129a 0x31660b68836985f)))) (q (q (q (w 0x164c2cc8665133d 0x31763248b8898b7 0x1d0a186c73d0619 0xd4616d8351041e) (w 0x126a39ec16d10f9 0xdc1d44c5f818a 0x3ac0ae849f084e 0x318e2cc866298c3)) (q (w 0x21ca632c489187d 0x18dc2594c6782da 0x31ae014855098d3 0xa41ca86cf0ead) (w 0xdfc364475786fe 0x165c2a64c6d8702 0x90612082c28b2f 0xe52631c59318c5))) (q (q (w 0x1a40f94c6f8822 0x31ae0d48c6a98e3 0x16662cc85950d01 0x165a639c06907b1) (w 0x2b8433245978b26 0x31de22a83d898eb 0x1dc263cc03d070d 0x31ee008801b002e)) (q (w 0x31f60d4805d03ed 0x31e2504c4891411 0x24946264c79832e 0x31fe0c28ac8989b) (w 0x1a0a640c7a30b9d 0x13dc41b4c838ca2 0x127421184f8990b 0x27d634f89f4990f))))) (q (q (q (q (w 0x16c2644c01b0711 0x1eca645c71d0f3e 0x25bc00d8011002e 0x323e0b6886e991b) (w 0x2f9a3c5c78b07b5 0x12ec14f80d915e2 0xeec08d84b897cf 0x187424c4c918c76)) (q (w 0xc7c0758a3a9927 0x325e2e48680992b 0x2daa64cc7351385 0x2dae2d082e585ca) (w 0x126c24e84230751 0x327600680d91937 0x327e56987b70381 0x1902650c5750c85))) (q (q (w 0x2d5464f4ca38d4a 0xea25e6c5c7179a 0x1ab45144ca58022 0x12742118ca4994f) (w 0x186c2b44ca98936 0x15d435285d30d22 0x1a4430d85669957 0x15d465585d31606)) (q (w 0x6c6284cab8d4a 0x3b454e4c51934a 0x32be21e847c995b 0xa061408279043d) (w 0xada658c6b91451 0x1e2c2944cb38c4a 0x3ac076801c8f17 0xc405587e6996b)))) (q (q (q (w 0x32bc18f836f006e 0x31e421182bd0752 0xf1465a849d145e 0x32be2448c9d0d72) (w 0xaf265bc0eb106d 0x13e401e8cb9863e 0x28bc21184c10752 0x32bc2598cb7093a)) (q (w 0x18b42448c050b1e 0x149463f86b10d72 0x60c0b6817903ce 0xeec6444caf9452) (w 0x14842594c898766 0x6c00b87a4996f 0x27041624cbb933a 0x192c3314cbd8e92))) (q (q (w 0x1c603883f0997f 0x103265ac0d91969 0xe341c4819b156a 0x159c12b81e0956b) (w 0x167c2a24cc18ada 0x2fe61358bf89987 0xada662c0d90939 0x96c2f24c1f983e)) (q (w 0x332626185a0998f 0x1a02665c4910715 0x15e443a4ccd8c92 0x18b4657816d0c86) (w 0x16ec27989d6995f 0x33463148642999f 0xada669cbd3193d 0x190266ac0eb15ca)))))) (q (q (q (q (q (w 0x8d45694cd78d7e 0x194c5e98cd30cea 0x1a9431e4bd38d3a 0x189415d4cd38c52) (w 0x1ab43224cd9806a 0x32be6578c8e99b7 0x2f6a66ec6b10c81 0x337e3218bdb81d6)) (q (w 0x152a670c4410bcd 0x732671c3910b5e 0xea2672c71b0e0e 0xbcc63a4ce7884a) (w 0xdfc1e8892c99d3 0xac0534ceb8702 0x2c0c2b44ced8152 0x18a4678c56719df))) (q (q (w 0x33d6180866499e7 0x138405880110711 0x14424c849d09d6 0x111425883c699ef) (w 0xe740e044b180a2 0x162435c864499f3 0x2a4015809499f7 0x38c09b402b814e)) (q (w 0x33fe357864099fb 0x34063ed89c51711 0x4da681c6a7149d 0x2bf2682c07d01c2) (w 0x18bc67f4d078c6a 0x342e27684a09a13 0x3072686c5b50ce5 0x2dcc18a8bf50502)))) (q (q (q (w 0x2dce2a98936862b 0x2eba5e1c6391785 0x2de40188c1d8c4a 0x344608b81309a1f) (w 0x2eb2689c0490791 0xc43b74bad808e 0x345e3548a4e9a2b 0x346616a80470265)) (q (w 0x12da68dc607094d 0x3141564d1d822e 0x192436987da9a3f 0x1b4e26d8309135e) (w 0xc52690c6a315f9 0x1e409b43158d6a 0x303a692c0db1a47 0x1ab43204c0f80f2))) (q (q (w 0x45c52484b89a4f 0x118623085f49a53 0xf22695c0750715 0x34b625c84b7088a) (w 0x4d2697c62d0922 0x155c0e04d31822a 0x11409b4d33807a 0x4da69bc1311a6b)) (q (w 0xe7c67c4d398062 0x34ee57881c099f3 0x16945de4d3d8572 0x35062ba863e9a7f) (w 0x4b26a1c57d0c7d 0x1562096c0db00f2 0x12826a2c5730a86 0x2fb42e34cf999f2))))) (q (q (q (q (w 0x2ea25f6c29b0c5e 0x2ea60ed85e117ee 0x27aa5fbc04f03c5 0x33c26a3c32709ee) (w 0x352631585730a86 0x18ac6a5c5730c7d 0x353e3588a289a9b 0x254c07a80fd0d9d)) (q (w 0x10ea6a8c76d07f2 0x26ec2e583ad086a 0x28742f7443593b2 0x28761c784988877) (w 0x28da6a9c4890931 0x2bc46994d558c52 0x356635486949aaf 0x12626adc50510c1))) (q (q (w 0x1d741ec4d5d873a 0x35864dd84a89abf 0xb0a6b1c11b16c9 0x12a26b2c1910326) (w 0x150c31344a981fe 0x35a618088b29acf 0x126a6b5c6bb0a6d 0x2de26b6c4990076)) (q (w 0xa7c63c4d6f851e 0x126a6b8c2bd056e 0x1b5c2564c439886 0x2cc1be4d738a1e) (w 0x13346b6849b1aeb 0xcfc36b4d77898a 0x15d449e4d798a02 0xf4422d8d7b9292)))) (q (q (q (w 0x35f63b1837f0702 0x1f241b58ad10d05 0x1c8c3dc874b0fb6 0xe141c182910602) (w 0x3522568c33f0c92 0x143c5eb4d7f8b92 0xe0c1c0810717fa 0x35d60718d7497af)) (q (w 0x14ca6c0c0e106f9 0xe7c2504d8388ea 0x5cc4344d8581d2 0x362623d85389b0f) (w 0x277e1c1838113bd 0xa4418087b91579 0x35ca55ec3850706 0x35ce08383830702))) (q (q (w 0x176434bc5190d2d 0x6c008837c9b17 0x12e26c7c4671b1b 0xdfc5544d918c6e) (w 0x8d40df4d93870a 0x365e193867a9b2b 0x36661be807d026d 0x36026c7c4711b1d)) (q (w 0x6d41be4d818166 0x366e15b82bd053e 0x12726cec1b70579 0x13dc33c4d9f873a) (w 0x2cc074837c9b43 0x27364e686769b47 0x514329869d09ee 0x2a7c28086d69b4b))))))) (q (q (q (q (q (q (w 0x369e1c1838101fe 0x12246b684f70289 0xcfc1be8da71262 0x27326d2cda512a2) (w 0x1abc2768d6d0c3a 0x34e425049cd86fa 0x51407184f71b4f 0x273449a8da5103e)) (q (w 0x15e449e49cd86fa 0x35dc4e688fc9b4b 0x195c0a549cd922a 0x13dc19386b10cee) (w 0x14ea6d4c9cd1aee 0x2b7c3ce4dab88d2 0x36be30b849c9b5b 0x52417182e906e9))) (q (q (w 0x35dc4e686b11b52 0x12dc22284b88293 0x13b40b38934939b 0x4fe09f8869108a) (w 0xdd41bd824d1489 0x12da522c943112a 0x13b449a4da98c5a 0x19d409f8a449b63)) (q (w 0x211209fc6b10cee 0x16246694a4582fe 0x126c6c38db09b67 0x4fc48a80b30182) (w 0x6c2798a2e827f 0x36d632b81469b63 0x28ba07bc29101ed 0x1cec4ea4db789ee)))) (q (q (q (w 0x41c28784ad0efe 0x21a41a68db71262 0x254415b88e31b6a 0xe0c1c0813f0ca6) (w 0x51a05fc0bf0166 0x355209fc2e3064e 0x15e456044ad8d3a 0x1ce43be89de9aab)) (q (w 0xcb447182911192 0x24541718869028e 0x36d638681f693bf 0x12dc25c84451b61) (w 0x4fc4ef89310c5a 0x2e406080b31286 0x35dc47e8149017e 0x126c211849c817f))) (q (q (w 0x526643849a827f 0x277e42281791269 0x35d40a480c10289 0x1fda060c9df103e) (w 0x4ba4efc079030e 0x368c4ef8c878242 0x18424efc48906fa 0x238c32482911afa)) (q (w 0x36644db8951125a 0xe141c18d170c86 0x35d631286171b46 0x23f46ba89df1229) (w 0xa9a4efc0bf129a 0x277c5cb4d759b5a 0x153a4efc37d1b46 0x190a6ccc72b0f32))))) (q (q (q (q (w 0x36c6254877b1afa 0x3044ef8185103d 0x36de49a8d77017e 0x1aa46ac844b0d25) (w 0x19241628951066a 0x1dfc3bb87230e76 0x3fc47184a90522 0x13d44988c1f0022)) (q (w 0x1874312848902a6 0xe0424e84a10c2e 0x35661c283831286 0x185c2448db11261) (w 0x1c426d8c3830702 0x366c10088e3038e 0x1d8c6be8c6d118e 0xe0c1c084a90ef6))) (q (q (w 0x31b66be8c048e23 0x254414886490c21 0xe0c6cd8d1711c6 0x1e546c94611870a) (w 0x32bc36488e30ebe 0x24c46368611118e 0x24e41bf83810e22 0x1c461df89b88c23)) (q (w 0x36c424d81530c21 0xe7c0188c79125a 0x36dc48a8d59074e 0x207c1be8da3129a) (w 0x35dc05f80c113be 0x207a308c93511fa 0x21a405c816d0262 0x35dc0608da30c22)))) (q (q (q (w 0x2522060c935017e 0x250c6c74611985e 0xbbc174869493bf 0x31e6277853698db) (w 0x14d26acc6491425 0x2af44a484d313be 0x30255ec64915a2 0x54c29b4d8f9a06)) (q (w 0xadc57882e30666 0x2a820a9c6410c32 0x1d343dc836b051e 0x30bc136879d0f26) (w 0x2e7c321857b118e 0x1adc4a4893d0c56 0x2af44718d8102a6 0x363c4a88649067e))) (q (q (w 0x3041b383850706 0x23f46bb80bf129a 0x24f45cf8c2e82a7 0x2af63ed87951543) (w 0x19240a984fb1426 0x54e47e80bf129a 0x25246bbcb531279 0x25420a9c0c102a6)) (q (w 0x3040a98d819a06 0x363e315893c82a7 0x245435d8d9b8c82 0x1da20a9c0c102a6) (w 0x2dec4344da38efa 0xe04254877d0fc2 0x1b244634db18706 0x24f43cd857b0eca)))))) (q (q (q (q (q (w 0x24c431686431542 0x25341bf83811b62 0x24b44fd893c8d93 0x134c29a46c98d92) (w 0x1f442fa866308a6 0x30bc3ca87990f5a 0x1e6e4a689390b4a 0x207c6bb86c91291)) (q (w 0x23f405f80c102a6 0x54e55e8d58817f 0x1da207bc34d01ed 0x19241c283830522) (w 0x1da627584a08d93 0x2af635386290c79 0x3602308c5730c21 0x12ca05fc0c1017e))) (q (q (w 0x14425b40c18912 0xbb40a54d778966 0x4c2c185790a8a 0x36063168d770996) (w 0x1e5449e85750c21 0x24b403483d70ebe 0x250c1c084891b02 0x52a308c0bf06fe)) (q (w 0x35dc1768d818996 0x151431680130912 0x184446385850af6 0x512176c0bf1286) (w 0xf0400b813f01be 0x12246bb84b90996 0x250c176881f022a 0xbb631680bf0026)))) (q (q (q (w 0x368424c84250b85 0x85417182ef09ee 0x15d42b9814b028a 0x12246bb84cb127a) (w 0xbb431680bf0026 0x18b42448d7685db 0xbb61768c0485df 0x12e21e0c62d169d)) (q (w 0x294c0a54545809e 0x18ac05f801318da 0xdd448a46118d4e 0x14f423987f702de) (w 0x51427882e305d2 0x132c49788690296 0x184435380131286 0x116c5324145817e))) (q (q (w 0x231c496879504da 0xdfc2bd85790a96 0x24e4171c5a5070a 0x24544a689f90ae6) (w 0x51449a86a90d3a 0x17841898b4a85d3 0x5c434889150fee 0x52c0a184cf1b0e)) (q (w 0x25241748c6d10d2 0x4c4a188951956 0x51449a862b017e 0x24b46be8b82817f) (w 0x50e1c183810af2 0x18f466982e91291 0x24d405f84fb0286 0x18ac1768931028a))))) (q (q (q (q (w 0x51636488e2817f 0xba6280814313f1 0x9b44ec8a6f0f35 0x15ec55088c70f26) (w 0x24543248643173e 0x1adc35d894d1292 0x18ac17489350d5e 0x18ac32042e992a2)) (q (w 0x23f405f82e90c23 0x30ba05fc2ed1262 0xdfc1c083d115d6 0x185c2a9863c85d3) (w 0x1a52176c9d31a16 0x1b263148691198e 0x24f2532c2910551 0x1cc10140bf817e))) (q (q (w 0x2a862448c4894df 0x12245a5c0df1471 0x312623283f29707 0x133626684c50935) (w 0x294a5ebcbd710d1 0x5c4ef44cb8996 0x294e1ce84a093bf 0x30a636c48d0715)) (q (w 0x444068829f0922 0x1246246849a8187 0x277a655c0171b19 0x32aa4efc4671286) (w 0x12346cf4cab9286 0x144428a8caa998f 0x144c32c84d09a17 0x122428a8c689afb)))) (q (q (q (w 0x18743394c69877e 0x361e20e84210932 0x361c655848b1495 0x363627585349497) (w 0xffc1fd8a290a45 0x54c4a645239a06 0x245435b894909f6 0x25446c685230d76)) (q (w 0x363429186af1a06 0x2524568891482a7 0x1adc35d8951129a 0x23f2291c6a70d5e) (w 0x13ac29e415382a6 0x363630b864095a3 0x2244133826d19c9 0xb12002c0051282))) (q (q (w 0x36c61488ce5867e 0x2f5c4984db781fe 0x9b43cd4bd79a16 0x36e62b9857b118e) (w 0x190a6ddc4e109a1 0x2f5c49e862b1b72 0x25344a489150c92 0x1abc35b86bb12a2)) (q (w 0x23f40a98d9b0d4e 0x310c0a2895082a7 0xf4c3b2848b1afa 0x2fc47e837f0702) (w 0x54c229806909c2 0x2f5e2478d76828b 0x24c425489bd07a5 0xe04034814517ae))))))))) (q (q (q (q (q (q (q (q (w 0x114c47e837f0706 0x148c29b414582a6 0x138424589ed11c6 0x34c1be43d391fa) (w 0x5141e9881e8953 0x36943214145925a 0x15c449e4145828a 0x1d9c38a81f5038e)) (q (w 0x1fdc137806707aa 0x110421e8949125a 0x32ac4ef846308d2 0x114c1bf8381028a) (w 0x2d5c617414582a6 0x1e540fa81c7127a 0xf543b3875f0e2a 0x24b43fb826f00ce))) (q (q (w 0x118c234843d1292 0xdfc1c08cab13be 0x36ea1e9c65f08a6 0x2fc0a2861b0c42) (w 0x36ea0a2c15307a6 0x51405f86130c2e 0x24da0a2c15307a6 0x24f45ab85710c36)) (q (w 0x1d9c38a81f5038e 0x1fdc137806707aa 0x110421e8949125a 0x32ac4ef846308d2) (w 0x1abc229837f0702 0xf4c2028a4a87a7 0x1abc0a980bf09da 0x2fe6c78145129a)))) (q (q (q (w 0x2544434834d1ae5 0x10fc4988cab0a26 0x54c47e80bf1a16 0x5162c58948817f) (w 0x24f41e9c57b0c85 0x2fe6c780bf118e 0x1e6a1eac41f1b0d 0x1924138893d1a8a)) (q (w 0x14bc4a8894d122a 0x366c35386af0d76 0x108423989490fee 0x54c05f841d08e2) (w 0x17a4308858e817f 0x24f20a9c1e71b4a 0x54e0a985238ae6 0x54c463857b1279))) (q (q (w 0x1e6e13685f282a7 0x190a0a9c1530c89 0x50c49e47f79b1e 0x2fc49a85010fee) (w 0x1fdc66889508fef 0x277e18082a68fef 0x2fc49a81430fed 0x1fde4de8cea8287)) (q (w 0x30ba0a1c1431279 0x33ac3af87950a46 0x50c28188688a47 0x24c20a1c0bf126a) (w 0x148c525c143180a 0x369452545238cbe 0x24b2291c52317af 0x24d4291845b17ae))))) (q (q (q (q (w 0x145384523817e 0x320c2f9860904c6 0x1647e833f0d06 0xe141bf85eb0a95) (w 0x320e31683d29887 0x32ae49e81431262 0x207c42280dd0261 0x2aa4471818502fe)) (q (w 0xe141bf8cab118e 0x142e48d491272 0x1d744ec87650f6a 0x1d7c3ca87670e76) (w 0x24b422d893d19d6 0x25445eb80bf126a 0x253435889150d3a 0x1cfa422c1530a46))) (q (q (w 0xb141b5829702fe 0xdfc4a088911552 0x2fc49a88fd070a 0x1cfc1e988c68e7f) (w 0x17d42d4884501e2 0x17346a489391886 0x27643da80050b92 0x1d943a6873b0f2a)) (q (w 0x33ac3b3875f0eba 0xcfc0a189310c5a 0x116c49e86b1122a 0x2f5c05f8935125a) (w 0x253434e895111fa 0x12a2002c1530a46 0x1ab437440bf81c6 0x160028d7a8287)))) (q (q (q (w 0x292a0a9c0df145d 0xf242594005800a 0x148e0728a2e8953 0x12da39fc39d1aa5) (w 0x38c099448f891e 0x18ec08b8a688f6b 0x23f63108558908b 0x25062ae8d950ab1)) (q (w 0x34c6634a4b8c42 0x310e03a813497af 0x44c68c4cab8226 0x358c02481349a17) (w 0x358e0898d198c5e 0x19026b9cb9f1279 0x1aa45b74d778d3a 0x2454171893c9af7))) (q (q (w 0x24e46bb86a9129a 0xb8e002862f0c82 0x24b422d87f70949 0x2544280893d0af2) (w 0xe04317864305c6 0xb8e6b980050706 0x24f23fbc6ad0c7d 0xb8c4a4862f1942)) (q (w 0x358c05f42e3800a 0x361e0028489093a 0x21a2171c2e31262 0x30bc3c989d917fa) (w 0x1aec4a88949122a 0x35cc3208d030d6e 0x24d4684894d0c5e 0x361c498800505c6)))))) (q (q (q (q (q (w 0x30bc0a288c685c7 0x12620a2c9391b26 0x1a844eb4d8789da 0xec09946a189da) (w 0x1246944d8f8062 0x1482694c63b008e 0x123409f4d9587fe 0x77c1d4837d017e)) (q (w 0xb8c002893d0af2 0xe0428184a4927b 0x12dc4984d9b8706 0x24d44348d9b0d1e) (w 0x1ee432489511a06 0x292416782d5051e 0x30bc3c989bb127a 0x363c31786430c82))) (q (q (w 0xb8c00283850706 0xaba434cd730cbe 0xf5c56f805514ee 0x1fe4496879d0ebe) (w 0x18bc3218589028a 0x141bf8381034e 0x151c43489490cbe 0x18bc2c58642828b)) (q (w 0x140a288c706ff 0x7020a2c8691292 0x2dfc578803d06fe 0x514471829b01ca) (w 0x21a44a482e3000a 0x1ae432041458a8e 0x285451d437f8c5e 0x14180830511c6)))) (q (q (q (w 0xdfc48a48c785e6 0x25240028145118e 0x15f4321414590d2 0x25240a289390c5e) (w 0x24f20a2c00510d2 0x1431786431ae6 0x2912434c2e31b1e 0x24544348a491696)) (q (w 0x18bc6848cdd126a 0x5160a2894d000a 0x44c44b80bf1a71 0xb8c0028895028a) (w 0x5162ba87f6817f 0x73a171c68f0a41 0x183c163468f8e0e 0x12dc1e28cca90d3))) (q (q (w 0x55a463c637096a 0x2a3249cc4f10122 0xcfc3248a6d0a4e 0x9ee139827a927b) (w 0xfe24a4c63905a1 0x28224a6c41b097a 0xd2c51349518c6e 0xf40df4a09868e)) (q (w 0xa6c07582b89477 0x61c0b987e8948b 0x30be0c28a8494db 0x1ad619386b50cf5) (w 0x4400b801b0f7d 0x11ac00b4ccb905e 0xd746834d7388c6 0x3fc30782c49a0f))))) (q (q (q (q (w 0x32ea6cdc9bb1382 0x253265dc99d0022 0xaa433280270d9e 0xaa24a6c2a70cce) (w 0xc2452f4847908e 0xc1c3334a5f8c92 0x36e60708af09b4b 0x283a6ddc1170969)) (q (w 0x313c0d74a0f89d6 0x1c6c36587030212 0x1cc461a41af8e3e 0x22d445e826d14e2) (w 0x64435b86a70e07 0x140452a4dbd8326 0x16942a64dbf867e 0x370e2b988a89b83))) (q (q (w 0x277e0c7819313bd 0x63403c81710fd5 0x64455c8889021e 0x4dc42e80450326) (w 0x22f445088b90262 0x371635486bb0d62 0x21746e3c1731119 0x372e56683da9b93)) (q (w 0xdaa6e6c0c50261 0x29c419f89c10e92 0x22026e7c1930322 0x22a43158dbd07a6) (w 0x5bc03c87ea9b7b 0x2224087885d031a 0x22823f5c0451b7a 0x223442e87eb02e6)))) (q (q (q (w 0x3146e681371b8a 0x36f63178cdc8fd7 0x22a26e6c3ab0955 0x3845e84dd18af6) (w 0x1ac46e488a097a3 0x372631786410d5e 0x22826e9c16b10b9 0x223442e816d16d2)) (q (w 0x28a444e4dd39ba6 0x15cc6e088a49bab 0x1aa46e34dc19152 0x22826e3c85d1456) (w 0x31526e3cdc71a06 0x9b42d28c3515de 0x15ec2b98881114a 0x1adc45a88a915df))) (q (q (w 0x190c5b48641111a 0x375e6e488b90c5e 0x1f4441c84db0cc5 0x315435f8799136e) (w 0x22d445285a50c82 0x22a451085750ae6 0x22f43248dd71142 0x22e46e988131b8e)) (q (w 0x26de14d862f1b92 0x169462a8a5b0cc5 0x45c25c4dc7914a 0x63c0c88c709b93) (w 0x2a4e0768a9298e3 0x2a4a5d5cbab093d 0x192445e4a938536 0x375e23d80a89ba7))))))) (q (q (q (q (q (q (w 0x2292505ca0b094d 0x18ac4544dd98a9e 0xae26eeccff1bb7 0x41c42e4ddf8c4a) (w 0x5c00d818c90bb 0x1abc322418d8022 0x378e07f82c69bc3 0x37966ed8dd10c7d)) (q (w 0x379e12e832106f5 0x22d46f4c5751151 0x379c446826d1bd7 0x220439b86c3186a) (w 0xb1a6f2c6451bca 0x6446f2885d90ba 0x37544db88890326 0x37962448d9e9bab))) (q (q (w 0x379e2e9863115f9 0x37b62d182f30cf1 0x22026f7c69d1ba9 0x1cdc6b24df198e2) (w 0x320c4404df3867e 0x226422d85f304da 0x1a1c280889d16e2 0x1ec4538873b0fc6)) (q (w 0x22840c981911be6 0x1ab445a862b1bba 0x3754358888d067e 0xc3a641c9b71112) (w 0x30c40bf871d0e82 0x29c46e7873b0fc6 0x83410481930322 0x197c15288ad1122)))) (q (q (q (w 0x222419f8ddd1142 0x31542f585a7136e 0x22d42e586b1111a 0x35244528dd50d5a) (w 0x3592104cc830b92 0xcfc104879d0e76 0x26dc44486b1111a 0x37bc45e88a91baa)) (q (w 0x1ab4381888c8413 0x64c0c886b10d3a 0x15d457788b4841b 0x1c0e39a8682861f) (w 0xc3c4544741867e 0x82445c8643061f 0x1aa451448918c5a 0x2bbe448888d115b))) (q (q (w 0x136c51780eb1071 0x320e10488b909a6 0x19246418dc31b8d 0x82445c8aef117a) (w 0x190435c88b50c86 0x2bbe448888d0c5a 0x22345778b5b1141 0x1cec42e48919122)) (q (w 0x320e353863e95df 0x22a26b2c9f91151 0x1e546e04dcf8af2 0x37060ca818f0e66) (w 0x22240c9819110b9 0x3704448889d136e 0x35946f582091172 0x64c0c88de28413))))) (q (q (q (q (w 0x190c30c8b7e9123 0x1a046bf88a8936f 0x140439d87e31b83 0x192428086809bab) (w 0x2f9e2468be69bbb 0x315645285a518a9 0x37c15683091071 0x22140c78193018a)) (q (w 0x16bc1ca4de38412 0x63c001854f0a9a 0x3343738755032a 0xc0c983090556) (w 0x824442818f000e 0xa9c51e81230f2a 0x64c44c8d9f114a 0x378c1048885031e))) (q (q (w 0x111c1e34003947a 0xea21cac569000f 0xc416388a11baa 0x4fc45e80f109de) (w 0x345c098849b026e 0xf340c98191093a 0x371451545af911a 0xc2441c85af1112)) (q (w 0xc4ef82a7111a 0x120c51e818f1bc6 0x65410488850e46 0x116c55540038326) (w 0x22d428088a51b82 0x1ae445e88a10a9e 0x345c26984ef071e 0x63c24d849d0c82)))) (q (q (q (w 0x17242f745af832a 0x8244ef88848dcf 0x13d4274818c8eab 0xe3c6ec418d915e) (w 0x6540c7849d1b3e 0x22a431585ae915f 0x32441c88af1132 0x1d5444682ab018a)) (q (w 0x1c8c24180031026 0x22140ca818f0326 0xe3ca8a3d0412 0x22f22d7ca3d0ea9) (w 0x16bc44686491a2e 0x10842ac40038006 0x134c241849a8b5f 0x22f43248dc70f72))) (q (q (w 0x223456f86a91bc6 0x2204576879d0f26 0x15cc2bd88a518aa 0x376c32086431152) (w 0x22140ca81930322 0x1c8e001870d0412 0x22a43aac62b1941 0x1c8e39188b5115f)) (q (w 0x277e454857b1be1 0x35944ef8dcf1131 0xc38687231026 0x1c8e2e98cf28007) (w 0x290a4efcadf054d 0x8ec2e14a4385e6 0x378445c4aab885a 0x13dc41c4ca18006)))))) (q (q (q (q (q (w 0x1ac43224dc18cee 0x37026e7c0031172 0x28f415382f305fe 0x222445e8a710e66) (w 0x644309862f0c52 0x824442818f0326 0x373c44680031172 0x187424f4dc18c7a)) (q (w 0x376651088889bab 0x1cec6bc87e31b7d 0x2cca448c89101fe 0x22446ec4ddb818a) (w 0x1a7445e8dcf111a 0x228400188b91b82 0x281c39948919942 0x63c0c9819114e2))) (q (q (w 0x1fac6ec8209110a 0x1a7445e88911026 0x223400188b91b82 0x22f66e888919b9e) (w 0x30d4503ca070e19 0x1fac45e888104da 0x337432088b5111a 0x22140c781931a4e)) (q (w 0x18bc00188b90412 0x32866e188908fd7 0x1fae3f581851025 0x24fc57680c5140d) (w 0x63c0c98191116a 0x37a41048885114a 0x32843f588a10d5e 0x1fae44880031172)))) (q (q (q (w 0x22043f58cdd1119 0x18bc00188b9117a 0x64c0c88aee8fd7 0x3632503c7eb1112) (w 0x222445e8881041a 0xe00188b90fd6 0xaac39289c110b9 0xe3c001849d018a)) (q (w 0x644503879d0a9e 0x22240ca818f0326 0xe10488850fd6 0xc0cacdc31149) (w 0x10fc29e40039122 0x1fae3528d40841b 0x31c2391c5750e45 0x217622d80691b96))) (q (q (w 0x160c6238dd31b8d 0x22e4450885d1132 0x134c27b818d09de 0x127424d8839071e) (w 0x82444280c50192 0x227424488af116a 0x64c60282ab0006 0x2214001889d031e)) (q (w 0x353c44e418d8412 0x22d4136888d0006 0xee4454485d915e 0x31542c1839d07de) (w 0x15444c885d1172 0x64461a81f318e2 0x227445788b5031e 0x1cac3cc86c30006))))) (q (q (q (q (w 0x37446b2418d831a 0x6520c6c18d1102 0x337444682ff14ea 0x2d2c41c8dd11102) (w 0x82444281930322 0x122445788b50c5a 0x6344098003113a 0x63c18788b8831f)) (q (w 0x1e646e18c548323 0x64e45788b50e56 0x28a40c98de31b89 0x63c45c8191111a) (w 0x6344098003113a 0xc44e862d0c86 0x63603d81368007 0xea20c7c47b0a75))) (q (q (w 0x34a41fe4191884e 0x2fe05f881e8327 0x36a20cac3850a81 0x1a7c6f342098912) (w 0xe163148d76861f 0x33c22a0c6310fd5 0x18ac6b348138c56 0x1f3627387cc903f)) (q (w 0x2f9a32dc6530cb5 0x4c69748398032 0x22060728c0a90bb 0x34e22d9c5930b65) (w 0x18e45d448858076 0x223631c8b909113 0x15ba21ac50d0869 0x32722b5c56b0c2a)))) (q (q (q (w 0xd7c444456f891a 0x10d622b84349113 0x2d8a448c62f1799 0x274451a48998162) (w 0x208a44ec4f701d6 0x5723ebcb670fae 0x229633d88a19556 0x3622454c1ad0555)) (q (w 0x162c3fb48af8d56 0x22e651588fa916b 0x248245ecac91239 0x355c5bf4a078aea) (w 0x190430b8619175e 0x26ec4344a3581ca 0x281c32248699382 0x11dc29e4a078d5a))) (q (q (w 0x2aae6cc82aa94eb 0xb7616d82dd0585 0x2bbe01e85570751 0xbc44980730715) (w 0x4aa5b1c1970c4a 0x262463d4b6781fe 0x2ea607a84a69723 0x1af423a84ef0a79)) (q (w 0x4540888790979b 0xe442d3854a97cf 0x3846914c0b8c16 0x4440688130986b) (w 0x39469d8b7e98ab 0x31ee072818c98e3 0x10241c384f9093d 0x140c4ba4c9d87fa)))))))) (q (q (q (q (q (q (q (w 0x140443f4ca18a0a 0x3272650cca110de 0x2d8e0cb80e516c6 0x41c287834d14a9) (w 0x74e0e981fe99e3 0xea2691ca9b1711 0x4fc24e8d279646 0x3946ce82b70c4a)) (q (w 0x34ee0fe81369a5f 0x29bc5b14d4181ca 0xc7c1908c7b0406 0x7ec09b4a6f836e) (w 0x29bc043856e83f7 0x3940fd81b70406 0x7ec0fc813683f7 0x31ec69780e51a82))) (q (q (w 0x9ec0e9821e83f3 0x52464e840b00e6 0xae40cd8625053e 0xc84188831f03f2) (w 0x31ec0728d2f063a 0x1fa40be88368293 0x59c0b887e683a7 0xc0449e41d383a6)) (q (w 0x83429b41f98522 0x83634e8a8a83f7 0x16ca49ec7950fb1 0x88e2f785f30446) (w 0xcfc1488cbd06d5 0xb0c020810c8b67 0x25142b7410d858a 0x12425a494581b2)))) (q (q (q (w 0x16a45134a6f808a 0xc2a7854d0832 0x18dc1dc8b609517 0x193c28386808773) (w 0x3e428484a696c3 0x1d6e3ad83b08a13 0xc283850d144d 0x1f543a6836a96c7)) (q (w 0x11cc234801098f7 0x1b0600186c0993b 0x1b3a004c0030011 0xc36346cf8006) (w 0x1b2e00186ca8d8f 0x1c8238fc0030e3d 0xc38d47218006 0x1b8600186e08e37))) (q (q (w 0x83a371c0030dc5 0xc4a9420f8006 0x289e0018a2692a7 0xd423abc0030ead) (w 0xc07d43518006 0x32f60018d5081f7 0x211a504c0031411 0xc4a648478006)) (q (w 0xe00181ae929b 0x24220d7c4c10a3d 0x34be51086430c56 0x152a6a0cb8310a1) (w 0x26526a8ca270722 0x1c240e64d578b96 0x13042904d658d96 0x35de2bd8a209acf))))) (q (q (q (q (w 0x36264b481a71199 0x17ca106c6290419 0x18ac4cc45f388b6 0x5c3e04d8d8c52) (w 0x36664be801b0022 0xf426cec6cf07f1 0xdea22ac455075a 0x27544084da98626)) (q (w 0x370619a83591036 0xaaa381c7031545 0x37161488dc3834e 0x2fbe4188bef1045) (w 0x371e11d823902b9 0x29be08a8a6f025d 0x372e38b878109bd 0xcc2085c0090215))) (q (q (w 0x1a6a198c2110436 0x38c2504dcf86ba 0x3fc1624dd1873e 0x7842b84dd38522) (w 0x37860d381f69bb3 0x34dc15b8d711839 0x14c2b34c1d81ca 0x2c409b4de38ad2)) (q (w 0x4543a34de7826a 0xc8a6f4cde7026a 0x12242544deb8c5a 0x289a254c62d05de) (w 0x18a43494def8b5a 0x38c6f44df18d52 0x2fdc1694df3826e 0x28d43224bf785a2)))) (q (q (q (w 0x69c56a8948946b 0x2b560fa81f7038e 0x37d60fb8a73054d 0x12aa6fbc1a70522) (w 0x1a45d94df981fe 0x37ee28788789767 0x17c23adc6cf0eb5 0xc41d44dfd8b4a)) (q (w 0x37c25081371bff 0x271c26984db10aa 0x102c5c885a50c92 0x1562203c4070802) (w 0x2b6a205c55b1476 0x40c2534a3b8756 0x34863188d209c03 0x4d2701c62b1699))) (q (q (w 0x5cc43c4e05822e 0xec05983889c0f 0x2ce14d8b7e8077 0x2492704c29b18e1) (w 0x18ac1e94e079c0e 0x38362448d869c17 0x1532524ca49096d 0xdaa114c2250452)) (q (w 0x3741994a05940a 0x21e2707c2b50572 0x1a40fb4e1182d6 0x151602985449c27) (w 0x264a70ac7210f51 0x16762cf859d1026 0x1c222cfc62b1325 0x116c3684e178d96)))))) (q (q (q (q (q (w 0x18444c946d18a02 0xe4c1ed4e198d62 0x26ec21a8a89197a 0x250c2c887c90f9e) (w 0x151c28084069c37 0x37a2203c95f08b6 0x315461a874700da 0x2ef426985229bd3)) (q (w 0x37a66f4880704de 0x37c6f98dff0939 0x22cc184848910aa 0x101c4b78de911e6) (w 0x26842d285470802 0x101e4af845b1c32 0x37a615b86250935 0x1d7456e4df381d6))) (q (q (w 0xbe45138435075a 0xbcc6f988f3060e 0x136442a8e1b1712 0x271c26984d509b6) (w 0x250c2c88501165a 0x1a4324845b0b4a 0x250e1d58adc8b23 0x308c27d875f0966)) (q (w 0x37ce22d85a5138e 0x35b46ffc3a90931 0x69c2448df309a6 0x16444b78caf11e6) (w 0x26943248407105e 0x257c4ce86410d52 0x15ec2bc857511ae 0x38644d0859d0802)))) (q (q (q (w 0x25f2200c9930a8e 0x10062cf8401169a 0x2624203c5731325 0x14a2200c59d0802) (w 0x257e22d85918a02 0x126424e80df09f1 0x381e2008e069be7 0x167446b857b1325)) (q (w 0x16742ba899291af 0x327c479499d933a 0x249410b82f30602 0x85e46b81e70802) (w 0x1b2270cc0df0261 0x169c51346c98a3e 0x340c4be4e1b8b52 0x183c47f4e1d9c0e))) (q (q (w 0x3564710c6d71c3f 0x2b52711c33f01fe 0x1d3438a836b066a 0x9b410b8b890faa) (w 0x235c2008925133a 0x38444924ad59312 0x3746104e118802 0xc04269885511e6)) (q (w 0xdac331815105e6 0x1f8c3ed874d138a 0x546324833f1ab2 0x22cc02a8bb511e5) (w 0x235c4ce821715aa 0x33fc4d086491312 0x381c4be8e11105e 0x54210bce1d134a))))) (q (q (q (q (w 0x9b410b890d1bf6 0x26842d28e1d134a 0x2624708882f19fe 0x26740f38e0712fa) (w 0x264c200892511ae 0x20bc08b8890842f 0x35a44798e1d1c22 0x235c4ce81e71312)) (q (w 0x17d2448c401124a 0x29bc3a3499388b2 0x215440380dd186a 0x21e40b2816f18aa) (w 0x2244486815109f6 0x1694708882f04da 0x35a44798e1d134a 0x235c4ce81e71312))) (q (q (w 0x85c4b78401124a 0x381c4be8cff1342 0x5462ce84070b3e 0x2e2210bc1a7054d) (w 0x134c5de440198f6 0x16762808df8880f 0xf6a2cfc293054d 0x11dc29a474780d2)) (q (w 0x1c6c0e586c6900f 0x2156136836a905f 0x21e632682f90cc9 0x1441e34891944e) (w 0xc0c133836a91af 0x23ce20d85ee84cf 0x24361a083390e3d 0x2c8a492c0e91619)))) (q (q (q (w 0x183c464496f81be 0x3324bec503020e 0xa9a066c6c10dca 0x2b7c1b58aa303d2) (w 0x1b2a372c74d0e76 0x3f409549898396 0x8fc0e7499d80ae 0x7da0e7c1f303ee)) (q (w 0x17bc4cd49a180c6 0x18e431a8998934b 0x6ac1574a6f85aa 0x6645ef41ab85fa) (w 0x2b560a8829b14de 0x2c362bb847507d1 0x2bc40ef80d10f81 0xa6c56a8a6f1b72))) (q (q (w 0x3082537c9791306 0x2ed606e8ad5863e 0x87a347c68f0e35 0xb541a983570332) (w 0x7da610c15105a6 0x293263dc021004e 0xbf41574df98536 0x19441a44dfb8342)) (q (w 0x381e32783f88693 0x384634386850866 0x69c14881a10e01 0x194416d86848e03) (w 0x389631a82d89c3b 0x5441ac888f06b9 0x994130871a9c4f 0x167e17c859e9c53))))))) (q (q (q (q (q (q (w 0x19a632682fb0cd1 0xb42715c6090cc5 0x30da716c19b0332 0x17040df4c378206) (w 0xd6e0a8835a9c5f 0x27da10fc151043d 0x54415049f782a2 0x2a9e0a88aa68543)) (q (w 0x2a52572c15115c9 0x5445714a9582a2 0xc4e0a8831295c7 0x2f025bec15116f9) (w 0x5441ae4bc182a2 0x2fd60a88bf486bb 0x2f7a18cc1510631 0x5445a44bdf82a2))) (q (q (w 0x251e0a889469693 0x2e9a008c1510021 0x5441174ba782a2 0x30b60a88c2c845f) (w 0x6a00bc151002d 0x544497401b82a2 0x32a60a88ca8925f 0x3352652c1511949)) (q (w 0x5441404cd582a2 0x33de0a88cf68503 0xc525e9c15117a5 0x54455d431582a2) (w 0x32260a88c889577 0x9ea683c1511a0d 0x5446b9427b82a2 0x32760a88c9c9ae7)))) (q (q (q (w 0x373a6d4c1511b51 0xa5c3dc415182a2 0x2fc056810a8f73 0x174413085f48217) (w 0x19343dc4dcf8bde 0x38c612e83708f73 0x17d2719c0110f89 0x1b841864e3584da)) (q (w 0x10b46e385c2861b 0x6c3dd442d8cf2 0x10b40ae46e18022 0x6c00b87bc885b) (w 0x186c3484e378022 0x38ee18f885a9c73 0x38ce00d80171c65 0x157a71ec0f10261))) (q (q (w 0x6ce2c081b30b72 0x16e6008801b0edd 0x64007801510d5 0xdd41a9827a9c7f) (w 0x1824153427b86f6 0xbd417e871e9c83 0x3916182883c9c87 0x1f9a720ce410ccd)) (q (w 0x65c15c4e478302 0x2442e14e498336 0x392e0ae8679011e 0xb52726c5a50aa1) (w 0x28325a3c199168e 0x28361af835d15ca 0x147a526c1d51499 0x2bf651b8afd0896))))) (q (q (q (q (w 0x4400d80170039 0x19ee118867a9c9f 0x203c06a80e70f7d 0x293614d8a4c9ca3) (w 0x1b822dcc0170b71 0xd4c10f46e1802e 0x73612181cc9ca7 0x712729c3571ca5)) (q (w 0x7160ff82030b02 0xa9a101c5cd0d05 0x17342f84227844e 0x39565fa83748b03) (w 0x38c272bc369055d 0x9cc1894e31866a 0x15b2139c27b16fa 0xe562bd827b872a))) (q (q (w 0x1e3a72ccb6f0ad1 0x396e089810f1a12 0xa6c5788c2117c5 0x9ce35d82729843) (w 0xc6615b83191651 0x23ba594c57b1581 0x14f26bfc6811afe 0xeb46af4e5d88f6)) (q (w 0x1adc3224d5f886a 0x2c6a730c58b1cbf 0x1cc3c74ae195c2 0x10942e24e6380f6) (w 0x39962ae85c58ab6 0xb123bac77512bd 0x162c66d4e678e66 0x37be2d58dee99b7)))) (q (q (q (w 0x39a627284f10035 0x363a545c6051515 0x340c4d44e6b97aa 0x98c2c04e6d92fe) (w 0xfcc21e83ca84c7 0x17242b5458187de 0x36761d78d9c9cdf 0x15720ebc1d70729)) (q (w 0x16344ad4e718c2a 0x92c0f24e738af6 0x14f20f2c2050402 0x18bc0eb420588e2) (w 0x379c089877083af 0x44c3b9424b826a 0x18ac1ca4e75821e 0x39be1d58e6e872b))) (q (q (w 0x118236cc6d906d5 0x4f40b0427184e2 0x5865b78d48827b 0x17ba230c7cb0a51) (w 0x256a3e5c4350f56 0x2a9c33b4e779402 0x325e64b88129cf3 0x129a380c1a50e01)) (q (w 0x9341174ac5958a 0x33fa73dc375049b 0x234c4678e7d8c56 0x39ee73d8b7c9cff) (w 0x18fc560862f1211 0x2ede0338bb69d03 0x261222ec45d177d 0x28da5dfc5750afa)))))) (q (q (q (q (q (w 0x1a4e32986930896 0x3302173c2e70c4d 0x30e41174007800e 0x30b413b827f0cae) (w 0x1c1c714427f86ee 0x3952383c1cf03ee 0x290c3ec4a379c5a 0x160c31e47d9855e)) (q (w 0x30e638082aa9487 0x4aa72ac5bd06b5 0x39545084e838e4e 0x72c562430f861e) (w 0x17345134a118212 0x17342e58a8a958b 0xd261a486870d0a 0x2a2e2ac8e2f0ab9))) (q (q (w 0x6f61d081bd0ab9 0x34821d0c04f0ad9 0x21c5204d218bc2 0x38be72c856c9483) (w 0x2fd4192835b1a41 0x4400b8772864b 0xe6c2df47738036 0x1754206821e8b7f)) (q (w 0x195432b88130bae 0x16ee2dd85bd0c36 0x341a690cafb0555 0xcbe553832f0bb6) (w 0x2132035c18700d5 0x71c73745db82ee 0x16e632a85b8954f 0x325e30d8647192d)))) (q (q (q (w 0x341a2f8c7ad0be1 0x2eec49b45e18bc2 0x16e62dc89369777 0x2ac052824f0519) (w 0x2bb43988aa2849f 0x20aa19dc33b0392 0x102a398c5c91a92 0x25a205c6730c36)) (q (w 0x1b0c12481ed013e 0x17340e48ab10e6e 0x1b2c3638e430dbe 0x2bda04bc33f04da) (w 0x4ea04fc5c10cf6 0x172c5ba41ed897e 0x2a2a124c457086a 0x2b3461244bf871e))) (q (q (w 0x19ee0108c7b0b83 0x2bd236fc1a1054d 0x281415740db81b6 0x2bd62ef89c8959b) (w 0x276451e8afb0551 0x2bde1b587490e96 0xa4419f8a050551 0x2dd63168cfe95f7)) (q (w 0x1d5a5e8c29b17a1 0x12142844757882e 0x54631a81508a13 0x1d6a524c63b1491) (w 0x66c5a3475b8702 0x16ee2ba85ba968f 0x37ba197c69f065d 0x164c70d469f8b26))))) (q (q (q (q (w 0xc6672483189a0f 0x384222bc4571abd 0x13dc6f44d5f8702 0x170a6f4c32d01d6) (w 0xea433b82390dd2 0x109432285531ada 0x13b433986170932 0x8e635786410c26)) (q (w 0x5122a9c5991abd 0x1abc6aa41458c56 0x2d9e0348b668b87 0x24aa6afc17310e5) (w 0x111c46b4def96da 0x1d6e2e5875a91af 0x3482708ce150ba1 0x1c3438589d9147a))) (q (q (w 0x203a70ac1a71a43 0x390a70dc17f030a 0x262619d8aed1312 0x4400d801710d5) (w 0x17062e081f69cab 0x150c2b985df19e5 0x3a1639d8db099e7 0x5c00d80110719)) (q (w 0x3a260788db09d0f 0x3a2e418808712c1 0x1f622bbc5770fed 0x1f660d38a3d0f2a) (w 0x1f6433b87db192d 0xabc0d688468fef 0x28f449e41ab8356 0x24f60b58860908f)))) (q (q (q (w 0x25da746c5c312fd 0x1de46e64e8f8b86 0x1a1c22987dd07e2 0x17343474a5194a2) (w 0xda470a8aed14a2 0xbf613682f505fa 0x129c50584870eb5 0x26ec4ec868f8956)) (q (w 0x17417e82af0e4a 0xf3402a8057024e 0x28f472b42fd834e 0xbf40fb870d1c2a) (w 0x17c217ec1a704da 0x2bc3ed45f1908e 0x1a0c09d8487052a 0xfe432386f90d9e))) (q (q (w 0x17c42d185a70cf2 0xec42438b26815f 0x341c3ac86cb108e 0xda405785cd1c86) (w 0x2be13682f305ea 0xd0433f8d070be1 0x2ba09dc26d0672 0x5ac02b812700ba)) (q (w 0x1824101405782ee 0x211c4ec82ab1a0e 0x7dc386870b147a 0x4ec56682f500ae) (w 0x13dc17e85070a1a 0x25ec49a8983109a 0x69c13683cd0b86 0x3a3474789fd02ee)))))))))) (q (q (q (q (q (q (w 0x1abc31e40578c72 0x255a093c97f015f 0x2bc4c1413b815e 0xe4c3658e430406) (w 0x183414a83690a9e 0x364c2cb899d0c12 0x276437982ab055e 0x1c2c3898a3d0f2a)) (q (w 0x4ec03481f70e1a 0x2d8a17ec26d034e 0xa4c1b486850406 0xaac15785a70c12) (w 0x28f442389d91bf6 0x1a40fb870d0e16 0xce605789768527 0x49c02b89fd05f9))) (q (q (w 0x233a02bc6390672 0x2bc4754127815e 0x5140c2812700ae 0x5ac43d40578c72) (w 0x255c149898285fb 0x69c136897b126a 0x195403487728527 0xf54386893703ee)) (q (w 0x13b429e81fb0fb2 0xbf413682930d5e 0x2eec3504293834e 0x1a740b5887109da) (w 0x21ca149c2930ca6 0x15e4149834182d6 0x218a149c93d030a 0x51402b829302d6)))) (q (q (q (w 0xa4e32a893680af 0x14f40fd83d51996 0x30bc41386af09da 0x241202bc14500ae) (w 0x206c11c8369830a 0x187450e405780ae 0x233c2e188ca8763 0x19bc01c8cf88a9f)) (q (w 0x18f42ac8a8b046a 0x18ac2a1839d14f6 0x2bc59b45f18ae6 0x15c2b9862b030a) (w 0x19be0c288ea8c13 0x2bc350ca85104d 0x15c304862b0ae6 0x18261cc8c4c80af))) (q (q (w 0x2c446b683bd1569 0x76c32a848b0ada 0x11042378ce1189a 0x18f435886ad13fa) (w 0x2c62237c62b0af2 0x1ac456446f981ae 0x15c31585790c7a 0x2b243588ac08eb3)) (q (w 0x3d41c98e168eb7 0x26740958c25039e 0x1a4377870d0ebe 0x27f6358863e926b) (w 0x1a4a50ec16d10f5 0xec45544a5186b2 0x168c179860d1b42 0x1e5442382af0556))))) (q (q (q (q (w 0x69c27b8935147a 0x245448c891f15f2 0x1d7c67589348763 0x21b422d8c850fb2) (w 0xec43588873034e 0x2c4c50e816d02f2 0x15c3ac875b0aea 0x197c4f48ac08763)) (q (w 0x114c1c987468eb3 0x3d4382853d0012 0x1d7c4ce812b039e 0x69c3ec86ef0e1a) (w 0x246448f84ed00d2 0x197c4f48915123a 0x24d60b188708eb7 0x213427b83271cf5))) (q (q (w 0x2aa611c88a3126a 0x7ec1ea82930dc1 0x2aa448284ed0a7a 0xa4e32f89e90eb6) (w 0xa4c46f8d0911d5 0x27a46aa87590aea 0xa4e02b865f0762 0x233c1d8c16d10c1)) (q (w 0x1d62370c23907ab 0x15cc4fe85731592 0x18ac02b86e10526 0x1b861938ba68527) (w 0x59c0b8880f0fca 0x365a3acc8151022 0xc944f5475b89ee 0x8e43ac882693d7)))) (q (q (q (w 0xa4c40d881d0d62 0x394c150405780ae 0xa8601c84a08527 0x8ba4fec3a7160a) (w 0x275a554c37704ee 0xb52499c6531266 0x2a7a4ebc19b0332 0x332a55ac3810706)) (q (w 0x2944566c4e709e6 0x234074815c94a3 0xdd4126837a95db 0x2cf42878d1a849b) (w 0x75c02888e4960b 0x35dc02b41d78af6 0x16ee2dd867691cb 0x2414588c18511f5))) (q (q (w 0xf1c2b548e591ca 0x18ac2bd80ae9633 0x239602b88e5164f 0x2394594c6b11651) (w 0xe4c51948e580ae 0x1db2519c1ad1152 0x129c4a984851816 0x26ec2808435167b)) (q (w 0x302e20e83a89777 0xcd42b886231291 0x282c4d983ab0b92 0x26ec4ec84a70956) (w 0x35dc40d46238c72 0x359202bc05711ca 0x2a9c5054639890e 0x2ba472c59d10d2)))))) (q (q (q (w 0x61459b40af8c56 0x129c1a58638954f 0x144dd8d9b10d2 0x22f231cc0ff057e) (w 0x2c9e59388bd954e 0x3fc4dd89d911c9 0x1f8c34248e58a02 0x2ca45934c858e76)) (q (w 0x27044648870964f 0x255a464c2910dda 0x23245b38cf996e2 0x8e40c2862b119e) (w 0x247a464cb2700ae 0x71c1d58b571b86 0x27043b182c715ba 0x1bbc37686f1147a))) (q (q (w 0x346e14880ff16ce 0x249c68d8b711231 0x8e446488c5123a 0x2c9c02b862b028a) (w 0x129c2438c389193 0xafc0028501068e 0x30e614882c70396 0x14f40fd84730b71)) (q (w 0x1fbc27685730aea 0x4ac5b38065024e 0x49e292862b01fe 0x13b46a687d910e5) (w 0x232467888610d62 0x1bb44ec89bb0dde 0x2dcc057164e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(2,1491011),(3,40878608940755437874414784485063458950),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,62871669684270893469147278),(26,125355601207437),(29,7342691439533838475398),(43,76473081297118850762326036),(53,653661659850430333688922292228),(56,8560226109437932347527),(75,778592301081919122990596491540652650958145518355796246532),(78,13825794191),(79,77380587552798587014054061),(87,139103792062689),(89,100617461989529),(95,548888),(96,135254830145734),(97,968373436022988947),(102,19948309149407446254534660),(109,8117414155484079988869),(121,1396149973036507155),(123,11437553313092724842521),(125,14647012062339038109700),(133,16321605477540953281576964),(134,6288235297788053268561628361850898),(147,381158791379337822417210796280128272015380),(150,707149264204210309),(156,1022563257273840241868556894227),(157,9335160514362137641032),(158,389329884951174371177438964367626783047694),(159,14094540948),(161,16980517065),(162,16980517095),(164,1008912431551160473),(168,77078245444448234050519202),(169,120960708747417),(176,9372026980363983708334),(198,92919001415813),(199,1153054010859307153),(200,1026930679424852100),(201,532376181093206766191595561092),(202,27112800355),(213,51177428023221085793878941840464576518),(215,1008928926910300366),(217,1085493417432424617),(220,99517413433477),(222,8560320698774204096645),(223,810742502202318980),(224,1026915284316102788),(225,1026919682362613892),(226,596741507091464576815783280772),(230,1324092927747874822),(231,89471357580214822426968070),(233,10470162529),(235,69823804974946435258982551),(240,819750800968704134),(241,1035923583082487942),(242,70126183859670450447646854),(246,10404391531424638009371),(252,38388006895667805359087654),(253,140752589652175),(257,14093884496544566591535),(258,1153054010859290829),(260,14899929238),(262,140204713033950),(263,1806001728584532012),(267,11363649245956354228265),(271,102266259734690),(273,61147003104704680988997221355635703874),(275,11363685274753373192237),(276,1603336999258267693),(279,77380587498732848208527522),(284,2072801),(288,11437229051170506792998),(292,4685981949314176983088),(293,8412539540465131749476),(294,9445872497404247769250),(295,594274090083926928477748560008),(297,1107986125795221654),(305,13577375657532561301551),(307,11806479219254303899693),(312,13577312604388260847633),(313,8301904128514037399709),(317,609136625549358436973267959942),(319,5192923328738667792424151628923025),(320,1085473625552068770),(329,8523265057398753345686),(336,120959433744517),(358,105014636109975),(359,104465886920854),(363,1107989974220185750),(366,1396149423549374502),(369,9482635382813418438847),(370,1130528863346401448),(371,9224480046622017315003),(372,9298185895992430764099),(374,77380587539285588705960084),(375,14899929223),(382,131948912058393),(390,262462633392378466706752110620),(391,633902378470253129172015087778),(393,869298643609600157),(394,1139543209829392546),(396,58035486812987758201766036),(401,16510656713),(402,9408979015304142626978),(407,77078356138405333248000157),(408,864795044384989340),(412,9335160514364016722016),(413,34155880939180379420876841),(414,26296534923593984560586772),(416,125351036985369),(420,4259926916113631044249863330461796784100638751),(424,311992928795602618697247981598),(429,1148524020670759074),(430,1148522920622260386),(436,1008906376451637273),(446,80273342496835),(447,16174817463),(450,2089213),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,69823804974946434319433862),(459,1459221259950268420),(464,74357498236005667501695111),(468,1026932878649892996),(472,92365486620697),(476,1040455223679312073),(480,132506722246871),(483,963883583378350214),(484,1035941177416278150),(485,1035945575865442438),(489,16510673065),(490,123156576927769),(508,15053020595190753755202),(510,923326993851793540),(512,309521886228262374873621823536),(513,932334193106534532),(515,66797837569715067205320752),(516,986377388634980484),(517,5192923327529889708908190853595304),(518,119860593524899),(534,626473226597592430476898050196),(538,15237582624165011775561),(540,16510427305),(541,1724940787072729168),(554,12101501009351378804804),(555,4685981949314176983048),(558,12101501001654058950673),(560,1400672816735158352),(567,42041683434589847805976890493713391680),(583,1108007568822427798),(584,14765162643),(596,1035949974515990728),(598,140204712902846),(600,122608969900183),(602,122060220711062),(605,115462211281029),(607,626467786025566765833172058181),(613,140752589643931),(614,14698111124),(644,1540281106178498585),(657,120960708944025),(672,17114734823),(674,1108003719927357575),(679,9335092925176375476264),(681,123324527485173324740878398),(682,1153060608197230773),(693,1071984270166769830),(695,125357748822163),(699,1139545961830080713),(704,70126184003803232857030790),(712,12987079838376689066064),(715,195720251220004),(716,210015244607582),(717,1135037413527748780),(718,103367843486942513972305945),(719,1387177408666705956),(720,1144052860663316666),(727,8560320698774741164228),(728,13429734148748914294828),(729,38385793119740276307787798),(732,382519421940295276765798195568814042849300),(733,77380587593335382042443964),(735,9335097462319832735945),(736,279803768023152502811975254024),(737,139103724904649),(738,623994323909329235073576566948),(739,104465887043734),(743,1648379043718479918),(744,1648386740299874350),(749,1008892084880941081),(752,633902378470208066786254225570),(754,1080995317645164718),(755,1144046262788145326),(760,9335092958718527439016),(761,13577312605487772540976),(772,8043708268174743437376),(775,1540282755446104086),(776,2097383),(785,1022608294668062850242652594198),(796,8376949631491085113812621641957380),(813,9408969986663605567636),(814,17181769943),(820,14020088505352482938909),(823,1008905276939993113),(829,279803768023152502811975131141),(839,63477573697285107403712218795761254404),(841,9445881522749001294014),(843,9445881514501254799550),(844,963869838073323654),(847,309519165997544756919495245870),(848,123155503390744),(858,9335137998564367016093),(864,1751936540138848260),(865,3481897),(866,124824616366432827151122451),(867,1787965337157812228),(868,5192928283521582371491473115496654),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,129661980135623791594889289),(873,38388006895683748747452445),(874,1896059428487610376),(875,12655038443398636167190),(876,34156139261156903927382064),(877,124827199257434748654903320),(878,3318025),(879,11363464594523139973161),(880,77380587377132908483682449),(881,1769972931565568044),(882,1072075721353374567144484126761),(883,1657456062096048208),(884,17181843657),(885,1134991228737126452),(889,3514649),(891,3318043),(892,16979828883),(893,3514655),(896,421971238626495623837783361260723659489286),(897,38387896273748508990152742),(899,6003873049168447226747659302797318),(903,3023145),(904,1148544913002610895),(906,3547433),(907,14352044320389790793794),(908,14499618272979467206722),(909,1783483730447679532),(910,14942340130748496445506),(911,1819512527466643500),(912,1842030525603495980),(913,140203907670242),(915,2531609),(916,3121461),(919,14056905428455328612372),(920,125904282837016),(922,3137847),(925,3547447),(926,138546787393561),(927,125908847091913),(928,11474446838077608960055),(931,12101424440460393652249),(934,3547457),(935,111225787599526599590420497),(937,3252549),(938,1974503),(939,3431418694817707868166),(940,77380587377132907812102168),(941,1153060608667033757),(944,4169450589554852831249),(945,3481929),(946,3514697),(948,123708817047700),(949,80273342496875),(950,14610298737421724516418),(951,756685010740740136),(952,1026900988382969956),(953,981897982156275784),(954,314470925711973432398193434694),(956,3449175),(958,3514711),(962,864771401797632064),(965,29319919527915765965029384),(966,3514721),(967,1134987379439861884),(968,1143994578694602878),(970,3416421),(971,3449189),(972,3481957),(973,13577312605486631624745),(978,1080944183911415920),(984,3481969),(985,963850593599782998),(986,84122706968709),(987,103366375415941),(988,15237573608719084118071),(989,819735405523927094),(990,126453636186244),(991,684627416702812184),(992,1008886589873487968),(993,2924825),(994,810728206269186100),(995,657604719426961424),(997,314470926191660835908545536073),(998,1153060609002791112),(1003,900803498021822473),(1004,1032519373351505834276999733268),(1013,140204243296487),(1014,13134568224770857803817),(1019,2854839789719541410973042209097166277392539668),(1020,15385039458423552778281),(1027,1013431976714641553),(1033,130857454854370),(1039,1126026915805282482),(1040,1134992872366907445),(1047,17613609726801645310645872814238875652),(1052,110513066672275),(1058,122060220588185),(1059,15385071001762416369684),(1066,11806425149670295044137),(1070,1035946125218201747),(1076,15237433991081509568534),(1077,80273342496798),(1084,1711436585125765173),(1088,8117382633035467374724),(1090,13221699717),(1092,9445881510650816422063),(1093,1085493419378811016),(1094,70428452356703584127434902),(1096,517249969098023311461261407400700556984364),(1097,8412530547011919970441),(1099,7268841412844082880644),(1100,1108003719121903763),(1102,140754468380829),(1104,72544293960510362747117716),(1106,633901773527669423098173825172),(1108,11363649242107861958661),(1110,17114521793),(1111,9408924968812025708689),(1113,4612194980714644938793),(1114,139104731668649),(1116,140750373781558),(1118,15033958425),(1123,8523395679379461947524),(1124,5132021616057103316909369468330004),(1131,1076477972109123735),(1138,1022608598670229528097451335705),(1145,13577312605487504162893),(1150,1062977070777917636),(1151,1724912745834758166),(1158,14905541226988472623148),(1163,4686035992508094652447),(1170,125908846616709),(1175,1148541615004549255),(1177,1153061709319733421),(1178,123151744999449),(1179,77380587633869427754893516),(1180,8301958157414907936913),(1181,633901773527709959895014596805),(1182,92363339137049),(1183,9445872508401713160340),(1184,70126147164355531113824388),(1185,99139259521501017833545753),(1186,109963310866579),(1187,9408663734191759048854),(1188,1040435979809603750),(1189,756688860038086696),(1190,34714098371530974360876913147404806476809793323014),(1191,633902378470275642222282490038),(1192,127008023060630),(1193,983027757818548728225922727940),(1199,106390158108042179981795401),(1207,110512261275801),(1214,103374594995273491332653087),(1220,3300664114626700120080608365352217005864927236),(1225,13577312604386918735920),(1230,10330568516986596392967),(1232,10920688686960572833809),(1234,13577884562641187070032),(1238,846776247090651269),(1239,1720444885033271358),(1240,14093884498192558907423),(1241,1720444882952806462),(1242,3023205),(1243,127555496870041),(1244,1148536116574019782),(1245,3383639),(1246,2810185),(1247,1481735960290443286),(1248,3383607),(1249,14093884498192760234015),(1250,3416445),(1251,37783433354953239219109968),(1252,1153061708313116883),(1253,11437373174605322559519),(1254,1108003719927685270),(1255,8117549263472565567628),(1256,16846127252),(1257,1153060608667254932),(1258,11437373172956055117855),(1259,135252212474006),(1260,3383679),(1261,3137917),(1262,38388006873161902521286687),(1263,1950091627557437476),(1264,37783433377477284535599152),(1265,37783433377478385121067088),(1266,11363464594523139842073),(1267,140204713017564),(1268,141295566454848),(1269,9408979015305954599074),(1270,120960373399705),(1271,3121473),(1272,141295700901952),(1273,277332120402534598015944507438),(1274,1148557009375428796),(1275,76171182117838041390874757),(1276,1900775),(1277,1892553),(1278,1044961022799741061),(1279,2548021),(1280,17181515945),(1281,8707894651363880632489),(1282,1391648023146627120),(1283,139104395722816),(1284,2576128490155799620174094440783916),(1285,115465033918161135642271766),(1286,631407152995754114171500994708),(1287,123709152665801),(1288,28412966863738020437499911),(1289,14093884496543291547703),(1290,84122639171612),(1291,135802303979668),(1292,112713432014996),(1293,1153054010859290825),(1294,131948912320537),(1295,819739254820618292),(1296,1900727),(1297,13490380969),(1298,1143998427991883828),(1299,262470492037476332793191841836),(1300,2097367),(1301,2097335),(1302,103366241001619),(1303,14765711508),(1304,1148522370866495638),(1305,107605761594955099728412677),(1306,140749636436121),(1307,77380587615829188171718830),(1308,139102315061396),(1309,12101960390808229715976),(1310,3416373),(1311,17114833128),(1312,1044945625811280025),(1313,140753999012041),(1314,100617461989533),(1315,1720444882952871998),(1316,999917327058518166),(1317,70126147096801536703266948),(1318,9408663735840825065607),(1319,2097407),(1320,5192928284428498056581888085262360),(1321,125908846977172),(1322,115465033918152339079282710),(1323,689133764974657566),(1324,968374536138596406),(1325,3121509),(1326,1391681012522254396),(1327,14020097521897922011165),(1328,10268868617),(1329,110511187476625),(1330,1387141674270367764),(1331,117654254436417),(1332,135254830145686),(1333,3121463),(1334,9664471105),(1335,67706598221985866740383840),(1336,11437553318590417354790),(1337,2531625),(1338,1153045214430568593),(1339,84122706968597),(1340,110511455936645),(1341,1044961022799585444),(1342,1400688211777126460),(1343,37783433305389451108974621),(1344,684600476050317336),(1345,684582881716527128),(1346,83569393803288),(1347,14094467165),(1348,3449161),(1349,626467786025566774630070681732),(1350,38387896201690914952200230),(1351,684594975807307799),(1352,115458024155421372550930456),(1353,100617462030469),(1354,76171182117838041390874820),(1355,37783433354953239219011661),(1356,1387141674270367780),(1357,1603349094557589540),(1358,100617461989524),(1359,12618144956902162448454),(1360,139102650998985),(1361,1396149973036736550),(1362,7674768858908179153032),(1363,15032918041),(1364,633901772789642017670159417489),(1365,30528992813381748808515604),(1366,2810167),(1367,10920927384338698674214),(1368,11437553318590417379366),(1369,74355948493290008633311256),(1370,1540300898059345987),(1371,1711437685778513980),(1372,38388006895662307465281567),(1373,9445818439364641046685),(1374,17114661089),(1375,1400671166997774358),(1376,17181769959),(1377,1148555905367113890),(1378,21103786620225480697445307646606786604),(1379,28412966809694825110355993),(1380,105559626350617),(1381,3121433),(1382,1139532215585275928),(1383,279803768023161519357078847496),(1384,140752589553869),(1385,103366375415972),(1386,68916889154720540321357972),(1387,77681896436254195749224500),(1388,77681896382211000220778536),(1389,12101573072442572193800),(1390,99136086609449551411879961),(1391,3547445),(1392,940942028867029695485570678852),(1393,869298644079460514),(1394,851279847053607069),(1395,1157550457016516708),(1396,141295700902000),(1397,2924873),(1398,990895282651799685),(1399,1049450876786745509),(1400,99517749108884),(1401,900799097895395409),(1402,9445881510652762808527),(1403,314465182133603519358027825172),(1404,105563586043929),(1405,38385793119740276307787796),(1406,633902378470275643323539177662),(1407,1265540635704983572),(1408,14093623317),(1409,15503777959),(1410,115465033918148489311936534),(1411,10920927384338228887560),(1412,936845489248256009),(1413,1711436584052031539),(1414,8892371098750475092164),(1415,9371909852130196578344),(1416,864791190523265049),(1417,98962556485657),(1418,810701265616691252),(1419,7674534665130284777605),(1420,589329584920738304981307015302),(1421,14020088513050473963612),(1422,14020088513050473570349),(1423,6494042135699504857224),(1424,7674552683927042113669),(1425,110512261243028),(1426,7084252354570109820981),(1427,139103724445721),(1428,139103724642473),(1429,37783433354953239219011613),(1430,38387896287284599256899625),(1431,1400652473018236948),(1432,139646432976921),(1433,14765162565),(1434,1144038015242321948),(1435,123151745294361),(1436,1008859097451716663),(1437,14430011540),(1438,3969998170393894388983600433318137190303318020),(1439,1603340847750209572),(1440,810733703222796349),(1441,10920801280799883444249),(1442,74357129206533206764601396),(1443,1108003168359571608),(1444,9445602264933125603473),(1445,139102315061401),(1446,16510623937),(1447,135256105353441),(1448,135256105345249),(1449,16175128801),(1450,139650863194285),(1451,127008962560166),(1452,117657945956485),(1453,15101255873),(1454,9298023809294114586780),(1455,9076811512392852299974),(1456,1720444884026613847),(1457,2576128491667288936085707345477676),(1458,135254360244374),(1459,84628017435285879810891796),(1460,15101075639),(1461,76776087835070967634632872),(1462,15571099841),(1463,1144046262788087982),(1464,16510673097),(1465,5192923331761425261500518847054021),(1466,16980386007),(1467,11208433799),(1468,99517748945029),(1469,14093884498192089145375),(1470,9445602261084499361949),(1471,99517749035161),(1472,1153045214430601417),(1473,139102650605721),(1474,1153054010859307215),(1475,609136019573621941037767655577),(1476,14020088513050473963580),(1477,9076838540031285583911),(1478,633902378359536635932738773170),(1479,309521886043794948980335935524),(1480,1026940575633997924),(1481,10268885125),(1482,115458654150789),(1483,115458989785221),(1484,14094114949),(1485,120956212289669),(1486,16510673125),(1487,1892581),(1488,17181843687),(1489,103366241173657),(1490,1040435979809603759),(1491,9445602263833748193425),(1492,12617996332616565071891),(1493,107602515458931721138618404),(1494,9076843046387410083975),(1495,115461875736729),(1496,124807187701924),(1497,12101951365465422241817),(1498,68916889154720540321357977),(1499,12101573059248096878609),(1500,118210654806169),(1501,4605588466690855702943667074354803879377551364),(1502,38388006967749041380261936),(1503,16175145060),(1504,9445818439364641202338),(1505,1040432131183132807),(1506,1153054008711487661),(1507,9372026932528314458153),(1508,7895855044022208176169),(1509,1080963973643952151),(1510,1085491218744877213),(1511,9298023808193663434908),(1512,1031424932129742981),(1513,77078356079855239423131810),(1514,117659959222405),(1515,125907571515539),(1516,100616455241791),(1517,135804451463325),(1518,1080943079768596521),(1519,9408663735841026490518),(1520,8117414159882394960005),(1521,76775866208404963610247316),(1522,8855121781692070961176),(1523,9371914347487110922366),(1524,792725353370058887),(1525,8855337954475728314409),(1526,104465887043719),(1527,8855337958878606925848),(1528,12148039833),(1529,139103322128532),(1530,1139516821281816738),(1531,74357424264358147099312296),(1532,1080969466973855761),(1533,8855301925678172479529),(1534,14093884498192089227295),(1535,1135033560404074557),(1536,14093884498192089202719),(1537,17181769911),(1538,1900759),(1539,16175079625),(1540,950367834143244420),(1541,1026935627428962436),(1542,26296424243129542303277076),(1543,55314555042511816999641128),(1544,6752319063033396625460),(1545,1337631218984419376),(1546,34156139337704901708029969),(1547,1391671665264181284),(1548,1391679912071176228),(1549,609121814252488070783233523847),(1550,12617949337),(1551,103366241173637),(1552,9372053975570247237780),(1553,15385147566807594008612),(1554,12101573072442572177416),(1555,1080994217999302821),(1556,77380587620358628872519861),(1557,77380587534779238151790760),(1558,869296994543485073),(1559,10201342017),(1560,1720444883154198590),(1561,202317723689008),(1562,99516071157893),(1563,1396163717401862163),(1564,31243054532702801814395578513162217144529706991636),(1565,105561639608375),(1566,1026932878649893029),(1567,120960373399709),(1568,139102315258013),(1569,110511187476615),(1570,7674777890300112208007),(1571,1148536116574019785),(1572,8892375592454497796232),(1573,120960373399685),(1574,981897982156210240),(1575,11437229051169969717255),(1576,1144034165945630846),(1577,10469777433),(1578,118209647943827),(1579,68916446356294430599815304),(1580,85768416755737),(1581,208924121587772),(1582,14020097521898996146236),(1583,14765670421),(1584,68916889231292180689494173),(1585,208915598762076),(1586,120960708944029),(1587,125351037247513),(1588,127008694264015),(1589,13134568224769045602309),(1590,116009349464196),(1591,1459210814321369092),(1592,8412530547011920011396),(1593,12101424440460527869977),(1594,114861087508179586625601596),(1595,12101501004952929615880),(1596,140752589668509),(1597,1333091880732368901),(1598,10920927381589449711621),(1599,12885696537),(1600,1783487032539594798),(1601,140204243222753),(1602,1400689311288639550),(1603,64684246653357607770718342),(1604,65894390187793823386845316),(1605,2271899778577775274351287710793772),(1606,981902380337037398),(1607,117654254436377),(1608,968389382095954055),(1609,16846127300),(1610,106115154485405),(1611,14094443003379419439198),(1612,11474446839726003904543),(1613,1026936177184374916),(1614,1013429776952729733),(1615,8412562074958963245224),(1616,139652338819167),(1617,17114775793),(1618,8412697195593711812805),(1619,16980517079),(1620,8412697197792869286036),(1621,110513200767111),(1622,100617461989509),(1623,8412530502476195242009),(1624,16174997697),(1625,116011094679700),(1626,99515802632220),(1627,628947897160002727295239962822),(1628,869294244891959444),(1629,1080983771162443888),(1630,465523892125557326400555437718122614956036),(1631,1711436585126035547),(1632,609136625549358428175966994566),(1633,15436906723),(1634,115461875736723),(1635,125907571474579),(1636,1144052860663341242),(1637,981897982155882520),(1638,1720444885033402462),(1639,1153061709319905485),(1640,2089192),(1641,17114734824),(1642,815249400767201437),(1643,9372081031806587764928),(1644,68916557090809215412502669),(1645,16980517033),(1646,16980558017),(1647,127558114255005),(1648,1144046262788169902),(1649,13134644785966536564809),(1650,11437553318590417354774),(1651,1067478469435760772),(1652,114861087796419309096181828),(1653,180333329383491),(1654,936845489248256133),(1655,9076870068535266394311),(1656,14094852773211485429791),(1657,140203236565199),(1658,14020088513050138124341),(1659,68009825913684786888851607),(1660,1108012516959322184),(1661,16174883009),(1662,10268770437),(1663,16980558049),(1664,14130768977492731273276),(1665,2089185),(1666,110513066549381),(1667,279807395833728110513388732462),(1668,16980385975),(1669,9076622340863711936647),(1670,9445872513900143747292),(1671,99516071092357),(1672,118209782161556),(1673,1035941177416278153),(1674,7268773850052505419816),(1675,2089153),(1676,968374535467483271),(1678,9076798001593969991833),(1679,11363865418738468012068),(1680,89767428002753391838396436),(1681,940942028867029695485570416676),(1682,86321931624581),(1683,68916298876917982048714884),(1684,968374535467376775),(1685,63778253305456582278062212),(1686,74357424376962982666748038),(1687,1900598),(1688,118207768756359),(1689,1049447026616762533),(1690,84122774175879),(1691,10268868743),(1692,108312164204677),(1693,1049431632984088724),(1694,8412530547011919970436),(1695,38388006967745193089564720),(1696,1139537163991588892),(1697,140753999110373),(1698,129757876101316),(1699,140204712665245),(1700,15973802213),(1701,140753999028453),(1702,17181761765),(1703,16980304065),(1704,3969679664935280474793129573946818688950059052),(1705,14765711556),(1706,17181761737),(1707,1080990362929848399),(1708,14093884498192558989367),(1709,756674562896945192),(1710,125908847050953),(1711,125351037247553),(1712,1860034480363323414),(1713,118209782161543),(1714,19948973304261589440970756),(1715,1144037465621504206),(1716,4612194980714980483113),(1717,123709958095041),(1718,14765670533),(1719,99516071059507),(1720,887312492832915590),(1721,1013429776953188487),(1722,1607818055877279780),(1723,15503646889),(1724,103670074941846170930438166),(1725,9482707449202274214062),(1726,9408852908469007302810),(1727,115460865192700605262184500),(1728,122608030015634),(1729,9445818456959444811977),(1730,120959769223301),(1731,139103322128580),(1732,8412679160296561352741),(1733,9445881516150522241214),(1734,2023550),(1735,108312164221061),(1736,1040449725517054102),(1738,1144037465621381325),(1740,1008926177124515936),(1741,15237433991081979469849),(1742,17614096576439607659686152916426702852),(1743,125908175888532),(1744,1139548160517439645),(1745,1544801748974714930),(1746,14020088513049064284205),(1747,120956547924101),(1748,9445602257236074447005),(1749,1153045214564835473),(1750,2924853),(1751,16577495188),(1752,11437553318590417379350),(1753,17114734793),(1754,1873523836016951304),(1755,93696436884977388666396697),(1756,815249400700018821),(1757,999917328065290393),(1758,16980123831),(1759,945889557857517472536567668758),(1760,767599900499239686596781842456),(1761,11363649242107862130708),(1762,11363649243207575085076),(1763,1067474069576982676),(1764,9076766473646994022553),(1765,262472305979671133941301526556),(1767,911234490275623093606938165289),(1768,120959769190533),(1769,11437373172956055117849),(1770,138003474841748),(1771,8892344050210917433480),(1772,4990062091780815668180820811907206),(1773,14764515349),(1774,14093884498193632993367),(1775,116010624778388),(1776,10920927384338698674184),(1777,9076870068535266394247),(1778,125908511432852),(1779,10268860552),(1780,16980025501),(1781,15369691337),(1782,1139548159443050557),(1783,1144041863801454656),(1784,1148555359906439358),(1785,76170591758966841065111705),(1786,18135842874297623232413704),(1787,30527590802285351592599560),(1788,1148518522441482390),(1790,13577366650333441073200),(1791,8412706204991989809284),(1792,12617996332616565317651),(1793,15503990977),(1794,118209782161544),(1795,123315119627687931564097602),(1796,8412539555860442194052),(1797,1892521),(1798,139103322169540),(1799,623979815102177205570130706585),(1800,38085258972469627871150124),(1801,10920801280799883427865),(1804,10537345174),(1805,85772108308545),(1806,1720444882952626235),(1807,115767265224433358701256726),(1808,115759333124481663594061846),(1809,38388006882169101775986713),(1810,9408695262138332397718),(1811,1148522920622260288),(1812,14610330271413866733609),(1813,1711436585126035507),(1814,135252682399907),(1815,628947897750361596845895303334),(1816,106115489062961),(1817,981897982156111924),(1818,13577312604387119996969),(1819,126458468614348),(1820,9445881518900173889758),(1821,9371815288088531288092),(1822,10268868631),(1823,1335326),(1824,114859316620739711664037924),(1825,14905446628856040955950),(1826,6198808639032118452264),(1827,702640711069302809),(1828,12148039828),(1829,5132068672287477190466748827205777),(1830,13134644792563807584292),(1831,981897982155915292),(1832,6678405983748827086872),(1833,869299743725289634),(1834,119860593524766),(1836,5152341178370962201361576002699430),(1837,8301859076023881072764),(1838,1153054010859290769),(1839,16175136993),(1840,16175079593),(1841,9297920205609078169724),(1842,76171182117838041390612644),(1843,1873531533537984534),(1844,1013431426018943123),(1845,963878634367688837),(1846,131949851967584),(1847,1044962118283944007),(1848,1112516666678870180),(1849,15637749832),(1850,7379521872338403491912),(1851,140752924778568),(1852,77380587633858429014261917),(1854,16980435169),(1855,139099495989288),(1856,17181769782),(1857,1391626030229389320),(1858,15975452360722967076886),(1859,124809201172684),(1860,11437661439067005837365),(1861,8855198339041673674776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743055,get4 s2743055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c46e84ed13d5 0x263c45389ea9a37 0x370c35884ed1a9a 0x1bbc51e85b91a36) (w 0x232402b8291164e 0x1ddc3ed868e8b73 0x35ac3ec896509f6 0x13b44ac896113d6)) (q (w 0x267402e85730aea 0x49c2a7889b0c7a 0x15c07f85b90256 0x2324358862b164e) (w 0x374a093c5c30a4a 0x2aa43238335190a 0x20f419384f70cee 0x4ac03281790fde))) (q (q (w 0x196280888301fe 0x10c4688a330c71 0x2394434859d0ae6 0x1bb451e87951376) (w 0x3fc28080650dde 0x5e441e40658d62 0x19446e8d470a9f 0x2c25f4065919e)) (q (w 0xeac22383c707ae 0x150c2b98b570ad2 0x12fe1e6862b12ee 0x167628085991871) (w 0x5145ab8a3b1351 0x254c38d45b9931e 0xb6c0d081a5130e 0xeac15482ab16ae)))) (q (q (q (w 0x16e425684fb0956 0x71c12184bf0b3a 0x370c6e982c7066a 0x27044dd89d90ec6) (w 0x1bbc37686f1147a 0x128c0328b6700d2 0x2c9c07f82bf000a 0x49c46480570522)) (q (w 0x90e6aa895680cb 0x5b43588d5510d9 0x232435880650486 0x8e43374065824e) (w 0x3372032c06511c2 0x2b32032c0650c56 0x49e6e089eb0d26 0x2072121c17f101d))) (q (q (w 0x8e441382db950a 0x1b3c2a944ad80ca 0x26ec1c88393094a 0xaac41487251556) (w 0x28442e487011a92 0x1a1c61b86050ca2 0xafc00286851366 0x154e2808291105a)) (q (w 0x16766e18d4d1051 0x2eec30583931555 0x1c944dd8501094e 0x1b1a2dcc72b0f32) (w 0x2abc5838e2900c2 0x16e408481030582 0x1b0c14882bf000a 0xb060d383470e56))))) (q (q (q (q (w 0x175c2a6853f1025 0x1fdc3398bf50b46 0x16e62ba81a70d62 0x17543f2828b0c05) (w 0x203c665817d08a6 0x13dc27384f30a52 0x15d464b85b909a6 0x20b440a82c11062)) (q (w 0x1cac3cc8d551046 0x205c2ce872d0f1a 0xa4428086b11652 0x257c47982228517) (w 0x20c45b0845b086a 0x20a46a481450b92 0x208c15f80050cbe 0x1cac3d887251aaa))) (q (q (w 0x205c2ce872d0f1a 0x209c25686b11652 0x19440c82910472 0xa2c2a9422380ae) (w 0x167439282231382 0x205c11c88270522 0x208c40c80571652 0x19425686b11aaa)) (q (w 0x168c04f840a8447 0x116c4af85ef09a6 0x35240a285c91062 0x370c41485430ae6) (w 0x1f8456f87b10f1a 0x208c11187e30fbe 0x2ca435888171aaa 0x209c40c8291095a)))) (q (q (q (w 0x15e03280570472 0x1e2204fc4f71cf1 0x33cc2948829108e 0x20c466585a308b6) (w 0x134c27384f30cea 0x27ac192830f102e 0x208c54084ad1652 0x20d4329869d1aaa)) (q (w 0x205411c882700ae 0xea202bc0651032 0x274a032c47f193a 0x13dc51c84a11276) (w 0x5c00d83868447 0xa2e1d383a3081a 0x329400d838b093d 0xb0620680170022))) (q (q (w 0xc3e2298b3307b5 0xf6c1ec83911b39 0x102e1d48dd4864b 0xe061c083830949) (w 0x282c4a984331901 0x1e5459e43838956 0x11fe3a4874b1376 0x2eca252c1a7039d)) (q (w 0x12143b6849f08b2 0x116625389530906 0x36fa256c751072d 0x68400144f381fe) (w 0x214c41e8003834e 0x141798327054e 0x21c22a9c291057e 0x35dc482459d960a)))))) (q (q (q (q (q (w 0x2c42057c57b015e 0x2be59480af1aee 0x16e63578d4d127d 0x27644dd80c50b3a) (w 0x7dc0d389768b3b 0x69c25f45d78ae6 0x233c5a181f7038e 0x17c46f08338897f)) (q (w 0x4ee2eb84bf0276 0x4ea19cc12500ad 0x1674385875d0252 0x2474467826d0672) (w 0x31425185b912fe 0x514057862b00ae 0x28e40c288428277 0x32406284a70906))) (q (q (w 0x49419cc9bb0a02 0x122c2068388897f 0xef41cf8399091a 0xfc41f9849b076a) (w 0x12941cb43b58af2 0x1b0400487510e0a 0x30944af83af082e 0x1d74385806915ba)) (q (w 0x2eb41da44178f0e 0xe7c409838b08de 0x126c25086f90c42 0x1fd420b89190af2) (w 0x249c46284f70306 0x61448a888f1086 0x32c064862b018a 0xe2a237c4bf018e)))) (q (q (q (w 0x12342b68bad0332 0x128401883df0c42 0x18ac2bc83b50936 0x15c2378b10876b) (w 0x4ee0a2813b015e 0xf7e19384f70499 0x16e4358884d1146 0x188c0ed8a3688df)) (q (w 0x26cc19a86b10c56 0x276428089bb094e 0x11645758bba894b 0x2104461890709ee) (w 0x10cc2cc8ab5094a 0x282c2e48d490956 0x11bc4ec89bb0a02 0xdcc0ed822e8867))) (q (q (w 0x212419384f70c46 0x1ac46aa89011136 0x26ec25389b3066a 0x10cc1c141db93b2) (w 0x282c4d9824503b6 0x2ad44ec8501094e 0x32c092846f1376 0x20f20edc0c50192)) (q (w 0x9341938ceb082e 0x1ac431584a3168e 0x257c269845b0eba 0x105c461422f8f0e) (w 0x2022117c22f000a 0x243c45b88570dc2 0x8be3588183045e 0x8bc44d83df1091))))) (q (q (q (q (w 0x324062846f03b6 0x1ac46aa80c70196 0x8be2dd86b483b7 0x15c09d814503b5) (w 0x33c443840af815e 0x1ce439d877d0fc6 0x3fc594891d1b62 0x1b5c3ae84588277)) (q (w 0x21c4287834d1b36 0x32c062806908ae 0x25ec15f800501fe 0x233c064884d09ee) (w 0x33e402b80af0276 0x3142dc862b12fe 0x2ca463f413b80ae 0x31342f18ce083b7))) (q (q (w 0x188424583990ace 0xed451c84a107ba 0x18ac421891909ee 0x35e439a8a5486e7) (w 0xe0e280833f1b62 0xd1c3808e2903ed 0x1b1c3bf86d70e76 0x115c1eec3af08b2)) (q (w 0x1c2c3ae806915ba 0x249c19c88c509ee 0x32406289231086 0xafc00280c70196) (w 0x76c07f83830a02 0x9fc56f85528673 0xcd41a583470ece 0x23946cd84590ae6)))) (q (q (q (w 0x1407f89c11376 0x20ec3588501057e 0x20f4034845710a6 0x2b7213fc1830fce) (w 0x3fc385875d07ba 0x115c28082bf000a 0x20f4429827f00d2 0x2eec2b9884e84ff)) (q (w 0x1e243c3879511ca 0x214c13f84d312be 0x9fe15f800501fe 0x1ac447285731149) (w 0x4a461243dd864e 0x127c1c783dd0eba 0x13dc19386770c3a 0x32c06480c504fe))) (q (q (w 0xce435881db018e 0x15e448c4129943a 0x96c6a441db86e6 0x1fec55488a506ca) (w 0xc9c33b86570306 0x355444d884909ee 0xe0c09481db0d62 0x32433e80c50276)) (q (w 0x2bc07f82bf00ae 0x13dc193822e815f 0x51405741298d5a 0x4ee0a285b8815f) (w 0x238435883270499 0x221c41f84f7030a 0x5e4062813b11d6 0x15c062813b11d6))))))) (q (q (q (q (q (q (w 0x102a057c0af03b7 0x5745768e4b0122 0x5ac41b422f89ee 0x141488002849b) (w 0x178404f4003857e 0x96e32984f71266 0x9fe4c1816d10fd 0x15c05780c50276)) (q (w 0x96c0c2888e815f 0x228c12d43399a8e 0xce462c4373909a 0x4ec06483730192) (w 0x213219cc69d018a 0xffc28f437398b2 0x1a746a643dd87f6 0xf7c0a2893687bf))) (q (q (w 0x19dc18d894f07ba 0xce41b984f71a8e 0x4ec05786530d3a 0x15c06480c50946) (w 0x76e0ed80af8c56 0xc6e01b80310149 0x2fc06643398752 0x1b1c0828952819b)) (q (w 0xdce2438e00820b 0x4ec4138b2905b5 0x12ac0208ace85b7 0x129a205c3af00b6) (w 0x42e066810b090e 0x42a20bc0290cf5 0x14044dd840b02fe 0x42e136841702e6)))) (q (q (q (w 0x243402d82950d95 0x16a41b581f7054e 0x8bc41482f3034e 0x38d43f2880f0e62) (w 0x1eac0c3817f0f36 0x42c3a4870b0e4a 0x2fc062826d082e 0x20c422d83cd105a)) (q (w 0x2074358875880b7 0x209c16d881700b6 0x206415f80c50276 0x16e0ed8057106a) (w 0x1a1c0e38e6f153d 0x26ec4ec8a711366 0x42e19f85011382 0x334014802107b5))) (q (q (w 0x2b4085875d02fe 0x2ca440e83830212 0x209c22d88350af6 0xa4441880c50276) (w 0x5fc06640219036 0xe0c20b8109015a 0x33c4408402984da 0x17ba066c9bb13b2)) (q (w 0x1d6c45285a30e62 0x134c0a7880f064e 0x3343c387ab12be 0x205c014881d0d62) (w 0x209c22d88350042 0x206c41880c50276 0x76c40c805700b6 0x16e2bc8a208043))))) (q (q (q (q (w 0x16c40d8a8f0705 0x208c6aa86b1103a 0x4ec41388190042 0x76c41a8057018a) (w 0x29444f54021828a 0x16e31888150d46 0x18c440a86a3024d 0x96c121881c819b)) (q (w 0x16e34e881500b6 0x86c49b83dd129d 0x194c27b809f07be 0xd9c121869d0c62) (w 0x209c02d88150946 0x8402b80c50276 0x134c230405b83b6 0x16c40e89eb019a))) (q (q (w 0x205440c883108b6 0x31409d88271502 0x1a746aa882300ae 0x860a281db0042) (w 0xb0458b844d0a69 0xe9401b83a7193a 0x15e24d848b0942 0x313a02dc037139d)) (q (w 0xe1c6c340cd8212 0x4400d840d0716 0x7ec3e68471002e 0x1acc2768a1b0a7a) (w 0x1fe46ed82ae8217 0x133402d8896824f 0x56437c84a10262 0xbfc42680df09ee)))) (q (q (q (w 0xaba09dc8a305e6 0x3140a7c1f714e6 0x76e09a813100aa 0x143c00f847f06d5) (w 0x43c43887c10686 0x4ec0ed80f10226 0x25dc13681a70492 0x15ec2b989571cfe)) (q (w 0x48c05f8a2113f6 0x24740a2897f12f6 0x4ba09dc62b19ba 0x24c5ab806d009e) (w 0x36646e388a10786 0xdc2138da10f82 0x1be425084cd0c3a 0x13dc0ac815d1696))) (q (q (w 0xbcc17f884d01be 0x18ac66e891d028a 0x16cc08388708127 0x9b4049813b120a) (w 0x337448e8e0b119e 0x260c0a2897f0c56 0x24e010823911d6 0x85a097ca05042d)) (q (w 0x23f46cf413b8522 0x76e2da839d0afe 0x129c2418c5f1819 0x41c4ea87390efa) (w 0x185c31282d0845f 0xaa42418c5e8487 0x275212dc60f094e 0xa561a68107157e)))))) (q (q (q (q (q (w 0xa9e241860b1755 0xb064e089bb12f9 0x674206848b0c4d 0xe2c17342db8336) (w 0x6c0088017129e 0x2bf432982db0a3e 0x23bc117887485b7 0xd8419884f71212)) (q (w 0x51451582f305be 0x83610684fb066a 0xb0417f8725042d 0x21d442888d3177e) (w 0x24242c582911242 0x83433b84f711de 0x330c57e82db0bb2 0x28ac2c4857d0f9a))) (q (q (w 0x1494251863d028a 0x83666786290ca6 0x8be42881791055 0xb0608380ff1021) (w 0xb6e108821506c1 0x19cc6b68ce70931 0x21d40b3885085bf 0x337430b8b4b028a)) (q (w 0x20440b3880e85cf 0x20aa1efcc5307b7 0x4a4205c87502da 0x58c43f412987be) (w 0x214220bc85b07bf 0x18f2219c87502c6 0x5b443244598b12 0x4a6173812888c3)))) (q (q (q (w 0x366a173c17910a1 0x28f44e089bb1872 0x20d2237c6ef0dda 0xb7a23fc87f02da) (w 0x2d9a16fc6130c2e 0x11be07f850108de 0x127e0ce87231155 0xa52252c38f0fd9)) (q (w 0xe1c24c42958a1e 0x7741e18570897f 0x118c29941dd8bc6 0x147e05880ee899b) (w 0x374a2a9c46b0a65 0x2bfc5b3459d965e 0x16e650482c48b53 0xbb627682ed17e5))) (q (q (w 0x36d22ddc40d0715 0x2d9a031c26f00c6 0x13ec25545d78e4e 0x19dc27b88508bb3) (w 0x234c10b82f305fe 0x178e0bf88368bc3 0x205a2f8c16510e1 0x3ac40746038762)) (q (w 0x18c61908c2a8c1f 0x41c36b8e1f14a9 0x17c44264107869a 0x29c11b802a8be3) (w 0x8de0b38866814f 0x5cc2f146399086 0x195e0b988608bc7 0x19da337c22d0519))))) (q (q (q (q (w 0x143c083467b9926 0x254c08081048d1f 0x318466c815c8203 0x1841c98c24820b) (w 0x10b627b842c8d27 0x1a0634082450b9d 0xdcc0c486c70dfd 0x31b2351c0bf020e)) (q (w 0xeb459e46b380f2 0x1b3e27b88428d6b 0x164e2c985951349 0x22ac0bf809f10a1) (w 0xe741f6409f9242 0x161c53d43ed8b0e 0x8c01285508daf 0x20ac0a489208047))) (q (q (w 0x1546008838a804b 0x292a370c1651021 0x1241f446ff81c6 0x289441a470187e6) (w 0x1c9e07687be8e47 0x1cc6232846d0021 0x20da3acc4871751 0x1b5a3bfc16b02ee)) (q (w 0x268236bcd5d0c42 0x1ad4255478d84de 0x1fe46f687ec8d6b 0x19e461382ba8f37) (w 0x1f3635889208cf3 0x5fc41e47d98c8a 0x204e0bf88508fef 0x18f430b8b4b12f2)))) (q (q (q (w 0x18404b48698fb2 0x40c1248afb03ee 0x9b40838d210212 0x69c19f83830052) (w 0x26144cc89950a02 0x23bc05f89791322 0x1a74356895b11a6 0xa63ec812310d2)) (q (w 0x2422030c17f1081 0x2482014c0291442 0x25e4014858f0252 0x25e4356820c812f) (w 0x25c1b380290b1e 0x4260bf885a8207 0x27643cc8a9b1425 0x317a106c7250e56))) (q (q (w 0x17846e1861d0cda 0x69c14885a3041a 0x13dc198809e841b 0x27e1b386730cea) (w 0x21443f182ff13bd 0x18743238b4b1426 0x69c280820d013e 0x25e414889851332)) (q (w 0x163c35688ef11a6 0x242408180970052 0xa42c786ad1456 0x20ac6a382e68053) (w 0x21d204bc9791242 0x25e44cc8501020e 0x207204bc029012e 0x163c740409f9592)))))))) (q (q (q (q (q (q (q (w 0x1f344bc89210252 0x30bc4bc4097812e 0x20aa014c0970052 0x5cc4364097830a) (w 0x41e16f863c8207 0x13b4085858f0d5e 0x19c424d40298052 0x3943218617142e)) (q (w 0x8366f485da8253 0xa444e8a35045d 0x4a404b424992f2 0x9243e686ad0b1e) (w 0xa611c802912f2 0xa204bc2a7094d 0x7da124c6ad1742 0x9b46128e350a92))) (q (q (w 0x1ec43b186c308b6 0x8406f8222854f 0x5fc41f4223913a 0xb9e308802885bf) (w 0x4da17fca470691 0x4fc61e4331942a 0xaf415b8625175e 0x34cc5bf434981ca)) (q (w 0x19c44f684a10c4a 0xcae07283490656 0xa431586430126 0x209a049c2e70d3a) (w 0xa40498021041a 0x368421286788127 0x3104250861d0c4a 0x83627b80eb065a)))) (q (q (q (w 0xd2601480211c36 0x129c3bd8a61054d 0x120c6af8e3d0a02 0xe0e0b9887a854f) (w 0xa9e06f8b4b054e 0x2abc1e88b8b0be5 0x116c386875f0f5a 0x15243ca879a8a93)) (q (w 0x2ba457388f904da 0x1874310838f054e 0x37c1068b4b0942 0x1a74315865f09ee) (w 0x4a61958128854f 0x178a195c173106d 0x34dc68a42a7854e 0xa9c32b4549826e))) (q (q (w 0x92404983490052 0x24e049810305ce 0x1ddc349845d0d45 0x10b417987f90ebe) (w 0x48c28082911422 0x16c3c2410381be 0xe3c08188fb1a16 0x187431284830916)) (q (w 0x37c5a586f90942 0x247c11b884309ee 0x18ac09488e1124e 0x231432f89f10052) (w 0x16e04986b11232 0x8440e820d15f1 0x24c01486b100b6 0x210c0bc881c80b7))))) (q (q (q (q (w 0x18ac66e82368207 0x16c1118cdd1086 0x16e04980290c56 0x51402d8cdd1239) (w 0x8e4014862b0126 0x19441a386848053 0x24e28b8a6880b7 0x4a64cd845b0b25)) (q (w 0x1ed2111cb9f130d 0xb4c151876b00fa 0xa9e28b88448493 0xb9e4bd816d10ed) (w 0xd2641689a31a06 0x345c491817310ed 0x268c1a482a712f6 0x1daa153c96d1216))) (q (q (w 0x2e4c09a80cf1a52 0x45c18488530262 0x25742c688d48693 0x266c619812904da) (w 0xcd427d8686885b 0x12d222ec2cf1492 0x1a1c27d89910aca 0xd0c43b45e18b2a)) (q (w 0x1eac4ec845d0bc2 0x25ec5108923085a 0x16546848cdd194e 0xf22216c1170c76) (w 0x151422285650492 0x189451084b70972 0x92608b863b05a6 0x30144c884891119)))) (q (q (q (w 0x92612482cb022e 0x1f6c4e2834918b5 0xb5414d88f108ba 0x1654216899f0492) (w 0x92648581170c76 0x2d6c491816b10ed 0x25b41538249105a 0xa9c124882d05ce)) (q (w 0x1a7c332424992da 0x72441742a7852e 0x260435b89a68597 0x1a0c2f58cf485cf) (w 0x1c9456f89d90faa 0x192414882a915f6 0x128437f84988693 0xb2c07d82c68793))) (q (q (w 0x3ee14880c70196 0x15a42b3805303c1 0xa061888280885b 0x14da22ec6151529) (w 0x67431344e389c6 0x5ac3f445658336 0x5a43fa45e18302 0x7da328c5e110ce)) (q (w 0x69c0348b07047e 0x19ce60b8dc28cdb 0x38dc1c38c891619 0x5c00d80111976) (w 0x19e631d8dc88ceb 0xd4234fc3871c19 0x1482351c3050616 0x131e25a84b9098e)))))) (q (q (q (q (q (w 0x1a5422085f908f9 0xbdc5b145218d36 0x15cc2b345f98606 0x1fa234ac62b0a86) (w 0x1bfe09b886d0106 0x289a36fc3070dbd 0x17d40f78413044a 0x1374136830c8827)) (q (w 0xc362098265144e 0x17242e986830f21 0xcfc32484008827 0x174e2b9855c8803) (w 0x87c56182e11719 0x22241bc8375045a 0x136c5de422d86b2 0x254c242876c85c3))) (q (q (w 0x16ac4dd8435094e 0x19244af89c70f0e 0x1ae455d435988b6 0x1ed6058811e8f37) (w 0x23322cec2910b39 0x64425047cd995e 0x122c2778bd5139e 0x25023ecc0bd0912)) (q (w 0x84c707482f8afa 0x211610e81970336 0x35a445385731cc9 0x6740cb82130cbe) (w 0x12242b24869916e 0x9c6b248838ca6 0x7a411f8041015a 0xdac6d88a990552)))) (q (q (q (w 0x1f8c3a6873b15be 0xcfc14881f90826 0x225400a800f0032 0x228c45583010c92) (w 0x6452c87ba804f 0x1dba020c015001e 0x22ac2ba857b10d2 0x7a600a800f0032)) (q (w 0x30140f48845110d 0x3c00c87850cbe 0x2e0c41d41e9802a 0x7e65ba88a302fe) (w 0x8640cc816116ad 0x7a40fc88ba82c3 0x5400780190f0a 0x18bc1b18e2c83d3))) (q (q (w 0x5400780190f76 0x293a0fcc21d0432 0x2d4c013423f8d4a 0x127c45f85771176) (w 0x67431585750ad2 0x17541e388ab0332 0x15d40fc856d0ad2 0x664455849f0c56)) (q (w 0x1f140f48785033a 0x64007801517e2 0x7e6180836a804f 0x541ca857b1481) (w 0x38ba154c19d0332 0x6646aa85790d3a 0xd8e3158219033a 0x15cc5ab8a3f1cb1))))) (q (q (q (q (w 0x21a445d83630052 0x22ac31582a90ede 0x227c5f887c5004e 0x8640ce819903d2) (w 0x3c00c8785102a 0x5413d4027802a 0x10020f4c19d0332 0x65c2ad427b84da)) (q (w 0x4fc1d44363833a 0x127e31988828827 0x2c6a2bbc72914bd 0x13ac5c045d589a6) (w 0x21a62c18a7a908b 0x221a441c6a90c81 0x140c42f488997e2 0xd9c0c28026913b))) (q (q (w 0x644a487bc9143 0x66400a800f0336 0x1040b687be914b 0x6400a800f10d6) (w 0x1f743bc86b48083 0x2ed43e281a705fe 0x257c26981671076 0x1d743c387930d26)) (q (w 0x584311876f0ee2 0x227c5a388ab03ae 0x18bc4eb80f10082 0x389c45f886b0a0a) (w 0x17a43dd88a5066a 0x5400780190426 0x22c444a819d0332 0x106450888f079a)))) (q (q (q (w 0x18ac0ebc6e70ae1 0x84e22d819d0332 0x1eb43b688ab0b4e 0x1e5424283ab075a) (w 0x1ad425384ab12a6 0x2c2217fc8b1112a 0xf1c21e8adb0892 0x9bc10987c70756)) (q (w 0x22ec2d285f504ba 0x641ca876f0052 0x6740cc8015001e 0x151c251845b079a) (w 0x1ef43bd87b10ec6 0x169e00a800f0032 0x66400a83950051 0x84a1cac4a3033a))) (q (q (w 0x16942a587950f5a 0xe4c45583951176 0x12ac17f860b0756 0xf342a385a7094e) (w 0x2d5c67983c68427 0x5860cc801502c2 0x3c00c85e90f7a 0x229c25183cd002a)) (q (w 0x58401442138426 0x22ca17fc4a31652 0x1f1400e83958612 0x65c0cd8b7f1c32) (w 0x6400a800f0ede 0x640b082a90ee2 0x3c42518015001e 0x22ac17f88bb102a))))))) (q (q (q (q (q (q (w 0x223c020821301fe 0x1062f483cd1142 0x22aa0b0c5730f79 0x130c6ff419b973e) (w 0x345c109c5a107fe 0x66c66e84890aca 0x6402087b30c5a 0xf3410e8015001e)) (q (w 0x1592020c8a1111e 0x1ecc244862d0426 0x3c00c88bf0a02 0x227a109c21d002a) (w 0x345c109421d913a 0x22844478041079a 0x127c10e419b8336 0x14046a787b28427))) (q (q (w 0x1040cd8213117e 0x3c00c88a1111e 0x35ec3224041802a 0x15e4315856d0ad2) (w 0x6740cc80271156 0x135465f41998432 0x84e0b68e3e8337 0x28f43ca8b3f1151)) (q (w 0x65c43441ad835a 0x5b44354197833a 0x640b5886a833b 0x66210cc015001e) (w 0x17a4020889b0426 0x66635d8a008083 0x1ef2109c5790f79 0x64320821d8c56)))) (q (q (q (w 0x228c35d8015001e 0x13bc25040418082 0x15a455e8b6e8553 0xbfe315857316ae) (w 0x9a24fc5150181 0x6402087850432 0x3192007c015001e 0x18b4259401589de)) (q (w 0x866007869e8083 0x3c1c583890081 0x36c45dc87c48083 0x1eec6ac87e30e76) (w 0x18b425c80f1022e 0x1e44435816b1996 0x1e3c02084fb0a2e 0xe241c384090432))) (q (q (w 0x3c1c583fd0806 0xe2c1c484b88083 0x332c52b862d001e 0x1046cc818502e6) (w 0x3c1fe84030812 0x5cc43540418946 0x159c12b85e68433 0x2b8c15b42578ada)) (q (w 0x1aec65b44ab8536 0x104626838b1452 0x18b41c483fd0812 0x159600784030cfa) (w 0x31342b288ad0f21 0xff420484030082 0x15e46604041801e 0x84e1098b6c8acb))))) (q (q (q (q (w 0x2e44191858308b9 0x17a410987851ad2 0xff420183870812 0x2a52109c65f001e) (w 0x13bc24c445d8b06 0x84c6c3878e8adb 0x84e007838b070e 0x2c6c71586050ce5)) (q (w 0x1dc42d281a70e5e 0xe342f4865f08ba 0x134c24e80c507fa 0x3c1c3838b0932) (w 0x313410e8cdc8b4f 0x102420183fd02fe 0x1e3c27b801d001e 0xe2c1c384990b4e))) (q (q (w 0xff420182131b32 0x10243b9800f0812 0x84e00783fd0806 0x876007838b097d) (w 0xfa41f780850901 0xe1c2f4858d010b 0x100c20487730712 0x84c3b7800f07fa)) (q (w 0x21c2c683ee897f 0x127425f84ef01de 0x1dcc1c58389070e 0x874109876f054a) (w 0x3c20483fd0806 0x21429884988427 0xe1c2f48a0107d2 0x1dcc2c6838b0712)))) (q (q (q (w 0x3c1fe84030812 0x1ef43158564810b 0x1dcc0428389057e 0x3c1fe84030812) (w 0x20c08f421d871a 0x28c43e3845307d6 0x1e1434582711c6a 0x1dbc0208d170c82)) (q (w 0xb942d08d031b32 0x2142f4838708ba 0x84c3e2829b0c4e 0x100c20487730c5e) (w 0x3c1c4838b07fa 0x2c6c3e887b1071a 0x18bc14d86270c8e 0x1dc42d2821d0f76))) (q (q (w 0xe1c1c685e908ba 0x100c20487730716 0x84c3e2800f07fa 0xe2c1c38a870cbe) (w 0x5e46cc4083801e 0x2ebc6c38cb50f7e 0xe1c041878f093a 0xff420184090716)) (q (w 0x20e10987c5001e 0x189a042ce0b0f79 0xa6c5cf8d0316d6 0x4e435142138c56) (w 0xb1c16282cb0392 0x68c0d486070c92 0x2c6c3358e2b0cd2 0x27144e085a51846)))))) (q (q (q (q (q (w 0x15cc37786ed0ee2 0x1eec66080ff16ce 0x32d43de862b0426 0x1274269878f018a) (w 0x1dac1c684991b0e 0x2143b7838906fa 0xe1c1c58baf0f7e 0x100c0208c8d0106)) (q (w 0x4e6007840907fa 0xe2c5d7819d0f7d 0x100c09c8d99070e 0x4e6007840907fa) (w 0x168c2d28d451721 0x2e440b08a94833b 0x1e3c18488b302c3 0x17a42b68d87003a))) (q (q (w 0x100c1c58387071a 0x1f14007840907fa 0x6a6042876f0272 0x19240ce8a87138d) (w 0x95c2b980290f1e 0x1e4428087bd0c56 0xe241c3838d0bd2 0x323404283cd0716)) (q (w 0x6a46cc845b0082 0x3c20483fd0806 0x2d9c383419d8106 0x1bbc3868069133a) (w 0x31406f88470f7e 0x100c0208c8d0ed6 0x20c007840907fa 0x1dbc09c87c5034e)))) (q (q (q (w 0xbe4727849d010a 0xe2c1c388b30612 0x3c20483fd0806 0x2143b781390f8a) (w 0x17a432f81610b4a 0x100c1fe8387071a 0x1b220b0c00f0812 0x194c34e8a8b0ae6)) (q (w 0x6740b0878f0052 0x17a409c80850352 0x1046468387071a 0x3c20483fd0806) (w 0x7fa020c083079a 0x16bc54a408383aa 0x586071849c810b 0x220cec1131499))) (q (q (w 0x440204009818e 0x35cc00d81a99976 0x5dc42d41ff88d6 0x20d410ec4ef0427) (w 0x4fc577849c84af 0x85a172c2bd04e3 0xdf651e89c51616 0xfae51e89c51c81)) (q (w 0x18f2176c2ed127d 0x185c30e842516e6 0x109624d84a113a6 0x30741588b791a79) (w 0x12fe5cf89988563 0x4fc69342b18562 0x15963218617175e 0x1592209c413175d))))) (q (q (q (q (w 0xac40db81b51a76 0x24aa0dbc8f9144a 0x5e44c142b1830a 0x168670589988acb) (w 0x5dc69982a910b5 0x168e35d892b0c86 0x6140bc8e3b1255 0x24ac10e849a8b4f)) (q (w 0x8762d186bb0c2e 0x191430b8d330939 0x169c4c1821d0c82 0x87641a82b30462) (w 0x315a159cba11331 0x367c61683e507ce 0x189414e82e5093a 0x3ac50b82b70c86))) (q (q (w 0x60c495885b101a 0x20d445f818502f2 0x23e40db85a1043a 0x1aec6c6864087cb) (w 0x5742ab80348b47 0x216c27780eb0942 0x168e2d1892b02ee 0x20d42d18b311bdd)) (q (w 0x168410e83e51306 0xab20dbc8f9036e 0x216c06483090bae 0x70c01e84a109de) (w 0xbb44cc89ab0ae6 0x9c424489750566 0xf34152819f0c7a 0x87646e8d8d0522)))) (q (q (q (w 0x26ac13683011be9 0x1adc357892b1352 0x15cc4cc42b38d76 0x18f410e80390386) (w 0x67c1488d8d0566 0x87646e8069054a 0x26a4180826d029d 0x1adc357892b1356)) (q (w 0x67c0628a2b0d76 0x13ec12d414f91ba 0x28bc18789750a6a 0x1d9415784d3024a) (w 0x1c4c51e83eb1376 0xc040fb870d0e16 0x24ac4d489ab04da 0x1a435d86b70d5e))) (q (q (w 0x874489814f1456 0x53e46e819f00d2 0x1284529803d0385 0xe745258d5c843b) (w 0x87401c81c30b06 0x20d40a7896504ae 0x35544cc421d854a 0x259410e892b0d76)) (q (w 0x216a0a7c835029e 0x11fc4c1421d82f2 0xa442d4414f829e 0x96e01e82a084af) (w 0x28a150c39d1495 0x350a159c0ab0886 0xc4a176c62f0d72 0x9c4602427784ee))))))))) (q (q (q (q (q (q (q (q (w 0xc4e0178136861f 0xf9615284bf0385 0xf94189c0e30625 0xa861508d9e87cb) (w 0x7e21f5cd691355 0xf940a741f984da 0x636071818c829f 0x12720a7c5a1029d)) (q (w 0xf96244803d0072 0x110e43f816b1069 0xa2a0a7c14f036d 0x231c25c84c1088a) (w 0x12ca0dbc6370912 0x111631b85670896 0x11fe223844b0969 0x421d0c3a11981))) (q (q (w 0xace27a84e90566 0x12ce27a84e90021 0x12d631b83bf16bd 0x552102c4eb0409) (w 0xaba25fc0b10172 0x52a157c0c90612 0x159e0ae814b898a 0x294a2d0c48d1989)) (q (w 0x5cc43f45a389de 0x104620883968b4f 0x14ca247c511091d 0x174a299c4670d6e) (w 0xe7c0b045a98a86 0xe7e274849a82c3 0xaa22d7c6b90cb9 0x13bc29a42a981be)))) (q (q (q (w 0x123406c849a8ba7 0x363467786948baf 0x340c4c046078a86 0x8e44d54623870a) (w 0x188e31189830c8f 0x37c09887d90935 0x2e7c0b2885909de 0x194e11c82bf132e)) (q (w 0x4dc03c816f1015 0x342c1c546698472 0x19a464d8625091a 0x18bc1b38123004e) (w 0x37c4108af68cd3 0x9b433480c50dd6 0xd0c7058b9f11b6 0x28ac17389970472))) (q (q (w 0x188c28786531222 0x27a4655887d0472 0x396c68c89730a4a 0x38c069878f1456) (w 0x2e7c4cb46538472 0x265a339c98d0cd3 0x27a4320868b8c56 0x1a5611c85250d27)) (q (w 0x1a7e42c816510f9 0x1a5611c80df0d2a 0x269c1738ba1132d 0x19ca173c2390a4a) (w 0x19ce148826d025e 0x1a8e11c8e0b132d 0x4dc24d80311811 0x1b2627782a91a6e))))) (q (q (q (q (w 0xb9c46d88210ce5 0x1a5419f86a30d92 0x8e445d85250c46 0x194c364869e85cf) (w 0x8e445d82e71222 0x2514731813685cf 0x194e11c868a8c47 0xf9c05d827116fd)) (q (w 0x4c469b8137070e 0x34dc1c543e7975e 0x2e5a1f3c3e7091a 0xc4e1f383131bbe) (w 0x23dc37586530c86 0x1a4c11c88bb05ce 0x13e2173c5250472 0x421f3c3fb080a))) (q (q (w 0x38ca329cc890766 0x19ce260843f083e 0x134c26d8a150935 0x1a4e5a688e08d17) (w 0xaa40ae80570321 0xc145a087f1142a 0x1ec4332874f05e6 0x239c3ed87df138a)) (q (w 0x218a02bc8ed0b4a 0x27142ea469597fa 0x192434a87db00ae 0x23a44768d0311f2) (w 0x175630b86930912 0x117234ac3a30ed1 0x185c30a8a0f073a 0x1a7e5cf88ee88bb)))) (q (q (q (w 0xa2351c9f911dd 0x2aa373c8e91ba2 0x1e423d81370066 0x3984460826b0fe2) (w 0x634460403384ba 0xce01988f504da 0x2ef40c6cd0311f1 0x4dc03c87f108be)) (q (w 0x169407188e70066 0x1a7c17384d311da 0x1da635b8a4e8dd7 0x218c0c7816f0fe1) (w 0x34945a0418f8d6e 0x1d340b7836b0fe2 0x63c27d86850fc6 0x218c17386490686))) (q (q (w 0x63c3b488f8831f 0xce01986eb11ea 0x28a45ea862f0d25 0xcc5c988e10d76) (w 0x26c44ed8b1a8067 0x15e4477418f8c92 0x3744019c6a30066 0x1da63538af48dd7)) (q (w 0xcc17385d51ad9 0x302019c6eb0d3e 0x15d447745d58c5a 0xce351803311ea) (w 0x1904351c62b11dd 0x1dae50a81308dd7 0x237c6088771829a 0x2f644d747858066)))))) (q (q (q (q (q (w 0x1f243e289d916ee 0x2d040988b8901a6 0x18bc60887850d26 0x192427d803311be) (w 0x1e160c6869f11da 0x19246ac8b411a01 0x1e4c35186928f27 0x63427d869f11da)) (q (w 0x37c364418d8f0a 0x6360c688870d27 0x63447a8b5311dd 0x4443e2418d85ce) (w 0x231c47746a3822a 0x15a364c8870d46 0x143c0c784d313f6 0x304446f886316f6))) (q (q (w 0x23dc36488e90c92 0x23e435d88e10d5e 0x1bac35b88f50d4e 0x1a7c4768033031a) (w 0xc143b5405791de 0x30043ed89c51712 0x1b2447486490686 0x1aec47086af11ee)) (q (w 0x1adc47a86a711f2 0x23b4019818d0dd6 0xce43180570d3e 0x1f1202bc0cf0261) (w 0x188424683a100a2 0x13c3d881d6831b 0x16943e2877b00a2 0x120c310848d094e)))) (q (q (q (w 0xa464d845b11ee 0x15d42bc88f511ce 0x18ac07888ed13f2 0x1a8c47485031c16) (w 0x13e01988eb10c6 0x6341d08d9f11ad 0x13c6a485730a86 0x382c3158c110d46)) (q (w 0x1aa40c388e0809f 0x23e459089c90fe2 0x1dd4224843d07ce 0xeac2b083c70962) (w 0x23a424184d30016 0xcc475857911ce 0xd620c6c57511ea 0x61c3f841d78a02))) (q (q (w 0x37c422688e11642 0x23ac2b882cd0d36 0x14821acc62b0066 0x15c41ac82cd0ce6) (w 0xcc1fd83e70bbe 0xf7434d43598c56 0x18ac0198571059a 0x26ec58a84a6878f)) (q (w 0xf1c2e485ef0f56 0x75c47c83591c66 0xa447b85a5031a 0x187424186210916) (w 0x238c59d849d11d2 0x7c70580f111e2 0x116c2b988ed009e 0x15e4473857511ea))))) (q (q (q (q (w 0x134c01988eb13f2 0xd6671c8570831b 0x6360c68d39009d 0x1e544e28ce901b5) (w 0x129c26d8777107e 0x23c4471850103ae 0x218a00fc5a5003e 0x36e6f888e102e6)) (q (w 0xeac1e88d610eb9 0x177c06d82cd0ae2 0x1d843f8801f11f2 0xe9447b8e330b4a) (w 0x188424588e9071e 0x1284373861d0906 0x116c0c6849b145e 0x15e447688f511ce))) (q (q (w 0x13c4fc85730aea 0x23ac3158e0b1182 0x7e47780f10066 0x13e47389fb11dd) (w 0xa206dce0b11dd 0x13c1e680db0d3e 0x1414431404f91ee 0x20645c182de831b)) (q (w 0x18b466e88e1030a 0x13e47b804f11d2 0x1d6a0ebc00b01dd 0x13dc24c8d6d19ce) (w 0x23aa166c6b10912 0x13e47b804f0472 0x23b216fc57d1579 0x27144ec8b1b1afe)))) (q (q (q (w 0x19244af87890f0e 0xa5c16543c7809e 0xf7622d878a87a3 0x2c6a241c6b91741) (w 0x23a44e28489150e 0x2a3416185010e66 0x68c5048a27052e 0x16942a5854d071e)) (q (w 0x238c38e87a70b9e 0x13c671864911e2 0xc32290c8e711da 0x1f4458d8b8905ba) (w 0x1e6439d87150f5a 0x238c290879d0f2a 0x23b42d2864911e2 0x282216ec5cb009e))) (q (q (w 0xc36324867f152e 0xb743068ab910c5 0x271a16ec04f0b9a 0x192416e84d509fa) (w 0x116c02788ed0b4a 0x23d468b88f911ce 0xb764778b9f0906 0x2ef43e781eb0da9)) (q (w 0x23a227ec6490cc6 0x3c427d85010412 0x1cec4ec82c5135e 0xc343b3875d052e) (w 0x7ac13283d9144e 0x17342e588f111c6 0x116c27e84d509b2 0x15419841eb809e))))))) (q (q (q (q (q (q (w 0x2a2456e8adb1032 0x136c0f585f50f5e 0x169468b88f909fa 0xb740278b9f11da) (w 0x27e42bc88e708b6 0xeac477848311ea 0x13ec2808b4483d7 0x152c5758746852f)) (q (w 0x1a2c24c8819071e 0x14fc14b89c709a6 0x71c0f585710c42 0x15e447382dd08b6) (w 0x120c47a85a513f2 0x345c47c86490b92 0x23bc5cf88ed0c56 0x2e8447a41eb809e))) (q (q (w 0x23b402785a515ae 0x116c2f74297973e 0x190447386b911ea 0x18ac3ef87b113f6) (w 0x333214bc367052e 0x23bc0f58297031a 0x6360278d1711f2 0x7ae08b8b131031)) (q (w 0x20fa14bc38f1675 0x5b440c8e1902ce 0x218c0c688df03d6 0x386450a801e83d7) (w 0x5b440c401f907e 0x239c1e384db003e 0x218c32188ef0af2 0x23e40f588e90a02)))) (q (q (q (w 0x237c317804f1a2e 0xdfc47a401f831a 0x7e0c688df003e 0x7e00f80db1181) (w 0x17d2027ce21135d 0x3fc02740db84ca 0x9dc5d3418d8a02 0x380c47741eb96fa)) (q (w 0x285200fc01f11d6 0x13243134277829a 0x2d605880b5096e 0x130c0db80bb0c4d) (w 0x122405a849b093a 0x347205dc5430c6e 0xb2c16341b78c76 0xc364e489b885bb))) (q (q (w 0x1752198c33f0d05 0x144425443c7887a 0x1f469544b7880a 0x130e1fd8d9480fb) (w 0x63a264c6810d09 0xf146c844fd8a1e 0xa8c08c82d48a43 0xedc1f6453f8c76)) (q (w 0x38c5ca43ed80ee 0x15860718b9a8a97 0xcc470817311d5 0x28a2019c863003e) (w 0x5ac40c461d8d7e 0x218c00f88e10066 0xce26183a8803f 0xe22313cd6d0932))))) (q (q (q (q (w 0x175417782090162 0x289c181834e8163 0x1a1466682451c3a 0x91638e87450c92) (w 0x13420ebc01303ad 0x28ba01dc4990076 0xc0e2448d6d0162 0x13463ca89c518e9)) (q (w 0x344a004c0cb0011 0xf8e4e684b907c6 0x36c408680ad0555 0xcfc14887370e56) (w 0x18de2778a748557 0x22da31dc0410f49 0x11cc054400f801e 0x19fe0898bc28ce7))) (q (q (w 0x2f8a340c2fd1061 0x1a2e14d8af1128e 0x1a7e06a80e70c75 0x1f5c0fa8bdd17f5) (w 0x1ffc0b788708d47 0x1b5614585588d93 0x127424c84e903ad 0x1a9c51546e78916)) (q (w 0x34c07184028dd7 0x1c9e06c87268e8b 0x181a3b3c6b71a99 0x18cc04946078ae6) (w 0xb140e682c68127 0xdac4f78ab6839b 0x1c9a3b5c33f060a 0x13ac2a9472781ca)))) (q (q (q (w 0x1da628c87688aa7 0xc32222c3bf0889 0x10fc1e3430d8a3a 0xbfe2a182fe878f) (w 0x104a206c40d0ce9 0x3924345441381ca 0x19d61c08952887f 0x412080c3810201)) (q (w 0xe0435a410581d6 0x9162cc82448703 0x13221f8c08707e1 0x381c3d483f90a0e) (w 0x13261088bce87f3 0xe241c586790f75 0x192c25e86668b33 0x19e635b8e5c8c97))) (q (q (w 0x34bc345c9c310e9 0x25bc42846b593f2 0x1ac4477899714be 0x20ac2928921004a) (w 0x1dd60b28874804b 0x2c8c06f877b90a2 0x1ad44ed80248f0b 0x1ac40cc899712f2)) (q (w 0x20ac73b87851242 0x2c6a012c95b1ce6 0x9040f746b58c92 0x1e1618489e48483) (w 0x1e2e08881150f81 0xc4c321862b12b5 0x1e4e473889b01ca 0x1dce27084eb0ee5)))))) (q (q (q (q (q (w 0xdd2248c0d70921 0x1aa3d2c31f0d76 0x10441eb406b830a 0x16241e043d787b2) (w 0x10463538a2887b3 0xb6e15d82db0665 0xcce29b841f0a75 0xb9c419816b10f9)) (q (w 0x1e9e4f4864085cf 0x265c315852505ce 0x1ebe2778d8485cf 0x1eee24584e11ab9) (w 0x1e3a3e2c68f10f9 0x31c23c7c1150222 0x27ec5cf84130c4a 0x27b23ecc9970faf))) (q (q (w 0x26023efc48b09c2 0x2c8c31147f185ce 0x343c3ec462381ca 0x188e31180e5026e) (w 0x21223ecc1151885 0x37c09b481992a2 0x1c61de80709043 0x29e46f380510c75)) (q (w 0x36bc32143bd826a 0x20fe1d68c769077 0x1282431c5011c45 0x1adc5144869874a) (w 0x12240588c9a910f 0x292c0178a7a911f 0x1d5466b48958c42 0x14546dd489b8c56)))) (q (q (q (w 0x1054331489d877e 0x80a20ac4d90a52 0xde244fca271412 0xa0635c83750502) (w 0x9021bac64914fd 0x9060e4873b0e2a 0x7a450c5191709 0x116c03548a595c6)) (q (w 0x7dc71a81cb0046 0x1b0c3cc87b103de 0x1b740d381730556 0xa440978e430d9a) (w 0xcec4b6833f04da 0xb140568dc28047 0x30c43f1873b15be 0x1ac2f985cb1a0e))) (q (q (w 0x390c36e82f51312 0xcec19f8291025e 0x9b40f781cb03ee 0x27fc454406b834e) (w 0x1ac0008c7b021a 0x5cc15586c30f62 0x390c36681a71262 0xcfc1368291025e)) (q (w 0x6011833b12da 0x212c2d28de912e5 0x614000801f02fe 0x1f144f8402392ce) (w 0x1e544dd838080d7 0x188c39e8832821b 0x322a0f7c2e71302 0x1a0c21b8a270406))))) (q (q (q (q (w 0x148431d41f7935e 0xbd608a85208557 0x182214cc29907a1 0xcee24d84a10916) (w 0x256a1e8ca35003d 0x26522f9c9610906 0x17ce2f98cfb13f6 0xc8435885551851)) (q (w 0x34431d432199ba 0x28744bf45559a7a 0x1b360bc88568c13 0x25c436ec68f10f5) (w 0x3a406b863a8f8b 0x215c0b3887a914f 0x22c634788609153 0x2122397c72f0cc5))) (q (q (w 0x1ca46d248b782f2 0x326407b48bb8dbe 0x23265a6897e9183 0x26c2157c577055d) (w 0x12822bbc0f70e6a 0x12962698661094a 0x18ea330c4e11975 0x1cd66828c550fb2)) (q (w 0x2cea3ecc3b707d1 0x2a4c00f48d79ae2 0x46c08c863a91bf 0x238627784908233) (w 0x166a471c10f0c75 0xecc24f459b8852 0x127e5e0801e8767 0x552473c5111b05)))) (q (q (q (w 0x325400f45678ace 0x123408f8c2091d3 0x188c41948eb8c2e 0x1ae435485e691db) (w 0x150c2e285a88bcf 0x23be0df85c58ae6 0x23c61e283a10a41 0x27dc1d384291a89)) (q (w 0x23ce2b9854313fa 0x23d601086af12cd 0x32c0d6875f1849 0xc0a0d6c05f0726) (w 0x5ac43246278c4e 0x9bc609878c91ef 0x211c06284a491f3 0x12960d387951846))) (q (q (w 0x2c1c383804315b9 0x69c034870d0ebe 0x10247ec4a50087 0x35ca486cd850922) (w 0x243424d83b50916 0xc321dac0eb09de 0x14f2186c5df077e 0x2e642cc491588e6)) (q (w 0x122400781150222 0x326c06985989263 0x38c59d45998912 0x2e7c29085991b1e) (w 0x3c498848913f6 0x12747358c9a8b33 0x244c3c485909263 0x23ec26d8d171846)))))))) (q (q (q (q (q (q (w 0x37c0d38d691082 0xe2a2c8c5a5143e 0x4dc69b87f300f2 0x134c250838f0ec2) (w 0x244c2808649138e 0x24ce246845b1a2e 0x35a400f8b790fad 0x24c4312893311f6)) (q (w 0xa448885a50b22 0x241c00785991206 0x116c70588c3173e 0x27ec480890f120a) (w 0x27641228c748b23 0x1d740b68795138a 0x136426a87470ebe 0x7a122c649138e))) (q (q (w 0x3140758777108e 0xe3c1c984a1197a 0x135426c8841048a 0x115c4e384d309b6) (w 0x345c48985010c92 0xa448885a51622 0x116c483890b000a 0x91648088c300d2)) (q (w 0x13ec54489430ba9 0x116c35a89c70f9e 0x189a3a3c6490b4a 0x345c489874709a6) (w 0x230c483800f1622 0x91448184891202 0x27ec48285911036 0x9165cf8e0b121e)))) (q (q (q (w 0x91448886b11621 0x164440d862b0c82 0x10ec6ee4245920a 0x1aec47b88fa8877) (w 0x1646122862b0c82 0x164440d8a1f0625 0x1aec47d8d69003e 0x8e432086431222)) (q (w 0x241c48788c3048a 0x382c0078b9f0c56 0xc4e0728312848b 0x14c45de824f17dd) (w 0x34f401a825b09a6 0x169454e8af11126 0x20d45b48a2b0536 0x1b8440745918dd6))) (q (q (w 0x190c189859101d6 0x205c136800f0c56 0x3c31586430626 0x27ec3218313103a) (w 0x3c5cf862b16d2 0x210a2c8c2451c16 0x207445983090d26 0x210632086bb118a)) (q (w 0x230e0988c0f026d 0x3144a5803f0355 0x1d3c13187ef1186 0x1f543e88adf0f62) (w 0x340c46588dd18ba 0xc0446a881713f6 0x164400f88411ad2 0x382c122800f0c56))))) (q (q (q (q (w 0x21ca0d5c5a5017e 0x1a4c5cf884f02ca 0x20a45b4891f001e 0x6ae1228b9f0356) (w 0x1c2131cd691279 0x98c1a0407188ee 0x11de5a6891e84c7 0x1c22c8c2630c56)) (q (w 0x1c1c03489190af2 0x1fd45768041007e 0xbe4252870d0f1a 0x69c2d288b305e6) (w 0x13bc24889230b22 0x2e7c70581ab04c6 0x2312038c62b169a 0x18ac1318071169a))) (q (q (w 0x1c60d58e0b173e 0x13bc075825b1a79 0x7c131c29b148a 0x382c1228b9f00e2) (w 0x16461f2811e80e3 0x2da4421816310cd 0x1c1e12280710356 0x2fb45aa8b5d193d)) (q (w 0x9c41f288ea8e9f 0x1d3c02080ed153a 0x18ac2b786430dd6 0xd9c4fd81230cbe) (w 0x6ac7058b9f0e0e 0x2312383c24500e2 0x18ac32086bb127a 0x213c6b488429083)))) (q (q (q (w 0x5dc459891e9187 0x21045b488c30612 0x6ac7058245173e 0x1c6383801f00e2) (w 0x1c40d5c23905cd 0x4d402b819280e3 0x5945ee8857025a 0xd0c3fc874b06d6)) (q (w 0x26a408b800f0602 0x15c5b4892680af 0x123c65d88d91a06 0x18ac44e811710f6) (w 0x69c51e812680af 0x4b65fe887a824f 0x2da449385251cda 0x64e3ed848912e2))) (q (q (w 0x2da44938301024e 0x134c1be8192891f 0x2da44938301091e 0x4b609689708327) (w 0x4b20dbc52d036e 0x6dc24c838f00ae 0x23640c98b69124e 0x15e51585251cda)) (q (w 0x4b609384d306f9 0x236409687db00ad 0x15e5b489270602 0x15c5b48681124d) (w 0x262c00f8d0905ce 0x2a742c88c2080af 0x1d3c189863b01da 0x98c2b786eb0c86)))))) (q (q (q (q (q (w 0x3c315823916d2 0x2e7c038805713f6 0x2e9202bc2451c16 0xd5c5d2407186be) (w 0x64e4fd8028825b 0x18ea0dbc0570c11 0x386409b810f00f2 0x5c442b880901be)) (q (w 0x19fc4bf887b02ce 0xe0c49342639062 0x15c0db826286af 0x2e5c64d41b7848a) (w 0x22a431280df04c7 0x6dc4fd8a1d1062 0x6de5cf805712fe 0x35b4155c1190555))) (q (q (w 0x22321bec4f70df2 0xa8e08c82ab0546 0xdf2155c83f0649 0x61446243258912) (w 0x25646b4896286fb 0x134c6ad89c6891f 0xa8c22d86491ada 0x122460288cb11ba)) (q (w 0x16941be89fb115a 0x23121bec8d111b6 0xdf61be8d4f0cae 0x2e7c1be8599102d) (w 0xdf60db82451c16 0x35b416784c105c5 0x12e44e682a31606 0x12245148c050412)))) (q (q (q (w 0xb3e02b82450c56 0xa5a171c7271539 0x1e5c4078e4d01d2 0x20d435a87cf02ce) (w 0x69c6b4881d115a 0x35b426982e3003e 0xb8e414848907ca 0x20cc6a781731039)) (q (w 0x45c08d811905c6 0x6dc1228b9f059e 0x46e2cc881106fa 0x32b2171ccaf003d) (w 0x31fc08d43e587ca 0x1edc0968ae28983 0x23f443645918536 0x169445982f902da))) (q (q (w 0x353c39e84a30492 0x4642608591003e 0x91416789fb001e 0x319c0db837d0236) (w 0x319a08ccb9f0236 0x66c155411b973e 0x1e544e287650b2e 0x1c240e7870d0e26)) (q (w 0x1a407a80fd0d96 0x3d412488fc81eb 0x116c5cf865f05d2 0xbe40d385a5035a) (w 0x323a07ac1b71166 0x26f41c040fd8232 0x149c0cd80c70556 0x1e544e28c23108e))))) (q (w 0x1a422d81a70086 0x22cc17c85a5035a 0x164c4da85968087 0xba407a80fd0086) (w 0x116c0d38b9f0cbe 0x2bc39e4043836e 0x10c6478123054a 0x21c1190236))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,291302809870918788684329675019895993344024),(1,421967749017621098016838501415330152333316),(2,1491011),(3,40878608940755437874414784485063458950),(4,14499438108649850052614),(7,1966243),(8,119860593524869),(10,123709488013469),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1474612),(16,1139537711398584407),(17,37222724632103752053513144412597051433),(18,1035920831551176728),(19,12886237208),(20,1139536063473451095),(21,62871669684270893469147278),(25,76775202269755489650253956),(26,125355601207437),(29,5071152112789361013403091452731526),(32,80273342496881),(33,594281037902062419549241024537),(39,38388006882169101574660118),(43,131956899323958),(45,1720444882952609847),(48,819740900598489142),(49,15348199998626644303889),(50,4868342873544436110257308260958405),(53,9482761429168366813239),(56,1148544910854865071),(62,7785431311701242953865),(65,6752301057431852613767),(66,76171182117838041390915780),(73,140202833797270),(75,7221384636383246640998920344600598),(78,13825794191),(79,105563317608512),(83,62871669742819887648219278),(87,76473081297118850762317849),(88,999917325649092740),(89,100617461989529),(90,74357276821027540949966995),(93,69823915677937120580886660),(95,548888),(96,135254830145734),(97,968373436022988947),(102,11437373169107428777991),(109,13577312604387119833129),(121,1396149973036507155),(123,11437553313092724842521),(125,540419908405385789073630399235132445892629),(128,119998505593084561550729220),(129,864776900563443776),(130,68916889186249586876154013),(131,9445872504003666608328),(132,1144000075715584065),(133,16980517089),(134,69294386195261537154377452120183062532),(140,1080990918591127606),(141,127000304689177),(147,15385575404921151725609),(148,1657456611449118793),(150,1040437629077045423),(151,250083535267882063511752671273),(156,815231805896556657),(157,11363649245956488470569),(158,389329884951174371177438964367626783047694),(159,14094540948),(161,16980517065),(162,16980517095),(164,1008912431551160473),(165,121508518387858),(167,17047003262),(168,77078245444448234050519202),(169,120960708747417),(176,115462211051653),(198,38388006895679900456771609),(199,314474553079768622890031177759),(200,1026930679424852100),(201,1139537714619940951),(202,27112800355),(203,15369576611),(204,123708548587689),(206,9408663735840825090183),(212,8855419053362740609158),(213,1843324),(214,279807093602304729303834894341),(215,1008928926910300366),(217,1085493417432424617),(219,131956898398262),(220,99517413433477),(222,8560320698774204096645),(223,810742502202318980),(224,1026915284316102788),(225,1026919682362613892),(226,596741507091464576815783280772),(230,93702597953374572236685318),(233,10470162529),(235,810733705035423879),(237,1139543212245459092),(238,9076838540037728886919),(240,819750800968704134),(241,1035923583082487942),(242,70126183859670450447646854),(244,9076843046386605293731),(245,9445602261083559796881),(246,10404391531424638009371),(247,16912916604),(251,34894767858756870265132534910787480476180216758316),(252,96718677764131257546350633),(253,140752589652175),(255,8855450585157538005193),(257,14093884496544566591535),(258,140753663434957),(260,14899929238),(262,1139542662422372509),(263,1806001728584532012),(265,1144000075715321881),(267,11363649245956354228265),(268,657599221734318145),(270,1144000075715584025),(271,102266259734690),(273,15503024228),(275,11363685274753373192237),(276,1603336999258267693),(278,77380661344279578776363170),(279,126454307422305),(283,105559626350621),(284,2072801),(287,2089201),(288,15975128093302922223652),(289,116011228913830),(290,131956898971702),(293,8412539540465131749476),(294,85766269272089),(295,594274090083926928477748560008),(297,1107986125795221654),(299,215423631761244696245591810068),(301,14765301893),(305,1026936177184415892),(307,11806479219254303899693),(312,1049454175321366676),(313,8301904128514037399709),(315,86321931657268),(317,314474553079768606944965091369),(319,139653010145305),(320,1085473625820536994),(325,125908712800453),(329,8523265057398753345686),(330,4685864846376405737503),(331,14429618245),(332,262463237633895815541051154436),(336,70126147051756743531069572),(337,72544146400065824650354820),(339,517249969381994377072934743620515988398126),(340,123708212748441),(343,38388006895661207014055961),(344,1144019866924883993),(345,66799645494767073151221893),(352,83568722632727),(357,2150098843603716459575852614696964),(358,9335079440222996930717),(363,1107989974220185750),(365,41874576562818067890248757769539911828),(366,421967748591690496340042733040795356643332),(367,140203907653857),(368,314474553079800149735884849181),(369,8412152194057900466201),(370,8597128604234179584148),(371,16913277052),(374,132506520658103),(375,14899929223),(378,1040449725516685447),(382,131948912058393),(383,8855477612803689660582),(385,122060556394658),(390,1153061707843297487),(391,968389382028697748),(393,128105252667545),(394,1139543209829392546),(396,58035486812987758201766036),(397,936857034120347781),(400,139104328622261),(401,16510656713),(402,9335133492215624949917),(405,85768417058844),(407,77078356138405333248000157),(408,14093884496544365289527),(409,140752589668557),(412,68916446482412814499717262),(413,8117495244469245739072),(414,26296534923593984560586772),(416,125351036985369),(420,2576175538828136249009048058765332),(424,311992928795602618697247981598),(427,131954281152609),(428,633902378211985201343145492646),(429,1148524020670759074),(430,1148522920622260386),(433,129757943210147),(436,1008906376451637273),(441,1540282755446136851),(442,38388006895661207953637405),(447,16174817463),(448,59157582676319694354885823030704128004),(449,131948912320577),(450,2089213),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,4612194980714175078429),(459,1459221259950268420),(463,120410617389204),(464,609136625549358428175966994583),(468,1026932878649892996),(472,92365486620697),(473,1108009217821368521),(474,8523409182483037790321),(476,1040455223679312073),(478,8855342488317630554248),(480,132506722246871),(483,14430118095),(484,70126147137333933349601433),(485,1035945575865442438),(488,140748763897908),(489,16510673065),(490,123156576927769),(491,99143871148959455724503044),(492,132506252402889),(493,85772108308504),(494,34155733495852521245671432),(495,139646432682009),(497,74357535124984168784773257),(498,118209782390917),(499,1135030266232430748),(501,628949706932697370149161181225),(502,8449545648294411444359),(504,8560226109437932544153),(508,8276168942867422884366883184279618),(510,923326993851793540),(512,314474553079768606944965091376),(513,932334193106534532),(515,66797837569715067205320752),(516,986377388634980484),(517,15436284001),(518,68010121102126211715899504),(520,17114603735),(521,8412661163496614076548),(522,114860939934234693262360653),(523,139648446742553),(530,1153060608935690388),(534,609138438975003871658447847592),(537,15436316697),(538,15237582624165011775561),(540,16510427305),(541,314474553079809162983594713168),(543,9076662876011016405140),(545,139648178307137),(546,8560329705974398599375),(554,12101501009351378804804),(555,4685981949314176983048),(556,140753999110345),(558,9298271534214339633353),(560,100062068129817),(567,21103644608690191010825628886476464148),(571,1108010867759022144),(575,131406069620886),(577,16175128769),(583,623990695950756268240611483689),(584,14765236371),(591,9445818439364641046580),(594,126035128867287808038314025),(596,1035949974515990728),(597,7121267470701176307860),(598,1747451636101980164),(600,122608969900183),(601,121509860581509),(602,1040455223410835663),(603,1035951624051941576),(605,115462211281029),(607,846763051743076492),(609,139653010940109),(611,76775866352537745550262422),(612,1135012671898640540),(613,140752589643931),(614,9445746397716005118153),(616,15385147566807593812028),(625,1153060607929073883),(633,945889557857517472536567668761),(638,314474553079768621790184005663),(644,1540281106178498585),(655,6641530511650326749316),(656,1040449725516660871),(657,120960708944025),(665,1085491220154384591),(671,118209782268051),(672,17114734823),(674,1108003719927357575),(676,7268773853901534412840),(677,115458989695109),(679,756690505815097369),(680,65894242622850079749456006),(681,1153045214564819145),(682,594280134307223653600313000068),(688,120956547833989),(690,1144037459110371353),(691,6936813527567078408332),(693,1071984270166769830),(694,123709152592029),(695,125357748822163),(699,38388006882151508784439321),(704,70126184003803232857030790),(712,8523265057399357325445),(715,195720251220004),(716,1080990918591586358),(717,1135037413527888044),(718,26296424243129542303227924),(719,1387177408666705956),(720,13154820243),(721,1031448023216136340),(723,139646433239105),(724,127008962543780),(727,132506722164929),(728,13429734148748914294828),(729,38385793119740276307787798),(732,421971238626555051005072979392653101989910),(733,65894242622850078675615876),(735,9335097462319832735945),(736,279803768023152502811975254024),(737,139103724904649),(738,9298240004069145280676),(739,104465887043734),(743,1648379043718479918),(744,1648386740299874350),(745,123709957996701),(746,14899929286),(747,14765432979),(748,1540353673946251286),(749,1008892084880941081),(752,9664208921),(753,10469777473),(754,1080995317645164718),(755,1157556509699743918),(760,123155772080193),(761,12952928328),(764,21104029996757999467943174895263260718),(769,92369178075176),(771,130857387729022),(772,131956428636185),(775,815235105437220888),(776,2097383),(782,9372081028506979066048),(785,138550613057660),(787,628942456993823468663208476834),(792,77380587534779238487335080),(795,1153045213155139729),(796,105563586043968),(797,131951194325124),(803,139653077254268),(805,1711436584253612092),(808,12886081561),(809,8043748802220925706402),(811,92365486825512),(813,9408969986663605567636),(814,17181769943),(816,8855450586806604103792),(820,16913309820),(822,89464237222577361268318233),(823,8855301950424768430248),(825,8301958167859664371848),(826,119998505593084561550655492),(828,132506252443793),(829,1153060607593316540),(831,1040432131183157383),(837,14094348370055770415159),(839,69824827285535),(841,123705931047065),(842,125909182554260),(843,9445881514501254799550),(844,963869838073323654),(847,1080963426908545158),(848,123155503390744),(849,732933046185684404675587416102),(857,7785255666367436234886),(858,14020097521898996146268),(864,1751936540138848260),(865,3481897),(866,124824616366432827151122451),(867,1787965337157812228),(868,123154966773825),(869,1823994134176776196),(870,1080949679992872985),(871,1139532214645030940),(872,129661980135623791594889289),(873,38388006895683748747452445),(874,8707908163813708087502),(875,1031445274437165220),(876,34156139261156903927382064),(877,124827199257434748654903320),(878,1080933737074188343),(879,11363757328498919055401),(880,83567246024728),(881,1769972931565568044),(882,1072075721353374567144484126761),(883,986396082614501511),(884,17181843657),(885,17114603703),(889,3514649),(891,3318043),(892,16979828883),(893,3514655),(895,689132111680225296),(896,1044949476249731207),(897,38387896273748508990152742),(903,3023145),(904,1148544913002610895),(906,3547433),(907,14352044320389790793794),(908,14499618272979467206722),(909,1783483730447679532),(910,14942340130748496445506),(911,1819512527466643500),(912,1842030525603495980),(913,1143996227424518168),(916,3121461),(919,309521886043794948979329105940),(920,1085487370991116421),(922,1080982121559269529),(925,3547447),(926,138546787393561),(927,125908847091913),(928,11474446838077608960055),(930,932334193576419462),(931,35725578562258443548862040680532615193),(934,3547457),(935,5152356030023180211357567298011271),(937,3252549),(938,1974503),(939,3431418694817707868166),(940,1540282755445891091),(941,1153060608667033757),(944,4169450589554852831249),(945,3481929),(947,132506655170785),(948,1148544913673707727),(949,38388006873149807222194205),(950,14610298737421724516418),(951,756685010740740136),(952,86321931665460),(953,1013431426019295304),(954,15435571229),(956,3449175),(957,15436316737),(958,3514711),(959,10469515289),(962,11363757328498918924313),(965,8265109703064537825376),(966,10920981420936351916049),(967,9298127371192272715900),(968,1143994578694602878),(969,109961431023668),(970,3416421),(971,3449189),(972,3481957),(973,1085473625350619293),(978,1013416031782609053),(979,135248252502080),(983,123708548292741),(984,3481969),(985,963850593599782998),(986,963853893275656326),(987,103366375415941),(988,15237573608719084118071),(989,125909182669001),(990,126453636186244),(991,684627416702812184),(992,1008886589873487968),(993,2924825),(994,1080981566836834359),(995,657604719426961424),(997,314470926191660835908545536073),(998,68916667739741308687400985),(1003,1040431031000440964),(1004,8560226112736668975239),(1007,123709756448921),(1013,140204243296487),(1014,13134568224770857803817),(1016,16912449632),(1019,756690505815302184),(1027,1013431976714641553),(1033,126454306971713),(1036,8523364121745671389212),(1039,1126026915805282482),(1040,10537345160),(1047,72846230258488446756913284),(1052,110513066672275),(1053,15570862228),(1055,12101501009351378804744),(1058,140752589529289),(1059,15385071001762416369684),(1066,11806425149670295044137),(1070,1035946125218201747),(1073,38388006895679900658098201),(1076,120960037585029),(1077,80273342496798),(1084,1711436585125765173),(1088,8117382633035467374724),(1089,17114775745),(1090,13221699717),(1091,16175079639),(1092,10939998260),(1093,1085493419378811016),(1095,8412715214939754872964),(1096,517249969098023311461261407400700556984364),(1097,8412530547011919970441),(1098,574473397017020715468198314121),(1099,7268841412844082880644),(1100,1108003719121903763),(1101,1144052859321188544),(1103,4259615216634763967248433322393708887756169260),(1104,1153061708514468047),(1106,869298643609600052),(1107,131951932645510),(1108,131951865233505),(1110,17114521793),(1111,9408924968812025708689),(1112,756674562225528872),(1113,4612194980714644938793),(1114,139104731668649),(1115,900805693891215385),(1116,140750373781558),(1117,37783433282871452972195881),(1118,15033958425),(1120,38388006895662307666550809),(1121,564558692109422070631152033820),(1123,8523395679379461947524),(1124,1108017462681403488),(1131,968377286125584518),(1135,100616656429108),(1136,15100780691),(1137,8855261398235167637636),(1138,1022608598670229528097451335705),(1139,77380144799410672321093833),(1140,106115154288692),(1142,138550612819992),(1143,623994323872435721635712270468),(1144,4990047236500344320194109387374727),(1145,1135039062996721797),(1146,77682819003190395255586912),(1147,100059920646169),(1148,34156139261143708042731537),(1151,1724912745834758166),(1158,990902429477290097),(1162,1153045214430601361),(1163,4686035992508094652447),(1170,125908846616709),(1175,1148541615004549255),(1178,123151744999449),(1180,8301958157414907936913),(1182,92363339137049),(1186,109963310866579),(1190,34714098371530974360876913147404806476809793323014),(1225,13577312604386918735920),(1238,846776247090651269),(1239,1720444885033271358),(1240,14093884498192558907423),(1243,127555496870041),(1245,3383639),(1247,1481735960290443286),(1248,3383607),(1249,14093884498192760234015),(1250,3416445),(1251,37783433354953239219109968),(1253,11437373174605322559519),(1254,1108003719927685270),(1255,8117549263472565567628),(1256,16846127252),(1258,11437373172956055117855),(1259,135252212474006),(1260,3383679),(1261,3137917),(1262,38388006873161902521286687),(1264,37783433377477284535599152),(1265,37783433377478385121067088),(1267,140204713017564),(1268,141295566454848),(1270,120960373399705),(1271,3121473),(1272,141295700901952),(1273,277332120402534598015944507438),(1274,1148557009375428796),(1276,1900775),(1277,1892553),(1278,1044961022799741061),(1280,17181515945),(1281,8707894651363880632489),(1283,139104395722816),(1284,2576128490155799620174094440783916),(1286,631407152995754114171500994708),(1287,123709152665801),(1288,28412966863738020437499911),(1290,84122639171612),(1291,135802303979668),(1292,112713432014996),(1293,1153054010859290825),(1294,131948912320537),(1296,1900727),(1297,13490380969),(1298,1143998427991883828),(1299,262470492037476332793191841836),(1300,2097367),(1301,2097335),(1302,103366241001619),(1303,14765711508),(1306,140749636436121),(1310,3416373),(1313,140753999012041),(1317,70126147096801536703266948),(1323,689133764974657566),(1325,3121509),(1326,1391681012522254396),(1327,14020097521897922011165),(1329,110511187476625),(1330,1387141674270367764),(1331,117654254436417),(1332,135254830145686),(1333,3121463),(1334,9664471105),(1335,67706598221985866740383840),(1337,2531625),(1339,84122706968597),(1340,110511455936645),(1342,1400688211777126460),(1345,684582881716527128),(1346,83569393803288),(1352,115458024155421372550930456),(1354,76171182117838041390874820),(1358,100617461989524),(1360,139102650998985),(1361,1396149973036736550),(1362,7674768858908179153032),(1363,15032918041),(1366,2810167),(1368,11437553318590417379366),(1369,74355948493290008633311256),(1371,1711437685778513980),(1374,17114661089),(1376,17181769959),(1377,1148555905367113890),(1378,21103786620225480697445307646606786604),(1379,28412966809694825110355993),(1380,105559626350617),(1381,3121433),(1384,140752589553869),(1385,103366375415972),(1386,68916889154720540321357972),(1388,77681896382211000220778536),(1390,99136086609449551411879961),(1391,3547445),(1392,940942028867029695485570678852),(1393,869298644079460514),(1394,851279847053607069),(1398,990895282651799685),(1400,99517749108884),(1401,900799097895395409),(1404,105563586043929),(1408,14093623317),(1409,15503777959),(1411,10920927384338228887560),(1415,9371909852130196578344),(1419,7674534665130284777605),(1420,589329584920738304981307015302),(1421,14020088513050473963612),(1422,14020088513050473570349),(1423,6494042135699504857224),(1425,110512261243028),(1426,7084252354570109820981),(1429,37783433354953239219011613),(1430,38387896287284599256899625),(1432,139646432976921),(1434,1144038015242321948),(1435,123151745294361),(1436,1008859097451716663),(1437,14430011540),(1441,10920801280799883444249),(1444,9445602264933125603473),(1445,139102315061401),(1446,16510623937),(1447,135256105353441),(1448,135256105345249),(1449,16175128801),(1452,117657945956485),(1453,15101255873),(1458,135254360244374),(1459,84628017435285879810891796),(1460,15101075639),(1464,16510673097),(1466,16980386007),(1467,11208433799),(1469,14093884498192089145375),(1471,99517749035161),(1473,139102650605721),(1475,609136019573621941037767655577),(1476,14020088513050473963580),(1479,309521886043794948980335935524),(1481,10268885125),(1483,115458989785221),(1486,16510673125),(1487,1892581),(1488,17181843687),(1489,103366241173657),(1494,9076843046387410083975),(1495,115461875736729),(1496,124807187701924),(1499,12101573059248096878609),(1500,118210654806169),(1502,38388006967749041380261936),(1505,1040432131183132807),(1506,1153054008711487661),(1507,9372026932528314458153),(1508,7895855044022208176169),(1509,1080963973643952151),(1510,1085491218744877213),(1512,1031424932129742981),(1513,77078356079855239423131810),(1514,117659959222405),(1515,125907571515539),(1516,100616455241791),(1517,135804451463325),(1518,1080943079768596521),(1519,9408663735841026490518),(1520,8117414159882394960005),(1522,8855121781692070961176),(1523,9371914347487110922366),(1524,792725353370058887),(1525,8855337954475728314409),(1526,104465887043719),(1531,74357424264358147099312296),(1532,1080969466973855761),(1534,14093884498192089227295),(1535,1135033560404074557),(1536,14093884498192089202719),(1537,17181769911),(1538,1900759),(1539,16175079625),(1541,1026935627428962436),(1546,34156139337704901708029969),(1548,1391679912071176228),(1549,609121814252488070783233523847),(1550,12617949337),(1551,103366241173637),(1552,9372053975570247237780),(1553,15385147566807594008612),(1554,12101573072442572177416),(1558,869296994543485073),(1559,10201342017),(1562,99516071157893),(1565,105561639608375),(1567,120960373399709),(1568,139102315258013),(1570,7674777890300112208007),(1571,1148536116574019785),(1572,8892375592454497796232),(1573,120960373399685),(1574,981897982156210240),(1576,1144034165945630846),(1577,10469777433),(1578,118209647943827),(1580,85768416755737),(1581,208924121587772),(1582,14020097521898996146236),(1583,14765670421),(1584,68916889231292180689494173),(1585,208915598762076),(1587,125351037247513),(1588,127008694264015),(1589,13134568224769045602309),(1591,1459210814321369092),(1593,12101424440460527869977),(1594,114861087508179586625601596),(1596,140752589668509),(1598,10920927381589449711621),(1599,12885696537),(1601,140204243222753),(1603,64684246653357607770718342),(1607,117654254436377),(1608,968389382095954055),(1610,106115154485405),(1613,1026936177184374916),(1615,8412562074958963245224),(1616,139652338819167),(1617,17114775793),(1618,8412697195593711812805),(1620,8412697197792869286036),(1621,110513200767111),(1623,8412530502476195242009),(1624,16174997697),(1625,116011094679700),(1628,869294244891959444),(1632,609136625549358428175966994566),(1633,15436906723),(1635,125907571474579),(1636,1144052860663341242),(1637,981897982155882520),(1640,2089192),(1641,17114734824),(1642,815249400767201437),(1643,9372081031806587764928),(1645,16980517033),(1646,16980558017),(1647,127558114255005),(1650,11437553318590417354774),(1651,1067478469435760772),(1654,936845489248256133),(1659,68009825913684786888851607),(1662,10268770437),(1663,16980558049),(1665,2089185),(1667,279807395833728110513388732462),(1669,9076622340863711936647),(1670,9445872513900143747292),(1671,99516071092357),(1672,118209782161556),(1675,2089153),(1679,11363865418738468012068),(1681,940942028867029695485570416676),(1682,86321931624581),(1686,74357424376962982666748038),(1688,118207768756359),(1689,1049447026616762533),(1690,84122774175879),(1691,10268868743),(1694,8412530547011919970436),(1695,38388006967745193089564720),(1696,1139537163991588892),(1697,140753999110373),(1700,15973802213),(1701,140753999028453),(1702,17181761765),(1703,16980304065),(1704,3969679664935280474793129573946818688950059052),(1705,14765711556),(1706,17181761737),(1707,1080990362929848399),(1708,14093884498192558989367),(1710,125908847050953),(1711,125351037247553),(1713,118209782161543),(1715,1144037465621504206),(1716,4612194980714980483113),(1718,14765670533),(1719,99516071059507),(1720,887312492832915590),(1721,1013429776953188487),(1722,1607818055877279780),(1726,9408852908469007302810),(1728,122608030015634),(1729,9445818456959444811977),(1730,120959769223301),(1732,8412679160296561352741),(1733,9445881516150522241214),(1734,2023550),(1741,15237433991081979469849),(1743,125908175888532),(1744,1139548160517439645),(1745,1544801748974714930),(1747,120956547924101),(1748,9445602257236074447005),(1749,1153045214564835473),(1750,2924853),(1752,11437553318590417379350),(1753,17114734793),(1755,93696436884977388666396697),(1756,815249400700018821),(1758,16980123831),(1761,11363649242107862130708),(1762,11363649243207575085076),(1765,262472305979671133941301526556),(1767,911234490275623093606938165289),(1769,11437373172956055117849),(1771,8892344050210917433480),(1772,4990062091780815668180820811907206),(1774,14093884498193632993367),(1775,116010624778388),(1776,10920927384338698674184),(1777,9076870068535266394247),(1778,125908511432852),(1780,16980025501),(1781,15369691337),(1785,76170591758966841065111705),(1787,30527590802285351592599560),(1788,1148518522441482390),(1790,13577366650333441073200),(1793,15503990977),(1794,118209782161544),(1796,8412539555860442194052),(1797,1892521),(1800,38085258972469627871150124),(1801,10920801280799883427865),(1804,10537345174),(1805,85772108308545),(1809,38388006882169101775986713),(1810,9408695262138332397718),(1812,14610330271413866733609),(1814,135252682399907),(1816,106115489062961),(1818,13577312604387119996969),(1819,126458468614348),(1822,10268868631),(1826,6198808639032118452264),(1827,702640711069302809),(1830,13134644792563807584292),(1832,6678405983748827086872),(1833,869299743725289634),(1834,119860593524766),(1839,16175136993),(1840,16175079593),(1843,1873531533537984534),(1844,1013431426018943123),(1845,963878634367688837),(1848,1112516666678870180),(1850,7379521872338403491912),(1854,16980435169),(1857,1391626030229389320),(1858,15975452360722967076886),(1859,124809201172684),(1860,11437661439067005837365),(1861,8855198339041673674776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c02080b90525 0x3d60ae815915da 0x1f3c63787971c99 0x3d42698b1b138e) (w 0x32c06386c7007e 0x3d63a985a5018a 0x1f6c0b6834f135d 0x2cb41078743108e)) (q (w 0xbe428085a50c92 0x1c6c07a88b3060e 0x25942808649165a 0x1fec42481eb0d52) (w 0xbcc18382f90612 0x258c2d288b3182a 0x25744968955015e 0x46c0d380431232))) (q (q (w 0x9140078123030a 0x10e1528119036e 0x15845798beb080d 0x386473a813700f2) (w 0x10404e8b16815f 0x107c21587fb0cfe 0x122c12183e709f2 0x12840be8625091a)) (q (w 0x2e3c19a838f093a 0x212418484db0da6 0x19242d281a7015e 0x33744b18d1712ca) (w 0x77c5ec40af8c56 0x39d442480410da6 0x2bc07180df01a6 0x345c4b189650a02)))) (q (q (q (w 0x2554411862b19ba 0x2464014848e815f 0x2be4ac8955015e 0xa407aca671235) (w 0x246c6b4897281fb 0x5660b9887c8237 0x1e43fa419b9ad2 0x1044338171026e)) (q (w 0x98c312848d0cfe 0x207411b884301be 0x382c08c80fd0336 0x91402181b7173e) (w 0x43c03c804081fb 0x66e09881371a6e 0x61c40041cf81be 0x247c0bf884f039e))) (q (q (w 0x91402180fd1052 0x17d207ec1b7173e 0x212c3d681cf1792 0x16944598309094a) (w 0x77e4128cdd12e6 0x172c40681cf10b5 0x136426a8261144e 0x14a409485f50bde)) (q (w 0x12943c487ad02e2 0xc1c2d2845b1a2e 0x83e459830905f2 0x135438e85cb0f95) (w 0x2cb44e3871f09b2 0x18fa121c45b0c92 0x90c41a86a9045a 0xc1c17c820f105a))))) (q (q (q (q (w 0x140c05f85a51166 0x18ac22d800f03be 0x8b60b38858841f 0x20cc0b8880b039e) (w 0x3284121420f841e 0x345c18382f910fe 0x21f443b85a51166 0x77c014820f017e)) (q (w 0x2be057845b0c56 0x1e6417987d118b9 0xe3c01b8e4d02ba 0x77e2d282e0817f) (w 0x15c08c8043015d 0x6dc5cf8e0b048a 0x5c443940af81fa 0x92c036804081fb))) (q (q (w 0x20040cd80e301a6 0x10c057882901fa 0x27ec0db8245173e 0x2be0c988cc8087) (w 0x37c24885490941 0x271c26984db107a 0x345c58788dd0c92 0x73c0c387ee81fb)) (q (w 0x3f4462817f107a 0x232c301845b0b4a 0x2bc46d824513f6 0x10c46881b70232) (w 0x226a021ce0b173e 0x3c33f85550b22 0x28c0e940af8536 0x8ac5e180450096)))) (q (q (q (w 0x327c5698041006a 0x325469e8ae301b2 0xd614d8591025a 0x3ac06c874f0081) (w 0x10fa07ec29b1a7a 0x3400580ed023e 0xa4057803501fa 0x2be4fd800f0c56)) (q (w 0x3c057803501e9 0x386c0814035803e 0x6bc2b1869a815f 0x196c12d82d107ce) (w 0x3947048a210632 0x18ac66a80af0166 0x2f4c68b829b00e2 0x10c00f8035001e))) (q (q (w 0x9147058b9f0232 0x348a01ac1b700ae 0x10e2d28795138a 0x17241e785d90d35) (w 0x1eb40f88dfd1c6a 0x71c021870d0eee 0x2b0c54e82d1033e 0x36e407082f306ba)) (q (w 0x29bc2aa80f10f6e 0x1694007862b0cfe 0xa6c038867d12ee 0x2132057c8cf04da) (w 0x1c34021830519aa 0x386136829b1c26 0x67c5698ae50bb5 0x3c057882701c2)))))) (q (q (q (q (q (w 0x233c14d807112ee 0x2be4fd895680e3 0x259c68b891d00e2 0x3861b3889a80e3) (w 0x10207ec0710cbe 0xe4c1c040d981b2 0x1f743ca87791c9a 0x21c4600850f0fb6)) (q (w 0x2fb45e1833501e2 0x16444bd897701b2 0x2b8c569819f0956 0x2bc007829b025a) (w 0x1c44c180fd123a 0x64c4c0407192ce 0xa8a038c96700e2 0x1c42448c0507ca))) (q (q (w 0x2784269856080e3 0x4dc137845f0116 0x73c06f8d370ffe 0x19244ab88cf109a) (w 0x2be51586a91306 0xcd416980f10701 0x1894438850f1802 0x183415680c5093a)) (q (w 0x39342a6838f0726 0x1f543e78adf0f2e 0x10c62e87770fb6 0x1aa44c180af0612) (w 0x1fc46b485a5123a 0x166451589670052 0x233c0d3897b0c56 0x255c4bb8071003e)))) (q (q (q (w 0x382c12281b713f6 0x10e01a8057173e 0x35b4074814b02a9 0x259c244853f0546) (w 0xd4c438808f1802 0x71c1b883351ca6 0x1e340f9825d0ffe 0x260c38687db1c26)) (q (w 0x18ac3218d17094a 0x255c03481a7001e 0x35a448e85a513f6 0x22cc184884d05e6) (w 0x7c4678043104e 0x6dc705824500e2 0x15c5cf803512ee 0xc942ed89e8815f))) (q (q (w 0x260401089671452 0x1c40218827015e 0xd45cf81b7048a 0x863aa8e0b00ae) (w 0x35b201acae502b9 0x2e7c4c740438966 0x1c670588dc80af 0x260a057c1851069)) (q (w 0x126a06cc92b0b4e 0x4660a780fd9bbe 0x46407582130e45 0x191a08cc92b054a) (w 0x1444145898f1ad2 0x24ac45f8303096a 0x7c06c8b531352 0xfaa08fc4950232))))) (q (q (q (q (w 0x4b60f3898f0052 0x47c4ba814b973e 0x2d4c4d4892b13f6 0x47e08c801f01b2) (w 0x18ac08f83d311b9 0x382c0a588dc823f 0x7c08f8a2f12ea 0x3645a989a90232)) (q (w 0x373a06cc9fb1256 0x90422a87210f52 0xbe43ce875f0f5a 0x22cc72684a5060e) (w 0xa4422d81a70b4a 0x844d580570233 0x33744fd89651346 0x15e70189830c56))) (q (q (w 0x5e442d80eb15a9 0x1c8c07e411f83ce 0x15c00f8b9f023e 0x26a47018983029e) (w 0x120c03880d9071e 0x36b4726405781b2 0x179a038c1a71b86 0x181c2e284450422)) (q (w 0x12240a785430ae6 0x1aec01986b10906 0x12241818d6d0c22 0x22fc06c805712ea) (w 0x13dc084405793f6 0x24ac02b85250d7e 0x138425a8ca881b3 0x3f406c898281fb)))) (q (q (q (w 0x15c4fd8493092e 0x1e544e28ae081b3 0x5dc41a41098b4a 0x7c277831310b6) (w 0x25d4014812d0d7e 0x382c32188dd01b2 0x15c45f862b1256 0x3664fd87551352)) (q (w 0xacc1f3847d0155 0x1eb42fa825d178e 0x260c08485a508b6 0x1ac435d89f111ba) (w 0xdc06c83671c16 0x25944c78c9b0062 0x124c269838f13f6 0x26a402b8423092e))) (q (q (w 0x18ac3208b9f0eaa 0x3660758cb880af 0x14843c8411f803e 0x122406980e317ce) (w 0x354c296827e81c7 0x2cec07188350c22 0x27ec45f888f00ae 0x52e02b814f0b52)) (q (w 0x20d40a580e90439 0x38e02b8b3b01c6 0x12d427084eb18a1 0x12246a980e31306) (w 0x4b446e40e380ae 0x216c0bb87231c16 0x25d44fd849d0ada 0x26a435d892b01c6))))))) (q (q (q (q (q (q (w 0x15c2d4861116a6 0x4b400f414b829e 0x27ec70588dd16fe 0x25d40a780570b52) (w 0x184435d892b01c6 0x52c3128b531352 0x184435d892b0886 0x4b40578982825b)) (q (w 0x31c16e40af8246 0xc1c17c82570e66 0x22cc0d381ad094a 0x216c06c801f0522) (w 0x26a446e85a502f2 0x24ac4f886b91c16 0xafc00280ff015e 0x15c2d4898f1346))) (q (q (w 0x260c0108611029e 0x25940718975025a 0x1acc09b40af93f6 0x37c5e3849d1a6e) (w 0xc243d6885b0bea 0x237445f88b3094a 0x3664d589a90b4a 0x7c5128ddf175d)) (q (w 0x1ae44d4845b01b2 0x38441a814f1256 0x260c70589750052 0x263c30880e3025a) (w 0x259402b814f0b52 0x1eaa02bc0af13f6 0x326a057c7ad021a 0x12cc43440d98086)))) (q (q (q (w 0x2c7444840e18022 0x43619f834881c7 0x142c2d582f903ed 0x26c433188bb0cce) (w 0xafc0028649069a 0x4b63f187d50522 0x37820a5c3091bed 0x3c402a82c51c62)) (q (w 0x1c3406f8e19026e 0xc24252884d0e66 0x233c14888b305e6 0x2cec5ea41558b4a) (w 0x39468788850266 0x25dc0aa801f0fae 0x15cc4648e03104e 0xafc31586430aea))) (q (q (w 0x1fc20aace0b0042 0x556315815519ba 0x14f42298a830db1 0x84075880f060a) (w 0x35a400f85a504da 0x205c5a988311052 0x107466541ad9c16 0x128424581fb0a7a)) (q (w 0x36aa0d6c1ad0936 0x5ec02b87e50a32 0x13ac4078ccb0ed6 0x6b426984e109de) (w 0x382c40b826d0042 0x4120d6cb531062 0xbcc182880f09de 0x6b435380570802))))) (q (q (q (q (w 0x35a400f826d0042 0x205c5a988311052 0xc1420041059c16 0xed455e880f00ae) (w 0x35a400f81050af2 0x20c413680211052 0x2e7c705881716a6 0x41640e82391066)) (q (w 0x1416282990591 0x41441341ad857e 0x2fc0c8410582aa 0x230c15480df02ba) (w 0x69c45982f30612 0x30ec02b40bf8a8e 0x52c42141918042 0x1fc451a82a9003e))) (q (q (w 0x1fd44f3826f00ce 0x107423984211232 0x247c353852b08d6 0x31341998ad1118a) (w 0x249c3538d4d0042 0x177c34b40678a82 0x6be35386108297 0x35a43f885c30051)) (q (w 0x21cc430887b10de 0xa44b341b78a2e 0x6bc59c891c83a7 0x6460aa80210322) (w 0x1ffc0f8cc350fad 0x35a400f887102de 0xe143f88b9f12ee 0x2474467854112fe)))) (q (q (q (w 0x7ce7058155020a 0x382c082830107a1 0x5542f486bf123a 0x25da0fbc65f03e6) (w 0x1afc0fb84011a96 0x233c31585e904da 0x247432f80211c16 0x7de0f9805702aa)) (q (w 0x16c2107c2910dc9 0x1e7c103825f025e 0x106c21b871d13e6 0x19946ac8683097a) (w 0x7dc3aa897e825f 0x3c402a8a7683ef 0xa446d88de11b86 0x1b40bd87fe840f))) (q (q (w 0x2e4c06e8139109a 0xb1206ec1350262 0x374078878b1ade 0x9b4103801f18aa) (w 0x15cc4bb81d301bb 0x1c5456f89f90af2 0x233c01087e30e76 0x15e42b9802883a7)) (q (w 0x341c4c9420793f2 0x17342e58229144e 0x1a1434386050c9e 0x84e15f800500b6) (w 0x2132120cb93118d 0x5bc0b287ff1a4a 0x13ec120878b10e2 0x15cc4ab89770426)))))) (q (q (q (q (q (w 0x1e543d889f90af2 0x844bd87330e6e 0x9b4103896703a6 0x15c467814512fe) (w 0xa3c60f4213923a 0x1e2c6d882c5003e 0x8a46a8424181e2 0x1c5456f80dc8453)) (q (w 0x172c68382290f3a 0x1a1c302864f0b9a 0x82427d805b0d0a 0x15e42b9895712ee) (w 0x9044bd82bf000a 0x84c321802105e6 0x18ac0e9820712ce 0x24740a2897f00ae))) (q (q (w 0x19c4172405b919e 0x28a4291848901ca 0x27ec321802912ce 0x2e7c4bb813b003e) (w 0x16c1b5874b147a 0x25fc13680210c56 0x1fc4467891d028a 0x9c70581f303ee)) (q (w 0x16e0c8810502aa 0x145c0db89cb12e1 0x4ec39289c10a6e 0x8435385411316) (w 0x2adc62d812e81bb 0x192410787d50fc6 0xc0414882bf000a 0x177c21e8358825f)))) (q (q (q (w 0x6de29d83330cc2 0x6dc28b8bcb12e1 0x270455182c5038e 0x3744c5813b0e4a) (w 0xc0414882bf0c56 0x4bc02b85410d4e 0x6447058e7d0fe2 0x1a9c6a6805b0042)) (q (w 0x1fc4010812f00ae 0x3760c8805b1cfa 0x18ac06e8b5111b1 0x190a06ece0b00b6) (w 0x6de00f813b8626 0x9c082862b01ba 0x18ac09d40dd82aa 0x4ee0828155004e))) (q (q (w 0x1f5439d8e890261 0xd2406286491712 0x72c4a641d38602 0x35641988ab10b96) (w 0x1f8c05689c1147a 0x16cc3a4874b0faa 0x234413681f9041e 0xc041a481d3130e)) (q (w 0x2e7c09d801f0522 0x8406e82bf000a 0x16c73e87f10c92 0x37670581050322) (w 0x15a056c0ad0595 0x16c06e813b835e 0x6be63c884281bb 0x6bc28c851300cd))))) (q (q (q (q (w 0x275443340678d4e 0xb1407880931236 0xc2410b87251382 0x84148819100ce) (w 0x374462810500b6 0x1f6a049ce0b02aa 0x6be45985a5094a 0x2fc29a84630675)) (q (w 0x26bc27d84ef01be 0x22cc1848843035e 0x23140c8809300ae 0x41402d8e0b01ba) (w 0x2d44493409382aa 0x16c06e862b0126 0x1724381409382aa 0x84417f842d038e))) (q (q (w 0x2af402b88f311de 0x247c2a185730ece 0x8415f862b0126 0x374152865f0322) (w 0x24e0aa805b1c16 0x69c2a683091ae9 0x249c48f85a500ce 0x15c35385411a9a)) (q (w 0xa4404986050c92 0x2314082805b0042 0x6dc705815501ba 0x55408280270c56) (w 0x19c67f892880cf 0x18ac0aa805b01ba 0xe1a033c23700b7 0x354c6b680d305ea)))) (q (q (q (w 0x246a049c489145e 0x382c01380930326 0x235c00f40bf9252 0x2fc03386ce81bb) (w 0x1a3c43340bf9252 0x24a40108b831236 0x2fe05f8d4d13e2 0x19e05f80671085)) (q (w 0x149432f867d19ad 0x2fe02d80670c56 0xafc2a38e6b0751 0x2e7448f41058042) (w 0x4164fd862b020a 0x247c08c87d7003d 0x8408283a3074a 0x19c4918e0b118a))) (q (q (w 0x246c05f805b124e 0x4161c789fb1232 0x13d4708842f1899 0x127425082610916) (w 0x1eb406f85f50bde 0xc2417c84a51086 0x231449188b3060e 0x2c64341198b4a)) (q (w 0x15bc3eb86251126 0x8415f8baf01ca 0x2e7c48f8119003e 0x27ec48c845b020a) (w 0x16c49380671c16 0x116c08c4105817e 0x2ee400f805b1c16 0x27ec48c8b9f123e)))))))) (q (q (q (q (q (q (q (w 0x41405f8067124e 0x13a43888ca88233 0xc2404984891086 0xa4403888b3018a) (w 0x247c46283cd0042 0x3945cb87d682ab 0x7c70581918912 0x9c7058b9f02aa)) (q (w 0x2fc02b892700ce 0x19e08c838f020a 0x1d5403389fb1231 0x22cc179837080cf) (w 0x21ac1e284c6817f 0x9bc3f48c3514ae 0xdc418f883703be 0x116c05f801f18aa))) (q (q (w 0x149443d886110da 0x24a05fc67d0946 0x18ac05f410589a6 0x16c2418e0b13f6) (w 0xbe463580ac817f 0x1e5c6e182c3058a 0xa44459873b15be 0x7c3ea87cf04ca)) (q (w 0x134c60e86b5177a 0x116c514809306da 0x218443b886d0b4a 0x27ec002833510f6) (w 0x120c0078e0b057e 0x2ef2056c05b0042 0x21b42d2845b020a 0x97408cc00f10f6)))) (q (q (q (w 0x120c4fd80ad017e 0x113419c40ad80b6 0x12246f985d5078e 0x218408c826f0fd2) (w 0xfec20283bf10f6 0x353c02d8525015a 0x120c5cf8e0b13f6 0x120c0078104815b)) (q (w 0x215c0788e18817f 0x7c14886d3058a 0xd342418e0b0322 0x63c4e187e30e76) (w 0x8402d8505017e 0x386442740ad815a 0xb1407885050da6 0x21cc1a6812d0e76))) (q (q (w 0x644269801f0522 0x23444c589870126 0x2e7c705805b015a 0x24e0108483001e) (w 0x24e04988ad00ad 0x37c09b854b0f1d 0x21f411684891c32 0x16c6a78093015b)) (q (w 0x25cc03586408127 0x24c010862b19ba 0x1404121406b80ce 0x34d409040bf8b4a) (w 0x212470c80df0922 0x21b427e84d309b6 0x25544ac8d1700ae 0x24c02d8021057e))))) (q (q (q (q (w 0x18ac5b885f3173e 0x19c3158882820b 0x282413481888233 0x27643d889af0bea) (w 0x38c34787c90fa2 0x1bf42e685010c92 0x10ec2ca85cb0e32 0x1f5a071c2bf000a)) (q (w 0x38c00f8a151b4e 0x134c26d84d509b2 0x382c0108501138e 0x116c08c80570c92) (w 0x1ac08285a500b6 0x343c643412d80ce 0x1f5c072856f0016 0x5565cf8021057e))) (q (q (w 0x295c09b80790ff9 0x37c2fa89c304de 0x212c3d687db1c32 0x36244598375094a) (w 0x23340aa801f0522 0x382c01085a5025a 0x15c1e68b9f0126 0x41402d845b0232)) (q (w 0x21ca035c06700d6 0x24c03589690d1e 0x15c0108067173e 0x46402b87c50232) (w 0x8403380930906 0xadc31282e480cf 0x7c035c31f01d6 0x135426c880f01c6)))) (q (q (q (w 0x192428089c709b6 0x20cc41480570b4a 0x33745cf86431a2e 0x20c402d80210c56) (w 0x116c033881d0906 0xf3402d84831062 0x126a049c067103a 0x122426984db0c1e)) (q (w 0x1b6c3e440e3904a 0x38c68b80570d6a 0x16c418881d0042 0x332a071c0670126) (w 0x146c11e815b0852 0x35c0e1808f1b02 0x10c1ad83550162 0x1aa4388837701b2))) (q (q (w 0x12241e688151c16 0x19c40e8093104a 0x364548805681b3 0x1f6c2fa825d17ca) (w 0xc24252880f0f5a 0x38c00f88b305e6 0x16c22d80210b4a 0x382c03388171062)) (q (w 0xb341ed40d98a8e 0x16c0498825079a 0x19c40e88330a8e 0x416358863081c7) (w 0x23ba06cc0d901c5 0x301441240e38422 0x36441485730126 0x15d42d740d980ce)))))) (q (q (q (q (q (w 0x2074049882501b2 0x27ec411409380ce 0xe7a033c0670126 0x30bc02d40938916) (w 0xcfc09740d980ce 0x4b615b801e8233 0x19c02d8b9f1abd 0x5565cf8968825f)) (q (w 0x195a072c0e5003d 0x29b20c4c3831ad2 0x4bc0c4801f03e2 0x364705805b00ce) (w 0x197c08c40d98eaa 0x16c0ac80668233 0x2d2c2f1415981b2 0x564033805b0912))) (q (q (w 0x37c0bf884a8313 0x16c70585470052 0x6240ac812f00ce 0xb943128ba2831f) (w 0x1b6400f82f30c86 0x15c19f80010046 0x116c13686110d3a 0xa4466895512e2)) (q (w 0x5640a28189031e 0x19c02d85250c56 0x4bc2a380211c16 0x8e08e89cc8003) (w 0x9c02d85250c4d 0x2094244806706ce 0x382c09785470052 0x47600080d91066)))) (q (q (q (w 0x19c08e84f71c35 0x402d80d91066 0x3640008833070a 0x31f4165400193f6) (w 0xb1410182a680b7 0x1d2c4e089d9138a 0xafc002836b0e92 0x2152033c33f0c92)) (q (w 0x1ad4468884f060a 0x1f8c3ed874d138a 0x114404d81e081b3 0x5dc42b411d8ad6) (w 0xcfc19880d9025f 0x13f448f40d98c92 0x56643389271236 0x172426984ef01b2))) (q (q (w 0x118c6b9855081b3 0x442dd418988d6 0x64672288da831f 0x32ba0c9c093002d) (w 0x15a425185f706c6 0x2c0c2ba8ba103d2 0x1dbc1c6863b0712 0x382c000862b0f82)) (q (w 0x3b412d8dde835f 0x175c0d781b79896 0x18ec2ba8cc0835f 0x18ac0d781b7071a) (w 0x175c7058021057e 0xea434684c2835f 0x17542a28d530ae2 0x70e005862b0912))))) (q (q (q (q (w 0x236441e845b1655 0x2ba0e9cad91196 0x68c06d85c10726 0x213c2d280bf04ca) (w 0x140422d817910a6 0x13c1a386cd00d2 0x2be28081d3116e 0x15c32487cd01fe)) (q (w 0xd9c0828d1703de 0x8415f800515f2 0x15cc2ba8e0b0002 0x326c3128d3c817f) (w 0xbec185889e820b 0x198c5c484d709ba 0x1bbc37689c513b2 0x15c22b86490256))) (q (q (w 0x16940bb891d1a2e 0x1a401480ff0fe2 0x259c4bb897f109a 0x2fc4bd88cf12ae) (w 0x401082bf000a 0x15cc08280c50aea 0xa670581af0016 0x18440e1810501d6)) (q (w 0x15cc0d7800b1c16 0x24740b787fe817f 0x1fdc46241c390e2 0x1aa405281c3195e) (w 0x12e4022804b0986 0x18ac01484a30baa 0x326c0758e0b0002 0x12641d48427083a)))) (q (q (q (w 0x6bc00580bf0c42 0x2fe31586410ae6 0x190a0e1c6c30d45 0x34f205fc62b017e) (w 0x18940058e0b092a 0x19020e9c1af173e 0xf1431580298052 0x128407581af017e)) (q (w 0x27e20e9c9f903a6 0x2fc1e2862b0052 0x74c24d80eb035e 0x2fe0bb891a8053) (w 0x9b45a182f700b5 0x20f4427826718ba 0x14424885310ae 0x3cc0bb833f057e))) (q (q (w 0x1d3439d8715138a 0x16e19f87e30fb6 0x28240d640f39ab2 0xe0462e85070616) (w 0x1e544e289c11376 0x2d9c37786ed08ae 0x1a41c9839101fe 0x246449388431236)) (q (w 0x144628923123e 0x9ec4b841ad857e 0x11a40e141af92d2 0x13416484510e6e) (w 0x13ec2e48571038e 0xcfc02d8e230d06 0x3fc1e186490246 0x31745658b668387))))))) (q (q (q (q (q (q (w 0x74e48f8919124e 0x77e46281771079 0x19a0d7c1af1235 0x141c286812f04da) (w 0x74c097c0ff1c46 0x39320e9c1df035e 0x249c0d68b670f86 0x17e20f0c91f1232)) (q (w 0x215c42985cd081e 0x70c1828683002e 0x78419f805b1c46 0x70e32482bf000a) (w 0x212a0c8c1911189 0x70c0f4c91b060a 0xad40cf81910387 0x122c24481d305e6))) (q (q (w 0x2b120c8c6250c42 0x141c286885710a6 0x388c18282f70d06 0x7840e9c33f00b6) (w 0x2ec4699822103d2 0xafc00282f30386 0x4bc0f041c38c92 0x2d9a0e1c1c3035e)) (q (w 0x249c2d284d10dde 0x6bc097891f1232 0x270426b85b8825f 0x115c37786ed0212) (w 0x249c421806916ce 0x14491891f1232 0xa3c0e980ff057e 0xbcc0f48225056a)))) (q (q (q (w 0x140e1819f025e 0x4be1c78649057e 0x12c0e1c0a50ca1 0x6440978521008a) (w 0x1aec08280c501d6 0x1fc402b86430c82 0x2d4c67f8d030a4a 0x18ac01080011c16)) (q (w 0xffc20784271816 0x64424c81df0752 0x18ec08280c501d6 0x1fc402b86bb036e) (w 0x2e7c67f8d030c82 0x175c014852516a6 0x382c00080210c56 0xb92014c9fb003e))) (q (q (w 0x20da097c493092e 0x16e02d830516f6 0x6b45b381090ddd 0x16c48f8919124e) (w 0x8407680b103d2 0x14943f8800f0002 0x16c659849c80b7 0x77c29684d3025e)) (q (w 0x13b427786a700ae 0xbcc0008e0b16a6 0x307a02dc62b0c86 0x4266b8849d0c4a) (w 0x4be5a9856f0c76 0x16c06282f30211 0x4265a9856f0c76 0x41207ec48901f9))))) (q (q (q (q (w 0x16c06281090016 0x264328405b9c16 0xbbc1e180d908a2 0x14c427584e1002e) (w 0x1fc435380570a5a 0x470584ed0a4a 0x1d8204ccb530042 0x246449387f50b4a)) (q (w 0x19c42b4109923e 0x388c5ee850702ee 0xb92033c0ff0212 0x112408e809b0cde) (w 0xc6c7058021057e 0xc401b80670156 0x4010849d071e 0x10bc2b7863b01da))) (q (q (w 0x4bc264866e8063 0x18ec0768e0b19da 0x376201bcb530ade 0x18ac01b84490136) (w 0x447058021057e 0x19445a9856f0c76 0x6bc06c80310c42 0x18ec076801101fa)) (q (w 0x15bc0ef805b0132 0x2d4c70580010042 0x14c427784eb09c2 0x1fc435380570a5a) (w 0x3322018c52509da 0xa7c216881f0436 0xafc315863b000e 0x1e2b985430042)))) (q (q (q (w 0x404a824f0ca1 0x18ac2b98543175a 0x156c11d81c2806f 0x2eb422780370376) (w 0xa2c25a80071bc6 0x15cc4798a950926 0x1a9c29880310a86 0x2d4c70580010c56)) (q (w 0x13b427784eb09c2 0x112c220853a800f 0x16945fc8bbc8063 0xde48f89270fea) (w 0x215a02dc1811001 0x2f7402d876b1a7e 0xde2298469006e 0x13ec02dc0f302b1))) (q (q (w 0x15c0ef80370a76 0x14943f880010042 0x7741b040679a9a 0x52c34882eb0c36) (w 0xafc3158067125e 0x19e26980310042 0x9c4175861f05b5 0x18ac3b4814b0d22)) (q (w 0xc45608021057e 0x35342b7863b01da 0xdc29d403196a6 0x84018805703be) (w 0x1fc45a98e0b0002 0x15a018cd4d0a4a 0xc427d851900b6 0x134c000802100ce)))))) (q (q (q (q (q (w 0x13bc2758b531c16 0x353429284ed0fe2 0x5c0d44031800e 0xdc6348030806f) (w 0x2d4c0038d4d0ade 0x18ac5a684eb09c2 0x25dc27e8870800f 0x14057403192fe)) (q (w 0x407f8649057e 0xd9c01080310042 0x2e7c1908e0b03de 0x345c02b84830c82) (w 0xc6315864300d6 0x1ac02dc9351099 0x4003862b0c86 0x19c657854e80cf))) (q (q (w 0x2e7c321806b0062 0x134c70580010c56 0x2cdc48e4031800e 0xc445e800080cf) (w 0x27ec00f8029000e 0x39a42728036800f 0x6c01b402989e2 0xefc1d0847e8063)) (q (w 0x9940d18e12806f 0x1ac38780da80d7 0xeb44df883e80d7 0x3ac00f409589fe) (w 0x2ae00b818e8133 0x27046e18125058d 0x2c1c386870b147a 0x370a057c0690522)))) (q (q (q (w 0x15e41d440d99d06 0xf142e484c30ad6 0x13ec1c386870a8a 0x12241818d531ada) (w 0x15c0a2800f0c56 0x19ec0748ce681b7 0xc9c6aa84250eb6 0x3ce27b81450d62)) (q (w 0x3f62a3800118fe 0x3f607e8c530001 0x3da084c0f710e1 0x36c43887e30e76) (w 0x5dc42686f909ee 0x1a7447a8057067e 0x3f430886af13d2 0x409180210a8e))) (q (q (w 0x36e32f8007054a 0x18443578b9f12ed 0x3cc0bc884e81fb 0x3f400086b11a9a) (w 0x40c280fc81e7 0x36c5cf80f3123e 0x21c4287857681b7 0x1d046d840f392ce)) (q (w 0x17406c40fd8c92 0x17cc48c405d8196 0x4be0bc8000823b 0x1384275828b1949) (w 0x304534830319ee 0x2d4c00789fb0c56 0x21ca0a2c489096a 0x126443d83a318ba))))) (q (q (q (q (w 0xc402b84eb01ee 0x12d40a285110a2e 0x1c00080210912 0x1aec05f414b96a6) (w 0x25c462e89691a9a 0x270456f87d50296 0x8414887850e4a 0x2d4c00383090002)) (q (w 0x134c6a940bf8276 0x16943358c75071e 0x1f5439587990612 0x36c3f8878515be) (w 0x401080070522 0x21c40b2891c8277 0x4ec4bb8d4d0d52 0x15a09dc54112fe))) (q (q (w 0x1c944e0813b0212 0xa4406d87f10f0a 0x259c00080070042 0x4bc06d87f1017e) (w 0x2c0118042817f 0x8415f862b001a 0x3624480010246 0x8e00080db0e79)) (q (w 0x6a021cac90001 0x6e05d849109ea 0x10e00081850085 0x36431d80f10a41) (w 0x1a464d80c501ae 0x17cc4c588d9001a 0x84003829110ae 0x120c24489fb0002)))) (q (q (q (w 0x1a406c40bb9c16 0x399a097c3b10213 0x3c409788cb108e 0x2b7209dc2910a42) (w 0x20f41d588470ebe 0x18ec06b88991092 0x18ac64d80c50276 0x1c4fd80010042)) (q (w 0x4ee01185a50912 0x14a42f784311c21 0x1e243d6866d15ba 0x308c17c870d0ebe) (w 0x116c0d388b300d6 0x2124429883d0e8e 0x4ec6b6800d09a6 0x27ec00080070b4a))) (q (q (w 0x2ec63380230912 0x4ee70584830002 0x23cc01b80e30bcd 0x150c2b98d491a9a) (w 0xa9401082bf0c56 0x382c24180db000e 0x21cc097886c806f 0x38e0628b6501e2)) (q (w 0x2b742d288470ebd 0x35c40c884f107a 0xeac1e283890962 0x5b4071412f818a) (w 0x18ac4478c9b025e 0x401080070522 0x3c705848913f6 0x8c01b80bb0906))))))))) (q (q (q (q (q (q (q (q (w 0x5b4336835081c7 0x1d1c252806b0e1a 0x20f422d85a51166 0x134c4248853109e) (w 0x4ec0718d6d001a 0x122470580370176 0x8c4fd8001000e 0x8e05f804306ce)) (q (w 0x1f0201bc6bb1a99 0x382c47884450036 0x228c4268489001a 0x18ac2a18573006e) (w 0xc3200dc021057e 0x13d402b80310d52 0x27046a9887101ee 0x1f04392838f0dce))) (q (q (w 0x31406b8dc300e2 0x120c64d88cf12fe 0x25dc244800d1c16 0xa441528123109a) (w 0x27ec0008021000e 0xde00d80db0fe2 0x15b40068c0b0a79 0x1aec4fd848909de)) (q (w 0x20dc2bb8056801b 0x10e0a284fb0a2e 0x8400d8037001a 0x36c3f880070002) (w 0x40218020801b 0x494742401b800e 0xc0408640378faa 0x15c2bb886710f6)))) (q (q (q (w 0x28bc27d8517018a 0x6c277814516a6 0x1fc40008021000e 0x4033800d01b6) (w 0x3605f8023001a 0x3143fe884700c5 0x1b9c00b84a1122a 0xa9409187b31816)) (q (w 0x6e4b484ef0922 0x35b4074848b01c1 0x25c44b485a50036 0x14f40fd88cd1b12) (w 0x13bc7058b531a9a 0x25cc4fd8001000e 0x2fc006884b01b6 0xdc1a4401b8d76))) (q (q (w 0x2af402b833f18ba 0x8408d88cd0af6 0x25c400383010002 0x246c06d897316a6) (w 0x340aa800d0036 0x19943948a648037 0x6c64789668047 0x2562006c00d0002)) (q (w 0x382c465401b973e 0x10e2778842806f 0x121c362815f03d9 0x95c0d280030cea) (w 0x1c6c38f80fb0dee 0x374c4dd82bf000a 0x3fc4e082c70392 0xeb46e540038522))))) (q (q (q (q (w 0xe5c1eb8485184a 0x1b040ca87510f72 0x199c2d580c70d96 0x193443c8a65034a) (w 0x33400182f90b3e 0x27144e087630dbe 0x1bbc37686f1147a 0x1a414882bf000a)) (q (w 0x17d420c839680c7 0x117c3b187b1176e 0x16ac26f406784de 0x19c3e888790cce) (w 0x19e32682f90316 0x1db426c85ab13c5 0x19c22d80950ba2 0x6543a887b9090a))) (q (q (w 0x1b0437e87a10f06 0xd1400486c70d96 0x374c0668347066e 0xa4415f80051382) (w 0x32c06380ff00d2 0x1934105806316ce 0x309438b84ac8013 0x368a033c09509aa)) (q (w 0x192c36584a7032a 0xf5c26f83af090a 0x1ae33387510f02 0x72c63985ed03e9) (w 0x19c03586c1075e 0x1d7443c86670b56 0x193400487c90e16 0xa4415f800505f2)))) (q (q (q (w 0x32c06380ff00d2 0xf5a004c06316ce 0x38a43a986c7075e 0xb2c385875d03ea) (w 0x1a415f80050006 0x1b7c5398e128007 0x1e12033c2650342 0xa035c0c91d06)) (q (w 0x245b380cb018e 0x1a4035806700c6 0x84111829101fe 0xe003800d0002) (w 0x5b40018e0b10c1 0x17ac53e40098002 0xc042d98db701fa 0x11dc031c64901fe))) (q (q (w 0x401080070c56 0x320c02b4071801a 0x23444bb857b00e2 0x2e7c00480030c56) (w 0x2618480228007 0x27e42bd893d0001 0x7ec28980308047 0x13bc038c9150a6e)) (q (w 0x17a443081690fde 0x8c46286bb0002 0x2182011c9f90af6 0x4011883d02c6) (w 0x22011c9f90af6 0x22c402b40098192 0x15ec00680210046 0x27e42bd83d513f2)))))) (q (q (q (q (q (w 0x137c63140238002 0x1e643d687d10252 0xfd41fb85970f2a 0x31c36382cb0f06) (w 0x42403582f90396 0x22cc057806700ba 0xc0118069034e 0x3fc14882bf000a)) (q (w 0x17a40108001001a 0xdcc1654003800e 0x1ccc3bb84fb058e 0x1435d84a518f2) (w 0x17417c8307057e 0x84148800d01fe 0xdca011c001000e 0x72416583510a02))) (q (q (w 0x1ccc3bb8dd3058e 0x3fc14882bf000a 0x1d5c3058a1080cf 0x1fb42a680c70a4e) (w 0x19c3ca88471846 0x174011895702da 0x344ae80ff0522 0x24640d380210002)) (q (w 0xc2442482f9060e 0x35a445989fb000e 0x6c00180070b4a 0xc01b800313f6) (w 0x1cf43f8400393f6 0x406d80030037 0x36c00d80008007 0x3ec55686748037)))) (q (q (q (w 0x3fc15f80050e36 0x15ec46c40238196 0x73201bc0030aea 0x17c02c8675155a) (w 0x10bc58c405981fe 0x37741fc81c70b92 0xfc1d787e1158e 0x1c6c33a86c70efa)) (q (w 0x128c15f80050e42 0x6341a5834701fe 0x140432487c9082a 0x32c06388e50f0e) (w 0xc1c113866480bb 0x17402c812a80cf 0x1c6c376850101fe 0x1c9403386e30e0a))) (q (q (w 0xa4432488e50f92 0x1660c683470696 0x11ba02ec62b169d 0x1c9402c80670046) (w 0x21dc1a3834b0f92 0x1404460818d11ca 0x1c07986490522 0x3425189fb0002)) (q (w 0x6c02b80030042 0x218c48c402380ba 0x17401185f312ae 0x344fd80010042) (w 0x1b7402b801b0006 0x15c001800d0042 0x1df427780968047 0x1ce442b80c50f2a))))) (q (q (q (q (w 0x69c06c897f0e66 0x230407b850f02c6 0x258443d898b00d2 0x8c2ba8573006e) (w 0x27ec003829100ae 0x84000800d01fe 0x192011c01b0006 0x126c29e8769083a)) (q (w 0x1a9c27780930942 0x1ac42b802313f6 0xa4400680ff0036 0xc00080070042) (w 0x1a408480c50c12 0x15d42b980371316 0x8407f80070522 0x1e000800d0006))) (q (q (w 0x15040018a1d0001 0x320c4bf40018046 0x18ac00380010eaa 0x2582000c0230006) (w 0xc01180010fd6 0x256c000c62b13f6 0x1e00089988007 0x3172006ca21121d)) (q (w 0x5dc012401b93b6 0x4490800110a2 0x21fa010c0030332 0x664495802382ca) (w 0xc681802110b6 0xef429783f08043 0x16344188e8b1402 0x17cc49382fd12c2)))) (q (q (q (w 0x5ac43a40378042 0xfc202cc00100af 0x14bc4158087077a 0xc2c680591402) (w 0x246202ec0210002 0x23ea032c90104e6 0x1942c681991442 0x176010800f00ba)) (q (w 0x664032c0011241 0x190c2968bda80cf 0x1ae2c6801f1402 0x44cc801b1ab1) (w 0x53c36b401b8602 0x263c22e8a430a5a 0x174033806b0036 0x340c27d82e7006e))) (q (q (w 0x3142d140958042 0x25419f8349130a 0x19c03583010036 0xb9c27d8d030002) (w 0x256c02e80370042 0x6e73082390002 0x792012c0010049 0x28840a7820116ee)) (q (w 0x20d4043858d0002 0x960018d03004a 0x194a01bc6af09c5 0x1a02ec30309c2) (w 0x3c02e40679a06 0x12242ea83c1141e 0x86277802080bb 0x248440381771c8d))))))) (q (q (q (q (q (q (w 0x337a035c1990002 0x253471140958b1a 0x31c6ab8a3d138a 0x36dc2ce80fd0e66) (w 0x19244cd897101fe 0x25e148833f0602 0x242404b806312d5 0xfc04a801f00ca)) (q (w 0x1ac3d784910c76 0x940cc80010042 0x174511800500ce 0x398400d80030b1a) (w 0x13346c180308043 0x1abc27680370aa6 0x6c29280210fe2 0x160c41d40038006))) (q (q (w 0xec24d401b873a 0x7a010c65509ce 0x18b41d94037863e 0xfe1458d528077) (w 0x4aa02ecc1f003d 0xf2202fc05f0196 0x5400f4063873a 0x19e28a8532802b)) (q (w 0x7a035c5c7003d 0x155c69e4095853e 0x12840db8ddf0c86 0x7c24d86250c2e) (w 0xd60758034812f 0x7a057c329003d 0xad400f40bb8362 0x31e15c801e817f)))) (q (q (q (w 0x7a065c1b9003d 0xc4400f40cd85ae 0x36e18e801e81b3 0x7a070c2bb003d) (w 0x26b400f40e3857a 0x3ae15280ee81d3 0x7a073c0e7003d 0x34400f40d581aa)) (q (w 0x3b6076801e81a3 0x7a077c1b5003d 0xa7400f40f38536 0x3f618b801e81f7) (w 0x7a084c2a5037d 0x27b400f410d865a 0x496569801e8237 0x7a094cae5003d))) (q (q (w 0x2ebc00f412b978a 0x4ee5dc801e825f 0x7a0a2caf1003d 0x94c00f414b97be) (w 0x5665a4801e82ab 0x7a0afcc41003d 0x1a6400f418b9102 0x646630801e831f)) (q (w 0x7a0cac56f003d 0x12ec00f41999072 0x68e66a801e8343 0x7a0d2cd71003d) (w 0x2dfc00f40c38186 0x6b61528a4a8353 0x7a0d7c523003d 0x52400f41b1936e))))) (q (q (q (q (w 0x6d661a801e8293 0x7a0dbc945003d 0x37e400f41b997a2 0x6fe610801e8377) (w 0x7120e1ce51003d 0x283400f41c5854a 0x72650b801e838f 0x7a0e5ca2d003d)) (q (w 0x6f400f41cd9bd2 0x74e152882e837b 0x7a0eec2a50a3d 0x104c00f41df841a) (w 0x4e609c801e83c3 0x7a0cec19d003d 0x10fc00f41e58b42 0x7b615286e683d3))) (q (q (w 0x75a0f7c69f003d 0x1f7c00f41d7854a 0x7ce3d2801e83e3 0x22520fac623003d) (w 0x377c00f41f7854a 0x806687801e83f7 0x7a059c0b3003d 0x1cd400f420391da)) (q (w 0x826140801e840f 0x7a106c2a50541 0x30fc00f4105820a 0x18e15280628427) (w 0xc200fc035003d 0x4b201ac4e909ea 0x118c0ff42178c4a 0x51e262814683ff)))) (q (q (q (w 0xc210dc489188d 0xc0a110c40d0bd2 0x8841dc85111156 0x8862448a0f0076) (w 0xc2111c5f3124d 0x88427584e10076 0x1864063403b87b2 0x16dc2bf85588443)) (q (w 0x8d408442258736 0x39c42ac849d0072 0x34da113c6150c2e 0x1cc41f9422981ca) (w 0x884320422d8afe 0x8de35b8a2a8443 0x9c211dc00112d5 0x190432282210c2e))) (q (q (w 0x2f545c9423d81ca 0x90e2c183f28483 0xe745eb819700fa 0x92620f84f8848b) (w 0x624124858300c5 0x65c5eb848b048a 0x62630b843880c7 0x65c03e882100c5)) (q (w 0x42031c18917ae 0x10f40554011887a 0x161c50183ef0842 0x1f42458621073a) (w 0x6261228bd7032e 0xfbc0d685bf0021 0xe7403185830c42 0x122c0cb824500fa)))))) (q (q (q (q (q (w 0x6a008c18917ae 0xc2008c01101ca 0x1eec2758d73188a 0x18ec03a8d5d073a) (w 0x6e008816117ae 0x10f40288a630901 0x5845eb863b0036 0x6e0088d5d083e)) (q (w 0x1d400d858307dd 0x440b08bd70c76 0x18ec03a8243073a 0x440b0839d17ae) (w 0xfa403a83888037 0x21c0e9406387e6 0x65c1c4838d07de 0x5841ce812f17ae))) (q (q (w 0x1f600d857f0022 0x6cc50085fd0389 0x21c1138642810f 0x2f5c0b08063025e) (w 0xfbc0298011032e 0xe7400d857f00ea 0x16d436a401180fa 0x280200dc4f91d0e)) (q (w 0x14e1ce8a030bf6 0x22402986150645 0x6c2458d9f005a 0x107c23a847908ca) (w 0x441ce83ef07d2 0x7dc6cf40538afe 0x18e1ce807f005a 0xfcc2af85fb0cb9)))) (q (q (q (w 0x15fc1ce802d0072 0x37940cb80b11bca 0x12bc2bf8642805b 0x1162016c053005a) (w 0xf3400186b7044e 0x17fa001c57f073a 0xc1f385b50d5a 0x16041e583e1088e)) (q (w 0xe74029802d0002 0x222c27c40038afe 0x8343108077044a 0x75c0f68d9f03b6) (w 0x441ce80030016 0x27f407540038afe 0x12642508621091a 0x15fc008839d0006))) (q (q (w 0x1dc62480168007 0x122c0d6838b044a 0x126449284910c42 0xc2bf839d032e) (w 0xe2c23283ec805b 0x65c24680ab035a 0x1f6201cc57f073a 0x1ba2029c01708ca)) (q (w 0xfa403ac5590bf6 0x367c06b8389071a 0x13a402981970072 0x15fc001802d09ea) (w 0x18c1164039873a 0xc01684e90072 0x100a001c57f073a 0x18840558053037a))))) (q (q (q (q (w 0x26450c8d9f0126 0xc0f2857f032e 0x11d400d402d873a 0x100c1c583e90932) (w 0x15fc0cb838907fa 0xb41ce800303ca 0x14c23687008037 0x6f431081a0805b)) (q (w 0xe74016801a8073 0x6e2bf80030072 0x1d42bf86150c85 0xe400d84090e02) (w 0xe740cb800303ca 0x122c05540038afe 0x1774300401b891a 0xe606b8cc6805b))) (q (q (w 0x234a029c6ab1b15 0x425b40638002 0x1f62c18abc80eb 0x38da043c6130c81) (w 0x26c10f40898002 0xb42015c3fb0056 0x26e0798635038e 0x2ae62e89db17f9)) (q (w 0x18a058cb010ccd 0x21c33b40d799b6 0x51c06140878d62 0x6941c3803701b2) (w 0x39409d81af1112 0x1af413c837a8187 0x34404a80c6825f 0x30e11480c2812b)))) (q (q (q (w 0x4ea0a3c0fb05e1 0x30e11d80c3110a 0x4cc02482170971 0x187c0964049822a) (w 0x4ee454897e8267 0x34dc098818f0259 0x18ea0b0c0c30946 0xbe69b8137005e)) (q (w 0x260c438868f1209 0x66409041898186 0x34dc09880c30946 0x11a405341979646) (w 0x70424e813f0516 0x9640da81f10352 0x2f44528c2d02b2 0x128c090818f0032))) (q (q (w 0x36406d80370186 0x660988d3702c2 0x4dc1008d370115 0x660cb80190117) (w 0xc2045c1970115 0x62c34a85310056 0x7c403c806d020a 0x1af4007808b026e)) (q (w 0x36c01b801906de 0x660cb816101b2 0x30c25181b70241 0x65c00c8d370262) (w 0x640a483d08033 0x6433e81888057 0x1b4354898280db 0xaa036c0190056)))))))) (q (q (q (q (q (w 0xf744ad408b8d52 0x134c0cc81e5071e 0x90404b813900aa 0x32840a48d37026e) (w 0x406184a300da 0x4ea02ac08b0032 0x58401b80550d72 0xba00cc02b0032)) (q (w 0x2cc0358209021e 0x58406d88891ca6 0x1cc03140198032 0x6607280188057) (w 0xbe000811110b9 0x1566a780ad0fe1 0x21d2036c001132d 0x22e4cc80738d1e))) (q (q (w 0x18a402a823b0002 0x4484806d19ba 0x15603686b11456 0x25e08b83e31c09) (w 0x28f44e280b114c9 0x2b61d38b3a814f 0x12243168001012d 0x32ac4714097980a)) (q (w 0x21d2058ce1914f2 0x25e40e7880302e2 0x1f4a061c00116d2 0x214452f84db0da2) (w 0x6404b823b0186 0x256c5b4897900aa 0x347c0cd40978002 0x5f42a688030c1a)))) (q (q (q (w 0x1f543e78adf0f2e 0x2c4428830914be 0x261403185a5034e 0x25e404b80110b1a) (w 0x640008a2116d2 0x18a04bc0550bd2 0x1a2a012c0251166 0x6452f87c913b2)) (q (w 0x404b890900aa 0xd3447f89c28163 0x214470c80f110ea 0x6414880550162) (w 0x2c600080971212 0x8ec061c91710e9 0x2424058897916b6 0x1540008019012e))) (q (q (w 0x2424039823a8033 0x265435c837f1452 0x44cc80190002 0x29c39940199a2e) (w 0x2a84010865280ab 0x4a2010c3bb0912 0x3cc71682d103a2 0x23403c80a2812f)) (q (w 0x44c087825510d6 0xd7404b8b8705a2 0x4b40a281e90252 0x3cc41b87e904ee) (w 0x61c61780270c6a 0x28e1b3817f02e6 0xb52053c6351565 0x3cc053835f03c6))))) (q (w 0x8ac60d40a78c6a 0xd74057808f024a 0x1a6a058c63501e6 0x5c497815b099e) (w 0x11a423980290bca 0x23c5f480a50506 0x14c04d008e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,16175112393),(2,1491011),(3,2080894),(4,37783433354930146722947097),(6,131956965507126),(7,1966243),(8,15369576601),(10,123709487816756),(11,119860593524871),(12,1581209),(13,14161658060),(14,702641815212294172),(15,8117351107838344265780),(16,9335052418625299865762),(17,139646432976925),(18,557110800779703144673484120088),(19,12886237208),(20,2843679888881573545445045874418764305627488391),(21,84121834545192),(22,72846488539933675336630447),(23,118210923012243),(24,131956026753228),(25,76775202269755489650253956),(26,131956228079773),(27,106115556941876),(28,125907571548307),(29,15101255881),(31,1031445275578392782),(32,80273342496881),(33,1013431425078657052),(36,74356870853012241870020660),(39,38388006882169101574660118),(41,1148550411231813822),(42,94001730670565404002672693),(43,15435571225),(44,532505),(45,123155772080153),(46,103366039478324),(47,10330505473188882989061),(48,819740900598489142),(49,1376296),(50,1572928),(51,1085491220020125903),(53,104465886789684),(54,2064508),(56,9445881515600766533777),(57,126452360732727),(58,123709756727496),(62,140203102314697),(65,6752301057431852613767),(66,76171182117838041390915780),(67,139102986444988),(68,14631420108),(69,139653412479031),(73,14698127508),(74,90170222338100),(75,74355948520328650103693364),(76,10537312308),(77,631404734627538493006247264308),(78,13825794191),(79,105563317608512),(81,77077507326918578766512152),(83,5172583956663802271040669552640024),(85,314474553079768619039928582175),(86,125908510998661),(87,103915459944500),(88,5172487397340516672968341782061108),(89,100616321048628),(90,74357276821027540949966995),(93,95119098552372),(95,103366039732276),(96,135254830145734),(97,8486074299784385454133),(99,97867541938228),(101,95118292983860),(102,1107989974219931700),(104,84122639949876),(106,86321663205428),(107,16980516904),(110,968377283910877236),(112,846774597487591476),(113,103365100077108),(114,10268876852),(115,86321663090740),(116,846769649215381556),(117,5756068780064155664437),(118,10000310324),(119,92919806599220),(121,12282388532),(122,117660629868630),(123,11437553313092724842521),(125,12550823988),(126,103916399468596),(128,119998505593084561550729220),(129,864776900563443776),(131,9445872504003666608328),(132,774711505958502453),(133,16980517089),(134,139100905775156),(140,38388006963221799769645097),(141,120960373170228),(142,109958679560256),(143,106113879220276),(147,15385575404921151725609),(148,851275997957562420),(149,1153054008711422004),(150,103366039601204),(151,1085491218207965359),(153,138001326964788),(158,389329884951174371177438964367626783047694),(159,14094540948),(161,16980517065),(162,97868145918004),(163,9224227824150619832372),(165,9408663730892552978484),(167,17047003262),(168,77078245444448234050519202),(169,120960708747417),(170,1107986125392363572),(175,139102315061300),(198,38388006895679900456771609),(200,68916889231292180689297460),(201,927853683961659527),(202,125357748543540),(206,9408663729242681434164),(208,115462210887732),(209,801736402056486964),(212,97867541979188),(213,1843324),(215,120960708714548),(216,127554355929140),(218,84122371399732),(220,1031424930250530868),(221,1148518521434718260),(223,9372053975568166846516),(224,1026915284316102788),(225,5608481308422950846488),(227,631407152995700067127346233396),(228,135802303709236),(229,103364630306868),(230,16979828788),(235,702645114753835061),(238,5756068781163868618805),(239,1139542662422175796),(240,8412661163494734856244),(241,1035923583082487942),(244,9076662876008936013876),(245,9445602261083559796881),(247,1080950232232017972),(249,1013416031782412340),(250,138548733771828),(252,96718677764131257546350633),(253,116009483796532),(255,1080987620258488521),(256,84121834528820),(257,138546787024920),(258,140753663434957),(259,1080982121559040052),(263,130868618329269356340879401),(265,120960373202996),(268,657599221734318145),(269,140202162643145),(270,1144000075715584025),(271,102266259734690),(272,140748495421492),(273,131948912115776),(279,126454307422305),(283,16175079607),(284,2072801),(285,1753174),(286,140750911381556),(287,2089201),(294,85766269272089),(312,1049454175321366676),(315,86321931657268),(319,139653010145305),(325,125908712800453),(330,4685864846376405737503),(331,14429618245),(340,123708212748441),(343,38388006895661207014055961),(344,1144019866924883993),(352,83568722632727),(367,140203907653857),(369,8412152194057900466201),(371,16913277052),(374,132506520658103),(375,14899929223),(382,131948912058393),(385,122060556394658),(391,968389382028697748),(394,1139543209829392546),(405,85768417058844),(407,77078356138405333248000157),(414,26296534923593984560586772),(416,125351036985369),(427,131954281152609),(430,1148522920622260386),(436,1008906376451637273),(449,131948912320577),(450,2089213),(458,4612194980714175078429),(483,14430118095),(495,139646432682009),(499,1135030266232430748),(513,932334193106534532),(517,15436284001),(520,17114603735),(523,139648446742553),(537,15436316697),(538,15237582624165011775561),(556,140753999110345),(558,9298271534214339633353),(560,100062068129817),(591,9445818439364641046580),(596,1035949974515990728),(607,846763051743076492),(613,140752589643931),(633,945889557857517472536567668761),(644,1540281106178498585),(690,1144037459110371353),(691,6936813527567078408332),(694,123709152592029),(704,70126184003803232857030790),(717,1135037413527888044),(718,26296424243129542303227924),(729,38385793119740276307787798),(743,1648379043718479918),(745,123709957996701),(749,1008892084880941081),(752,9664208921),(753,10469777473),(760,123155772080193),(761,12952928328),(782,9372081028506979066048),(795,1153045213155139729),(796,105563586043968),(797,131951194325124),(808,12886081561),(820,16913309820),(825,8301958167859664371848),(828,132506252443793),(839,69824827285535),(841,123705931047065),(848,123155503390744),(858,14020097521898996146268),(868,123154966773825),(870,1080949679992872985),(880,83567246024728),(885,17114603703),(889,3514649),(893,3514655),(895,689132111680225296),(896,1044949476249731207),(913,1143996227424518168),(916,3121461),(919,309521886043794948979329105940),(925,3547447),(927,125908847091913),(930,932334193576419462),(940,1540282755445891091),(952,86321931665460),(953,1013431426019295304),(954,15435571229),(957,15436316737),(958,3514711),(959,10469515289),(962,11363757328498918924313),(969,109961431023668),(971,3449189),(973,1085473625350619293),(979,135248252502080),(986,963853893275656326),(990,126453636186244),(991,684627416702812184),(992,1008886589873487968),(995,657604719426961424),(1016,16912449632),(1033,126454306971713),(1040,10537345160),(1058,140752589529289),(1073,38388006895679900658098201),(1077,80273342496798),(1091,16175079639),(1099,7268841412844082880644),(1104,1153061708514468047),(1107,131951932645510),(1110,17114521793),(1111,9408924968812025708689),(1113,4612194980714644938793),(1114,139104731668649),(1116,140750373781558),(1120,38388006895662307666550809),(1135,100616656429108),(1136,15100780691),(1139,77380144799410672321093833),(1140,106115154288692),(1147,100059920646169),(1148,34156139261143708042731537),(1158,990902429477290097),(1175,1148541615004549255),(1180,8301958157414907936913),(1254,1108003719927685270),(1255,8117549263472565567628),(1256,16846127252),(1259,135252212474006),(1262,38388006873161902521286687),(1271,3121473),(1274,1148557009375428796),(1283,139104395722816),(1284,2576128490155799620174094440783916),(1290,84122639171612),(1293,1153054010859290825),(1296,1900727),(1300,2097367),(1301,2097335),(1303,14765711508),(1313,140753999012041),(1325,3121509),(1326,1391681012522254396),(1330,1387141674270367764),(1333,3121463),(1334,9664471105),(1346,83569393803288),(1360,139102650998985),(1362,7674768858908179153032),(1363,15032918041),(1371,1711437685778513980),(1374,17114661089),(1377,1148555905367113890),(1380,105559626350617),(1404,105563586043929),(1423,6494042135699504857224),(1426,7084252354570109820981),(1432,139646432976921),(1434,1144038015242321948),(1435,123151745294361),(1452,117657945956485),(1453,15101255873),(1459,84628017435285879810891796),(1460,15101075639),(1466,16980386007),(1467,11208433799),(1475,609136019573621941037767655577),(1481,10268885125),(1510,1085491218744877213),(1520,8117414159882394960005),(1531,74357424264358147099312296),(1535,1135033560404074557),(1537,17181769911),(1538,1900759),(1539,16175079625),(1541,1026935627428962436),(1548,1391679912071176228),(1559,10201342017),(1577,10469777433),(1580,85768416755737),(1582,14020097521898996146236),(1583,14765670421),(1608,968389382095954055),(1613,1026936177184374916),(1617,17114775793),(1624,16174997697),(1633,15436906723),(1640,2089192),(1641,17114734824),(1643,9372081031806587764928),(1650,11437553318590417354774),(1662,10268770437),(1665,2089185),(1669,9076622340863711936647),(1670,9445872513900143747292),(1672,118209782161556),(1675,2089153),(1686,74357424376962982666748038),(1688,118207768756359),(1691,10268868743),(1696,1139537163991588892),(1697,140753999110373),(1703,16980304065),(1705,14765711556),(1713,118209782161543),(1715,1144037465621504206),(1716,4612194980714980483113),(1718,14765670533),(1726,9408852908469007302810),(1730,120959769223301),(1734,2023550),(1741,15237433991081979469849),(1744,1139548160517439645),(1748,9445602257236074447005),(1753,17114734793),(1755,93696436884977388666396697),(1758,16980123831),(1762,11363649243207575085076),(1771,8892344050210917433480),(1776,10920927384338698674184),(1778,125908511432852),(1781,15369691337),(1805,85772108308545),(1809,38388006882169101775986713),(1810,9408695262138332397718),(1822,10268868631),(1830,13134644792563807584292),(1834,119860593524766),(1839,16175136993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14c23d8aa5002d 0x2a4234801680a7 0x504029828d0ce6 0xa4561821f028e) (w 0x11c02681d90252 0x29c058802985b2 0xd9c013863501e6 0x11a40c94047901e)) (q (w 0x542026c6730152 0x24bc1088251099e 0x11cc00f8157139e 0x26427780130142) (w 0x54432c80168027 0x22bc146825108a2 0x2940478091125e 0x13bc04c804d0026))) (q (q (w 0x4e0258051008a 0x11c4078367004e 0x20440b2816f0fca 0x159a00bc0a3104e) (w 0x854057808f097e 0x209c47087be808b 0x12c00a8b588097 0x209c0238017104e)) (q (w 0x1f940b2880f0146 0x51a00bc81102de 0x4cc10f87bf0172 0x25c0e8804501d2) (w 0x70c0e3809b019a 0x20a023c80f0c6a 0xb441ae827d0176 0x5c02381d500de)))) (q (q (q (w 0x20440b2816f0fca 0xd9c013863501e6 0x3cc05d81a8802f 0xa2404e8dd6808f) (w 0x20431d87c10806 0x52c168810f11be 0x18d4079804706ba 0x6740518367004e)) (q (w 0x5bc4354047802e 0x18d40f4404b8f8e 0x237c025810f01a2 0x5c023819d06ce) (w 0x6ec5bb81e2808f 0x13631a804b82aa 0x44c08781b510d5 0x5ec0b287e9009a))) (q (q (w 0x21c2026c047002e 0x225c15440518dd6 0x8040878113003a 0x9c50a813700a7) (w 0x1be00b804d06ce 0x2e1c1688b1f17ed 0x234022807906ba 0x21343ff87c104ee)) (q (w 0x3cc089810f00de 0x5bc1b380270c6a 0x5c023804d00a2 0x5c023804b0146) (w 0x1163bf80178c6a 0x11e0f1835f00d5 0x146472a84f1003d 0xd74047835f0a26))))) (q (q (q (q (w 0x12e2f0816b10be 0x13bc0ae88af03dd 0xd74057808f0096 0x217c2f080471c4a) (w 0x5c0b580f3008a 0x23c277801e808f 0xa442f835d06be 0x3cc2f0885f008e)) (q (w 0x5c0b5863506ce 0x354435401f808a 0x52c0e381d50196 0x7c06689d705aa) (w 0x5ac31a80f3008a 0x5ac0c28871002e 0x11a429a401f802e 0x24e46be8e550a32))) (q (q (w 0x21ac3da80b9017a 0x4e42f801316b2 0x2640d181d10135 0xd9c07984ef0026) (w 0x21c42f0801510be 0x48c0c2816b003e 0x5ac0bb8837002e 0x1b82009c001002e)) (q (w 0x934407401782ee 0x176c4134017802e 0x1e43f4401f9c36 0xa641b886b02f6) (w 0x5bc00e80790fcd 0x4dc087802902ca 0x7607281311a6e 0x48c01380530ee2)))) (q (q (q (w 0x4dc00e814d06ce 0x1f0200ec01d04ee 0x29b436440278432 0x44c0878027036a) (w 0x18bc0df401d803a 0x4e009801d01ca 0x16400ec0011055 0x21ba009c013004f)) (q (w 0x14740184029802a 0x445540318a36 0x11e00087bc808b 0x7fa025c8b500c5) (w 0x4254404d88ea 0xe001845c80a3 0x2d2029c62f1a15 0x162c031406b816e))) (q (q (w 0x1e6142806280df 0x18a040c28700c5 0x163403140838b0a 0x23e13a8062811b) (w 0x18a03dc07b00c5 0x3bc031407780ee 0x1fe03f80628123 0x702031c1fd00c5)) (q (w 0x79c084409783ce 0x2760f3858e8137 0x15642ae82350135 0x28603786448137) (w 0x3012051c06f1cbd 0x1bc31f40a580de 0x6449040a78d72 0x11a054c0011056)))))) (q (q (q (q (q (w 0x34445c98d63019e 0x1fc03b8046815f 0x1fe456891c80ef 0x2c66b48d171239) (w 0x25fa05ac08d0c85 0x44bc40b79b66 0x123402980468173 0x23466840538c4a)) (q (w 0x2f60378cd28177 0x394059805304e1 0x46a029c1b91442 0x188404d40b38ce2) (w 0x32e2448d2c8137 0x11a066c62f0169 0xac03d8063012a 0xe7404d849880c7))) (q (q (w 0x5a440140958b06 0x144c29c409b90ea 0x119c04440cf89c2 0x14dc270804c81a3) (w 0x144c044404d8a76 0x136422804d0a32 0xae015807b008d 0x1ee0c280131035)) (q (w 0x2fa06ac4710111 0x2f8407040bf81f6 0xc0410740d981ce 0x19c402480dc81b7) (w 0x302024c1af01ca 0x18cc55080310042 0x39409f400f801e 0xc0459240218912)))) (q (q (q (w 0x3762f186388183 0x1ae0448cc300d5 0x178c51780df185d 0x5cc43a40df89a6) (w 0x3012074c00101cf 0x221c4bc40ef8afa 0x239c03a40f18002 0x1adc29e80d50d6e)) (q (w 0x54c013406780ce 0x11cc044402789a6 0xe6403540d588d2 0x3ac06589cd0e7e) (w 0x28bc6b681d703ba 0x18b400084891aa6 0x2612035c02709a6 0x35a428a85110516))) (q (q (w 0x19c4ca83031aa6 0x17c40008b750fe2 0xac6984067808a 0x28bc6b680d3008e) (w 0x1ac03380cb8912 0x9e06f84d3004e 0x21d2033c6b90141 0x230443a406b82da)) (q (w 0x34e000806a8143 0x25e406fc0010815 0x23432240eb8002 0x144428a803e81e7) (w 0x41622988f8807f 0x9c4908b5b01d5 0x11418140eb8002 0x43e09180a88213))))) (q (q (q (q (w 0xc52013c02701d6 0x297453240eb808a 0x13d427480888223 0x46e022849e8227) (w 0x36a2090c0450345 0x1141974125808a 0x4c602281ea8253 0x1e6a099c0450e89)) (q (w 0x1143494139808a 0x2adc4f781f8808b 0x371209dc3010686 0x4fe0d3872f1832) (w 0x190a0a0c32b1085 0x2d6c4bc4147813a 0x15c49041498002 0x441580010292))) (q (q (w 0x13ac044414981be 0x21d201fc515007e 0x4ee49089990276 0x215a0a5c01901b9) (w 0x1020a6c92702fe 0xac09a811519fa 0x25e400c8357005e 0x4da020c1490002)) (q (w 0x14b417780510266 0xac31686410196 0xae0a48041005e 0x25e4020c0e9021d) (w 0x4ec17340cb8002 0x45600c800116ea 0xc0406d87d5156d 0x45401540db867e)))) (q (q (q (w 0x52406580270292 0x249c1c1897e8267 0xb9a09dc019026b 0x644938b7501b6) (w 0x5244d4802b004e 0x59405788568057 0xac487811710f6 0x6409989270276)) (q (w 0x39c4bc402b8292 0x32a06dc001015f 0xae0a4802b0822 0xac065c62d0169) (w 0x18b406f87a681cf 0x45e01a890c81bf 0x1c02050c0a11331 0x4ce01a88a7078e))) (q (q (w 0x7406f80010141 0x401d89788143 0x3932050c02b0142 0x1cbc3cb80c5052e) (w 0x69c35a85a50f9e 0x265c6f58649130a 0x266449089091b7a 0x160c09940df8002)) (q (w 0x4ce39f839d1bca 0x2841e680df0445 0x286073802b004e 0xec59b40df985e) (w 0x28601580a101be 0xac050803b104d 0x1aa456440a181be 0x261206fc62d1486))))))) (q (q (q (q (q (q (w 0xd462f413b8002 0xe544848851027e 0x1224036813b0b4a 0xf3411180010436) (w 0x45a036c0df001e 0x86c24480c11922 0x22b448f89291166 0x88c00780df00da)) (q (w 0x3c419406d879a 0x37e456881c8183 0x37c036803b00fd 0x25da03fc18500db) (w 0x2c601d897f0162 0x1b403e8133003d 0x3c05887f080fb 0x30203ec07d00fe))) (q (q (w 0x20c46f588291ad2 0x39c050806d00fa 0x44036c02b004e 0x5fc6a0407d8056) (w 0x35a44cb811512f2 0x44ca810f0196 0x1b403e8001130a 0x265a013c0270056)) (q (w 0x26544c28d69001e 0x43c03e80270002 0x3e015806d0196 0xae04f80279962) (w 0x9c01588871239 0xae02c8027801e 0x209a013c027150a 0x3c0158027110e)))) (q (q (q (w 0xae08c8996804f 0x104078406d9212 0x2822007c00f004e 0x167439285ad086a) (w 0x135c26e87850012 0xc2414886490192 0x1e143948c5c8013 0x91c09e40278612)) (q (w 0x1bd43d185cf0416 0x14243ac86890202 0x1bec3be87e300be 0x366c39c873b0dda) (w 0x58c1a680f7075a 0x143c32480f9052a 0x13dc09489f48083 0x31745358ce480bf))) (q (q (w 0x14f428980d480fb 0x49c386407f8a6e 0x1aac026409f9bc2 0x32400481108143) (w 0x2042004c6490612 0x2c60bc81670296 0x316440780190281 0x20d2058c0b90162)) (q (w 0x2612060c92b0032 0x8ea06fc82b0022 0x6ac05840e7801e 0x2594013895881e3) (w 0x201400440278522 0x5d41bc8079101a 0x345c3228083004e 0x3242ce83350d76))))) (q (q (q (q (w 0x2600089210612 0x1400480011211 0x1bcc5b3895a800b 0x3244848a650e5a) (w 0x26184800101ce 0x5d41bc80791011 0x249c2ce86bb066a 0xc240048005121e)) (q (w 0x2c407380c901e2 0x145b48064800b 0x1dd2002c0a90162 0x21ea002c0050002) (w 0x1aec079400982ca 0x290a03cc065004f 0xe544c240038006 0x449086bb0006))) (q (q (w 0xf3411180790cbe 0xe07880b1000a 0x5dc012c02501bd 0xc2405883cd0002) (w 0x2400180f1000a 0x442840038006 0x13dc04340038006 0x44cb8921064e)) (q (w 0x27431f40058006 0x126431080848013 0x1203cc39d07e6 0x2ec35f400581b6) (w 0x361404a408581e6 0x160d58004810f 0x4035c06b12f1 0x16041db8034812b)))) (q (q (q (w 0xe403b807907de 0xd60468001073a 0x2a201cc1850445 0x25405c807781d2) (w 0x20e041864480f3 0x185c2b68d6d1815 0x13bc35d853d0c82 0x194041c6bb0106)) (q (w 0x25602c800300f2 0x404a80451055 0x39a04ac0790006 0x2c600080050186) (w 0x2c44cc80710135 0x13bc00089210d76 0x2662038c0790006 0x39c07f8d030b66))) (q (q (w 0x4038830104da 0x1c604a8079000a 0x44908b691211 0x1640388079012b) (w 0x645b4881a80b3 0x164022801c80e3 0x266202cc00300f2 0x39c07f898500fa)) (q (w 0x19418080010522 0xd4013808d157a 0x1e402c800f0cbe 0x33448480050006) (w 0x200a01ac0590002 0x69c31b853d020a 0x24844c286bb0b4a 0x1427780870002)))))) (q (q (q (q (q (w 0xc03c8059006a 0x1f46b4834080fb 0x1640028035010e 0xe001807909de) (w 0xc0401240358152 0x1641e68003006a 0xe03c80050002 0xc002c0011329)) (q (w 0x9602088748007 0xd600180bd04fd 0x449080670005 0x1f8c27980b88083) (w 0x36dc39c877d0e76 0x10202cc04101ce 0x16401a4067954e 0x15201ac04106d2))) (q (q (w 0x1561808db70c92 0x184c6868a1b020d 0xc037863d09da 0x126a02cc03505ce) (w 0x1e606280c9166a 0x15403c833d10fd 0x39c31e8cd30c2e 0x104180800300de)) (q (w 0x10447b803500b2 0xd6001806f1806 0xc01a86b700cd 0x411c8978806b) (w 0x17a401289088083 0x34c02089970006 0x2472012c00101ce 0x942f98919180e)))) (q (q (q (w 0x9600185e901a6 0x17a44bc823900d9 0xd401281850006 0x363465140258002) (w 0x9400180011332 0x10600180eb004b 0x60c42881311005 0x69c0208997055e)) (q (w 0x1ae41768979130a 0xd40018921012a 0x15c0008025057e 0x4e441b40418002) (w 0x5b4012800302f2 0x16a02ac16d10ce 0x940018b690272 0x10c33c405780aa))) (q (q (w 0x2474433865102c6 0x10e001805500ae 0x116202ac6b71a85 0x2544bc40578d6e) (w 0x61402140598002 0x263c02a898280b7 0x21c416f887280ab 0x94317804100aa)) (q (w 0x10c0b5805b0006 0x9ac03f87e880ab 0x13bc3f88301013e 0x94438883700be) (w 0x1a9401a80690086 0x5dc598816b0006 0x16c021804100aa 0x260c02b8964806b))))) (q (q (q (q (w 0x5a433c87fa8087 0x21b40b1884909de 0x10c352845912ae 0x943178041006a) (w 0x2a4012c05b0006 0x2662020c0e9006b 0xc2f480010056 0xa015c65f006a)) (q (w 0x1fc201ac0b90146 0x10e05c80030216 0x5bc26986790fe5 0x28ac489886513ba) (w 0xac03888b90602 0xc35b823b0086 0x9402080b9006a 0x132c6be400f801e))) (q (q (w 0x22400d84e1004b 0x1adc00782051142 0xe02080b90006 0x222007c47101a1) (w 0x1aac4508205019e 0x28a431680488057 0xc0fa80358006 0xc0868da08083)) (q (w 0xc356823c8087 0xc00880528093 0x14e00080731212 0x53c0fd80b301c5) (w 0x394029823d070a 0x104001823b0022 0x382008c00303ea 0x264086815f0c4a)))) (q (q (q (w 0x274402140418006 0x3b4056404389ee 0x15600181cc80a7 0x10e00180990085) (w 0x7202bc0030025 0x19a411c806b0022 0x3542e940118002 0x16e001811e803b)) (q (w 0xa2029c00300a5 0xbba014c8370006 0xbc01080470062 0x197c66b86a10006) (w 0x37ac31680530022 0x8607780a906ce 0xbbc023802f002d 0x8403a8015007e))) (q (q (w 0x8ec0298deb0152 0x5400b40218006 0x25ac0018123154e 0x47a00ac0010042) (w 0x122404c8867061e 0x25e40b6822f0006 0x5e6f580010246 0x5c017cb5b00c9)) (q (w 0x5611d80150042 0x2644158e3d009d 0xc280833f0002 0x84a00bc0011026) (w 0x1ca010c00309de 0x5dc42840318002 0x2e4022877a807f 0x4008882b002e)))))))) (q (q (q (q (q (q (w 0x24c00e4053802a 0x13ec42888030132 0x25e471181770302 0xcfc008818d0002) (w 0x4600a80530006 0x44cc8d03015d 0x2a400089090022 0x340c045401181a6)) (q (w 0x54000801112f2 0x4c008c0011212 0x23a462940138006 0x4400980a91592) (w 0x4c02c40158006 0x4600882bf002a 0x9dc69b81b5008d 0x3f405f40138006))) (q (q (w 0xc06340158006 0x14e001812c803b 0x38a02cc00301c1 0xc04c405f8006) (w 0x1a600180ec80cf 0x4aa035c00301f5 0xc08d406d8006 0x1d6001814480e3)) (q (w 0x65203cc0030321 0xc0d0407d8006 0x21e00182e280ff 0x172044c0030241) (w 0xc0d8405d8006 0x24e00181c88117 0x1c8a04ac0030395 0xc0ef40998006)))) (q (q (q (w 0x27e00181e08137 0x1e4a056c00303e5 0xc0fd40af8006 0x2ce00182028163) (w 0x23a205dc003040d 0xc10940bd8006 0x30e00180e4817f 0x88201bc003006d)) (q (w 0xc04840c58006 0x31e001823c8123 0x1ea031c00300c5 0xc06c407b8006) (w 0x2be05788228007 0x25a064cb5b1039 0x24400e405d80ba 0x17400a401d80d2))) (q (q (w 0x17a00ac01100d6 0x11e45380470122 0x3d201ec03d012d 0x28a407a405d814a) (w 0x17633e805d0d7e 0x259c30e80a512cd 0x386a02ec67d00ba 0x40c11d803500aa)) (q (w 0x17411d8055006a 0x18b4025809a80bf 0x247401a801f0022 0x7e02e823b00be) (w 0xd608483e700a1 0x4424480671935 0xdc04a80470016 0x7c31680a70196))))) (q (q (q (q (w 0x35b40198d528017 0x4401a84890cfa 0xcc1f38d668067 0x2c06580350cfa) (w 0x2e11d801f1a9e 0x44005808700ed 0x532005c00112f2 0x7e059805501ae)) (q (w 0x7c4cb805515f1 0x1194016401f8002 0x326c04781130b36 0x19c04480bf00ea) (w 0x37400ec011003a 0x1bc32186170c32 0x1afc063402d8cbe 0x19f40168831010a))) (q (q (w 0x72016c01f0cbe 0x1bc05a86170c32 0xce4318920803b 0x7c000800b005a) (w 0x33400e8060805b 0x24404f401d8cbe 0x44321808b0c2e 0x11e510881a806b)) (q (w 0x288401a801d11f5 0x24840c2806f008e 0x1afc515401d8002 0x19f400e8035921e) (w 0x76016801f0cbe 0x10425085bd0079 0x19c00884f70086 0x215a00fc0110136)))) (q (q (q (w 0x7e00f817f0286 0x12404e80730019 0x7c41580110002 0x400e800b0166) (w 0x281c494400d830a 0x190a006c00d124e 0x1fc04b401f8126 0x7c016c6170462)) (q (w 0x4406186430116 0xf6510881b003f 0xd601e85890069 0xf62c4801f0581) (w 0xf441880c30dfd 0x61c19f804f0d1e 0x140433e83cd006a 0x3432f801d0016))) (q (q (w 0x5e00b800a803b 0x18400981870fe5 0x1ec008807d00ae 0x614006801d002e) (w 0x4e2c4801e801b 0x36000800d1241 0x2a00bc3670151 0x1c4230401d8062)) (q (w 0x1b3200fc0170d72 0x5c00f890f017a 0x4ea006c00d003a 0x26c2f140178022) (w 0x2484008800d0bd2 0x2be200ec0010166 0x17a400e89970136 0x760088001001a)))))) (q (q (q (q (q (w 0x191404680c71045 0xd6063882a803f 0x24a01ec001079a 0x31c32080c5005a) (w 0xf400f882b0186 0x2c01980110002 0x7432f86bf0002 0x2e33e800d0bd2)) (q (w 0x2c0008a2b1211 0x19f42f4865f0d7e 0x2a2005c00d003a 0x2e4005836701a6) (w 0x20840b288568017 0x221c602887b00c6 0x221c005400d8016 0x301401d809c803b))) (q (q (w 0x34005801d0002 0x74418400d8022 0x249a006c23b001a 0x8ec0648019110e) (w 0x492006c00b001a 0x20435e8037025e 0x7e0b5800c8033 0x4bc036801506c9)) (q (w 0x246c01b8019015a 0x2c35b867d003e 0x2c11b801d10de 0x340b1886e802b) (w 0x5600e80151096 0x2d6c49382fd0019 0x3600a89710016 0x18c00ac0c3026d)))) (q (q (q (w 0x16411980968033 0x1e431280038006 0x19c01b8bcd02ba 0xc0ae401d89de) (w 0xe312801100ce 0x2a00ec0110039 0x301c005401f8146 0x2c35b8001006a)) (q (w 0x3401888f6805b 0x74219400d805a 0x7c000800b1242 0x2c11b800d005a) (w 0x17a405d4005800a 0x62006c23b000a 0x17a4602800d013a 0x4411d8001000a))) (q (q (w 0x5ac006c0011056 0x5dc014800a8033 0x2c0178019001a 0x8e4005400d8476) (w 0x2ffc05588748033 0x14000882b008a 0x2c29287f1001a 0x3172006c019002e)) (q (w 0x67c1798e4d14b6 0x1894058838f00a6 0x13bc03380210942 0xfc002c00b000a) (w 0x643f8800d0002 0x3600b800b0a4a 0xe27780030041 0x10ca005c1ab0015))))) (q (q (q (q (w 0x2c0548985000a 0x160088001001a 0x22a001c0370005 0x4da005c005029e) (w 0x3600288350132 0x20d400680630015 0x18c321400b800a 0x1a840058629002a)) (q (w 0x614005c00b1a06 0x1e0028006801b 0x340b58d0310e1 0x26a2005c0070016) (w 0x360028983180e 0x87200ac00b00c9 0x30400a814f00b6 0x144c180050016))) (q (q (w 0x5c68b8014802f 0x2c68180c0802f 0x105a005c005002e 0x5400b80270106) (w 0x5c68180050016 0x259400989a88017 0x4e0058005106a 0x4d200ac23f12c1)) (q (w 0x4c2f980151b66 0xac2009c0131a06 0x3400280130be6 0x36cc006c00512ca) (w 0x2dc0098039002b 0x61408e4017801a 0x5e009801712ae 0x4e009801505f9)))) (q (q (q (w 0x3400980a10445 0x6c0124013802e 0x2284102800f0ee6 0x344b086ab0056) (w 0x1a006c013002e 0x18a40a34007847e 0x26a400683cd0002 0x140058011000e)) (q (w 0x3600280c0800f 0x431486a70011 0x216a004c00b0022 0x1441a80450046) (w 0x46353804c801f 0x3e06d80af001e 0x4e0078b37030a 0x2cc200ac00912c9))) (q (q (w 0x4c0078011000a 0x1c2f48013002a 0x244cc400f800a 0xf3406d80050002) (w 0x600385e9001e 0x2c495800310b5 0x40324003800a 0x42b2800c800f)) (q (w 0x1c0a7805b10b6 0x345c0034009800a 0xc1ef800c800f 0x1400080070012) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h51 h52 h58 h59 h64 h79 h92 h106 h108 h122 h124 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3910,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u92 92),(R u101 Z1892 101),Z2908⟩,⟨⟨Z184,Z3981,Z184,Z184⟩,Z1223,Z2061,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z525,Z4053,Z525,Z525⟩,Z1513,Z2388,Z3488⟩,⟨⟨(R u16 Z794 16),Z4139,(R u16 Z794 16),(R u16 Z794 16)⟩,(R u37 (R u1 Z1672 1) 37),Z2686,Z3742⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z395,Z3999,Z395,Z395⟩,(R u121 Z1274 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3293⟩,⟨⟨(R Z564 u79 79),(R Z4072 u51 51),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1539,(R Z2432 u79 79),Z3525⟩,⟨⟨Z894,Z4159,Z894,Z894⟩,Z1754,(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,(R u101 Z2304 101),Z3317⟩,⟨⟨Z654,Z4091,Z654,Z654⟩,Z1562,(R Z2511 u51 51),Z3603⟩,⟨Z932,Z1809,Z2797,Z3854⟩⟩,⟨⟨⟨Z157,(R Z3963 u79 79),Z157,Z157⟩,Z1189,Z2031,Z3178⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,(R u85 Z1478 85),(R u106 Z2356 106),Z3401⟩,⟨⟨Z750,Z4110,Z750,Z750⟩,(R Z1600 u79 79),Z2626,Z3654⟩,⟨Z983,Z1851,Z2850,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1045 21),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z188,Z3985,Z188,Z188⟩,Z1227,(R u121 (R u106 Z2093 106) 121),(R Z3237 u59 59)⟩,⟨⟨Z532,(R Z4058 u51 51),Z532,Z532⟩,Z1519,Z2395,Z3505⟩,⟨⟨(R u16 Z798 16),Z4143,(R u16 Z798 16),(R u16 Z798 16)⟩,(R u101 (R u65 Z1698 65) 101),(R u124 Z2690 124),Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R Z404 u80 80),(R Z4003 u51 51),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R u124 Z3297 124)⟩,⟨⟨(R u16 Z576 16),Z4077,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1543,(R (R Z2456 u44 44) u64 64),Z3566⟩,⟨⟨Z899,Z4164,Z899,Z899⟩,Z1761,Z2766,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R u101 Z1997 101),(R u57 Z3106 57)⟩,⟨⟨Z471,Z4021,Z471,Z471⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3322⟩,⟨⟨(R Z669 u69 69),Z4095,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1569,Z2560,Z3614⟩,⟨Z941,Z1814,Z2806,Z3873⟩⟩,⟨⟨⟨Z161,(R Z3967 u79 79),Z161,Z161⟩,Z1198,Z2046,(R Z3183 u58 58)⟩,⟨⟨(R u106 Z503 106),Z4040,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1487 85),(R u106 Z2362 106),Z3424⟩,⟨⟨(R u16 Z782 16),Z4125,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u16 Z1609 16),Z2642,Z3661⟩,⟨Z990,(R Z1865 u108 108),Z2859,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3919 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z288,Z3989,Z288,Z288⟩,(R u57 Z1239 57),(R u121 Z2106 121),Z3258⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,Z1527,Z2409,Z3512⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4148 u51 51),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1724,Z2700,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1319,Z2214,(R u124 Z3303 124)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4083,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,Z1547,Z2475,Z3572⟩,⟨Z920,(R Z1788 u51 51),Z2776,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3954 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),Z2009,(R u57 Z3118 57)⟩,⟨⟨Z488,Z4026,Z488,Z488⟩,(R Z1389 u92 92),Z2325,Z3328⟩,⟨⟨(R u16 Z687 16),Z4101,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1577,(R (R Z2567 u52 52) u58 58),Z3632⟩,⟨Z967,(R (R Z1839 u44 44) u52 52),(R Z2832 u51 51),Z3877⟩⟩,⟨⟨⟨Z174,(R Z3972 u79 79),Z174,Z174⟩,Z1202,Z2051,Z3200⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,Z1496,Z2370,Z3436⟩,⟨⟨(R u16 Z786 16),Z4129,(R u16 Z786 16),(R u16 Z786 16)⟩,(R (R Z1653 u80 80) u92 92),Z2646,Z3670⟩,⟨(R Z1012 u52 52),(R Z1869 u108 108),(R (R Z2881 u52 52) u64 64),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨Z333,Z3993,Z333,Z333⟩,(R u57 Z1251 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3262⟩,⟨⟨Z554,Z4067,Z554,Z554⟩,Z1533,Z2416,Z3519⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4153 u51 51),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u106 Z1749 106),(R u37 (R u21 Z2720 21) 37),Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1338 u92 92) u122 122),(R Z2220 u108 108),(R u124 Z3308 124)⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,Z1557,(R Z2485 u80 80),Z3578⟩,⟨Z926,Z1799,Z2792,Z3833⟩⟩,⟨⟨⟨Z150,Z3959,Z150,Z150⟩,(R u85 Z1169 85),Z2023,(R u121 Z3143 121)⟩,⟨⟨(R u106 Z495 106),Z4030,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1393,Z2343,Z3339⟩,⟨⟨(R Z720 u80 80),Z4106,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1586,(R Z2588 u122 122),Z3649⟩,⟨Z979,(R (R Z1843 u44 44) u52 52),Z2840,Z3881⟩⟩,⟨⟨⟨Z178,(R Z3976 u79 79),Z178,Z178⟩,Z1217,Z2056,(R Z3209 u122 122)⟩,⟨⟨Z519,Z4049,Z519,Z519⟩,Z1507,Z2379,Z3449⟩,⟨⟨(R u16 Z790 16),(R Z4134 u51 51),(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R Z1657 u80 80) u92 92),(R u124 Z2681 124),Z3719⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),Z2893,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3911 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1040 u92 92),(R u101 Z1894 101),Z2910⟩,⟨⟨Z185,Z3982,Z185,Z185⟩,Z1224,Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,Z1515,Z2389,Z3491⟩,⟨⟨(R u16 Z795 16),Z4140,(R u16 Z795 16),(R u16 Z795 16)⟩,(R u37 (R u1 Z1677 1) 37),(R u124 Z2687 124),Z3745⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨(R Z400 u80 80),Z4000,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1277 121),Z2170,Z3294⟩,⟨⟨Z565,Z4073,Z565,Z565⟩,Z1540,(R Z2434 u79 79),Z3540⟩,⟨⟨Z896,Z4160,Z896,Z896⟩,(R u106 Z1755 106),Z2753,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3946,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),Z3318⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4092,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1563,(R u121 Z2516 121),Z3610⟩,⟨Z933,Z1810,Z2802,Z3861⟩⟩,⟨⟨⟨Z158,(R Z3964 u79 79),Z158,Z158⟩,Z1191,Z2042,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4036,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1481 85),Z2358,Z3403⟩,⟨⟨(R u16 Z778 16),Z4112,(R u16 Z778 16),(R u16 Z778 16)⟩,(R Z1603 u79 79),Z2627,Z3656⟩,⟨Z985,Z1854,Z2851,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z190,Z3986,Z190,Z190⟩,Z1228,(R u121 (R u106 Z2096 106) 121),Z3241⟩,⟨⟨Z533,Z4059,Z533,Z533⟩,Z1520,Z2398,Z3508⟩,⟨⟨(R u16 Z801 16),Z4144,(R u16 Z801 16),(R u16 Z801 16)⟩,(R u101 (R u65 Z1703 65) 101),(R u124 Z2691 124),Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3933 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z405 u80 80),(R Z4004 u51 51),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3298⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4078,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1544,Z2463,Z3568⟩,⟨⟨Z901,Z4167,Z901,Z901⟩,Z1765,Z2767,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u57 Z3111 57)⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,Z1378,(R u101 Z2317 101),Z3325⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4096,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1571,(R (R Z2562 u52 52) u58 58),Z3615⟩,⟨Z944,Z1817,Z2814,Z3874⟩⟩,⟨⟨⟨Z163,(R Z3968 u79 79),Z163,Z163⟩,Z1199,Z2048,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4041,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1488 85),(R u106 Z2366 106),Z3428⟩,⟨⟨(R u16 Z783 16),(R Z4126 u51 51),(R u16 Z783 16),(R u16 Z783 16)⟩,(R (R Z1628 u28 28) u64 64),Z2643,Z3663⟩,⟨Z995,(R Z1866 u108 108),Z2863,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨(R Z296 u69 69),Z3990,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),(R u106 Z2148 106),Z3259⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,Z1529,Z2411,Z3514⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4149 u51 51),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1728,(R u37 (R u21 Z2710 21) 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1331,(R Z2217 u108 108),Z3304⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4084,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1550,(R Z2482 u108 108),Z3574⟩,⟨Z922,Z1796,Z2778,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2011,(R u121 Z3132 121)⟩,⟨⟨(R u106 Z489 106),(R Z4027 u51 51),(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1390 u92 92),Z2329,Z3331⟩,⟨⟨Z707,Z4102,Z707,Z707⟩,Z1580,Z2579,Z3635⟩,⟨Z968,(R Z1840 u44 44),Z2837,Z3878⟩⟩,⟨⟨⟨Z175,(R Z3973 u79 79),Z175,Z175⟩,Z1213,Z2052,(R Z3205 u122 122)⟩,⟨⟨Z515,Z4045,Z515,Z515⟩,Z1500,(R u106 Z2372 106),Z3437⟩,⟨⟨(R u16 Z787 16),Z4131,(R u16 Z787 16),(R u16 Z787 16)⟩,(R Z1654 u92 92),(R u124 Z2675 124),Z3680⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z1870 u108 108),(R (R Z2884 u52 52) u64 64),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z336,Z3994,Z336,Z336⟩,(R u121 Z1265 121),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3263⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,Z1536,Z2420,Z3521⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4154,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1750,(R u101 (R u85 Z2736 85) 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3942,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z1983,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z446 65),Z4014,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1339 u122 122),(R Z2221 u108 108),(R u124 Z3309 124)⟩,⟨⟨(R Z642 u5 5),Z4088,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1558,(R (R Z2486 u80 80) u108 108),Z3579⟩,⟨Z927,Z1800,Z2793,Z3835⟩⟩,⟨⟨⟨Z151,Z3960,Z151,Z151⟩,(R u85 Z1170 85),Z2028,(R u121 Z3144 121)⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u21 Z1449 21),Z2345,Z3341⟩,⟨⟨(R Z721 u80 80),(R Z4107 u51 51),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1588,(R Z2589 u122 122),Z3651⟩,⟨Z980,(R (R Z1844 u44 44) u52 52),Z2841,Z3882⟩⟩,⟨⟨⟨Z181,(R Z3977 u79 79),Z181,Z181⟩,Z1219,Z2057,(R Z3210 u122 122)⟩,⟨⟨Z520,Z4050,Z520,Z520⟩,Z1510,Z2382,Z3465⟩,⟨⟨(R u16 Z791 16),Z4135,(R u16 Z791 16),(R u16 Z791 16)⟩,(R (R Z1658 u80 80) u92 92),(R u124 Z2682 124),Z3721⟩,⟨Z1027,(R u101 Z1889 101),Z2899,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3912,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1041 u92 92),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z186,Z3983,Z186,Z186⟩,Z1225,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z530,Z4056,Z530,Z530⟩,Z1516,Z2392,Z3500⟩,⟨⟨(R u16 Z796 16),(R Z4141 u51 51),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨(R Z401 u80 80),Z4001,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1288,(R (R Z2191 u44 44) u59 59),(R u124 Z3295 124)⟩,⟨⟨(R u16 Z566 16),Z4074,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1541,Z2435,Z3563⟩,⟨⟨Z897,Z4161,Z897,Z897⟩,(R u106 Z1756 106),Z2764,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),Z3319⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4093,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1565,Z2537,Z3611⟩,⟨Z934,Z1811,Z2803,Z3866⟩⟩,⟨⟨⟨Z159,(R Z3965 u79 79),Z159,Z159⟩,Z1195,Z2043,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4037,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1482 85),Z2359,Z3412⟩,⟨⟨(R u16 Z780 16),Z4113,(R u16 Z780 16),(R u16 Z780 16)⟩,(R Z1605 u79 79),Z2630,Z3658⟩,⟨Z988,Z1856,Z2855,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1053 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z284,Z3987,Z284,Z284⟩,Z1230,(R u121 (R u106 Z2100 106) 121),Z3245⟩,⟨⟨Z534,Z4060,Z534,Z534⟩,Z1521,Z2399,Z3509⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),(R u124 Z2693 124),Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u1 Z408 1),Z4005,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),(R Z2196 u59 59),(R u124 Z3301 124)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4079,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1545,Z2464,Z3569⟩,⟨Z903,Z1770,Z2768,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R u57 Z3112 57)⟩,⟨⟨(R Z481 u42 42),Z4024,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1384,(R u101 Z2320 101),Z3326⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,Z1572,(R (R Z2563 u52 52) u58 58),Z3619⟩,⟨(R Z959 u51 51),Z1818,Z2815,Z3875⟩⟩,⟨⟨⟨Z172,(R Z3969 u79 79),Z172,Z172⟩,Z1200,Z2049,Z3192⟩,⟨⟨(R u106 Z505 106),Z4042,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1490 85),(R u106 Z2367 106),Z3432⟩,⟨⟨(R u16 Z784 16),Z4127,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1636,Z2644,Z3665⟩,⟨(R Z1010 u28 28),Z1867,Z2875,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨(R Z298 u69 69),Z3991,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),(R u106 Z2152 106),Z3260⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,Z1530,Z2413,Z3515⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4150 u51 51),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1734 u42 42),(R u37 (R u21 Z2716 21) 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3939,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z440 65),Z4009,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1336 u92 92) u122 122),(R Z2218 u108 108),Z3305⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4085,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,Z1553,(R (R Z2483 u80 80) u108 108),Z3575⟩,⟨Z923,Z1797,Z2790,Z3831⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u85 Z1167 85),Z2016,(R u121 Z3137 121)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,(R Z1391 u92 92),Z2332,Z3333⟩,⟨⟨(R Z718 u80 80),Z4104,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1583,Z2580,Z3637⟩,⟨Z970,(R Z1841 u52 52),Z2838,Z3879⟩⟩,⟨⟨⟨Z176,(R (R Z3974 u51 51) u79 79),Z176,Z176⟩,Z1215,Z2054,(R Z3206 u122 122)⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,Z1501,(R u106 Z2373 106),Z3445⟩,⟨⟨(R u16 Z788 16),Z4132,(R u16 Z788 16),(R u16 Z788 16)⟩,(R (R Z1655 u80 80) u92 92),(R u124 Z2678 124),Z3716⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1876 37),(R (R Z2885 u52 52) u64 64),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3925,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3997,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u124 Z3291 124)⟩,⟨⟨(R Z559 u79 79),Z4070,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1537,Z2425,Z3522⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4155,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u101 Z1985 101),(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨(R u65 Z447 65),Z4015,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),Z3310⟩,⟨⟨(R Z643 u5 5),(R Z4089 u51 51),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1559,(R (R Z2487 u80 80) u108 108),Z3598⟩,⟨Z929,Z1801,Z2794,Z3839⟩⟩,⟨⟨⟨Z155,(R Z3961 u79 79),Z155,Z155⟩,Z1182,Z2029,Z3155⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u21 Z1452 21),Z2349,Z3357⟩,⟨⟨(R Z723 u80 80),Z4108,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1592,(R Z2591 u122 122),Z3652⟩,⟨Z981,Z1845,Z2842,Z3883⟩⟩,⟨⟨⟨Z182,(R Z3979 u79 79),Z182,Z182⟩,Z1220,Z2058,Z3211⟩,⟨⟨Z521,Z4051,Z521,Z521⟩,Z1511,Z2385,Z3470⟩,⟨⟨(R u16 Z792 16),Z4136,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1659,(R u124 Z2684 124),Z3722⟩,⟨Z1031,(R u101 Z1890 101),Z2905,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z187,Z3984,Z187,Z187⟩,Z1226,(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,Z1518,Z2394,Z3501⟩,⟨⟨(R u16 Z797 16),Z4142,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u101 (R u65 Z1692 65) 101),Z2689,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z403 u80 80),Z4002,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),(R u124 Z3296 124)⟩,⟨⟨(R u16 Z570 16),Z4075,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1542,(R u16 Z2439 16),Z3564⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,(R u106 Z1758 106),Z2765,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1145 21),(R u101 Z1996 101),Z3105⟩,⟨⟨Z462,Z4020,Z462,Z462⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),Z3321⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4094,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1566,Z2541,Z3613⟩,⟨Z936,Z1813,Z2804,Z3868⟩⟩,⟨⟨⟨Z160,(R Z3966 u79 79),Z160,Z160⟩,Z1197,Z2045,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z502,Z4038,Z502,Z502⟩,(R u85 Z1484 85),(R u106 Z2361 106),Z3417⟩,⟨⟨(R u16 Z781 16),Z4124,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1606,Z2641,Z3660⟩,⟨Z989,Z1860,Z2856,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z287,Z3988,Z287,Z287⟩,Z1235,(R u121 Z2102 121),Z3247⟩,⟨⟨Z541,Z4061,Z541,Z541⟩,Z1525,Z2401,Z3510⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4147,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,Z2696,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),Z1958,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z429,Z4006,Z429,Z429⟩,(R (R Z1314 u28 28) u58 58),Z2213,(R u124 Z3302 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4080,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1546,Z2469,Z3570⟩,⟨Z906,Z1774,Z2770,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1158 85),(R u101 Z2000 101),(R u57 Z3117 57)⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,(R Z1388 u92 92),(R u101 Z2322 101),Z3327⟩,⟨⟨(R u16 Z684 16),Z4100,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1574,(R (R Z2565 u52 52) u58 58),Z3620⟩,⟨(R Z962 u51 51),Z1825,(R Z2829 u51 51),Z3876⟩⟩,⟨⟨⟨Z173,(R Z3971 u79 79),Z173,Z173⟩,Z1201,Z2050,Z3198⟩,⟨⟨Z506,(R Z4043 u51 51),Z506,Z506⟩,(R u85 Z1493 85),(R u106 Z2368 106),Z3433⟩,⟨⟨(R u16 Z785 16),Z4128,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1647,Z2645,Z3668⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1868 u108 108),(R (R Z2880 u52 52) u64 64),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨(R Z322 u5 5),Z3992,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u57 Z1248 57),(R u106 Z2161 106),Z3261⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,Z1532,Z2414,Z3517⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4152 u51 51),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1737 u42 42),(R u37 (R u21 Z2719 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3940 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z441 65),Z4010,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1337 u92 92) u122 122),(R Z2219 u108 108),(R u124 Z3307 124)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4086,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1554,(R (R Z2484 u80 80) u108 108),Z3577⟩,⟨Z924,Z1798,Z2791,Z3832⟩⟩,⟨⟨⟨Z149,Z3957,Z149,Z149⟩,(R u85 Z1168 85),Z2017,(R u121 Z3138 121)⟩,⟨⟨(R u106 Z492 106),Z4029,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1392 u92 92),Z2339,Z3337⟩,⟨⟨(R Z719 u80 80),Z4105,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1584,Z2583,Z3641⟩,⟨Z971,(R (R Z1842 u44 44) u52 52),Z2839,Z3880⟩⟩,⟨⟨⟨Z177,(R Z3975 u79 79),Z177,Z177⟩,Z1216,Z2055,(R Z3207 u122 122)⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,Z1504,(R u106 Z2374 106),Z3447⟩,⟨⟨(R u16 Z789 16),Z4133,(R u16 Z789 16),(R u16 Z789 16)⟩,(R Z1656 u80 80),Z2679,Z3718⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1885 37),Z2887,Z3904⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨(R u16 Z358 16),Z3998,(R u16 Z358 16),(R u16 Z358 16)⟩,(R u121 Z1271 121),(R (R u106 Z2168 106) u122 122),Z3292⟩,⟨⟨(R Z560 u79 79),Z4071,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1538,(R Z2430 u79 79),Z3524⟩,⟨⟨Z883,Z4158,Z883,Z883⟩,(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u37 Z2291 37),Z3314⟩,⟨⟨Z650,(R Z4090 u51 51),Z650,Z650⟩,Z1560,Z2488,Z3602⟩,⟨Z930,Z1808,Z2796,Z3840⟩⟩,⟨⟨⟨Z156,(R Z3962 u79 79),Z156,Z156⟩,Z1187,Z2030,Z3158⟩,⟨⟨(R u106 Z498 106),Z4034,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1475 85),(R Z2351 u42 42),Z3385⟩,⟨⟨Z740,Z4109,Z740,Z740⟩,Z1597,(R Z2593 u122 122),Z3653⟩,⟨Z982,Z1848,Z2849,Z3884⟩⟩,⟨⟨⟨Z183,(R Z3980 u79 79),Z183,Z183⟩,Z1222,Z2060,Z3231⟩,⟨⟨Z522,Z4052,Z522,Z522⟩,Z1512,Z2387,Z3471⟩,⟨⟨(R u16 Z793 16),Z4137,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u37 (R u1 Z1666 1) 37),Z2685,Z3724⟩,⟨(R Z1036 u92 92),(R u101 Z1891 101),Z2906,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
