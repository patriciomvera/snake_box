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
private def s2743053 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 6107586579) (lf 3350935)) (node (lf 110511187435657) (lf 103366241173652) (lf 140202833862871) (lf 3195211)) (node (lf 118209782161559) (lf 140200686117051) (lf 62129722662989) (lf 131951059927056)) (node (lf 55528894275589) (lf 128106595131529) (lf 17114783927) (lf 13423108168))) (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 52232641470487) (lf 3293467)) (node (lf 936845489248239752) (lf 1107989974220062870) (lf 140752589668572) (lf 3440993)) (node (lf 10404369013426501156891) (lf 140750441922748) (lf 1957999) (lf 10201423896)) (node (lf 30239321546759) (lf 5436448837) (lf 17114816699) (lf 100066832859176))) (node (node (node (lf 4764917767) (lf 17047617648) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 16846151899) (lf 3309867)) (node (lf 86321931657363) (lf 35738221977645) (lf 130307497435301) (lf 3375473)) (node (lf 6509813789) (lf 11953832472922519257092) (lf 141303419347177) (lf 123155772080156)) (node (lf 1333091880732508168) (lf 14966989007) (lf 141304358756543) (lf 12214362166))) (node (node (lf 22541666230281) (lf 3959873587) (lf 15101304989) (lf 3350935)) (node (lf 1237015) (lf 106115557073053) (lf 128108474212521) (lf 3416479)) (node (lf 6510092305) (lf 5839052807) (lf 679987) (lf 876574)) (node (lf 1532077) (lf 132505178595529) (lf 17249050849) (lf 15772155968)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 14698602707) (lf 3547567)) (node (lf 7379454313395251101828) (lf 1499191) (lf 1008928926708973774) (lf 3359063)) (node (lf 963853893275631750) (lf 140200551866551) (lf 68726792429645) (lf 10200793112)) (node (lf 99517145063557) (lf 1044945627757707400) (lf 17181884648) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 35737416605737) (lf 1540278906820018198) (lf 3227943)) (node (lf 10403094675) (lf 12819341499) (lf 1859683) (lf 3375461)) (node (lf 119859250946194) (lf 565315) (lf 140203907735727) (lf 17046896664)) (node (lf 3691307015) (lf 7315497029) (lf 1711436586065690716) (lf 109962437656616))) (node (node (lf 10134610055) (lf 106114751766673) (lf 1810525) (lf 3391797)) (node (lf 10537312403) (lf 68723570810925) (lf 1062975421309026468) (lf 3482023)) (node (lf 4362330129) (lf 15369576645) (lf 141303419117745) (lf 286750)) (node (lf 128104447402121) (lf 13893165199) (lf 9445881521099197104318) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 12148170899) (lf 16980353181) (lf 3547567)) (node (lf 47830836387863) (lf 139100905971885) (lf 15638012073) (lf 3539325)) (node (lf 811043) (lf 927851487757353094) (lf 2023635) (lf 2080798)) (node (lf 1417261) (lf 123709085556937) (lf 17248952545) (lf 13422362691)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14832672917) (lf 3490067)) (node (lf 918828892453707908) (lf 1396146124410372118) (lf 6510338129) (lf 3490135)) (node (lf 1677893641) (lf 1144019321196298414) (lf 132507057823917) (lf 98966247473176)) (node (lf 125906229436549) (lf 1695949) (lf 2056315) (lf 1925283))) (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 62126769446953) (lf 1108007568553951430) (lf 3424553)) (node (lf 14161207443) (lf 12819325107) (lf 59930162274341) (lf 3506533)) (node (lf 990878240020267148) (lf 1614019) (lf 1974385) (lf 92369446043676)) (node (lf 100616656707719) (lf 14832738501) (lf 141304224522429) (lf 105565196386356))) (node (node (lf 13355901063) (lf 132504104607913) (lf 12839366271999406604316) (lf 3522869)) (node (lf 99516071190661) (lf 106115557187741) (lf 196819964149798) (lf 3391859)) (node (lf 4362313753) (lf 15369543813) (lf 9445818464107209818288) (lf 12214255646)) (node (lf 792726454291169416) (lf 1712209) (lf 141304359002353) (lf 17047142454))) (node (node (lf 110511187370119) (lf 1387141674136125476) (lf 53332690001999) (lf 3342661)) (node (lf 47832446984211) (lf 9298023808194401632412) (lf 876643) (lf 9663922192)) (node (lf 1859747) (lf 1477224663142154308) (lf 1859795) (lf 12080930868)) (node (lf 4094009381) (lf 132506252353737) (lf 9482770506746634698944) (lf 15033172035)))) (node (node (node (node (lf 1409359877) (lf 15772336214) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 120960373522580) (lf 3375385)) (node (lf 792713258540826760) (lf 855784546461073558) (lf 141302345490641) (lf 3244383)) (node (lf 84122707067016) (lf 1441187619047702576) (lf 139104127393965) (lf 13087473688)) (node (lf 8412526040113556504708) (lf 1794255) (lf 17114833147) (lf 16912769148))) (node (node (node (lf 1543577607) (lf 16912449643) (lf 1543577607) (lf 1543577607)) (lf 91882494649641645491191824) (lf 1108007568553853078) (lf 3162411)) (node (lf 29139004497941) (lf 35738222026805) (lf 1603340847750348836) (lf 3457383)) (node (lf 6375858207) (lf 1613893) (lf 1657386792661942320) (lf 10469531676)) (node (lf 1384489) (lf 6376005711) (lf 1153060609606779068) (lf 123157382692916))) (node (node (lf 40133852209159) (lf 1466419) (lf 16980353243) (lf 3506487)) (node (lf 10537312389) (lf 139100906021021) (lf 132506789388489) (lf 3187075)) (node (lf 6510092317) (lf 5302198343) (lf 1007699) (lf 13422362654)) (node (lf 1044931881915957384) (lf 62128917192777) (lf 17249067233) (lf 117660629778496))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 12913153249393756454942) (lf 3457353)) (node (lf 100615582834835) (lf 35738356211743) (lf 1925347) (lf 9664225296)) (node (lf 29139809902597) (lf 1477224663142137864) (lf 2089207) (lf 12886237248)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 3227907) (lf 1597547))))) (node (node (node (node (node (lf 1106053) (lf 2080835) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 1761491) (lf 3416479)) (node (lf 110512261177481) (lf 99517749035156) (lf 140202833862863) (lf 3244363)) (node (lf 118209782145171) (lf 106115691372719) (lf 62129722662957) (lf 138548129792016)) (node (lf 88255274378863047984037892) (lf 1044949476249747652) (lf 16577650871) (lf 14362001443))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 47834326425623) (lf 3195173)) (node (lf 1543675923) (lf 9076653868811560468630) (lf 1153045214564942032) (lf 3473761)) (node (lf 120407060603027) (lf 140750441922736) (lf 7584211023) (lf 15771828248)) (node (lf 3691323431) (lf 6241787981) (lf 9372081034554964132026) (lf 105564391079976))) (node (node (node (lf 10134560903) (lf 17047715964) (lf 10134560903) (lf 10134560903)) (lf 132504104607919) (lf 14967070875) (lf 3178801)) (node (lf 99516071190675) (lf 35738221977629) (lf 1062977070778040516) (lf 3408241)) (node (lf 2080579601) (lf 11953940561512599404548) (lf 132507057856689) (lf 125354795368476)) (node (lf 1333091880732491784) (lf 16040730831) (lf 9445881521099734106334) (lf 13087719478))) (node (node (lf 40134926016521) (lf 3691405331) (lf 123709890863261) (lf 3375425)) (node (lf 30238247673875) (lf 139101174472877) (lf 16175145161) (lf 3441021)) (node (lf 303139) (lf 118211393167559) (lf 1666398938913718322) (lf 1925150)) (node (lf 1532079) (lf 114912858284177) (lf 17249050817) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 14430134419) (lf 3383707)) (node (lf 86321394720901) (lf 34638307581975) (lf 1144037465621479630) (lf 3408215)) (node (lf 963870385950048390) (lf 140200551833775) (lf 68726792429613) (lf 10200834072)) (node (lf 125906229469349) (lf 1044949476249747592) (lf 2097398) (lf 15301640227))) (node (node (node (lf 13221568645) (lf 17047486560) (lf 13221568645) (lf 13221568645)) (lf 62125695672361) (lf 1540282755446259734) (lf 3309863)) (node (lf 12013707411) (lf 12685107379) (lf 827491) (lf 3391845)) (node (lf 1286173) (lf 581699) (lf 132507191861423) (lf 10469228572)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 1711436586065690684) (lf 123156577386536))) (node (node (lf 11208351879) (lf 132504104607917) (lf 68725987057755) (lf 3424565)) (node (lf 12147925139) (lf 68723570810909) (lf 1062977070777794724) (lf 3506545)) (node (lf 6509813777) (lf 13490495621) (lf 9445818464107210014928) (lf 1335326)) (node (lf 97318121808009) (lf 16040845519) (lf 9445881518900173848766) (lf 125356540198966))) (node (node (lf 92918464454791) (lf 12282388627) (lf 9298167940976811278492) (lf 3178821)) (node (lf 30238247673863) (lf 139100905971869) (lf 1080992018976014504) (lf 3383707)) (node (lf 1351843) (lf 963883583311200390) (lf 2023603) (lf 11274616867)) (node (lf 3288703013) (lf 132505178579145) (lf 17248952513) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 17047289928) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 14765670596) (lf 3522835)) (node (lf 113811198713999) (lf 1396149973036613654) (lf 6510321745) (lf 3539287)) (node (lf 1261021641035644936) (lf 1581121) (lf 139104396091597) (lf 100065759117336)) (node (lf 6641602578041397330052) (lf 1679555) (lf 8389615707) (lf 16107044899))) (node (node (node (lf 13221666949) (lf 17047519332) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 999917328870719638) (lf 3457321)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 1603340847750594628) (lf 3539301)) (node (lf 990895282651873420) (lf 1630403) (lf 62129856946257) (lf 98966515908636)) (node (lf 100617059360903) (lf 15906480325) (lf 139104127525053) (lf 12080144436))) (node (node (lf 13356032135) (lf 132503030800529) (lf 15101305051) (lf 3359031)) (node (lf 10268876933) (lf 139101174472891) (lf 196819158614054) (lf 3539315)) (node (lf 6509797401) (lf 8412634141899923931268) (lf 9445818464106941382832) (lf 12885426206)) (node (lf 1044931881915957412) (lf 62127843434569) (lf 141304359002337) (lf 12885450816))) (node (node (lf 110512261111943) (lf 1387141674136125460) (lf 53332690001951) (lf 3375433)) (node (lf 47832447049751) (lf 1564735) (lf 1007723) (lf 10939924496)) (node (lf 1351717) (lf 12101424440460528091144) (lf 1859763) (lf 12214255651)) (node (lf 7315234853) (lf 123709085524113) (lf 3162371) (lf 15033983072)))) (node (node (node (node (lf 2483101701) (lf 131955757547606) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 14765555860) (lf 3408153)) (node (lf 936828446616682632) (lf 1107989974220161190) (lf 141302345474257) (lf 3318163)) (node (lf 10268885128) (lf 141300197728433) (lf 8855504637150434525356) (lf 109961363914776)) (node (lf 1368103) (lf 1794243) (lf 16980599003) (lf 2080803))) (node (node (node (lf 2617319431) (lf 2080875) (lf 2617319431) (lf 2617319431)) (lf 106114751783081) (lf 6376104027) (lf 3195179)) (node (lf 29138736029701) (lf 68723839311931) (lf 130307766132933) (lf 3506535)) (node (lf 2080612377) (lf 55530505183301) (lf 1657386792527724592) (lf 13087506460)) (node (lf 26940786663461) (lf 7449731143) (lf 1139548160517701820) (lf 12080472116))) (node (node (lf 40134925950983) (lf 3691421747) (lf 14832853149) (lf 3522871)) (node (lf 12147990677) (lf 106115557138605) (lf 132506789388457) (lf 3219847)) (node (lf 4362280977) (lf 5839069255) (lf 1007667) (lf 14362001438)) (node (lf 1044931881915941000) (lf 62127843385361) (lf 17249067201) (lf 123158187999296))) (node (node (lf 110511187370117) (lf 103915996995749) (lf 123710025195735) (lf 3490121)) (node (lf 118207768879251) (lf 34638576148511) (lf 2056427) (lf 13087408144)) (node (lf 55528894308389) (lf 114912455614601) (lf 2023639) (lf 1335363)) (node (lf 15906250925) (lf 1728595) (lf 3252619) (lf 16107044931))))) (node (node (node (node (node (lf 1204357) (lf 2080963) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 1794259) (lf 3482023)) (node (lf 110512261243017) (lf 846776247694688404) (lf 140202699612375) (lf 3293515)) (node (lf 118209782145159) (lf 140200686117047) (lf 68727060930637) (lf 17046831120)) (node (lf 99517413531813) (lf 936859236700815496) (lf 17249001705) (lf 14362632278))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 62125695688745) (lf 1540282755446358086) (lf 3227941)) (node (lf 82814444134824463330082835) (lf 4228358203) (lf 140752589668560) (lf 3514795)) (node (lf 120409073885339) (lf 140750441906352) (lf 7584210991) (lf 131951596797976)) (node (lf 2751782919) (lf 7315529805) (lf 2072701) (lf 11274838056))) (node (node (lf 11208302727) (lf 106114751766697) (lf 16846119067) (lf 3211569)) (node (lf 10268876947) (lf 68723839311925) (lf 1062977070778040484) (lf 3441009)) (node (lf 4362330137) (lf 13758963909) (lf 141303419347153) (lf 138548935098396)) (node (lf 92919941079177) (lf 14966972615) (lf 9445881521099734106302) (lf 109963377180726))) (node (node (lf 40134926082057) (lf 12282405043) (lf 16980353229) (lf 3440961)) (node (lf 47830433718291) (lf 139101174472861) (lf 16175145129) (lf 3473789)) (node (lf 319523) (lf 113812943986823) (lf 2056439) (lf 16107044894)) (node (lf 1532067) (lf 132506252353743) (lf 141304224686305) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 13422649416) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 14698569875) (lf 3211529)) (node (lf 95118293082253) (lf 1396149973036711974) (lf 1843297) (lf 3424599)) (node (lf 1253401) (lf 864796144299327662) (lf 139104396091621) (lf 10939990040)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 2015464) (lf 15302156388))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 62126769446957) (lf 12617996332616565440534) (lf 3375401)) (node (lf 14161191059) (lf 12685107355) (lf 1053967672365564066) (lf 3424613)) (node (lf 121508719730837) (lf 680003) (lf 1080995317913600174) (lf 10469269532)) (node (lf 100617059377319) (lf 14832771277) (lf 1711436586065559612) (lf 17047027752))) (node (node (lf 13355835527) (lf 132503030833297) (lf 68725987057741) (lf 3473717)) (node (lf 86321931657349) (lf 95507501207548606221221916) (lf 7449665575) (lf 3539313)) (node (lf 6510092319) (lf 125907571875973) (lf 9445818464107210014896) (lf 11274616862)) (node (lf 128104984289445) (lf 14966972559) (lf 9408965512754617893054) (lf 131953610063926))) (node (node (lf 110510650499207) (lf 1482805) (lf 1826911) (lf 3227973)) (node (lf 47830433718279) (lf 139100905906333) (lf 893035) (lf 83572547584016)) (node (lf 1368227) (lf 1646665) (lf 2056403) (lf 11275624488)) (node (lf 4094042157) (lf 132506252353741) (lf 17248821441) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 14765670548) (lf 3178773)) (node (lf 113261375774854) (lf 11437260579116744491030) (lf 1585320401457348688) (lf 3178845)) (node (lf 84122707067016) (lf 35738356260913) (lf 139104396091565) (lf 105563317338136)) (node (lf 8412490009117514285188) (lf 1794253) (lf 8389615675) (lf 16107462768))) (node (node (node (lf 13221798021) (lf 16107044971) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 1108007568553951382) (lf 3506473)) (node (lf 1220629) (lf 9224227824150620029082) (lf 1603340847750594596) (lf 3359079)) (node (lf 990895282651824268) (lf 1728707) (lf 1657386792662171728) (lf 100066027552796)) (node (lf 783718705347707014) (lf 15906611405) (lf 1153060609606910172) (lf 13087703092))) (node (node (lf 1122313) (lf 8855301943827497320616) (lf 139103322218715) (lf 3408183)) (node (lf 12147957909) (lf 103916399665309) (lf 196819963920422) (lf 3252619)) (node (lf 4362313745) (lf 1630279) (lf 9445818463007429755056) (lf 548894)) (node (lf 8560081976655523119240) (lf 62127843418185) (lf 141304359002305) (lf 13087801408))) (node (node (lf 84122371432581) (lf 1387137825643986964) (lf 52232909938719) (lf 3408201)) (node (lf 47832446984199) (lf 35738356244535) (lf 1941739) (lf 100065222246416)) (node (lf 29140078370853) (lf 1477220814650114056) (lf 1728691) (lf 12215148598)) (node (lf 7315365933) (lf 132505178546321) (lf 3187075) (lf 15301640259)))) (node (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 1761367) (lf 3473689)) (node (lf 936845489248256140) (lf 1107989974220161174) (lf 1153045214564942032) (lf 3375457)) (node (lf 10268868744) (lf 106115624304816) (lf 9298240007368015970476) (lf 123155503644696)) (node (lf 30239724216359) (lf 1925339) (lf 16980598971) (lf 2080931))) (node (node (node (lf 4764803079) (lf 2081003) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 14967087323) (lf 3244331)) (node (lf 29139004465157) (lf 68723570860085) (lf 130307766132901) (lf 3539303)) (node (lf 2080612369) (lf 42336097181701) (lf 132507192107241) (lf 109961632350236)) (node (lf 1333091880732508196) (lf 7449862223) (lf 1153060608667254972) (lf 17047126068))) (node (node (lf 40133852209157) (lf 3959857203) (lf 15101305037) (lf 3178813)) (node (lf 12147925125) (lf 106115557138589) (lf 15638241481) (lf 3375485)) (node (lf 6509764625) (lf 47833655336967) (lf 811091) (lf 15033171998)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 141304358904033) (lf 125357211287616))) (node (node (lf 110512261111941) (lf 103915996881045) (lf 140202833862875) (lf 3539273)) (node (lf 100615582834823) (lf 11732417495893935505438) (lf 1941613) (lf 109960827043856)) (node (lf 55528088969221) (lf 128106595147913) (lf 2023607) (lf 1597603)) (node (lf 12684992677) (lf 6107619411) (lf 3293443) (lf 16107724912))))) (node (node (node (node (node (lf 1335429) (lf 117661166649416) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 1728659) (lf 3514795)) (node (lf 6198790635083801870468) (lf 103366241058964) (lf 140202699579599) (lf 3342667)) (node (lf 819738705199775878) (lf 140200686117039) (lf 68727060930605) (lf 85772107743256)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 17181884648) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 131956428636256) (lf 10000343173) (lf 10000343173)) (lf 62126769446959) (lf 1540282755446358038) (lf 3211559)) (node (lf 10134659219) (lf 4094124083) (lf 140752589652176) (lf 3539297)) (node (lf 119859250954395) (lf 1597507) (lf 140203907735759) (lf 138548666662936)) (node (lf 3691372583) (lf 6241755205) (lf 68726792364093) (lf 13087604776))) (node (node (lf 13355786375) (lf 97318390276241) (lf 9224371956933029675162) (lf 3375413)) (node (lf 99516339626131) (lf 68723839311901) (lf 1044961022799544484) (lf 3457393)) (node (lf 6509813785) (lf 125907840344261) (lf 141303419347121) (lf 17046929436)) (node (lf 128104984289447) (lf 16040714439) (lf 9445881521099733975230) (lf 117659958689846))) (node (node (lf 79790579942186610048679940) (lf 12550840499) (lf 14832738461) (lf 3522881)) (node (lf 30238650343447) (lf 103915996946589) (lf 132506789159081) (lf 3506557)) (node (lf 417827) (lf 118210990497927) (lf 2023651) (lf 16912449566)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 141304224686273) (lf 17047224384)))) (node (node (node (node (lf 1597575) (lf 131954818023496) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 14161584277) (lf 3326217)) (node (lf 112710479126669) (lf 1396149973036711958) (lf 6510338141) (lf 3473751)) (node (lf 1677910037) (lf 1144019871287689390) (lf 132507057823949) (lf 92369177608216)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 2097384) (lf 1335403))) (node (node (node (lf 13221601413) (lf 131956697071716) (lf 13221601413) (lf 13221601413)) (lf 35737416572945) (lf 135804653068487) (lf 3408169)) (node (lf 10403111059) (lf 16845873339) (lf 1876069) (lf 3457381)) (node (lf 846763051944411276) (lf 811075) (lf 1144045712696787118) (lf 10940022812)) (node (lf 96218610196615) (lf 15906513101) (lf 1711436585126035516) (lf 100067638165556))) (node (node (lf 11208417415) (lf 106114751733905) (lf 68725987057693) (lf 3506485)) (node (lf 10537345173) (lf 106115557187765) (lf 196819964149830) (lf 3359091)) (node (lf 1946361873) (lf 15369609413) (lf 8892402629997261095088) (lf 12080021534)) (node (lf 128104447385737) (lf 8781650092566125265038) (lf 17249067261) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 11363464594523139899412) (lf 53332690034775) (lf 3293509)) (node (lf 47832447000599) (lf 7084401006900703232156) (lf 909419) (lf 85771570872336)) (node (lf 1466531) (lf 40136939708425) (lf 2056371) (lf 12080021539)) (node (lf 7315267629) (lf 123709085556881) (lf 141303419248833) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 14094467220) (lf 3211543)) (node (lf 114910844559501) (lf 105015642742935) (lf 141302345490653) (lf 3211615)) (node (lf 10268885140) (lf 4362592305) (lf 139104127590605) (lf 10201096216)) (node (lf 8412526037914533249156) (lf 1695939) (lf 8255135803) (lf 16912449571))) (node (node (node (lf 1105927) (lf 16108052592) (lf 1105927) (lf 1105927)) (lf 91880723694654925561987088) (lf 1108003719927611542) (lf 3522857)) (node (lf 29138736029715) (lf 1548349) (lf 1603336999258325028) (lf 3408231)) (node (lf 6375596059) (lf 1859779) (lf 1657386792662171696) (lf 105563585773596)) (node (lf 819750800901554310) (lf 1695823) (lf 1153060609606910140) (lf 109963242962996))) (node (node (lf 22541666164743) (lf 8855301943827497320592) (lf 123709890977949) (lf 3473719)) (node (lf 99516339626117) (lf 139100906021045) (lf 16175145189) (lf 3449251)) (node (lf 6509797393) (lf 47834058006599) (lf 1007715) (lf 1597470)) (node (lf 1044928033423917192) (lf 62128917192781) (lf 17249067249) (lf 109964048269376))) (node (node (lf 92918464454789) (lf 11363464594523139899412) (lf 52232641437727) (lf 3424585)) (node (lf 84022336846697872777953286) (lf 35738356211759) (lf 1958123) (lf 105562780467216)) (node (lf 55528357437477) (lf 1477224663142154248) (lf 1126035161941164210) (lf 12885426211)) (node (lf 11879686309) (lf 132506252353681) (lf 3195139) (lf 15302418532)))) (node (node (node (node (lf 2483200005) (lf 17047404630) (lf 2483200005) (lf 2483200005)) (lf 12819226767) (lf 52232641470535) (lf 3522841)) (node (lf 936845489248256136) (lf 1107986125593821334) (lf 123709958095056) (lf 3408225)) (node (lf 50029859659795) (lf 1153027620231151792) (lf 9298226494919463764140) (lf 125354526933016)) (node (lf 3154452519) (lf 1053962173398220994) (lf 17114816731) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 14832853147) (lf 3260715)) (node (lf 10182728842672787832836) (lf 68723570860061) (lf 128108474179749) (lf 3285391)) (node (lf 4362330141) (lf 55530236715013) (lf 132507192107185) (lf 117658213859356)) (node (lf 1333088032240467976) (lf 14027448519) (lf 141304358985919) (lf 105565330604086))) (node (node (lf 40134925950981) (lf 3557187603) (lf 16980386013) (lf 3277119)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 15638241449) (lf 3391869)) (node (lf 6510092313) (lf 5839118407) (lf 811059) (lf 15301640222)) (node (lf 1433773) (lf 123709085573321) (lf 17249050865) (lf 12885778496))) (node (node (lf 92919001391241) (lf 103366241173668) (lf 123710025162959) (lf 3162443)) (node (lf 118207768879239) (lf 106115691405495) (lf 68727060930661) (lf 123154966773776)) (node (lf 55528894341157) (lf 128107132035269) (lf 17114783959) (lf 13422362659)) (node (lf 11611185293) (lf 5839151123) (lf 3326211) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa82422c35b0849 0xa1a14cc2990ad6 0x63606b818d05ce 0xa1a150c2650539) (w 0x79a423c0d70312 0x1aaa180c301060e 0x212636186ab8dc2 0x212e2bf84870861)) (q (w 0x19cc426c6eb0d11 0xd6c1ba842b109f 0x134c2af829090a3 0x181430386b90cb2) (w 0x68c215868f0d22 0x1bac329460586b6 0x214e37086de8c0f 0x215e2d488558d3e))) (q (q (w 0x21662b4856d0b85 0x1054286803306a5 0x10142cd85b50826 0x4d4156812890b7) (w 0x1584213485d8262 0x21862b6841490bf 0x96c14748638b6a 0x16642da486581e6)) (q (w 0x10cc2b4843890cf 0x10e623f83630867 0x374434c34b082d 0x21b642986c290d7) (w 0x9ca437c5350b52 0x173c43348718172 0x21d625584ce90e7 0x21de2cc85d50b71)))) (q (q (q (w 0x210a43cc0d50829 0x162c2b285790b6e 0x204c271884090f7 0x21f62c5858f0af2) (w 0x21fe2ed85cf0fc9 0x21fc42185e30fcd 0x220e2cc85b89103 0x158a442c6eb0d39)) (q (w 0x161a367c60b0d9e 0x1b5c32548878b9e 0x1ae4364868e8c97 0x222e30386469113) (w 0x1c7a446c4e90b1d 0x130a447c71b09ba 0x2214344489189c2 0x180c3248274910b))) (q (q (w 0x22561a284129127 0x127244bc5990b6d 0x185c07b489988be 0x185e303866281ef) (w 0x1cca44dc4e30b1d 0x15ac140489d81aa 0x228612281e6913f 0xa32451c3450835)) (q (w 0xfc425346538ca6 0x9be12d826e914b 0x229e2bc857b103d 0x1bac36048a98b16) (w 0x15f42c648ab8d6a 0x22be06a8118915b 0x14ea458c0d50f79 0x1a6c34248b39092))))) (q (q (q (q (w 0x22d60ee838f0c82 0x162a45bc57b0b15 0x32c00a48b98afa 0x22f6274858c9177) (w 0xa1a45fc3670029 0x100c20a48c1830a 0x23162c0829c9187 0x12da463c1b10531)) (q (w 0xbac2dc48c98abe 0x16762ce81e69197 0x105244ec0cf1139 0x99414048cd88d2) (w 0x23460fb81e6919f 0x79a469c6e10c91 0x15e444343098612 0x22fe19988be910f))) (q (q (w 0x1aa446ac6eb0d69 0x15a42ba829e91af 0x236e46b84d291b3 0x77246ec581053d) (w 0x15e42c546418c82 0x238621f84a091bf 0x48e2068123088d 0x10363a587570029)) (q (w 0x1d5e3ad80ff01f6 0x5bc3ba8583053d 0x3e400a48e382da 0x239640287d101fa) (w 0x1b8a325c64b0dc5 0x192c2d648e78dae 0x22ee06e88ba8c97 0x472451c4671145)))) (q (q (q (w 0x20408d48e980aa 0x23b6361853a91d7 0x10d2477c14d0eb5 0x1b8431748f18806) (w 0x23d60de88f38c92 0x23de0bd823104e2 0x47247cc0b50231 0xd2426348fb819a)) (q (w 0x192e325827091fb 0x104a47fc14d0e11 0x1b5c34649018892 0x19de36b86768d1b) (w 0x16642e146a18d42 0x241603186ec9207 0x431e86d50bf1 0x131c100851c920f))) (q (q (w 0xba40f349098986 0x18c636b86309217 0xb5c485490d8d8a 0x215e42b849485af) (w 0x16b2485c505089a 0x16b2487c6030dbe 0x96c138485590aa 0x244e2ab84b49223)) (q (w 0x130a48ac2650505 0x96c14645178a2e 0x2466047809a922f 0xb6616c82ed03cd) (w 0x17fa48dc17b096d 0x1a9434845ff8c02 0x6f248ec6590c03 0xa84388491f82f6)))))) (q (q (q (q (q (w 0x248e17f83209243 0x154e2a981fb0a95 0x147a492c91d0855 0x79a2a9c54b0aa6) (w 0x247414849278b42 0x24ae0a387529253 0x18d433dc6a50cf5 0x24be0e08377125b)) (q (w 0x187a498c23107b2 0x17e4000461f8c12 0x182c32945f98bf6 0x864109831e8bf7) (w 0x194e03283748c17 0x18da499c26504fd 0x182432d46378c12 0x24d61ec83768cb7))) (q (q (w 0x1824328493780ca 0x241e48381dc9273 0x77249dc3d906e1 0xbcc2e6463d8c7a) (w 0x24fe2ab84b2927b 0x79a341c683071d 0xb540f34941859e 0x1b24363494385ce)) (q (w 0x173c2eb883e8d8f 0x210c2ef8840928b 0x1aac33a4945928a 0x2526118891e928f) (w 0x199c29d86090d99 0x252e01882808c13 0x19e24a6c1fd0501 0x51c3ac46798d92)))) (q (q (q (w 0x57c0a98736929f 0x17d42f9800092a3 0x17d636486328be7 0x249a319c9290851) (w 0xbe4149492789f6 0x254e2cc85c48527 0xa424aac0e90ea1 0x112420a495784b6)) (q (w 0xd442634959816a 0x25762b0842892b7 0x16b24afc17b037d 0x258e13989618ab6) (w 0x180e30186490dbe 0x106a04ac21b0129 0x9ac2bb464986a2 0x51c3a746df880e))) (q (q (w 0x1b9c327896292cb 0x258e03a809a8dcf 0x23324b3c6eb0c59 0xbe448b4969880e) (w 0x25b627f85a892d7 0x25be28382c90b55 0x262442c8850929 0x22c4b149718436)) (q (w 0x25ce042811c92c7 0x10a24bac2cb0e6d 0x250248ec295123a 0x7f4178494185b6) (w 0x25e6445827292ef 0xdd24bdc1450ed1 0xce420d492d925a 0x25fe230874692fb))))) (q (q (q (q (w 0x6f2486c90d0381 0x5143ae49818c6e 0x261620184169307 0x12d2375c6eb0d51) (w 0x262613a89878abe 0x19a436b86510d5a 0x702328c6e90dc6 0x34084498b80ca)) (q (w 0x1574267498d8022 0x25024c8c429131f 0x264e19183210482 0x15ac2db84bd04fd) (w 0x26562c7858b0aca 0xc8419282490601 0x15bc0fb827e932f 0x16224ccc1fb0b6e))) (q (q (w 0x784187499b8bd2 0xc084499d83be 0x17b445b499f800a 0x239e47386ac9343) (w 0x252e132894b1265 0x160c081840b086d 0x269620184369347 0x18603280610df9)) (q (w 0x79a4d3c5ed1171 0x1322168c2d105c2 0x13742c642e18672 0x99c0ca827e9353) (w 0x17b42c749ab83c2 0x144029829e935b 0x26c62ae84d2935f 0xdd245dc3331175)))) (q (q (q (w 0x8640da49b3909e 0x15d446c829d136b 0x26e6022811a936f 0xa7c14e89af1369) (w 0xa0a4dac101086e 0x26ee068811d0052 0x157c35286bb09a5 0xc0c16846918d22)) (q (w 0x248a4dec323064a 0x92c12181e705a2 0x155c2674923937a 0x10a4348891c937f) (w 0x247606a82828d23 0x1ab24e0c3e9094d 0x13f42db46ad8dae 0x1ae636486b88daf))) (q (q (w 0x238a4e1c3e50949 0x1292471c9b50202 0x1ad24dac3e508fe 0x3f40da46b592ce) (w 0xa6c14e816d0426 0x23ee03d88fa92cf 0x1aba4e2c4ff0b55 0x9c08b46af8d92)) (q (w 0xac20b46c98236 0x2726069811d138f 0xa0c14082a912ed 0x272e06a828092ef) (w 0xbfc181824b03cd 0x10a24e6c321064a 0xd5426949cf9362 0x274e17f81e693a3))))))) (q (q (q (q (q (q (w 0x27562c083050535 0x16da4ebc04f1371 0x1bac34449d98a1a 0x99c10a88d08d13) (w 0x1bae1928281050e 0xc72468c0d5082d 0x15cc141431d8622 0x276e20188d08ae7)) (q (w 0x24eec2170b89 0x11ec21945ff8bfe 0x1a461ad869093bf 0x27863e680f30ec9) (w 0xc22187c2a9061d 0x78c17843098616 0x27960c8828293c7 0x17144f3c21d0535))) (q (q (w 0x27a62c085990616 0x9941508219053d 0x27b625584d093d7 0xc3e15089eb061d) (w 0x42a4a6c94d0505 0x10524f7c0050006 0x19a433349f18ad2 0x27ce1ed853a8ccf)) (q (w 0x4d24fac3090541 0x12ac26949f7805a 0xc3c14049f986b6 0x16044fa430f84ca) (w 0x9944f482d693eb 0x105c1a4819485af 0x12c04c49e98506 0x8cc37e49fb808a)))) (q (q (q (w 0x13c14d49fd901e 0x5ac0b7891c93ff 0x280e22f84149403 0x1282502c217124d) (w 0xb4c0f34a0788da 0x15bc2e24a0985c6 0x27262b489c89417 0x1bac2b784f50b6d)) (q (w 0x1bae16f83210502 0x17262e485650b95 0x172e13282690215 0xb601681ff0329) (w 0xb204ac04b0129 0x13ec2d1402d82d6 0x14be27b852e89f7 0x14b21b5c33306d5))) (q (q (w 0xccc1b444f789ee 0x12b619b84ac86d3 0x6da1a9c33106a5 0x5b40da41b782da) (w 0x146e27a851a836b 0x147a28ec4f50a39 0x5ac0ca44f589ea 0x64e0b58192832b)) (q (w 0x6620cbc16b032d 0x15f4150419982d6 0x14b62bd85868a3f 0x16322d1c57d0b11) (w 0x17a444d4a0d8af6 0x6ae0b281aa941f 0xd021a1c3290685 0x58c0c143418652))))) (q (q (q (q (w 0x23963ce88e48307 0x2662508c0f30525 0x7944d542e985d2 0x26662b489b683cb) (w 0x238a42dc39b10b5 0x17f400048e38512 0x62fb80008bfb 0x2922fbc6110149)) (q (w 0x18e40ee40a58c26 0x184e31d81dc8c23 0xe3a0eec63f03b9 0x1a041c746398cfe) (w 0x18fe342838e8c77 0x158a1c7c687071d 0x1b4c2b1467f8da2 0x19fe370867e8ac7))) (q (q (w 0x2922fbc6a50bed 0x1b6430840a58cd2 0x18e636c86388c23 0x2311c6db0c45) (w 0x1b6c30940018db6 0x18ee36d863a8c27 0x18a2312c6d50c49 0x1b5433646298daa)) (q (w 0x77635f81dc8cd3 0x19ba310c69b0c41 0x1a6c2fe466d8d36 0x18fe34d863e8bfb) (w 0x52307c6610c1d 0xcd400a4397872e 0xcc61988014866b 0x52330c7f90029)))) (q (q (q (w 0xccc00a4327864e 0xcde19b80148667 0x521c9c3930029 0x1e9c00a439b8736) (w 0x1a063fb80148cdf 0x52342c7eb0029 0x200400a46878faa 0x1a9640280148d37)) (q (w 0x5235fc7fd0029 0x1f0c00a46d18fde 0x1b5638c80148da7 0x5236cc7f30029) (w 0x1bec00a46db8f6a 0x5639d80148dc3 0xe7a009c013073d 0x241cf46fb8efa))) (q (q (w 0x3e007839e8013 0x12b21cfc7910df5 0x1e3c33044ad82e2 0xc9e3bd83268cc3) (w 0x19ba19bc171066d 0x1e34340466f8eda 0x1a163c086848d03 0x1a6a343c7790d0d)) (q (w 0x1e74352469b8f32 0x1afe3ca86be8d4b 0x1b4a368c7850da1 0x1c3436a46d38eea) (w 0x1b663c486d88dab 0x1b8236dc7710db5 0x1cbc00a46e18de6 0x1bce1ca885a802b)))))) (q (q (q (q (q (w 0x262237dc58311c5 0x5ec25c471982f6 0x5ec46482708973 0x97c12e89068e5f) (w 0x13641a4838c8e77 0xa40ca476d87e2 0x1cba3bac283129a 0xcc2397c8d30d56)) (q (w 0x9c23bcc0fd01f2 0x1b8c49c86ad130e 0x5ec27f85ab0dd2 0xbe4079828e8efb) (w 0x11f4241800e8f03 0x1e3610285b88f0b 0xbc4140478f8a36 0xbc62b785a1129a))) (q (q (w 0x62c2d0c2690505 0x1e5618488c48f23 0x1e6611a84ff13e5 0x139e1f884e70715) (w 0x240c2e382210619 0xd742fc47a78b32 0x1ed6213842b07fe 0x1e023e1c2f90fa1)) (q (w 0x1fae3e687d584b6 0x1cca3f7c1890505 0x16d2399c2c5058e 0x101c198478f8f1e) (w 0x1fde20d88790fe7 0x1fe620983b30f1d 0x1ff612d897910c9 0x7e4502480185f2)))) (q (q (q (w 0x193435784b4900b 0x1df4138855710b7 0x16f2464c4ff02f6 0x9244e948e388d2) (w 0x261e19283210482 0x23224c4c3030645 0xa7a3bec77d0ab6 0xc413f48c993f6)) (q (w 0x7960f282671357 0xc84174821503ce 0x16a2174c6eb064a 0x1aac42984b50aae) (w 0xed4100851a8dd7 0x15ac2db85b904fe 0x7ec2ce49b78aca 0x241a0fdc5bd0b72))) (q (q (w 0x171a2cec19f034a 0xb7c17449d38b32 0x99c0f2828085d3 0x92412081e683cb) (w 0x38e07185f88493 0x170a4f9c1a313d9 0x14da502c52108da 0x6f2509c4ed09de)) (q (w 0x105250ac16502c6 0x28662348a1781b6 0xe1250dc1a309a5 0xed42dc4a1d86ca) (w 0x28861b1884a943f 0x1a1a511c4651129 0x2896004800f0026 0x1a92513c1a10521))))) (q (q (q (q (w 0x28a641e8009001e 0x28ae0a381530e55 0x58c0b484b50f15 0x28601680a0945b) (w 0x12ca071c0eb01c5 0x1fd43ff80eb89fe 0x1caa517c329065e 0x19741664a31828e)) (q (w 0xbf40ee865e859b 0x51c3b341dd854a 0x197605a841485fb 0x16b232fc403142d) (w 0xafe15f8a338b2a 0x225a51ac0b5082d 0x18443214a378baa 0x17fc33842398472))) (q (q (w 0x174448146438682 0x28ee104828c9473 0x27b2020c04109a5 0x1d12103c20b040e) (w 0x102105c2df05ba 0x12ac259403f807e 0x28f603283768083 0x28fe28581ed0b55)) (q (w 0xcc249fc93f0b55 0x244c51f4a41806a 0x7c0df4a3f8a16 0x4c00786809487) (w 0x5ac5204a458012 0x28963f08a249483 0xa42523c15f1255 0xec42354a4981ce)))) (q (q (q (w 0x149c4814a4b882e 0x293e2e88882949b 0x1b42528c0130665 0x20640098009001e) (w 0x294e0a3875a9033 0x27a252ac6a106f1 0x21ac13480cb129a 0xd9c082843693d3)) (q (w 0xcfc1ba4a578b06 0xb7406d88ce94b3 0x297647384b294b7 0x12ac4f983bb09a5) (w 0xabc0f243bb8346 0x105c1d8835283cb 0x1406582af882a 0x29862eb88b694bf))) (q (q (w 0x105c1d8800906a5 0x196c35e4a63882a 0x17ee2fd862c94cb 0x28a641e80131451) (w 0x225a533c5d70a59 0x13fc29d48978b9e 0x92c12181e694d3 0x5bc0b5827e8487)) (q (w 0x29ae2f588b68497 0x5252aca550929 0xa1a536c0db01ba 0xd9c5284a6f85ba) (w 0x3c35f4a5186c6 0xa3a538c8370026 0x21aa539c6630c0e 0x32c5364a758806)))))))) (q (q (q (q (q (q (q (w 0x12b627c84ac94db 0xa0227cc0cb082d 0x88427b49ab9356 0x287e50f889694ef) (w 0x14da36bc2b70dad 0x1b1c25a89ed0376 0x162c2ed87688377 0x27b62bd8147148e)) (q (w 0x291e289846510cd 0xa0253cc5790b19 0x162a53dc0db1286 0x175c2c34a7d8be2) (w 0x177c2c74a7f8af2 0x2a0e073875a9503 0x162a4f6c9ed14a5 0x36c4f84a858bc6))) (q (q (w 0xcec28484b293e3 0x2a1e1d983528a13 0x2a2617b81a70519 0x38c545c1a90521) (w 0x38e320863d0bfa 0xcac19483710fd1 0x2a3e2428430951b 0x16aa149c0e70525)) (q (w 0xacc27d4a91858a 0x17ac2c742b38b7e 0x24254ac4e31527 0x9604e809f004a) (w 0x2460cd80e10531 0x162a54bc0d30239 0x176446f4a998bc2 0x1ec068811c9537)))) (q (q (q (w 0x2a7e2c08952953b 0x262254cc57d1531 0x27341698a090486 0x273625d878e9313) (w 0xac550c57511a1 0x11c1b44aa39376 0x2a9e2ed88de954b 0x2aa614f80450231)) (q (w 0xb1427f8a5d0b5d 0x2aae080843494bb 0x282418f853f146d 0x262229fc9530a52) (w 0x1d408e49898bce 0x40446c8436946f 0x2abe1ee853a955b 0xda2558c0710669))) (q (q (w 0x2ace21b8435078a 0x133a55ac57b0816 0x46a1acc52306b2 0x12fc0ca4ab781fe) (w 0x239c2d74ab9806a 0x45c021811c91cf 0x2af6015811c9577 0x2afe141894d0329)) (q (w 0x2112560c8ab09a9 0x135c2c44ac39362 0x279a563c5d7158b 0x27fc28f49e78442) (w 0x16e24ffc2650afa 0x2b262cc85cf05ae 0x21da565c04f0369 0x22da43bc2e508d2))))) (q (q (q (q (w 0x150c18f4acd8bc6 0x39407685fe8a87 0x2b3e341838f0f6a 0x2b462158889099d) (w 0x134a075c4ab01d5 0x100c2094ad39112 0x2b5e2bc89d295ab 0x17242e389e7124d)) (q (w 0x253455c4ad98612 0x2b762ed85c695b7 0x264256fc3490825 0x26924c8c84d11aa) (w 0x12ac25a4ae1820a 0x5940b3828c95c7 0x2b9e077842895cb 0x1052574c2c50ef9))) (q (q (w 0x2902575c4130066 0x2906143828104d2 0x106a576c3f10939 0x128a577c0d90696) (w 0x120c2e44af187ee 0xca448d4af38a4e 0x8040c94af5865e 0x2be617285bc95ef)) (q (w 0x2bee197832b1435 0x105a57ec18b050d 0x11a42dd4aff8692 0x26064c086b28b77) (w 0x105a580c9390d65 0xf1421b4b038ad2 0x15ec21a4b05886a 0x2c262718a7e960f)))) (q (q (q (w 0x2c2e367864704e5 0x105a56bc5cf15ad 0x10521d8c4150762 0x2a9c4014a4b9496) (w 0x193435784b6961b 0x2c4657d87a4961f 0x133a589c487160d 0x2a6c4014b158a42)) (q (w 0x88c1798322962f 0x2c6e2f4858a9633 0x161a58ec45d0835 0x2bea58fc5d90af2) (w 0x10c2590ca2f11ae 0x14421a4b238806 0x15ec2018b258862 0x2ca62bd899a964f))) (q (q (w 0x171a595c04f086d 0x15e42e1c5c314ee 0x1fec59087a494ef 0x2c8626e84e309d2) (w 0x200a57dc6b915f5 0x96c1394b2d8bae 0x2cc605a8272965f 0x288a599c06f03b1)) (q (w 0x33c4664b358806 0x2ce61f0838c966f 0x2cee2b2856d1649 0x106a221c44311c1) (w 0x102c05948e18692 0x2ce07d80c304d2 0x2bfa59ec4070829 0x15408a4b3f880e)))))) (q (q (q (q (q (w 0x11f42cf8446822b 0x2d0e1d584a69683 0x14725a2c5690b15 0x10245924b47840a) (w 0x2d2e06283269693 0x200a5a6c4e50ff5 0x14e25a7c58b0af2 0xb141384b518462)) (q (w 0x1a3c57d87a496a7 0xcb41958425117a 0x2bee40185790f82 0xf64422884f1519) (w 0x2bec427c32d0fd2 0x2c4257dcb170fe2 0x1aac46a8a2f09be 0x2c4654686750ce6))) (q (q (w 0x1fc457d84730ea9 0x28343f64afb962e 0x16945888afb95f6 0x2c8457d4b118f82) (w 0x16943e08b1115f7 0xf6457d87e89623 0x1fc43e085a51622 0x173c40147c1962e)) (q (w 0x2d3c3e087ff15f7 0x2c460698b4a8f83 0x2d3a590c0e1051d 0x1f04596c7fb165a) (w 0x2d2e06788c28f83 0x230a5a7c3690861 0xd2456a4b5581aa 0x2d66204843496af)))) (q (q (q (w 0x23c62c1810111e1 0xa7a5adc5710985 0x2bdc2614b5d84d6 0x2d7e2b88af7898e) (w 0x46a5b0c0c5167d 0x22b43e04b6380e2 0x2aa607e8aa896cb 0x2a6c3f88473109d)) (q (w 0x100c3f687551006 0x26e446c4b67882e 0x1b9a4dcc7c101fa 0x1be41ed83730cf6) (w 0xcac08d805500d2 0x1f0407e87e90652 0x11c08d43738892 0x1b9e07e857d15c2))) (q (q (w 0x2bec3ff82cb06e5 0x1ecc39c89b90826 0x34c06a80cf064e 0x162c5b380b5018a) (w 0x13743fd87c10afa 0xc621b9cb6509ae 0x17442da46f985e6 0x162a39cc5990a1a)) (q (w 0x11cc21649b98b9e 0xcac14f80e10eaa 0x297257dc7c1065a 0x99420987b30892) (w 0x134c0cd8afb0aea 0x1f4c354884d11aa 0x26e42ed87ff145e 0x1fd419783290656))))) (q (q (q (q (w 0x200c3e0857d0b16 0x2c421b9cb2d06e6 0x1f0420184170dce 0x1fc21b9c3730fda) (w 0x1e921b9c373162e 0x1fd457a8a2f169a 0x2bd622f84128dcf 0x2bee01580330231)) (q (w 0x11439986f90531 0x46c06a8b11019e 0x19f433387c1022e 0x1e941ec8231151a) (w 0x163454d84df0fe2 0xd243f488030b02 0x1f4a333c7c106e6 0x199e33386f9961a))) (q (q (w 0xcbc195819b09a5 0xcac2398424865f 0x10d43f64733865a 0x1fc43aa87330b82) (w 0x236414c88031536 0x1aa442688d5065e 0x1f042be858b145e 0x9e2197c6670b4a)) (q (w 0xdd449c805511f2 0x1cbc3f486b30cea 0x15f42c684e30dce 0x1f04194832b02f6) (w 0x12bc19787fb0b4a 0x15f4272858c8653 0x1f0419487a50ccf 0x652194c32f0ff6)))) (q (q (q (w 0x24744a680350cce 0xca43d9826501aa 0xcbc3fd83730f82 0x17ac2c54329895e) (w 0x227446746678afa 0x1f0416282c70f66 0x199c3e946e7856e 0x1fec3e083290dce)) (q (w 0x135c2c64329865e 0xca43fa86e78afa 0xca63e0832f0ff6 0x1ffc2be89b91005) (w 0x2af2194c7c10652 0xca407e87791622 0xca61b987c10ef6 0x46a197c57d1351))) (q (q (w 0x120c5264373810a 0x1dee42f82908e67 0x1e96231808f0261 0x64a11dc23b1141) (w 0x131426181fd006a 0x134c10781aa8f67 0x53437847e9899e 0x57c47f47ed82c2)) (q (w 0xb942f385bc8feb 0x3c00986d48b7b 0x3a2f3c7230012 0x2a7a391c3df07d2) (w 0xaa40f347fb8612 0x1ffe2dc85b5040a 0x20de41b800914e1 0x2a3a39dc73b04e5))))))) (q (q (q (q (q (q (w 0x105a450c57f0812 0x2532467c569018a 0x117444a48d981a2 0x3d4513818291f3) (w 0x190431e85fd0c4a 0x9c40f985ae944f 0x28be42988d30592 0x2852526c4ff0969)) (q (w 0xd6c11884d30d6a 0x5a40b284d70f26 0x58c0b38b5294e3 0x2a3e34e8494951b) (w 0x1dda54fc5db0f35 0x198c18c4b0d829a 0x2c462ec879a8cc7 0x1d24588814d0f0d))) (q (q (w 0x10aa54fca9f0eee 0x2c461ad89f91112 0x1dfa58bc57d1509 0x2cb60b284e91622) (w 0x1e0a5a6c0d113c9 0xd6c2694b53916e 0x2c325b2c16902ca 0x2c363a488b90bb6)) (q (w 0x1e6c5868a9b0f0d 0x99406e87ee961b 0x2d9e1fb809e8fdf 0x1e6a5b4c2311429) (w 0x15d41414b6b9536 0x2dbe079874896db 0xa525b8c5790f35 0x1af456b865b05e6)))) (q (q (q (w 0x2cb423689f90f36 0x59c0b28b710b12 0x2dce26f858e965b 0x1dcc0778b2d0f16) (w 0x1dfa5bacb53161a 0x22ba5bacb75111a 0x1aec33d837700aa 0x27e41ad83d901c2)) (q (w 0x1dfc3c58793165a 0x59427484df09ca 0x22dc3c18b6b0f0e 0x2c343b98b750e16) (w 0xb7c192470b8b1e 0x2d943bf47878446 0x1e4c596c4e3115f 0x28543c387770462))) (q (q (w 0x1dac32b85f50d72 0xa42385c58f0e16 0x594385878796de 0x2d4c586877302ce) (w 0x2d4e2018afe8e17 0x1d2657282f90e91 0x173c3854b6b8cb6 0x2dbe5b4876a8e17)) (q (w 0x1e6a385c70b0f35 0x2dac3594b758b9e 0x137c3c584ff096a 0x2c343b9816902c6) (w 0x2dae506870b0f2e 0x285431686070e91 0x1dcc5b5876b0462 0x29843c94749961a))))) (q (q (q (q (w 0x22da3a4c79b0e92 0x1d243bb8b6b8bb6 0x196c3c347498f36 0x2b9458c8a1496ef) (w 0x285635e865b0c6e 0x1e6c5b48aa70eed 0x13fc25a86b30c6e 0x13743b587930f16)) (q (w 0x5a40b184e909c6 0x2d92385c70b0f2e 0x1e1a572c6570d72 0x2c343b9816702ca) (w 0x1e0c57287490f06 0x1c2e385877f0e92 0x1d263cd85db0eed 0x1c2e3858b710b19))) (q (q (w 0x2b962c6856b1239 0x27a2586c5db0b11 0x2a9c3cd49e9880e 0x28b427f87929633) (w 0x28b626f84e50f16 0x2da63858a8d0edd 0x2da458ccb190eed 0x15e45864b7991a6)) (q (w 0x2dee4698b68961b 0x130a596cb2d14fd 0x25243a44b7d875e 0x22f426e876b0f16) (w 0x22bc385876f02ca 0x18bc5b8858b0b1a 0x1e6a3a4cb790d6e 0x1adc3a48793165a)))) (q (q (q (w 0x29c43bf474996f2 0x29c65b88586915f 0x29c2596c0b512f9 0x29c63a4879716ea) (w 0x1e6a449c8930c5d 0x15f43a487971372 0x29c426e88ae96e3 0xce4581858a915f)) (q (w 0x9d425b80b5153e 0x1af435b89390d56 0x137c3bf878b13f2 0x58c0b3816509d2) (w 0x29c4385876f02d2 0x59c0b28b76953f 0x2d125bbcb710ee6 0x2d163a4879716ea))) (q (q (w 0x9d432386070f0d 0xce45a28417016a 0x5945bb86b3096e 0x1dcc0b4816302ce) (w 0x1e1e385876f16e2 0x1dfc3bb8a1516c9 0x1e1c3c584dd115e 0x1dcc54f876b16ea)) (q (w 0x1d243cb8a7116e2 0x1dce1e084a68e93 0x134a3c3c5d70f35 0x1abc0df84b706de) (w 0x191c32688d50bea 0x5960b4816302ca 0xb0c05a88cd0e59 0x2a3413882750f2e)))))) (q (q (q (q (q (w 0x138c3c5877f02ca 0x59c3c3852d09ae 0x100c385876f02c6 0x28320b1c7490f06) (w 0x1e0c0b1876b09ca 0xce451a41638e92 0x58c535877682cb 0x22da0b1c7490f06)) (q (w 0x59e3a4878316ea 0x5a60b38b690f2d 0x19343578a2d16dd 0x1e4c5bd862f02d2) (w 0x2c640b3879702c6 0x1d243c1857b0b1a 0x59e03c811c82c7 0x15342aa83c30a5d))) (q (q (w 0x14be2018a0282d3 0x2c1a194c3290e2d 0x15e44dc454d8806 0x1c2e2018b128aab) (w 0x2b8238bc57915b9 0x1164379472d8b06 0xbc62cc82f08de7 0x2ab23a4c01113d1)) (q (w 0x2c55a476b8b06 0x1dde2cc8a1e8edf 0x2af23bfc0d50fed 0x7ac51f47838066) (w 0x1e1e2c08ad883d7 0x2b1a29fc5d50a7d 0x101c52f478b8af2 0x1dde2e787768f27)))) (q (q (q (w 0x232a3cbc4ab1235 0x1e6e23480db10c2 0x18603089050e35 0xa94051803f120d) (w 0x6f413a82710412 0x18dc49c89170522 0x58c0d1825b0cb6 0x6f40f682708413)) (q (w 0x96c31b89390412 0x17ec0de41ed8346 0x27cc0d182070422 0xfc05185fc840f) (w 0x9d425b82910042 0x18b446986ab0c0e 0xa243e0825b0c5e 0x58c0d1817b0956))) (q (q (w 0x7b400c8274807f 0xa243e0825b1272 0xdbc1d4834083db 0x1acc25b84b5003a) (w 0x19b401f81bf03da 0x12ac0d184d30c82 0x13bc0bd825b040e 0x158a01fc16313e6)) (q (w 0xd02103c5970802 0x8261d486830cd2 0xfc10482070c85 0x12d41b783a903de) (w 0x1f040f686b3096e 0x27cc27783bb0512 0x134c0df803d037a 0xf60b184ab0346))))) (q (q (q (q (w 0x15e0d28057037d 0x1f620f6c5dd15e1 0xf441bb41ef916e 0x1aec236867b093a) (w 0x68c07789f90c0a 0x1efa103c06506b6 0x81e22f82071172 0x1f74103892b0fb5)) (q (w 0x1f5c2ef84d703de 0x1c5427287a309c6 0x234456d891c83df 0x3542c585690ad6) (w 0x177c27281ef040f 0x181c426877a83df 0x177c0f7858e8413 0xffc072842883df))) (q (q (w 0x168a108c35b01cb 0x2c3c13a434189ca 0xa94153828c86df 0xd425f8352854b) (w 0x1dd40378334854f 0xea60b585750052 0x12ac1ddc35b099d 0x158e4168a448803)) (q (w 0x1a9201dc03b0355 0x11e20d5c0ff01f6 0x10a22cbc63b0d2e 0x140425945fb86b6) (w 0xa42280c55d0676 0xa42321c9f914ca 0x28da336c0f104c6 0x384588469781a2)))) (q (q (q (w 0x1dee06a81668eeb 0xe6c198846b0831 0x11cc40f47f78726 0xea43fb482d8ed2) (w 0x7421d4c16b01aa 0x244c4e248af835e 0x24164b983529197 0xa042ba83b1082e)) (q (w 0x2b8a483c0d515fa 0x73c08e48e791ce 0xea248dc0d51227 0xb7c3bd81d91666) (w 0x4721d4c18b05ba 0x2143c941cb8396 0x72c0c581d90752 0x71408e41cb81aa))) (q (q (w 0x241c06a891b0396 0x22bc0f341c58ef6 0x1fdc1ce806f0476 0x5bc2ba82691496) (w 0xb3c16e81c50506 0x35448382db05be 0x55c39541c58ef6 0x52c37741578de2)) (q (w 0x12820abc1570282 0x173c48141cb8ee6 0xea63558718873b 0x1e4a38cca730631) (w 0x16723b9c0cb0f22 0x58c2f9459d82c6 0x60b180008be7 0x17e22ffc1630bfd))))))))) (q (q (q (q (q (q (q (q (w 0x58c2fe45f982c6 0x19060b186408bfb 0x184231ec1630c79 0x58c309461182c6) (w 0x1dee0b187b48c27 0x8e23c8c1631169 0x58c0ee423982c6 0x38e0b180e283bb)) (q (w 0x1cea3c9c163159d 0x58c513473b82c6 0x122e21e848a82c7 0x14e23dac5790739) (w 0x3c36c47f787b2 0x22be41280130012 0x237a45ac5ff071d 0x5ec13a45d58baa))) (q (q (w 0x18e434a8450920f 0x3de00080f688a3 0x18e60ef81e305dd 0x1a56238846f0d05) (w 0x106a48dc3090b99 0xa3a4dcc34b01a6 0x70a4f4c25b01de 0x29045504a0382f6)) (q (w 0x285606a8abb0502 0x4724d5c56b1355 0x245a50fc11b014e 0x135c2c74a278346) (w 0xb860b982e0945b 0x2d3a51ac57b1351 0x28de2bd8b270806 0x163a51fc5070f21)))) (q (q (q (w 0x157c1dd4a4589ba 0x176c2bc85c494bf 0xa6c565829c94e3 0x26064c084b494e7) (w 0x9c2103c2070b1d 0x822546c1c311e6 0x13fc29b4a9f81de 0x19fe1ff867e9543)) (q (w 0x95a556c0f1084d 0x1d8a12bc38b07e6 0x2a41994763829a 0x99448e40338066) (w 0x1d8e3b187e08153 0x117c3f0c40315d5 0x7c40fa84b4956b 0x97412f859c83e3))) (q (q (w 0x2b0e1ad8ac2957b 0x273e1b080f5139d 0x9fa563c0f30c09 0x14c5954acb8ad6) (w 0x213446a8ac2959f 0x2b6e029836895b3 0x198a56ec5250f21 0xfa331c6070462)) (q (w 0xaf40bd8ae311ae 0x235e27f877d0592 0x17ea570c5db1079 0x17f43154af1909a) (w 0x15e441e462b8fd2 0xa042ba84148fd3 0x235435681ba95fb 0x12ac36e86e30dca))))) (q (q (q (q (w 0x1fa4570858a8377 0x1fa63f4858a95c3 0x2c1e422855d0775 0xdc2587c8ab0775) (w 0x11aa4a3c4b3128e 0x2c4e2098417019e 0x2b842ec87631049 0x21123b1c83d0fd2)) (q (w 0x33c08b47e98ac2 0x20f62448a76904b 0x9c2570c5d90b15 0x1341b44b1982f6) (w 0x12ac0bd8a4c809b 0x2cae12e8270949b 0x17e2599c06506f1 0x19225a2c63d0342))) (q (q (w 0x3d42fc4b4f81b2 0x17cc30a80be96cb 0x18560d489ce817f 0x14e24e7c3d90929) (w 0x16aa1dcc3bd0772 0x14d441a43bd8b2a 0x2dbe11a853a96d3 0x1e4215dc2bb0779)) (q (w 0x1ca25b8c35f033e 0x79a5bac7270baa 0xa7c17f830302da 0x290a5bbc763053a) (w 0x99446e40198032 0x5d416082789487 0x2dee2c082a296f3 0x2dfe39a82e50f7d)))) (q (q (q (w 0x16a2595c2bd1655 0x5b414d4b818ab6 0x3c42fb4b8382de 0x2e1e0788428970b) (w 0x2e262c083050b8d 0x79a180c7630601 0x1d8c16c41e78ec6 0x250e3b1894285b3)) (q (w 0x2502484c7631211 0x1d8c16849418ec6 0x154e3b1855285a3 0xc224dec7631379) (w 0x1d8c50443098ec6 0xb5e3b182d69413 0x264a4fac76313e9 0x1d8c3ca49938ec6))) (q (q (w 0x263b180088f2b 0x261a174c76305d1 0x1d8c4cb49878ec6 0x7ee3b181fa932f) (w 0x3a124c7630491 0x1d8c009400f8ec6 0x1e163b187848027 0x29ea531c76314c5)) (q (w 0x1d8c29f4a7b8ec6 0x90e3b182428a7f 0x2622564c7631591 0x1d8c49149898ec6) (w 0x29463b18a509247 0x1ffa3c3c7630f0d 0x1d8c3fd47ff8ec6 0x8ee3b1823a8ff7)))))) (q (q (q (q (q (w 0x246a391c7630e45 0x98436747638ec6 0xca405180f68d9f 0x1b3e2ca86ce81ef) (w 0x190248dc2310a75 0x18441664b8b85ee 0x92e12582e8859b 0xba61f483df1451)) (q (w 0x1d1a166c5950599 0x1bc0db461185ba 0x61c28884ca971b 0xb142d7418789b6) (w 0x2e3e2ad82708a23 0x2e4615c82c10c81 0x14ea5c7cb8f0b59 0x5ac1414317862e))) (q (q (w 0x263414f4b9382de 0x250c460498d82da 0x1bb2460c30b0612 0x6c446e4b958292) (w 0x231e07e88c691bb 0x12225bacb750e29 0x2e5e4e989530796 0x24009800f0029)) (q (w 0x31c06b86d49733 0x99446e4b9b8e0e 0xb040bf827091bb 0xbfe17f81e68583) (w 0xbfa29cc5250a71 0x1bc0e842ff8606 0x66211dc23b035e 0x2e760e881d909b6)))) (q (q (q (w 0x26ce1ad89b30849 0x17ea5cfc3a306e1 0x2ddc1874ba19112 0x220a5bbc265129a) (w 0x2b4c57348838b9e 0x2e8e1fb84a695a7 0x13945d2c5e90b1d 0x2ea603786a4974f)) (q (w 0x2eae03c806f0d35 0x251a444c8890801 0x2a025d6c3d909fe 0x141451f4a8189ca) (w 0x2ebe0fe8324947f 0x2ec622b84630025 0x21025d9c9ef15f5 0xa3a5dac8271536))) (q (q (w 0x1a3c32d86b914be 0xbcc29085fb0d26 0xe762bc8ad7073a 0xe241c683bf06d5) (w 0x2b5e1ae88b494bf 0x3340608ba90235 0x159c26340c1822e 0x22264448844819b)) (q (w 0x6da4d7c9af0665 0x76c0eb82138426 0x2ede26f858c9753 0x46a106c20d03b9) (w 0x22144224bb980aa 0xfb4253488587b2 0x836164820c9777 0xc62314c6290d29))))) (q (q (q (q (w 0x8d455746098c12 0x2e2e17a8b8a955f 0xf25dec2d90b71 0x24a42134bbf91aa) (w 0x7ee10a81fa9253 0x2f063e584d70f99 0x2f0e3e284dd0f95 0x1acc3548637177d)) (q (w 0x96c255817b096a 0x17141e589d2977f 0xac42bb49d38b32 0xa6c3058a728563) (w 0x14fe29f84ea8c17 0x13da5e2c4dd0b0d 0x2654125421d843a 0x3d40d089288497))) (q (q (w 0xd340c884c68343 0x240078684869b 0x3bc4aa49958026 0x145e1a3851692ab) (w 0xb6417685290ff5 0xbb658487b685b3 0x276229ec53d0ff5 0x14342b285670f66)) (q (w 0x1d023d9c4d70bbe 0x145429e47fb82a2 0x274c27b89528a7b 0x2f1e15482ee93b3) (w 0x13bc2788b0f1425 0x2126424891a89e3 0x9c2509c52315b9 0x16c0e04add82ea)))) (q (q (q (w 0x2c3e1328b4c80b7 0x1d8a399c5d30e65 0x98c5c247638b02 0x26360b7898c84c7) (w 0x14f216cc5d105b1 0x13b451f453d8a82 0x284e2778a128a83 0x2dc201ec17b0079)) (q (w 0x11a457e4a3f8656 0x146a57ec2eb01b6 0xd4c2dc82051136 0xecc2c784bb15d6) (w 0x117c2da85690826 0x8162f0858b0aca 0x1d7a131c3ff04c5 0x223c58f44bb829a))) (q (q (w 0x13744194b4d8e52 0x222c5134b719026 0x1efc2ea87d0970b 0x23542fa803c9793) (w 0x1e8c2ea87ac9797 0x2f3e4d687e6979b 0x29942694bd1963e 0x2f560bc827497a7)) (q (w 0x2f5e0ac815f0e0d 0x3bc569855f0c65 0x4c007840c95a7 0x68c3484bd98012) (w 0x4c00483368d23 0x2144074bdb801e 0x234c1d44bdd8e4a 0x2f7e0a287648753))))))) (q (q (q (q (q (q (w 0x1e3a5f0c1450ebd 0x23fc38e4be38b36 0x25a6064896897cb 0x1d725f3c1470ec9) (w 0x11a457c4be98276 0x2fae018841a95f3 0x219a5f6c35112b6 0xa7a3c6c5990f1a)) (q (w 0xc920b6c16f02da 0x24aa0fdc32103f6 0x8540f34bef8fea 0x1f240af87be97e3) (w 0xff4280868297e7 0xd4a280c4270ef6 0x57c4c143ab8756 0x2fd63c0875c8ef7))) (q (q (w 0x54c3984bf78c0e 0x564383487790ee 0x2ef62348bbc97f3 0xe7c00780130661) (w 0xde25fdc351069e 0x2b5a4bec3d112fa 0xde61bc83770676 0xcae195832d0849)) (q (w 0x58e0bd817502c5 0x1caa0bac9650f71 0x96c0b1432d828a 0x1da20b1c2890f82) (w 0x2b5e4158965828e 0x2ff61c883950911 0x2ab205fc329017d 0xffc2134aad87fe)))) (q (q (q (w 0x1c5207bc0bf01ee 0x34c36c4bff97f2 0xcc457a4c01818a 0x24009839f066a) (w 0x72c37983ed001e 0x179422f88a5094e 0x1cbc59682788bcb 0x23ce4798278914b)) (q (w 0x15405a8c038386 0x2c62602c11b022e 0x1aac5714c0784b6 0x235401f4c0989fa) (w 0x13645ad8afe9817 0x104a5adc50d0692 0x68c1044c0d880a 0x241c05e803c981f))) (q (q (w 0x195c46985f50d72 0x1ff205ec25b0caa 0x180421383fb0cba 0x1ff607988650cb2) (w 0x303a048c0910855 0xfec32e4c0f81e6 0x109e42f842704e6 0x10ac607835b0f51)) (q (w 0x1e0232ec84d01e6 0x1e0612d80f3124a 0x68c58c8ad90c8d 0x784188485f84b6) (w 0x10142bb431183be 0x5be0b78171073e 0x3c3d383350561 0x5bc24480130012))))) (q (q (q (q (w 0x1d7a0b7cb970b32 0xac63fe874d177e 0x1f1437a80631365 0x3cc34844898f42) (w 0xac4176874f0f3e 0x2a1c00b89630912 0x106c1fd84fd0672 0x11a40678b370aa2)) (q (w 0xaa41868639042a 0x135c27184e5056e 0xbcc45c85790b0e 0x1e0200bc7b508da) (w 0x8563a687a906b6 0x50439e42b1979a 0x1ae43008ac30eb2 0x68c51386570cb2))) (q (q (w 0x191c58c42b18562 0x138c27282b0861b 0x21343f48b188563 0x2b8c35986a91272) (w 0x1cd43e2817b0586 0xac45e48bc10f42 0xac627184e50a62 0x1d3c3cf8ac70f5d)) (q (w 0x13f423482b105da 0xf0400b88970b72 0x149c3da846d079a 0x12b45cb82f302de) (w 0x139427184d70de6 0x123420e85871172 0x5e52385790b32 0x12b417782ab0aed)))) (q (q (q (w 0x116420287390f1a 0x1e8a0b7c599172e 0x2ef40b74215842a 0x254c22c85290b72) (w 0x1c3a0b7c599172e 0x1c22155c73102a6 0x852158c0f301de 0xc3210ac0f30c0a)) (q (w 0x68c07787430412 0x82612d82ab02a6 0x16d45758a870825 0x191c32e87588557) (w 0xbb612d8b1910be 0x20ca177c5430b6d 0x107441687ad05da 0x1d440a08b7e85db))) (q (q (w 0xc4c17782b705da 0x302432a42ef8aca 0xadc513817b0b6e 0x159417687ad1066) (w 0x1d440a0873485db 0xbbc17982ed061b 0x15a459b858f1172 0x2a143d9889b150a)) (q (w 0xb94104872885db 0x82620e882d056e 0x18dc49c8019120d 0x5ec5df8ae30d66) (w 0x20cc00cc1a304b6 0x16dc27e87ad05df 0x1c4a104c5650412 0x15f41048751028e)))))) (q (q (q (q (q (w 0xf360a087068413 0x1c7a244ca2b0e12 0x1eb400c875f028e 0x122423485bd09fa) (w 0xa740cd87748913 0x262438945298536 0x4ec3b445438e1a 0x150a32ec7470aa3)) (q (w 0x182a2a1c4891456 0x1c34389860b85fe 0x1c3627185868d23 0x182a39cc1470ea1) (w 0x15bc3488739131a 0xb942de85b90a2a 0x824244854308d2 0x1ecc2c34209883a))) (q (q (w 0x826176820909ae 0x107441682150ed1 0x6436b8b18842b 0x51c394448984b6) (w 0x1ad44af45158ed2 0x15a4155454393f2 0x15745e942ab8aca 0x10aa2dec6330522)) (q (w 0x15841ce460b905a 0x68c30285bd08da 0x15842de439d86b6 0x1194514463395a6) (w 0x1e3c1d9841a8d23 0x1e3a36bc59910ce 0xb7c125477597fa 0x12e20f7c1ef0497)))) (q (q (q (w 0x2c0413c42df8672 0x1604184816e8973 0x2fdc323416f8f12 0x5bc3e4825b04e2) (w 0x5ec3ed841d0f1a 0x68c4fc416f8f72 0x1e8612d8bf48f03 0x1bcc4ca8a471025)) (q (w 0x1e9e2908b068de7 0x68c319c0ef0c65 0x68c1ad86328f5f 0x1ed619884128f67) (w 0x22d23f4c3fb0bf5 0x17ec108835907fa 0x1ff605380de86b3 0x5ba42fc97913d1))) (q (q (w 0x2b242cc85b9056e 0x5be1a087ab0f12 0x1ee405a88010eb9 0xe721a0c2070dae) (w 0xadc1a0871d01de 0x1f221a0c7ab0eee 0x1eda1a0c3411172 0xcd21cec7a90032)) (q (w 0x24e424446d7873e 0x15842fd48678d7a 0x249624184a4916b 0xf32244cb850911) (w 0x56439543cd828e 0x1d0409f875c92c7 0x1d1c0a0876892f3 0x27410180249313))))) (q (q (q (q (w 0x1cdc0a08752813b 0x258e0a689628407 0x2fa3a6c14d0e99 0xbcc4e9498d955a) (w 0x148c1af88749367 0x17ce2f9866a90eb 0x1402335c4730eb1 0x3c45b2435786ae)) (q (w 0x13b42778b688a03 0xdc400e834289df 0x19a434a49d386ee 0xffc5c34a8793a6) (w 0x74033860d0002 0xd6c30a837106ee 0x2dc2ff40018652 0xd241c346158176))) (q (q (w 0x138447e438789c2 0x2b1e0048334955b 0x1c22329c35b0ca5 0x34c5af4ac9827e) (w 0xe34023838295a7 0x2d964588728960f 0x18f42fe85011515 0x2742545c2f51716)) (q (w 0x224e8c3850336 0x29625b4c3e107d6 0x8443154a5980ba 0x2cb4020462b86b6) (w 0x5140a8872a965b 0x264414584d496ff 0x15c4556428b91aa 0xd5c2154aad95be)))) (q (q (q (w 0x28e05180be86af 0x1e8a260c4c10509 0xbb63d5879f05da 0x163c5c2c5a51101) (w 0x219e4338780970f 0x1cc63d581590e61 0x20ca1cec39d1015 0x15943988b9790ce)) (q (w 0x15a459b88130f7a 0x1cc65c388870b0e 0x25143c086b51291 0x1eb43de81a31066) (w 0x169439885cf1026 0x212457146b5970e 0x22b444387d08e63 0x82410a46b58d6a))) (q (q (w 0x1ad427585df0aaa 0x219c2b28a84842b 0xbb410a88210fb6 0x1ad427585df0aaa) (w 0x15543de85551026 0x177c45c8bc8842b 0x85635a84eb042a 0xbb62ef80170f55)) (q (w 0x2082424c5df002d 0x16642ef884910ce 0x2e1c00b87b8970f 0x122200bc5df05da) (w 0x1ea43db86f31366 0x16642bc80171016 0xc4c35a84eb0bbe 0x5643a34017842a)))))))) (q (q (q (q (q (q (q (w 0x20ac5cb856d166e 0x13ac2ef87bd0f5a 0x204c00b82150d6a 0x21243e84017802e) (w 0x177c45c80170f92 0x85418986b509d6 0x1eb443b87a2802f 0x85600b87ab0e1e)) (q (w 0x16643d988670e3d 0xbb43d9872885db 0x54c57c873c85db 0x1f5c1ce871b09fa) (w 0x5c10a82ed1012 0x1ecc3cf4215970a 0x5c10a87110f6e 0xbb64958714842b))) (q (q (w 0x16221cec0170baa 0x1f242bc83050a7e 0x2e141ce87890fb6 0x824176439d842a) (w 0x13ac2d187d08413 0x8545c280170412 0x2c5c3e44209873a 0x82610a82090fb6)) (q (w 0x5c10481750e21 0x1c743d9880882eb 0x5d400b87f50f56 0x5c3fa81748413) (w 0x5bc1a0878e842b 0x1c740a8874108d2 0x166410a88210f92 0x8240ba8313002e)))) (q (q (q (w 0x8260af872882df 0x82410ac9830e39 0x5be00b817502de 0x57c104c5cf0e51) (w 0xd060b7801702ea 0x5bc1a085cf1055 0xd060a6875882df 0x20241cec15f0e35)) (q (w 0x5e00b817502de 0x13ac2f082ab0b0d 0x5e00b845f0bca 0x81c0f78bf90e39) (w 0x7bc3bd80170f36 0x2ffc38e416f802e 0x5c12582070f36 0x7be4a887aa82eb))) (q (q (w 0x5d40f787af17e5 0x5bc275824b0b46 0x5be1ad80170f36 0x16c420a41758bbe) (w 0x3542c68569113e 0x57c57e87fa83df 0x5d427581ef0412 0x5be00b816f170a)) (q (w 0x92c0bac15f0fad 0x202400b82070e36 0x7bc1ce420982de 0x8245c285df09d6) (w 0x81400b816f1012 0x5be0a68764802f 0x13ba0f7c14d0e55 0x2792104c83507b2))))) (q (q (q (q (w 0x14f428d424b81ba 0x225c3bb84bd0402 0xaae2d182d71266 0xb5e3dd8a910fbd) (w 0x104a1cec19d1689 0x284a244c41b15a6 0x1ae4571840102fe 0x10a4345868f0d56)) (q (w 0x16ac1de85590b26 0x1aa4284835b09fe 0xb3c12143bd8dba 0x13be2b389088487) (w 0x44a22ac4550941 0x514378453d81c2 0x50c37b453f82b6 0x10c22d5c53f0ea6))) (q (q (w 0x216c48345d586c6 0x175623f85d48bcb 0x1ad61df800f06d1 0x18ca379c003020d) (w 0x1c620d4c1a906c2 0xb2456e470f9716 0x3de4c680f68e23 0x15ce0c8857312b5)) (q (w 0xb362d782cd0b51 0xadc163889d0501 0x17ac491471984da 0x1e3e56087f68eef) (w 0x14d23cfc22311d9 0x12ac1de47a99426 0x2644502842a877b 0x29c08447b7909a)))) (q (q (q (w 0x1fde12d885e8f77 0x1e02424c4d715ed 0x237a42dca2714ca 0xb1418c485f8bae) (w 0x17242368ac28633 0x213446a84d50a42 0x5343c444d586b6 0x15e4206858b0bb2)) (q (w 0x1c00686870d4a 0xe9c5cf40078022 0x106c22485ae801b 0xd4a1d3c3390962) (w 0x2a9c3ce44b18762 0xefc1b44867800e 0x237e22e89c090ef 0x1dc2476c4dd11f9))) (q (q (w 0xb2c3be47719402 0x26360af86869247 0x5ae0b8816b11d9 0x96c3238bcb0c99) (w 0x23b60a3840c82e3 0x106a4c8c5ed1119 0x11fc59149b388c2 0x11ec22984a09383)) (q (w 0x2806230865e93cb 0xccc502c57b0861 0x1a92532c867066a 0x10da532ca650902) (w 0x15ec43383350666 0x57c0a685e70eae 0xe5c1cd8a65115e 0x1d5e20e88670726)))))) (q (q (q (q (q (w 0x22da532c14d0819 0x2dac3524ac18b9e 0xe6c1cb8757144a 0x28123abc8670726) (w 0x20141904a058902 0x1a92402c5c90646 0x1b4c15b8321060a 0x137434088d70efa)) (q (w 0x13ba561c9ad0bda 0x2ba42b189a909ba 0xe6c2988ac30d0e 0x219c1c983970662) (w 0x13744844ac38b4a 0x2b76230841295a7 0xcc45618af50d35 0x14ea561c867066a))) (q (q (w 0x17921eec3dd0466 0x19444b68b810aae 0x2b4c34084ff02f6 0xe4c19b85310b4a) (w 0x104c2248417016a 0x17964338331066a 0x2894328caa70d49 0xe6c1cb839302b2)) (q (w 0x1a6c234801510ce 0xcd419884130bca 0xe4c1cb8ac3115e 0xe6c4ca88670736) (w 0x17964338393072e 0x1ed2561c0e90819 0xfe23dac867066a 0x2bde1c183890106)))) (q (q (q (w 0xccc198853109d2 0xe4c1cb839b132a 0x2be62f2866f10ce 0x37c04284e90711) (w 0xcc420b8af908c2 0x9b44ca83350666 0xe5c3da85e50cde 0x1796433839b0726)) (q (w 0xe0c57b849b0825 0xccc1988531111a 0xe6c4ca84e9066a 0x1ed64338393072e) (w 0x11242278a6d0831 0x246c5538a2495ef 0x5dc4f98a130742 0x1bac35c86c70966))) (q (q (w 0xc9c32a86570d56 0x219c1c983970736 0x5f454544b389fe 0x8c417b898102ee) (w 0x19b41468aa70d0e 0x1d5c40c83270cc2 0xe6c3da866f0346 0x12cc4338393072e)) (q (w 0x156c2ab85930b2a 0x1694569868109fe 0x1ed433785310662 0xe4c1cb839b132a) (w 0xa4217bc33710ce 0x190413086cf0846 0x5dc0be866d0bfa 0x149426984b506c2))))) (q (q (q (q (w 0x6ec32d88d50d5a 0x25b437486dd0dc6 0x19840d182f70956 0x13fc3da866f064e) (w 0x26542d28ad30d02 0x206429883370662 0xe6c1c983970eae 0x4220ddc6a510ce)) (q (w 0x1b841e883850102 0x16fc557891b118a 0x1d5c553858b0d0e 0x13ec54d88af0cde) (w 0x14c41988ad303ca 0x1b6c13285770f6a 0xe6c4ca857d0bca 0xccc19a8393072e))) (q (q (w 0x1b94363833710ce 0x9942bb859112da 0x13fc0dd86d30afa 0xcdc2988ad30d02) (w 0xe6c4ca83350662 0x1b6c4338393072e 0xcc448085a50bca 0x22ba084c867066a)) (q (w 0x2bd453686d502a6 0x42434d841711a2 0xe5c1cd83350662 0x179436d88670726) (w 0x213446a83588213 0x7c40a982cc8377 0x1b7435485af02be 0x18cc0d481a70376)))) (q (q (q (w 0x251c19f833b01de 0xd6c27f84ab07b2 0x22ba0f2c26d15ee 0x137c34081e51536) (w 0x1b54084832714f2 0xe5c3ab881911a2 0xcd4330839b0726 0x79634d88670662)) (q (w 0x1a920f8c4df1211 0x54c00a41e583ca 0x7941028afd115e 0xcc419a88d10daa) (w 0x219c1cd8393072e 0x289452d8b9883cb 0x234436a815f02a6 0xe4c1cb8331066a))) (q (q (w 0x79436988670736 0x98654d86a483cb 0xe4c1cb81e5115e 0x29ca0f2c8670736) (w 0x15dc15984fb03c6 0x15f413288b91536 0x19bc19b87b30da6 0x234436a81e515ea)) (q (w 0x20640848331066a 0xe6c1c983970eae 0x23b436a41e390ce 0xcc419a88d103cb) (w 0xe4c1cb81e3115e 0x13220f1c8670736 0xef2159c1930a3a 0x2a6c58942cd95e2))))))) (q (q (q (q (q (q (w 0xc9c1668ac30bce 0xe5c3ab8819066a 0x7c434081090736 0x219c19883930b4a) (w 0x1a1c1628531066e 0x1a940f186db0ca2 0xbde2aa86a4859b 0xb3616683598d36)) (q (w 0x19dc1bc80590375 0x1b8c29184210daa 0x21bc42b80cf0dba 0x105c224846b0b52) (w 0xcc419386610826 0xff41ff8559066a 0xf644a3833f0676 0x1d5c40c835b115e))) (q (q (w 0x219c1cd8393072e 0x4242ae869b09fe 0x7c434086a51536 0xcc41668531066e) (w 0x7c617b88670726 0x257c49a84cd0a69 0x18bc33a86c300ca 0x2d406783a90daa)) (q (w 0xe5c13088af07b2 0x424433839b0726 0x7c433781e30db6 0x1df41658b99082e) (w 0xe4c1cb83350662 0x78c36d88670736 0xb3627f81f10cde 0xc1414d85db1415)))) (q (q (q (w 0x1ebc0af86d3144a 0x6d41ad8b130daa 0x158c15981df09ee 0xcdc29885a5059a) (w 0x98445783350662 0x15e408487571032 0x78c0f8866f0d4a 0x219c1cd83970726)) (q (w 0x16642e7883c8213 0x98435281090d36 0xe6c1cb87570a62 0x11fc592410990ce) (w 0x7c623d8b2483c7 0x742130c5590851 0x174c22a42b38362 0xbde5be8908859b))) (q (q (w 0x23721b0c0d3082d 0x24084437981fa 0x1c8c0098385906e 0x129c23e83bd87d2) (w 0x10862ec84a10396 0x1184211c1510e8d 0x105a22ac7290853 0xa1c153c3b1054e)) (q (w 0x214c4b08b188967 0x214c5c744c991a6 0x155c2d644cd91a6 0xecc4e6858689f7) (w 0x106c43185690ada 0x26ec55f43b3882a 0x1a9213dca1504f6 0x2b622b1c4071576))))) (q (q (q (q (w 0xf641b88673105a 0x16fe420835b1056 0x1da431686071421 0x16fc5e88231037a) (w 0x68c2c688a71082 0x38441686048b7f 0x15449681be8ba7 0x17a441585d30232)) (q (w 0x1f441ad81a30b7e 0x163450688ad114e 0x2bfc19c8ab91026 0x9ec0c8856311a2) (w 0x7f410387ad02e6 0xec4482427b942a 0x16fe2c6856911a2 0x16fa258c4b111a1))) (q (q (w 0x9ec0c581891226 0x18aa13dc7bd1162 0x235433d8ae714b2 0x12ac35486b1109a) (w 0x57c41545bf86b6 0x13fc4218881040a 0x100c40f85bf096a 0x162c255880307f6)) (q (w 0x1a9401b82af0ad2 0x13a442088130ee6 0x16fe41981b909ca 0x20ac2f2c15f0fcd) (w 0x13fc4208ba70bd6 0x12dc35786e50b5e 0x16c419c88430956 0x105420b82b70892)))) (q (q (q (w 0x16342c78569113e 0x1f9a25bc8330b7e 0x20aa2dfc5ed02a2 0x16fe2df85e782a6) (w 0x29644b6800d0375 0x12ac1ad80ef04c2 0x1abc33d86e5109a 0x13fc25a86a90d62)) (q (w 0x139442089b71086 0x163c409881f0fa2 0x223445b88b90b16 0x1d1c35280370b7e) (w 0x12dc06d80cb04fa 0x5cc401883b0956 0x1ef40c588330312 0x1d1a006c27b0e52))) (q (q (w 0x16340a88ab91366 0x1f9a0ddc5ed0fce 0x12de0af81530c22 0x15a43f384290829) (w 0x105a0ddc1bb0bda 0x162c2c785691572 0x7f425b882b0376 0x204a0ddc72904fa)) (q (w 0x8040b4427d8f66 0x2820b4c1df03ee 0x2bfc124837f0702 0x15d413384b3082e) (w 0x36c44f82810b1a 0x5743f387470e0a 0x1ca43ce815f02a6 0x1ef413d800d0376)))))) (q (q (q (q (q (w 0x6542578b708143 0x1f444d581f70f66 0x269c2c58325103e 0xdfe3d685ed1342) (w 0x106c09a84bf0059 0x5443a3846101b6 0x2f3a016c37f0fce 0x2602016c02d12f6)) (q (w 0x1ca21bfc1a30956 0x1ecc453402d805a 0x284016882a8853 0x1ef413d800d0376) (w 0x100c3d9881e801b 0x10a41b68587054e 0xb14546402d8f5a 0x1f9c42088430462))) (q (q (w 0x2862f685e90bc2 0x2d40d18893037d 0x5cc12d80a1005a 0x300a016c7ad00ca) (w 0x210c42082c50462 0x17b42f485e10fce 0x1eb40b980b51172 0x127c23684268143)) (q (w 0x43c461897d103e 0x213433d82790892 0x18b431a88d3099a 0x8c416281c30c5e) (w 0x17843f388411086 0x6ee03285ed0bd2 0x9ee01a84bf032d 0x1f4405081bb1171)))) (q (q (q (w 0x1eb40b98065005a 0x238401a8196805b 0x2d7c56f40a18836 0xc40cb84dd0692) (w 0x204c22a80a18142 0x6ee1368729005a 0x96c0d18a490ed1 0x191c45c86070fa2)) (q (w 0xb2c3f382790bda 0x1d1c42180b90376 0x204c050846108be 0x1eb41368173005a) (w 0x54c3a3402d8e52 0x6ee0d189568143 0x1454415442781de 0xd45f5402d805a))) (q (q (w 0x11561a48b5e8853 0x2b120b4c4d702d1 0x90416844b78bd6 0x12f40fe85b68483) (w 0x105c06981970326 0x15942b4858f04f6 0x1da225eca850bc6 0xd6c2de84bf81e6)) (q (w 0x2dc42dfc25b0346 0x22e42c788a70fa2 0x184625787ad0b16 0x28fc3e8876b103d) (w 0x13441aa819b0346 0x164c2828a13099e 0x16b42d782bf0aae 0x9e435b89390dd2))))) (q (q (q (q (w 0x7a422782cb099a 0x34c06781930e8e 0x5cc401883b016a 0x28320f4c7ad04da) (w 0x100c5a982bf854e 0x18dc08a81be899f 0x1f4433e81a30ba6 0xd6c1ec88ad06e2)) (q (w 0x105c40982a70672 0x133c40f817315fe 0x47208ac7ad0ac6 0x7a408a83718052) (w 0x210c30885eb1082 0x2eba08ac26d097a 0x162c4e4819303ee 0x4540cb41e98bda))) (q (q (w 0x45613681e91056 0x4540f4c0d306e1 0xdc622a8afe822b 0x1156257881316e2) (w 0x12f640f85d311c9 0x18bc16288d31221 0x68c49881bf128a 0x15d45548998899f)) (q (w 0x1f442be88ad054e 0x12f408c8055099e 0x1e7422a836d06b6 0x1f9c0f4819702e6) (w 0x207c13687ad022a 0x17c421e869088ab 0x9ec26b83c50826 0x15ec50684370a9a)))) (q (q (q (w 0x9ee0cb81ab0806 0x8c43a382c31809 0x115442084bd019e 0x12bc0b984d716e2) (w 0x1f9c0f4827b032e 0x9b408a848d0f5a 0x12f45dc84ce878b 0x130c1a4881306b6)) (q (w 0x22b42c687d10ace 0x5cc13d881f078a 0x65c0c98201091a 0x1eb408a87e703d2) (w 0x8c447a427b84da 0xb140d188411222 0x163c43d87d109ae 0x8040fe827b1172))) (q (q (w 0x5cc0f481970326 0x4543f387ad04da 0x210c471874684f7 0x24421e2c2c50586) (w 0x8040fe83c502e6 0x4543f3826d0326 0x115611881bc878b 0x19342fa81691082)) (q (w 0x1eb40b981a3078a 0x64c0cb81150fce 0xd6c2de416984da 0x2ba442141978346) (w 0x117c2148168878b 0x5a613d882b0bc2 0x8c40f488e51809 0x210c2f482c51082)))))))))) (q (q (q (q (q (q (w 0x5cc3e88a991172 0x20ac08a87e70f5a 0x8c418c427b84f6 0x1f0c3038a268633) (w 0xb1448887690c8e 0x9ec14481691086 0x1eb401681150fce 0x2c84060402d82e6)) (q (w 0x4fc32387470c0e 0x96c16287c31222 0x7f40cc40c18fa2 0x7342c583251392) (w 0x1f9c5e885ed09be 0x210c45680c0822b 0x9bc3e840c1840a 0x1a9435988c71272))) (q (q (w 0x267405a80c515c6 0x20cc0cc811d09fe 0x7a406084df039e 0x45418982c50ed2) (w 0x2e9c10288411086 0x20aa060c26d02e6 0x4563b480c1029a 0x46c47280d302cd)) (q (w 0x7f418e41678512 0x34c0cc81df03c2 0x59c26f81cd023a 0x7a60a5870482d3) (w 0x1da441581d9049e 0x13c50f86a483b3 0x5a450689ef03b2 0x304136811b02ce)))) (q (q (q (w 0x13e01681150fce 0x7a208ac4e51525 0x20ac3b4804f00fe 0xdba027c02d0182) (w 0x156c4e240c18956 0x24e4372827102cf 0x13fc57186b30d5e 0x2d419c836e82d3)) (q (w 0x20cc15384130956 0x96c2b4817309be 0xc920ecc57d0fa2 0x7340ec82a7025a) (w 0x22342c585690b1e 0x17b40a3882a825b 0x4b63b48729025a 0xb409681450fcd))) (q (q (w 0xb63b4804f0e52 0x1d1c3b4813b0e51 0x36006804f005a 0x1294229845d0d69) (w 0x116c004402d8942 0x11745dd404f88ce 0x29c057812e825b 0x2e41658278839b)) (q (w 0x4d421f812883b3 0x7a620384f88253 0xd0a137c14d0ed1 0x17a4516427b8742) (w 0x3060bd80c0863b 0x1272192c47b16b1 0x9da1a1c3e50bd2 0x1abc49c86e502ce))))) (q (q (q (q (w 0x59e27f8ae30d66 0x1d1a13bc34b06c1 0x116c20a434b819e 0x1e5c0d188da86c3) (w 0xcfc0b843a18956 0x10a612d8b190742 0x105225ec0cf1365 0x20a2267c4070196)) (q (w 0x210a27cc5551536 0x156e27c882b040a 0x47420a802b0fe5 0x158e23084bd1576) (w 0x174e3b98bab0239 0x11aa2adc48d0ab5 0x22308c3910732 0x1ef2315ca5106c6))) (q (q (w 0xd3c58e46359536 0x19be55387bc8ca3 0x159c47c834915a5 0x15ec59146918ad2) (w 0x4ac44e81168d63 0x158e06785628d9f 0x2c7a36dc00301bd 0x215424a475789ae)) (q (w 0x8ae115853a8ed7 0x9064de8241130d 0x15da3cec12b1139 0x29c05584350882) (w 0x22845a483688157 0x17402c85f8886b 0x1762c18aaa80b3 0xf0c1df88591095)))) (q (q (q (w 0xd242b88ad28787 0x26c42fd444195fe 0x1ed61df86b08aef 0x28da3dec66913a5) (w 0x2ac23e1c39908f6 0x15fc51c47f380f6 0x291a293c527090e 0x40c14f45d18ba2)) (q (w 0xe1a401c58304d6 0x271a1c3c07306ca 0x5343dc481981a6 0x1d3c33786350f62) (w 0x19be2f888b68c6b 0x2c9c2a680a70665 0x17bc096474f8d62 0x1b6e00586da8f63))) (q (q (w 0xce2098033088d 0x240a223c59f0b85 0x16642e387ff0442 0x2bac3a788c28443) (w 0x214c49f45c38806 0x7e45f845c78d56 0xdf455242a98552 0xa121becb05086e)) (q (w 0x256c19847b98196 0x42435f47ff898e 0x6463ff81910d7f 0xc3a3ffc3ef013d) (w 0xc3e132894d0f2a 0x1e5606380d70d7d 0x20de37f81490eb9 0x1b6a41ecbfb0985)))))) (w 0x101420b841308b6 0x21662ec88b890ab 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,59489890207574397043324279231441207312),(3,1573027),(4,119860593524869),(6,2080933),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1139536063473451095),(12,486444288784637993),(18,62871669684270893469147278),(22,1153045214564778183),(25,5071152112789361013403091452731526),(29,10846928735012546469897),(30,886454532365473789395949920260),(31,108202587359051218980012073),(32,195720318328900),(38,113263121064079),(39,121509860581509),(43,1333088032106160135),(44,14647043593583743614985),(45,10920801280799883444231),(46,999917328870596761),(48,900803498021822473),(72,103370168164009218761343015),(74,13825794191),(78,62871669742819887648219278),(80,139648446504985),(81,1033125767164584837124),(82,130869245464505973024653331),(84,100617461989529),(85,74357276821027540949966995),(89,968373436022988947),(94,11474329707649832394781),(95,1033125766064871882756),(96,3726548576804404535316),(102,1112516666678870180),(113,421967748591690496340042742049644080152580),(114,1540278906014343187),(117,1603350194404761668),(123,6936816843471500443858233213370372),(132,80273342496881),(138,16174817449),(145,9224371956933029240979),(148,56826376417833354746019980),(150,140753663434957),(171,10470162529),(177,421967749017621098016838501415330152333316),(178,14093426709),(179,37783101282014371338551316),(180,4612194980714644938788),(181,15369576611),(182,135252212474006),(183,131948912320577),(184,11400542731354994188292),(186,900825485100515353),(193,10773348923201055662084),(195,1085493417432424617),(198,99517413433477),(200,594281345004146879235148103814),(201,810742502202318980),(202,1026915284316102788),(203,3210062261838185570326),(204,1026919682631049348),(208,28412966863738020437499911),(212,47832447000583),(213,1144032513120985220),(218,95668787273862),(219,100067236438150),(221,1396146124611723286),(226,1008912431551160473),(229,140752589652175),(230,846763051743076492),(236,11363757328497979400217),(238,32038895686789422668677150),(241,9076811512392852299911),(242,684627416702812257),(243,102266259734690),(244,13154820243),(245,14021128846212858257453),(246,9408924968812025708689),(247,85768417058844),(248,9076811514592211124359),(253,9445872497404247769250),(257,105563586043968),(258,2072801),(259,140749636436121),(260,1657456611449118793),(261,869298644079050780),(262,309517048717031858147919454238),(264,1540278906215669779),(265,100067437764742),(266,123155503644737),(270,131957436039335),(272,77380661434359819607441570),(277,13577312604387119833129),(284,277330607695589446404865884176),(285,477901076671890490673880834183),(288,9445602261083559796881),(289,8892199942172083364002),(292,869296994543485073),(293,125906229543045),(299,39881545949709296881284768027238563976),(304,1540298698364862486),(305,15827698258648691277843),(311,17046446145),(315,115462211051653),(317,1459221260285812740),(318,9371846757202373451801),(325,15237506048676554334263),(329,11437274089914821238809),(332,104465886920854),(336,1107989974220185750),(338,1396149423549374502),(339,1049454175321366676),(340,105016045478050),(341,9445881522744773222562),(343,1026936177184374916),(344,83568722632727),(345,6752301057431852613767),(349,1711436585125814331),(351,968389382028697748),(352,11363649248705133297709),(358,1148557008301703387),(360,869298643609600157),(363,114855037223830736656498795),(364,77078356138405333248000157),(367,13134969048988199067689),(368,1062975421307985957),(372,1144038015041675465),(374,105563317608512),(375,9371972869536812015657),(376,9408969986663605567636),(379,76171182117838041390915780),(382,138546787393561),(383,869299743725289634),(384,1148524020670759074),(388,1148522920622260386),(390,100066027905078),(391,74356022280282247196229780),(392,139650796011693),(395,13577312604387119996991),(396,96718677764131257546350633),(398,16175112417),(402,1108009218089869462),(403,80273342496835),(404,548888),(405,188022797295683),(406,85766269272089),(407,15369576631),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(416,109957672927297),(417,1085491220154384591),(421,139648245604380),(422,8560320698774204096645),(425,1026932878649892996),(427,484618917284410936155224662267531169546244),(428,80273342496892),(432,120410617389204),(436,113263121064070),(437,117661570228358),(439,30528992813381748808515604),(440,70126147051756743531069572),(441,110512261243030),(444,9408663735840825090183),(446,9076847541189870796937),(447,3984951613723418894372),(450,8855419053362740609158),(451,8449545648294411444359),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,2150098843603716459575852614696964),(463,119860593524899),(464,3726557592250332127273),(467,114853413662641073013882917),(468,15385071001762416369684),(469,1026935627428962436),(472,14094540948),(473,1153060608935690388),(476,1657386791655301168),(477,1612349146315546697),(478,8855450585157538005193),(481,9445881505704490705103),(482,76776087213504389800435753),(486,85772108308511),(494,13577312604388260651025),(512,1612349146516873289),(518,80273342496798),(528,1148549861476106441),(529,139648446242841),(531,11437373169107630104601),(532,30528070485189111212056617),(537,122060220711062),(538,77078097798436403216498888),(540,1013428127551529110),(544,9298240002967956168852),(545,140752589643931),(547,77380661402831323680956622),(552,262472305979671133941301526556),(554,10920981434130827100196),(580,70126147137333933349601433),(581,1144037465621504206),(598,1868003),(600,68916520251364262515212420),(601,8597128604234179584148),(603,135256105328833),(604,1607818055877165076),(605,125351037247553),(606,123708212748441),(607,139643815649303),(608,71637304308265030409142420),(612,126035128835757662777286697),(614,15385147558008749203492),(615,14765432979),(618,124831036756698566002024486),(627,8892344063958369771656),(631,76171440408285519812329668),(632,508965587604021296),(634,1135037413527748780),(635,131957436039342),(636,17113776224),(637,1711436584522055740),(640,14647106643980540108804),(644,13134644785966536564809),(648,14020088505352482988085),(650,17046896737),(651,9335097462319832735945),(653,1080994217999302828),(654,1135039063399170220),(655,104465887043734),(659,1148557009375387855),(660,609123930057148817379181649993),(662,17181769943),(663,139103322169492),(668,1657386790648414255),(670,1261090910469521416),(671,9664208921),(672,309519165997544756919495245870),(673,30528587007530124731269128),(678,14899929238),(680,17045889049),(681,633901471333153050184327495884),(682,2089213),(685,1843324),(689,123705931047065),(697,1044961019779252357),(699,108211478820309032923086870),(715,262472306053458110236139733022),(718,262463237744544753136515039236),(720,99516809379987),(721,17181769911),(725,12886081561),(733,1139548160517439645),(734,3210048751039303434262),(735,9371337842747899289641),(737,122060556394658),(739,15385147566807593812028),(740,1153061708313116862),(741,963869838073323654),(744,140204713058509),(745,76169706148595573382611068),(746,9076811512392852299977),(754,139650862424089),(755,139653009350681),(761,1463706163987136516),(762,3481897),(763,129660319644891343849947155),(764,1787965337157812228),(765,1540278906820042774),(766,1823994134176776196),(767,1842008532686258180),(768,3514711),(769,15385147558008749203476),(770,3468379739160842674198),(771,3383607),(772,34156139261156903927382064),(773,103372529486863891299876886),(775,3350793),(776,1135030266232430748),(777,1769972931565568044),(778,15089733919008555704326),(779,2629943),(783,3547417),(784,3318043),(785,3219749),(786,3252517),(788,89162190343223924555874370),(789,8043748802220925706402),(792,3449129),(793,391851654179504153),(794,1474612),(795,3547433),(796,864795044384989340),(797,14499618272979467206722),(798,1783483730447679532),(799,14942340130748496445506),(800,1819512527466643500),(801,30528587007531224846876694),(804,125908846542981),(805,37783433282875301464260644),(808,125909182554260),(809,12101455965657785245721),(813,3547447),(814,17046929433),(815,120960708944029),(816,80273342496875),(817,11474383756343523115049),(819,16174817463),(820,3252549),(821,900773258164101192),(822,1396163716931960851),(823,9372081028506979066048),(827,3449161),(828,3481929),(829,3514697),(831,15385134050510213890067),(832,1026900988382969956),(833,14610298737421724516418),(834,900800198816596040),(835,864771401797632064),(836,2924887),(838,3449175),(840,9298271534214339633353),(842,119687567288493311217205314),(843,99516071157893),(845,1134987379439861884),(848,2892105),(850,139647775719556),(853,3416421),(854,3449189),(855,3481957),(856,14899929286),(858,981899631423717575),(860,3481959),(863,131951194325124),(867,3481969),(868,10268885125),(871,86321931665460),(872,963850593599782998),(873,819735405523927094),(874,684627416702812184),(875,65894242622850078675615876),(876,1008886589873487968),(877,810733705035423879),(879,1126035161940942995),(880,657604719426961424),(883,16175112375),(885,15385147566807594008612),(889,819738705199775877),(892,548928),(893,7933045808234115694745),(901,140202162643094),(902,140753999110345),(903,8194355942810861777645007886712854),(904,11363757328498919055401),(907,1148555358832697534),(908,6678523079537558298685),(913,1013429776953188487),(918,118210789040263),(919,15385039458423552778281),(920,34156139355740742640541732),(921,9408979023553701355727),(924,100062068129817),(925,51177427936563469212387987540404125700),(932,110513066672275),(934,92365486825512),(935,999917325649092740),(939,140203907653857),(945,77078245444448234050519202),(949,37783433305411993916276796),(950,1085493419378811016),(951,118210922987667),(952,10939998260),(953,109963310866579),(954,5192923331761425220963174599852246),(955,1085473625350619293),(956,7268841412844082880644),(957,15032918041),(958,4612194980714644938793),(959,8117382633035467374724),(960,13208323668172058583081),(961,13221699717),(962,1148541615004549255),(963,77380661294713593589498018),(965,17114734821),(966,1153061709319733421),(967,34156213124698791014170662),(968,262470492037476332793191841836),(969,465523892125557326400555437718122614956036),(970,1080963426908545158),(971,1603336997244936233),(972,111225787599526599590420497),(973,140754468380829),(974,86321931657268),(975,1873594759349370960),(976,93700015593872180264755253),(978,8301958157414907936913),(979,13209409119246548131913),(980,7464206541237011115812727172841516),(983,391851654179528729),(984,132506252320961),(985,391853303446970393),(986,122060220801231),(987,1022615853111144956078341013526),(988,846776247694688403),(989,963853893275656326),(990,119997989111268247358480454),(992,1491011),(993,123709756727496),(1002,11437373174605322559519),(1008,14765711493),(1012,1540347076876509206),(1013,767595366621231942009599991839),(1014,9664471105),(1015,100617462030469),(1017,7785431311701242953865),(1018,10201342017),(1019,26296424243129542303227924),(1020,633901773896658357116427010258),(1021,1008892084880941081),(1022,6641530511650326749316),(1023,8301958167859664371848),(1024,26296534923593984560586772),(1025,118209782268051),(1026,77380661425339424266764450),(1036,115458989695109),(1042,10537345174),(1046,139652338819167),(1051,123154966773825),(1054,8707908163813708087502),(1058,1540282755446358089),(1059,846776247090651269),(1060,72846230258488446756913284),(1061,1148536116574019782),(1062,3383639),(1063,7379206589574336405571),(1064,3468379739161714933768),(1065,3416445),(1066,986396082614501511),(1067,37783433354953239219109968),(1068,17114603703),(1069,30528587007535073473241129),(1070,8117549263472565567628),(1071,2089201),(1072,16846127252),(1074,11437373172956055117855),(1075,163),(1076,115462211010693),(1077,115462211281029),(1078,3121521),(1080,11363464594523139842073),(1081,140204713017564),(1082,1612350795784314959),(1083,114912388505734),(1084,120960373399705),(1086,17180786760),(1087,141304357945408),(1088,17247993920),(1089,140204712886460),(1090,34155733495852522185310281),(1091,17114833128),(1092,4058738611461351424073),(1093,2548021),(1094,17181515945),(1095,1049422282772512792),(1096,8707894651363880632489),(1098,120960373596361),(1099,140204713017532),(1100,1153060607929073872),(1101,17181843657),(1102,84122639171612),(1103,135802303979668),(1104,140202431144134),(1105,112713432014996),(1106,1032535088169139764695795048484),(1107,2023510),(1108,2097238),(1109,3023207),(1110,1900727),(1113,1607847196626649136),(1114,1540278906215882774),(1115,2097367),(1116,2097335),(1117,896315842521899142),(1118,16510427305),(1119,7933005284632488460420),(1120,631407152995754114171500994708),(1121,14765711508),(1122,1148522370866495638),(1124,609121814252488070783233523847),(1125,940942028867029695485570416676),(1126,139102315061396),(1127,135802840621203),(1128,115461875736729),(1129,3416373),(1130,3383655),(1131,4612194980714309394473),(1132,815249400700018821),(1135,140752589529289),(1139,4612172462718655627300),(1140,10268868617),(1141,110511187476625),(1142,657599221734318105),(1143,117654254436417),(1144,122060220588185),(1145,1337602078234935316),(1147,279804976653788186214161260582),(1148,123709152665801),(1149,110511455936645),(1150,1044961022799585444),(1151,83569393803288),(1153,9445881522749001547998),(1155,11363649242107862130708),(1157,37783433377471237355864141),(1158,1661854653530554376),(1159,1878069772278267964),(1160,1387141674270367780),(1162,100617461989524),(1163,1396149973036736550),(1164,7674768858908179153032),(1165,13577312604387119996969),(1166,99517749035161),(1167,10920927384338698674214),(1168,74355948493290008633311256),(1169,4612194980714175078429),(1170,1153061707440586959),(1171,1148555905367113890),(1172,28412966863738020437475350),(1173,105559626350617),(1175,24181209932205710035435528),(1176,279803768023161519357078847496),(1177,103366375415972),(1179,99136086609449551411879961),(1180,3547445),(1181,12101573072442572193860),(1182,9408965512754617892927),(1184,869298644079460514),(1185,851279847053607069),(1186,17247993968),(1188,89464680070542517336350758),(1189,103366375415941),(1190,99517749108884),(1191,109957672927257),(1192,105563586043929),(1193,9445881522749001547966),(1194,100061396803607),(1196,14093623317),(1198,1540278906014556182),(1199,10920927384338228887560),(1201,10469777473),(1202,17046446105),(1203,74355948493304304097362073),(1204,16979828883),(1205,11437274089915827929119),(1207,14020088513050473570349),(1208,6494042135699504857224),(1209,110512261243028),(1210,7084252354570109820981),(1211,76169411045732989051043988),(1212,123155772080193),(1213,17046183961),(1215,139653078032412),(1217,123151745294361),(1218,14430011540),(1220,17046929505),(1221,10920801280799883444249),(1222,7084207323526202138649),(1223,196819964026950),(1224,123708548587689),(1225,9445602264933125603473),(1226,981897982156275784),(1227,9445881489759759777937),(1229,135256105353441),(1231,117657945956485),(1232,15101255873),(1233,118210789040275),(1234,135254360244374),(1235,15101075639),(1236,16510656713),(1238,15571099841),(1239,74356280534697629862477956),(1242,1153054010859249871),(1244,120959769190533),(1247,196820836663366),(1248,1108009217821368518),(1249,1153054010859307215),(1252,16577142917),(1253,103366241173657),(1255,12987016787982040137801),(1256,108206535606375262758961250),(1257,99143871148963304418385990),(1258,1148524020133937318),(1259,11208433799),(1260,77380661434359820815155374),(1261,118210654806169),(1262,77380661420849018577494191),(1263,1013430327111630998),(1264,1080963973643952151),(1265,9298023808193663434908),(1266,140752589643991),(1267,1108016912255041711),(1268,11437373172956055117849),(1269,1107986125795221654),(1270,6510264345),(1271,117659959222405),(1272,135804451463325),(1273,1612349146516611113),(1274,9408663735841026490518),(1275,8117414159882394960005),(1276,1612344197774909478),(1277,792725353370058887),(1278,8855337954475728314409),(1279,104465887043719),(1280,123709488013469),(1281,10920927384338698674184),(1282,1148541614467727558),(1283,140752589652063),(1284,1139516821281816738),(1286,1900759),(1287,16175079625),(1288,11437373174605322436639),(1289,34156249986663390040768556),(1291,120960373399709),(1292,139102315258013),(1293,1612342547366469673),(1294,7674777890300112208007),(1295,10268860552),(1296,1148536116574019785),(1297,139102315454665),(1299,1396149973036736553),(1300,139652608147660),(1301,10469777433),(1303,15385147558008279416877),(1304,85768416755737),(1305,1711436584052031547),(1306,15369691337),(1307,122060220776648),(1309,11437229051170506792998),(1310,12101424440460527869977),(1312,887312492832915590),(1313,1148518522441482390),(1314,17181745353),(1316,11437229051169768464409),(1317,9298167939327006572692),(1318,13134644792563807461417),(1319,1148557009375428796),(1321,117654254436377),(1322,29319919527915765965029384),(1323,968389382095954055),(1324,12101519016052702519301),(1325,106115154485405),(1326,309519165702432888233877053493),(1327,8560253131035562279046),(1328,17114734807),(1329,8412697197792869286036),(1330,657599221734318145),(1331,140203907678423),(1332,13577366650332836921392),(1333,16174997697),(1335,869294244891959444),(1336,1148555359906439358),(1337,9076653868811560534184),(1338,118210990350469),(1339,9445881521099331322062),(1340,2089192),(1341,815249400767201437),(1342,9372081031806587764928),(1343,17114734824),(1344,16980517033),(1345,963817602948472855),(1346,16980558017),(1347,446468079699696563647250176208109058965570),(1348,1396151622304153647),(1349,3456759799952514318992593649296348929809596420),(1351,1855536379099578448),(1352,14020088513050138124341),(1353,16175136961),(1354,16174883009),(1355,10268770437),(1357,2089185),(1358,110513066549381),(1359,15237433991081509568537),(1360,13577366650333441073200),(1361,99516071092357),(1363,2089153),(1364,9076622340863711936647),(1366,1031445274437165220),(1369,9076766473647127969926),(1370,139103322169477),(1371,118207768756359),(1373,10268868743),(1374,262463237560108839246212947972),(1375,8412530547011919970436),(1376,17114833111),(1378,140753999110373),(1379,65894242622850079749456006),(1380,83567246024728),(1381,135802303979684),(1382,16980304065),(1383,1108003719927357575),(1384,4058725100662469214230),(1386,14765711556),(1387,17047486489),(1389,113263121064103),(1390,123709152592029),(1391,125908847050953),(1392,17114775777),(1393,195720318328868),(1394,127555496870041),(1396,4612194980714980483113),(1397,14765670533),(1398,9445818456959444811977),(1399,120959769223301),(1401,9445881516150522241214),(1405,108312164221061),(1406,16980025501),(1407,125908175888532),(1408,2924853),(1409,16577495188),(1410,1108003719927685270),(1411,1044949476249731207),(1412,17114734793),(1413,36875853429412795251048468),(1414,17114661057),(1415,1031424932129742981),(1416,3726665689087957319702),(1417,76170591758966841065111705),(1418,196828621193286),(1419,16980123831),(1420,11363649245956354228265),(1421,16510755041),(1423,17114661089),(1425,135254830145734),(1426,1108007568553951367),(1427,14899929223),(1428,132506722246871),(1429,1387177408666705956),(1430,1603402420871536661),(1431,1387141674270367764),(1432,1387190602873348146),(1433,12101424440460393652249),(1434,139102650998985),(1435,139102315061401),(1436,8892375592454497796232),(1437,138003609215111),(1438,14765162643),(1439,125907571474579),(1440,9408852908469007302810),(1441,1153045214430601413),(1443,1135039063399170237),(1445,120960708747417),(1446,1013393485753548824),(1447,125908846616709),(1448,13577312605486631624745),(1449,125908511432852),(1450,120960708944025),(1451,125908847091913),(1452,1108007568822427798),(1453,1139543212245459092),(1454,1107986124788383891),(1455,70126147096801536703266948),(1456,125907571515539),(1457,110511187476615),(1458,139647976374296),(1459,8892344050210917433480),(1460,1085487370991116421),(1461,17114521793),(1462,116010624778388),(1463,13577312604387119996945),(1464,139653613912136),(1465,17181745321),(1466,83571205734424),(1467,9372053975570247237780),(1468,11363487112520941248532),(1469,9408695262138332397718),(1471,10469515289),(1472,1711436585126035507),(1473,135252682399907),(1476,9445881521098123124919),(1477,14905446628856175190060),(1478,6715398562085380235401),(1480,14905446628856040955950),(1481,12148039828),(1482,684626312559845400),(1485,6678405983748827086872),(1486,596741507091464576815783280772),(1488,1616840100485341206),(1489,1153054010859290769),(1490,16175136993),(1491,16175079593),(1492,8560108998253152895110),(1494,309519165702432890982991708228),(1496,1013431426018943123),(1497,963878634367688837),(1498,16107044960),(1499,16510656681),(1505,1049438775446929462),(1506,140753999012041),(1507,7084410015749225414812),(1514,11363433067675876753413),(1515,85772108308545),(1516,119860593524766),(1517,124809201172684),(1518,8855198339041673674776),(1519,131948912058393),(1520,125351036985369),(1521,77380587588826833874542796),(1522,123155503390744),(1523,131948912320537),(1524,123151744999449),(1526,1044961022799741061),(1527,105563317608473),(1532,702645111263600664),(1533,125908712800453),(1536,1008890439170834528),(1539,11363649245956488470569),(1541,124825317378752370132221993),(1542,14765744324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743053,get4 s2743053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218e06280d3072d 0x16442ab8b150b99 0xb3623e82cc8aaf 0x7c22b9c0dd0ae5) (w 0x121c1e141f18812 0xaae2e782aa8787 0xf21e0c3c10f69 0x354258403d84b6)) (q (w 0xc3e5c9830e8813 0xe2a195c32b06ad 0x13b416b4357810a 0x12c60ef89e285af) (w 0x13b63d687971065 0x10ee2c9843b0b59 0x6f22c8c5e91745 0xb2c43841bd9476))) (q (q (w 0x21be54d88128f6b 0x21c62bf84811649 0x21ee229845d1329 0xda2449c0c91679) (w 0x127459d843107d2 0xda62b685650722 0x9ee1bb827b06e9 0x22da1bac4e31651)) (q (w 0x5143b348af8bb2 0x2ec01e48b18e4e 0x17d432a88d3120e 0xa44463c6570d72) (w 0x9ee2f9827a91b7 0x17ce202845315bd 0x1a6a46eca891515 0x23863a48a9d1576)))) (q (q (q (w 0x238e07f80fb0d35 0x2396202845310f1 0x174a47ac55b1051 0x21422e9c0d512e6) (w 0x7a43b384730672 0x2044471869b103a 0x238407080551546 0x35408b8abb023a)) (q (w 0x2d8a2e9c5d311ea 0x5cc473469b81fe 0x13fc1408283056e 0x2146067811c903b) (w 0x23ec50f80510d7d 0x2c0c2c648e18236 0x1086230842091cf 0x181c426895d051d))) (q (q (w 0x154e1e385529203 0x23f2482c5e9116d 0x23f62b88b5f0052 0x157c2b08ba11435) (w 0x1564487455f832e 0xe942d4469f8d3e 0x10aa1d2c44d092a 0x141c115490981d2)) (q (w 0x6de02281b68457 0x132223c399088d 0xe7c315404d8792 0xc841218322873f) (w 0x18dc0de42438bd6 0x270a0cec19d0cb6 0x250431a41bd8906 0x7c40f1800e8643))))) (q (q (q (q (w 0x11745a1841283c7 0x1aac426832a83e3 0xbc617886348657 0xf264208a951025) (w 0xf22103c2070c69 0x2f9c41343c9954e 0x243e24284468a0f 0x244e06c80c90d7d)) (q (w 0x236a434c0d910d1 0x54c39e48db8346 0x236e12d88da925b 0x167c2428123117d) (w 0x3de00f80f68247 0x11242d382df0835 0x24d61b2838285bf 0x1bea3f7c7ef0c69))) (q (q (w 0x1b2435f826b0816 0xdce080869b06e6 0x1afa205c25f0cfd 0x224a082c1050206) (w 0xed427a467f88c2 0x13d620188f8876b 0x18aa1b1c3631381 0x160c08189a3064a)) (q (w 0x1b2623d8aec8d37 0x18d2094c129025d 0x174c393412f94b6 0x23e60a687508df7) (w 0xb7a49fc1450ea1 0x1aac37583a9016a 0x224c08442df82f6 0xfbc25343a995de)))) (q (q (q (w 0x5ec46988a48dd7 0x229422484c8914b 0x251e0b787e29283 0x225e15b84fd112d) (w 0x1d9a3a6c74d0f45 0x1d408447a3829a 0x45c08e8abb01f2 0x5043a24957819e)) (q (w 0x1aac42988ca92b7 0x250c09a48cb89fe 0x25860278aea92bb 0x1ee24b6c15b0e09) (w 0x5c1e247b984d2 0x29ba00bc1b91066 0x1b021e2c63501b6 0x9ca195c6c30656))) (q (q (w 0x193c4f48291041a 0x83612d80ef0cb2 0x2cba327c961055d 0xb2c2d74961858a) (w 0x3d41ae842a92fb 0x112c2c9876a86bb 0x3d400f85fc8ed7 0x9c413982c11716)) (q (w 0x24e448b82910cda 0x96c14487c10cb6 0xd4c20781f0922f 0xd4e5d9835283e3) (w 0x33c08e881911c5 0x1d9c4ad8403104a 0xd86202836091c7 0x13fc2e383a71195)))))) (q (q (q (q (q (w 0xa0431a43a790a6 0x35606a86348503 0x2a0a110c5cf0441 0x1c8c56345c781de) (w 0x1b5a1f4c3e907be 0x1b41fc46d78012 0x256e1c18389075a 0x2afa4c0c361001d)) (q (w 0x1bfa4c3c2af0aea 0x103c26049958292 0x3c1c2440f8aea 0x13065f48740870b) (w 0xe124ccc46d0d61 0x115e2318bb108ae 0x215a1c2c0130709 0x215e237844b0b26))) (q (q (w 0x1b5a4cec0db0c69 0x43c14846d7801e 0x18b44698607120e 0x19412d895f0c5e) (w 0x11642328384821f 0x268e1e487d692bf 0x26ae3ae813f0fb5 0xe124d8c4610e6d)) (q (w 0x1bac25081cb08fa 0xbf617e88f48dd7 0x13a44d9c8ad0fa1 0x1da24dbca9b10de) (w 0x26443f389bb827e 0x26f64378a9b0e8e 0x2234470849906ad 0x203c274872517ba)))) (q (q (q (w 0x26f41e487e317be 0x126654d87e686af 0x125c4f848e19322 0x13a431a888d0b1a) (w 0x1ab459682729383 0x270e37486e31272 0x1c1402583f3013d 0x1cc111823503aa)) (q (w 0x14ec1d18a1283ab 0x2cc41d343a38a6e 0xe8c36686c31272 0x16bc15d859303aa) (w 0x11841d489c31522 0x13fc0b4817302fe 0x96c27482890f82 0x3455641d5858a))) (q (q (w 0x20cc3488bc5092e 0x26dc47089c103aa 0x26f454d855b06ae 0x2e9c1028a9b1026) (w 0xaee0a8873c83ab 0xd5e0eb89d71751 0x21427488ad001a 0x14de2558a5c8747)) (q (w 0x21bc54d83a30e51 0xba42298c0c8747 0x2a6c43784e9071a 0x117c2a98a2885d3) (w 0xfc42738aed08a6 0x75a273c4e90bd2 0x1aa446a84d30336 0x134e25584ff0082))))) (q (q (q (q (w 0x134c47a85e11131 0x13a4246838b06aa 0x1021c5c841001a 0x8d42ad84ff1166) (w 0x21041e883f30e0a 0xd2441984e70716 0x7541748339068a 0x2a6c43789910fce)) (q (w 0x8d606585a083ab 0xe8c0ea808312d9 0x2a6c43789910fce 0xba60d1845483ab) (w 0x239a1c5c5690b19 0x2bba1f9c34909ba 0xcc20a445588d2 0x18d2269c59b08b2))) (q (q (w 0x1437942dd85ba 0xb601686b0800b 0x2f8a1b1c57b06c5 0x11f42234395872a) (w 0xb6c13f44478af2 0x176c4cb44e7831e 0x6060c0836e8aa7 0x2b521b7c4590729)) (q (w 0x2a9c3d6439597f6 0x212c1e3890288b3 0x17da2cdc57f090e 0xd2424445a1816e) (w 0x102e2ca840a8913 0x1d322f0ca010c69 0x207431a445988b2 0x147e28f86348bef)))) (q (q (q (w 0xe661cc84850869 0x18d2134c2690c69 0x36c4ae44359296 0x1b36079819681b7) (w 0x18d2173c2e70c69 0x9fc31a4185830a 0xa0e141863484ff 0x18d20c6c18d0c69)) (q (w 0xb3c31a42a18542 0xb6e16d8634859f 0x18d2142c2850c69 0x211c31a4287850e) (w 0x37e13680de8de7 0x18d206bc0d70c69 0x30c31a40c7818e 0x32e06586348187))) (q (q (w 0x18d2068c0d10c69 0x62431a40dd81ba 0x99613286348313 0x18d2133c2670c69) (w 0x62c31a42d585aa 0x63e0c786348317 0x6620c9c26d0325 0xbac31a419984da)) (q (w 0x1d3643c863485d7 0x18d240ec9330c69 0x245431a48479286 0x2266468863490f3) (w 0x18d2459c9db0c69 0x25dc31a48d1929a 0x239e4fa863491c3 0x18d2481c9eb0c69))))))) (q (q (q (q (q (q (w 0x286431a49159326 0x1dfe3bf86349267 0x18d22e5c5cb0c69 0x21ac31a47498e92) (w 0x82e105863490d7 0x18d24a1ca7b0c69 0x197c31a494b93fe 0x253652086348cbf)) (q (w 0x18d2059c0b30c69 0x236431a491d923a 0x25761368b5e91b3 0x18d24b6ca750c69) (w 0x2b9431a497796aa 0x7160e286349323 0x18d234bc6970c69 0x1dcc31a479b8f36))) (q (q (w 0x22ee45d86348ee7 0x18d24c9cacb0c69 0x9b431c4997961e 0x26de52186348c73) (w 0x18d24decb770c69 0x9b45ce49c19736 0x230646086349387 0x18d244fc89f0c69)) (q (w 0xd3431a49c595fa 0x271e4e58634869b 0x18d24e5c26d178d 0x15cc31a47198e32) (w 0xaae15586348ae7 0x1ff2424c26d1091 0x102431a47fd84da 0x133e26786348813)))) (q (q (q (w 0x18d2259c4b30c69 0x7a431a437986f2 0xb5e13682d683d3 0x18d2187c30f0c69) (w 0x9b442a41918322 0x1e563ca863490ab 0x18d236dc26d0db5 0x239431a424b8496)) (q (w 0x174e2e9863491cb 0x18d247ec26d11f9 0x2a8c31a49cd96da 0x2a6054863493b7) (w 0x18d237dc6fb0c69 0x1ee431a42438486 0xdc613683708f73 0x18d24c3c9870c69))) (q (q (w 0x285c31a440f881e 0x8d611a863493c7 0x1222273c4e70c69 0x36c31a426d84da) (w 0x116c233838481b7 0x18d6605862c8913 0x207a4f4c0bb17a9 0x27c645489eb8bb6)) (q (w 0x7624faca45102d 0xf7c1de41d99602 0x49e21f8126877b 0x22ec0c8857115fd) (w 0x7a41c1838d008e 0xe7402d85fc8323 0xb240bf816880b7 0xb262018a2082d3))))) (q (q (q (q (w 0x1a6a1cec0d30c91 0x1afa1efc01109ea 0x100c52b87e106ea 0xcc00943df87be) (w 0x37c21c84330022 0x100c2b28aeb0ffa 0xe7c21b403389ea 0x17540f18107064a)) (q (w 0x10e44ef800e820f 0x15ec08341e386ce 0x13d41ef8403020f 0x11ec0198b58864b) (w 0x133c05384390026 0xce19284f50016 0x104c19880ff03c5 0x100c4dc80c510ce))) (q (q (w 0x32408340a789ea 0xf7c20180a70066 0xce201841509ea 0xe12053c3c90fc5) (w 0xcc22e845306c6 0x11cc588403386ea 0x15ac141410781e6 0x76c5c681d283c7)) (q (w 0x143c26c84c2864b 0x8040c94347868e 0x33426184170062 0x2aea1b1c5670ad2) (w 0x2da41c6437581aa 0x78c2c5439f89b2 0x207c4538ae087bf 0x137c066858c8867)))) (q (q (q (w 0x10fe2f488b88873 0x6fe0df801d0f2d 0x133e3ec85ed1151 0x10ce21988ef1029) (w 0x15a415344f58fb2 0x3542c5858f07be 0x175620382ae8a1f 0x229c2c589eb09e9)) (q (w 0x1e5c010803c89eb 0xfa010c25b120e 0x27c43ec403d85ea 0x1a6e26e838c8c93) (w 0xd245b0816b0fe6 0x1cd416587ce8fc3 0x22ee1d6846a9153 0xfa445d84dd04d9))) (q (q (w 0x5ac5b084050fc2 0xfa62b488bc84db 0x5ac3f9885104d9 0x22136c3e916c2) (w 0x89429c43e9877e 0xebc1df86d68a73 0xd2427088910712 0x5ac3f984050ae2)) (q (w 0xfa21d7c7e116c2 0x15c41c4895d0a2e 0x1fcc1a4826d09ba 0x2d84202816b0fc2) (w 0x3541f9426d875e 0x28741c2426d84da 0xd242f9845d0e46 0x2d8435f807115be)))))) (q (q (q (q (q (w 0x28721d7c26d04ee 0x23ac1fc43e387c6 0x1afc1d783bf00a2 0x2b7c1d6827716c2) (w 0x13741c443bf84da 0x2d8435f8071077e 0x1a6c1a4826d04ee 0xd245b086bf00e2)) (q (w 0xcca1dfc26d04ee 0xfa61c6838300e2 0xcdc1c480851091 0x22645b0816b0666) (w 0x136413682770692 0x15244e143f3877e 0x16320c3c187111a 0xfa444c818706c6))) (q (q (w 0x9b40b58b6104ee 0x1364038838900a6 0x61e1f98349077e 0x11ac5ed850d1079) (w 0x22442a2888c84db 0x159c4d443bf8692 0x2bfc0138087077e 0xfd41f0826d080a)) (q (w 0xe241c183ad07e2 0x21e26c81870692 0x1f401388fd15fd 0x151429643ad8692) (w 0x9c018838d0996 0x1d3c5a984d90692 0x1632013cb5302d6 0x21c013842f09b2)))) (q (q (q (w 0x17a41b1870c804f 0x13641a4836d03aa 0x14342ef854a8063 0xdec1e380310c22) (w 0x21c0138a5f06d6 0x11aa013c4d90692 0x15c403983470eda 0x215457f8b5b06e2)) (q (w 0xd2401380030db6 0x37a013c4d9030e 0x106c2b8840717da 0x61c1a480270826) (w 0x2ce4007402789b2 0x257419a834700e6 0x2d3c4498571080a 0x13641a4816b0826))) (q (q (w 0xf841c34031804e 0x101c36b895d066a 0x21e26c834902d6 0x75600783e11269) (w 0xd1e26185451135 0x32419983370706 0x7540b5808715fe 0x9c018846708b6)) (q (w 0xe7a043c34909b2 0xc422d8087075a 0x9e26c8349004e 0x1b5c0ea834d072d) (w 0x228c57f83610ae2 0x7a426c816b133a 0x9b2018c349004e 0xcd41c1841307e2))))) (q (q (q (q (w 0x5ac1998393072e 0xd2401381e909b2 0xfac58340318062 0x15c4435408783aa) (w 0x21c01841d5869a 0x136401381d50692 0x25542e387c68063 0x13642b3858c810f)) (q (w 0xc41cd8b07068e 0x5ac01381e903aa 0x1b5a013c4d90692 0x1712018c407080a) (w 0x14ac2a7416b8612 0x9b60648b3e83ab 0x26fa036c06d07c5 0xd1e2d785ad0a66))) (q (q (w 0x213446a898f0849 0xd36238852306be 0x8821afc5dd15e5 0x2a6c3d642218af2) (w 0x14d21b1c4590f56 0xda435a436b87a6 0xda62b68431093a 0xc7a1b8c4dd163d)) (q (w 0x24c0f343118622 0x1902012c391004a 0x16e14487c100b6 0x16644ec86390b71) (w 0xbee17d88648127 0x9942c088c10535 0xe0e182872886f7 0x2dba1c3c9590b59)))) (q (q (q (w 0x49c059439187b6 0x253419882dd059e 0x35445989770ee2 0x76e0ed8362873f) (w 0xa0a0c5c18b06c5 0xe7a1d6c0c304d2 0x99c15a437586ea 0xdd43c188b2856b)) (q (w 0x15bc140437589ea 0x79c4ee831e873f 0x2edc1b143018602 0xf1e13289c6877f) (w 0x2aec08b85cb0501 0x1afa1f1c375083a 0xa655d811d0052 0xdd420e87490215))) (q (q (w 0xfa64b98abb022e 0xec45fd83e70139 0x239448e8195082e 0x92448a821f0d2e) (w 0x172c00880b10642 0xb741ba841d0216 0x2aec1f182cf05b6 0x2aec0444011822e)) (q (w 0x44044c11d13b6 0xfa4044401187d2 0x126c01283848113 0x1a44c3877f0ca2) (w 0x22408e88e500ea 0x4418d85ef10ce 0xf8c16782db05ba 0x1dcc085401187d2)))))))) (q (q (q (q (q (q (q (w 0x2aec08b8375083a 0x81a008c3e90022 0x20aa008c011038a 0x176c00840258bb6) (w 0x172c006891c8023 0xdd420e8abb022e 0x3e401440118022 0xbfc054851f0486)) (q (w 0x441f182db0ee2 0xa603783628023 0x1c5a008c0d50021 0xd8a034c5db100a) (w 0x24ba044c25b032e 0x17b4012409d8346 0x71607d876e804b 0x81e56688e311e9))) (q (q (w 0x22210fcaa71085 0x444098089897e 0x81c27a8a850af2 0x1fe42da4243843e) (w 0x146c12283108493 0x66411d42db8b66 0x16dc17182d31412 0x105c069886305b6)) (q (w 0x9244af846506a6 0x219c0088a8116e6 0x15942f188b9040e 0x87c54285790ad2) (w 0x66412187d08333 0x2a142bc85e31172 0xc343e44199843e 0x15a459b88b90ab6)))) (q (q (q (w 0x81e10f85e3150a 0x233c35f806d02ad 0x288c1c28277166e 0x15a454a818706de) (w 0x87c2f18199150a 0x195435584ec82af 0xe0408c80e10522 0x15e40ab83390822)) (q (w 0x2a540c382490b1e 0x96c54285650ad2 0xd8c10381a30022 0x87c2f18199111a) (w 0x2a142bc855b1056 0x8e402d4157843e 0x18c15e8637033a 0x10a435e80f100be))) (q (q (w 0xd6c3c086430a86 0x142c0bd81a304b6 0xe1c597405b8032 0x2612031c8d310a6) (w 0x61c3e2419986a2 0x1df41b142078f96 0x10a4340421f8746 0x23cc50142398da6)) (q (w 0x16c419423b82f6 0x163c3e8836309ae 0x21042f58667022a 0x55c00883130792) (w 0xa4202dcaa71076 0x4412d81a3097e 0x4561b18657154e 0x2622121caa70ed1))))) (q (q (q (q (w 0x90c0a5870512ae 0x2a9c3e888b9004a 0x914192424380b6 0xd3c262851d03be) (w 0x137c5db84390ace 0x16941218289022a 0x14c4553800d02ae 0x25f43a3424580b6)) (q (w 0x105c20980cf0892 0x15a45d683390523 0x444d6858d1056 0x55c27f84ab0dca) (w 0xd6c02d82451066 0xa4400842d3954e 0x20cc0ab84ff0dca 0x15a402d8aa7048a))) (q (q (w 0x27240f882ae8523 0x2eb441541f18ad2 0x1614148833903e2 0x91441984ab02ae) (w 0x2a9c1ad836d00b6 0x113c2d741f185a6 0x38430542918596 0x941488747104a)) (q (w 0x441ad81f10b16 0x13fc34786e5083a 0x16c55382451066 0x2141ab41f182ae) (w 0x7c4042c81309d2 0x90c553800d0512 0x7c408a824283e3 0x204c0448242822b)))) (q (q (q (w 0xd8c5268833030e 0x16c553801102ae 0x1c12044c1150d5e 0x1bc0e8824f027a) (w 0x33c06987470d4a 0xce40cd88cf082e 0x15a441980eb13f2 0x340ab858b16e6)) (q (w 0x22408a86b90d5e 0x23a2037caa700b6 0xf644c48377019e 0x16c1ad806f004a) (w 0x2a9c3b481150cf2 0x2a9c0068289010a 0x6aa02dc2430112 0x1be201837d1032))) (q (q (w 0x940d588251311 0x16c27a8aa7116e 0x28340378a96810b 0x2a9c02d84f5114e) (w 0x75c1b1405b810a 0x2cd4269862a80df 0x28a042c3670806 0x6b44234089803e)) (q (w 0x28e1328b830536 0x103404580750131 0xa6c07e80f90436 0x211c18480a312ce) (w 0x1e7414088d1061e 0x1604132872b0de2 0x5340b087f5000e 0x248204cc31302b2)))))) (q (q (q (q (q (w 0x6d414f41158b02 0x160413281150616 0x20740fb88c8822b 0x99418482e7011a) (w 0x11142e6413d8b02 0x13dc00787850266 0x9341f383ef08ae 0x11404689fb0136)) (q (w 0x246400741338096 0x3a0abc35f07ee 0x9543ff809f07ce 0x79c15a812502ae) (w 0x6cc4238133124e 0x12e15180450096 0x16041328115027a 0x4563838313000e))) (q (q (w 0x1ffc04f83e71301 0x85c2228762813f 0x4c442e878503be 0x2c04b83ef01b6) (w 0x3a04bc99d08c2 0x85c1e787630b3e 0x23c3c281ed04aa 0x27c04b809b011a)) (q (w 0x1440218461133a 0xc4c00380498092 0x52437681150e0e 0x26438e8709027e) (w 0x2340e6812880a3 0x1b52047c1e105ce 0x267a04bc71d0cfe 0x14438e80970bc2)))) (q (q (q (w 0x1c1c04c871d022a 0x1c240a486ed027e 0x1b5405782b480a3 0x23c379839f03ce) (w 0xdec15080a3035a 0x1c1c2c089c11182 0x91c0c282b2812f 0x6c4035829b0612)) (q (w 0x5243768051012e 0x16041328709027e 0x2472028c313000e 0x2d9a04bc265030a) (w 0x1b641cb8253012a 0x3e43f7807f0d7e 0x25c18488e70536 0xc4c003858104ca))) (q (q (w 0x1fe02883790132 0x25637081490819 0x3e40618581061d 0xde418987ef012a) (w 0x6d203fc05100fe 0x25648189b713ae 0x1a5c20640978b02 0x1bc404b80fd01f2)) (q (w 0x1fc0288155027e 0x27e42c875c812f 0x3f400a87790979 0x474051c9db01f2) (w 0x25c1898007113a 0x25c453940c380a2 0x1d418489670536 0x1b643ce808b011e))))) (q (q (q (q (w 0x3e406187410dfe 0x1c2c0826501fa 0x25c04f81490626 0x25404c805100fe) (w 0x1462c0805100fe 0xc2c28f407f96fe 0x118c06d408b836a 0xc2c23e848317b2)) (q (w 0x5143a58309011a 0x7b43ca408f8a7e 0x2340478461026a 0x22c5bd830905ce) (w 0x99403f874b0a7e 0x36a045c051028a 0xc24185808d08c2 0x1d2c045804b0e96))) (q (q (w 0x160418982650a7e 0x12e03f8051028a 0x6c40c680c70819 0x5b414f88e71182) (w 0x99403f804b0542 0x1d7402881450b02 0x12e028814502be 0x2f6424183e7093d)) (q (w 0x2bc05887a51682 0x1244cf840d0f76 0x6b41bd40498e96 0x1184024899d1286) (w 0x17843a5831304ca 0x514025875d0a7e 0x1cac028810d02be 0x126028814502a2)))) (q (q (q (w 0x2b22025cb950e11 0xcb4383405182a2 0x1fd410a405180a2 0x2f5c3fd871c80ff) (w 0x5409f840c8117 0x55403a86f0811b 0x1bba047c72b081a 0x4fc0a4801500ea)) (q (w 0x2aec08e80f9011e 0x1b3c03ac0d5022e 0x4ac18980070146 0x1d43ce811d00ea) (w 0x1d653286d8800f 0x1a5c047c7ed106d 0x1c07e80f900ea 0x3542be89bc800f))) (q (q (w 0x1bfa003c049000e 0x1c7203ac6ed02be 0x25ea04ac15b02c2 0x1c02487290092) (w 0x21040758832800f 0x12a417040499086 0x12142438384812f 0x27e58486a48133)) (q (w 0xcc2051c9ed0db1 0x23b436c40af90ce 0x30e1f883bc8163 0x1d2063c5d9088d) (w 0x13cc16b4075812a 0x36e2bf890e812b 0x1a42075c57f0731 0x9c2204115804e))))))) (q (q (q (q (q (q (w 0xb6019802c824b 0x5aa094c57d1551 0xb1438c41318b02 0x2ae05680aa8267) (w 0xda2056c17902c5 0x96c387413d8aca 0x55616f89408293 0xd8a0abc4e506c5)) (q (w 0x6141b14159848e 0x5ae127836282c7 0xd8a0b6c25106c5 0x13a41b1418589be) (w 0x6ae26d8362831b 0xd8a0d9c25306c5 0x8f41b141cd847e 0x71e0e3836283af))) (q (q (w 0xd8a041c08306c5 0x1dc1b1407980f2 0x1ae035836280ef 0xd8a039c07306c5) (w 0x7241b141898312 0x6b60d683628393 0xd8a0d7c1af06c5 0x73c1b1407d80fa)) (q (w 0x6c60d88362839f 0xd8a0e9c1d306c5 0x6e40da41d183a2 0x6560dc8194836b) (w 0x13aa0c9c1b90325 0x8040c941b98372 0x1f5a0c9c4c3098e 0x7b63ee81df830e)))) (q (q (q (w 0x163a0f8cba51625 0x55c5d241f782ae 0x2bc35f8b130403 0xe4c19a83590b4a) (w 0x1afa10bc8670736 0xd642d280af03e2 0x219c1cd8393066a 0xcd4057889883e3)) (q (w 0x22e411c421b90ce 0xb14271868506b6 0x86c02d868706b2 0x175c0f884d7042e) (w 0x2c4a0f8c6bf0d4a 0x1a940f88433140a 0xcd419983930736 0x2bc02d88670d0e))) (q (q (w 0x64a0f8c3590b4a 0x55c506421789ae 0x17ac4c6421b8d7e 0x37c56e86d90a5a) (w 0x1b5420180af130a 0x43a11cc6bf03e2 0x1a1c33386d30346 0x8e4271868502be)) (q (w 0x1b6410d82170d02 0x1afc4c280df15ba 0x7c436a8337015e 0xc456e410f8806) (w 0x2bc23087b10396 0x103210bc6bf0bde 0x540f886d50276 0x2343434015842e))))) (q (q (q (q (w 0x1654585408d802a 0x39452c8abd0b3a 0x150c25586750d16 0x229411d822906b6) (w 0x55c342868100ca 0xfec2c3870d09ae 0xc9c2f48add0ad2 0x43c36886bf0cc2)) (q (w 0x543438359058a 0x106c05a81f10daa 0x56057808d08c2 0x5436c81f103c9) (w 0x55c53f86a4802b 0x27c342408d8d7e 0x1b5435f808d0f66 0x2c6c058408d83e2))) (q (q (w 0x1afc04686d30afa 0x28a046c1f10daa 0x7c436a86bf120a 0x9d2046c08d0da2) (w 0x6e05d81130036 0xa40e48b5d0119 0x24046409f80f2 0x9ea004c013001e)) (q (w 0x262c0e181a50046 0xd6c34686310422 0x3e33b865300ca 0x1062009c52306d5) (w 0x7c0c14023939a 0x9745958273003f 0x28e3118613057a 0x9d2057c4ff02a9)))) (q (q (q (w 0x2bba058c0b704be 0x116c091404f809e 0x13e164804f1142 0x162a05dc88b180d) (w 0x10dc56d82990b82 0x1762bc810100ba 0x1aac2fa86b90041 0x8632a865711a6)) (q (w 0xbe44b586170631 0x48e0c28a0c81cb 0x1ce03e80730119 0x1f6a03ec15b0dfd) (w 0x60e03f815596d6 0x2ba40d2caa70fb5 0x7960c6858c8393 0x2c2441385790392))) (q (q (w 0x1224036807c83e3 0x1f6c17b85710826 0x13741a485db160e 0x2340f88821178a) (w 0x15e44ce80d90192 0x274203ec5a51612 0x209a064c6b707a2 0x14040a440d99612)) (q (w 0x2b20a4c6830c7e 0x255c4ca40ad85ea 0x16c3ed87c90eba 0x68c072875c83e3) (w 0x7c602d87db03e2 0x68c17c86631421 0x4cc2ba84b2842f 0x86e10b8133856e)))))) (q (q (q (q (q (w 0x8a6233834f0835 0x23211cc05b1355 0x4a62ba84070252 0xba211cc2390e81) (w 0xa343368a89015a 0x191c32686070bea 0xa6a056c1a304b6 0x2aa447084b1036a)) (q (w 0x442c08265078e 0x13ec50d423b81aa 0x191c49c88d50dd2 0x8fe0c28a78847b) (w 0xe9c37f86c30721 0x9160c480a88487 0x1d02123c18d14f1 0x27c08d424d827e))) (q (q (w 0x23403c811c813f 0x9460ab8a7e849f 0xbda129c0ef11b5 0x13744d481910ace) (w 0xd544cc42558692 0x97e3ce874084bb 0x22b213ac18b1321 0x61413a427b830a)) (q (w 0x2a409482a684eb 0xa464cb88ad01aa 0x232150c5b10e99 0x2082151c9af0e5a) (w 0x15c40c942a7978a 0xace2018ab28327 0x11e02180471349 0x6d614e82190369)))) (q (q (q (w 0x40e13581031006 0xa7a10cc5f11789 0x1b6407c826b036a 0x6d62be807100f6) (w 0x27a135c57d03c9 0x90a04fc8ad0afa 0x13e44ab84ff058a 0x1d74122882b049a)) (q (w 0x3f407c8c01011a 0x22b40ab8827013e 0x16c3ed827b1042 0xe9c32a87a0813f) (w 0x1fa41574243858a 0x4cc1d389ef0d16 0x15e427c858d0486 0x1f2402d87db083a))) (q (q (w 0x38440484af013e 0x27c0678978813f 0x27e02d87db1056 0x209c0ab8a7f1055) (w 0x8fc415409f813e 0x46c0148c008487 0x90c4104245822e 0x1ba04fc245013e)) (q (w 0x20aa109c1db0426 0x634121c58d0af2 0x97c143409f813e 0x1d7410b82b7058e) (w 0x2ba427f837f02e6 0x8c441585551052 0x16c3ed84e3104e 0x91626e8821013e))))) (q (q (q (q (w 0x232c14d80c90e61 0xadc1848173006a 0x34421a88d90506 0x20a457484ff04ca) (w 0x16c3ed87890aaa 0x1b64415857d0956 0x9143e480fd01f2 0x138c41384dd1042)) (q (w 0x32608d809f0486 0x13fc1bf81730759 0x20a4413882115d2 0x15e42aa8b091352) (w 0x8bc415805b0fb6 0x1ec3e486ff011a 0x32403881b50102 0x1c604f805b0fb6))) (q (q (w 0xc5435e8637123d 0x68c42d87810852 0x217c0dc407b86b6 0x1c404f84af0b1a) (w 0x86c3ae40818af2 0x1c406a858d09f2 0x27c02d87db0af2 0x204410878b104e)) (q (w 0x13e40f882388193 0x20843c58827013e 0x4ac04440d18102 0xb144b082391222) (w 0x65c07a84f9021a 0x209c064825b015a 0x1c440488230f16 0x16c3ed80811042)))) (q (q (q (w 0x155c2d6409f813e 0x1f2406882908193 0x1c40408821013e 0x83c48f40719056) (w 0x232040c2251542 0xa403c81cf075a 0x1661088058813f 0x13741a481930825)) (q (w 0x142c0bf84b481a3 0x79c0b181da81f3 0x9e207ec1af008a 0x1adc49c872f02ca) (w 0x74a0b2c17b0d7a 0x11f425140fd81fa 0xf94004419388a6 0x27940968008835f))) (q (q (w 0x27a43c941b5936a 0x73e422856107fa 0x129425084530185 0x120c23e800883e3) (w 0x520f8c8df03e2 0x74200ac02900f2 0x2032014c1b100d6 0x1c440a40798412)) (q (w 0x83e289800880e3 0x112c22685a70f51 0x214c46a80c88437 0xa5c15481d08193) (w 0x1bc02982128473 0x5ac04181da80a7 0x1c6038871c80df 0x9fa041c3ed0011))))))))) (q (q (q (q (q (q (q (q (w 0x27dc142421384ce 0x4438940d781ae 0x96c38840118f7e 0x91615e8a328487) (w 0x2c8a126c2c50c95 0x15fc59a8099010a 0x2e4439d408590ce 0x29608f80a484bf)) (q (w 0x47e20180d50761 0x80a13cc2c512e9 0x40c352420392c6 0x40438442978b06) (w 0x884242820e853b 0x83e433852710e6 0x26404985191395 0x21cc11088830b9e))) (q (q (w 0x24e10788670af6 0x2ae00484ad0155 0x258c46180cf0fe9 0x6142c4420f8892) (w 0x5ec25c87968553 0xb4e3c58098856b 0x30216bc34b0e51 0x135c50640c184b6)) (q (w 0x20ac3c5882085b7 0x17a436487c285bf 0x60c41540838106 0xad615a883285c3) (w 0x854240897b05ad 0x219c09585c31186 0xf0c09e8a76842b 0x31c240849d0186)))) (q (q (q (w 0x2d2c10a413d8bb2 0x40a10ac20f0892 0x22005c57b0016 0x392081c3e707de) (w 0xd1405540e58346 0x37c1598b0516ae 0x230c57586db0ffa 0x2ae2bd840315aa)) (q (w 0x4f424e83430105 0x2aa041c5d90902 0xad206fc2150892 0x11ec19c80b517f6) (w 0x170c56a88c308fe 0x25e404187470586 0x5455b413d90ce 0x230c57580c5011a))) (q (q (w 0x37c09e80c58806 0x37e1078449042a 0x7da035c06b0119 0xbb43ed413d8bd6) (w 0x13443b809a83ef 0x169444088b6809b 0x2a9c4b2409b81be 0xd3c1698964841f)) (q (w 0x8564338ad50b86 0xa642b7821d0b89 0xf643cf421d918a 0x2b3c0e884ff0d56) (w 0x20cc0248813008e 0x244c420800d1086 0x79419c813d077e 0x2b5446180ab16d6))))) (q (q (q (q (w 0x163a023c57b0806 0x83c5f74049831a 0x1c4c060871e8157 0xce405a88b917f6) (w 0x11c2ed8485090e 0x1ca42e18ad51186 0x112404d80ab0e2a 0x20aa023c86701be)) (q (w 0x37c02387db16d6 0x11ec23f8394808f 0x1f9c4d080468137 0x1124023808301be) (w 0x2ae43385c2808f 0x1f9a041c0830fcd 0x1f94049c05b0126 0x1f6c2248737089e))) (q (q (w 0x2d2c023805b01be 0x16c04180470892 0x11e22480df008e 0x20e233845b0011) (w 0xc82060c86703cd 0x219c16840df90ce 0x83e433830883cf 0x250a14cc867072d)) (q (w 0x219c3c342b590ce 0xb4643382d88587 0xaaa0fdc86703f5 0x219c12042ab90ce) (w 0xb4e433874e8483 0x1dda16cc86710c5 0x219c2a942e390ce 0x646433819085cf)))) (q (q (q (w 0x4c217ac8670ac5 0x219c110413190ce 0xbfe43388be8443 0xc02034c86700d1) (w 0x219c027430190ce 0xa8e43382a2809f 0x95211cc8670471 0x219c07e425590ce)) (q (w 0x9242cd895e81fb 0x34e06981988493 0x14e4112819f1219 0x8962ed82a8833f) (w 0x9220f7c1ef0e6d 0xaa4124c5990806 0xc2628a857b0b9e 0xc365f78b6b0a29))) (q (q (w 0x244c14e813f0e0d 0x1bb438980290566 0x1e644b081730446 0x1b1c05a8ae314d2) (w 0x1b9420b89390d5a 0x144419c86e90dc6 0x100c5b587150a6e 0x1c9c091871f09fe)) (q (w 0xc3439283d90612 0xa62bd80470a2a 0x1a9c49b825d0929 0xf6430e861f0cf2) (w 0x24dc35084948447 0x26942a6835508da 0x1d4212ec3d90af6 0x2ccc33e865b0376)))))) (q (q (q (q (q (w 0x66420b81050672 0x9740708113016a 0xf640328223028e 0x14f412e41058806) (w 0x1c12111c0650446 0x1ac402686f70bb6 0xbc0018a5508da 0x105c15783390056)) (q (w 0x88c05a815d02be 0x100c08281b90b0e 0x2f9c032857b07b2 0xbe0dc858c8057) (w 0x1c52026c02b0e51 0x1343fa8105954e 0xa602380290056 0x2dac0ba402b9026))) (q (q (w 0xa6014802b0e36 0x20aa015caa71025 0x25ec3f3404d9342 0x136394804d02eb) (w 0xa40268a9b0305 0x13643788088053 0x2ad422f809b05a5 0x26c22e80088307)) (q (w 0x16c101409b88fe 0xa42018b3704bb 0x20ac014805b0cde 0x3fc54b8108853b) (w 0x4260e280150236 0x100c080870b00b9 0x16c084894680bb 0x2d44b087c88203)))) (q (q (q (w 0x1ba44c2805d1272 0x13fc29b85110672 0x209c3ed882111ea 0x11c14e85550202) (w 0x406014812300b6 0x2c9c51b82d90239 0x15ec2c580c5092e 0xa408081c5002a)) (q (w 0xa6407f8b04818b 0x2cdc04980d312be 0x22dc2c685f10372 0x71402d857b0806) (w 0x40611e8b2e8127 0x24e415826f0125 0x1da2084c05b0fcd 0x314084855b01ca))) (q (q (w 0x26c478411b8052 0x1f442ad8ae91066 0x24c08487c30236 0x209a049c029018a) (w 0x16c08dc7e302de 0x24e0498840847b 0x2d406782790201 0x2644d283b106aa)) (q (w 0x34c0878b2701fe 0x34e02d857b0806 0x2b043f288d70fba 0x1efa080c05b038a) (w 0x40602d810100ba 0x43e3ae80e51051 0x1d9c57480d30975 0x714560810f029a))))) (q (q (q (q (w 0x5343e440d38202 0x404069805d0ea2 0x24c457823d115e 0xa60628029008e) (w 0xa4049c57b03c9 0x39c46d8b70818b 0x15ec2c6836d0ed2 0x34e06280290e52)) (q (w 0x2c1a073c4890751 0x40624489130782 0x1f42087c0331055 0x8f642187e7162e) (w 0xd245a984dd0201 0x248c3a3410196ae 0x28d414b883310d2 0x29c20187d114ae))) (q (q (w 0xa4069823d06da 0xa9431a40d3818a 0x68c281894911ee 0x210441982ef118e) (w 0x34a11ec25b0e52 0xcc4c142978fea 0x34e01480d3052e 0xa406980330e39)) (q (w 0x176c49540d3852e 0x1d9a14bc57b178a 0x96c0d188c71492 0x1d4214cc7cf1062) (w 0x29c14c875f11ae 0x119c3a1429d86da 0xd1446984130f6a 0x36c52480090caa)))) (q (q (q (w 0x1f2c2ed825b0346 0x36e20182c90fba 0x13c24488950011 0x36c3be88d71152) (w 0xb242018299053a 0xa5c042836d014e 0x9e452b80e6809f 0x1f943be82c90806)) (q (w 0xa5c0278b6b0fba 0x13e1b680a7010a 0x1c5206dc0850e4d 0xcc0aa40e796d6) (w 0x57c027c0e7009e 0x209c0e4882081cf 0x40404541558066 0x23d2080c04f06e2))) (q (q (w 0x404073808502aa 0x1c7c57480da81cf 0x13c0738725146a 0x13e01480c501a6) (w 0x77a062c3730f7d 0x1f92069c05b06da 0x36e02d887f0492 0x1f7406d88d70189)) (q (w 0xdb4053810901a6 0x13a062c09300b6 0x302a069c029030e 0x23dc06dc62d0572) (w 0x68c41985031292 0x23e2073c25b05de 0x31404980e706e6 0x39c01987c88203))))))) (q (q (q (q (q (q (w 0x34c0808093018a 0x13c1b98029009e 0xdcc3e640338052 0xce01988408203) (w 0x6447b88970ecd 0x68c0a6875f15d2 0x2143e7415584b6 0xdcc0aa87cb15d2)) (q (w 0x20820aac093018a 0x2ba427c41df9536 0x314049815503be 0xfe2ca803e82ab) (w 0x1324126850b0d6e 0x64042883f058a 0x24c0bd80c504b6 0xcc0aa882f0202))) (q (q (w 0x11c014804f01a6 0xce19f81808053 0x13e0e981b703b5 0xbb4042ca6b0051) (w 0x24c48287da8127 0x22042c029010a 0x1c2a049c5270ba2 0x100c1578a63000a)) (q (w 0xcc0b8400581d6 0x3160af80848067 0xa4069c9051055 0x21447f80c5818a) (w 0x214482871c810b 0xa45308029018a 0x3161378108810b 0xd541d040d381a6)))) (q (q (q (w 0x193c4c2884b0672 0x1efc3ee8403019e 0x9c2080c05d00b6 0x292c13c80b50066) (w 0x5ec255825b0202 0x1f5c3ee87bf0fca 0x17420180eb00b6 0x20c4010896a8067)) (q (w 0xfa010c1a30ece 0x640b2824d0a16 0xb140a6875f02f6 0xcc47c825b0042) (w 0x174533809302ae 0x34c075878b0806 0x2ec5134021891a 0x1f6c3e482f9058a))) (q (q (w 0x24143ae88f505be 0x944075805b0126 0x34c01085d71172 0x84062810e8043) (w 0x21401084e314ce 0x1b12010c0470052 0xa61188b51001e 0xddc0a381110419)) (q (w 0x284a019c35b07b2 0x1b0c040403f857a 0xb4452740478c5e 0x213445a827280bb) (w 0x44c30d861911a6 0x96c0d185bc8103 0x125434f8884810b 0x11a402e409387b2))))) (q (q (q (q (w 0x2761ad809c80bb 0x1284253847d0205 0x280c452862e8177 0x34e2ee81f0818b) (w 0x213446a86770001 0x50412e870881d7 0x38410e410182a6 0x29c429083cb15a2)) (q (w 0x426294856f1712 0x28c4383805b03dd 0x12ac08441018202 0xc142ed835b0af2) (w 0x40426080708213 0x16c3ef41018042 0x16c394410f8e42 0x16c3ee41118fce))) (q (q (w 0x61c41841138e3e 0x173c45c41418e4e 0x61c586871482ab 0x84267416589ba) (w 0x6de2ad81008303 0x53c191816b0e09 0x1fdc17985ed154e 0x11e20efc2cb0172)) (q (w 0x10ac34c83fd0a46 0x1642fd828b0276 0x3bc3eb835b0102 0x2cbc323884d0fee) (w 0x12340ef82cb0172 0x1efc55387d080b3 0x6ea02cc7c100b2 0x3bc59786470c0e)))) (q (q (q (w 0x194043808083bf 0x2e401081df0f8a 0x1c02040c2cb0302 0xbcc0a7832302d6) (w 0x1f343f187f70bda 0x6dc165808100b2 0x16608081810172 0x40402c89a70931)) (q (w 0x20654d811080b3 0x1c9202cc10100b2 0x1da2043c7e300b6 0x164080813f1536) (w 0x53e09f876480b3 0x1f9a024c5ed0091 0x634024816b963e 0x17b446b89f48303))) (q (q (w 0x7be01087d90f8e 0x161a106c1151789 0xdb45e187cb022a 0x5ec0ec8a4c843b) (w 0x1efc2f6821d03b3 0xb2c2d280b903be 0x235c106811283bf 0x169438a87130bda)) (q (w 0x7b649181ec841b 0xdb40ef820d00b6 0xdb4053818103de 0x77e26e816a8303) (w 0x7660ef81d90fb9 0x269c0ec81ed0e29 0x29c0c0826b06da 0x6dc080805906da)))))) (q (q (q (q (q (w 0x20cc1d78b4c8303 0xdb458f8151043e 0x1640c682cb0202 0x6040a78181036e) (w 0x137408a858c83b3 0x1f2c072875e822b 0x1af401e41df95d2 0x2f448b850b144e)) (q (w 0x1f3441781a30032 0x4540ef88351036 0x169402c81010042 0x7640c081b70596) (w 0x4fc197875e807b 0x60401e805915d2 0x2f1201ec1d9036e 0xf40a740598bb2))) (q (q (w 0x2a6c3a3403d8302 0x7ea01ec03d0202 0x210c44082e508d2 0x21fc2c540bd8fce) (w 0xf405e81018af2 0x4560dc8588817b 0x2f209fc7750441 0x53e05e898302be)) (q (w 0xe34209857105ed 0x8843b441818692 0x13f418b41b788d2 0x196c3638873051e) (w 0x10ac349868f0ed2 0x96c0a681b708da 0x6de1ec835b08d2 0x14d429081310ea1)))) (q (q (q (w 0x1edc3c684fd0d82 0x15e42cc85cf10e6 0xf640db814d0ed2 0x472098c46906b6) (w 0x25a400ac0cf002a 0x6de0a7803d0e36 0x4c4070882500fd 0x1ca41c58b3680ff)) (q (w 0x1fc0db8247031a 0x53c038803d09ea 0x1c43d180bd0042 0x1fe05e8021029e) (w 0x4fa098c5550479 0x34209fc5990b9e 0xe7409440d195de 0xb5c00b87d1166e))) (q (q (w 0x5e234812b0e52 0x1edc27e86c10a75 0x15e42cc85cf10e6 0xd6c1ec8085002e) (w 0x6de234823106da 0xeca0ecc129166d 0x204c0efc0cf0b9e 0x4c20f6c4690e36)) (q (w 0x11a406880e703be 0xb5c0ec87d081cf 0x39c09f812b0e52 0x11a40f6845501a2) (w 0x2f403f814f007a 0x2de412f40e78042 0x17c29280bf0bfa 0x27407880ad0f1e))))) (q (q (q (q (w 0xca411881a301ea 0x254a02fc3d906b6 0xbcc42688d50f4e 0x13f429d86090d82) (w 0x88443982b708da 0x5c2bc85cf1106 0xf6427881b700be 0x4ac23480e706da)) (q (w 0x1fc11884f5007a 0x2f4010814f00e2 0x255c0b08702802f 0x21405fc7cf013b) (w 0x17c05f408586b6 0x1c9c41c812b010a 0x10545778128810b 0xb0406d40bf819e))) (q (q (w 0x96c05682e91632 0x5040bd809d0f9e 0x20e439380851022 0x1fc0a78071002e) (w 0x2f401084f5007a 0x4a41ce81b8802f 0x1fe06788ad017e 0x1c9406789450765)) (q (w 0x5c41f8469029e 0x294a00bc55b007a 0x71c18f40858042 0x15bc4f389d503ce) (w 0x2761828b890b92 0x2f601080851029 0x1a4173830703cd 0x574236882d0de2)))) (q (q (q (w 0xf4010875308e6 0xca06dc0bd08e6 0x180433c86c70412 0xd6c077842b0d1e) (w 0x1bc42ed82408067 0x51c0ae87510ed2 0x5c05e80db0066 0xce495894f007a)) (q (w 0x34037815d0e09 0x1222037c18d161a 0x6041c48a5f06ca 0x6341a4826d00e6) (w 0xcc037892a81b7 0xa3c13186588067 0x4e409b86150bfe 0x3a419f833b071e))) (q (q (w 0x1be12d847708ea 0x10435481391201 0x2743e481a900de 0x13fc41187f108da) (w 0x1061ad875d01d2 0x284c1ff80b70149 0x6c28480f901c6 0x187c49c86ab05f6)) (q (w 0x1a4c345825b0cb6 0x242456887c9034e 0xd6c02081091622 0x1d7440484ab01d2) (w 0x8942c481e51042 0x1f6c41580250af2 0x2f401987f11046 0x1e200dc017007a)))))))) (q (q (q (q (q (q (q (w 0x4a019c09510da 0x6a009c8751156 0x29a00dc5070ef6 0x3b42fc404182be) (w 0x16a45c0826113d2 0x123c122863d0a82 0x73a037c75508de 0x1bc42789cf089a)) (q (w 0x1a8c10882090456 0x214c426834d0d96 0x19cc33d86791272 0x24dc0cf867d0cea) (w 0xd6c1ec8065028e 0x6c0428017129e 0x2f0c58687d080df 0x26a4419407986da))) (q (q (w 0x1d4c03c857d154e 0x17f409085a080f3 0x91429c86410c42 0x214c51786c713d2) (w 0x195432b865911a6 0x1ebc0d48427083e 0x17f204ac25b01de 0x19040588b8113d2)) (q (w 0x11c49c86e500ae 0x1acc35782bd0c5e 0x29343be80af02d2 0x1e4023c4ff02f6) (w 0x11bc248848f012a 0x5c04281470256 0xe9401f4057807a 0x1ae403184d112de)))) (q (q (q (w 0x15741fe86dd0d3a 0x195432b855907f6 0x68c2138929153e 0x86a01fc25b01de) (w 0x11c15e86c30926 0x1e43be80af02d2 0x1bc0a38057007e 0xfe00b801b010a)) (q (w 0xfc3ef8aa71075 0x1a201fc15f0df2 0x1ecc3e4882b060a 0x246a023c46d1012) (w 0xee42cb83d50a0a 0x3c37186c50876 0xb141188ae9028a 0x208c3f880470fb6))) (q (q (w 0x2444c540479012 0x19f43398637109a 0x1bfc1ed8233147a 0xd6c01283050482) (w 0x15e41587b30f92 0x141449c884d039d 0x246c33e86730a46 0x1b141ad8a3d0052)) (q (w 0xa65748231001e 0x70c32980970775 0x1a3c31b86790d72 0x211427e85330d26) (w 0x1942c983fd1522 0x180442240638462 0x16b41a385590d76 0xf4c1ea806308a2))))) (q (q (q (q (w 0x3c41086e30052 0x1f6c162823115d2 0x20241ad804700ae 0x3e41187f10256) (w 0x942bc81c9054d 0x1f410c40259056 0x1374233812509de 0x2ba4410834901a2)) (q (w 0x205400785a50fb6 0x5c00d803f0042 0x20540078025007a 0x5c01e8021007e) (w 0x1d4a007c5070036 0x96384801b80b6 0x28bc54482450f21 0x19f433a865b10a6))) (q (q (w 0x11bc34a866913a6 0xa612d835b08e2 0x144436e80eb0dc5 0xf6419480290a0a) (w 0xddc292803a8053 0x19dc20089f90002 0x1b74371884d11aa 0xd6c0b0848f0a22)) (q (w 0x202a000c4ff07b2 0x7a01fc813047e 0x180c266851103e6 0x19a44e9867510a6) (w 0x7e16286950c4a 0x19c01d80390aed 0x8b4051860d0c4e 0xddc29d833d044e)))) (q (q (q (w 0x235433b86c71276 0x1b8c3728939109a 0x141428886e90dba 0x5842478029003e) (w 0xca401f835b07b2 0xcec3148000803f 0xca400f84ab175a 0xc4c3ac803306b6)) (q (w 0x13d40388473004a 0x600b800f0042 0x8dc355885303d5 0x19140a5868b14d2) (w 0x18ec215832b034e 0xcfc19d80f3020e 0x1c2400988570e26 0x12ac27f8109175a))) (q (q (w 0xca438a82250226 0x15e41ec835b0e42 0xd7407b401f8e52 0x24e4426891104e6) (w 0xa612d867d0ce6 0x105c22483fb1109 0x12ac5d683390836 0x444067823f0226)) (q (w 0x1f5a00fc35b003e 0x7c01cc71b00b6 0x743078066803f 0x24ec4e983770ce2) (w 0x1c4c0468029006e 0x4ac38f827b169e 0x58400a889307b2 0x102c50940159126)))))) (q (q (q (q (q (w 0x22240bf85f90d16 0xfec0b38037108a 0x106c20980b51226 0x4c19c833f0d06) (w 0x5425584ff175a 0xd6c224844d0066 0xf643b5814d0126 0xd0416283130652)) (q (w 0x5c27a803d003e 0x4010800f00e2 0x16342bc87688003 0x7942bc8110802b) (w 0x5200ec001001e 0x740a68001031a 0x6010800f00e2 0x1bb200ac25b0d99))) (q (q (w 0x5438982410296 0x1c542ed87090e2a 0x17c0cb401d8e52 0x19dc3de401f84b6) (w 0x32433940298d2a 0x21b428840378cea 0xdc54385051236 0xd6c1ec846d091e)) (q (w 0x1c6a01bcae9058a 0x1c427a803d003a 0x760008021001e 0x1efc4ab814b0ded) (w 0x16c3eb801b002a 0x1c427a803d003a 0x6e0008021001e 0x182433285050051)))) (q (q (q (w 0x2ba411882c50632 0x15e401b401d87b2 0x1da41ad801d05e6 0x1fc3a8401d88e6) (w 0x24c224814d082a 0xca4095801f003a 0xcc47f80cf058a 0x6c00b84f50626)) (q (w 0x3c01080710002 0x224494401d807a 0xf5c485401f8342 0x7c2ac83fd0292) (w 0x90c4b0891102f2 0x1f1412d81a3015a 0x19ac0b086fd12ae 0x202c1148009076e))) (q (q (w 0xb14194812b003a 0x33c1b08ae90462 0x13d4189803311fe 0x84038801b002e) (w 0x6e01e8001001e 0x235c08981650221 0x7e0828110803b 0x255c37b814b0ea5)) (q (w 0x7400f805b0f7e 0x8403880010036 0x7601e8017001e 0xdb44478a790e51) (w 0xa60c3875e803f 0x7457480e5003e 0x3c00d8001002e 0xce1038712803f))))) (q (q (q (q (w 0x494489806d00e9 0xd24068848908ce 0xde57485a50e3e 0xcc01b8957011d) (w 0xdb400e8ae9003e 0x5c01e80010036 0x5bc0434001801e 0x8400780710002)) (q (w 0x3e01086488003 0xeaa00dc1850b1d 0x162c2b48add15d6 0x7623085ed094e) (w 0x7e2ec86eb0b55 0x6c00e40338fce 0x424c801b8bda 0xbd438a401d807a))) (q (q (w 0x8400f881e806f 0x7e01e800108c2 0x454d897b0039 0x1764375804a8077) (w 0xbd401fc4610e52 0x401e801d0076 0x1844fe81c0803b 0x17d42f688130dd6)) (q (w 0x109c3d986570fae 0xf4230800f0346 0xee086801d0002 0xc4c00f8a9b04f9) (w 0x7e00e80010076 0x1bac3a881430de9 0x11842f689a70fa2 0x401e84610066)))) (q (q (q (w 0x5143ad401f803e 0x176437586f08067 0x11840a2815b12f6 0x7e000803d003e) (w 0x286c2ae8a070859 0x195c32c86b90c02 0x176401280f30376 0xee230835b0222)) (q (w 0x11e02d89a70e25 0xfc01c803b006e 0x7400f84f505ea 0x7601e80010042) (w 0x1240c68b1f02e9 0x20ca00fc001003a 0x235c3ee85ed03e2 0x7400f80d1002e))) (q (q (w 0xde01e800108c2 0x17b44d381f10fa1 0xec21087e68077 0xf4000801d006e) (w 0xdc5748be0806f 0x7400b801f01a2 0x7e01e800108c2 0xde17a80490e29)) (q (w 0x11c3df80bf0e29 0xdc068811311ae 0xf40008461002e 0x20ca01bc01f003a) (w 0x840c680db163e 0x410f85a5007a 0x5c01b82c506da 0x20ca01dc01f003a))))))) (q (q (q (q (w 0x87c01d80d10842 0xdb400f8037058a 0x42308017003a 0x2c7c420401f807a) (w 0x2f7c0534037831a 0x1fac3b2403b86da 0x195401d8725017e 0xdc068882f114a)) (q (w 0x741b680a7058a 0x4230801f1036 0x600b803d0042 0x115a00bc5790449) (w 0x763758103124a 0x205c40f88a700b1 0x84019800e803f 0xce0a98734801f))) (q (q (w 0xde000825115ad 0x201dc07700d5 0x55c01b816b027a 0x156c01b403d8002) (w 0x2e44bf8414807f 0x20043b4404b816a 0x161c53f85690096 0xb140008157001e)) (q (w 0x24fc01b803f007a 0x40ab85a3007a 0xf42f48036807b 0x1ecc3a840378002) (w 0xf601b800f028e 0x3bc46d80270fb9 0xf41e487d70f7e 0xdc00780010a62)))) (q (q (q (w 0x1bd42308590807b 0x1d4409d81430e6a 0xdc00087b30f92 0x1f6a01fc03d001e) (w 0xfc1e487d7141e 0xf60008531007a 0xdc01e87b3127d 0x226c404403d801e)) (q (w 0xfe47a85df040a 0x12e40980271065 0x175c3c5889b1015 0x2c243e240578096) (w 0x3c02b82530fa2 0x3e01b8001007a 0x40a982e30e55 0x51c3a98147001e))) (q (q (w 0x269c17184c0807b 0x15e01e800f0002 0x16ac09d89b10b21 0xf402b87db0ea6) (w 0x17a4562403d8002 0x135c4cd880880af 0x17a43864059804e 0x164405882100bf)) (q (w 0x18e0af803c80c3 0x15e41980571055 0x15c3ae87570ebd 0x18c000800f0afa) (w 0x2bc03d028a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966133),(2,77077433684114104705548436),(3,12281454644),(4,14631420108),(5,118209782112297),(6,2080933),(7,12214247449),(8,819690320177823768),(9,4169450604949290999881),(10,3210062261838386896927),(11,140203102052392),(12,486444288784637993),(13,1013419880274436136),(14,77380661375801479310581905),(15,1013427577392234582),(16,1761333),(17,990899681168097332),(18,4295213080),(19,16175112393),(20,110511187066910),(21,13423353928),(22,140752589668567),(23,1108017465030934569),(24,14161658060),(25,819740900598399001),(27,3557097497),(28,109955995140120),(29,80274080735272),(30,4295401497),(31,132499473432648),(32,1080925489730224153),(35,123708010577944),(36,123708548587560),(37,139654150783048),(38,13422559304),(39,8560109002102114910248),(40,10470228033),(41,8560185566593643773992),(43,6711320601),(44,1108018014853005384),(45,1581209),(46,1148557009375125661),(47,135256105296073),(48,1108018006195961928),(49,6509994009),(56,123159664394264),(57,110510717607976),(61,30528587007536722740682793),(64,15100018712),(65,14832746653),(67,131948912050200),(69,123155772538945),(70,9798992004),(76,1148549861341847756),(77,1031448024693031127),(79,1049422835011190824),(80,139648446504985),(83,131948912115776),(84,100616321048628),(85,14899970263),(89,968358592548855860),(93,1153061707440685201),(96,12483674284),(97,123709689569481),(98,66494646591352611860193288),(99,140203840512219),(101,10000425012),(102,1112516666678870180),(105,140203907621065),(106,10268876852),(107,8117414167029220417588),(108,1148541063771586656),(110,10000310324),(111,106115557081140),(126,70124560519167615516966952),(128,17113776192),(130,140197933613080),(135,7181172760),(136,17046175768),(137,125351036977176),(138,9445840983204321361961),(141,131956429291632),(143,118211258556468),(145,15369691176),(147,121508518396059),(150,140753663434957),(151,106115154288692),(153,576940510243338227585540137012),(170,17114833079),(171,16175145000),(172,97318390079528),(177,95118829191208),(182,132504104607784),(184,11400542731354994188292),(193,1139536614907371669),(194,15638241320),(195,15369576601),(196,90718635196456),(197,125905154768936),(198,15638011944),(199,125905692565556),(200,72544109497566629081940020),(201,1153061707440677072),(202,1026915284114505769),(204,125908510998661),(206,15975128093302922223652),(210,140202765713472),(213,132506789388328),(214,100617059360808),(215,1085491219885859020),(216,100616522227752),(217,132503030603816),(218,140753663434967),(220,1080992018976014377),(222,1153061708514468047),(223,881502772208323254499223568389),(226,118210923012243),(229,140752589652175),(230,132503030849576),(232,792724804889280552),(233,1044931881714614312),(234,72846488539933675336630447),(235,97318524297256),(237,1044931881580167208),(238,32038895686789422668677150),(241,135800693096500),(242,16510427176),(244,13154541620),(248,140754602959049),(251,123158188458048),(256,16175079464),(257,12886179937),(258,2072801),(261,869298640253255708),(263,140200551833772),(265,103366643712052),(266,1031445275376099353),(267,34155364430349064466669599),(273,532348372626200353081106046996),(276,125907839983764),(282,11007057972),(284,57733181580107307199561768),(285,77078318983690263485382697),(291,17114406952),(293,125906027847732),(295,689132116647133224),(296,17114734632),(298,1135039062862274612),(299,39881545949709296881284768027238563976),(306,12282388532),(307,12550823988),(308,12013690932),(311,17046446145),(314,125904349462568),(315,115462211051653),(317,15369429032),(318,9371846757202373451801),(319,103366039732276),(320,103366039601204),(321,97867541938228),(322,846774597487591476),(323,103365100077108),(328,1031434278112796724),(329,11437274089914821238809),(336,9482765980053840011316),(337,9076766458802244567172),(340,140753999011880),(341,140204712583220),(343,1026936177184374916),(344,83568722632727),(346,97868213100596),(349,900805692213436441),(351,968389382028697748),(353,9445881505702342967468),(356,140202162643145),(358,140204712927451),(359,106115557187636),(362,103916399468596),(365,16175112407),(366,106115556941876),(368,123159731961952),(373,139100905775156),(374,105563317608512),(376,9408969986661927780404),(378,15100780697),(379,76171182117838041390915780),(382,16912449561),(383,968384434159108228),(384,633902378359595161836838142124),(398,16175112417),(447,3984951613723418894372),(449,869299743725125656),(463,138001326964788),(467,15385251158945677746236),(474,1135037413527888044),(479,16510656552),(482,106113879220276),(484,12952928328),(486,85772108308511),(494,13577312604388260651025),(495,140748495421492),(516,8412661163494734856244),(519,8744788131264694026292),(529,139648446242841),(532,30528070485189111212056617),(543,16175079607),(545,140752589643931),(581,1144037465621504206),(588,15101067328),(598,1868003),(600,1135012671898640540),(601,8597128604234179313716),(603,135256105328833),(618,124831036756698566002024486),(627,1031430429486719028),(634,1753174),(640,14647106643980540108804),(647,140750911381556),(663,139103322169492),(671,9664208921),(680,17045889049),(682,2089213),(687,3210062270084858322966),(697,127558717841460),(712,132506252443793),(733,1139548160517439645),(735,9371337842747899289641),(744,140204713058509),(745,138548733771828),(746,1026930676136566916),(752,123709487816756),(754,139650862424089),(755,139653009350681),(761,125909182669001),(763,53802659772108898908733492),(765,1540278906820042774),(770,3468379739160842674198),(771,3383607),(776,1135030266232430748),(793,391851654179504153),(804,14362001472),(813,3547447),(814,17046929433),(815,120960708747316),(822,1396163716931960851),(833,14610298737421724516418),(836,2924887),(843,84122371399732),(853,3416421),(879,1126035161940942995),(883,16175112375),(893,138546787024920),(902,140753999110345),(921,9408979023553701355727),(924,100062068129817),(957,15032918041),(960,13208323668172058583081),(965,17114734821),(973,140754468184116),(974,86321931657268),(983,391851654179528729),(985,391853303446970393),(988,103365100068916),(992,1491011),(993,123709756727496),(1002,11437373174605322559519),(1038,103366375276596),(1067,4612172460519565484112),(1068,17114603703),(1069,30528587007535073473241129),(1071,2089201),(1072,16846127252),(1077,115462210887732),(1079,15101132872),(1080,1148541614467727495),(1084,100616321007668),(1085,1013431426019295304),(1086,17180786760),(1088,17247993920),(1091,17114833128),(1093,2548021),(1100,115461875507252),(1103,135802303709236),(1110,1900727),(1112,138548666662977),(1116,2097335),(1126,139102315061396),(1128,97868145918004),(1134,421967749017640908080150591955120584540164),(1138,123709756219444),(1140,10268868617),(1146,16912449632),(1148,100062068219958),(1149,110511455936645),(1151,83569393803288),(1160,1387141674270367780),(1163,8782545832198088765692615363829798),(1173,105559626350617),(1174,900805693891215385),(1176,279803768023161519357078847496),(1177,139102315061300),(1182,9408965512754617892927),(1183,100059920646169),(1184,15385147562956551528489),(1189,104465886666804),(1192,105563586043929),(1197,4868352776762629605346744353718407),(1206,118210989957172),(1211,120960708714548),(1213,17046183961),(1217,123151745294361),(1218,14430011540),(1221,10920801280799883444249),(1224,127554355929140),(1225,135802303840308),(1230,10537312308),(1232,15101255873),(1233,109958679560256),(1235,15101075639),(1241,17047552054),(1244,120959769190533),(1245,17046183965),(1246,9372053975568166846516),(1250,16979828788),(1254,116009483796532),(1264,1080963973643952151),(1265,120960373202996),(1270,6510264345),(1273,1612349146516611113),(1286,1900759),(1287,16175079625),(1288,11437373174605322436639),(1301,10469777433),(1306,15369691337),(1307,122060220776648),(1317,9298167939327006572692),(1331,140203907678423),(1340,2089192),(1342,9372081031806587764928),(1343,17114734824),(1351,1855536379099578448),(1353,16175136961),(1357,2089185),(1363,2089153),(1373,10268868743),(1382,16980304065),(1393,195720318328868),(1405,108312164221061),(1407,125908175888532),(1412,17114734793),(1427,14899929223),(1440,9408852908469007302810),(1443,1135039063399170237),(1458,139647976374296),(1466,83571205734424),(1494,309519165702432890982991708228),(1498,16107044960),(1506,140753999012041),(1519,131948912058393),(1522,123155503390744),(1532,702645111263600664),(1539,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743053 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x31411780bb0de1 0x17423088f5058a 0xf4007875d0e56 0x42eb803700ca) (w 0x15c0a8897b028a 0x204a01bc063007a 0x1bf201ec82b00be 0x1cf423081430b22)) (q (w 0x1c3440487590276 0x15f401b803d0bae 0x3e0318001001e 0xf613780378222) (w 0x41202bc00104a2 0x6740ee405d801e 0x1e0442d81f50d7a 0x540bd84290032))) (q (q (w 0x1e2c3df811304b6 0xd6c02e805b1172 0x8400784f5021e 0x15c01e80010bae) (w 0x1762ea808c8033 0x13d43e580150ebd 0x1e2c2eb88b90042 0x56000803d00ae)) (q (w 0x22e400a807b11f1 0x42eb802109ea 0x5602b8019007a 0x5c4359862f037d) (w 0x5ec60389171282 0xb140d1883b0096 0x21f200cc001006e 0x4298803d0bae)))) (q (q (q (w 0x8040004015802a 0xde010800f00e2 0xf601085bf09e9 0x17a401e88b90fa1) (w 0x5403880370002 0x1f5201ec021001e 0xb34004404b9116 0x2d0202bc5d10e66)) (q (w 0xc4229805f8886 0xf409681bd0012 0x5403880010bd2 0x201ec021001e) (w 0x13d401b8019007e 0x6601e8021002a 0xb14488804b0eb1 0x55c3eb88f502f6))) (q (q (w 0x29fc584805700c2 0x1c427a80190af2 0xf24010800f002a 0x660008531007a) (w 0x6445c8a0f0f89 0x5403885e9007a 0x60008021001e 0x74a007c1ad0535)) (q (w 0x560cd87050366 0x1d6200cc3ed035d 0x64c00440218052 0xa62ee81bd025a) (w 0xde00082eb0b75 0x143a01ec00104e9 0xa4201fc0010bbe 0xa1a025c001030e))))) (q (q (q (q (w 0x155400689cd0542 0x40c380d50a1e 0x22c402bc0010ba6 0x267425940618fca) (w 0x28340a987450416 0x23d402b87270806 0xa8a031c001146a 0x18c030400b8016)) (q (w 0x18e06e819880c3 0x1c74032c1830a5d 0x18402b871511fe 0x1a600089c480cf) (w 0x4201893312a1 0x19404587da80d7 0x15c033893300d6 0x2b3400080610806))) (q (q (w 0x103c20d406180c2 0x267417588cd006e 0x1a01bc00108d2 0x218401b40658002) (w 0xde0008469133a 0x19e02b82fd0e4d 0x15c03888ff16e9 0x15e033820500c2)) (q (w 0xdc035c8870141 0x1e6c496403789ba 0x401b88130b9e 0x15e42e78bc4806f) (w 0xdc102882b1012 0x6144e2806a806f 0xca035c0010f66 0x1da42e782ab0f36)))) (q (q (q (w 0x15c01b806b028e 0x403084f500ce 0x1f243d982a88067 0x20ac2bc85cf0556) (w 0x15c01b82050066 0x403084f500ce 0xde00083c48067 0x8d202bc00100c5)) (q (w 0x11404640618002 0x5b40ed81d30ae6 0x40c580610356 0x23404c8b26808b) (w 0x18e00081c5023e 0xb6c0888aa70e2a 0x2f92033ca3500ae 0xcc2d28a7d00c6))) (q (q (w 0xc4c51a857b00ae 0x142031c2db00ce 0x26c593808d038a 0x19c03187c30bc2) (w 0x427a8057146a 0x1dec2f0805080af 0xb2028c001021a 0x151c027402d8bb2)) (q (w 0x26741a784b1168e 0x159c0f180cd098a 0x6141df89930b1e 0x401985a50316) (w 0x161c2b489e2809f 0x57c40a85e908c2 0x426b81510e7e 0xcc2d2825480c7)))))) (q (q (q (q (q (w 0xa4c3ad40678002 0x201c4c5862d0c0e 0x8c40af8815003e 0x13c0d180631036) (w 0x1443e38313095e 0x12dc3f3401f80ae 0x7c26b857b14ce 0x14454987d880a3)) (q (w 0x3f2028c01f09ae 0x163c4c9831b059e 0x234031c0010b1a 0x61403087d90ae6) (w 0x1ae000818b0246 0xf12015c02b0fad 0x100c4ce8753057e 0x2102036c1470002))) (q (q (w 0x51c3a98aa70446 0x28dc21e8a4b016a 0x854224806d0c22 0xac20185a5091a) (w 0xb82015c033146a 0x20aa036c0010bc2 0xb43f3406f834a 0x28d44d087c30136)) (q (w 0xb4015806e805b 0x7c035805100ae 0xe7c13383008057 0xf1416e818f0502) (w 0xb600085db133a 0x7e00f802b0c91 0x278a015c313009d 0xaea028c00108c2)))) (q (q (q (w 0x17cc06140578f66 0x41a484dd0322 0x1ca4006899080d7 0x1be00084d70f16) (w 0x163409982170041 0x204c40780d50af2 0x1812010c0010e36 0x1d64f0876508e6)) (q (w 0x68c03a88e91261 0xd6c2af407786b6 0x267403b82b080f3 0x12bc019802100f2) (w 0x7c015806f00ce 0x15449840778002 0x68c06a811900ea 0x1dc5fc800106b6))) (q (q (w 0x19c010807901c2 0xac00f8033095e 0x85c3b4402180de 0xbd45da8747058e) (w 0x2202ac0331536 0x267411484610396 0x2600080c70bb2 0x1c1c16382170e11)) (q (w 0x15439287290012 0x1074019802100e2 0x26037802b003e 0x15e43d9815f00b1) (w 0xac004802704fa 0x57c0044021803e 0x18441aa895a80ab 0x104c3d7899d011a))))) (q (q (q (q (w 0xbdc2b88aff10d6 0x13740c8806b03d2 0x401985a50692 0x176400e853e80b3) (w 0x9f44048057018e 0x1ecc010805500b2 0x26015801f0012 0x2a6c3e8401d91f2)) (q (w 0x107400e80710043 0x24fa00ec009003e 0x442004c01d0012 0x5e01e8715002e) (w 0xcc2d282550071 0x3cc012401d8002 0x1bc00b801d00f2 0x13a00bc009003e))) (q (q (w 0x1ecc4d1401d808a 0x242988027003a 0x13a00ec01f002e 0x62c030808d00c6) (w 0x9600081850ae6 0x15e401683cd0eb1 0x1ecc03387d704fa 0x7c00b810d0012)) (q (w 0x1c200bc025003a 0x268c01287b3063a 0x7620e8531004e 0x9e20e808100e1) (w 0x743d980670099 0x5c012801f004e 0x1ce400840178012 0x260008009002e)))) (q (q (q (w 0x5c00480210f91 0x9ea008c6e70013 0x92c2be84f50016 0x2a00bc00104ca) (w 0x2e00082650afa 0x2200bc0170011 0x24b2003c001000e 0x19c01c87d7025e)) (q (w 0x11b4547401d8002 0xb0c227819b09aa 0x444383829b0bb6 0xf64097838309ce) (w 0x15f401980870e2a 0x400e804b04ca 0x24ac0978a2a803b 0x4400b8007003a))) (q (q (w 0x1c52008c0010012 0x1f9a00bc071008e 0x269c415401d800e 0x760048011003a) (w 0x1d74097813b0e81 0x5c00e88590fb6 0x9ec008800b000e 0xa24132804b0496)) (q (w 0x10da003c0010012 0x2604682ff01fe 0x1e7455d86970119 0xb54109400b8002) (w 0x413f40118002 0x760008282802f 0xa1a00fc0010509 0x44ce40218002))))))) (q (q (q (q (q (q (w 0x9e00080ca804b 0x9a2015c00101b9 0x4132402d8002 0xe6000881c8067) (w 0x37a01ec00110f1 0x444c40458002 0x12e00088d0808f 0x21aa026c00105e1)) (q (w 0x415a404f8002 0x15e000894a80ab 0x2ca02cc0010cbd 0x44b640638002) (w 0x1ae000897680cf 0x264a037c0011321 0x44de40758002 0x1e6000889e80ef))) (q (q (w 0x178203dc00116c9 0x4204407d8002 0x21600085f680ff 0x2a2043c0011399) (w 0x437d40898002 0x24600087b8811f 0x2392049c00113c5 0x406a40958002)) (q (w 0x26600082dc812f 0x78a04dc00107bd 0x40c4409d8002 0x29600081628147) (w 0x8ea04fc001013d 0x401140a98002 0x600080d68047 0x78415681950121)))) (q (q (q (w 0x1c0358063024e 0x9c015808c80c7 0xac051801c804f 0x3fc07d824e8057) (w 0x9a048c097022e 0x28da051c29f0362 0x122a055c0ab0c22 0x1ae055806b0c22)) (q (w 0x20c1da83e103a9 0x24c02582af039a 0x1c015802500aa 0x55c0f285690ad6) (w 0x12e02581948127 0x26e420a8575010e 0x1e42c640ab800e 0x7f4027819480f3))) (q (q (w 0x163403780790ad2 0x13e2718007012e 0x1da03cc057004d 0x47203bc0330146) (w 0x7fc0ca40a3812e 0x9409a8001003e 0x72000c575000e 0x14200fc0070096)) (q (w 0x604c84610002 0x1b7a025c08300b1 0x3a026c08d009a 0x3e2c080330616) (w 0x1362c080270099 0x83c05282390071 0x6c414f829b0086 0xcc0158055009a))))) (q (q (q (q (w 0x12a007c00f0b02 0x10c11c404b8592 0xcc0308017011a 0x10e006806e802f) (w 0x136394807b0239 0x1ca4026809f0085 0x14604b8118809b 0x15e4051809f0b19)) (q (w 0x13454d8be5009a 0x814034808a809b 0x156026810d1086 0x204c50780930115) (w 0x1542d2804d021a 0x18cc0ad801480b3 0x283440f805906b6 0x3402687d102ae))) (q (q (w 0x7e42588256802b 0x14c0ed85f1004a 0x1cc2c7809d00ea 0x184189818d03ca) (w 0x132029c0550b4a 0x1f4211405582be 0x304008842280b3 0xec0e881d702b2)) (q (w 0x56c31987050336 0x20ac02c881f06b6 0x54029881300aa 0x1343e8800d00c2) (w 0x1600380048023 0x1540a28a9b0eb9 0x2102008c011009a 0x1e200ac82b141e)))) (q (q (q (w 0x1dc015803d002e 0x442be8033001a 0x442568313001e 0x5cc0104011800e) (w 0x1aac1d38ae3056e 0x91c3f3401789fe 0x4043f3402b8022 0x244002403b8022)) (q (w 0x1a245714005804a 0x8c1fd81730bf6 0x1c00887dd0832 0x2142ba84168047) (w 0x1a0c28080230892 0x2eb419c833b067e 0x1f641ad801310ae 0x1f7c3e98025000a))) (q (q (w 0x13fc3eb83d90956 0x1efc015803b0fba 0x1f9c12887e30fb6 0x1f6a002c0070022) (w 0x3c00280110406 0x1c00887e7095a 0x1600887e71536 0x1400680370141)) (q (w 0x3e41580110222 0x3e0078aa70009 0x4600780110101 0x3c024801b0cb9) (w 0x3c54d8011000a 0x204c0278840800b 0x203a007c0050e52 0x18c004401190be)))))) (q (q (q (q (q (w 0x14201804b00ce 0x44584811a8013 0x7a008c00f0792 0xa2009c0a911f6) (w 0x2a6c008401b8032 0xf242f2400f801e 0x464098015001e 0x3c02080159612)) (q (w 0x268a00fc01101b2 0x3c00f880902be 0x3c00a8bde803f 0x3c06980a6801f) (w 0x17a007c01f0022 0x4b400c887b0062 0x203c2ee8029037a 0x3e007801f0022))) (q (q (w 0x1c14005806b0215 0x1fc0b0800315f6 0xfc0438061008e 0x341b6872900f6) (w 0x27b2001c0071056 0xdb4001801184fa 0xe00287d11056 0x1f9c02d80110e51)) (q (w 0x20ac1b687d10006 0xc0c02b4003800a 0xe400e8045004e 0xc01980650fce) (w 0xe42f800f001a 0xba008c8dd0519 0x2104007836d0af2 0xe00280070006)))) (q (q (q (w 0x3403d85e90135 0xd404d40158006 0x21c4013805d130a 0x1c2ee84f50806) (w 0x6e04a801a8033 0x1af432d8a110e11 0x1c7c38981a30f02 0xdb400a80190036)) (q (w 0x1c0028003001e 0x340448728802b 0x204001801510b2 0x6d440f40158006) (w 0xdb43e885e904fa 0x3c21f80050033 0x3a00dc0150006 0x1400a80030032))) (q (q (w 0x6a00ac0031536 0x56001801510b2 0x1c2bc85d90229 0x544208019800a) (w 0xe007836d0006 0x27404d85b114f9 0x1ca403d80ab0042 0x1400680030a62)) (q (w 0x3e189881312f6 0x15fc02580090115 0x14003802e8013 0x14c42bf8009002b) (w 0x5f433680108013 0xdfc12c865502ee 0x1d7c27f8085002e 0x8c40d1814d0ec2))))) (q (q (q (q (w 0x23c2248007000a 0x15e42c585cf0156 0x1403884f5012e 0x232008c07111fe) (w 0x15d401682771576 0x2ac0478449010a 0x1f2c38980970aaa 0x1400487c10022)) (q (w 0x15e400a4009800e 0x3c00185310012 0xcc04b80128013 0x194004400f800a) (w 0xbd44dd87468013 0x17640f840118e52 0x2443780110027 0x244c1815f0013))) (q (q (w 0x5600c88128023 0x44004801312f5 0xc2988011002a 0x29e402187288013) (w 0x241b685310372 0x4600380050006 0x54440a806d0e81 0x4340af87c90f66)) (q (w 0x440dc88ad000a 0x241b680030a62 0x108a009c007000a 0x123400c881f00da) (w 0xdb40018531021a 0x5600880130012 0x6e400c827d1365 0x4400a8007000a)))) (q (q (q (w 0x14c4004836d0026 0x43a340098006 0xa52000c0050fce 0x292c070843d127a) (w 0x1bdc1c0800b00a2 0x27cc1ee80470a42 0x9642b78575005a 0x21432a86b70d86)) (q (w 0x2ac27f8449002e 0x162c2aa81b91102 0x15e43ee80970b1a 0xc29887db0fce) (w 0x1c00280090346 0x243ed87bf05da 0x163400781b88017 0x5542bc80030a62))) (q (q (w 0x2c0fb8005000e 0x1262001c0090fce 0x442001c0030012 0xdc3a380090bce) (w 0xa002c003001a 0x15440884003954e 0x2400180050002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h51 h52 h58 h59 h63 h64 h79 h92 h106 h108 h122 h124 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743053 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u57 Z2083 57),Z3328⟩,⟨Z185,(R (R Z1337 u92 92) u122 122),Z2414,Z3663⟩,⟨Z548,Z1583,Z2765,Z3914⟩,⟨Z903,Z1860,(R u121 Z3038 121),Z3994⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2183,Z3447⟩,⟨(R Z405 u80 80),(R Z1392 u92 92),(R (R Z2484 u80 80) u108 108),Z3760⟩,⟨(R Z642 u5 5),(R (R Z1655 u80 80) u92 92),Z2806,Z3934⟩,⟨Z944,(R u37 Z1906 37),(R u121 Z3144 121),Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u63 63),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,(R u101 Z2316 101),Z3524⟩,⟨Z486,Z1511,Z2586,Z3826⟩,⟨(R u16 Z781 16),(R Z1734 u42 42),Z2896,Z3952⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1986 101),Z3247,Z4051⟩⟩,⟨⟨Z158,(R u57 Z1248 57),(R u106 Z2368 106),Z3613⟩,⟨Z512,Z1540,Z2689,Z3875⟩,⟨(R u16 Z797 16),(R u51 Z1785 51),(R u57 Z2928 57),(R Z3975 u79 79)⟩,⟨(R u85 Z1062 85),Z2043,(R u124 Z3302 124),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u121 Z2102 121),Z3339⟩,⟨Z190,Z1341,(R Z2430 u79 79),Z3716⟩,⟨(R Z560 u79 79),Z1592,Z2770,(R Z3919 u79 79)⟩,⟨Z923,(R Z1868 u108 108),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1193,(R (R Z2194 u44 44) u59 59),Z3501⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2488,Z3775⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),Z2841,(R Z3939 u63 63)⟩,⟨(R u51 Z956 51),(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),Z4022⟩⟩,⟨⟨(R u65 Z125 65),Z1222,Z2329,Z3564⟩,⟨(R u106 Z492 106),Z1518,(R Z2592 u122 122),Z3830⟩,⟨(R u16 Z785 16),(R u106 Z1752 106),Z2905,(R Z3961 u79 79)⟩,⟨Z1025,(R u101 Z1997 101),Z3261,Z4056⟩⟩,⟨⟨Z172,(R u121 Z1271 121),(R u106 Z2374 106),Z3620⟩,⟨Z519,Z1544,(R u124 Z2693 124),Z3879⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u115 115),(R u121 Z2937 121),(R (R Z3980 u63 63) u79 79)⟩,⟨Z1076,Z2048,(R u124 Z3307 124),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),(R u106 Z2161 106),Z3408⟩,⟨(R Z298 u69 69),(R (R Z1365 u28 28) u59 59),(R u16 Z2444 16),Z3722⟩,⟨(R u16 Z576 16),(R Z1605 u79 79),Z2792,Z3923⟩,⟨Z929,(R u101 Z1889 101),Z3105,Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1200,(R Z2217 u108 108),Z3510⟩,⟨(R u65 Z447 65),(R u85 Z1484 85),Z2560,Z3782⟩,⟨(R Z719 u80 80),(R u101 (R u65 Z1692 65) 101),Z2859,Z3943⟩,⟨Z970,(R u101 Z1936 101),Z3200,Z4035⟩⟩,⟨⟨(R u65 Z129 65),Z1226,(R Z2351 u42 42),Z3570⟩,⟨Z499,Z1529,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3835⟩,⟨(R u16 Z789 16),(R u106 Z1758 106),Z2909,(R Z3965 u79 79)⟩,⟨(R Z1036 u92 92),Z2011,Z3292,(R Z4064 u63 63)⟩⟩,⟨⟨Z176,(R (R Z1310 u28 28) u58 58),Z2387,Z3641⟩,⟨Z528,Z1550,(R u37 (R u21 Z2719 21) 37),(R Z3897 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1839 u44 44) u52 52),(R u121 Z2942 121),Z3984⟩,⟨(R u21 Z1081 21),Z2054,Z3314,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),(R (R u106 Z2168 106) u122 122),Z3432⟩,⟨(R Z400 u80 80),(R Z1388 u92 92),Z2469,Z3753⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1628 u28 28) u64 64),Z2799,Z3927⟩,⟨Z934,(R u101 Z1895 101),(R u121 Z3132 121),Z4014⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4158,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1206,(R Z2221 u108 108),Z3517⟩,⟨Z471,Z1501,(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨(R u16 Z734 16),Z1712,(R (R Z2884 u52 52) u64 64),Z3947⟩,⟨Z989,(R u37 Z1960 37),(R Z3207 u122 122),Z4041⟩⟩,⟨⟨Z150,Z1235,(R u106 Z2361 106),Z3578⟩,⟨(R u106 Z503 106),Z1536,Z2685,Z3866⟩,⟨(R u16 Z793 16),(R u51 Z1771 51),(R u57 Z2924 57),(R Z3969 u79 79)⟩,⟨(R Z1040 u92 92),Z2028,(R u124 Z3296 124),Z4069⟩⟩,⟨⟨Z181,(R (R Z1314 u28 28) u58 58),(R Z2406 u63 63),Z3656⟩,⟨Z541,Z1559,(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨Z897,(R (R Z1844 u44 44) u52 52),(R u124 (R u121 Z3026 121) 124),Z3988⟩,⟨(R u85 Z1104 85),Z2061,Z3321,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4101 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u121 (R u106 Z2093 106) 121),Z3331⟩,⟨Z186,(R (R Z1338 u92 92) u122 122),Z2416,Z3665⟩,⟨Z554,Z1584,Z2766,Z3916⟩,⟨Z906,(R Z1865 u108 108),(R u121 Z3041 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,Z2185,Z3489⟩,⟨(R u1 Z408 1),Z1393,(R Z2485 u80 80),Z3761⟩,⟨Z651,(R (R Z1657 u80 80) u92 92),(R u51 Z2812 51),Z3935⟩,⟨(R u51 Z945 51),(R u37 Z1907 37),Z3155,Z4019⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4167 u63 63),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1217,(R u101 Z2317 101),Z3545⟩,⟨Z488,Z1512,(R Z2588 u122 122),Z3827⟩,⟨(R u16 Z782 16),(R Z1737 u42 42),Z2898,Z3953⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1987 101),Z3258,Z4052⟩⟩,⟨⟨Z160,(R u57 Z1251 57),Z2370,Z3614⟩,⟨Z515,Z1541,(R u124 Z2690 124),Z3876⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3976 u79 79)⟩,⟨(R u85 Z1066 85),Z2044,(R u124 Z3303 124),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z3341⟩,⟨Z284,Z1358,(R Z2432 u79 79),Z3718⟩,⟨(R Z564 u79 79),Z1597,Z2771,Z3920⟩,⟨Z924,(R Z1869 u108 108),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),Z4001⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4140 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,(R (R Z2195 u44 44) u59 59),Z3505⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),(R u57 (R u51 Z2490 51) 57),Z3776⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2842,(R Z3940 u79 79)⟩,⟨Z957,(R u101 Z1932 101),(R (R Z3180 u58 58) u64 64),Z4025⟩⟩,⟨⟨(R u65 Z126 65),Z1223,Z2332,Z3566⟩,⟨(R u106 Z495 106),Z1519,(R Z2593 u122 122),Z3831⟩,⟨(R u16 Z786 16),(R u106 Z1753 106),Z2906,(R Z3962 u79 79)⟩,⟨Z1027,(R u101 Z1998 101),Z3262,Z4057⟩⟩,⟨⟨Z173,(R u121 Z1277 121),Z2379,Z3632⟩,⟨Z520,Z1545,(R Z2696 u115 115),Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1817 u115 115),(R u121 Z2938 121),Z3981⟩,⟨(R u21 Z1077 21),Z2049,(R u124 Z3308 124),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4113 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1156 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3410⟩,⟨Z336,(R (R Z1366 u28 28) u59 59),(R u16 Z2450 16),Z3724⟩,⟨(R (R Z589 u28 28) u44 44),Z1606,Z2793,Z3924⟩,⟨Z930,(R u101 Z1890 101),(R u57 Z3111 57),Z4009⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4147 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,(R Z2218 u108 108),Z3512⟩,⟨Z455,(R u85 Z1488 85),(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨(R Z721 u80 80),(R u101 (R u65 Z1698 65) 101),Z2862,Z3944⟩,⟨Z979,(R u101 Z1937 101),Z3204,Z4036⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R u106 Z2356 106),Z3572⟩,⟨(R u106 Z500 106),Z1530,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3841⟩,⟨(R u16 Z790 16),Z1761,Z2910,(R Z3966 u79 79)⟩,⟨(R Z1037 u92 92),Z2017,Z3293,Z4065⟩⟩,⟨⟨Z177,(R (R Z1311 u28 28) u58 58),Z2389,Z3652⟩,⟨Z531,Z1553,(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨Z883,(R Z1841 u52 52),(R u121 Z2943 121),Z3985⟩,⟨(R u21 Z1083 21),Z2055,Z3317,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4129,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3433⟩,⟨(R Z401 u80 80),(R Z1389 u92 92),Z2475,Z3756⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1647,Z2802,Z3928⟩,⟨Z936,(R u101 Z1898 101),(R u121 Z3137 121),(R Z4015 u63 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4160 u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1213,(R u37 Z2278 37),Z3519⟩,⟨Z473,Z1504,Z2579,Z3791⟩,⟨(R u16 Z778 16),Z1724,(R (R Z2885 u52 52) u64 64),Z3948⟩,⟨Z990,(R u37 Z1970 37),(R Z3209 u122 122),Z4044⟩⟩,⟨⟨Z151,(R u57 Z1239 57),(R u106 Z2362 106),Z3579⟩,⟨(R u106 Z504 106),Z1537,Z2686,Z3868⟩,⟨(R u16 Z794 16),(R u51 Z1773 51),(R u57 Z2925 57),(R Z3971 u79 79)⟩,⟨(R Z1041 u92 92),Z2030,(R u124 Z3297 124),Z4070⟩⟩,⟨⟨Z182,Z1319,Z2409,Z3658⟩,⟨Z542,Z1565,(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨Z898,Z1851,(R u124 (R u121 Z3028 121) 124),Z3991⟩,⟨(R u85 Z1106 85),Z2064,Z3322,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2096 106) 121),Z3335⟩,⟨Z187,(R Z1339 u122 122),Z2420,Z3668⟩,⟨Z558,Z1586,Z2767,(R Z3917 u63 63)⟩,⟨Z920,(R Z1866 u108 108),(R u124 Z3083 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1189,(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨Z429,(R u21 Z1449 21),(R (R Z2486 u80 80) u108 108),Z3763⟩,⟨Z654,(R (R Z1658 u80 80) u92 92),(R u51 Z2813 51),Z3936⟩,⟨(R u51 Z946 51),(R u37 Z1908 37),Z3158,Z4020⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R u101 Z2322 101),Z3546⟩,⟨(R u106 Z489 106),Z1513,(R Z2589 u122 122),Z3828⟩,⟨(R u16 Z783 16),(R u106 Z1749 106),Z2899,Z3959⟩,⟨Z1018,(R u101 Z1995 101),Z3259,Z4053⟩⟩,⟨⟨Z161,(R u121 Z1265 121),(R u106 Z2372 106),Z3616⟩,⟨Z516,Z1542,(R u124 Z2691 124),Z3877⟩,⟨(R u21 (R u1 Z842 1) 21),Z1798,(R u121 Z2935 121),(R Z3977 u79 79)⟩,⟨(R u85 Z1069 85),Z2045,Z3304,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z3352⟩,⟨Z287,(R (R Z1363 u28 28) u59 59),Z2435,Z3719⟩,⟨Z565,(R Z1600 u79 79),Z2790,Z3921⟩,⟨Z926,(R Z1870 u108 108),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),Z4002⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1197,(R Z2196 u59 59),Z3508⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),(R Z2537 u115 115),Z3778⟩,⟨Z716,(R u37 (R u1 Z1677 1) 37),(R Z2855 u115 115),Z3941⟩,⟨Z967,(R u101 Z1933 101),(R (R Z3181 u58 58) u64 64),(R Z4033 u63 63)⟩⟩,⟨⟨(R u65 Z127 65),Z1224,Z2343,Z3568⟩,⟨Z496,Z1521,(R u51 Z2613 51),Z3832⟩,⟨(R u16 Z787 16),Z1754,Z2907,(R Z3963 u79 79)⟩,⟨Z1028,(R u101 Z1999 101),Z3263,Z4061⟩⟩,⟨⟨Z174,Z1288,Z2382,Z3635⟩,⟨Z521,Z1546,(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,(R u121 Z2940 121),Z3982⟩,⟨(R u21 Z1078 21),Z2051,(R u124 Z3309 124),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4124,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1157 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3412⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1367 u59 59),(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R (R Z613 u80 80) u108 108),Z1608,Z2794,Z3925⟩,⟨Z932,(R u101 Z1891 101),(R u57 Z3112 57),Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,(R Z2219 u108 108),Z3514⟩,⟨Z459,Z1496,(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R Z723 u80 80),(R u101 (R u65 Z1703 65) 101),(R (R Z2880 u52 52) u64 64),Z3945⟩,⟨(R Z985 u115 115),(R u101 Z1939 101),(R Z3205 u122 122),Z4037⟩⟩,⟨⟨Z141,Z1230,Z2358,Z3574⟩,⟨(R u106 Z501 106),Z1532,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3854⟩,⟨(R u16 Z791 16),Z1765,Z2911,(R Z3967 u79 79)⟩,⟨Z1038,Z2023,Z3294,Z4066⟩⟩,⟨⟨Z178,(R (R Z1312 u28 28) u58 58),Z2395,Z3653⟩,⟨Z532,Z1554,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z894,(R (R Z1842 u44 44) u52 52),(R u121 Z2944 121),Z3986⟩,⟨(R u21 Z1085 21),Z2056,Z3318,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),Z2170,Z3436⟩,⟨(R Z403 u80 80),(R Z1390 u92 92),(R Z2482 u108 108),Z3758⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z1653 u80 80) u92 92),Z2803,Z3931⟩,⟨Z941,(R u101 Z1901 101),(R u121 Z3138 121),(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4161 u63 63),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,(R u101 Z2304 101),Z3521⟩,⟨Z476,Z1507,Z2580,Z3792⟩,⟨(R u16 Z779 16),Z1725,Z2886,Z3949⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1972 37),(R Z3210 u122 122),(R Z4049 u63 63)⟩⟩,⟨⟨Z156,(R u57 Z1242 57),(R u106 Z2366 106),Z3598⟩,⟨(R u106 Z505 106),Z1538,(R u124 Z2687 124),Z3873⟩,⟨(R u16 Z795 16),Z1774,(R u57 Z2926 57),(R Z3972 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,Z3298,Z4071⟩⟩,⟨⟨Z183,Z1331,Z2411,Z3660⟩,⟨Z546,(R Z1577 u63 63),Z2753,Z3906⟩,⟨Z899,Z1854,(R u124 (R u121 Z3029 121) 124),Z3992⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3325,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2100 106) 121),Z3337⟩,⟨Z188,(R (R Z1340 u92 92) u122 122),Z2425,Z3670⟩,⟨(R Z559 u79 79),Z1588,Z2768,Z3918⟩,⟨Z922,Z1867,(R u124 (R (R Z3099 u108 108) u122 122) 124),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4137,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1191,(R (R Z2193 u44 44) u59 59),Z3500⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),(R (R Z2487 u80 80) u108 108),Z3764⟩,⟨(R (R Z668 u69 69) u79 79),Z1659,Z2840,Z3938⟩,⟨(R u51 Z954 51),(R u37 Z1910 37),Z3178,Z4021⟩⟩,⟨⟨(R u65 Z118 65),Z1220,Z2325,Z3563⟩,⟨Z491,Z1516,(R Z2591 u122 122),Z3829⟩,⟨(R u16 Z784 16),Z1750,Z2900,(R Z3960 u63 63)⟩,⟨Z1022,(R u101 Z1996 101),Z3260,Z4055⟩⟩,⟨⟨Z162,(R u121 Z1268 121),(R u106 Z2373 106),Z3619⟩,⟨Z518,Z1543,Z2692,Z3878⟩,⟨(R u21 (R u1 Z847 1) 21),Z1800,(R u121 Z2936 121),(R Z3979 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,Z3305,(R Z4078 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4110,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u106 Z2152 106),Z3359⟩,⟨Z288,(R (R Z1364 u28 28) u59 59),(R u16 Z2439 16),Z3721⟩,⟨(R u16 Z566 16),(R Z1603 u79 79),Z2791,Z3922⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),Z4007⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4144,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1199,Z2213,Z3509⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2541,Z3780⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2858 u115 115),Z3942⟩,⟨Z968,(R u101 Z1934 101),(R (R Z3184 u58 58) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z1225,Z2345,Z3569⟩,⟨(R u106 Z498 106),Z1527,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3833⟩,⟨(R u16 Z788 16),(R u106 Z1755 106),Z2908,(R Z3964 u79 79)⟩,⟨Z1031,Z2009,(R u124 Z3291 124),Z4063⟩⟩,⟨⟨Z175,(R Z1309 u28 28),Z2383,Z3639⟩,⟨Z522,Z1547,(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨(R u85 (R u65 Z873 65) 85),Z1822,(R u121 Z2941 121),Z3983⟩,⟨(R u21 Z1080 21),Z2052,Z3310,Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4125,Z35,Z35⟩,(R u85 Z1159 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3424⟩,⟨Z395,Z1384,Z2464,Z3752⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u16 Z1614 16),Z2796,Z3926⟩,⟨Z933,(R u101 Z1894 101),(R u57 Z3124 57),Z4013⟩⟩,⟨⟨⟨Z88,Z4155,Z88,Z88⟩,Z1203,(R Z2220 u108 108),Z3515⟩,⟨Z462,Z1500,(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R u16 Z728 16),(R u101 (R u65 Z1704 65) 101),(R (R Z2881 u52 52) u64 64),Z3946⟩,⟨(R Z988 u115 115),Z1958,(R Z3206 u122 122),Z4038⟩⟩,⟨⟨Z149,Z1232,Z2359,Z3577⟩,⟨Z502,Z1533,(R u124 Z2684 124),Z3861⟩,⟨(R u16 Z792 16),Z1770,(R u57 Z2923 57),(R Z3968 u79 79)⟩,⟨(R Z1039 u92 92),Z2025,(R u124 Z3295 124),Z4067⟩⟩,⟨⟨Z179,(R Z1313 u58 58),Z2400,Z3654⟩,⟨Z533,Z1558,(R u101 (R u85 Z2742 85) 101),Z3903⟩,⟨Z896,(R (R Z1843 u44 44) u52 52),(R (R u121 Z2945 121) u122 122),Z3987⟩,⟨(R u85 Z1103 85),Z2057,Z3319,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4132 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1169 85),Z2181,Z3439⟩,⟨(R Z404 u80 80),(R Z1391 u92 92),(R (R Z2483 u80 80) u108 108),Z3759⟩,⟨Z631,(R Z1654 u92 92),Z2804,Z3932⟩,⟨(R u51 Z943 51),(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,(R u101 Z2311 101),Z3522⟩,⟨(R Z481 u42 42),Z1510,Z2583,Z3823⟩,⟨(R u16 Z780 16),Z1728,Z2889,Z3951⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1985 101),Z3241,Z4050⟩⟩,⟨⟨Z157,(R u57 Z1245 57),(R u106 Z2367 106),Z3610⟩,⟨Z506,Z1539,(R u124 Z2688 124),Z3874⟩,⟨(R u16 Z796 16),(R u51 Z1782 51),(R u57 Z2927 57),(R Z3973 u79 79)⟩,⟨(R u85 Z1060 85),Z2042,(R u124 Z3301 124),Z4073⟩⟩,⟨⟨Z184,(R (R Z1336 u92 92) u122 122),Z2413,Z3661⟩,⟨Z547,Z1580,Z2764,Z3909⟩,⟨Z901,Z1856,(R u121 Z3037 121),Z3993⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),Z3327,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
