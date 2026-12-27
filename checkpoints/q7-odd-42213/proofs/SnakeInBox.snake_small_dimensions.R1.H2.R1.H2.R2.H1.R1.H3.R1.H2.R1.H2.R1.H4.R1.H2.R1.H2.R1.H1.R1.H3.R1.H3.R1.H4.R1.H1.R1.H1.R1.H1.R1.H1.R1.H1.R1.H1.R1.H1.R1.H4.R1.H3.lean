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
private def s2696161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469531676) (lf 286725) (lf 286725)) (lf 1532077) (lf 6241787981) (lf 2023651)) (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607889) (lf 1761491) (lf 3293443)) (node (node (lf 47832446984211) (lf 15772418144) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810925) (lf 53332690001999) (lf 3547567)) (node (lf 303139) (lf 1613893) (lf 909419) (lf 3506547))) (node (node (node (lf 2483200005) (lf 548894) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 6376005711) (lf 2097398)) (node (node (lf 936845489248256140) (lf 109963377180726) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 52232641372183) (lf 3375385)) (node (lf 13745439023113) (lf 139101174472861) (lf 6510338141) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 5302198343) (lf 110016824881924623630434348) (lf 3441023))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 1712209) (lf 1711436586065690684)) (node (node (lf 29138736029715) (lf 131954281152576) (lf 29138736029715) (lf 29138736029715)) (lf 1396146124410372118) (lf 14967087323) (lf 3506473)) (node (lf 51129237069845) (lf 4228341815) (lf 1603340847750594596) (lf 3375457)) (node (lf 3691323431) (lf 1477224663142154308) (lf 7584211023) (lf 117657408552976))) (node (node (node (lf 40134925950981) (lf 16107044899) (lf 40134925950981) (lf 40134925950981)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 17249050849)) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (lf 12819325083) (lf 16980353243) (lf 3522869)) (node (lf 4362330129) (lf 141300197744817) (lf 1612349146315407398) (lf 3506535)) (node (lf 1333091880732491784) (lf 1044945627757707400) (lf 141303419314353) (lf 13087473688)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 7315628109) (lf 2056403)) (node (node (lf 110512261243017) (lf 13087703092) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 14430134419) (lf 3416479)) (node (node (lf 100615582834835) (lf 15772450916) (lf 100615582834835) (lf 100615582834835)) (lf 95509714830349899919622172) (lf 6510338079) (lf 3293509)) (node (lf 1351843) (lf 11953940561512599404548) (lf 1958123) (lf 3187075))) (node (node (node (lf 10000343173) (lf 15033171998) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 5302181903) (lf 1024123)) (node (node (lf 3422724115) (lf 12214689846) (lf 3422724115) (lf 3422724115)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 3522841)) (node (lf 10268885140) (lf 139100905906333) (lf 141302345490641) (lf 3359055)) (node (lf 99517145063557) (lf 5839118407) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 62127843418185) (lf 139104127525053)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 1107989974220161190) (lf 14967070875) (lf 3244331)) (node (lf 121508719730843) (lf 96111964126363120197550110) (lf 130307766132901) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 1477224663142154248) (lf 132507191861423) (lf 15771762704))) (node (node (node (lf 40134926082057) (lf 98967321215016) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849705) (lf 132506252353741) (lf 141304224555201)) (node (node (lf 10537312389) (lf 13422649416) (lf 10537312389) (lf 10537312389)) (lf 1548349) (lf 16980386013) (lf 3473719)) (node (lf 4362313753) (lf 140750441922748) (lf 132506789388489) (lf 3285391)) (node (lf 128104984289445) (lf 1695949) (lf 8892402629997261095088) (lf 125354526933016)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14027432077) (lf 1728691)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 14832672917) (lf 3547567)) (node (node (lf 118209782161559) (lf 16108052592) (lf 118209782161559) (lf 118209782161559)) (lf 103916399665309) (lf 123710025195735) (lf 3293511)) (node (lf 1351717) (lf 13490495621) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 11074117765) (lf 16107044894) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 14966989007) (lf 1007675)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 99517749035156) (lf 122609976533143) (lf 3178789)) (node (lf 10404368998033204142098) (lf 1564735) (lf 140752589668572) (lf 3408215)) (node (lf 125906229436549) (lf 113812943986823) (lf 139104127590573) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 62127843385361) (lf 1139548160517701820)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 9076653868811560468630) (lf 68725987057755) (lf 3178801)) (node (lf 2080595991) (lf 105015844192430) (lf 1062977070778040484) (lf 3391845)) (node (lf 783718705347707014) (lf 128107132035271) (lf 62129722499121) (lf 10200793112))) (node (node (node (lf 110510650499207) (lf 13087604776) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 132505178546321) (lf 141303419248833)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 16980353229) (lf 3178813)) (node (lf 6510092317) (lf 565315) (lf 128108474212521) (lf 3457393)) (node (lf 8560081976655523119240) (lf 1695939) (lf 1007715) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 11274616862) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 15906611405) (lf 16577650871)) (node (node (lf 113811198713999) (lf 138550545711156) (lf 113811198713999) (lf 113811198713999)) (lf 12148170899) (lf 120960373522580) (lf 3178773)) (node (lf 963853893275631750) (lf 106115557138589) (lf 123160269340878) (lf 3457353)) (node (lf 55528894308389) (lf 15369543813) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 16040714439) (lf 1135045110511911098)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 34638307680295) (lf 1108003719927611542) (lf 3375401)) (node (lf 981886983818403986) (lf 35738356211743) (lf 827491) (lf 3539287)) (node (lf 1368103) (lf 963883583311200390) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 40134925950983) (lf 15302156388) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446953) (lf 123709085573321) (lf 210014908956734)) (node (node (lf 12147925139) (lf 1925315) (lf 12147925139) (lf 12147925139)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 3391797)) (node (lf 6509813789) (lf 4362592305) (lf 7449894951) (lf 3359079)) (node (lf 26940786647049) (lf 128106595131529) (lf 1657386792527724592) (lf 98966247473176))) (node (node (node (lf 84122371432581) (lf 125355600674856) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833297) (lf 1728595) (lf 3195139)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3375425)) (node (lf 6510092305) (lf 1614019) (lf 15638012073) (lf 3359091)) (node (lf 483373) (lf 1925339) (lf 811059) (lf 92369446043676))))) (node (node (node (node (node (lf 286739) (lf 13087506460) (lf 286739) (lf 286739)) (lf 1925293) (lf 7315529805) (lf 2023635)) (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (lf 7084346957107568115856) (lf 1794259) (lf 3318163)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810909) (lf 6510338135) (lf 3178821)) (node (lf 319523) (lf 55530505183301) (lf 876643) (lf 3539315))) (node (node (node (lf 4630683653) (lf 1597470) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 7449747535) (lf 2015464)) (node (node (lf 936845489248256136) (lf 117659958689846) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136125476) (lf 1540282755446358086) (lf 3408153)) (node (lf 1677910025) (lf 103915996946589) (lf 6510321745) (lf 3244363)) (node (lf 88255274414894044026257412) (lf 5839069255) (lf 139104396091621) (lf 3473791))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 62127843434569) (lf 1711436586065559612)) (node (node (lf 29139004465171) (lf 138551351017536) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036613654) (lf 16846135515) (lf 3522857)) (node (lf 4093878293) (lf 4228341791) (lf 1603336999258325028) (lf 3408225)) (node (lf 2751782919) (lf 12101424440460528091144) (lf 7584210991) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 16107462768) (lf 22541666230281) (lf 22541666230281)) (lf 91882494649641645491191824) (lf 123709085556937) (lf 17249050817)) (node (node (lf 10268876933) (lf 117661166649416) (lf 10268876933) (lf 10268876933)) (lf 16845889723) (lf 14832853149) (lf 3359031)) (node (lf 6509813777) (lf 141300197728433) (lf 196819158614054) (lf 3539303)) (node (lf 97318121824421) (lf 1044949476249747592) (lf 141303419117745) (lf 109961363914776)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 14027432133) (lf 2056371)) (node (node (lf 6198790635083801870468) (lf 109963242962996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3691421747) (lf 14698569875) (lf 3449251)) (node (node (lf 118207768879251) (lf 131956697071716) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187765) (lf 6376087639) (lf 3342661)) (node (lf 1368227) (lf 13758963909) (lf 1925347) (lf 3219847))) (node (node (node (lf 11074084997) (lf 15301640222) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 7449731087) (lf 8389615707)) (node (node (lf 10134659219) (lf 15772074038) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 12617996332616565440534) (lf 3195163)) (node (lf 84122707067016) (lf 7084401006900703232156) (lf 141302345474257) (lf 3178833)) (node (lf 125906229469349) (lf 5839052807) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 13422362659) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 62128917192781) (lf 1153060609606910172)) (node (node (lf 10182728842672787832836) (lf 14362894422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1107989974220161174) (lf 14698569883) (lf 3260715)) (node (lf 846763051944411276) (lf 106115691405495) (lf 128108474179749) (lf 3514795)) (node (lf 100617059377319) (lf 1477224663142137864) (lf 131407344681134) (lf 131951059927056))) (node (node (node (lf 79790579942186610048679940) (lf 100066832859176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751783057) (lf 123709085556881) (lf 17248952545)) (node (node (lf 12147990677) (lf 15772221512) (lf 12147990677) (lf 12147990677)) (lf 35738222026805) (lf 15101304989) (lf 3506487)) (node (lf 6509797401) (lf 140750441922736) (lf 132506789388457) (lf 3375473)) (node (lf 128104447385737) (lf 1679555) (lf 9445818464107209818288) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14832738501) (lf 1126035161941164210)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 14765670596) (lf 3383707)) (node (node (lf 118209782145171) (lf 16912449643) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021045) (lf 123710025162959) (lf 3375433)) (node (lf 29140078370853) (lf 125907571875973) (lf 62129722662989) (lf 3441021))) (node (node (node (lf 13221601413) (lf 16912449566) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 16040730831) (lf 8255135803)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 1108007568553951430) (lf 3227941)) (node (lf 102814874558611) (lf 35738356244535) (lf 140752589668560) (lf 3424599)) (node (lf 6641602578041397330052) (lf 118210990497927) (lf 8855504637150434525356) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 62128917192721) (lf 1153060608667254972)) (node (node (lf 10268876947) (lf 15302418532) (lf 10268876947) (lf 10268876947)) (lf 1531963) (lf 68725718605853) (lf 3211569)) (node (lf 2080612377) (lf 1581121) (lf 1044961022799544484) (lf 3424613)) (node (lf 819750800901554310) (lf 114912455614601) (lf 1657386792662171728) (lf 10200834072))) (node (node (node (lf 92919001325703) (lf 109962437656616) (lf 92919001325703) (lf 92919001325703)) (lf 97318390276241) (lf 132506252353681) (lf 1157563658807279808)) (node (node (lf 30238247673875) (lf 125358687682646) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860061) (lf 14832738461) (lf 3277117)) (node (lf 4362280977) (lf 581699) (lf 16175145161) (lf 3482023)) (node (lf 1044928033423917192) (lf 1794255) (lf 1007699) (lf 10469228572)))) (node (node (node (node (lf 1409359877) (lf 12080021534) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 15906480269) (lf 17249001705)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 14765555860) (lf 3277077)) (node (lf 963870385950048390) (lf 139101174472885) (lf 122610177982670) (lf 3490121)) (node (lf 55528088969221) (lf 8412634141899923931268) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 13893165199) (lf 2072701)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 1108007568553853078) (lf 3408169)) (node (lf 119859250946194) (lf 4362592311) (lf 1053967672365564066) (lf 3391835)) (node (lf 30239724216359) (lf 1646665) (lf 925807) (lf 9664225296))) (node (node (node (lf 22541129293829) (lf 1925155) (lf 22541129293829) (lf 22541129293829)) (lf 62125695639569) (lf 132505178595529) (lf 210014103650366)) (node (node (lf 86321931657349) (lf 16107044931) (lf 86321931657349) (lf 86321931657349)) (lf 12819341499) (lf 12839366271999406604316) (lf 3424565)) (node (lf 2080579601) (lf 4362575921) (lf 7449665575) (lf 3408231)) (node (lf 1333091880732508196) (lf 1044949476249747652) (lf 132507057856689) (lf 100065759117336))) (node (node (node (lf 110510650499205) (lf 11275165736) (lf 110510650499205) (lf 110510650499205)) (lf 106114751733905) (lf 6107619411) (lf 3227907)) (node (node (lf 30238247673863) (lf 138552827412566) (lf 30238247673863) (lf 30238247673863)) (lf 68723839311917) (lf 1826911) (lf 3408193)) (node (lf 10625612833327407104016) (lf 1630403) (lf 1080992018976014504) (lf 3391859)) (node (lf 10994736881380318609442) (lf 1053962173398220994) (lf 679987) (lf 98966515908636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 6241755205) (lf 2023603)) (node (node (lf 110511187435657) (lf 105565196386356) (lf 110511187435657) (lf 110511187435657)) (lf 8855301943827497320616) (lf 1728659) (lf 3326211)) (node (node (lf 47832446984199) (lf 138553498501216) (lf 47832446984199) (lf 47832446984199)) (lf 68723570745373) (lf 53332690001951) (lf 3227973)) (node (lf 417827) (lf 55530236715013) (lf 1007723) (lf 3252619))) (node (node (node (lf 4630814725) (lf 13422362654) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 6375989319) (lf 2097384)) (node (node (lf 936845489248239752) (lf 123157516910646) (lf 936845489248239752) (lf 936845489248239752)) (lf 1387141674136125460) (lf 1540282755446358038) (lf 3473689)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 1585320401457348688) (lf 3293515)) (node (lf 99517413531813) (lf 47833655336967) (lf 132507057823949) (lf 3506559))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 62128917192783) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 14832853147) (lf 3162411)) (node (lf 6241361941) (lf 4228309039) (lf 1603340847750348836) (lf 3440993)) (node (lf 3691372583) (lf 12101424440460528091144) (lf 909391) (lf 125353990062096))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783081) (lf 132505178579145) (lf 141304224686305)) (node (node (lf 12147957909) (lf 123158724870216) (lf 12147957909) (lf 12147957909)) (lf 12550824091) (lf 139103053766813) (lf 3408183)) (node (lf 6510092319) (lf 106115624304816) (lf 196819963920422) (lf 3178861)) (node (lf 92919941079177) (lf 1044949476249731208) (lf 9445818464107210014928) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 14832771277) (lf 1859795)) (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3959857203) (lf 14832787653) (lf 3482023)) (node (node (lf 100615582834823) (lf 138553766936676) (lf 100615582834823) (lf 100615582834823)) (lf 106115557187741) (lf 6376054863) (lf 3211591)) (node (lf 1466531) (lf 125907840344261) (lf 2056427) (lf 3375485))) (node (node (node (lf 13221568645) (lf 876574) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 100949364644900102929432590) (lf 8389615675)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 103366241173668) (lf 118211661586583) (lf 3211553)) (node (lf 10268885128) (lf 9298023808194401697964) (lf 1153045214564942032) (lf 3211601)) (node (lf 125906229502117) (lf 98530627489893313900199942) (lf 132507057627309) (lf 9663922192))) (node (node (node (lf 13355835527) (lf 13423108168) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 62128917192777) (lf 1153060609606910140)) (node (node (lf 10182836931262867980292) (lf 15033172035) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 3309867)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 130307497435301) (lf 3539297)) (node (lf 96218610196615) (lf 128106595147973) (lf 1974385) (lf 138548129792016))) (node (node (node (lf 79791760533807327459983364) (lf 105564391079976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607919) (lf 132506252353737) (lf 17248952513)) (node (node (lf 12147925125) (lf 131954818023496) (lf 12147925125) (lf 12147925125)) (lf 68723839311931) (lf 139103322218701) (lf 3522871)) (node (lf 4362313745) (lf 140750441906352) (lf 15638241481) (lf 3408241)) (node (lf 792726454291169416) (lf 1794253) (lf 9445818464106941382832) (lf 15771828248)))) (node (node (node (node (lf 1335443) (lf 286750) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 15906480325) (lf 2023639)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 14765670548) (lf 3178761)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 123160269373654) (lf 3408201)) (node (lf 55528357437477) (lf 15369609413) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 14027448463) (lf 16980599003)) (node (node (lf 12013723795) (lf 109964048269376) (lf 12013723795) (lf 12013723795)) (lf 103366241058964) (lf 999917328870719638) (lf 3309861)) (node (lf 119857237680274) (lf 4362592315) (lf 140752589652176) (lf 3473751)) (node (lf 8412490009117514285188) (lf 118211393151111) (lf 9298240007368015970476) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 101553310987325458780586000) (lf 210014909087838)) (node (node (lf 99516339626131) (lf 1925187) (lf 99516339626131) (lf 99516339626131)) (lf 4228358203) (lf 68725987057741) (lf 3326257)) (node (lf 2080612369) (lf 35738356260913) (lf 1062975421309026468) (lf 3457381)) (node (lf 1384489) (lf 128106595147913) (lf 1657386792662171696) (lf 10939990040))) (node (node (node (lf 110511187370119) (lf 117659019165736) (lf 110511187370119) (lf 110511187370119)) (lf 106114751766673) (lf 8855446076609906966728) (lf 3162371)) (node (node (lf 47830433718291) (lf 14362173526) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977645) (lf 16980353181) (lf 3211583)) (node (lf 6509764625) (lf 680003) (lf 16175145129) (lf 3506545)) (node (lf 1044931881915957384) (lf 1925327) (lf 1007667) (lf 10469269532)))) (node (node (node (node (lf 2483101701) (lf 12214255646) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 1695823) (lf 17181884648)) (node (node (lf 792713258540826760) (lf 12214362166) (lf 792713258540826760) (lf 792713258540826760)) (lf 12282388627) (lf 1761367) (lf 3211543)) (node (lf 1253401) (lf 106115557073053) (lf 1843297) (lf 3539273)) (node (lf 55528894341157) (lf 1630279) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 16040845519) (lf 68726792364093)) (node (node (lf 7748434236364146507923) (lf 12885778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711974) (lf 6376104027) (lf 3424553)) (node (lf 1286173) (lf 4362592303) (lf 1876069) (lf 3178845)) (node (lf 3154452519) (lf 44535120453701) (lf 7584211023) (lf 13087408144))) (node (node (node (lf 22541666164741) (lf 1335403) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 114912858284177) (lf 1720442135247568958)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 12685107355) (lf 15101305051) (lf 3473717)) (node (lf 4362330137) (lf 1441187619047702576) (lf 196819964149830) (lf 3424615)) (node (lf 1333088032240467976) (lf 936859236700815496) (lf 141303419347153) (lf 105563317338136))) (node (node (node (lf 92919001325701) (lf 15771959336) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607913) (lf 5839151123) (lf 3252619)) (node (node (lf 47830433718279) (lf 125359358771296) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311901) (lf 53332690034775) (lf 3473729)) (node (lf 10625756948515482959888) (lf 1728707) (lf 1925227) (lf 3424627)) (node (lf 1433773) (lf 1679437) (lf 1666398938913718322) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 7315497029) (lf 2056419)) (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 8855301943827497320592) (lf 14698602707) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 15301697636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 95507501207548606221221916) (lf 6510338127) (lf 3260741)) (node (lf 811043) (lf 11953832472922519257092) (lf 1941739) (lf 3449251))) (node (node (node (lf 9463472261) (lf 14362001438) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 7449731143) (lf 2056315)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 1540278906820018198) (lf 3490073)) (node (lf 84122707067016) (lf 139100905971869) (lf 141302345490653) (lf 3342667)) (node (lf 125905692598437) (lf 4899528711) (lf 132507057823917) (lf 3539327))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 53331750395977) (lf 141304224522429)) (node (node (lf 29138736029701) (lf 13423370312) (lf 29138736029701) (lf 29138736029701)) (lf 855784546461073558) (lf 16846151899) (lf 3195179)) (node (lf 6241624093) (lf 4228309023) (lf 130307766132933) (lf 3473761)) (node (lf 3691307015) (lf 1477220814650114056) (lf 909359) (lf 9664552976))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 114912724066449) (lf 141304224686273)) (node (node (lf 99516339626117) (lf 125357748158536) (lf 99516339626117) (lf 99516339626117)) (lf 16845856923) (lf 15101305037) (lf 3424567)) (node (lf 1946361873) (lf 1153027620231151792) (lf 16175145189) (lf 3309933)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 15771861020) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 15906513101) (lf 1859763)) (node (node (lf 7379454317793297612932) (lf 123157382692916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3557187603) (lf 14161584277) (lf 3514795)) (node (node (lf 118207768879239) (lf 16107044971) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472891) (lf 6376054815) (lf 3227975)) (node (lf 1859747) (lf 15369576645) (lf 1941613) (lf 3391869))) (node (node (node (lf 10000375941) (lf 1925150) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 14027448519) (lf 1007707)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 103366241173652) (lf 135804653068487) (lf 3244321)) (node (lf 10268868744) (lf 9298023808194401632412) (lf 123709958095056) (lf 3359063)) (node (lf 125905692565637) (lf 118211393167559) (lf 139104127590605) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 53331750363153) (lf 1153060609606779068)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 1107989974220062870) (lf 1810525) (lf 3326251)) (node (lf 990895282651824268) (lf 105565935583406) (lf 1062977070778040516) (lf 3375461)) (node (lf 100616656707719) (lf 110514274869385) (lf 62129856946225) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 11274838056) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849681) (lf 123709085524113) (lf 17248821441)) (node (node (lf 6641530511650192507012) (lf 138551887888456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33539064504349) (lf 139103322218653) (lf 3391803)) (node (lf 6509797393) (lf 1597507) (lf 15638241449) (lf 3441009)) (node (lf 1044931881915957412) (lf 1925325) (lf 9445818463007429755056) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 1335326) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 13758931085) (lf 2023607)) (node (node (lf 96216999387271) (lf 131953475846196) (lf 96216999387271) (lf 96216999387271)) (lf 12550840499) (lf 14094467220) (lf 3326217)) (node (node (lf 819738705199775878) (lf 138554572243056) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115557138605) (lf 123160269373646) (lf 3424585)) (node (lf 29139809902597) (lf 13758931077) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 14966972615) (lf 16980598971)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 1108007568553951382) (lf 3227943)) (node (lf 119859250954395) (lf 35738356211759) (lf 1859683) (lf 3490135)) (node (lf 8412526040113556504708) (lf 927851487757353094) (lf 9298226494919463764140) (lf 100065222246416))) (node (node (node (lf 22541666164743) (lf 15301640227) (lf 22541666164743) (lf 22541666164743)) (lf 35737416572945) (lf 101553901350691461298487312) (lf 210014909087806)) (node (node (lf 10537312403) (lf 1597547) (lf 10537312403) (lf 10537312403)) (lf 4094124083) (lf 68725987057693) (lf 3375413)) (node (lf 4362330141) (lf 4362592317) (lf 1062977070777794724) (lf 3539301)) (node (lf 26940786663461) (lf 128107132035269) (lf 1657386792661942320) (lf 92369177608216))) (node (node (node (lf 110512261111943) (lf 123156577386536) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607917) (lf 8855446076609906966672) (lf 3187075)) (node (node (lf 30238650343447) (lf 15772336214) (lf 30238650343447) (lf 30238650343447)) (lf 35738221977629) (lf 139103053652125) (lf 3350935)) (node (lf 6510092313) (lf 811075) (lf 132506789159081) (lf 3539313)) (node (lf 1044931881915941000) (lf 1794243) (lf 811091) (lf 10940022812)))) (node (node (node (node (lf 4630585349) (lf 12885426206) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 5436465223) (lf 17181884648)) (node (node (lf 936828446616682632) (lf 13087719478) (lf 936828446616682632) (lf 936828446616682632)) (lf 6863008549520194945170) (lf 52232641470535) (lf 3293463)) (node (lf 1677910037) (lf 139101174472877) (lf 53332690051153) (lf 3162443)) (node (lf 55528894275589) (lf 47834058006599) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 14966972559) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 15772155968) (lf 1220629) (lf 1220629)) (lf 1396149973036711958) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 4093878299) (lf 4362592287) (lf 1603340847750594628) (lf 3318163)) (node (lf 30239321546759) (lf 40136939708425) (lf 7584210991) (lf 109960827043856))) (node (node (node (lf 40133852209157) (lf 1925283) (lf 40133852209157) (lf 40133852209157)) (lf 91880723694654925561987088) (lf 132506252353743) (lf 17249050865)) (node (node (lf 10537345173) (lf 16912449603) (lf 10537345173) (lf 10537345173)) (lf 16845873339) (lf 139103322218715) (lf 3506485)) (node (lf 6509813785) (lf 141300197744829) (lf 196819964149798) (lf 3457383)) (node (lf 1333091880732508168) (lf 8560226109437932765320) (lf 141303419347121) (lf 10201096216))) (node (node (node (lf 110511187370117) (lf 131952670539816) (lf 110511187370117) (lf 110511187370117)) (lf 132503030800529) (lf 6107586579) (lf 3260675)) (node (node (lf 47832447000599) (lf 15033262176) (lf 47832447000599) (lf 47832447000599)) (lf 33538661785629) (lf 6510338139) (lf 3522881)) (node (lf 1335331) (lf 1859779) (lf 893035) (lf 3473779)) (node (lf 1417379) (lf 5436448837) (lf 2056439) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3a48cc3a30945 0xb2a163c2c70c0a 0x6a415a42cf852a 0x18a432c491b81ce) (w 0x196248fc347123b 0x1e443a849218be6 0x24a491c76d0ea3 0xc641574093882e)) (q (w 0x249e3ce872e924b 0xf1c25489298e26 0x17e4160492b8746 0x1a3c3af86eb0ac6) (w 0x12a439a87370d1a 0x1b8a346c3a30382 0x142448f492d8f3a 0x24c63c8878e925f))) (q (q (w 0x24d631f89338e86 0x7ec1a281bb0579 0x19f435886c90342 0x1433a867b0cee) (w 0x24e62dd8656926f 0x12542d180370735 0x120c31a864b0926 0x24f616e813a9277)) (q (w 0x196449fc5f5057d 0x1a2c34787a10dd6 0x12924a0c7330e6e 0x182424a49438bf6) (w 0xafa4a3c64b128b 0x252e08189498516 0x1e344a6c79d0f35 0x143c3218659129f)))) (q (q (q (w 0x40c25349518c52 0x12d430184ba92a7 0x12ee28983af096b 0x3b44aac391092d) (w 0x2566498876c92af 0xa924adc5d30c7e 0x198445c495d818a 0x19bc461495f8cc6)) (q (w 0x15724b0c95f120a 0x39424a49638a72 0x259e3c886fa92cb 0x17f24b4c79d0e81) (w 0x1b6a3bcc6930ef2 0x1dcc39a46db8f0e 0x24b436b496b8ebe 0x25be2bc862492db))) (q (q (w 0x25c6436856f1175 0x25ce3f1856d0fd1 0x1cba4bac5710a9d 0x1a4c36b472f92d2) (w 0x1d263a5874892d3 0xa9a4bbc9670db1 0x19524bcc6890db2 0x25f6251897b8be6)) (q (w 0x83a4bfc38b0925 0x6240d281ab1212 0x260e19d86589303 0x1aaa4c2c79d0df1) (w 0x1e743c646ab8f16 0x1a7634e8106930f 0x1fea4c4c5730c49 0x1814157498b81ca))))) (q (q (q (q (w 0x263e138820e931b 0xdb24c8c38b0935 0x1b8c15e499384fa 0x265e2368534932b) (w 0x1d644ccc79d0ed5 0x267630b86229337 0x168c329499f8af2 0x1a0e341869e9343)) (q (w 0x226234fc0e50255 0x39444b49a381ca 0x1b3439f8724934b 0x18824d3c1fb07ce) (w 0x26ae47189a98c2a 0xaba4d6c6170c41 0x26c606c89af8532 0x25f24d9c0d90031))) (q (q (w 0x188a214c4290856 0x1a1c367442b8af2 0x120424a46cf83f6 0x26d649084a292fb) (w 0x193a4dbc5f90a85 0x18dc10749b9864e 0x262e06f898a9377 0xaba4dec4f50929)) (q (w 0x87c10749bf852a 0x270e3c886d89383 0x13de27b85a90ca5 0x1e6a4e2c327055d) (w 0x62c0f94985930a 0x163c32949c78312 0x272e112820e9393 0x1d3c4e6c79d0eb1)))) (q (q (q (w 0x27463178658939f 0x274e30186110599 0x13324eac9cf0ac5 0x1b340fd49d78c6a) (w 0x26664cc879a8d9b 0x276e32d89d98bae 0x12924eec9990cad 0x208c00c49df9242)) (q (w 0x43c0858823902e 0xb324f1c82713c3 0x63441f89e58c32 0xa544e249e78316) (w 0x15dc13e81f4938b 0x27a6190836c8aef 0xa9436dc6db0f25 0x27b63c3879293d7))) (q (q (w 0xaac4f7c6db0c85 0x26ce07689b293e3 0x184a4f9c4d70c85 0x13cc4c844c38986) (w 0x27d6042812c9323 0x12da4fbc165104d 0x24b43c649f98902 0x18a419d8643057a)) (q (w 0x27f619d82bc93f7 0x1aea4b3c9670f1d 0x4aa4ffc6d90f22 0x36c0974a01817e) (w 0x281620a85b49407 0xa8a503c38f0aa5 0xc0c26b8a0993de 0x28360b287d09417)))))) (q (q (q (q (q (w 0x1a3c3d087371369 0xaf437386eb0d16 0x124a345c33b0a06 0x1e1c399468f899e) (w 0x128c4dac7a10e67 0x17d42fd8983141f 0x1c5a345c5030d16 0x1d163a287178f0e)) (q (w 0x1b9e3d087870dcd 0x19ea508c659057a 0x284e00286c90f0a 0x153c2a9822b0b69) (w 0x285e192820e942b 0x1dbc35ec7870d79 0xc4e1898a169433 0x135449ac9350a49))) (q (q (w 0x1e3c3214a178b2e 0x24cc3214a1b8d12 0x287614582a29267 0x150250fc7850e45) (w 0xa541584a218be2 0x289628184a29447 0xaf22d7c5af0a9d 0xca41074a278516)) (q (w 0x6642a14315862a 0x1a1634386848653 0x154c11285df1409 0x1a1e0d5855103ee) (w 0xabc07380d50031 0xbf43ec87cf052a 0x1492502c2e905f2 0x28ae3d28a298e92)))) (q (q (q (w 0x1cda516c92f0a12 0x28be37587378e96 0x76a4d7c0d5135d 0xcec5134a318332) (w 0x28d619d8a109467 0x284251bc6290c85 0x18a42848a39868e 0x28f61a583689477)) (q (w 0x22b251fc78d0c85 0x1792520c8a70b22 0x12a2521c5ed044a 0x290c2db4a45945e) (w 0x28bc1604a438bca 0x3fc14584a9145f 0x29262cc8640948f 0x1c6a525c15f103d))) (q (q (w 0x1b063608a4d8e96 0x1902527c1df0792 0x1a4435445cf8b9e 0x19f433d80048d53) (w 0x19f634989948cf7 0x1a4e121823f06cd 0x179c2f6840f0b6d 0x239c2c888ec932b)) (q (w 0x294e03483c694a3 0xab252ac4070c7d 0x1a443614a57852a 0x296634886ec8d87) (w 0xcc432b4a5b857a 0x1a422683c894bb 0x1a4634886e094bf 0x295a509ca1303f5))))) (q (q (q (q (w 0x11341e04a61835a 0x1b2636481fa94c7 0xf9a532c5f90579 0xc2c10747238e46) (w 0xc8c188820e94cf 0x1dc63b987708647 0x28c2534c7510e29 0x1d4435d4a6b84b2)) (q (w 0x29be01a82ae94db 0x1c62538c227055d 0x17d44c147198ee6 0x113422987be94e7) (w 0x29de0af882494eb 0x1ffa53cc0f70585 0x196253dc17702d6 0x19d40024a7d8bea))) (q (q (w 0xd1c53c46758cee 0x29e649386d68cef 0x129a35fc7730d7d 0x3fc1458a7f945e) (w 0x2a0e19c82c29503 0xb02542c0f91039 0x133c24a4a878516 0x11344454a89817e)) (q (w 0x2a3619f881c9517 0x20c2547c3990aa5 0xd1c4a84a91868e 0x2a560cc81dc9527) (w 0x190a54bc0910141 0x2a6e1528a998bea 0x1a2634486d90f1e 0x2a5236cc3990935)))) (q (q (q (w 0x140c43a478f80d2 0x2a7e0af881a953b 0x1b7e3cb86df1535 0x11d23cbc079013d) (w 0x1046051809d0822 0x1b8c54dc79d0d71 0x2a8624289bc8dc7 0x18fa551c0550791)) (q (w 0xb943094aa58b22 0xa2c51d42e585ce 0x1664180864085cf 0x1cbe3978524954f) (w 0x4ba554c7330945 0xc0c3ff4aab8112 0x299e18b8a66955b 0x2abe32a89990ba9))) (q (q (w 0xa92558c5c3049a 0xe0424d4ab392da 0x17c4267853f156b 0x286650c81de956f) (w 0x20a255cc15d1051 0x120424b4abb81f2 0x2afe3ce874e957b 0x2b06287833f0cb1)) (q (w 0xa9c561c5f90a81 0x1e1c3708753158b 0x1b863cc87930e02 0x1752563c06903bd) (w 0x17c432e49dd93ba 0x4408c4ac98aba 0x143c2544acb802a 0x17dc2ae4acd8746))))))) (q (q (q (q (q (q (w 0x299a568c4a7159f 0x2b4e1b5836904d6 0x13a431086030925 0x19342a482ac95ab) (w 0x189431085ff0c0a 0x182c10f82ac8a93 0x195256bc2250c9a 0x2afc3cd4ad98b76)) (q (w 0x27664ec8654957f 0x188256dc7870f41 0x19ac30f4add8cde 0x7f4100834e95bf) (w 0x24003811895c3 0x2b9633789a895c7 0x19044f6c9ed0ea5 0xa545378a5695cf))) (q (q (w 0x44c24484b894df 0x120425c4ae98c32 0xc6c48a8a6695d7 0x2bbe33789ac95db) (w 0xc76186831d041d 0x157c32089870eb1 0x188a4c3c5390b22 0x3e440f4af18ada)) (q (w 0xa5c0da82ac95e7 0x19bc3124af58402 0x14402982cc95ef 0x17142e389a695f3) (w 0x2bf62fb856295f7 0x6d24d9c37b1365 0x266c2ae4aff8072 0x1e1c3b74b018baa)))) (q (q (q (w 0x742581c75d0baa 0x274c1658b058486 0x142c4d34b078c22 0x100c2cc8341068a) (w 0x175432b86550842 0x1e1c3b587a10bae 0x15943ac875d0f3a 0x2c262dd86290382)) (q (w 0x157a585c76b0bad 0x4b2581c5911606 0x2be45824b0d808e 0x44425c82cd0596) (w 0x18a42dd8986960b 0x14e42dd8b02961f 0x4bc01582b09607 0x143c48f4b1181c2))) (q (q (w 0xb142fd84aa9627 0xb1258ac6e90e6a 0x1e84374865d0bea 0x1d743af87870ee6) (w 0x2c6649185d4962f 0xdac1b6834d0639 0x83c18e8a3c9637 0x28f658d827704da)) (q (w 0x2c5258ec5f10ab9 0x2c561a381030a1e 0xb1258fc0e50561 0x157c38085f90dda) (w 0x143c5898b170f4e 0x157a162c3470206 0x1e1c3a946ed962e 0x23ac2b989108ea7))))) (q (q (q (q (w 0x1e6e4b4879a962f 0x1d724b4c58f0c99 0x18a44ec4adb95b6 0x1d7e3b9875e93b3) (w 0x2c14590c11113cd 0x117c2898532960b 0x1d6654d87589647 0x30c2558a790551)) (q (w 0x280a53cc47d051e 0x16443204a9b80fe 0x2c9e198891c964b 0x2ca647d850f1065) (w 0x4a23aac7730ea9 0x125a3b9c12d0052 0x2cb60978b2b805a 0x133c24d4b2f81c6))) (q (q (w 0x2cce07282ae9663 0x83a59ac23f06d5 0xdb41a5834d04ee 0xd2c1074b3786d2) (w 0x2cee27486529673 0x193259ec04f1619 0xe8c4764b3f8b46 0x9044e04b4191f2)) (q (w 0xdb415782b5052e 0x1d2c38d83c89383 0x2d0e07284968e37 0x17625a2c5bb13b1) (w 0xac25a3c63f12b2 0x12045a1460f8c1e 0x1a1634280049693 0x2d1a5a5c5110969)))) (q (q (q (w 0xcc41b44b478c52 0x9b45334b4d85d2 0xdac1a68a66969f 0x16ec1624b5186da) (w 0x2d4e0818830858b 0xe8c2b24b55915a 0x2d6616d834e96af 0xcba5adc33f12a1)) (q (w 0x6c41584b5d840e 0x2d86220853296bf 0xa5416782430599 0x2d9629c855e96c7) (w 0x2d661678b6316b1 0x46a538ca710561 0x16ca5b1c009000e 0x193c2a4822b09da))) (q (q (w 0x181415685ff0c9a 0xcc41634b678c42 0x12525b5c1b916d3 0x16ec2ea4b6d8c06) (w 0x1bfe38086fe96df 0x1762380c3310591 0xc40a74b7188a2 0xe8c29c85628063)) (q (w 0x2b044da84a496e7 0xaba5bac6290a1e 0x6d25bbc29516b2 0x2de61588497071e) (w 0x2dee3e6825b122d 0x2df6476825b0f7d 0x196a5bfc04f0591 0x16ec2b28b8195b6)))))) (q (q (q (q (q (w 0x1e1c3ae4b838746 0x2e1615b8b208ebb 0x2e1e0c4818d163d 0x14c25c4c4e90929) (w 0xc3c1074b8b89f6 0x143c40d4b8d863e 0x2cbe3018b2e971f 0x2aa63d0850f1551)) (q (w 0x195a5c8c5470c95 0x18a45604b938c52 0x2e5e1ce83dc972b 0x2e6645782fd0ff9) (w 0x2e6e47782fd1009 0x287e1f38a1f0e09 0x16ac2d18aff0561 0x259424d89470c22))) (q (q (w 0x16ca57fc0e509d2 0x10541588a710a9a 0x259424d89470c22 0x251a5cec0e509d2) (w 0x3942748b9d0b0e 0x40c4574aff95fe 0x2d3c59b4b9d9066 0x9dc1b64b4f96a2)) (q (w 0x161c3264b51862e 0xda415789c10c16 0xa6408d49c18636 0x143c48e4b9f852a) (w 0x24e01980929743 0x18e214fc18d053d 0x16242e546398b1a 0xee61bd83b88b97)))) (q (q (q (w 0x14ea1dbc37b076d 0xde41cd453b86fe 0x74e0c581d28737 0x16ca0e8c18b03a1) (w 0x161c2da45b38b0e 0x16de2c385b68b6b 0x6ca0dac1890369 0x6240db41b38312)) (q (w 0x2e8e30b82ce836f 0x187a5d2c6150c39 0x18543114ba78c2e 0x2eae33589889753) (w 0x1682492c0dd1249 0x15fc2cf45a18afe 0x7260c181c88b3f 0xeb21c4c3710711))) (q (q (w 0xdc41c343ad86e6 0x6860c081a0870f 0x2b320d1c1810345 0x198456a40f981f2) (w 0xc961928ad6959b 0x2c1a56ac20b15e9 0xfdc49d4ad78c06 0x10a628684289277)) (q (w 0x281257ac58115f5 0xadc5824a058fc2 0x24de0c0893695f7 0x12340c6810009) (w 0x19fc00246798cf2 0x19fe36281fa800b 0x7ea362c6c703f5 0x1bbc16c41fb8d96))))) (q (q (q (q (w 0x1b1e38f83e685b3 0xf9a365c72107cd 0x1c9c1f346ef8e4a 0x10b6394842c87cf) (w 0x17f225fc73b097d 0x1df42fe471f8ef6 0x1c963c185fc8e43 0x17f2393c7810bf9)) (q (w 0x1e7421645fd8efe 0xb663c882d8885b 0x1c7a25fc791097d 0x1e1c390471f8f22) (w 0x1a9e3a586a68e43 0x1b1a33fc7890cfd 0x1e2c33c46c78f12 0x1b163c586c48cf3))) (q (q (w 0x1aca365c78b0d95 0x1e1435b46b38f0a 0x1c163c287048d6f 0x1c1a387c7850e1d) (w 0x1da400247078ed2 0x7ee3b481fa800b 0x1c42384c73f0e11 0x1cfc34047118e7e)) (q (w 0x1bbe39f86ee8d03 0x1b5234bc6f70d2d 0x236400c46d58dee 0xfc61f880188def) (w 0x621bec37d0031 0x211400c437986f2 0x1cee46b80188e53 0x621b7c36f0031)))) (q (q (q (w 0xdfc00c437b86f6 0xfae1f5801886ff 0x621fbc3f70031 0x234c00c473f90e2) (w 0x1da646380188e97 0x623bdc8b30031 0x237400c477d91c2 0x1e0646580188eff)) (q (w 0x623c1c89f0031 0x233c00c47858fc2 0x1e2644480188f0f 0x623c5c7bd0031) (w 0x5c1fd40199006 0x1e4642483fa802f 0xfea006c00d07f5 0x217c3c840138026))) (q (q (w 0x1bde42f86f687f7 0x1ca229dc18f0a75 0x217439d472982fe 0xdbe423836e8e77) (w 0x1cfa1bfc18f06fd 0x21643a5473f906e 0x1da642687688e97 0x1df23bdc8430ef5)) (q (w 0x218c3bf477d90ce 0x1e0642887808eff 0x1e123c1c83f0f05 0x21543c347858faa) (w 0x1e2641d87888f0f 0x623c5c7b10f15 0xfb449d40198fee 0x1a1e2b786868f23)))))))) (q (q (q (q (q (q (q (w 0x2bea3cec7d51409 0x66456247b18c32 0x6644db82a28f7b 0xbdc17c88128fc3) (w 0xa3c1468a129007 0xaac1528197108b 0x15a41c783e49093 0xac0da487188da)) (q (w 0x1f82444c2b114e2 0xde23f0c9c30ea2 0xa8a44fc10d0212 0x1e4c34887531586) (w 0x6642c886410f32 0xce408182be9167 0x1e9c52c82be918f 0x16cc117864e9197))) (q (q (w 0x126c20a8609119f 0x234e2748947092a 0x6ac46bc2990561 0x34c071873e91b3) (w 0x9742c88b7091bb 0x24ee1d1888a91c3 0x12a423e83a50cf5 0x16ec44b49b7894a)) (q (w 0x2b0e14588c6940b 0x6a41584ac5915a 0x1fea582c29515f7 0x192a583c2f905fa) (w 0x12141bc48cf919e 0x2eb624d896516e3 0x2ebe2498415119d 0x24c43228ab71649)))) (q (q (q (w 0x23842c8876d0ea2 0xa2c559894a956f 0x43408487889763 0x1b743aa85409767) (w 0x22cc15185f1176b 0x194a5dbc5910332 0x9d459c4bb989ea 0x2ce61b6836904d6)) (q (w 0x193a5ddc34d06d5 0x17d45db4bbd89ea 0x3c425c48b39166 0x2efe01a82ac976f) (w 0x83c56acad5052e 0xdb41b483250482 0x8ac2d94bc19382 0x193c15684191787))) (q (q (w 0x2f162ff86050c9a 0x194c32782251375 0x6f40e18a129377 0x2f0618d8bc0978f) (w 0x2b5614b8ad5055d 0x9d613a826b041d 0xd92079c0f30cf5 0x7042af4bc98662)) (q (w 0x27425e5c5390b76 0x112c1f349d189fe 0x182c3284bcd888a 0x164c2e94bcf8b66) (w 0x2f4e0e08b6497a3 0x2f562bf85810ba9 0x2f5e0c1818103b5 0xafa5eccad504e9))))) (q (q (q (q (w 0x1434d4bdb8526 0x2f761a3881e800b 0x13d45efc0eb0929 0x2f8e0e0856297c3) (w 0x2f961a385090cb5 0x2f9e06c80ed06dd 0x25fa5f4c3b107b9 0x3b424a4beb89e2)) (q (w 0x2fbe2dd855c97db 0x5c3bd4bf18a72 0xaf25f9c00d0026 0x6fc1604bf58bea) (w 0x2fe60b587f297ef 0x150442b4bfb82be 0x3ca5fec181030e 0x3dc15f40f381f6))) (q (q (w 0x2ffe2c8853e81f7 0xdc41bb88d111be 0x300e0af87f29803 0x15fc2c286411225) (w 0x301e3148b24980b 0x20ca183c6f1060d 0x161431f46f182be 0x302e2408bde9813)) (q (w 0x125a606c62d0c85 0x8e432b4c0f817e 0x1d942d04c11846e 0x1b422d0c57f0d8e) (w 0x1caa131c2630cfe 0x1a1438546d18d8e 0xdc4011872b870e 0x305607889f89827)))) (q (q (q (w 0x305e1b9837114a5 0x158a60cc5830a81 0x8dc15e4c1b8bf2 0x30262bf8c08983b) (w 0x307e0c1818103b9 0x158a002c0050199 0x8d45b240418082 0xc6440940cd8472)) (q (w 0xfc02042358636 0x1061ff8386807f 0x772610c5390a7d 0x160432a4c2380d2) (w 0x18c432c4c258b0a 0x14e401f4c27866a 0x30ae03483c89853 0x190260cc57f1831))) (q (q (w 0xde2616c59d042a 0x840ee4c2f8072 0x5c009874a9863 0x1740f04c33801a) (w 0x1864167405d8336 0xc6c4338aec859f 0x30be0c48c2e95db 0x292a5f9c8bf17e5)) (q (w 0x18c432b4c3582ee 0x30e607b82c0986f 0x30ee24b841309f1 0x30f63d584f50f99) (w 0x167a61fc01706f5 0x1e023b3c6ef0ece 0x23dc00b800d0026 0x310e0af88269883)))))) (q (q (q (q (q (w 0x2de2622c7450795 0x255c14c80d914e2 0xecc08a84b896f3 0x309c4d34c478c32) (w 0x253453982be984f 0x1d640ef4a73925a 0x312e30484929893 0x772626c385078d)) (q (w 0x14e40e0854314da 0xc6407589be94db 0x31460e081dc989f 0xffc31f89ed0a7d) (w 0x109c2b14c538b36 0x31560e0853917a6 0x24ba62bc39d0969 0x19de33b8c598dce))) (q (q (w 0xe6a16fc2df15a9 0x316e24a84970826 0x193262ec00901b2 0x14244194c5f8c6e) (w 0x295c53781b498c3 0x2e8c5ac8ae118c7 0x3196006839a96b3 0x1d8a633c65f1351)) (q (w 0x13fc3774c6994b2 0x13fc3914c6b8a0e 0x19f435c4c6d8a0e 0x2ede1ce8bb68cfb) (w 0x14e40e08c490ac5 0x9dc136820e9893 0x6340c482ac84ef 0x31c633689a898df)))) (q (q (q (w 0x62622cc450a49 0xad2639c0eb01da 0xc646374c758632 0xecc61f4c778fee) (w 0x145c2594c3f875e 0x5c009877e98f3 0x24b415f4c7b9222 0x18ac31f4c7d8df2)) (q (w 0x31ce06c8c7298ff 0x14ea539c33b14e5 0xb41ed4c818b16 0x36424b4c8387c6) (w 0x12b44f38ad6990b 0x2efc15744ad856e 0x2b5e07882c293cf 0x17524b4c2e912d1))) (q (q (w 0x1dc42a08b6503ae 0x1e8c3a8875d177f 0x12d2643c79f0f42 0x1952644c3b3022a) (w 0x321c32b4c8b8c52 0x16445ec83650662 0xc642dd85390c52 0x20bc41888330f5a)) (q (w 0x31dc0ea882b0fe6 0x30d4310866d0cc6 0x18540b5815f02ea 0x3ac19182ae97b3) (w 0x321e339862098ef 0x209a646c65f0c49 0x2f646214c8f81ee 0x3246331862097b3))))) (q (q (q (q (w 0x3ac5b64c9391f6 0x14fa64ac62316db 0xe6a64bc3830b36 0x10c1d64c99882a) (w 0xcdc0e282bc875b 0x3cc0e382c09937 0x327636686c90d02 0x108e211841f0ab9)) (q (w 0xdcc1b883c11189 0x28c01380a0993f 0x2a0e07b8a829943 0x4ea651c2f90c81) (w 0xb8c31c4ca58166 0x329e042887285c7 0x15cc654c66d0c49 0x28c01380949957))) (q (q (w 0x3c416340278142 0x4ba657c1b9195b 0x32ce03f8cb181c6 0x256a65ac4590a65) (w 0x1e7a65bc5bb0c52 0x18a45574cb98e3e 0x19843104aaf8b76 0x1e7c4988b249977)) (q (w 0x164431489dc997b 0x1fc070812e93bb 0x3306332864a997f 0x126a661c6171975) (w 0x168c3254cc589d2 0x2e3413b8bba998f 0x2d0a59bcb37061e 0x2c440168bbb8c22)))) (q (q (q (w 0x332e08881289993 0x1cfa666c049076d 0x11c0954ccf805a 0x17cc2524cd1859a) (w 0x335608884b699a7 0x24743148a1b0f3d 0x2cda66bc4d70606 0x1e40974b378cce)) (q (w 0x188266dc0db19b3 0x274c25c4cdd8cbe 0x12439f4cdf8222 0x338e03a837c99c3) (w 0x12dc672c437076d 0x18542448ce78972 0x16f41d0855c99d3 0x33ae2dd865a8743))) (q (q (w 0x6d2676c10f0259 0x1912677c0390a96 0x1140974cf193da 0xb40974cf38252) (w 0x33de53881b499eb 0x266c2b24cf98562 0x33f657e891899f7 0x2e8a67fc5670c3d)) (q (w 0x2dfe14a861716fe 0x21d2680c65f19fd 0x13c0e84d039352 0x341e12585d49a0b) (w 0xd9a684c6631351 0x3f434245db8bb6 0x1c8c1f389b701ea 0xe7c214842c936f))))))) (q (q (q (q (q (q (w 0x10a64a689270b82 0x12a4216c96b0ab9 0x2ffe29c8bfe9a17 0x12a4686c96b0ac5) (w 0xb2c16480f10372 0x26664cc85d29a1f 0x124a688c5bb15b2 0x29c46774d138902)) (q (w 0x345e1c784929a2b 0x2b4649389cd15a1 0x195a68cc7130791 0x143c5c14d1b95b6) (w 0x4545754b83867e 0x347e29c85409a3b 0xaf2690c46d0a65 0x129a691c183030a))) (q (q (w 0xbe44594d2581fe 0x34a633785309a4f 0x34ae24980370929 0x30ba501c07d1405) (w 0x34b615a82af0532 0x22c25f3cbe70929 0x12aa697cd290676 0x34ce2878d319282)) (q (w 0x125469ac0ad06dd 0x132e26284cb1a56 0x34de281833b1281 0x236c2ba8be310dd) (w 0xdc41b983c1089a 0x34e63af871906ee 0x1e341ae85cf0cad 0x1c7c3bc86fb0f3e)))) (q (q (q (w 0xddc1ba828b05f2 0x20822e7c33b0c52 0x40c4104d3b868e 0x34d269fc4a71a7b) (w 0x3841b74d3581c6 0x350e236852c9a83 0x351607483910935 0x351e1b8837314c5)) (q (w 0x34fa6a4c1651041 0x254a69fc37506e6 0x28fa4a9c37506e6 0xdd414582f90ef2) (w 0xdcc6994a3f86ee 0xdba699c10306ea 0x117c6a5c017001a 0x353e46a840d1a9b))) (q (q (w 0x35461bb83710651 0x194a6a9c22b0365 0x1fc0974d558642 0xdcc5f14d5786de) (w 0xc843274d5986ee 0x35362348d4c9ab7 0xdba6a0c0ad1a81 0xabc15a82990352)) (q (w 0x357e0d582b49abb 0x19426b0c38f092d 0x3a41b74d6389ea 0x24f43274d65815a) (w 0x28942818940927b 0x359e1ba837301fe 0x120469584f50269 0xcec1b78d671192))))) (q (q (q (q (w 0x34ac304893c9acf 0x24f61b7866109d2 0x38c27a8cf50935 0x23346b387df026a) (w 0x132c44e836f127a 0x18dc09d493d9162 0x13d419086630c9e 0x1d5a6b3c93d0996)) (q (w 0x180c24b4d698d22 0xb7417083689ad7 0x24f43318d670272 0x10dc25c41398996) (w 0x56446642e1896e 0x4cc410880109d2 0xdb412089ca8267 0x24f646a884706d2))) (q (q (w 0x23324e5c615096d 0x4cc49e4d6789d2 0x4ce331864f0c9a 0x359a49ec1711001) (w 0x2b405d84951a92 0xa92099c1331162 0x25f26a4c7790dae 0x4da6b3c01709e2)) (q (w 0xa2c07d4d6d8c6e 0x35be27a897c81f7 0x12ac39c8a591295 0x35bc46481030a1e) (w 0x221c6b68821068e 0xdd41b98133055e 0x4da05cc0b9015a 0x254a099c2dd0642)))) (q (q (q (w 0xa2c46386eb0e6e 0x208409b8327110e 0x359a4a9c8b105ba 0x185425b84b9086e) (w 0x235409989531192 0x2e405980bb015a 0x2e6265889d0272 0x4ce24a8413092d)) (q (w 0x233209ccc3b0929 0x4d24a9c80102d6 0x1f7c69a81390176 0x5e43dd40bb92a6) (w 0x46c093495380f2 0x12041b78d6512a6 0xa2c69c85fc92a7 0x249446288870c52))) (q (q (w 0xddc1ba86231aae 0x30ee30886031aca 0x227461d89531161 0x359459680b911be) (w 0x1d542a1495386de 0x92c0f84c3b8dba 0x188a6abc1b90322 0x359e69287351a72)) (q (w 0x1c7a6b6cd5910dd 0x349414587310c52 0x52446489e7110e 0x125c24d86110902) (w 0x35c61bb837506e6 0x180c2408d671191 0x2a026b3c37506e6 0x35740f988870372)))))) (q (q (q (q (q (w 0x1c6469c8c1710de 0xdd41b98d250e6a 0x305e69c8ba89503 0x221c14586290bf9) (w 0x17f61bb83751aba 0x221c38a87511aa1 0x17f44378bd914a6 0xdcc54088c9182e)) (q (w 0x12540a488d106e2 0xb461788c51ace 0x237c6b883990722 0x254c3ef836f1aca) (w 0x227426580b90176 0x4a43ef45fd919a 0x17f441080b302be 0x2e426580bb1aca))) (q (q (w 0x15d46b640bb919a 0x254e46a8d4c8bfb 0x260a540c4eb0a61 0x254c2974c178c52) (w 0x173c51f88db099e 0x32e460b4a3f8c52 0x5242984c2f8c52 0xabc53882dd065e)) (q (w 0x15720a4c6210c0a 0x16ec49c82dd95b6 0x236c6a6c37706e6 0x221c6a081490cd6) (w 0xd4c314833b147e 0x132c05c88df0176 0x18a46a64149913a 0x2e419d8a3f91be)))) (q (q (q (w 0x17f43124d41913a 0x1d746a088db0cd6 0x2ec31489830f42 0x13ec44e80b911be) (w 0xcc41b541498292 0x195c6a0c24b0bfb 0x1d7c3b587a30bae 0x236c2dd855d139a)) (q (w 0x34a429984411a9e 0x18a4337837706e6 0xb7456c4d4f91be 0x18a41bb83730b76) (w 0x125c597839a85bb 0x159c29a8d3509ce 0xb7446d89531756 0x2bdc33786210c06))) (q (q (w 0x5244588d4f09f6 0x2ec05c88df0996 0x1d845268a528293 0x231443784cb9ab2) (w 0xdc41b985730aea 0x188269ac66b0c4a 0xcec6a64d4f8cd6 0x1e8c69d86569a9b)) (q (w 0xdcc2dd855d0ebe 0x236c46f862906ee 0x2ec0a487df1a6a 0x3ea05cc89d0172) (w 0xa2c39340bb868e 0x3ee314837706ea 0x35620a4c4e70935 0x12ca69acc01139e))))) (q (q (q (q (w 0x14425b4d3b8902 0xb9409d4d5d8966 0x1324007856d0a76 0x35626b2c6151aba) (w 0x23126b3c713139a 0xdcc2408d650996 0x2e444e837111aa 0xb94264813a8997)) (q (w 0x185400784811aba 0x132c437856f0a76 0x4d209dc0b911aa 0xed4009813301be) (w 0x12046ae84b90992 0x235409d87df021e 0x4ee30a80b9001e 0x3572172c4150b65))) (q (q (w 0x15721dac6150902 0x22c42dd833b1702 0xdcc32f866311b6 0x4ec5d444cb86ee) (w 0x14ee30a8ade8277 0x12e26b2c61515d5 0x248c2e9404f809e 0x3ec44349238a7e)) (q (w 0x22c43148d4c81f7 0x19ac33788df11b6 0x151c30e4d4d8cc2 0x33164a38cc50c06) (w 0x3c26284eb0269 0x10c428d4135919a 0x4d429885350992 0xb7209ac8cd1a9a)))) (q (q (q (w 0x2eac5b344c98a1e 0x29644fe451b8636 0x34d44374d718ec6 0x15b42b9857911b6) (w 0x4ec09a80b89a6b 0xe3c2a740b9913a 0x35ce3af8d58826b 0x35d61ba83731a49)) (q (w 0x14142558d730e69 0x35ce081837306ea 0x20846b9896f10dd 0x2e444e813b1192) (w 0x1d8439b8d3e9ae7 0x9fc2f64d779ab2 0x11342dc87bb11b6 0xf042ae8441089e))) (q (q (w 0x34e41bb837106e6 0x34fc39a87190ebe 0x35cc4628d7710de 0x2e444e813b1192) (w 0x34fe2818c169a73 0x28944da866d1162 0xdd41b9865f11be 0x237c33188b09ae7)) (q (w 0x2b6432d86290676 0x35de4da85030b76 0xdcc6b988db144a 0xa2c1524d7986ea) (w 0x35f605f82a49af7 0x34e26bfcd350c45 0x4ec46480b91af2 0x1cc0fa40b9913a))))))))) (q (q (q (q (q (q (q (q (w 0x184432382ae8277 0x34e60728b430936 0x20826bcc48117d5 0x37c4de4d81925e) (w 0xf926c2c4811b07 0x18045034d8788b6 0x254e00989529b13 0x2f26c5c38f0935)) (q (w 0x42c06882990912 0x36362428494817b 0xdaa6a5c0131a95 0x317a6c7c1ef0486) (w 0x23544a94c5f8b46 0x23546a5495388be 0x36462428d609a97 0x364e28885131a95))) (q (q (w 0x192a6cac71f0dc9 0x102c20784930c12 0x352c24189d69b2f 0x28fc46d49d79b2e) (w 0x236c2e788b09b2f 0x1984335866f11be 0x366e30186209b33 0xafa524c2fb1491)) (q (w 0x367e1458d9d8676 0x2c544104da181fe 0x97422885d69b47 0x13ec69e84aa9b4b) (w 0x1cdc4d488c90a66 0xdcc2dd855d0ec2 0x34f644e837706ea 0x1d7c4d48da31191)))) (q (q (q (w 0x15d44378d590382 0xdcc69e88db0c4a 0x8bc2da4d3d913a 0x369e26e84cc9b47) (w 0x34f644e8d4d1a79 0x29342418be701f5 0x22741b883730786 0x34f4220806909ba)) (q (w 0x2f9e2438d5c81f7 0x232469289290785 0xdcc03480fb17ce 0x110444e837106ea) (w 0x366429840fb9a7a 0x13742418965110e 0x34c1b743c3913a 0x3ec1e187de97cf))) (q (q (w 0x18ec44e8d7f118a 0x19c6b383c481f7 0x116423088c50f76 0xdcc07d83c39a96) (w 0x34f4220889d06e2 0xdc41b983c281f7 0x180c6d343c38882 0xf0c07d80b90bfe)) (q (w 0x275a07dcd3d113a 0x227427483c307e6 0x237c3308d3d0172 0xd1c69940fb81f6) (w 0x3ec6c988c91042 0x15d446d40fb913a 0x275e29486208787 0x34ce33585750c39))))) (q (q (q (q (w 0x34be2958d2f1b2d 0x275c69986210cc2 0x3ec4378d3d113a 0x1d845268c9e93af) (w 0xdcc1dd8d4d8aba 0x23126b3c5bb06ee 0x34f42208d6712de 0x254a6bfc0fb10de)) (q (w 0x2e46bf88db1b4e 0x275c30185ff1a7a 0x19843358d2e92a7 0x254e69e889d12a6) (w 0x15d44628d6711b5 0x254c294862512de 0x34f422080fb10de 0x23142208d6681f7))) (q (q (w 0x3ec23488db08c6 0x351c46640fb9a7a 0x35b24a9c71901f6 0x1d7c4a988c50af2) (w 0x28944644953913a 0xdcc4a987351352 0x254e07d88cd06ea 0x18924ebc2590bad)) (q (w 0x35dc251495392a6 0x140c44e837506e6 0x34be4a980fb119a 0x327a69ec2f90545) (w 0x231422689191252 0x15bc6b6492986ea 0x1c4c3a889cd1802 0x232264fcc9f0e2a)))) (q (q (q (w 0x327c6a3cd2f1752 0x351a64fc89d0c76 0x227464f8d359a6a 0x34d44624c9f8c76) (w 0x227431d8c9f089a 0x132a64fc0fb119a 0x120425984cb89f6 0x327c46f89530c2a)) (q (w 0x34d669788c9113a 0x18d427084cb0999 0x120469a83af1a96 0x34bc46480b91af2) (w 0x22744a98c9f11be 0xdcc2dd8d4c8173 0x231422684cb86ee 0x2e605c80fb119a))) (q (q (w 0x2ea24a9c0e317cd 0x15cc3114be78af2 0x327e30a80b911b6 0xddc1ba8503185d) (w 0x227414580fb119a 0x2222617cc9f1192 0x180c3028d610112 0x3c431180e50256)) (q (w 0x1ccc6ba84ab0fbe 0x221c2818c170f42 0x23341ba8373185e 0x2e446d857301f6) (w 0x30be44e8c9f1192 0x236c64fc65f1311 0x30be61788df0172 0x236c6178cab1161)))))) (q (q (q (q (q (w 0x140c48c4c2f8172 0x1d8439b89a91192 0x18942ba886f1ab2 0x233444e83750cda) (w 0x231405c88db01f6 0x1a2c4644c2f985e 0x3ec46683731352 0x22740e08c2f1162)) (q (w 0x2e446d857510de 0x197c6c088de985f 0x35643af87a3185e 0x233444e857510de) (w 0x30be05c88db01f6 0x2ea2697c0df12f9 0x35cc4644d35985e 0x3ec466889d1a6a))) (q (q (w 0x1a2a05cc0b911b6 0x2e431240fb8382 0x6e40f740b9985e 0x30be1c783da913b) (w 0x25f269ac3b70965 0xe3c6894d4781ca 0xb4619882d09a9b 0x4aa6acc487096d)) (q (w 0x4444fc4d6781c6 0x18342a749f98c32 0x154c6a9854e9adb 0x36426b9c60d1aa7) (w 0x1d40964d7581a6 0x2e26bcc10d1aef 0x140c4944d7f933a 0x360605c8cc3119a)))) (q (q (q (w 0x2082668c10d19a1 0x23246c088df0992 0x274a264c4970902 0x2c3605c810d161a) (w 0x11441e28a4d0dbd 0x4b402a806f0f76 0x434462837106e6 0x4b21e2c4cf0172)) (q (w 0x1b7e30b8d1d0092 0xc0c1e247bb821a 0x1eec4648d8111be 0x221c4008b0d0926) (w 0x38c07280df06de 0x2e426480bf01a6 0x35fc2b3856d11b6 0x34e46a88886878b))) (q (q (w 0x10ac46f875110de 0x2fc449482dd0eb6 0x140c31088d106e6 0xb761e280b90c2e) (w 0x343a264c9ad0171 0x18a4198871f0512 0x132432f88df123a 0x289439887370f4a)) (q (w 0xddc1ba83730a06 0x187a264c0b90c2e 0x132446d48018cbe 0x19b45ac42dd85ba) (w 0x132608886190af6 0x120424b87bb12a5 0xb744648b0d8172 0x25345ca882085bb))))) (q (q (q (q (w 0x236c4588c010e9e 0xf14310866b0cde 0x233466188df0c2e 0x2c3446480b905ba) (w 0x30041e1886e85bb 0x254a1e1c8d11aa2 0x13a424943c580a6 0xb401b812a961b)) (q (w 0x11c0248cde96b3 0xfb428b4cdf8c32 0x34e64a981289a1f 0x11c1638331147d) (w 0x34e431d812d0172 0x15450082aa947f 0x1d5c38a83c70d22 0x15cc1e187e1118a))) (q (q (w 0xdcc0cc86170c46 0x236c31d80b906e2 0x188a1e1c53d147e 0x21bc500c6170aea) (w 0x28fc46d80b90786 0xe450081b48787 0xa540728b1f14e2 0xb7405c83c3110e)) (q (w 0xf0e29e8a3f11b6 0x185c437c66d0c41 0x221c4c589be9403 0xba405c82f905fa) (w 0x26fc50088b0937f 0x28fc46d80b90786 0x26fe2b386228787 0xf0c4688d398c2e)))) (q (q (q (w 0xf0e05c8a3f11b6 0x4cc21b84e11a95 0x120425b84b9092a 0xf0c46f80b90c32) (w 0xdcc6868a24947f 0x352e0dc837706ea 0x120425c83c5147d 0x330c4668d4b1192)) (q (w 0x2e41e188df0c2e 0x274c6c1893c878b 0x324446688b1078a 0x237c05c86171986) (w 0x254c67a43c38786 0x211c1e1810d113e 0x2bc216ec2dd0172 0x34415843c38c2e))) (q (q (w 0x22409643c58356 0xddc1b98bee927b 0x1ee03d83dc92a7 0x26fa51fc9430581) (w 0x148450849bf8c32 0x2fbe19d862913f6 0x352e0d582970559 0xee24c7c265131d)) (q (w 0xf6c1f284390092 0x102425e83e69aff 0xd041a289a69b03 0x365e01c81b29b27) (w 0x36662a8854f044e 0x369e14a80eb0561 0x36a60bc81650f59 0x194a6d5c1771419))))))) (q (q (q (q (q (q (w 0x1e126d6c3210cce 0x1fb40068013002e 0x116423180129b5f 0x24440068c7a9b63) (w 0x843428d8098f7 0xa8c32182a50c82 0x211642282a49b03 0x36ce30180d3092d)) (q (w 0x27ca4e0c6631381 0x190a4f9c6290606 0x139c4bf4db58602 0x4145fb81a092ff) (w 0x1b3436486810d66 0x27f43718bd69b6f 0x277a6dcc86104b2 0x15026ddc33b0a06))) (q (q (w 0x2a0c40a4dbd8b22 0x9645eb86b9125a 0x2a0e0c1857310c2 0x9642b1875917ad) (w 0x60c2b388610746 0x61469e4dbf830e 0x58c3d74d3d8302 0x20f4084872900f2)) (q (w 0x1140c281831476 0x2194094812f102a 0x3706337866310a6 0x370e40a81651081) (w 0x20d2360c6c10795 0x97412c87af0106 0x371605f81288f5f 0x212a6e3c6f906b9)))) (q (q (q (w 0xf0c42788151706 0x24e25c1c1830222 0x27f419d8a590f4e 0x6140c18b83107a) (w 0x21840c18b029707 0x18a45c188570cd6 0x20525c1c66b10c2 0x5944294dc982ca)) (q (w 0x2e0e40a8b831b97 0x2e0c43286611b95 0x37244294b83902a 0x2e0c3d788610cd6) (w 0x37140978dc11082 0x25ac25447af817e 0x32425c1c3a316e6 0x3845af4dc58c2e))) (q (q (w 0x198c6e188529b93 0x370e30b86210cc2 0x157a6e5c15d1029 0x2bbc4294dcd8eb2) (w 0x372c420881502be 0x373e4d4884e9b97 0x61c0c183a30ac5 0x1e8c5ca88149ba3)) (q (w 0x60c2dd855f0ebe 0x29745d14dd3830e 0x213c3af81110f46 0x21842dd8dd30abe) (w 0x2bbc31088410cd6 0x1f4c30b81870306 0x370c43286291b96 0x2b64284881494bb))))) (q (q (q (q (w 0x16ec2af875f0f46 0x2d0a6e9c1870306 0x1c7c2a184790702 0x61c0c081850ea2) (w 0x213c26489a89bab 0x212c6ea875b1ba2 0x15d42b3857310ae 0x372c3e98dd310c2)) (q (w 0x214c6e188650c52 0x132630b862314ba 0x16445fe89ed0c7d 0x44425c4a5d90ae) (w 0x372e2dd855e9b87 0x374e58f854b1685 0x308e0c081831845 0x129257dc0ed15f5))) (q (q (w 0x150c42b497b92f6 0x376612c8bd69baf 0x21826edc4e91a8d 0x37442dd884b0ae6) (w 0x37760c381830abe 0x19840bf857515fd 0xc6c4fe884082ff 0x1d8c52c817f16ce)) (q (w 0x60c33086251bba 0x376c427885b030a 0x192a0bfc4c9107a 0x18441584aff89d2) (w 0x2056081881496cf 0x13b627685b30c99 0x376e16080ff109d 0x21026efc6610c49)))) (q (q (q (w 0x198442d851b1506 0x20f40bf87d31bbe 0x3fc160451b8992 0x24b44d48dda90b7) (w 0x212c03481dd0d72 0x6040c281830a36 0x5fc3e984c9107a 0xe04566417f8cc2)) (q (w 0x2dcc3ad87510a86 0x26a44258857109e 0x5fc41a85790ade 0x6040c186611bbe) (w 0x140c5c1417f830e 0x15bc312451b8306 0x3fc28d88571507 0x5fc42984c9107a))) (q (q (w 0x25bc4254acd9b9e 0x15434f4acd959a 0x3c43b08a4d0792 0x146c5b983a3089a) (w 0x15d4425885710c2 0x214c0c185790ade 0x1f4c4d4884f02fe 0xdb20bfc625159a)) (q (w 0x212a28dc24b0636 0x21842b9869f9ba2 0x2f5c28d884104b2 0x20d437486bf0ebe) (w 0xb020bfc62502fe 0x60c0bf851b902a 0x373c264883d030a 0x20562408d6082ff)))))) (q (q (q (q (q (w 0x2182566cdd91069 0x1d7c2af85bb0cbe 0x6140c189fd0dd2 0x20f43318841030e) (w 0x21020bfc17f0992 0x60c331865f1b72 0x2e042af4db9830a 0x373e37386569703)) (q (w 0x18a44fe8dd98676 0x132441e81850306 0x1f4a6edc17f10ca 0x20d442b8bd91baa) (w 0x188c33985750ace 0x18a430a849d0c42 0xd4c28e817f10ca 0x132441e89fd0dca))) (q (q (w 0x21826eac183030a 0x26a46f0c66b0b76 0x37566ed8dd510a6 0x1a42dd8dcd183d) (w 0x61c0c1856f106a 0x25f407587f4983f 0x5fc43284cf09ae 0x378e27d8ad89bb7)) (q (w 0x1d7c39487a3076a 0x374c2af8cf50532 0x1f4c2dd80e51686 0x12046ed8a5d183e) (w 0x219431481870306 0x19b4430862302fe 0x375442086150c42 0x15b46ed8a5c983f)))) (q (q (q (w 0x19b44308c1f1096 0x219431486210c46 0x3754420861502fe 0x307c5728852983f) (w 0x189260fcdd51082 0x15026e9c9cd1bba 0x6042c88dd30e9e 0x296428d4dd3830e)) (q (w 0x212c6e887631bab 0x2bdc0c281830ada 0x132441e8c1f109e 0x376c6e988569bb7) (w 0x307c427817f10ca 0x35045eb4dd38cde 0x1d8c52c86c31a46 0x15d46e888351a47))) (q (q (w 0x21845d5884b15ee 0x132441e866f1ba6 0x27f26a0cc1f109e 0x132441e81850306) (w 0x18926e9cd411082 0x18a419d86571bc2 0x29643af87a71bba 0x35044208dd30dd2)) (q (w 0x5fc43284c9107a 0x37726a0cc1f109e 0x16442a0874f139a 0x15cc2b6886110ae) (w 0x5fc43281870302 0x37426e9cc1f109e 0x146a6edc6e90ebe 0x132441e81850306))))) (q (q (q (q (w 0x213c6ed8c1f109e 0x374e6e9884b183e 0x3786314850315b1 0x216e0c2818310b5) (w 0x37963118605163d 0x379e0c381831b95 0x19526f4c7a10eba 0x37826f5c6290a06)) (q (w 0x213c6a088531bd2 0x37860bf8865183e 0x60c31485031469 0x213c264883d030a) (w 0x21946a08853183e 0x32a4430417f82fe 0x2102264cdd31bc2 0x1fd20bfc4c902fe))) (q (q (w 0x39455544c982d6 0x2de62428b78946b 0x1fd260fc30b1a95 0x2fc06f82a90606) (w 0x5fc41c8181030a 0x15042cd83869a83 0x61c0c080010a86 0xa9c065869b0e0e)) (q (w 0xc00081850606 0x1d440bf88390302 0x215c15189c3023a 0x6040c2884b1ac2) (w 0x270c6a0817f1072 0x3c46ed82c08003 0xe0c281830252 0xc41e8dc11359)))) (q (q (q (w 0x35040008d3d1082 0x20e438f84791386 0x60c2818702fe 0x140c56c844d1455) (w 0x13ac336885310c2 0x1fd424a8621099e 0x60415380bf018a 0x20e438f84791386)) (q (w 0x185c0c2818702fe 0x2ff42c888608007 0x15bc2ba869b90ae 0x5fc69e88388e0f) (w 0x15cc2b6869a9a97 0x185c001884b0c46 0x270c6a588410ea2 0x1a6e08f84a88007))) (q (q (w 0xe00080030fa5 0x125c6b083811bad 0x1d7c34f81870302 0x60c07f82c10dd2) (w 0x20f415380bf030a 0x11e400087d30006 0x61c0c081850e3e 0x1d444e1817f1072)) (q (w 0xe4e18d4a8003 0x153a000c6290001 0x1d6c6f3469f881e 0x28cc4204dd38002) (w 0x189430b866d107a 0x374c4308ddd0c46 0x1b940bf88390306 0x2722000c0010eb6)))))))) (q (q (q (q (q (q (q (w 0x8c42d949c985d2 0x36fc42542318836 0x46ef88648837 0x193c27a87f49b7f) (w 0x375e611884a9ba7 0x443286630c49 0xba417b8dd29bb7 0x27f437289c30546)) (q (w 0x60c2ff8617107a 0x5fc41c8181030a 0x376c420800110ca 0x182424c4dd38c3a) (w 0x1fd427a8d631bc3 0x37b64ce883c9bd3 0x296469b87a71b75 0x2ad242dc85b01fe))) (q (q (w 0x216c6f64def817e 0x36fc4298ddb1082 0x27f44bc86e490b7 0x20e40c081850306) (w 0x1f4c3d78ded02fe 0x376c4208dd310b6 0x36fe348876290b7 0x6040c28ddd054e)) (q (w 0x374e42d817f1072 0x374a4bcc9790d75 0x374e30b86210f5e 0x106e42d856d0835) (w 0x376e6e981770fa5 0x234c53580bf12f1 0x6040c2818310c2 0x234e0bf883910ae)))) (q (q (q (w 0x212c611875916e5 0x214c33088d30ae6 0x60c20d88571bb6 0x1f4c42d800110ca) (w 0xe046f448d39ba6 0x2fc06282e90b1e 0xa9c1518bfd0a86 0x1d8c3ad86910ea2)) (q (w 0x15bc425885716e6 0x6040c281830af2 0x21940bf8839030e 0x21024bcc85b0002) (w 0x25e441a88d31922 0x1f4c30b800110ca 0x35ac31048d39ba6 0x150c05f87af0702))) (q (q (w 0x1d6c3488751054e 0x215c3e98b730ec6 0x15e42b789791096 0x61c0c081850306) (w 0x1ebe42d817f1072 0x20f40c281831ba9 0x36e46cd497991a6 0x234c41e87af106a)) (q (w 0x146a5fec00110ca 0x2fc15386d7125a 0x150c1c08bfd092e 0x6140c189790eae) (w 0x234c41e81870302 0x374228dc17f1072 0x106c42588411a46 0x36e428d88570ada))))) (q (q (q (q (w 0x234c41e87af106a 0x6000886510b6 0x1c7a20dc4310a69 0x311c6eb451b8c5e) (w 0x37c06b87d30e52 0x28dc267897d1a56 0x282c41e87990fea 0x18a45f786910d76)) (q (w 0x214c17c8d3d0006 0x60c32f866b10ca 0x213c2408181030a 0x1ca60bf88390002) (w 0x7742a183bf0ac5 0x1b744e686bf0eaa 0x61c0c081830dae 0x2fc4de87f48f5f))) (q (q (w 0xa8c153886505ee 0x215c42587af1a7a 0x1ca45d285670ae6 0x5fc41c8181030a) (w 0x1ca6000884f0902 0x20d43d7c5751751 0x1ca6000884f0e52 0x303a41ec39d07c1)) (q (w 0x31c4420485b8702 0x1ca6000884f0e52 0x113403486c11845 0x15b43148a5c8d83) (w 0x219442986c11096 0xe0426784f509d6 0x31424b84950fea 0x21840bf8839017e)))) (q (q (q (w 0x442784810e52 0x6040c28ba9054e 0x5fc41c8001109e 0x1ca46f388608d83) (w 0x1b04425c6d7139a 0x45d4884e8d83 0x13d4264885291a7 0x21941c08493161a)) (q (w 0x1d6c3a887070a86 0x15bc42b85bb0abe 0x60c360883511a6 0x1ca443081870302) (w 0x1326000884f0902 0x1d44154885b0a85 0x157c3b1875b0d22 0x215c42085bb05ee))) (q (q (w 0x60c4d4856f0cc6 0x20e40c38181030a 0x1fd4394886102fe 0x442784811b06) (w 0x372a0bfc4c90fa6 0x9645eb86b9139a 0x5fc41a8c911082 0x218430a81870306)) (q (w 0x5fe000884f0e52 0x6060bf8d4b10c9 0x1b743aa87071599 0x218400186bb0302) (w 0xe0bf88650e52 0x26a44258d411b81 0x5fc43280031082 0x13243e98001109e)))))) (q (q (q (q (q (w 0x442786150c46 0xe03e812e8003 0x179c2f784330b95 0x606239853282ff) (w 0x13da0c1c4811711 0x105c1cd41858642 0x105e174836c830f 0x1f7a264cadb15b1)) (q (w 0x12044e542dd85ba 0x616333818489ef 0x1e42360c6191a39 0x545bc470789c2) (w 0x1e460078ce88e53 0x314a3e9c0e51759 0xdc67a47df8802 0x20d61328d8e8feb))) (q (q (w 0x1462214c50d0851 0xf1228ac51507e6 0x121462e43c58532 0x10a622184288a33) (w 0x26e241cc5390651 0x210627a80eb128a 0xb54053803f1425 0x76c15382a3046e)) (q (w 0x1b0c3488a270582 0x40e0828b14b2 0x76c10a82a2846f 0xa2c3618691046e) (w 0x19f40ed42378382 0x2f4c0e080cd047a 0xfc05386808cfb 0xa9c2a182c10046)))) (q (q (q (w 0x1ae44e18751125a 0xadc05c828b0d76 0x40e081990a72 0x8dc00d82a6807f) (w 0xadc05c828b0d22 0xefc2038386846f 0x1d5c2a18541003e 0x1c2401f81dd046e)) (q (w 0x14e40e085630d9a 0x16040cc828b0cfa 0x1c9201fc00117a6 0xe1a23fc63308fe) (w 0x101c319c7230e0a 0x19f423f872a8cfb 0xefc2038217007e 0x8dc3ab85430a82))) (q (q (w 0x160462a82b70172 0x77401e81db17a6 0x429c81c10ac6 0x70c02b81dc807b) (w 0x8de2ba880080af 0x22da1dfc4150ca5 0x11041e4447f9352 0x1d8427d8a4d0a5a)) (q (w 0x70407f8b730d1a 0x226a33ec0690746 0x13a433e8725935a 0x1cae52588b88cfb) (w 0x159c23f88bb0cfa 0x21b42b988b50cbe 0x2c7a23fc7dd0aea 0x180c3028b431a2a))))) (q (q (q (q (w 0x11fc33ec0e50c42 0x28fa23fc65f0aea 0x1892425c92d124e 0x129a23fc65f08fe) (w 0xe8c427c47d01ea 0x215e2ba8ba690a7 0x7ba42dcc3b054d 0xb5c15e48618ade)) (q (w 0x29942af42d785aa 0xe42a5839a90cb 0x2224039837c91a7 0x22260c486110056) (w 0x14e44bcc3a30ab9 0x272e4848c329373 0x129a505c0f50949 0x31a41604a138746))) (q (q (w 0xa4c1604a5d96e6 0x38466c4a658202 0x42c068812881c3 0x39467b8b1e959b) (w 0x2eb60788b8296f3 0x12625ebc0e50005 0xfac1fb837909f2 0x1424281882697fb)) (q (w 0x3944448bfc981f 0xd1c4ef48898312 0x7b2611c1030a1e 0x2aac1cd4c33839a) (w 0x184409984971877 0x314e0728d5f055e 0x4ba62accf11a3d 0x222262ec0e503d6)))) (q (q (q (w 0xc6c5eb81f50276 0x4ba09dc1ab0632 0x22428c41e783ce 0x79c0d581f50276) (w 0x794097413b81ca 0x314c0728c5d0276 0x30cc107413b97ae 0x2ff41fc8073131e)) (q (w 0x63430882990272 0xc2c18c813b0562 0x39462983170636 0x5bc3f9413b97ae) (w 0x58c3d541e58f5a 0x1efa0f2c1e502b2 0x113422988eb04ea 0x114c22788ec9113))) (q (q (w 0xa2c17c8bee97af 0x3400b878a97df 0x14c25fec7c90026 0x31f41ae441b8836) (w 0x314e19d828b1867 0x236606c88d90a31 0x15042038595134d 0xb0a203c0010a86)) (q (w 0x1ea62ec3470206 0x142c32a407b8722 0x14344d34c7d8c5e 0x3266cc0010a16) (w 0x2002674c46b08c2 0x45844cf18c2a 0x2bd60008af49613 0x2f1a424c0011091))))))) (q (q (q (q (q (q (w 0x433a4bc78002 0x19e600086788ceb 0x19ea342c0010d09 0x4340467b8002) (w 0x1b3600086cc8d03 0x1b22367c0010d9d 0x433f46c98002 0x1b1600086c48cff)) (q (w 0x309a0fdc00103f5 0x44d34c278002 0x98e0008262934f 0x12609c0011825) (w 0x407940058002 0x32760008c9c81e7 0x364a4dbc001136d 0x44224cf58002))) (q (q (w 0x33de0008d80908b 0x2672000c0011b6d 0x36144084d158ade 0x269c1c1853e9a3b) (w 0x34f632f88569a47 0x10dc6a0c4c10a2d 0xe9c2b14d4b8972 0x23cc0cc8874874f)) (q (w 0x15e404481f69abf 0x363e2e585e89b03 0x364e29c85bb1701 0x1ad234ac6750d29) (w 0x4b20d0c1a10d02 0x1adc0e446b58106 0x11342eb41c98d92 0x36de281865a8d6f)))) (q (q (q (w 0x5c00680130f0d 0x1a141f34db99202 0x372e18e836c9b83 0xb046e8c5f90abd) (w 0x375652c8dd3939a 0x171c1a28dcf144d 0x104c1df4dcf838a 0x104e0cc82a6877f)) (q (w 0x184430181110595 0x1b1c39e84da9baf 0xa9401081a089b7 0x10842e941a18546) (w 0x1a7633c869c8d8f 0x1cf60fe82070655 0x126a6edc61719b9 0xafa6eec39101c6))) (q (q (w 0x19326f3c28b01fe 0x7826f4c5870b1a 0x34b45dd4ded8332 0x2eee0728cf3055e) (w 0x37c609680ab025d 0xd42371c6e303bd 0x37ce1068209056e 0x37d6084810d0ded)) (q (w 0x37cc6fbc9ad1155 0x7045134df386c2 0x4040828dc09bf3 0x37f631489389bf7) (w 0x4d26ffc509105d 0x277209ac58b0b0e 0x26a462049dd8b76 0x23ac2b685509c03))))) (q (q (q (q (w 0x161c0ed8ac70322 0x159c3124e038b16 0x22aa703c66d1c0b 0x38260dc81c10592) (w 0x123c6fa829f0c25 0x37c409680e501c6 0x380c30d87ed025e 0x64402a85510aaa)) (q (w 0x8342c681db03be 0xa7e43e858b0b0e 0x1fb409780e31be9 0x15443e88eb00d2) (w 0x70445582c7071e 0x37d2701c1b910fa 0x1a43f6812f006a 0x153c2aa856d11d6))) (q (q (w 0x162c2c380551c06 0x21f40e088ab058e 0x37fc4ec4df58372 0x24546dc88890b76) (w 0x217c12586630cde 0xfe41fa83ef041a 0x6442aa838f1222 0x92c14f8df503c2)) (q (w 0x381c6f9858b0b0e 0x2bc26fac87d1212 0x31044448dff8c2a 0x36e42dd85d71bd6) (w 0x1ddc331866f122a 0x37d435c86c3129a 0xfbc106885f0496 0x381c48883f907ea)))) (q (q (q (w 0x120469a485f9212 0x1592444c615076a 0x15b409a4c5798ae 0x37d62cc89a69a6b) (w 0x37da701c56d0c49 0x380c47583a31612 0x15f412589a911ee 0x244442f887d11aa)) (q (w 0x25e2705c9091c0e 0x161c57f4e0d8bf2 0x28a43ba4aff8b1a 0x23aa707c6b7089a) (w 0x36e42818e0f1a6a 0x133c1fc83f507de 0x161c32585bb15fe 0x382c48a8e010b1a))) (q (q (w 0xfe41fa83ef0496 0x242442f8e071222 0x34d60e882c890bf 0x3822700c39d17e1) (w 0xfa704c619052a 0x37e41518341043a 0x273449689c30516 0x1aec3a885410d72)) (q (w 0x37a2705c5390332 0x31c44884e118cc6 0xba470889150b22 0xb2468282ca9c23) (w 0x384415182891a0b 0x1d442a08e0b1156 0x37cc10486bb1386 0xfe462086150a72)))))) (q (q (q (q (q (w 0x21f40cc83ef07ea 0x14245574e1190be 0x19bc48a8db90b22 0xa044d489110cc6) (w 0x36bc41780630f92 0x70445582c70222 0x38440f081db0372 0x217c6f9824b0332)) (q (w 0xfd41fc8c4110fa 0x38244554e1187de 0x2c0c48a4e098382 0x384e33686631222) (w 0xfe46208e091352 0x2252704c3ef07ea 0x37cc1258e091c22 0x34d2704c85f10fa))) (q (q (w 0x34d630b8b7f052a 0x384c33ec67d0c49 0x37cc69a88ab0382 0x92c42f887d0412) (w 0x24545768de89c23 0x1a46244aed8412 0x38446d78b170746 0xfe41fa83ef0c4a)) (q (w 0x384c5768b031c12 0x37cc69a88ab0382 0x217c125887d0412 0x2de64ab8b7895db) (w 0x36e42c88503155d 0xfbc336866f1222 0x245469ac3f907ea 0x92c30b8c910c42)))) (q (q (q (w 0x76a6f9c85f1c12 0x22ac0e08e099c16 0x2bb444a81991be6 0x217e43e885f0496) (w 0x383a576c4e91201 0x25bc6dc88eb0a06 0xfe41fa83ef09d2 0x16342c3864b099e)) (q (w 0x16ec12589a911ee 0x2454331827d1222 0xb543674df390be 0x2c941d083e70432) (w 0x273425e8c970a82 0x32dc11d87511262 0x27742c8876d0ed6 0x27642eb85391606))) (q (q (w 0x23ac2b784511396 0xfd41f7896f0c4a 0x16ec46a857d07f2 0x12f44d34e0f8c52) (w 0x18fc2a0821905aa 0x325c59283a10476 0x15f429c8b030b22 0xf02708c62911aa)) (q (w 0xe0447b8e138746 0x161c2b7854f1752 0x38444e54e158b16 0x253438b86571c2a) (w 0x1dbc3a88931139a 0x27642eb876d0ed6 0xfe41fa83ef08a2 0x383a708c6290b76))))) (q (q (q (q (w 0xfd413d8bfd0496 0x24446f983ef07f2 0x3102707c85f04fa 0x15e44ec85031752) (w 0x38446dc88eb08a6 0xfe41fa83ef0cde 0x37cc70789110b76 0x217c13d827d17fa)) (q (w 0xfe41fa83ef0496 0x2ff607f884a90bf 0x20ba6f9c0ff0951 0x358c4074e0f8a1e) (w 0xb41cd4e11922a 0x203c06f849b025e 0x18a449a84cf09ae 0xfbc1fc89cb0b22))) (q (q (w 0x365c2a7493587ea 0x161c1018e178aa2 0x11f438f4e198b16 0x387608084a49c37) (w 0x4b270fc33f105d 0x5944174e218222 0xdc056837a9c47 0x140c69b84a8806f)) (q (w 0x36c067837a815b 0xa5458f4127824e 0x389e71188be9c4b 0x82448489810aa1) (w 0x26062c58587041a 0x163417c82f71c21 0x2c32708c2e90b0e 0x12046954e298902)))) (q (q (q (w 0x12da716c4e91c57 0x128416149d393a6 0x86410e85409c5f 0x38562268e14843b) (w 0x249c4a689211231 0x25de4bb835c9c63 0x198448889dd1229 0x314c07b882e9c67)) (q (w 0x22ac12588951c22 0x38ca71ac85f117e 0x18940bb89010cd6 0x22ac19d8e351302) (w 0x217c45f824b133a 0x379407281e69c67 0x305c2868cf683cf 0xa2c46a857d0c52))) (q (q (w 0x24042dd8db69c6b 0x245432f86611222 0x25344e189311c6a 0x1be437d8101020a) (w 0x2254708835d18a6 0x23dc455833b03ce 0x22fc1258ba9133a 0xcba0f3c62510be)) (q (w 0xcbe15682b101ba 0x79e71981e70fd9 0x38226dbc99d1155 0xf8a704c1c10332) (w 0x1fb44758e11810a 0x1a2c0bb839d0746 0x178c30a890111ee 0x22fc31286230cd6)))))))))) (q (q (q (q (w 0x80c142828310be 0x21f442f81c10412 0xa341478bc68d17 0x79c3458db69c67) (w 0x1a2e1d18cfc83cf 0x203a036c69500d9 0x1acc36440dd81ba 0x1ace0ae882e8d2b)) (q (w 0x4b260dcc1b0579 0x1d8c3f68a5915ae 0x31245b9805500d2 0x26b445581c10676) (w 0x178443e88bf0496 0x2c5c1d185671212 0x217c10182850b9a 0x26a256bc1e70412))) (q (q (w 0x82410182850bc2 0x2b5c47b885f03ce 0xa164d488f68413 0x245465d8e231201) (w 0x15bc484824b13ba 0x15d4488885f117e 0x387c30a81e70412 0x2bfa42fc85f117e)) (q (w 0x24042c889150cc2 0x27343b586b70baa 0x15e4475824b12f2 0x16ec2b789090a72) (w 0x79c10485751222 0x79c42f88f683cf 0x82630282ac83cf 0x38ba42fc3311959)))) (q (q (w 0x14c0274ad794b2 0x249c4e6868a809f 0x32b602983b68d17 0x23da67ec5bf134d) (w 0x161c2a84e239752 0x1d645b2458b8b16 0x273c01f4a319462 0xc0417881991a3e)) (w 0x2424717c5911166 0x386643e88951c32 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835092882556359134184931999748),(1,92919001415813),(2,19949194611137382822494212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,62871669684270893469147278),(24,8117414159882394960005),(27,7342691439533838475398),(30,7261835529137961282731621747032068),(31,108202587359051218980012073),(32,1459210814321369092),(39,1108003719927357575),(43,1333088032106160135),(46,10920927381589449711621),(54,178283313818643190094904737796),(61,936859236700397701),(73,108313439240333),(86,3579060201954503745558),(92,1491011),(93,1396146124611641369),(94,968373436022988947),(102,196819359768623),(110,1058445428503257116),(112,99516071157893),(121,14647012062339038109700),(124,1540278906215718937),(125,3579060201954503745577),(147,60150036978056947540492422),(153,14094540948),(154,129208187396297),(156,9298167939327006572692),(157,1008912431551160473),(164,123708817047700),(191,9445818463007429492910),(192,1153054010859307153),(193,139103322169492),(194,1139543210634780829),(195,1026930679424852100),(208,51177306242105847302383458256748167174),(209,10773348927599370608644),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(228,262460819745340580137078677510),(232,95668787273862),(233,100067236438150),(242,10470162529),(243,1925297),(253,1806001728584532012),(260,135802303979684),(270,1603336999258267693),(280,131957302001805),(282,869298644079050780),(283,139104731668649),(305,277330607695589446404865884176),(314,8633945523490613641361),(315,8892384591956164354210),(322,17181794390),(335,89469993336408263425916966),(354,4612194973017727877151),(355,104465886920854),(359,968378385771700374),(360,9076622340864584368191),(363,1396149423549374502),(364,126035017979635242799349786),(366,548888),(367,1130528863346401448),(368,1108003719927685270),(369,138555311210687),(370,1080994217999245484),(371,4612122897831369687071),(387,117268165960611931365933084),(393,9335106447525834768546),(394,9335106447525364908189),(398,8633945525139679756445),(401,8633927506343123763357),(402,1153060604975915181),(404,13134536697924198768681),(407,623979815102177205570130706585),(439,80273342496835),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(451,1459208065542299652),(452,1459221259950268420),(461,1026932878649892996),(464,1612350795582922825),(467,1612342547567656967),(470,12027664488512367419431),(474,14899929223),(475,113263121064070),(476,117661570228358),(479,1153060606586691772),(481,15369576631),(482,1031423831812808851),(499,15053020595190753755202),(501,923326993851793540),(504,932334193106534532),(507,986377388634980484),(509,119860593524899),(515,484580867991042345405566264820243863289892),(520,594278926303840326245927731336),(521,11363649242107862130708),(523,140750441807933),(525,140752589652175),(529,196819158704207),(532,1860048774350102601),(533,16510427305),(534,188573626941510),(575,1139543209762267200),(598,7933050320630171631750),(602,122060220711062),(605,1013428127551529110),(607,126035018123768025208995866),(609,9076816019291618558130),(612,197370525392990),(613,109958746734659),(621,262472305979671133941301526556),(630,5192923331761425220963724221186220),(635,14899929238),(650,15034212566),(652,125357748822163),(653,1878054926790836274),(669,132506722246871),(676,1153060608197230773),(699,8892235973167320187016),(709,129208187396260),(719,13429734148748914294828),(720,307042983687519092713074475052),(727,9335097462319832735940),(729,1080994217999302828),(730,1135039063399170220),(731,1135037413527748780),(741,16040706222),(743,4612194962023282827317),(749,77380144853461012930085052),(766,140750441807935),(775,124806717800596),(793,262470492037476336092465086468),(796,138555311210682),(826,1751936540138848260),(827,4612122897830362996761),(828,1769950938648330244),(829,1787965337157812228),(830,140749636436121),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,636377351153428858003856367752),(836,15385147558008749203476),(837,1860038328989589542),(838,3468379739160842674198),(839,14094467165),(840,3547445),(841,1153027620096827559),(842,1319612968828518444),(843,3350793),(845,12617996332615759765525),(846,163424406791147737239764647940),(847,8560320698774741164228),(851,3514649),(852,3547417),(853,3219739),(857,15771115545),(858,92919001432209),(859,13577312605487772540976),(862,3449129),(863,3481897),(864,118210789040263),(865,3547433),(866,1769972931565568044),(867,13577312605488510918735),(868,1783483730447679532),(869,14499618272979467206722),(870,1819512527466643500),(871,1842030525603495980),(872,12433582936723997425730),(874,3350833),(876,125908846542981),(877,3121461),(879,968374535467483271),(880,14056905428455328612372),(881,1400645875143065608),(883,3137847),(886,33249076024613202901123094),(887,14942340130748496445506),(888,138546787393561),(891,129202415255684),(895,3547457),(896,1107986125593821247),(898,3252549),(899,1153060609002791112),(900,3318085),(903,3252551),(904,3318087),(907,3449161),(908,3481929),(909,1932088225506574344),(911,1878068121400131634),(912,1896082519909613618),(913,14610298737421724516418),(914,140750373781558),(915,1927607717301207090),(916,110513066672275),(917,123158187737113),(919,1544788004811014224),(921,3449175),(923,3514711),(925,80273342496875),(926,864795044384989340),(927,756685010740740136),(930,2892105),(932,3514721),(933,1026900988382969956),(936,3416421),(937,3449189),(938,3481957),(940,2941225),(942,3449191),(943,3481959),(947,2271899778577775274351287710793772),(948,900800198816596040),(952,3481969),(953,10268885125),(956,1860053722890649650),(957,864771401797632064),(958,1134987379439861884),(959,1080944183911415920),(960,963850593599782998),(961,819735405523927094),(962,684627416702812184),(963,1008886589873487968),(964,810728206269186100),(965,657604719426961424),(967,89464237222577360865640473),(968,118210922987667),(971,7674534665130284777605),(973,3137845),(974,55313964661118766353457176),(983,16174997673),(984,7933045808234115694745),(989,118209782161543),(990,107605761626495690282967060),(1001,8117382633035467374724),(1007,4612235513113841639501),(1008,15385039458423552778281),(1018,13221699717),(1024,139104731668712),(1025,1134992872366907445),(1034,125908511432852),(1041,80273342496798),(1050,9445777906967457898660),(1052,1603336997244936233),(1054,1044945627622998087),(1056,140754468380829),(1058,51177427936563469212387987540404125700),(1060,51177427936563469212387987541813526534),(1061,15237433991081509568534),(1063,1540278906014343187),(1065,1540278906215669779),(1067,140753663090857),(1069,30528992813381748808515604),(1071,100616454529047),(1072,1031421083033845924),(1074,13209264933137824538662),(1079,16510755009),(1080,1085493419378811016),(1092,122060220776648),(1102,1044931881915940903),(1103,7268841412844082880644),(1113,4612194980714644938793),(1123,11437373174605322534943),(1125,1724912745834758166),(1127,77380587633869427754893516),(1129,1049450876786745509),(1131,99516809379987),(1132,109963310866579),(1134,756688860038086696),(1136,111225787599526599590420497),(1164,1540282755446358089),(1165,846776247090651269),(1166,210015110283326),(1167,1720443783440949279),(1168,210013029818430),(1169,34156213174253781957345348),(1170,869294245831483545),(1171,3383639),(1172,7379206589574336405571),(1173,3468379739161714933768),(1174,3383607),(1175,1720443783642275871),(1176,3416445),(1177,1589839396126556220),(1178,4766930817967992930463054249574480),(1179,3456759802112509794809503356636015011421011972),(1180,210014909112382),(1181,900818887359651892),(1182,110512261243030),(1183,1396183508611162134),(1184,1544786353395785750),(1185,1540282755446104086),(1186,16846127252),(1187,1153060608667254932),(1188,1396149973036736534),(1189,11437373172956055117855),(1190,3383679),(1191,3137917),(1192,4612100397426023039007),(1193,24025899075),(1194,115462211010693),(1195,115462211281029),(1196,3121521),(1197,37783433377478385121067088),(1198,11363464594523139842073),(1199,141304223498304),(1200,141295566454848),(1201,196819964174406),(1202,120960373399705),(1203,3121473),(1204,1153060609605869629),(1205,2941271),(1206,2548021),(1207,17181515945),(1208,1049444273005002792),(1209,1049422282772512792),(1210,8707894651363880632489),(1211,1391648023146627120),(1212,1612349146315546697),(1213,14094852763866106617878),(1214,14765711508),(1215,123709152665801),(1216,1058473467928977508),(1217,1720442134173589559),(1218,3137857),(1219,37783433377478384651042854),(1220,17181843657),(1221,84122639171612),(1222,135802303979668),(1223,8633945523490613698722),(1224,112713432014996),(1225,1153054008711545001),(1226,5192920853161189796119410466226348),(1227,1153054010859290825),(1228,1724940787072729168),(1229,3023207),(1230,1900727),(1231,13490380969),(1232,9445872508951536042172),(1233,1134991228737126452),(1234,1080948033208582196),(1235,262470492037476332793191841836),(1236,2097367),(1237,140750910832712),(1238,2097335),(1239,103366241001619),(1240,12617949331),(1241,896315842521899142),(1242,3137879),(1243,465523892125557326400555437718122614956036),(1244,1612349146516873289),(1245,633901773306272447823716139170),(1246,139102315061396),(1247,132506520838327),(1248,1139516820744847508),(1249,3416373),(1250,1139511323186667668),(1251,127554691555464),(1252,1153060607592603709),(1253,1026940575633997924),(1254,3383655),(1255,2941285),(1256,210013231210558),(1257,9076798001592157913238),(1258,196269402800166),(1259,13577312605486631624745),(1260,4612194985664729186352),(1261,4169459608299785142320),(1262,563012082606784560),(1263,14094852755069543628822),(1264,968358042658701342),(1265,689133764974657566),(1266,968374537145335958),(1267,103366241173637),(1268,1153060605781213341),(1269,1715904446934171668),(1270,3121509),(1271,1391681012522254396),(1272,37783433282875301464145940),(1273,1711436584387518493),(1274,110511187476625),(1275,117654254436417),(1276,122060220588185),(1277,37782326356633689086378022),(1278,1396151622304153638),(1279,2531625),(1280,16174817463),(1281,92919269892229),(1282,131953475838004),(1283,1044961022799585444),(1284,37783433282875301464260644),(1285,12617996332616565071891),(1286,83569393803288),(1287,1724930340168548422),(1288,4501428926438655279142),(1289,1540278906820042774),(1290,623994323983129723818510745796),(1291,37783433377471237355864141),(1292,1661854653530554376),(1293,1878069772278267964),(1294,1387141674270367780),(1295,11990861078954968186946),(1296,1603349094557589540),(1297,100617461989524),(1298,1540284404713799750),(1299,1396149973036736550),(1300,1932097572764876880),(1301,1724931989905834064),(1302,4612122918174146879519),(1303,1544764912113598486),(1304,4058738588918745473062),(1305,1396151622304178214),(1306,110513066680473),(1307,208915598639164),(1308,4501428922590028939295),(1309,4612122897831168360479),(1310,77380144839928223144099997),(1311,103374594981762691779313686),(1312,8855464076159572877366),(1313,5192920853161189796119410466488524),(1314,1400671166997774358),(1315,28412966809694825110355993),(1316,14020088513050473668653),(1317,105559626350617),(1318,3514697),(1319,24181209932205710035435528),(1320,8855464086055177527368),(1321,12101392913613734617113),(1322,14020088513049064480837),(1323,103366375415972),(1324,3547447),(1325,1950092727203282982),(1326,30528587007531224846876694),(1327,99136086609449551411879961),(1328,1031427681043259565),(1329,12101573072442572193860),(1330,1396163716931960851),(1331,8633945525140149616802),(1332,2924873),(1333,89464680070542517336350758),(1334,3726548577903312142344),(1335,103366375415941),(1336,99517749108884),(1337,1860038327513047062),(1338,900799097895395409),(1339,109957672927257),(1340,1906761925468508367274303178326035),(1341,105563586043929),(1342,210013029646387),(1343,26297162157928486757777430),(1344,140752589668509),(1345,17181745321),(1346,819702964561322007),(1347,1396146124611698710),(1348,14093623317),(1349,7379508339545664528436),(1350,100059920719926),(1351,1044961022799282309),(1352,131948912042039),(1353,4612100397425888780319),(1354,10920927384338228887560),(1355,7674638263315883761806),(1356,1711436584052031539),(1357,110511455936645),(1358,963862685744357416),(1359,98962556485657),(1360,139098758217875),(1361,1477255999693332550),(1362,14020088513050473963612),(1363,14020088513050473570349),(1364,1724926491542208543),(1365,110512261243028),(1366,7084252354570109820981),(1367,563012083076808752),(1368,4501514520122959978537),(1369,1400652473018236948),(1370,14765162565),(1371,366468034729754582889110405137),(1372,123151745294361),(1373,1008859098927800343),(1374,14430011540),(1375,3137893),(1376,1720442133703827487),(1377,11437373174605322559519),(1378,767595366621231942009599991839),(1379,10920801280799883444249),(1380,14094924821460144406590),(1381,117658684162199),(1382,118209647943827),(1383,196819964026950),(1384,1860047125082587158),(1385,77379886400861957086527633),(1386,1026924081684324520),(1387,130869725246509817381969958),(1388,210014909112414),(1389,3137895),(1390,16510623937),(1391,135256105353441),(1392,12886466733),(1393,117657945956485),(1394,15101255873),(1395,1607853794636169276),(1396,118210789040275),(1397,135254360244374),(1398,139103993307232),(1399,15101075639),(1400,16510656713),(1401,864738961506115607),(1402,4095582550115855319084),(1403,15571099841),(1404,1107994922022486151),(1405,99517749076101),(1406,196818151981094),(1407,140754468823265),(1408,4169459615997574561840),(1409,563012082606669862),(1410,824258248953725061),(1411,810733703222796349),(1412,2535581006945081567480293695553577),(1413,1855545176266244144),(1414,139103322128580),(1415,563012082606768166),(1416,99517748945029),(1417,1720443782971187231),(1418,15643230826159879274527),(1419,129208253546568),(1420,1607847196761096240),(1421,77379886400858108460286109),(1422,196820836663366),(1423,99517749035161),(1424,968374536138596406),(1425,1153054010859249871),(1426,14020088513050473963580),(1427,210019539722334),(1428,138552827412575),(1429,115458654150789),(1430,115458989785221),(1431,16577142917),(1432,13154549853),(1433,103366241173657),(1434,1153027620231045287),(1435,9335137997463043367074),(1436,77379886400860857709117585),(1437,1153060608667295932),(1438,11208433799),(1439,9445872513900143747260),(1440,1080981571735781447),(1441,115461875736729),(1442,563012082137169968),(1443,4612194984565083340848),(1444,118210654806169),(1445,1013430327111630998),(1446,140750440882237),(1447,77380144839928223144255650),(1448,1153054008711487661),(1449,1080925489058996247),(1450,1080963973643952151),(1451,1612349145577234470),(1452,108312164221061),(1453,4612100397426224365599),(1454,9298023808193663434908),(1455,1031423832416747653),(1456,140752589668433),(1457,117659959222405),(1458,196819964174374),(1459,116010624778388),(1460,100616455241791),(1461,100615380787239),(1462,135804451463325),(1463,202317723697200),(1464,950367834143244420),(1465,1612344197774909478),(1466,4612077876679308206102),(1467,9076662876011016405140),(1468,68916520255867863820468377),(1469,9298239956233342033961),(1470,8855337954475728314409),(1471,104465887043719),(1472,495449841389256742),(1473,3726665689087957319702),(1474,118209782243481),(1475,12148039833),(1476,139103322128532),(1477,140752589652063),(1478,9335106449725394895010),(1479,98962422554676),(1480,77380587633865579531305157),(1481,210015110414398),(1482,1720443782971269151),(1483,936859236566106183),(1484,9297978754048064987190),(1485,9298059818841827450941),(1486,1135007169977704471),(1487,963869838073323654),(1488,1720443782971244575),(1489,104465887043734),(1490,17181769943),(1491,17181769911),(1492,1900759),(1493,16175079625),(1494,5571371625505534582822),(1495,633901773896658357116427010258),(1496,26296424243129542303277076),(1497,6752319063033396625460),(1498,1391671665264181284),(1499,1108003719926571031),(1500,1153060608666992797),(1501,12617949337),(1502,1153060609606516893),(1503,8620910554218655667772403894468649),(1504,633901773306308479369782558882),(1505,1080994217999302821),(1506,77380587620358628872519861),(1507,262463237744544753136515039236),(1508,106115489988671),(1509,1612350795784052777),(1510,123314603042287727034376258),(1511,626470203840285498541820240044),(1512,13577312605488041033805),(1513,1612349146516611113),(1514,202317723689008),(1515,1080973868241920017),(1516,8412530502476195242009),(1517,1396149973036482579),(1518,105557411749943),(1519,120960373399709),(1520,139102315258013),(1521,1612342547366469673),(1522,1720435537305067551),(1523,14430052521),(1524,7674777890300112208007),(1525,139102315454665),(1526,120960373399685),(1527,4612122903329062166566),(1528,196820165500998),(1529,981897982156210240),(1530,1396183508611162150),(1531,11437229051169969717255),(1532,85768416772121),(1533,10469777433),(1534,15237433991081509568537),(1535,1603350194404761668),(1536,1603420021110743107),(1537,85768416755737),(1538,208924121587772),(1539,1711436585461653564),(1540,208915598762076),(1541,120960708944029),(1542,1711436584052031547),(1543,14362091615),(1544,210014908588079),(1545,2804229396311583113222),(1546,135254830145559),(1547,1720443783441031223),(1548,195720251220004),(1549,13209264911147591983142),(1550,11437229051170506792998),(1551,1031430430090764457),(1552,195720318328900),(1553,1720563079982800927),(1554,25636462686),(1555,63472786966907651102848931733105393708),(1556,196819359555591),(1557,12101424440460527869977),(1558,14020088513049668231213),(1559,1044961021591625926),(1560,10920657160112907026437),(1561,19647332235249081641205782),(1562,12885696537),(1563,210014103388219),(1564,11437229051169768464409),(1565,68916298876917982048714884),(1566,995374690807808016),(1567,579421832775745762476176982148),(1568,981902380337037398),(1569,117654254436377),(1570,29319919527915765965029384),(1571,968389382095954055),(1572,3726557585103036686344),(1573,16846127300),(1574,12101519016052702380037),(1575,106115154485405),(1576,1333095729023189000),(1577,2398346975800010866710),(1578,4612172462718655627300),(1579,13208868674100882423846),(1580,1400688210098970655),(1581,1026936177184374916),(1582,1396163716931960863),(1583,9445872508951535780027),(1584,138546787393631),(1585,8412562074958963245224),(1586,70730573144651400432124101),(1587,16980517079),(1588,2941239),(1589,14942340134597927993410),(1590,14610298741271156064322),(1591,12617949347),(1592,16174997697),(1593,99515802632220),(1594,869294244891959444),(1595,8633891475896837357725),(1596,74357203029547646484857030),(1597,1080983771162443888),(1598,210014103625815),(1599,1711436585126035547),(1600,1868003),(1601,1044949476249747589),(1602,115461875736723),(1603,1135042362135544000),(1604,999917328266616967),(1605,210015110414430),(1606,16980517096),(1607,963817602948472855),(1608,16980558017),(1609,1108003169030340694),(1610,127558114255005),(1611,13134644785966536564809),(1612,1067478469435760772),(1613,1396151622304153647),(1614,421967748591690496340042742049644080152580),(1615,16980517065),(1616,936845489248256133),(1617,14020088513050138124341),(1618,119859250946199),(1619,6198795139233184546856),(1620,16175136961),(1621,16174883009),(1622,113263121064103),(1623,104465885880343),(1624,10268770437),(1625,13490135173),(1626,1153045214564835529),(1627,563012083076792400),(1628,1724945734069534770),(1629,16980558049),(1630,14130768977492731273276),(1631,110513066549381),(1632,9335178533710866424028),(1633,16980385975),(1634,77380587539285588705960084),(1635,9445872513900143747292),(1636,99516071092357),(1637,118209782161556),(1638,113263121064073),(1639,7268773850052505419816),(1640,9076622340863711936647),(1641,1540298698834763798),(1642,9076798001593969991833),(1643,4612122919272450531357),(1644,262472003526792244406432153644),(1645,86321931624581),(1646,16980558065),(1647,968374535467376775),(1648,7342560826347343609896),(1649,63778253305456582278062212),(1650,122608969900166),(1651,9076766473647127969926),(1652,8634089656273022886021),(1653,210014304976958),(1654,118207768756359),(1655,1049447026616762533),(1656,139104396050647),(1657,10268868743),(1658,262470492037476332793527459884),(1659,34714098371530974360876913147404806476809793323014),(1660,8412530547011919970436),(1661,202867277873190),(1662,2292187139941215097370564656316460),(1663,140753999110373),(1664,139104731668709),(1665,140748763349032),(1666,9076653868811560534184),(1667,1657421977235603564),(1668,16980304065),(1669,4058725100662469214230),(1670,188572821405734),(1671,123160269275341),(1672,549501284194697296),(1673,14765711556),(1674,15369429161),(1675,125908847050953),(1676,1855527031841275912),(1677,197370525368382),(1678,9335133483415370596380),(1679,195720318328868),(1680,1153054010859307209),(1681,3969679664935280474793129573946818688950059052),(1682,12617964804669589348377),(1683,4612194980714980483113),(1684,123709958095041),(1685,14765670533),(1686,887312492832915590),(1687,120960708747417),(1688,28412966863746267580129302),(1689,135256105296041),(1690,77682154749218022302081072),(1691,12654903331561725681686),(1692,16175112375),(1693,135254830145734),(1694,139104395649193),(1695,14093875475599671697463),(1696,123160269398222),(1697,9445818456959444811977),(1698,120959769223301),(1699,120960708944025),(1700,36875853429412795251048468),(1701,74357203052068943492169878),(1702,125908847091913),(1703,16510755041),(1704,1603336997177827369),(1705,70126147164355531113824388),(1706,9445872506202152771741),(1707,8560050433308336906277),(1708,1108007568822427798),(1709,9445872513898734166173),(1710,1108007568553951367),(1711,8412679160296561352741),(1712,125908175888532),(1713,1139548160517439645),(1714,14430027926),(1715,84122706968709),(1716,2924853),(1717,16577495188),(1718,1062977070777917636),(1719,139102650605716),(1720,1616828004045307942),(1721,70126147096801536703266948),(1722,125907571515539),(1723,110511187476615),(1724,110513200767111),(1725,1387141674270367764),(1726,1387190602873348146),(1727,8818588620008420090052),(1728,905320293467455641),(1729,139102315061401),(1730,139102650605721),(1731,8892375592454497796232),(1732,1112516666678911140),(1733,125908846977172),(1734,14765162643),(1735,72846488539933675269521582),(1736,125907571474579),(1737,508962289538809894),(1738,1400686560898859058),(1739,887308094182588581),(1740,71335183677961894706446504),(1741,2097363),(1742,1396151622304153622),(1743,1396151622304178198),(1744,11437373174605322559513),(1745,1135039063399170237),(1746,13577312605486161862673),(1747,100617461989533),(1748,9664471105),(1749,10201342017),(1750,9335137998564367016093),(1751,981897982155882520),(1752,8634089656273023344775),(1753,135802840621203),(1754,14020088513049064284205),(1755,15772483638),(1756,1008926177124515936),(1757,115465033783040500491018262),(1758,13134644792563807830052),(1759,2941237),(1760,262470492037476332790507159556),(1761,9076766473646994022553),(1762,16980123831),(1763,1855518784765788208),(1764,1031423832416788613),(1765,77379886400854260035371165),(1766,163284859502630),(1767,67073900716079),(1768,196819963764774),(1769,15238406781245405315094),(1770,15976740414955406540822),(1771,968389931113570457),(1772,1400686561704026167),(1773,16980517047),(1774,120959769190533),(1775,16980443361),(1776,138003474841748),(1777,210021687181425),(1778,127555496870041),(1779,11437373172956055117849),(1780,140754468823228),(1781,1720443784515035223),(1782,10920927384338698674184),(1783,14764515349),(1784,10268860552),(1785,12617996332615760011289),(1786,20771479616327491572077834781940203566),(1787,17181794358),(1788,1396149973036736553),(1789,2150158273491163044391432973639684),(1790,210015110438974),(1791,15369691337),(1792,196825936961637),(1793,17181745353),(1794,17181843685),(1795,16175112385),(1796,454893802491346985),(1797,1337624618357661737),(1798,1612349145577234483),(1799,15771361367),(1800,8560226109437932413073),(1801,1477228511902638148),(1802,99140588209531466799652937),(1803,71335183677961894102401192),(1804,71032952002349965538893879),(1805,15385134050510213890067),(1806,12617996332616565317651),(1807,15771115583),(1808,118209782161544),(1809,15772483670),(1810,100617461989529),(1811,15772156001),(1812,139103322169540),(1813,14765711493),(1814,139103322169477),(1815,4612194980714309394473),(1816,1860038328989589566),(1817,262463237560108839246212947972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696161,get4 s2696161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c30289250271 0xe6a09cc62301ca 0x280c55588eb1c2a 0x38644554e1587de) (w 0x37c24b8e15133a 0x180c44a89f3101e 0x24c438b86230272 0x23dc6f5879f0f42)) (q (w 0x198c48a83f91752 0x244433789010b76 0x4e63f686250cda 0x24240c885911a3d) (w 0x23ac43e813503de 0xb041d181b90382 0x79c07f84a91286 0x1d443d38a591b6e))) (q (q (w 0x37ac3d087330f3e 0x140c33189150b76 0x240433689110272 0x4d671186250cde) (w 0x180c6c18171101d 0x240409a88bf0c46 0x196a09cc6250cc2 0xcec69b89431196)) (q (w 0x36dc70ac50301fe 0x1fb432f89110b76 0x240409a88bf0272 0x4e671186250cc2) (w 0x21f26dbc1351c4d 0x6440f74e1984b2 0xafc05381a09c47 0x71c1458df9054a)))) (q (q (q (w 0xbe45198a49164a 0x1e9c3488a590c52 0xcec6fe879f1262 0xd744c08e189c6b) (w 0x3741574981964a 0x225430282e905fa 0x244430b88ab1c6a 0x24546db89010cd6)) (q (w 0x189409a88bf0272 0x38d444a898111aa 0x1e9c3cf86ff1262 0x185c455833b1bfa) (w 0x244409a88bf11aa 0x36dc48086290cd6 0x188c09c89150c4a 0x250c2ad8a1081bb))) (q (q (w 0x38542818d37015a 0x1502056c0ff0676 0x277412c887d1c46 0x1d440f385390b22) (w 0x260631489390f3e 0x225443e81ab0b15 0x260471a81c11212 0x1e9c52c82c30372)) (q (w 0x240433589111272 0x23dc19d80ff015a 0x188c30b86151156 0x22fc31288d50c52) (w 0x1fb409c8915026a 0x134457a40dd81ba 0x4e60c882aa826b 0x2fc42268a290ec1))))) (q (q (q (q (w 0x15d447589110746 0x162e28180dd12de 0x27343458bcb162d 0x6640e082a30dae) (w 0x374281858b10fa 0x28a22c5caed0516 0x24043b08503089a 0x16ec1d18aff0aca)) (q (w 0x21f448888eb0382 0x3742b785670ada 0x16342c3864b099e 0x26042c589089303) (w 0x185c30a88ab11ee 0xba426788951922 0x198c6f4864b0636 0x24d22c5c5870b1a))) (q (q (w 0x23ac226853d0a06 0xabc3088494926b 0x28a61cd84929303 0x1c4c4a68b2706d5) (w 0xe8c43e84411856 0x244458b85750bd6 0x3740f385870b12 0x75c43e4aff8a06)) (q (w 0x23ac68f855f0af2 0x1e8422687510eba 0x75c2af4b278f3e 0x36de3a8875d1a3e) (w 0x15e43cf87a110fa 0x37469a89351bd6 0x24442dd85910a72 0x13ec44449358cda)))) (q (q (q (w 0x23ac2268d111c2b 0x38662c8862907ea 0x1e544e68753177d 0x2efe29c878d0f26) (w 0x133c26b8d2f101d 0x15e443e8bbf0c7e 0x37449a88f71c32 0x24442dd85910c52)) (q (w 0x2c9c68849358cda 0x37469a85031bd6 0x16ec2c886290a72 0x37f2593c66d1222) (w 0x25341b28d358662 0x6641748d1f0e9e 0x2f645df8895164a 0x23dc70c857910fa))) (q (q (w 0x16ec49a87ed164e 0x19b448886290b22 0x14f406e81e70c42 0x21f249ac58b122a) (w 0x2b744804b278af2 0x2a8c0964935926a 0x1fb434580f10e26 0x110457f81c10d1a)) (q (w 0x15d42f583a310fa 0x161c2c48911162e 0x186c2c5891503ce 0x140c30b88ab01ba) (w 0x2c9a551c61511ee 0x11343ae88eb17a6 0x16ec56c8d110f42 0x3742818aa30b22)))))) (q (q (q (q (q (w 0x185447b86171156 0x162c48a89350c52 0x19c38d87609547 0x11cc0e087c90ac6) (w 0x17ac1d1887d0882 0x16244888b170aea 0x14e406e81e70b0e 0x2bfe162882e8e37)) (q (w 0x31f4109844319e9 0x347c2e985d51bfa 0x1d443b587a3192e 0x26e43ad89cd0ebe) (w 0x70443e896f11d6 0x1c6c2c885bb15fe 0x23dc29c8aa31202 0x186c30b86151156))) (q (q (w 0x37446a857d126a 0x2bfa38dc58b122a 0x185445588f70382 0x162c48a86210c2e) (w 0x159c488856f10fa 0x24d606e871b1212 0x1d7448c85f712f1 0x140c6f587a10e66)) (q (w 0x15945db82c09547 0x145c4444aff8382 0x23dc1fc83f5164f 0x159c48885bb1546) (w 0x23ac49a866f1202 0x245438d89090ada 0x28422c5c0dd0b16 0xd94366833118d6)))) (q (q (q (w 0x149238dc2e905e2 0x1d24576844d0a06 0x16ec26789b90ec2 0x161c2c6864b050a) (w 0x15e4475856f1212 0x163606e85751222 0x2c942ea83551271 0x1d7c498876b0f46)) (q (w 0x16ec2c8875b139a 0x26e414249358c52 0x163448a85bb126a 0x15e4475858b117e) (w 0x15bc48485751222 0x266c4bc428581ba 0x14fc53483c08b1b 0x125c06f84f894d3))) (q (q (w 0x162c7134aed8926 0xa143308901176f 0xef42e9428590fa 0x1e8c3a887710a7e) (w 0x2fc470f8dfd0f3e 0xa1448a8591126a 0x23ac48885390b76 0x15bc2bc85751212)) (q (w 0x162c45f80dd10fa 0x22fc07d8df6850b 0x23dc1d182850b16 0x37da43ec0dd162e) (w 0x1f2403382571892 0xe8c43e890108e6 0xa142c588bf11ee 0x3742b38909162e))))) (q (q (q (q (w 0x161c48885890bd6 0x22520f3c9a903ce 0x80c17482f918c6 0xa140ea858b117e) (w 0x197c48a80dd0ace 0x5322c3c91103ce 0x2d64019832d194a 0x126c677839b1b4e)) (q (w 0x133c26b880f01be 0xfe41f7820d0406 0x5dc3f6857303aa 0x24541d180fb1156) (w 0x79c33589010cbe 0xa1458b89110ace 0x53606e858b117e 0x20ba101c0df0251))) (q (q (w 0x22ac2c3814d16b6 0x162c45f83a301f6 0x19ac4808b17050a 0x24440f3865f122a) (w 0x2c9c47b414d81ba 0x15cc0f3866b029a 0x3741fc83f51222 0x16542c989a6829b)) (q (w 0x8364a188ca83cf 0x3fc60b832d9282 0x2efc31f43ef8676 0x161e5078ad887f3) (w 0x16262c586b3117d 0x27745df83571649 0x162c45f82590b76 0x5344848591050a)))) (q (q (q (w 0x240465d89150c52 0xba41ae4357976e 0x24545e286ff0d67 0x2f2c4ee88950ec6) (w 0x185c455833b1c12 0x9642e680dd0c36 0xa142c588bf029a 0x25e21abc3571212)) (q (w 0x161c3d085f70eba 0x161e1d185bb15b2 0xa7a3e4c6291c1e 0x1bda14fc1d50382) (w 0x1e44096877319be 0x1b0c14f88ab0222 0x53412c8ad90f4e 0x15b4142858b117e))) (q (q (w 0x18a41ab862101ba 0x16243f68cbb122a 0xfd470a8bb71202 0xa7e06e83570ada) (w 0x3742b687c911d5 0x32ec48a829f11ee 0xd5c0a68bb71202 0x1bfc3598de8853f)) (q (w 0x15945848763122a 0x23dc19d81c10746 0x186c30b86151156 0x15b447585bb053e) (w 0x37446a857d06ae 0x162c45f814d04b2 0x25b415140dd850a 0x2cc20a6c28b1bf2))))))) (q (q (q (q (q (q (w 0x66415142858702 0xd5e3738dfc853f 0xfd66fe898506b9 0x36f2026c04d076d) (w 0x1b222bec5390332 0x140c6f940f381e6 0x162e14682a28b13 0x1ace28385c50ca9)) (q (w 0xe8c23d850b0945 0x1d9633f87648def 0x1f260ca825103c1 0x30da22bc6d108ad) (w 0x1a41e546d1866a 0x1fb6237852e8797 0x203e36481bf0cf5 0x18fa417c25906b9))) (q (q (w 0x1a1243ec62b097a 0x190244ac0f501fa 0x269a455c62d05e2 0x2b62222c4d1088a) (w 0x85c2e948bf8c52 0xe0c1e048d58bae 0x18fc20085d291d7 0xcf419a86cc91ef)) (q (w 0x242607486d89203 0x157a488c4730bd5 0x16ec56c89158be2 0x283e0e0868a930b) (w 0x19ea58bc0df1555 0x1a640654b27820a 0x8f42af40cb8cea 0x75c151423b8476)))) (q (q (q (w 0x2964348835d144e 0x113429241d78dfe 0x50e0a1835c8d33 0x782598c1050d09) (w 0x174c4874bb780c6 0x318e12c81de9893 0x32960cc82f70555 0x7ee18481fb0de5)) (q (w 0xdb2184c46318f5 0x33aa379c31b0cd2 0x83a5b5c98516d6 0xb341a5834d0316) (w 0x30c2677c0dd0596 0x109c2e94c318036 0xbd4155441f883e 0x85c0f044278326))) (q (q (w 0xa2c0c989369b7b 0xc8444d49378332 0xbc42c54de98ffa 0x37ce2fa863e8b17) (w 0x37de0c6818b0591 0x383e0c982ff0555 0x38561d28059078d 0x1df270cc1c10ac9)) (q (w 0x4045ed4e1f821a 0x16c62d881b297b7 0x1a1a107c0dd041d 0x3744ca468781ba) (w 0xc5606e8314932b 0x2852191c0dd0645 0x3745334a1581ba 0xc7606e831c94cf))))) (q (q (q (q (w 0x2c6a521c0dd1485 0x3745a74b1b81ba 0x2e3606e8b8c969f 0x2b4a189c0dd0625) (w 0x3740064ad381ba 0x2f0606e8bc0801b 0x26ea59cc0dd1671 0x37413a49bb81ba)) (q (w 0x4e06e801284eb 0x319200bc0dd002d 0x37463b4c6581ba 0x9de06e827698ef) (w 0x28f259bc0dd166d 0x37461f4a3d81ba 0x263e06e898e987f 0x33a26d8c0dd1b61))) (q (q (w 0x3746e54ce981ba 0xb74053869c81bb 0x388e00687889b97 0x1b32713c2590bb1) (w 0x19fc1834337866e 0x2f066378bc0860f 0x388e00b80131c45 0x155a71bc0f10251)) (q (w 0x169e2b581a70b4e 0x20d60d5883514cd 0x38e600680170e7d 0x5400580111045) (w 0x307c31b84ec9c77 0x994192898f1376 0xc9618d86f31326 0xdb41b4834b131d)))) (q (q (q (w 0x684109835c89db 0xbd436641a18546 0xbf43fc4c1f85d6 0x38fe0b987aa9c7b) (w 0x39060c681890561 0x4ba721c5390a85 0x16442a24e458106 0x62c56582cc8a8b)) (q (w 0x391e0b087a89597 0x39263d987ed10e5 0x62725c1ab14ad 0x393600680170026) (w 0x1f3c06a80e70f09 0x12fe31584be81ab 0xa8a70fce1f115d 0x38e217ac2f5033a))) (q (q (w 0xd2c1074e398026 0x39462df85d69c9f 0x393a192c6690649 0x31bc1924669869a) (w 0x73403981ec98df 0x15ac0db498f931e 0x24e2727c1ed03ea 0x86c1514e538be2)) (q (w 0x3956608835c8437 0xc7272bc5c30ba9 0x9962768b1b04ca 0x1df2276c96b1425) (w 0x396608681091986 0x2dda72dc96b17e1 0x397614a8a7119de 0x215a132c66f04c9)))))) (q (q (q (q (q (w 0x2b6c2b248578cd6 0x1d7c3d289849cbf 0x2e52730c7350e6e 0x25645924aa99552) (w 0x39961488cd89cc7 0x14d2686cd0d1a49 0xe7c68c4d2588e6 0x16ec58e439f8852)) (q (w 0x399e3358624963b 0x1cc3be4e698aea 0x25ac4dc4e6b80fa 0x11342c88a6892d7) (w 0x30466088e5694d3 0x323272bc6e5057d 0x84c2ea4e6d8aea 0x105469985b49cdf))) (q (q (w 0x154c2a88605045e 0x15bc30782b1056a 0x64444e45b58356 0x1d3c68f489d8496) (w 0xa4465c8c369a67 0x6941074cb98c62 0xc8c15782b5052e 0x15441c68da29ce3)) (q (w 0x2eac30082090aa6 0x39ce0d585790856 0x39d62df81c50abd 0x25ba6fac5971be9) (w 0x37c43c44e778cc2 0x1e945644e799536 0x128c39a87370ebe 0x2b261d4850d0b8a)))) (q (q (q (w 0xafa5accb6316b1 0x1cd452c875f1c1a 0x395273dca130e72 0x10bc1dc4e55867a) (w 0x2fc273ec3e107ca 0xea46854e7f8746 0x22541f34e818a1a 0x3a1630085529d07)) (q (w 0x347a743cd1b16c9 0x25ac48c4e898322 0x3a2e57c837a92d7 0x7dc0f9823f03a5) (w 0xe8c5688d189d1b 0x15bc3114e8f8b76 0x167e3b2859e9d23 0x1cbe226872f1231))) (q (q (w 0xe8c48c85f10859 0x11a429a442d8b0e 0x6240c581ee8ecb 0x2a0c4b788e69d27) (w 0xeac1d48dc09d2b 0x3a6656d8cea9d2f 0x83a28dc51b0f3d 0xcda133c27304ce)) (q (w 0xcfc67542738666 0xb5410c81fa866f 0x10b62dd842c85ab 0xcd419e82550391) (w 0x3a764e6803c9d37 0x76c49bc197126d 0x28bc2524e9f8496 0x26ee12089ba945f))))) (q (q (q (q (w 0x2daa750c7370945 0x27344a684a501e2 0x159c4564ea3924e 0x15b44534ea5914e) (w 0x1b0c74e4ea79142 0x6642a087570e9e 0x341274ec28b0a72 0x2122349c2c90d26)) (q (w 0x27243de4e0f9c1e 0x15b430e47bd8556 0x2f062a48bc09d53 0xc9618d8663064a) (w 0x154418f831b1b2d 0x2eac4454d978a9e 0x2212755c88f112e 0x6fc5174ead88fe))) (q (q (w 0x16c42a941bf820a 0x6c42a945b18a9e 0x2244e34eaf8726 0x3ac63ea89c7909a) (w 0x2612759c6271421 0x1da275ac9cd129a 0x3ade00b800d0026 0x9da542c0ff1509)) (q (w 0xe342d74c5f98be 0x1396272864e8b5f 0x2cfa75cc5ab041d 0x168c2ff86011b32) (w 0x20226ccc5670cbe 0x253432a4ebb82d2 0x3afe1d180fa9d7b 0x347a760c9ad1159)))) (q (q (q (w 0x1b9c6754b199632 0xb6c1954ec39bf2 0x160c2c68bd48657 0x1704585458d8b02) (w 0x33f22e0c4430852 0x64c1514b0b8b7a 0x3b1602c81de99fb 0x3722763c6151975)) (q (w 0x19ac6904dc9852a 0x274e30c89d29a43 0x1a72036c2dd00d9 0x634565469d85ba) (w 0x39ce73b8e729597 0x37d2720ce411ce1 0x15fc0f34df58afe 0x39c61b98e9683cf))) (q (q (w 0xe7a585c5811615 0xd0465c439f8886 0xf60cc803c9973 0x2602203cc19080d) (w 0x260619380eb09ea 0x193c11789890b65 0x18942a38d2b0736 0x192c3018493082a)) (q (w 0x198431085ff09d2 0x31be18d8c6e845f 0x296a400c5731001 0x33ac5c087a70bf2) (w 0x3afc4814a5b8b76 0x3b262308e389d2f 0x193c32986371d71 0x17242f64315862a)))))))) (q (q (q (q (q (q (q (w 0x59441545ed88b6 0x3b2e28783369d73 0x37e2766c94b0dce 0x1afc01e496d92da) (w 0x3a9c57b4ecf939a 0xcec7664ed19136 0x3b4e2248cd89d9b 0xa9a2b1cc690ac5)) (q (w 0xeac2554ed5832e 0x5c40bb87ce9daf 0x34342fc8a7e9db3 0x16ec70c4d0d81fe) (w 0x1d7c60d4edb8746 0x306e39c873514b2 0x271276ec9151271 0xdfa4e2c7cf01aa))) (q (q (w 0x3b7e0098017001a 0x23b241ec3811079 0x1ef2770c7ef0112 0x1ef60cc89c30ea2) (w 0x1872771c33f1035 0x3b9e4818ee58cc2 0x20aa774c15d1061 0x18d44674eeb82ba)) (q (w 0x3bbe0bb88a49ddb 0x20c2550c0d71541 0x54c4144ef182be 0x3bd60af88189de7) (w 0x126a6aac4f51aa9 0xe645478ef7806a 0x3bee27a87f69df3 0x26ee1b489bb06d9)))) (q (q (q (w 0x226a77ec241041d 0x3c064528eff82ee 0x3932781c4490ba5 0x3c1627a84e109e2) (w 0x31f41f385931e05 0xbbc17f86cc9e0f 0xbfe205839a85df 0xa92784c50f1039)) (q (w 0x5dc55c4f0b851a 0x3c3e0b887ce9e1b 0xde2788ca0d0fb9 0xe541fd8013002e) (w 0xdf424c4f138732 0x4c0068c65002e 0xdd4251449987f6 0x3fc6dd437386e6))) (q (q (w 0x6640c9800086eb 0xc8427a89ba8003 0x34dc37389de98cb 0x36ee281833b1b3e) (w 0x1fca78aca9f111d 0xa2c0004f1782ba 0x210a000c2b70172 0x13c47114f1982ee)) (q (w 0x11ec2524f1b89c2 0x32a78fc50b1e3b 0x11f470e40cb85ba 0x372c23e84a49c3b) (w 0x6ec51344a58196 0x3c3c3ee4f21868a 0x1e5c21f852e9e47 0xcc1cc8ce90932))))) (q (q (q (q (w 0x1254241849b072e 0x96412e87b2872f 0x1266287881e887f 0x2fda3cbc7a71845) (w 0xde45864bf7820a 0x3400b83fb06fa 0x106c38384690026 0x199427489970a6a)) (q (w 0x1f846f782aa9847 0x30c06486808fc3 0x27fe4ff82aa9bdf 0xa7a177cdef05dd) (w 0xa2c14f497792ee 0x163c3a88d1e9bdf 0x3c9e4e6803e9e4b 0x2de6301860516f1))) (q (q (w 0xe3c2b48d6d1ac1 0x120c2494d6d8b46 0x1dfa795c4e11e53 0x7044254f2d81a6) (w 0x104c064803c9e5f 0x1ba44e186bf0ebe 0x15da798c28b0dca 0x32bc25445778112)) (q (w 0x40c7974caf8d16 0x3cbc1d188729e5f 0x3cbe49381030952 0xd1c0818a451295) (w 0x23ae22388ea9297 0xa2c0818a45118d 0xa7c34586d6918f 0xf9a522c28b0382)))) (q (q (q (w 0x8041a84f3388f6 0xe8c463420183fa 0xa7a463c81910e6 0x8842f54f358dae) (w 0x231c4364f378b56 0x226c17b87fc918f 0x1fe40b587d69e73 0x1fcc0b587d09e77)) (q (w 0x40c07f87d09e7b 0x40c34688c69e7f 0x202c4258f348d1b 0x3cec0b581c101fe) (w 0x326424948c78516 0x252a64cc64b1a56 0x20644398f358746 0x1b5c79788249e83))) (q (q (w 0x2916145829f148a 0x3cbe4158f3511cd 0x3cba2edc5db0c99 0x12746078f41148a) (w 0x20740ac8de8948b 0xd4c2ed82e9148a 0x3c9437245db8bfe 0xba46fc81990c9a)) (q (w 0x17fc5228f411e5e 0x1ff2522c49d181e 0x29146f4c81d02b2 0x18944d685db0662) (w 0x262464886031b06 0x20dc70488588bb7 0x176a522c24b04ee 0x31722edcc911b32)))))) (q (q (q (q (q (w 0x7043e787e91e62 0xc8479d8f3d118e 0x231e24e8c0f05d2 0x1b0c3488c310825) (w 0x66474e8d1f0eae 0x3cbc74ec1c10516 0x19342c789891e82 0x17fc24e8c0f118e)) (q (w 0x20740af87da9e4b 0x1f3a792c6171e4a 0x3cbe5fd87d102b2 0xc547a085730bd9) (w 0x1fa218ac8371c72 0xc5474e882b02be 0x163c31b8635148a 0x13d40c28dad0c9e))) (q (q (w 0x127460788c71e5e 0xa7c2fd8a24830b 0x1d5c3a78691124e 0xb2c0dc8bac862b) (w 0x2cdc3ed45ed8592 0x231e0c28bfb0faa 0x1f6c349c6690d25 0x15cc30e4a458faa)) (q (w 0x2eb60af881c966f 0x29145d68acb0d25 0x36b432785ab0c16 0x61446384f50642) (w 0x18720c2c49d1e4a 0x6142b386939b32 0x16c33d41858bb6 0x85c1a086c904c6)))) (q (q (q (w 0x7745328bf71e42 0x38247988e9d144e 0x2e414581c11c16 0x207a463c199056e) (w 0x303c34683a301f6 0x25a414f468d893a 0x2a52522c28b1d3a 0x356a6d6cb730eb2)) (q (w 0x180c64c4d5b89ea 0x17dc2b14c998bfe 0x17ec2b1ca7f0582 0xc6c5e04a7f9a1a) (w 0xaaa23fc47f1783 0x7045b94d0d9ad2 0x66c1c285429e4b 0x13842788db89e5f))) (q (q (w 0x63418d82ac9e6b 0x143c4a54f3b8312 0x29fe07f8a7e9297 0xe8c53f4f3d8382) (w 0xde42494f418382 0x370623d8dc09e87 0x3ba7a2c4590a59 0x118c2964f478156)) (q (w 0x2ace5598de69e93 0x3d2e32e85f30955 0xcc41a08e9f06d5 0x35f61748d7c9d3f) (w 0x222a7a6c75f1629 0x2e227a7c8731d3a 0x3caa662c4e9198a 0xdf25c8c6351722))))) (q (q (q (q (w 0x1a445224f5187f6 0x1d447444f538ec6 0x284e2fd8a129eab 0x29127abc26d1719) (w 0x5c43f9496d92da 0x3d660ab8828948b 0x37827adc50f1051 0x1ef63de864b017e)) (q (w 0x40c4a0820d13bd 0x3d64404420d868e 0x37860ac881893bf 0x286050822d004d) (w 0x8b63ff8159103d 0x331c4d086071b2d 0x59452249a18b46 0x9be137820e948b))) (q (q (w 0x206a6cbcde10ff1 0x59440c4de182b2 0x3d7670e80ca9eb3 0x3a8e56c85f31d45) (w 0x10b62c385f30859 0x3ad22c3cc4b0c9d 0x6e475a4c4b8382 0x3d86287820c9ebf)) (q (w 0x38745984f639052 0xea44b1437386e6 0x19d43814b318b7a 0x119c22e8e388ceb) (w 0x387628288248e07 0x31f27b2c1c115f9 0x38c7964f678b76 0x3da601080ca9e5b)))) (q (q (q (w 0x3122593c101164d 0xe22624c57f0b02 0x3dae1e483c1003e 0xf7e2b8838f07bd) (w 0x127e2fb849f0ab9 0x3552751c94d1d45 0x3db645a88050cce 0x222a7b7c00d06f9)) (q (w 0x21a444188911e4a 0x294e1d18a529ee3 0x2b0428785f31231 0x1a727b9c94d124e) (w 0x3d6c216469d88fa 0x126624c842c9eeb 0x55c3e84f77916a 0x3dee0718d729ef3))) (q (q (w 0x3df61f2804907b5 0x3dfe216850f1055 0x30841e084030b41 0x116c232800c8783) (w 0x313602f8c4c8b43 0x3e0607e83ab0951 0x236a505c47d1415 0xeac5684f8392a6)) (q (w 0xaec2b24f8581fa 0xd1c41442bb95a2 0x3e267ba89029f0f 0x25e215dc9cd0575) (w 0x2b6c4bc4e539ca6 0x27344a68e529f17 0x2e3c2164e538b76 0x2ede12d8bb69f1b))))))) (q (q (q (q (q (q (w 0x2f0e3288bc30565 0xaca053c0a70195 0x176c436454d8a9a 0x23022edc87710d2) (w 0x140c6468f8f885a 0x22d4312866312be 0x3c927c8c6250cc6 0x3e3c45a4f539ea6)) (q (w 0x257c3318f8f8a06 0xbbc14f495f8cbe 0x5c43fc42ef8826 0x3afc4344f9390ee) (w 0x3d3c4734f95911e 0x3d4c75f88fc9e9f 0x3e567ca85ff1f26 0x21cc445833b12d9))) (q (q (w 0x360c7ca896d91ce 0x3e4430e85ff0c06 0x2a74216887e9f2b 0x29aa7cbc49d10ee) (w 0x3afc74b88fd1c16 0x3afc4474a6b8382 0x3b0a535cf9714d6 0x222c47685030676)) (q (w 0x197c53588e510e6 0x1a72535cf911f2a 0x2b0448c84a91852 0x189c398875b0f3e) (w 0x1ef61d1864b0f7a 0x12a461480610d39 0x38c41aa81e11232 0x1b0c49389cd1ee6)))) (q (q (q (w 0x6643ab874f062a 0x1ff218ac5030746 0x1ef427a835582e2 0x197c34ec3810b1e) (w 0x22b42a18f2f1a3e 0x664281842d062a 0x21ac45088a70a72 0x29ac4ce88a51106)) (q (w 0x1a32535cf91023a 0x15ec32f85db030a 0x17fc648468d94d6 0x1a3447e88b91ea6) (w 0x29ac2bd865f0bb6 0x231c2c78f6c8bb7 0x239c47488731e9e 0x29ac2bd85cd0bb6))) (q (q (w 0x1d7c58a881a8bb7 0x21a449d8f710382 0x15ec32f89ad0bb6 0x61444145db94d6) (w 0x197c4d6889b114a 0x176e535857b0bb6 0x146e23d851b13a1 0x67c1c1841d1bf5)) (q (w 0x16a42a08c211c72 0x1a3629c887b0b1e 0x251a463c4f51f25 0x1a3446386531afa) (w 0x38c436b874f0a36 0x21e429c833b1b76 0xa2c24e8877153a 0x3c946348a328d1b))))) (q (q (q (q (w 0x3afc47e88c78382 0x1a3608e82dd0d1a 0x223c434893b01f5 0x15ec32f87070d1a) (w 0x3aca346c5db14d6 0x704145833b0a06 0x2394439888b12da 0x29ac2bd865f0d1a)) (q (w 0x3cbc34e468d8bb6 0x140c18a88391a3e 0x21ac45085390332 0x1a3475288a51106) (w 0x197c4d685cd023a 0x176e2ed8a6b0af6 0x21cc43681851f2d 0x1fba346c95f10ee))) (q (q (w 0x1f74281842d030a 0x201234ecf410fce 0x1f8c2c7816b1aaa 0x1a7447288b51e9e) (w 0x1a364af85db0d1a 0x1f644458f4110d1 0x15ea346c5db0d1a 0x1a7630b861f030a)) (q (w 0x614383ca4b0fb9 0x251e281842c830b 0x15ec5d3896d915a 0x1a344af85db030a) (w 0x22e46e288a4830b 0x22820c2c68d030a 0x61447288b50d3a 0x1f620c2c68d12be)))) (q (q (q (w 0x176c0c2868d9e2a 0x1f9c7a088e4830b 0x6142ed8dab10ee 0x27460bb87d68d3b) (w 0xe043de84f51e1d 0x347c2a18f2f0b1e 0x14e40cc8503062a 0xc564e881770fd2)) (q (w 0x7823dec9470fdd 0x3b9c12c8e7f0eb2 0x2ae43f349d18af6 0x176c0c2831514d7) (w 0x197c3de43158d3a 0x176c0c281770f7b 0x185c4e84a9d862a 0x1f9c0cc80690cbe))) (q (q (w 0x2a7447e8877114a 0x1a742ed8185062a 0x1a760b28824862b 0x23944e8c1770fc5) (w 0x1a342ed8185062a 0x326430e41858bb6 0x308c2bd8661062b 0x1f9a0c2c18509d2)) (q (w 0x210433e847f1e1e 0x61423f8f0d030a 0x176e4d688a688ff 0x19f44208f230fcd) (w 0xafa346c1851782 0x2a762fd849f18d2 0x3c02560ca7b10ed 0x2e9c3468ac11e7a)))))) (q (q (q (q (q (w 0x210423f857b1782 0x197c23fc3a3030a 0x263432384948d1b 0x210607286230c06) (w 0x3aea3dec7bd0fcd 0x21043de81771302 0x11fc4af868d0af6 0x34dc669447f830a)) (q (w 0x2b628180ff015a 0x22d2346c9ad1141 0x19f43f18bc102ee 0x1ef623f88e5030a) (w 0x197c2bd884113a1 0x11fc47287bd12be 0x1fea0c2c22f030a 0x10545e1447f82e2))) (q (q (w 0x126c30486111ac6 0x13d4075832717c2 0x1ef60b288308c13 0x333a420c1650fe5) (w 0x1f724afc12f19e6 0x19624e8c7ff02d6 0xf02318c6310682 0x196c5648af50706)) (q (w 0x10b41d186311242 0x2486718874f0e26 0xf041c183851bf5 0x1e843ae89b90b8a) (w 0x1c4c3a782f51242 0x146c2168e310dae 0xa2c281833b1b76 0x31221c1c5390746)))) (q (q (q (w 0x2d7a1e0c90f089a 0x1e54651451b81da 0x15fc0cc8c190eaa 0x32b416349218b0a) (w 0x1cec03f8d669583 0x20b2564c2cb053a 0x22f25afc8ff02be 0x1cea5e1c8931946)) (q (w 0x1dcc09680cf19be 0x444181880d0252 0x23a42bc887a9853 0x243c5ea83c104b2) (w 0xcc427d865a90f7 0x24e25eac2c713a6 0xcfc41649398b0a 0x21ec3b5894d1272))) (q (q (w 0x23fc4ce88bd121e 0x18646618c9118ce 0x10dc56483b690f7 0x184425b84b9009e) (w 0x10de08886190596 0x6e42c085831701 0x158249cc4370662 0x13ec25a839d1a36)) (q (w 0x160c2c085851272 0x10dc19881b90222 0x24c46148c04886f 0xa544498bd50f3e) (w 0x21ec4898437059a 0x22a408886190b02 0x22f40ae882c886f 0x23d421b87eb15ca))))) (q (q (q (q (w 0x258c4e78c188ac3 0x2d7a43dc5810332 0x23d421b87eb0ac2 0x15860dd880e886f) (w 0x245a407c58f1945 0x124a49cc9050cd6 0x28da564c49b1ef6 0x25343cc8c170a42)) (q (w 0x15425afc6d70d22 0x76c2af81910a6e 0x3a1a5c0c6bf0ebe 0x9da60cc345038a) (w 0x90c59a4c298616 0x31263008a14966b 0x49226fc4df0a61 0x63c3094c9981e2))) (q (q (w 0x5743d64cad831a 0x56c3dc4ccf82e6 0x137a669cccf103e 0xebc2594d378a22) (w 0x2ed65da84129aab 0x32d26aac5131aa9 0x18646e14cb58a26 0x35f6046812e9acf)) (q (w 0x370e2178013076d 0x45a6fdc3791c51 0x44c1bc4e29800e 0xeac53f4e87822a) (w 0xbb466c4a7f838e 0x9cc6194e9785f6 0x1e7c6db87a084e7 0x14e445f85bb155e)))) (q (q (q (w 0x2144454c338b22 0x2143d64db78f6a 0x33f2759c12f104a 0x3d742524cfd8602) (w 0x6c43078a8e894b 0x3b9e26883e68c1f 0x28f25e8c44b17a1 0x33ec35b4a3d8cda)) (q (w 0x33ee58585d28d6f 0x462780c25907e9 0x11443e14f158156 0x102c6c74f4f8bae) (w 0xa2c5594d8f87d2 0x354e2b38d529567 0xa2c17c8b5f053d 0x3d4e2ba8e9296bf))) (q (q (w 0xcba749c27d1d25 0x82c0c4818d03fe 0x3a340418286865f 0x62400881ff03de) (w 0x5320c5c2050316 0x2c843c1414d8676 0x7fe008800b002a 0x1d2c39f81990299)) (q (w 0x38d43bf85670aea 0x211c008800b002a 0xcbc41d414d85f2 0x1dec31d8ba9029a) (w 0x7fc008800b002a 0x5c46c287f6829b 0x5344338ec710aa 0x4400580150ef6))))))))) (q (q (q (q (q (q (q (q (w 0x7fe6348f24829b 0xbe46e3432f9bf2 0x92c28183831c62 0x20dc7348f5310aa) (w 0x2174423833b065e 0x185c1a78df69643 0x4400580150f06 0x219a1a7c20b040a)) (q (w 0x197c42a873f16be 0x544c48bab138e 0x21342b980110016 0x21443bd834f1642) (w 0x445c38789029a 0x6824e3c0150016 0x28cc5ed8df9038e 0x1e6437f8a590d22))) (q (q (w 0xcec314828b0c82 0x168c43382f9069e 0x21642b385510b1e 0x211c0c78189138e) (w 0x1e240a688510ef6 0x540058011170e 0x1da41c1874a8343 0x8bc2bc856f10aa)) (q (w 0x534428885d0316 0xd3c71a8867056e 0x2e1c3c488470ef6 0x218c00a800b0022) (w 0x1e9c76e414d8342 0x37e43748a590ebe 0xcec0a6873f0382 0x1e243bd85bb069e)))) (q (q (q (w 0x540058011170e 0xd720a6c1a110c6 0x5343ea418b85f2 0x6865838a36829b) (w 0x12e21a7c40909b5 0x186408889f919ca 0x4cc1cd43838902 0x6242d1855490b3)) (q (w 0x10944d349c7831e 0x2c862678aa4884b 0x2d7e1dd85791d61 0x19b4431844d1459) (w 0x19bc51d8854945b 0x185464888671352 0x1cdc3cb4ce5829a 0x33943758a5910a2))) (q (q (w 0x5439f81c11bf2 0xd1c14580110016 0x133c69787808f2f 0x56451689470fee) (w 0x198c42a886310ce 0x1f540a6866f0cda 0x2c3cb8b5f0ed2 0x12a23fbc0150022)) (q (w 0xe8c3a588631cb6 0x15bc2ba81030a1e 0x1fdc4d4862510a2 0x543cb8b5f0ed2) (w 0x1e5e40b80110016 0x281a1dbc42f076d 0x2bbc0a647f78ada 0x251c437877e902f))))) (q (q (q (q (w 0x2c00a881710aa 0x185c5c288510022 0x219a40bc7d5029a 0x1cfc431874b1866) (w 0x2d7c65583c31922 0x208c2878817109a 0x5345c288510c2e 0x54008800b0f06)) (q (w 0x217c56848178faa 0x217e4a685bb1bfa 0x20ea3cbc797102d 0x2c7c41d4817970e) (w 0x1f540c4818d0f2e 0x21be63589008f2f 0xefa516c3031165 0x97a1dfc6630642))) (q (q (w 0xfcc31c425f8daa 0x82c30a8889195a 0xd0461b46d58902 0x157c1d6855c96bf) (w 0x2e163858386875b 0x38ea5c3c4d118fd 0x5d43c54c3782be 0x33960bb877a98ff)) (q (w 0x63e0c781890fed 0xa2c36b8ecf0db9 0x371e5d487808fef 0x208a71dc15f1045) (w 0x44005801502ba 0x30de61b87969cb7 0x34d2746c66f12dd 0x185c6fb8eb1929a)))) (q (q (q (w 0x3a742be87830e9e 0x219c2c88e8d0e7e 0x5461b8855045e 0x2c3a767c0110016) (w 0xab43c182e90382 0x219c767883b15de 0x54746873f045e 0x624008800b031a)) (q (w 0x33d20c6cc3710aa 0x347c3208dfd0432 0x1d4449887a3192e 0x1d6c3af8e810a16) (w 0x1e5c29c80ff1a16 0xe8c73f85bb0c52 0x26a430b88510f06 0x4400580150c42))) (q (q (w 0x219c2c8885d108e 0x19bc61b8855045e 0x6343b48c3710aa 0x1d2c00a80110016) (w 0x636008800b002a 0x18e2423c4eb0935 0x32b410586d50a22 0x1e02105c6150902)) (q (w 0x2a0c39f8f411352 0x19bc4d687830f2e 0x63c3b48c3710aa 0x54008800b031a) (w 0x1b561a38ec2831b 0x53242ec5131a75 0x540c6877b1cb6 0x17520c6c0110016)))))) (q (q (q (q (q (w 0x16442dd86291cc6 0x302e2758c0a986f 0x12ca049c0830125 0x6346fd4cad8c2a) (w 0xdf41bd8cac9bf7 0x2d243c44e63831a 0x305c3d38a591b3e 0x12e407881110f06)) (q (w 0x208c0ae8daf0c2a 0x37ec3be8e6309f6 0xfc41bd837907ee 0x37ee0c6837d07d6) (w 0x6341be837b0971 0x5946d789e30c2a 0xfdc6fd8db902ee 0x12740c683eb07e2))) (q (q (w 0x398e0b288229bf7 0x269a29fc3bd0a7d 0x19bc63c43a18742 0x37ec5f9837d1352) (w 0x18541bd83eb07ee 0x261263cc18d07e2 0x1ba452c875f0f4e 0xcc45d08822930b)) (q (w 0x1d3c174894d06d2 0x15b43a5857d1166 0x31e46208af70cde 0x6341fb83eb07e2) (w 0x2bc42b68c489bf7 0x37ec3bd8d271396 0xfc41bc83f70b9a 0x37ee31d818d07d6)))) (q (q (q (w 0x124a767c56d1429 0x2c343be4f5389d6 0x6341be83791bf6 0x37cc2f88bb49bf7) (w 0x16440cc86e1154a 0x173431d8ecf0e96 0x125c05f83eb06fe 0xde41be8493099e)) (q (w 0x37143c14bb5831a 0x104c652828b17e6 0x185c5e58782994b 0x27340b88bf31922) (w 0xfc41f58ca50dae 0x16c2652c18d07ee 0x6465289cb0ada 0x2fc5da877d09ea))) (q (q (w 0xde41bf84970926 0x36e40ea82a106fa 0xfdc1f583f11bf6 0xfc41fb8eb7031a) (w 0x3d0a2d8c18d07d6 0x11da5dac18d06fa 0x32961ed83e1010e 0xdec1bc85cd0af2)) (q (w 0xfac1f883f71d6e 0x37ee2d8873f031a 0x3bc044857907c1 0xde424b8dfb09d6) (w 0xa8475b837d06f6 0xfc45da85b10e7e 0x16c60c683f707d6 0xf6c652852b0925))))) (q (q (q (q (w 0xdec1bc85cd12de 0xfdc75b857906fa 0x2ed60c683eb07e2 0x2a943c689cd1795) (w 0x1d2c5da873f0c52 0xfdc75b863b1d9e 0x6341bc83eb07e2 0x18e2652c5cd06fe)) (q (w 0x17341bc8ecf05be 0x1e2414a8613176a 0xfdc75b86170b62 0x6341be83eb07e2) (w 0x18ec652878306fe 0x6341be83790d1e 0x1e140b58db885bf 0x125c5a18b0d18e6))) (q (q (w 0xdf41bc82df0efa 0x6341f583f107ee 0x285216fc5b10f12 0x133c55289cb0ade) (w 0x16ec568878d0926 0xdfc2e6877d0c52 0x1e1407f82df0746 0x31041bc837d1686)) (q (w 0xfdc1f583f118f2 0x5ac00c45b1831a 0x16c411789811b72 0xde41be8b430f0a) (w 0x6341fb83eb07e2 0x2fcc6278e4c8b63 0x2d0c3c2817702d6 0xfac1f8837906fa)))) (q (q (q (w 0x16c43c1818d07ee 0x1d2c0dc8b0e8d1f 0x31cc2b782fd0592 0x125c4ce877b05c6) (w 0x36e41178aef0efa 0x185c14a86130d1e 0xde41bf85b10f06 0xfdc1f583f106fa)) (q (w 0x81c68245b1831a 0xa5430982e30c72 0xdfc7a087830c2e 0x1e142d88b0d0e7e) (w 0xb7c1bc837d1686 0xfac1f88c791882 0x1e12171c18d07ee 0xdf45a185b19c76))) (q (q (w 0xfc41718db906f2 0xb8e0c683f707d6 0x1a444e68e0d0549 0x16ec32187990f1a) (w 0x2fc3be83030c52 0x125c5868019099e 0xdf41bc8f530926 0xfac1f88c791882)) (q (w 0xb8c3c4818d07ee 0x251c620463985be 0xfc431c8db918f2 0xb7c0c683f707d6) (w 0x18e62dd897885bf 0x3572347c5131ab9 0x17cc253473f8a22 0x1a7e34f8a149397))))))) (q (q (q (q (q (q (w 0x125a50ac6711a49 0x4343c04bb581c6 0x1bc3c04c418212 0x1f43c04c7380f2) (w 0x30433c4ca580e6 0x31ec00682de9a0b 0x118c6d880171abb 0x4cc46984969b73)) (q (w 0xa7a6fdc2b511a7 0x2a664e189311532 0x269a42cc8591685 0xbcc18284d309b2) (w 0xc1602a83e285e7 0x7f410f822b02fd 0x87e0e08a8682ff 0xe477b4a8781fe))) (q (q (w 0x39361c78d729c1b 0x10d605284350139 0x185c77bc66d19fd 0x9ae135831c9e87) (w 0x4ba7aec8d31751 0x35827b6c0e30056 0x9640ed4e4d9c9a 0x7041d185629ee3)) (q (w 0x62e12c818a9ef7 0xa7c8c92d1bf1 0x15d46544f9381c6 0x3e5e29c885a9f2b) (w 0xa8c7ccc5f51649 0x1d5c3aa86910f2a 0x125a7cdc5911a3e 0x3e762408039006a)))) (q (q (q (w 0x14cc26e84e71b85 0x1a46284dc38a62 0x13cc271800c98a3 0x1d9627387649f3f) (w 0x2ce05580b30295 0x52e06283030555 0xe22642c4851909 0x19ac702438987fe)) (q (w 0x3e5e0cc8f969f43 0x14b27d1c5111ab1 0xaa27d2c45f0cd6 0x1d5434887951f32) (w 0x3e662c88d1f0eae 0x12525dac3911769 0x7044ea4fa789c6 0x1fda4eac5391072))) (q (q (w 0xa2c14f89d5070a 0x3ea606f849493ab 0x1a4a7d5c47d1b81 0x211a349c5670cbe) (w 0x13ac297484781be 0x121406c84949f5b 0x3ec62b98cf09f5f 0x306c3af8afd0955)) (q (w 0x143c44081c1162a 0x243257ec3a30206 0x268c3ae85b51cfe 0x3b2c76687a11132) (w 0xcfc57e8e69122e 0x200a765c22f11de 0x4a41ae89a301be 0x12ac44080f104b2))))) (q (q (q (q (w 0x18e448685f70ade 0x1be4399875d1cfe 0xe8c6758e530f42 0x22bc4d6899d1272) (w 0x143c19f88ef1d96 0x25846bc8833045e 0x396436f88fb0a3a 0x38c069877d135a)) (q (w 0x3e4437c46df845e 0x77c3ac8e189cb3 0x3e8448b8b7b0b76 0xe8c0e08dad121a) (w 0x1d4037888111de 0x34c4d1877d1cd6 0x4b4094877300aa 0x380c4864759845e))) (q (q (w 0x2bf415f88ef1e62 0x2bf61a3828b1102 0x1d7c39b87a31e95 0xe8c73f85bb0ec2) (w 0x39a4477890d122e 0xd1c57e8e8d1506 0x1d6407888331652 0x230c4b089a911f6)) (q (w 0x37c40989a30a3a 0x55c4194ecb845e 0x37c7658f4b9026 0xcbc47d4ecb845e) (w 0x26a4477890d1102 0x24e44c48fa11cd2 0xcbe117851d122e 0x396612c8e5906b9)))) (q (q (q (w 0x23ec7d9cecd1065 0xcec197856f1752 0x3ecc1974fb5845e 0xe6a7d9c22f0676) (w 0x18540998b2d0856 0x3ecc47d8481157a 0x3ece765822f1f6a 0x4bc24a802d16e1)) (q (w 0x2dc6275884719e6 0xcbc44088031cb1 0x3b2c19d8fb316e2 0x3d2a197c22f10ce) (w 0xcbc45786df16e2 0x4ba197c22f10ce 0x10ac36fc8d91cd6 0x8bc19789a31132))) (q (q (w 0x2d0c57d8c3a9cb3 0x396430186050266 0xcbc4d188990b6a 0x2e0437e4c3b845e) (w 0x7042dd833b06ba 0x22bc1748da319f2 0x263430d8133165a 0x268c30186050c2e)) (q (w 0x19f449c82590cd6 0x220428e832f1132 0x2c7a37ec22f1876 0xde41ec80b511a6) (w 0x2d0c0948cf3025e 0x1214679837c816b 0x2d9c59640b5816a 0x188c05ac0b51eda)))))) (q (q (q (q (q (w 0xcbc44c89a30dfa 0x2262197c22f10ce 0x15bc158883315fa 0x204c1ec8c5b11a6) (w 0x125c5b8812f01e2 0x180c3028ecb0eb2 0x188447d88af165e 0x25844d489ad15ee)) (q (w 0x8bc433832f1186 0xfcc27c432f8a3a 0x4fc32146fd87d2 0x1d662b68c2e827f) (w 0x3249cc43108ed 0x22124d1cc3f075e 0xe5c0c34afd95ba 0x1ed44c58847029e))) (q (q (w 0x238417482fd160e 0x1e8c49887710c82 0x22442c8888b0f3e 0xe5e5ca881a830f) (w 0x1e7c0c389311641 0x22344488629072e 0x61e3018afd0902 0xfd20a4c3950291)) (q (w 0x2d344ee43978676 0x253c6fe4b21986e 0xdac17483310c82 0x1644590824b06da) (w 0x34d41b54b218c52 0x1a540d14b2d8f46 0x7410c8c9b05da 0x77c0ed8df30c8a)))) (q (q (q (w 0x1db452c86c31262 0x70412c8e270eee 0x39d42fc8c9a8433 0x740d186b10cfe) (w 0x1b0c4e681df03b6 0x9643bb876b14b2 0x16ec4eb41a38382 0x14f444982ed0346)) (q (w 0x8642cc83970882 0x96429e88930882 0x206c19c8a5a8347 0x7040d1853309f6) (w 0x31720d1c9ad1106 0x22345ca82198dce 0x7042b3881b0a76 0x26b44418a8310d2))) (q (q (w 0x14c426781a28673 0x70419d8a5b09f6 0x26b44418a8310d2 0x2cb20d1c567112e) (w 0x2c2470c824b0ebe 0x26a44468a051276 0x224c44381a3110a 0x2a0c43489ad1106)) (q (w 0xcbc2b388970ada 0x2c2456b87a68347 0x225c12c8dfd14b6 0x70444988870672) (w 0x18544468a8310d2 0x26b4441833b0c3a 0xce60d18af7110a 0x225c40d850f14b5))))) (q (q (q (q (w 0xcec19c88990d26 0x2bdc30a8885111a 0x21a40e081a30c3a 0x68e4d68a831106) (w 0x16ec0e08dd113f9 0x25fc1c78ece8673 0x336233fc6030c02 0x175416984ab0806)) (q (w 0x92c13380f10bae 0x20c52481f5025a 0x1ed42fb81b9038a 0x24ec6d286390aca) (w 0x221c41d867f1116 0x24c42dd86291126 0x1e8c3b887330f3e 0x15bc3118615111a))) (q (q (w 0x1e843ae833910d2 0xcec6fe87a714b2 0x19bc44286611132 0xb4e0d1866b112e) (w 0x5f425f81510955 0x37d435685f71d2e 0x18e420184430c7a 0x36944eb85d50d8a)) (q (w 0xbf417d87330eba 0x1e7c3d0876b05da 0x16ec6fe8e5307ea 0x221c0de8ee304b2) (w 0x37d20a8c11d1126 0x31f4221833d066a 0x1e8c4eb85d51bfa 0x15944e6875f0ed6)))) (q (q (q (w 0x16ec443893b02a2 0x31e20a8c2591116 0x1e443b9812d19be 0x21a40a8888d0222) (w 0x220c4ce83c30ade 0x19ac44b851d05a6 0x198444c866f110a 0xd409741518346)) (q (w 0x5f603e824b03ee 0x220a0d1cd1b17a5 0x24d45b281c1133a 0x19ac44b8af7110a) (w 0xb4e0a888910c4a 0x5f40f981911631 0x6e4169886900fa 0x28142c8893516ca))) (q (q (w 0x2244312866b112e 0x5f657b888502a2 0x187430184e91a55 0x5f60be88990cc2) (w 0x11cc097802f0149 0x21a412b87b500f2 0x21a2017c24b1cd2 0xbc44b82591f26)) (q (w 0x1ed42288b46805f 0x222c017812f00f2 0x133c448859101c6 0x1ed2169c151065e) (w 0x206c0c082ed82c2 0x336c58343398cd6 0x1bfc0b0835d0f6a 0xce427d86590f4e)))))))) (q (q (q (q (q (q (q (w 0x206c1978629067e 0xbe01782d3112e 0x26a45b1861715f9 0xbc3b988850cde) (w 0x247c4a78aa4805f 0x55c40d42d38c52 0x19bc59043398ff6 0xce432cc88508a3)) (q (w 0x225c03f80071cf2 0x22440be802f0ae6 0x3774017c32f02a2 0xcbc0c38d2a82fb) (w 0x61e0be8151005e 0x34ea19ccabf1bf9 0x24ec69846938c2a 0x2bf4446833b0206))) (q (q (w 0x180c23c84811106 0x5f40178d2b135a 0x61c44b866b1036 0xbb4442417d89f6) (w 0xbc0be8d290302 0x61c44b866b1036 0x31740ff8eaa805f 0x5f628e81c11866)) (q (w 0x225c59081571109 0x220c0be88691cd2 0x26b444c87fb1036 0x54444884e909d6) (w 0x388a0c0c52709f6 0x2234260851309ce 0x262c09441818302 0x220c5d98187827a)))) (q (q (q (w 0x2da448e41ff805e 0x1e343c4894d167a 0x2c1c0948b2501a6 0x185c5d981ff15fa) (w 0x18a427d802f1106 0x32f2176c1511122 0x19643148c17160e 0xbb427d81511122)) (q (w 0x196606f8b7085db 0x2232176c2ed1076 0x11a4711851102fa 0x54444885350836) (w 0x206c734886909f6 0x60417688970cd6 0x1a564d688828303 0xbb444b866b0302))) (q (q (w 0x2d8465b4181865e 0x224419785910302 0xe6a176c89702a2 0x14b4249840b07ae) (w 0x188430182ed099e 0x60401781510c4a 0x1ab6085878885db 0x26b4441850f02f9)) (q (w 0x22444d4888d065e 0x206c734886902a2 0x43c356417d85da 0x1ab649a8bf085db) (w 0xbb617684b5073a 0x2f2c61b81ff160d 0x2140448869087e 0x24d450289631276))))) (q (q (q (q (w 0x198444c82ed111a 0x19ac44b866f110a 0x2244017818102fa 0x15e40fa41ff82a2) (w 0x7044ee88690496 0x4b45d988830676 0x2d9449d81b903fe 0x2234502893512c6)) (q (w 0x2214330889905da 0x60433588970cde 0x5f40a88891005e 0x22140b2881a805f) (w 0x5f619d8d9282a3 0xa4c532847d1b29 0x7fe68488988303 0x1b2c636862f15b1))) (q (q (w 0x68a149c70d0e1e 0x1d8c52c81c117ea 0x65420341a397a6 0x39844c28a3e85db) (w 0xbb467a443f8382 0x10745e887a318fa 0x1dac3af83450682 0x2f2c6c98f1b0e9e)) (q (w 0x22444678c4b0a72 0x28145f581c10a06 0x220c446856d112e 0x18944c485ff0c06) (w 0x198c64889ad03fe 0x223c4348893110e 0x7fe4458899045e 0xbb619d81c114b5)))) (q (q (q (w 0x8bc44781ff02a1 0x222c5f381519132 0x267c106888283ff 0x2234287888b02a2) (w 0x225a0a8c81b03fe 0x22640a889471cda 0x8364a3889683ff 0x11f644c81511a02)) (q (w 0x61423e8d990419 0x22640a883bb03fe 0x7fe2ba8cf082a3 0x11fa106c5091035) (w 0x22140bb87d91b0a 0x54444686151922 0x1c07741519132 0x11fe12c89da88fb))) (q (q (w 0x18be52c875d10c9 0x22640a8822f111d 0x222c7a0869482a3 0x15d42b988690d2b) (w 0x1ac601787d90cde 0x225c4488b8f1865 0x544572888d0d62 0x15b434a46cb90d2)) (q (w 0x1f6433788690d96 0x1a56572888d005e 0x1a547468f8d1115 0x2b9444686b1112e) (w 0x9c40db469595ee 0x1d4c29f89628d63 0x14e43c68793139a 0x1b2e4d4888c8a7f)))))) (q (q (q (q (q (w 0x262a387c1631035 0x1c3c6db812f1bc2 0x15e45df88688e1f 0x164430a8623140a) (w 0x5446ff8891112e 0x1e2649985248eef 0x20ee3cc8dd50f19 0x2196448856d1115)) (q (w 0x10fe07f8503087d 0x22661a08345060d 0x1e8248fc44d1889 0x18be32b87a70c5e) (w 0x18fc65b87771515 0x221c27f85071bea 0x18a431783450682 0x2bfa3bbc89702a2))) (q (q (w 0x1d742af85f90902 0x1ddc64589850f42 0x185444b81c102a2 0x1fec69787d88eef) (w 0x1ddc26784d7153e 0x10fc3ec477782a2 0x1ddc4468aa30e1e 0x1b2a3bbc151112e)) (q (w 0x19b4655888b1546 0x3cca365c1510eee 0x325c1b9c91906e6 0x1d843a787371e5e) (w 0x140c792868b1706 0x224429c89a9111a 0x32ac312888b0ace 0x1b2c50285c50cda)))) (q (q (q (w 0x54444988870382 0x44454f87d88d17 0x80c0ac87fa8d97 0x220c365815f0fb2) (w 0x2192365c81b0d16 0x5445028aa31866 0x223431185030b9a 0x1a2c44186170d96)) (q (w 0x1b2c50088968d97 0xeb2345c68b1106 0x27344a682938526 0x1624043883c8d97) (w 0x1d4439987b51842 0x1e7c3d084530fb2 0x37ac688888b0e1e 0x223444185031546))) (q (q (w 0x16443148ba9133a 0x21a444885cd140a 0x3442387c1510d16 0x15e4445844d041a) (w 0x18a444885910e1e 0x836345886902a2 0x25d462484190925 0x2234551888b071e)) (q (w 0x281430086030c2a 0x1734106856f0c46 0x1a2c43481510c76 0x8347ca8896841b) (w 0x2472106c68b10d2 0x94c2ec432d865a 0x140c07f832c8bb3 0x2c6c1358b388d17))))) (q (q (q (q (w 0x83434a888e84d7 0x9b45c68c5e841b 0x1c3e09e898a8d2b 0x12dc263c4c70c25) (w 0x3352057c0ab015e 0xcec44c46138c32 0x1ed619d86568eef 0x35841c7860d1d9d)) (q (w 0x20f605f8abc8ff7 0x21961f985111111 0x157234ac6670d29 0x11e42fb84b3073a) (w 0x21a649f87b48abb 0xf72441c07f19c5 0xfa468748878722 0x7d435881f2911b))) (q (q (w 0xb4e28782d28d63 0x186414e81130599 0x1dc1d883de9123 0xa04338891087bf) (w 0x225e0718b2a9127 0xbc4428165111d 0x174a017c81b041a 0x19cc4d4488f9336)) (q (w 0xbc0ae87d89133 0xbe40d820d110a 0xe6a106c75117fd 0x2ac1bd47d9911a) (w 0x206e34983b509ee 0x11f2442c6710ec9 0xdc266447d801e 0x206c4be40378926)))) (q (q (q (w 0x2fc2266c4811a56 0x1bba19bc33715b6 0x190c28689010812 0x31f464586570c82) (w 0x1b5c348894d0f32 0x31c68249118c52 0xb6c1108efc9267 0x12e41ea8ccc8443)) (q (w 0x31440342db85c2 0x7c1c343d58fca 0x122e24584c2870f 0x130e2a98a8f06f1) (w 0x6c43bfc2df0efd 0x63443141b18986 0x21d463188f8831b 0x19a45338a608987))) (q (q (w 0x24ee77487ee90c7 0x24fe3e181611051 0x11f2502cf130a9d 0x120c24b849309c6) (w 0x34c07183f0947f 0x13742738e389493 0xd7410b864094b7 0x8f464542fb85f6)) (q (w 0x99c051423d923a 0xd761458a3884cf 0x3cd24e3c9c70319 0x3a4c0c64a3989d2) (w 0x2a2e0888c4094c3 0xc924e0cf3b1381 0x139c7a443259e76 0x2a7e3308cc4951f))))))) (q (q (q (q (q (w 0x1cfa307c0ed0c1d 0xd344314487890e 0x173e2e78e348e7f 0xf2431c4e11721) (w 0x1714740403d8516 0x268633389a095af 0x216257ec4151b1d 0x2241f1485981ca)) (q (w 0x2c6e2bf8bc295ff 0x2d724a8c4d712a1 0x359c3c14b2b83fa 0x3492596c37b06fa) (w 0xf5c29a4b398cd6 0xf5e33784eb1ea6 0x2a925a3c6690591 0x30740ed4b4d8c52))) (q (q (w 0x2576181895c96bb 0x2d86085810f0f0d 0x11ae230846b1d6d 0x1fdc00f801b10b5) (w 0x7047058a1d03ba 0x6e0cc85390516 0x180c5418afb10b1 0x216e44586210c0a)) (q (w 0x253436887b50391 0x1e3412782550086 0x301c4c38c370d5a 0x2dc42da8b9b11ce) (w 0x21340ea85bb01ca 0x23b433788b511d2 0x198447786290cd6 0xe5c45045b59116)))) (q (q (q (w 0x2dc405a8b9b133a 0x1984477884d01ca 0x19bc45a887304b2 0x222c2da866b11da) (w 0x16d442d867c8b6b 0x199459d45b59116 0x216e06b8d8c8ccb 0xda2445c5670a75)) (q (w 0x229a59dc3190cde 0x2da6457889b0d5a 0xe261e48389078d 0x3d2a5c0c0bb1065) (w 0x29645c081511816 0x245c19d8ceb0f4e 0xb8a5c7c4fb1cd2 0x149c1f18faf00ee))) (q (q (w 0xe744b785790a52 0x2bec31c84ab11de 0xafc14485f90bf6 0x5445c788fb01fe) (w 0x2964399875d1702 0x245c67587a70f42 0x2e0627d833b1cd2 0x22ba5c7c5730a75)) (q (w 0xcbc3f880ff133a 0x14347834b9191f6 0x1e8c626842d112a 0x27343af8a4d0ed6) (w 0x1fc473f85bb0ec2 0x243446f8913065e 0x1fc244ac8ef0746 0x225448b4bb3865e))))) (q (w 0x2e442bc856f0aea 0x39ea44ac8fb1102 0x10b254ec33b153a 0x21a2594c8fb1652) (w 0x1d8c3af8a590f46 0x8698676 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,92919001415813),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,454896551404675113),(19,62871669684270893469147278),(23,1474612),(24,8117414159882394960005),(27,5071152112789361013403091452731526),(30,108209781782894749682049028),(31,108202587359051218980012073),(32,1459210814321369092),(38,113263121064079),(39,1108003719927357575),(43,1333088032106160135),(46,10920927381589449711621),(54,21761550277852453192908804),(61,936859236700397701),(73,7268791877096472420489),(80,62871669742819887648219278),(83,1033125767164584837124),(86,436896996973273113),(87,74357276821027540949966995),(89,846763051743076492),(90,1049438229852528788),(92,1491011),(93,1396146124611641369),(94,968373436022988947),(101,1033125766064871882756),(102,196819359768623),(106,6678405983748827086872),(110,9445602257236074447005),(112,99516071157893),(121,2150098843603716468584700197396484),(124,1540278906215718937),(125,3579060201954503745577),(147,60150036978056947540492422),(153,14094540948),(154,309518561091926601535249137708),(156,1387199398966370324),(157,1008912431551160473),(159,14020088513049064087579),(161,11806208975237974040597),(164,125909182554260),(165,11363757328497979400217),(166,12886237208),(168,12080611380),(190,4169419075902132117542),(191,1153054011328667813),(192,4501446954581060010003),(193,139103322169492),(194,1139536063473451095),(195,86321931665460),(197,96718677764131257546350633),(198,1966243),(199,15369576611),(208,14020336229722482245697),(209,495451488509157417),(216,594281345004146879235148103814),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(223,28412966863738020437499911),(228,262460819745340580137078677510),(232,95668787273862),(233,100067236438150),(235,1072075721353374567144484126761),(242,10470162529),(243,279807395833728110513388732462),(253,307041168638452088749129302044),(255,139104395911337),(256,12819284141),(257,10537345174),(260,135802303979684),(261,1135030815585534115),(262,1878069771674361924),(263,102266259734690),(268,1724926489730007071),(269,11363685274753373192237),(270,1603336999258267693),(271,1396146124611723286),(272,105016045478050),(278,105563586043968),(279,2072801),(280,131957302001805),(282,869298644079050780),(283,139104731668649),(285,196819158556719),(286,210015110283311),(303,123615026459538941398024208),(305,277330607695589446404865884176),(306,8301904128514037399709),(307,62871005569953544237334664),(309,9445602261083559796881),(311,8892168410377017901201),(313,8194355942810861777645007886712854),(314,869296994543485073),(315,1085473625552068770),(322,9932873797),(329,4259929636046356571904250721163467710878253122),(335,11363649245956354228265),(349,15237506048676554334263),(354,4612194973017727877151),(355,104465886920854),(359,968378385771700374),(360,9076622340864584368191),(361,37783101282031965806452767),(362,307041168638461097597651427356),(363,1396149423549374502),(364,126035017979635242799349786),(365,9076847541189870796937),(366,548888),(367,80273342496881),(368,1108003719927685270),(369,815231805896556657),(370,1080994217999245484),(371,4612122897831369687071),(374,508958439301898281),(375,51177428023221085351112044226535464966),(377,309517049787010571166800003101),(378,11363649248705133297709),(381,114859759342613973703311405),(383,1026935627428962436),(386,1044949476249747465),(387,262462633392378466706752110620),(388,72543851193610551338541168),(393,1139514621721690274),(394,9445872504003666608328),(398,869298643609600157),(401,851279847053607069),(402,139103321989301),(404,13134536697924198768681),(405,7084410015749225414812),(406,4612109404625277739030),(407,15100747900),(411,4169419075902467743775),(412,196271215091774),(423,269902968640626434001976442908),(426,819740900598489142),(427,170982447652926),(430,4501428922590230265887),(439,80273342496835),(441,465523892125549896040162830812614827892740),(442,115465033783040500491018265),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(449,968383883329609862),(451,1459208065542299657),(452,99143871148959455724503044),(459,4612194960923435655216),(461,1026932878649892996),(463,508954591950872584),(464,487303126926402423054669378816728260526124),(467,1612342547567656967),(470,108210888628095210616373320),(474,14899929223),(475,114912388505734),(476,117661570228358),(479,1139523418888609949),(480,1657456611449118793),(481,15369576631),(482,1031423831812808851),(485,12101424440460393652249),(490,7895909108658213396501),(491,8597196163727020794013),(495,8449545648294411444359),(499,15053020595190753755202),(501,923326993851793540),(503,4612109404625479065625),(504,932334193106534532),(506,4612194960923569913904),(507,986377388634980484),(508,309521886228302930912385663017),(509,119860593524899),(515,59152937974807478921969944492704645156),(520,594278926303840326245927731336),(521,11363649242107862130708),(523,140750441807933),(525,140752589652175),(527,1657386792527716423),(529,196819158704207),(530,2150170653798176453410861072367660),(531,11363487112520941248532),(532,1860048774350102601),(533,16510427305),(534,62128715915337),(538,932341889620869256),(539,7181353014),(543,4169401057654660735001),(546,170159960956085300133604519592278347857964),(552,1013416027419975781),(555,2271892347914856037619194541916176),(565,8302016732800453058632),(574,810733705035423879),(575,34156213111191840087326761),(579,1108009218089869447),(581,9076816019291618295955),(588,864753256701173824),(591,1612349146114220115),(594,6936816843471500443858233213370372),(598,7933050320630171631750),(602,122060220711062),(605,1013428127551529110),(607,126035128804232467466305562),(609,732933046702085116059212627976),(611,9076816020391130185906),(612,197370525392990),(613,109958746734659),(614,122060556394658),(621,262472305979671133941301526556),(623,1153060607929073883),(626,9445872513898667016349),(630,1616840100485341206),(635,14899929238),(650,15034212566),(652,125357748822163),(653,125906229543045),(669,132506722246871),(671,14056914439506095644745),(674,13134644792563807584292),(676,1153060608197230773),(678,71637304308265030409142420),(686,13208976764344592089171),(688,2150098843603716459575852614696964),(689,3210048751039303434262),(699,8892235973167320187033),(702,13134644792563807461417),(707,1153060607593316540),(708,12618009843414642122777),(709,1387177408666705956),(710,508965587604021296),(719,277331515939669825596911108140),(720,1085487370991116421),(723,1085493417432424617),(727,9335097462319832735945),(728,684627416702812257),(729,1080994217999302828),(730,1013419877589385268),(731,1135037413527748780),(736,508954591950872624),(741,16040706222),(743,563012080190808117),(748,13577312604387119833129),(749,140752789995574),(758,609123930057148817379181649993),(766,140750441807935),(772,1139542662422372509),(775,127558718234757),(777,999917328870596761),(791,549499631839928358),(792,210013029621815),(793,262470492037476336092465086468),(796,1612350795582988361),(812,123705931047065),(818,1139543212715417788),(820,869299743725289634),(826,1463706163987136516),(827,4612122897830362996761),(828,1769950938648330244),(829,1787965337157812228),(830,140749636436121),(831,9298271534214339633353),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,77682782100701645718757512),(836,15385147558008749203476),(837,4612122915424159850521),(838,140750910718006),(839,9076811512392852299911),(840,3547445),(841,14899929286),(842,9335137994714264248482),(843,3350793),(844,12987016787982040137801),(845,12617996332615759765525),(846,109957672927297),(847,76171182117838041390915780),(851,3514649),(852,3547417),(853,3219739),(854,563012082606850113),(856,574473094121388434720839237764),(857,210014908981327),(858,92919001432209),(859,34156213124698791014170662),(862,3449129),(863,3481897),(864,118210789040263),(865,3547433),(866,1769972931565568044),(867,13577312605488510918735),(868,1783483730447679532),(869,562165247730158332890473501265652242513986),(870,1819512527466643500),(871,1842030525603495980),(872,210014103412795),(874,4169387529263458361375),(876,125908846542981),(877,3121461),(879,76169706148595573382611068),(880,14056905428455328612372),(881,1400645875143065608),(883,3137847),(886,33249076024613202901123094),(887,14942340130748496445506),(888,138546787393561),(889,1139534413736353968),(891,188022595969097),(894,1135030266232430748),(895,3547457),(896,1107986125593821247),(897,8043721778971679006760),(898,3252549),(899,105563317608512),(900,3318085),(903,86321931657268),(904,3318087),(907,3449161),(908,3481929),(909,1183218267803351392377040497438962868150270796260387946534),(911,1878068121400131634),(912,1896082519909613618),(913,14610298737421724516418),(914,140750373781558),(915,1927607717301207090),(916,110513066672275),(917,123158187737113),(919,34155733495852522185310281),(921,3449175),(923,3514711),(925,80273342496875),(926,864795044384989340),(927,8449478085502700003490),(930,2892105),(932,3514721),(933,1026900988382969956),(936,3416421),(937,3449189),(938,3481957),(940,125908041670854),(942,3449191),(943,3481959),(946,140753663434957),(947,2271899778577775274351287710793772),(948,900800198816596040),(952,3481969),(953,10268885125),(955,32038858784290777862602780),(956,1860053722890649650),(957,864771401797632064),(958,1134987379439861884),(959,131951194325124),(960,963850593599782998),(961,819735405523927094),(962,684627416702812184),(963,1008886589873487968),(964,37783433305411993916276796),(965,657604719426961424),(967,89464237222577360865640473),(968,118210922987667),(971,1335320),(973,3137845),(974,55313964661118766353457176),(983,16174997673),(984,7933045808234115694745),(986,1720442135247331383),(989,118209782161543),(990,131948912320577),(996,10920927390935567114248),(1001,8117382633035467374724),(1004,8412724226537056411780),(1007,4612235513113841639501),(1008,1032535088169139764695795048484),(1014,1013431976714641553),(1018,13221699717),(1019,11400542731354994188292),(1021,9298240002967956168852),(1024,139104731668681),(1025,1134992872366907445),(1031,14020592917858610585653),(1034,125908511432852),(1035,10939998260),(1037,999917325649092740),(1041,80273342496798),(1047,11806425149670295044137),(1050,633895426261130433643538620578),(1052,1603336997244936233),(1053,1715931934858985494),(1054,14430011413),(1056,85768417058844),(1058,51177427936563469212387987540404125700),(1059,123708212748441),(1060,51177427936563469212387987541813526534),(1061,15237433991081509568534),(1063,1540278906014343187),(1065,1540278906215669779),(1067,132506252140713),(1068,8412661163496614076548),(1069,14765236371),(1070,1108009217821368518),(1071,124828343131207705188556870),(1072,1031421083033845924),(1073,1153060608466002139),(1074,123709756727496),(1076,1616852743728062486),(1079,262472608284849956900842233900),(1080,1085493419378811016),(1085,481940690163900457),(1086,1711436585126060123),(1089,7785431311701242953865),(1090,132506252320961),(1091,936859236700323973),(1092,122060220776648),(1093,132506520920279),(1094,15034212557),(1095,1616854396015837264),(1096,118209782268051),(1097,8892402629996791210129),(1098,9298172440721838374935),(1099,115458989695109),(1100,1135039062526845120),(1102,1044928025571156005),(1103,7268841412844082880644),(1109,1711436585125765173),(1113,4612194980714644938793),(1119,210015110439006),(1123,30528587007536722740682793),(1125,1724912745834758166),(1127,77380587633869427754893516),(1129,1049454175321366676),(1130,1657386792661942317),(1131,99516809379987),(1132,109963310866579),(1134,756688860038086696),(1136,111225787599526599590420497),(1141,12101519029247312207942),(1147,940945655644529074519124312141),(1152,1819512527936544812),(1156,125908846616709),(1160,6267574085787558647063809985314860),(1162,196820836663334),(1164,1540282755446358089),(1165,846776247090651269),(1166,210015110283326),(1167,34155733495852521245671432),(1168,4612167959117216260137),(1169,34156213174253781957345348),(1170,869294245831483545),(1171,3383639),(1172,7379206589574336405571),(1173,3468379739161714933768),(1174,3383607),(1175,1720443783642275871),(1176,3416445),(1177,14499438108649850052614),(1178,1616860993286873153),(1179,51509734935509093791522631834990166022),(1180,8855446084306689687696),(1181,131951596798017),(1182,110512261243030),(1183,123154966773825),(1184,1544786353395785750),(1185,1540282755446104086),(1186,16846127252),(1187,62128917241929),(1188,1396149973036736534),(1189,391851654179627039),(1190,3383679),(1191,3137917),(1192,37782510923154717831061533),(1193,24025899075),(1194,115462211010693),(1195,115462211281029),(1196,3121521),(1197,37783433377478385121067088),(1198,11363757328498918924313),(1199,7268773853901534412840),(1200,141295566454848),(1201,196819964174406),(1202,120960373399705),(1203,3121473),(1204,1153060609605869629),(1205,4058738611461351424073),(1206,8855256863844919222326),(1207,17181515945),(1208,1049444273005002792),(1209,1049422282772512792),(1210,8707894651363880632489),(1211,250083535267882063511752671273),(1212,1612349146315546697),(1213,14094852763866106617878),(1214,14765711508),(1215,123709152665801),(1216,16980025501),(1217,1720442134173589559),(1218,170981642190886),(1219,37783433377478384651042854),(1220,17181843657),(1221,84122639171612),(1222,135802303979668),(1223,477901076671890490673880834183),(1224,112713432014996),(1225,1153054008711545001),(1226,633901471333153050184327233708),(1227,1153054010859290825),(1228,1724940787072729168),(1229,3023207),(1230,1900727),(1231,13490380969),(1232,76473450466229845700911272),(1233,8043748802220925706402),(1234,1080948033208582196),(1235,262470492037476332793191841836),(1236,2097367),(1237,140750910832712),(1238,2097335),(1239,103366241001619),(1240,12617949331),(1241,896315842521899142),(1242,3137879),(1243,465523892125557326400555437718122614956036),(1244,1612349146516873289),(1245,9445872497404247769250),(1246,139102315061396),(1247,132506520838327),(1248,139101174407316),(1249,3416373),(1250,76471310414191377426645016),(1251,139103590449315),(1252,1153060607592603709),(1253,1540298698364862486),(1254,3383655),(1255,2941285),(1256,864776900563443776),(1257,999917327058518166),(1258,30528070485189111212056617),(1259,13577312605486631624745),(1260,4612194985664729186352),(1261,4169459608299785142320),(1262,563012082606784560),(1263,123155772080193),(1264,968358042658701342),(1265,689133764974657566),(1266,968374537145335958),(1267,103366241173637),(1268,1153060605781213341),(1269,1715904446934171668),(1270,3121509),(1271,1391681012522254396),(1272,37783433282875301464145940),(1273,1711436584387518493),(1274,110511187476625),(1275,117654254436417),(1276,122060220588185),(1277,37782326356633689086378022),(1278,1396151622304153638),(1279,1337602078234935316),(1280,16174817463),(1281,92919269892229),(1282,8707908163813708087502),(1283,1044961022799585444),(1284,37783433282875301464260644),(1285,1540282755445891091),(1286,83569393803288),(1287,15237433991082717667369),(1288,4501428926438655279142),(1289,1540278906215882774),(1290,1085491220019945617),(1291,37783433377471237355864141),(1292,1661854653530554376),(1293,1878069772278267964),(1294,1387141674270367780),(1295,11990861078954968186946),(1296,1603349094557589540),(1297,100617461989524),(1298,1540284404713799750),(1299,1396149973036736550),(1300,8412706204991989809284),(1301,1724931989905834064),(1302,4612194980714175078429),(1303,28412966863738020437475350),(1304,4058738588918745473062),(1305,1396151622304178214),(1306,110513066680473),(1307,208915598639164),(1308,139103053660256),(1309,4612122897831168360479),(1310,1085473625350619293),(1311,986396082614501511),(1312,8855464076159572877366),(1313,633901471333153050184327495884),(1314,10469777473),(1315,28412966809694825110355993),(1316,932334193576419462),(1317,105559626350617),(1318,3514697),(1319,24181209932205710035435528),(1320,8855464086055177527368),(1321,12101455965657785245721),(1322,14020088513049064480837),(1323,103366375415972),(1324,3547447),(1325,1013431426019033128),(1326,30528587007531224846876694),(1327,99136086609449551411879961),(1328,127556302217379),(1329,12101573072442572193860),(1330,1396163716931960851),(1331,869298644079460514),(1332,309519165702432890982991708228),(1333,123155503644737),(1334,3726548577903312142344),(1335,103366375415941),(1336,99517749108884),(1337,1860038327513047062),(1338,900799097895395409),(1339,109957672927257),(1340,1906761925468508367274303178326035),(1341,105563586043929),(1342,210013029646387),(1343,47832447000583),(1344,140752589668509),(1345,17181745321),(1346,100061396803607),(1347,11437373169107630104601),(1348,14093623317),(1349,824242854582845526),(1350,100059920719926),(1351,1153045214564819145),(1352,131948912042039),(1353,4612100397425888780319),(1354,10920927384338228887560),(1355,7674638263315883761806),(1356,126035128835757662777286697),(1357,110511455936645),(1358,33248965312629611237400598),(1359,139103590686868),(1360,16979828883),(1361,563010433071112265),(1362,14020088513050473963612),(1363,14020088513050473570349),(1364,4612077876679644028959),(1365,110512261243028),(1366,7084252354570109820981),(1367,563012083076808752),(1368,4501514520122959978537),(1369,26296424243129542303227924),(1370,14765162565),(1371,366468034729754582889110405137),(1372,123151745294361),(1373,1008859098927800343),(1374,14430011540),(1375,3137893),(1376,7600959387707968512150),(1377,11437373174605322559519),(1378,767595366621231942009599991839),(1379,10920801280799883444249),(1380,70126147137333933349601433),(1381,1108003168359571608),(1382,118209647943827),(1383,196819964026950),(1384,1860047125082587158),(1385,9445602264933125603473),(1386,1026924081684324520),(1387,53881908879382),(1388,210014909112414),(1389,3137895),(1390,16510623937),(1391,135256105353441),(1392,12886466733),(1393,117657945956485),(1394,15101255873),(1395,1607853794636169276),(1396,118210789040275),(1397,135254360244374),(1398,76170591758966841065111705),(1399,15101075639),(1400,16510656713),(1401,864738961506115607),(1402,4095582550115855319084),(1403,15571099841),(1404,1107994922022486151),(1405,99517749076101),(1406,8892375591354717569198),(1407,8560226109437932544153),(1408,4169459615997574561840),(1409,563012082606669862),(1410,824258248953725061),(1411,810733703222796349),(1412,2535581006945081567480293695553577),(1413,34156249986663390040768556),(1414,139103322128580),(1415,563012082606768166),(1416,99517748945029),(1417,1720443782971187231),(1418,15643230826159879274527),(1419,110512261275801),(1420,4169459615997775708196),(1421,14020390286112150470763),(1422,196820836687942),(1423,99517749035161),(1424,1153027615868461157),(1425,1153054010859249871),(1426,14020088513050473963580),(1427,14647106643980540108804),(1428,1135024762163961929),(1429,1135012671898640540),(1430,64985740238497216365363254),(1431,16577142917),(1432,1612350795784314959),(1433,103366241173657),(1434,140750441799847),(1435,140753999110345),(1436,132506252443793),(1437,1013416031782609053),(1438,11208433799),(1439,9445872513900143747260),(1440,1080981571735781447),(1441,115461875736729),(1442,563012082137169968),(1443,74356059173768746019111074),(1444,118210654806169),(1445,1013430327111630998),(1446,1711436585461653596),(1447,9445818439364641202338),(1448,1153054008711487661),(1449,1080925489058996247),(1450,1080963973643952151),(1451,1612349145577234470),(1452,963878634367688837),(1453,4612100397426224365599),(1454,767612286896954306927079505956),(1455,210014103363639),(1456,8265109703064537825376),(1457,117659959222405),(1458,196819964174374),(1459,116010624778388),(1460,76170739215810441159163958),(1461,14094924861596077269086),(1462,135804451463325),(1463,202317723697200),(1464,1013398987137556628),(1465,1612344197774909478),(1466,4612077876679308206102),(1467,9076662876011016405140),(1468,9113718503640625643673),(1469,9298239956233342033961),(1470,8855337954475728314409),(1471,104465887043719),(1472,623989790105194014825804914713),(1473,3726665689087957319702),(1474,1837510434241421316),(1475,1711436585126076507),(1476,139103322128532),(1477,140752589652063),(1478,1139516821281816738),(1479,132506252402889),(1481,210015110414398),(1482,1720443782971269151),(1483,936859236566106183),(1484,9297978754048064987190),(1485,9298059818841827450941),(1486,1135007169977704471),(1487,963869838073323654),(1488,1720443782971244575),(1489,104465887043734),(1490,17181769943),(1491,17181769911),(1492,1900759),(1493,16175079625),(1494,100062068129817),(1495,633901773896658357116427010258),(1496,26296424243129542303277076),(1497,138553565610008),(1498,115462211051653),(1499,10920981420936351916049),(1500,1153060608666992797),(1501,12617949337),(1502,1153060609606516893),(1503,14056927951404959309865),(1504,1153060605781254312),(1506,77380587620358628872519861),(1507,262463237744544753136515039236),(1508,106115489988671),(1509,1612350795784052777),(1510,123314603042287727034376258),(1511,626470203840285498541820240044),(1512,13577312605488041173069),(1513,1612349146516611113),(1514,14094280846850437333102),(1515,1080973868241920017),(1516,8412530502476195242009),(1517,1396163717401862163),(1518,105557411749943),(1519,120960373399709),(1520,139102315258013),(1521,1612342547366469673),(1522,1720435537305067551),(1523,14430052521),(1524,7674777890300112208007),(1525,139102315454665),(1526,120960373399685),(1527,4612122903329062166566),(1528,196820165500998),(1529,981897982156210240),(1531,11437373169107428777991),(1532,85768416772121),(1533,10469777433),(1534,15237433991081509568537),(1535,1603350194404761668),(1536,1603420021110743107),(1537,85768416755737),(1538,208924121587772),(1539,1711436585461653564),(1540,208915598762076),(1541,123709488013469),(1542,1711436584052031547),(1543,14362091615),(1544,14094969864054763257903),(1545,2804229396311583113222),(1546,135254830145559),(1547,1720443783441031223),(1548,549499634457174063),(1549,1544773159256252454),(1551,14905446628856040955950),(1552,195720318328900),(1553,16980517089),(1554,25636462686),(1555,63472786966907651102848931733105393708),(1556,8892199942172083364002),(1557,12101424440460527869977),(1558,14020088513049668231213),(1560,1333088032240345093),(1561,563012082607046697),(1562,12885696537),(1563,563012082606768176),(1564,11437229051169768464409),(1566,995374690807808016),(1569,117654254436377),(1570,29319919527915765965029384),(1571,968389382095954055),(1572,76171440408285519812329668),(1573,1860048774819668009),(1574,12101519016052702519301),(1575,106115154485405),(1576,10920801284648174125081),(1577,2398346975800010866710),(1578,4612172462718655627300),(1579,13208868674100882423846),(1580,1400688210098970655),(1581,1026936177184374916),(1582,1396163716931960863),(1584,138546787393631),(1586,1153060605781098653),(1587,16980517079),(1588,2941239),(1589,14942340134597927993410),(1591,1139534413736353961),(1592,16174997697),(1593,7895895594564756512854),(1594,869294244891959444),(1595,815249400767201437),(1597,1080983771162443888),(1598,210014103625815),(1599,5387097861545668648985),(1600,1868003),(1601,1044949476249747589),(1602,13154820243),(1603,1135042362135544000),(1604,999917328266616967),(1605,210015110414430),(1606,16980517096),(1607,963817602948472855),(1608,16980558017),(1609,1108003169030340694),(1610,127558114255005),(1611,13134644785966536564809),(1612,1261090910469521416),(1613,1396151622304153647),(1614,421967748591690496340042742049644080152580),(1615,16980517065),(1616,936845489248256133),(1617,14020088513050138124341),(1618,7895967656007152246870),(1619,6198795139233184546856),(1620,16175136961),(1621,16174883009),(1622,122060220809414),(1623,1022641842617888116285437976646),(1624,10268770437),(1625,13490135173),(1626,1153045214095073481),(1627,563012083076792400),(1628,495449840583925815),(1629,16980558049),(1631,110513066549381),(1632,9335178533710866424028),(1633,16980385975),(1635,9445872513900143747292),(1636,99516071092357),(1637,118209782161556),(1639,9664208921),(1640,9076622340863711936647),(1641,12886081561),(1643,4612122919272450531357),(1644,262472003526792244406432153644),(1646,16980558065),(1648,7342560826347343609896),(1650,7084207323526202138649),(1651,9076766473647127969926),(1652,1013429776952729733),(1654,118207768756359),(1655,9076667379610442629270),(1656,139104396050647),(1657,10268868743),(1658,262470492037476332793527459884),(1659,34714098371530974360876913147404806476809793323014),(1660,8412530547011919970436),(1661,7464206541237011115812727172841516),(1662,11363757328498919055401),(1663,140753999110373),(1664,139104731668709),(1665,140748763349032),(1667,1657421977235603564),(1668,16980304065),(1669,4058725100662469214230),(1670,1607818055877165076),(1672,549501284194697296),(1673,14765711556),(1674,15369429161),(1675,125908847050953),(1676,1855527031841275912),(1678,9335133483415370596380),(1679,195720318328868),(1680,132506252460233),(1681,3969679664935280474793129573946818688950059052),(1683,4612194980714980483113),(1684,123709958095041),(1685,14765670533),(1686,887312492832915590),(1687,120960708747417),(1689,226506643906596),(1691,1153060607929049303),(1692,16175112375),(1693,135254830145734),(1694,139104395649193),(1695,14093875475599671697463),(1696,123160269398222),(1697,9445818456959444811977),(1698,120959769223301),(1699,120960708944025),(1700,36875853429412795251048468),(1701,74357203052068943492169878),(1702,125908847091913),(1703,16510755041),(1704,1603336997177827369),(1705,72846230258488446756913284),(1706,9076811512392852299977),(1707,8560050433308336906277),(1708,1108007568822427798),(1709,1153060609606557853),(1710,8855419053362740609158),(1711,8412679160296561352741),(1712,125908175888532),(1713,1139548160517439645),(1714,14430027926),(1716,2924853),(1717,16577495188),(1718,1139543212245459092),(1719,139102650605716),(1720,1616828004045307942),(1721,70126147096801536703266948),(1722,125907571515539),(1723,110511187476615),(1724,110513200767111),(1725,1387141674270367764),(1726,60452489775872341657567364),(1727,8818588620008420090052),(1728,905320293467455641),(1729,139102315061401),(1730,139102650605721),(1731,8892375592454497796232),(1732,1112516666678911140),(1733,125908846977172),(1736,125907571474579),(1737,508962289538809894),(1739,92369446510632),(1740,9335165022911514181800),(1741,2097363),(1742,1396151622304153622),(1743,1396151622304178198),(1744,11437373174605322559513),(1745,1135039063399170237),(1747,100617461989533),(1748,9664471105),(1749,10201342017),(1750,30528587007530124731269128),(1751,981897982155882520),(1752,1013429776953188487),(1753,135802840621203),(1754,14020088513049064284205),(1756,8855450585157538005193),(1757,3579060199205053571094),(1758,10920963408737201324040),(1759,2941237),(1760,2150150844642001512495151921020932),(1761,1153045214564778183),(1762,16980123831),(1763,1044915386892451926),(1764,1031424932129742981),(1765,16321605477540953281576964),(1766,163284859502630),(1767,67073900716079),(1769,15238406781245405315094),(1771,968389931113570457),(1772,1400686561704026167),(1773,16980517047),(1774,120959769190533),(1775,16980443361),(1777,210021687181425),(1778,127555496870041),(1779,11437373172956055117849),(1780,100066027905078),(1781,1720443784515035223),(1782,10920927384338698674184),(1783,11363649245956488470569),(1784,10268860552),(1785,1711436585126035507),(1786,309519165997544756919495245870),(1787,135252682399907),(1788,1396149973036736553),(1789,8597128604234179584148),(1790,210015110438974),(1791,15369691337),(1792,196825936961637),(1793,17181745353),(1794,17181843685),(1795,16175112385),(1796,454893802491346985),(1797,1337624618357661737),(1798,14765301893),(1799,51177427936563469212387985891740778502),(1800,8560226109437932413073),(1801,1477228511902638148),(1802,12101455965657785245703),(1803,71335183677961894102401192),(1804,1612349144436236329),(1805,15385134050510213890067),(1806,900773258164101192),(1807,76167972019532010070442038),(1808,118209782161544),(1810,100617461989529),(1812,819738705199775877),(1813,14765711493),(1814,139103322169477),(1815,4612194980714309394473),(1816,1860038328989589566),(1817,262463237560108839246212947972),(1819,10268868631),(1820,981897982156013608),(1821,657599221734318105),(1822,6198808639032118452264),(1823,702640711069302809),(1824,815247201408360596),(1825,195719848296484),(1826,92919001415825),(1827,684626312559845400),(1828,68010268698575899948548112),(1829,1031427681043259561),(1830,70126147051756743531069572),(1831,596741507091464576815783280772),(1832,1657386790648414255),(1834,14094753691269427855407),(1835,1873531533537984534),(1837,10939277337),(1838,1107986125795016852),(1839,210563859267622),(1841,657599221734318145),(1842,2150170652891482066175843270770732),(1843,16175136993),(1844,16175079593),(1846,16980517033),(1847,13577312605488510509093),(1848,32039855025575894636969988),(1849,1031448023216332969),(1850,1612350795582726191),(1851,139103322054825),(1854,8560253131035562279046),(1855,1612350795784314953),(1857,2150158273491163044391430960373764),(1858,1112516666678870180),(1859,7932987261437885997188),(1860,195724143591525),(1861,74356280534697629862477956),(1862,123708548587689),(1863,4169356017811304136712),(1864,16510656681),(1866,140748830572616),(1868,197369921257534),(1869,2292174748148336360236650099695622),(1870,486444288784637993),(1871,28319895082056840074959483716985512445332152270854),(1872,1932095923027591238),(1873,1860087259002028119),(1874,1049438776252465206),(1875,1049438775446929462),(1876,140753999012041),(1878,1139543209761308724),(1879,8560320698774204096645),(1880,227061969952881),(1881,689132111680225296),(1882,227056735207462),(1883,981897982156275784),(1884,125351037247553),(1885,1008892084880941081),(1886,227057339318366),(1887,3579060203603771187241),(1888,140753595400246),(1889,4169387533111883374633),(1890,10920801280799883444231),(1891,16980386007),(1892,68010121075103512023670824),(1894,4169356009563759222815),(1896,8301854543281893408822),(1897,18777495611114828371331422552001462316),(1898,11363433067675876753413),(1899,12617996332616565047303),(1900,85772108308545),(1901,13208377711367587029033),(1902,14094924823110485524518),(1903,124809201172684),(1904,8855198339041673674776),(1906,139104731594977),(1907,1010196854899879905402200621122),(1908,131948912058393),(1909,125351036985369),(1910,77380587588826833874542796),(1911,1008906376451637273),(1912,131948912320537),(1913,123151744999449),(1914,92365486620697),(1915,135256105328833),(1916,1044961022799741061),(1917,139103053307932),(1919,864791190523265049),(1920,4612194960923569913897),(1921,13577312605488510771273),(1922,139103053660188),(1924,100061934182454),(1925,1387141674538803220),(1926,15032918041),(1927,702645111263600664),(1928,105563317608472),(1929,125908712800453),(1930,963853893275656326),(1931,85766269272089),(1932,105564055805977),(1934,1540282755714834454),(1935,188022595969046),(1936,1396146124611772457),(1937,864776900563443736),(1938,13208323668172058583081),(1939,124825317378752370132221993),(1940,14765744324),(1941,16980336836),(1942,1080948033208762480),(1943,13134536697924534214661),(1944,11474329707649832394781),(1947,77380587593335930254500013),(1948,7084369465202650300469),(1950,391851654179528729),(1951,83568722632727),(1952,391853303446970393),(1953,132506520658103),(1954,9445746397716005118153),(1955,6641530511650326749316),(1958,13245154096577637564447),(1959,911191574073109562025365282864),(1960,65894242622850078675615876),(1961,123709152592029),(1962,229259248238693),(1963,9335137974922786513058),(1964,92365486825512),(1965,123151745540183),(1966,968389382028697748),(1967,227060359241822),(1968,5838921759),(1969,123151745474615),(1970,1612334301029261353),(1971,210014304952407),(1972,1365185175439622160390),(1973,99143871148963304418385990),(1975,65894242622850079749456006),(1976,10920981434130827100196),(1977,1860034479759302687),(1978,1008868445381124169),(1979,900825486174380096),(1980,83567246024728),(1981,3210062261838185570326),(1982,1044949476249731207),(1983,1026882844159041609),(1984,1540282755445891079),(1985,24026939459),(1986,1860047125082218503),(1987,123151745278007),(1988,1080987062314393673),(1989,1724939136999809097),(1991,8855337980865685413952),(1992,1860020734655897641),(1994,16174817449),(1995,3726548576804404535316),(1996,37783101282014371338551316),(1997,4612194980714644938788),(1998,14429757573),(1999,121509860581509),(2000,16175112417),(2001,1108009218089869462),(2002,1085491220154384591),(2003,120410617389204),(2004,120960373203097),(2005,262469585527588075255755751428),(2006,123709957996701),(2007,14765432979),(2008,139104395911369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17540c8824b03dd 0x1d443b88407880e 0x17d415f86e50dd2 0xcec5af87b503ce) (w 0x5442758bde9723 0x29640b48da11026 0x1e9c63e8b9082a3 0x157c73a81b902a2)) (q (w 0x243429c8ad710d2 0x230c301867f115e 0x15e4746842b133a 0x245c2dd8b2911de) (w 0x237c1978e690fe2 0x54644a88fb1102 0x258a203c1e7080d 0x32b4078839d10d2))) (q (q (w 0x16ec30a8b81096e 0x22562408e69122e 0x34ac27581571025 0x14744b088330902) (w 0xe7474384b89653 0x13ec29383370926 0x20cc5948c5b1036 0x219c2408895115e)) (q (w 0x258473489170856 0x15bc486851d1352 0x22040a886150c46 0x57441941519766) (w 0x2ca619788958fe2 0x68a5c0c67f15e1 0x16ec31741a38b76 0x2b9447d4b918382)))) (q (q (q (w 0x230c19787f11e82 0x230a5d9c1511652 0xf25e1cb2915ca 0x1b944e18413018e) (w 0x2fd6374875f0d7e 0x25843104c1d8582 0x70462e8832985f 0x2f0e5e188fb02a2)) (q (w 0x380c48b8bcb1219 0x2ca44b081511756 0x1d7c5d988ef0a3a 0x26b20a8cbc30dd2) (w 0x5444578b2912c2 0x26b445741518a3a 0x19d633a83889653 0x345a5d9c4eb1a89))) (q (q (w 0x25ea5e1c48309ba 0x96c0364c3b8ab6 0x1a12036c1dd03b6 0x18444ab41db832e) (w 0x33cc3be4afb95f6 0x1df261fc729197e 0x2592620c10f0216 0x241262fc48309ba)) (q (w 0x2aac36f4c6382a2 0xe0449546df81ca 0x23ec64288330a0a 0x33244778c410efa) (w 0x4bc61f80f100aa 0x318c072812919e6 0x43c6bb45058dbe 0x279614a89e48dbf))))) (q (q (q (q (w 0xac4174819118a9 0x4ba61fc591055e 0x140c11e4c5581be 0x37c4028877e98db) (w 0x188a63cc12d1536 0x1c240204cad9ad6 0x6f42af40418d9a 0x2e1c5e647098b7e)) (q (w 0x140c1f74b878b22 0x9be13c826e997b 0xf9213cc66b1351 0x2140934cc58102) (w 0xa455e41278766 0x35cc0158a06999b 0x13b45f14a078c1a 0x13b67bd85f90bf6))) (q (q (w 0x1d0e3a185f31435 0x3eb429784cf0341 0x1494201863e8343 0x16642ec440389aa) (w 0x286e02381d28bb3 0x268a026c43b0099 0x30a41b543fb87f6 0x9da614c66d06d2)) (q (w 0x31bc56ac69515aa 0x2b52379c31b0de6 0x19f256ac27d0636 0x2144379813b0cce) (w 0x9f441a89948de7 0x14646524835862e 0x20d42b580e5025e 0xdac59a82490aee)))) (q (q (q (w 0x1bcc428899314ce 0x19c409d424984fa 0x1b0c5ae42498492 0xba0ddc1bb14b2) (w 0xc6c017457794ce 0x264e2028a54906b 0x121e243868f0025 0x1fc2002cc310009)) (q (w 0x2c7456c468f8de2 0x20c4655882494ab 0x2c7650088ec94cf 0x382412584170035) (w 0xba5aec873166b 0x15d45ae867d8cfa 0x19b4312856711ce 0x2c764768b1d1142))) (q (q (w 0x25bc4858b3510fd 0x1c6a5aeccab1c06 0x373c12582170b36 0x38240e08e9d0036) (w 0xb7438dc6290516 0x19bc481890f023a 0x22b45ae8663122e 0x24bc4184c6f9956)) (q (w 0x22b44f9878d129a 0x335406f881099ab 0x240c637887f1556 0x2d7433189170cde) (w 0x31be58e8cab115a 0x21fc0e08a3b1061 0x335a66ac28b162e 0x140c66a88111522)))))) (q (q (q (q (q (w 0x31bc4858dff11f2 0x19bc3318903122e 0x2c7465588ad16ba 0x380c33789029523) (w 0x2aac47c8cf912a2 0x32ac068810b0532 0x1dfc4d28cf292a3 0xbc65f8cab12a2)) (q (w 0xba418c8811068e 0x22b45dd802f1956 0x2f124a8c02f1956 0x324418d86630a92) (w 0x25464a88a66934b 0x269448b8075025a 0x2c746558a91005e 0x3444a8812894cf))) (q (q (w 0x245c65f8a670efe 0x32ac548802f134a 0xd340e84951963a 0x1dfc14e82cb059a) (w 0x32ac30b893d0ee6 0x26964a88b1d1af2 0x1dfc03f8f2d025d 0x35e465589a50212)) (q (w 0x240a4a8c951163a 0x280457789a59de2 0x2a460b5881094cf 0x25445008a670fdd) (w 0x224c0ad87be94cf 0x23942dc88850b6e 0x23bc29c86770dda 0x21cc5e088e70382)))) (q (q (q (w 0x26ac2ba85670a1e 0x228441280f70c4a 0x2d4461483310fc6 0x2b541b640f78cda) (w 0x32ac07b431b8636 0x3dc655884c81ef 0x37fc5ec887e81ef 0x1622376c49d17ce)) (q (w 0x3d84418455b8ab6 0x20c2376c6ed11f2 0xf5c40889ab82a6 0x19bc31086250c06) (w 0x1fbc45686ed1206 0xbc53380f711da 0xe3c58640f792a2 0x257475481510c06))) (q (q (w 0x1b945fa89c31216 0x3fc14581c10582 0x3dc76088110fde 0x3a3443f866f12a2) (w 0x2fd448543d791da 0x118c63d82c11786 0x13ac29a841b0382 0x2bbc456828b01fe)) (q (w 0x25443f780f707ae 0x23b4746887f0cde 0x13742738c7a87af 0xc22376c66f196a) (w 0x32d429885350a22 0x19bc1eb88f90dda 0x18c131430991da 0x1fbc18489a480c7))))) (q (q (q (q (w 0x35c3bf430992a2 0x3a44aa43d781d2 0x25560ac88308ddb 0x70460e4a679022) (w 0x2c76655830895ab 0x85c79082d700c5 0x2fd400d81dd0afe 0x66474e8e091c16)) (q (w 0x18fa031c1c10516 0x2fd46fc42d78dc2 0x5ac40246e18516 0x2f0658e8a7696bb) (w 0x179c2f784331d6d 0x1a542d184e109e2 0x19b40c285671342 0x30e44124433909a))) (q (q (w 0x239c14581c117ea 0x15d42b388a110e6 0x3dc4718ba51402 0x36d22f7c3090cda) (w 0x1f8a34accfd0db6 0x25445e0884d9956 0x56c41249a18612 0x20142758a150f7e)) (q (w 0xb0437289c312ba 0x3fc21988ef0382 0x239473488730516 0x25444d0884d163a) (w 0x21342f780f70612 0x1a3458e89510612 0x3de184866d163a 0x2ea184c5ff1ab5)))) (q (q (q (w 0x17be412843398b2 0x1f42346cd7b1145 0x2b74481435d86ba 0x26861458ad4909b) (w 0x1dfa252c0210949 0x285665f8acd0dbe 0x2af2566c3b107b5 0x12243d84ad59a5a)) (q (w 0x24f43b9877f053a 0x386a244c1110dbe 0x44c3bf46df851e 0x13ac42d47b1822a) (w 0x2b76084877e927b 0x25fa20cc4190b6d 0xebc42e45b78902 0x21765a7802e875f))) (q (q (w 0x2c760238045058d 0x44c5748fa31345 0x14446a14ae98c32 0x2f06627802e969f) (w 0x4d25fac5050fe1 0x1bd41a4413589aa 0x59440e43498d8a 0x30763308d368deb)) (q (w 0x2072627c5f51945 0x13bc3294c5982ba 0x194e7bc87ce89df 0x31be40581571055) (w 0x542627cc4f0549 0x2bbc4604c7b845e 0x6644e187e0996b 0x1f842678a988fc3))))))) (q (q (q (q (q (q (w 0x335677488c0997f 0xba66dcf5910d9 0x1a7445a4bd997b2 0xbac19a897699bf) (w 0x27dc45b4977851a 0x22dc69388fa99c7 0x34160b2883299d7 0x33cc084807905bd)) (q (w 0x343e06f8129025e 0x126a68dc1591025 0x3e7c695495f92be 0x1dec06b8c5a9a4b) (w 0x13f478e4d319a4a 0xbc0758c749a6b 0x34966928c5a98eb 0x12a269bc2f91af5))) (q (q (w 0x1e221d2c105074a 0xb7a315c4d10c56 0x1e266b78aa101d2 0x367a6b3caf711e1) (w 0x13ec078865b0dce 0x196e19d84b30972 0x20220ebc28b03ad 0x8746914d779b0a)) (q (w 0x6ec5fb82ee843b 0xadc05c8a590d22 0xba177c1990516 0x2d641cd4ad595aa) (w 0x4bc44b8c4096b3 0x346c240820301be 0x3c417048979066 0x346e2418fa697ef)))) (q (q (q (w 0xba157c2af005d 0x288465140e581ca 0x12046c18a449443 0x118c22c8bf29a47) (w 0x323e07f8c8e97e7 0x118c22c8db11edd 0x36160068f5088c7 0x2d9a6c6ce3d1101)) (q (w 0x2fb65f680ed1c1a 0x363e62d861119f1 0x123e308848f0a99 0x15364038169116d) (w 0x365643681690ff1 0x201a6c6cd8d10d9 0x2526d2c8b705fa 0x256051809f0446))) (q (q (w 0x2022111c0131ab9 0x13ec3494d5d9de6 0x88e00b82229b6b 0x17ec2f98dd9057d) (w 0xbcc5a642bf8676 0x1f2a179c629164a 0x3ac0174bd797ae 0x36160098d849b6f)) (q (w 0x1a9e37586a70249 0x24b4209811f0581 0x2a5435d86b91386 0x88a54ac0690516) (w 0x2ea6e8c4e109e2 0x202a6eac7a714b2 0x1b6c3224de182d6 0x201c583859112ba))))) (q (q (q (q (w 0x23ec47c88b711e6 0x37646cf46458542 0x24c46034b078c52 0x376607b88b49b3f) (w 0x1a443aa87991441 0x288617c82a30dba 0x383632086db1af5 0x383270dc4eb0ffd)) (q (w 0x318a706c0c50606 0x86c32046f18de2 0x94319421b8602 0x150426984d90c67) (w 0x14e45a68b311842 0x231468a88e714a2 0x1e7c498875111d2 0x18a456c87a10eba))) (q (q (w 0xbca711c4fb11da 0x18a42dd8b311832 0x38d63378a829c4f 0x22d271ec5cf116a) (w 0x1f8c312866f02d2 0x239c2b78e3d0b6a 0x231471188a11c4e 0x1d743cf893111d2)) (q (w 0x23b43148ad90f42 0x107c3194e2389f6 0x2fc4610854109a6 0x239c5288539169a) (w 0x3a4447688e9118a 0x14442898eb707fa 0x1dc471188e30c2a 0x1e8c3a889310eba)))) (q (q (q (w 0x18a456c879f0f42 0xff627d88ed100a 0xe3c68b860d12e9 0x328c321858f099e) (w 0x18a456c879f1262 0xbc4568f391136 0x107e7468e731a2a 0x226c45382fd180d)) (q (w 0x22fa319c579133a 0x3a34319878d129a 0x13ec0a883fd083e 0x18ce4ce88ac883f) (w 0x5441fe8579083e 0x388e4a78c06883f 0x26743fe4e3d917e 0x5441fe8579083e))) (q (q (w 0x394e2e7802e883f 0x301c45d867f0855 0x22fc181879f1262 0x3a340178e530ffe) (w 0x108c1794e5382a2 0x306468889310eba 0x14e42c8879f0f42 0x1ffc45d85bb117e)) (q (w 0x18a415b80b9117a 0x10ac30189649cb3 0x1f3c71387e49cc3 0xadc05c87eb0fd2) (w 0x1dc7d7878a9c4f 0xe741f18c83010e 0x153407f82bf0956 0x24c42dd8e2702e6)))))) (q (q (q (q (q (w 0x1e843ae87330f3e 0x396473086291306 0x39cc5f385290a4e 0x15e427d8e5312de) (w 0x107c0a883fd1d1a 0x28dc0a282a4857f 0x1fba17ec2fd0516 0x25bc29381691cc2)) (q (w 0x1a4449882fd005e 0x204460b87a70f3e 0x3a3420f82bf1182 0xafe0a884fb07fa) (w 0x25bc63c852915fd 0x23b42bc87ef1dc2 0xafc07b88c11dd2 0x267c33f88a685fb))) (q (q (w 0x1e7c4988c070856 0x13ec56c815105fa 0xff60a8862905fa 0x34543cf8d9f11cd) (w 0xff427d88a1117e 0x1f6a1fec2fd02a2 0x2da220fc7e3133e 0x267c29483e3073a)) (q (w 0x15e44b78e7300ee 0x239c5288f548a9b 0x22fc68a8a570f3e 0xd4c27d854d1142) (w 0xba448d89af05c6 0xff417c802f057e 0x22d21fec2fd02a2 0x226a132c8a104ca)))) (q (q (q (w 0x15e4746854d933a 0xafc0c683fd04ca 0x22ac0cf804084cb 0x347c60c8d111842) (w 0x2a9c3a885bb0b22 0x22fc3cf89310c52 0x31e429483e28083 0x15e43ee8e950112)) (q (w 0x2ec40f419f9d1a 0x296413282bf033e 0x54474688bf0f4e 0x13ec02082fd09f6) (w 0x22f413282fd02a2 0x644104419f9d1a 0x164471e8d1f05d2 0xbc73986231176))) (q (q (w 0x22fc3cf8751033e 0x15e417e815109f6 0x22744ee419f9d1a 0xcec2c8817d1a3e) (w 0x5f645f879f0ea2 0x25bc311852716d9 0x67c2e78579005e 0x99417e82bf02a2)) (q (w 0x188c0f58266833f 0xdf42358207012e 0x2fb4720860316ce 0x13ac0758bdf1a36) (w 0x5cc01787bf11b2 0x99415f818d0b9e 0x25e17e8151033e 0x19bc5908a8311cd))))) (q (q (q (q (w 0x67c04b80eb916a 0x3aa04bc2fd02a2 0x25c3f185b50b9e 0x54417e8265033e) (w 0x2fac4674097845e 0x39a404b419f9a2e 0x1c441098900812f 0xeb46fe8d1f0baa)) (q (w 0x108c4a687530ee2 0x256c3c687930f2a 0x16ec49a8539169a 0x542103c6290b22) (w 0x8bc47688b50b9e 0x15bc2da8e6915ee 0x2012132cd151142 0x574412426782d2))) (q (q (w 0x23b40a880eb057f 0x722075ce69045e 0x93c12a894d0da2 0x2c3c61b80430f1a) (w 0x173c17c86ad1946 0x18a42dd8451116a 0xcbc47688e714a2 0x1f8c2da8e6904ca)) (q (w 0x3ae0ea88e901d6 0xf8422083811245 0x101a127c08915fe 0x5f424f850b1972) (w 0x30645b281b90a72 0x1e7c3a889351662 0x16ec3da87a30ee2 0x93c3ed87e50c52)))) (q (q (q (w 0x1644356839d0d26 0x267c16e85790a72 0x28d4017417d8b76 0x229c3f485cf04ab) (w 0x25c075817d133e 0x1734075863b1702 0x5f46ef8c6282fb 0x5f607585790a3a)) (q (w 0x2d7c4c9821319b1 0x308468f85d5117e 0x1d44498876b0f46 0x2fc43ad89cd0ebe) (w 0x164460c824f073a 0x19fc45b88bb0a72 0x26743118ba91136 0x16ec73b89610c52))) (q (q (w 0x5f445e87dd0c4a 0x3a342bc851d0b9a 0x23020bec2dd01d6 0x2b0c12a42139cd2) (w 0x20c458987a714b2 0x26745d488ad11f2 0x39dc0a88e690af2 0x39a43f7424f81d6)) (q (w 0x3a340be8213049e 0x1374794417d81d6 0x93e33084de8427 0x95626684dd1345) (w 0x229a132c0d911ad 0xff648582fd8b9e 0x108e70685911175 0xd5e05d834706ad)))))))) (q (q (q (q (q (q (q (w 0x14ec4bf818d04a9 0x207212ac4810d26 0x5a4403446b933e 0x29640ae846b1b42) (w 0x15e412a81a10f32 0x1374111845909d6 0x33d20d0c02f09ce 0x142c55985990b2e)) (q (w 0x394c18180c51c1a 0x22dc44d88c10ffe 0x5f401781a1117a 0x15e412a899f0172) (w 0x3a34314863b012e 0x88c20e84eb01d6 0x7d20d0c4e709ba 0x89c04a81d3050e))) (q (q (w 0x34b413283cf1656 0x2bec4d983f1092e 0x267c74685790342 0x1164275818d0c76) (w 0x88c21d80eb0762 0x1ffa04ac4e709ba 0x68644d88c10846 0x19120e9c1730f6d)) (q (w 0x29640e9828b1b42 0x68417c8a370f32 0x38fa0e9c6290c76 0x30fc45d428782d2) (w 0xbc14c82871182 0x1dc24883f103a6 0xf6c3ac8c83010e 0x6344cf857907c6)))) (q (q (q (w 0x33143bf41d3899e 0xec404a8485091a 0x1374111845903a6 0x5f474684eb09ce) (w 0x25c075857904aa 0x345c14381a0812b 0x1dfc7d78485005e 0x18a4040808700ee)) (q (w 0x6861d58e9a810f 0x345c1f2848508c5 0xa1a0e9c38f1786 0x2d7c20342878fda) (w 0x25343a987710372 0x1e343c987951076 0x14342858c1905e6 0x396407f85bb0a72))) (q (q (w 0x226c46087ff1176 0x74c14388bd116e 0x9544cf80b9010e 0x3a340c686290af2) (w 0xa1e2bc8c94810f 0x2fcc49183810425 0x164429c8fad0882 0xbce46088bb0b76)) (q (w 0x270c4988cf707dd 0x2c1c37280c10b8a 0x23e407f8da11566 0xcec17c8629121e) (w 0x3e6a1e7c5cf0516 0x22b45878c371aae 0xbcc17c83fd079e 0x1dc0e98287005e))))) (q (q (q (q (w 0x2ecc42d877f0076 0x3a340c68095010e 0x9544cf80b902fa 0x39a404b80eb0af2) (w 0x3d146a18222810f 0x1984274824f151e 0x25c28e808718c6 0x112c365408781d6)) (q (w 0x1644552895b0f1a 0x25631485390b76 0x135428f888f0525 0x14e445f86b3012a) (w 0x2562dd85910c52 0x17540c8824b1b01 0x1e8c3a887711a3e 0x6e458140978f3e))) (q (q (w 0x15e46c081f30496 0x7047b840eb8112 0x93e301862283e7 0x9561c7856d1959) (w 0x21aa143c4f51a89 0xc640174293935a 0x385c0bf855085e7 0x5fe67f85670c02)) (q (w 0xa4a18cc0091c51 0x26a443a88191ec2 0x124a1e7c66d0527 0x3c4c24943fd85fe) (w 0x370c349440794b6 0xebe30a83ae8847 0x340a1f6c3ed1dd9 0x21ac40c866f1ec2)))) (q (q (q (w 0x28ac45f443b95de 0x16442cb8f6a88d7 0x6b418b82ac891b 0x137e5dd802e835b) (w 0x37c2268ca7025d 0x1f5c3fc87b308d6 0x57c0ac81630a12 0xf3c43f84cf1032)) (q (w 0x257a28fc43b10ee 0x216c77a87d701be 0x365c21d88770a3e 0x2d3228fc43b10ee) (w 0xfb204ac095129e 0x37545f2453b89c2 0x147c68488808c8b 0x1c467898d128d97))) (q (q (w 0x251c439478b9ba2 0x21fc79583ed071e 0x21cc6cd8bea87db 0x37441f68e39128e) (w 0x10ec43b83cf10fe 0x220436588750cc6 0x345c46743ed8a3e 0x220431085ff0c06)) (q (w 0x20ee43f894710e6 0x21cc24883d9025d 0x5ac3eb8625128e 0xfa441d84f50ff2) (w 0x21d41e7887f07da 0x198c21d88770d96 0x1eca435c51f1102 0xec41ee870302de)))))) (q (q (q (q (q (w 0x5be1f988dd00ea 0x21ac0b78d6b1921 0x13d43fc816b0fae 0x21fc4a388731076) (w 0x198c21d8877079e 0x147c44086cb10ea 0xba0b7c3ed07d2 0x31c09243cf93ce)) (q (w 0x3d5c1b4405f80be 0x39bc2a043ed86d6 0x328404743f38b2a 0x1241db408f8146) (w 0x1340488a97013a 0xf9477c8ce0813b 0x124c242860d07b6 0x346c764443b871e))) (q (q (w 0x13ac06f83950a5e 0x1ecc3fc87d7108e 0x21dc0b0815702ba 0x16561c78ac88a3f) (w 0x1fe2365c62d0dbd 0x1c0e43684eb02ae 0x2064240816f092a 0x55c0b7886c8f67)) (q (w 0x20643d980df0ff2 0x1fe6605802e8f67 0x18ec6c682f91b6d 0x16ec43f483b90da) (w 0x223e2898fa490d7 0x12b244ec16f19b5 0x184c4e984b500a6 0x15cc33944ad8222)))) (q (q (q (w 0x233e5d1802e8c27 0x33e214cc299005d 0x2fb45b386230a96 0x125430886030936) (w 0x29bc01748d7805e 0x19962d4866491bb 0xba48dc1031ef5 0x249401741a5834a)) (q (w 0xab6156802e924b 0xba158c2b1005d 0xc5c017430b8616 0xace159802e862f) (w 0x3ba15ac2b5005d 0x39c01740ef8542 0x346068802e81cf 0xba06cc0d9005d))) (q (q (w 0x6a401740ed81da 0xa5614a802e8353 0xba14bc297005d 0x6ac01743118622) (w 0x6ce15081b28357 0xba0dbc2a1036d 0x25940174327864e 0x257e52b802e929f)) (q (w 0xba343c687005d 0x288c01743238646 0x15262a4802e92cb 0xba4e9cb51005d) (w 0x2d2401749e79686 0x28ae538802e9447 0xba189c313005d 0x2b4c0174a359622))))) (q (q (q (q (w 0x295e5f0802e94a3 0xba52dcb05005d 0x1f4c0174a6f978a 0x29c65cf802e8fa7) (w 0xba167c2cf005d 0x1ca401745198a32 0x255e4ab802e8e53 0xba11ac235005d)) (q (w 0x2dfc0174a8f98ee 0x2a96696802e952f 0xba05ec0bd005d 0x2c7c01749c19382) (w 0x2b261508d729587 0xba569cd47005d 0x369c01743c5878a 0x2bfe6f2802e95f7))) (q (q (w 0xba09dc13b005d 0x236401740e181c2 0x26ce4d9802e91b3 0xba104c209005d) (w 0xa8439e4b059b92 0x2c4672e802e8e7b 0x393a06ac0d5005d 0x392c0174b138542)) (q (w 0x26364c6802e963f 0xba4d7c9af005d 0xc9401749819302 0x2d0e1508d98864b) (w 0xba5a4ceaf005d 0x27140174b339666 0xcae150832a938b 0xba5a8cb79005d)))) (q (q (q (w 0xa846a9460f8c1e 0x2de61508f4696db 0xba304c609005d 0x3ebc017485990b2) (w 0xb8e171802e96ff 0xba5c0cdfb005d 0x32140174b9f99f2 0x26c64d8802e9747)) (q (w 0xba05ac0b5005d 0xa8458d473f8e7e 0x2dde5bb802e9637 0x1ac20d8c1b1005d) (w 0xa8451f46b18542 0x11f6150847c947f 0xba28dc51b005d 0x2cec0174bb398be))) (q (q (w 0x27964f2802e9677 0x281a282c505005d 0x2d9c0174a078542 0x2eee664802e96cf) (w 0xba5e2ce25005d 0xc6c0174be197ea 0x285650a802e8637 0xba5f2cc29005d)) (q (w 0x92401746f38de6 0x2f9e1508e4c8493 0xba5f9cd8f005d 0x2fb4017448f891e) (w 0x2f7e5ef802e97db 0x5fa132c265005d 0x6b4017417f8542 0x6b61508594805f))))))) (q (q (q (q (q (q (w 0xeb2150c66f0a65 0xaaa1d6c5390b76 0x13cc11145338326 0x3c84079459589c6) (w 0x772079c28b0582 0x209a5fac5bb1b9a 0xd0449b4c0b9872 0x302e4968c0a926f)) (q (w 0x3b52353c6a70581 0xd5c4134c29818e 0xc841ea82a49873 0xd040794c3f85d2) (w 0x3ce0cb8193144e 0x16ec0e083310c5d 0x289c6838366944f 0x17c461f864d0b1e))) (q (q (w 0x1ba43af87710abe 0x30e447d866301e6 0x232447a85ff0b76 0x157e0e0828b023a) (w 0x2f346fa84d512b5 0x13fc28386cf134e 0x18bc6e789850682 0x23c431485bb01e6)) (q (w 0x23d4331866f11f6 0x13fe0c981c11192 0xcc461f8dfd11f5 0x2b1c125836b06da) (w 0x1ba452c86bf0f4e 0x47446488f501e6 0x15b447181c10516 0x357c2af84ff0c3e)))) (q (q (q (w 0x302c35c44ff83aa 0x13fc70388f88a0f 0x314227fc1d51abe 0x70414580f70a0e) (w 0xf54153450789fe 0xa2c08e85ff1ab6 0x198c31084ff0cc6 0xf5461c88fa87ab)) (q (w 0x3cc62843d58a0e 0x1b5c36e892d0d7e 0x141e70188f289ff 0x1e022afc22f11f5) (w 0x4a416380d3167a 0x2bbc4784a279516 0x302e30882ae979b 0x36e20a5cd690295))) (q (q (w 0x131409b445988b2 0x6c43068d60826f 0xf6c1f280491366 0x1b8c16041b19746) (w 0x1b8e2818eb4898b 0x15862b08ec50d01 0x26ce180819d1f35 0x313a36cc0e30db1)) (q (w 0xdea61fc9c31262 0x118c1ed847d0052 0xe3c0e98d8b090a 0x2ba20e9cbc31a2e) (w 0x1dfa574c0150b6e 0x12046238e2b171e 0xdc00b4ae995d2 0x3bc25d84b5002a))))) (q (q (q (q (w 0x12042ff8d2b16f2 0xfec25c40378b6e 0x355424381171f46 0x12ec5a58012822f) (w 0x185408b43fb8766 0x16dc5748481022f 0x144401b8d58890f 0x2dfc05584bb002e)) (q (w 0xde24385b7001e 0x124c1bc810f07f5 0x4746ee80d30f2e 0x45a1fdc5b70902) (w 0x12041fd803701ae 0x120424a85b715d2 0x45e07b88c0806f 0x139c26e83af0445))) (q (q (w 0x22e401bcb8f006e 0xfee30282b0875f 0x121e28483471b25 0x36f225ac473011d) (w 0x15a42a744bb8326 0x6ca1c6c38d0b4a 0x153c24b80350456 0x137630086031d0a)) (q (w 0x23e20d1c33b0345 0x1696330866b19d6 0x4ba2dbc1c117dd 0x2ba607283c5194a) (w 0x3944c68b810c45 0x39415786111ac2 0x3840ac89e29697 0x33cc6be4b7f8252)))) (q (q (q (w 0x19bc4788b7f0732 0x2ba407289e70cfa 0x33ca574c2f3100e 0x146c3c08b7f81ca) (w 0x2d2c5748611090a 0x220c0974ae9916e 0x3945748d751ac2 0x3b0c47c4ae990a2)) (q (w 0xb9c47d8c911686 0x14241a388750382 0x2d2e0b187c09687 0x2d0e5a18b8f8106) (w 0x18a447c8b9110e9 0x359c1978fa10ade 0x228c1a38b4311e2 0x4a40978a8b13c6))) (q (q (w 0xf924f1cae9116e 0x15522d0c5690b42 0x256c097858f0056 0x18a42dd88f1089a) (w 0x238c47d866f11f2 0x2bc464886211dee 0x133c24b86030c1a 0x22dc4f186d90732)) (q (w 0x188c336857a8aab 0x256e24b86030c42 0x209a4f1c3fb0c41 0xa241584ae982c2) (w 0x1ae44968a3313fa 0x96c2624b4383be 0x3c40e088f90516 0x4a44518fa113c6)))))) (q (q (q (q (q (w 0x2ba445b8bcd0cde 0x1f463988750f82 0x23c402a80290056 0x2adc3e044c58012) (w 0x19ac4d64ab79c8a 0x201c27788fa95d3 0x13be17482f705f2 0x2f344b285a51359)) (q (w 0x1314479802b0052 0x32c403e88750a3a 0x15412b8b4297df 0x31cc3e0802b0052) (w 0x2fbc45181c10012 0x26658807d10ea 0xa4004895b116d 0x131403f807d005a))) (q (q (w 0x20e2004c51d1962 0x1afc3aa81dd003e 0x13bc6f786dd0fee 0x13160e08e9d0b1e) (w 0x169426289ad1145 0xd4c47988751abe 0x238435a87c0898b 0x2adc05f8c3f0eda)) (q (w 0x2a2c47d82f90b22 0x4740be80091986 0x23e2277ce6911f2 0x13bc4518e690b9e) (w 0x131647984c5065e 0xcbc0728b711b49 0x2ada277c35310a2 0x23e4277832f01ca)))) (q (q (q (w 0x23cc08e817d1cd2 0x2fcc5a8862289df 0x13bc05ac0e5016a 0x1316262800910a2) (w 0x2d2277ce231bf9 0x23ec59088f90492 0x23cc0048851064a 0x2cd443a40b58cde)) (q (w 0x23e4228832e8493 0x23cc05a82491cd2 0x22dc5e688a30cde 0x209a05ac51d098a) (w 0xc963178249868e 0x2f3445181c10c52 0xcbc2dd88750a3a 0x131605a8fa111f2))) (q (q (w 0x18bc2fa8d711229 0x23e42dd85a58676 0x26b445181c11f42 0x18bc3af89148d6b) (w 0x28cc2dd87f78dd2 0x1ad443a48e18676 0xcec31746b5916e 0x1c3c588495b8382)) (q (w 0x2ade45b82f91b4a 0x2adc1fa833f104d 0x256c4518a8b0c2e 0x23e431482590b76) (w 0x1ad4330866b11f6 0x2443a84c5116e 0x32943434009816a 0x180447d85cf078a))))) (q (q (q (q (w 0x188c45188b70cc2 0x345447c8d670c4a 0x2d40048e690ade 0x280c62d40098a3a) (w 0x27dc47840b581be 0x131645b83c58012 0x18944f1860311a5 0x32da343c0e50c42)) (q (w 0x238c403844d09ae 0x24478842b01be 0x131433688f90b22 0x1ad674888f30c42) (w 0x113465b82851245 0x16442dd842b11c6 0x23cc29c8f9511f2 0x2447886b51d22))) (q (q (w 0xa162628c93098a 0x92c4f48159100d 0x238c2dd844d13b6 0x244788c0f12de) (w 0x13143318827068e 0x1ad614286171146 0x1ad635a8e6d11f1 0x23ca501cf950989)) (q (w 0x23ec2628b211506 0x1ad650188f90d6a 0x209a501cb630ee5 0x2a2e00488f1171e) (w 0x2cf40fa827b1695 0x280c5458df10f02 0x23c435a861b104e 0xa1430b84c50012)))) (q (q (q (w 0x23cc2d1817e83eb 0x21d43798df91e62 0x276a0bfc66303ea 0x96e2dd845304b6) (w 0x104c41c80230079 0x262c46b40238516 0x2447884cf09ae 0x3944e0403d83ea)) (q (w 0x19f2142c3c5116e 0x303c45f44c583ea 0x23c4321878d129a 0x23ec314803d0012) (w 0x131433688f9050a 0xf645b84df05d2 0x289c3464285878a 0x23cc2aa80bf01c6))) (q (q (w 0x21d46fe857d0662 0x23ca262c3c503ea 0x189445185670e36 0x131447c866d1402) (w 0x1e4c348894d0ea6 0xc0c4f987990f1a 0x2447888c911ea 0x22dc14281f510ea)) (q (w 0xcc41f644c5878a 0x228c331885102fe 0x22dc26288fb1b8a 0x1fdc6fc417f878a) (w 0x16ec12483ed8382 0x228c0bf88f90493 0x21d426288fb1b8a 0xa141e288b703ea))))))))) (q (q (q (q (q (q (q (q (w 0xa5c13b836c82ff 0x1316336892505e6 0x77c1988f910d71 0x1f04186806706d2) (w 0x2144125828104ee 0xb9c47d42818382 0x704262828113d2 0x19b451e88a3104e)) (q (w 0x23c442888f901ee 0x22dc0fa88750012 0xa060bf8807078a 0x9260fa88750492) (w 0x201c1e280df0aa9 0x303c619417f82fe 0x24478817f11e6 0x324c0fa828110ea))) (q (q (w 0x261e288b70c2e 0x2445182490509 0x5fe2b683e48013 0xe3c6ba818f1106) (w 0x1ff418188ae83eb 0xa0620684f88493 0x118c140856d0359 0x63c6ba848303ea)) (q (w 0xa16301842a835b 0x63c4418c550359 0x320d6c2851aea 0x1c244224285885e) (w 0xa940c981970bf2 0x934728430d8556 0x103c2178d84878b 0xe3c2b8897507c2)))) (q (q (q (w 0x63c44184830c1a 0xa12231c1f51aea 0x18341f08ac90b5e 0x220c1c781ad0ada) (w 0x35d4241818f03ea 0x39412a41ad88c6 0x2fa411141ad835a 0xe3c5e184e71b62)) (q (w 0x35d43bf80751a2e 0x2fa20fac1ad176a 0x27d423b425588ba 0x1dfc0fa842f00a2) (w 0x345c2068bb51aea 0x15b41f04051835a 0x35d43bf807500a2 0x5fc1c781ad176a))) (q (q (w 0xe3c6ba877f00ea 0xdea028c1ad176a 0x5fe1f283db00ea 0xdfc1f0808916d9) (w 0x279c6ba818f06f6 0x15a40d68bb5071e 0x178c589428580a2 0x188a217c5a712de)) (q (w 0x5fc4f3842f09ba 0x6b40c78d75176a 0x15a403a83e100a6 0x146142838f00a2) (w 0x13e476f85a31409 0x25d42ee896e80a7 0x1804578417f871e 0x3584014808b02fe))))) (q (q (q (q (w 0x11c422d80530906 0xf841ed840d08da 0x22e2b48051071e 0x2040148a071ac1) (w 0x17745d2417f871e 0xa401a83e50aae 0x206c40a8569071e 0x188a014c815031e)) (q (w 0x22c01484af0ad2 0x19ac26e8b368053 0x15a41c783bb010e 0x168c32f85e4806b) (w 0xf4c21c80350dfa 0x22c0148e7d0772 0x13e2014c569071e 0x183403b838d10e2))) (q (q (w 0x28fc6b08d6d17ce 0xe3c014800708fa 0x3ba014c56900a2 0x126c30684851df2) (w 0x1441c780290926 0x361c00940298ad2 0x2b241be838d00ee 0x242442d860d0906)) (q (w 0x15a41c7818f0926 0x116c1ef40358052 0x12146c28ac906fa 0x22e2b4838f031e) (w 0x6b6009845b1599 0xa162a785dd1311 0x35c1bd837f07b6 0x6b40c7808b1ac2)))) (q (q (q (w 0xa401a84f309c6 0x1682045c38f0ad2 0xd4271808b02fe 0xa62b4838f0052) (w 0x36140d68b4907e1 0x26446b08d1b0c1a 0x2e8c2b4818f1b6e 0x14a01ac38f0052)) (q (w 0xdf41ed849308da 0x63c1bd83eb07e2 0xe3c0148ba30ad2 0x11947be4035806a) (w 0x18344ab4053835a 0x14c01a408b9692 0x15a4014808b071e 0x2a1464788a2806b))) (q (q (w 0x15a4300862280a7 0xd41fb8f7d050a 0x63c0148ba30116 0x3612014c569071e) (w 0x162201ac4850906 0x140c07f8bfd1876 0x17a2045c94d124e 0x35c6c8417f8b92)) (q (w 0x1c6038825481af 0x6b6493894d12f5 0x1a440e181bd1c1d 0x190c3ad87990aca) (w 0xc0c2dd86290d12 0x273456784a284ab 0x14042de83a9124e 0x249c281897a850b)))))) (q (q (q (q (q (w 0x16ec0d6438d929a 0x1d9471c41ad8a06 0x13ac6ca43b99646 0x227443b8837099a) (w 0x1ecc3eb43d382de 0xf4e44e887707a6 0x101c2bd866b0771 0x12041e985130a22)) (q (w 0x188c44e8877006e 0x1e6455343b98c2a 0xf4e31486911222 0x58443c8e7f1c91) (w 0x2e543d0875d0a3e 0x1984335888110fe 0x21d40b7886d0a62 0xf7e40c851d0772))) (q (q (w 0x20641ef816f0e05 0x101e44e887687bf 0x8bc20343df87be 0x14a42b6843a880f) (w 0x227443b82930a4e 0x20ec55a440d87be 0x21fc2938e3d17fe 0x21ac645879f0ea2)) (q (w 0x21dc149866b02de 0x22041ef84fb113a 0x10b4439416f880e 0x21fc0b78879081a) (w 0x227443b82930cd6 0xee443a83df09f6 0x10e02181c882df 0xe82149c4430ba5)))) (q (q (q (w 0x378c2ae43a18476 0xd9a1dcc5bb0be6 0x17fc31042018402 0x9c04c820e87bf) (w 0x1584366402787d2 0xcda04cc2b70172 0x2a7421644078a1e 0x2e12206c0ff0b76)) (q (w 0x150400f85930d0a 0x13245f8442f8a86 0x27344a68edc8873 0x107c0b7443b8b76) (w 0x5bc226841e88c7 0x14242c88c331a22 0x19bc33687e70fde 0xadc3f489ad0c52))) (q (q (w 0x107e6e287f10fa2 0x22ac558844b0889 0x11163148d110c7e 0x2baa232caf10fc5) (w 0x251c04e87e50f62 0x1f9c30b84650776 0x163c11981af0fde 0x1ea413a8091088a)) (q (w 0x1fbc68a816f04b6 0x8443f587d505ba 0x1e7c4988cd70f9e 0x1fc43f38509123a) (w 0x335c3e7831d1e86 0x1cfc57787e70a12 0xd2c1a68331083e 0x1fc43e887d50cd2))))) (q (q (q (q (w 0x2a24321409d9b8a 0x84658f816e835f 0x65c1868bc7074d 0xaac2fc828d051e) (w 0x181c326430d854a 0x168c2b3865f0aa2 0x130c0918868863b 0x10ec4ad86b9122a)) (q (w 0x243f288f90b76 0x5ba091c1d50676 0x5ac403434b9cda 0x2144632434d91e2) (w 0xf7c32743a78cc6 0xe9c1a643df8cc6 0x338c11780090fca 0xd3411788f0869b))) (q (q (w 0xe9e0d58860869b 0x233a20fc9990cad 0x154221dca971e2a 0x4dc05e44778ade) (w 0x2a941bc82f30616 0x3945118ad3102e 0x4de0fb816e817b 0xdb20d5c1ab02dd)) (q (w 0xac20fbc67104da 0x2f5a068c0d10532 0x19a4167426d94ea 0xb3e333831a8533) (w 0x2f8a18dc6151d21 0x2dfc05e448398d2 0x223449c83dc817b 0x1fd451144a38962)))) (q (q (q (w 0x12e205ec009017a 0x43c09580491816 0x12c65338902895f 0x20ac162c1c10589) (w 0x1316748816e8987 0xaba264c2951665 0x1274679812914e2 0xac3bf44dd817a)) (q (w 0x229226fccf3025e 0x2f4280c8291ec2 0x1274394811a8a3f 0x2aac6798129017a) (w 0x3c4c23080a08a53 0x2b0c0da84970266 0x294412380e11766 0x5405b857704ea))) (q (q (w 0x2f424e811b14e2 0x1374185831705e6 0x232050c12919e6 0x2de0978bbb19e6) (w 0x2da050c5290142 0x9c11140b78a52 0x2fcc3e981490a56 0x4bc5d9807900de)) (q (w 0xd8c338818d016e 0xc2c18b82f30142 0x46a013c52909ba 0x4a405e849d11b2) (w 0x9e294802719e6 0x1be013813b0cf9 0x2282050c0270a3d 0x26c48f8eb3058a))))))) (q (q (q (q (q (q (w 0x1ca45d1808d0702 0x235c1718055099e 0x5bc679812f1406 0x28460785050276) (w 0x20d401380bd093a 0x19b4258408d89ba 0x9c26e82f3011a 0x42426f402780de)) (q (w 0x19a45e288cf17ca 0x9c26e8317102e 0x1be2878e3c804f 0x9a046c07302dd) (w 0x3dec0b7402781ca 0x2c84405409b8516 0x2de0e08a4e8143 0x16ec45f8adb1c31))) (q (q (w 0x42e0858790817b 0x46e41484511061 0x229209dc31b1055 0x225c631414995ca) (w 0x1b54419418d9a12 0x20ca171c02702de 0x2ed435881b9090e 0x10ac2bc80890c06)) (q (w 0x2434281802705c6 0x245c4a388ef00a2 0x63463180090cda 0x1dac7af82c688c3) (w 0x114c12d85d70662 0x16ec4fa87cd16f6 0x32cc70f425b922e 0x267c0b7825b0212)))) (q (q (q (w 0x251c4778461115e 0x24281866d122e 0x254212dcc63031a 0x140c1dd896f05c6) (w 0x26b44578c630012 0x26a171c18d04b6 0x251c48b8f95173a 0x26b445782e311de)) (q (w 0x240138c6304b6 0x2d547bd409b831a 0x9c145800912a2 0xd1c4a3882484b7) (w 0xb8e01385bb07da 0x273413a876b1e9d 0xda470c824b061e 0xb8c47283a306d6))) (q (q (w 0x1e5c2dd83ed0662 0x6142b3825b023a 0x18940b780270012 0xcbc04d8663135a) (w 0x2ebc325425b831a 0x16cc138820084eb 0x6dc4c742018c92 0x193418f830f171a)) (q (w 0x125c0718a490402 0x9d46e884f116b2 0x1e5c0138e6d1506 0x198c4d6818d023a) (w 0x26c64886030bfe 0x22b44a388a4836f 0x61412d85671142 0xcbc0c68009036e))))) (q (q (q (q (w 0x26c3318625135a 0xcbc6f488a4836f 0x32443018d83135a 0x792100c09b0cc6) (w 0x360c6d9877f00e2 0x14ec5f58223176a 0x32443018cab00a2 0x79604d8663036e)) (q (w 0x3c41608c0f1309 0x79424883d90256 0x9d41dd89510c4a 0x17fc3018cab00a2) (w 0x9c145818d1922 0x25bc0b782010382 0x4ae04d8663036e 0x20245e582ef0ec5))) (q (q (w 0x9c09588fd11fe 0x360c197818d0012 0x25440288c910c06 0x6dc4b7816f0776) (w 0x26e100809b0cc6 0x1b0c0dd82630131 0x404030806705e2 0x29746d689d50ec6)) (q (w 0x70414583a31e4a 0x26674e859d0332 0x24dc0368c31054d 0x1ae436b83ab14ca) (w 0x140c37180bd130a 0x18bc14582dd128e 0x5bc2dd81c10c52 0x37f41748bc880db)))) (q (q (q (w 0x3ac04b8b0f03c6 0x1ac40dc85bb0136 0x15e42158603176a 0x25e01380510112) (w 0x18fc40584cf1f51 0x37ac3cf893113e6 0x18a4013809711fa 0x3a3402885bb0136)) (q (w 0x2ea4004842b0c06 0x2c5c40540978af2 0x37ac3cf893113e6 0x2404b859111fa) (w 0x1442bc8e8d1752 0x25e2dd809b004e 0x20c41281630f7d 0x27cc40280df025e))) (q (q (w 0x251c6f5879f1262 0x26c04b85bb004e 0x27cc05a880a81d7 0x142445f879f1262) (w 0x2418d813b0902 0x164404b802701d6 0x2b9447e40b58136 0xff429a40eb8636)) (q (w 0xc0c4158a93099e 0x290462d80df0142 0x18845778b2f0c06 0x173401388fd0cde) (w 0x26c2c880eb0012 0x31f42868cf48257 0x16ec4a68dfd117e 0x190c54482a8831b)))))) (q (q (q (q (q (w 0x4bc04980b2836f 0x202410180df09be 0x1b5c0db82e90606 0x6440d3818d0f1a) (w 0x229423b854f0516 0x15bc33786010c06 0x4ac68a8a831d22 0x166405a80eb0012)) (q (w 0x15fc2c785910b2e 0x18a4013811d05ba 0x24e04b809b0b9a 0x239c2e9844d11f9) (w 0x2ffc3108e910cde 0x126c24a83810c06 0x19bc1b640b38136 0x1754226824b1012))) (q (q (w 0x2cc06f88050ba6 0x18fc1748303099e 0x1e343a7876b0c82 0x20aa059c0270136) (w 0x20a408d8af70ade 0x38c40d80091bd6 0x2d604d811d0f2e 0x12144148e3518b5)) (q (w 0xe0018cf30efe 0x4ec2408e010965 0xc28180090c2a 0x13ec4e685cd016a) (w 0x24c059894d117e 0x26c31485bb012e 0x2b944fc88a48007 0x142428783470012)))) (q (q (q (w 0x37f445f84fb0006 0x25c04980b3129a 0xe2dd809b0c52 0x24e57284ad1149) (w 0x143c4148aef1039 0x22fc27d80930012 0x190a049c0030136 0x34a454084cf0492)) (q (w 0x26c31d866f15de 0x13ec2878829004e 0x383a04bc09b0c52 0x20241818129017e) (w 0x70c25580f10406 0x25e42b285f7037a 0x23f402888e50746 0x26c08e82dd11fe))) (q (q (w 0x2fc18640b3804e 0x3c410181290492 0xe8c4bc85f70956 0x2cc5778ed11152) (w 0x47416e8353012e 0x1e9c34885bb0c76 0x15f43d0875d0e66 0x2a9c001816f0ea2)) (q (w 0x18a4049879f1262 0x3882049c0270136 0x52404bc11105b6 0x2430a84811752) (w 0x2b9441440938126 0x24c43b588f68167 0x27341298df5134e 0x2c24286850b0eb6))))) (q (q (q (q (w 0x23941d180bd0aca 0xb7447f88fd00a2 0x7042dd8629023a 0x24c40d78d7a816b) (w 0x128445f40eb9386 0x1d6c3cf82c11c32 0x46e0e085bb0dca 0xba408d860301d5)) (q (w 0x2d4337862106d2 0xd1c1a080b30012 0x38bc6e783ed0662 0x18a401380930516) (w 0xc0b785bb0136 0x1b42bf8aae8127 0xe6455e40b38a06 0x80c06f89e1016b))) (q (q (w 0x2cc004882b0fe6 0x3ac17483650496 0xcc47178629023a 0x24c44f985bb07da) (w 0xc0b781c105ce 0x2ce01380930136 0x1c7c004858300d9 0x47405984790902)) (q (w 0x24c001809b0c52 0x3592036c0270516 0x386400480f1073a 0x1b943ad811b0582) (w 0x9c14581c100da 0xc0b785bb0136 0x1424256881c80db 0x185404b40b389f6)))) (q (q (q (w 0x2cb204bcba90902 0x42c0878abd0732 0x1ff4028820301be 0x24c44f98097114e) (w 0x2cc45f8c330f3e 0x26c08e8797004e 0x1b4049800302de 0x229c02888a08167)) (q (w 0x2a6c6bc8adc8237 0x4ae028880b0406 0x343c1368b7d13b1 0x27cc08d812b100a) (w 0x251c3cf8c331262 0x2cc0048deb0a06 0xc0b7809300da 0x173404d80270b76))) (q (q (w 0x5f4459816e8007 0xd1c465892e80db 0x37c5978c5a8127 0x18942b386210c06) (w 0x1c6c41540b38cda 0x9c08e82dd103a 0x159c7ca816f1402 0x26a40048aa30b02)) (q (w 0xc4a8866d0c4a 0x1c6c405412b8136 0xb7409581590ffa 0x5bc5008027023a) (w 0x2a8c2c085671f2a 0x19b431289a90012 0x25441dd80b30136 0xc4aa812b8006)))))))) (q (q (q (q (q (q (w 0x1e40b187ca8277 0x24a0bec1090efe 0x33cc0be88ad0516 0x80c06f80f1025e) (w 0x4ac418813b1022 0x24e04d8003004e 0x4ae3fe89d51015 0x4ee3c189d50e95)) (q (w 0x5f63db89d50f89 0x63645289d511f9 0x69e0cc89ff1bd9 0x3a9441583471761) (w 0x554449817c835f 0x1b743aa8d1f0b1e 0x6c0cc881d0556 0x117c150843d035e))) (q (q (w 0x36cc05f813b0026 0x2cbc1cd8c5b0426 0x9c095818d0eca 0xeec0598a010126) (w 0x18843018f9502de 0x241d186250ace 0xc4a8866d1352 0x202c40680988257)) (q (w 0x159c09583030492 0x26a4312816f0012 0x19b45008f950166 0x26c31d802706a6) (w 0x26600189510776 0x306c3af8f650955 0x7042878347162a 0x3c4541816f1062)))) (q (q (q (w 0x180c337812918b6 0xeec5728b410012 0x22b44268b2f12a2 0x264049890315de) (w 0x299474f40b38006 0x1b7449686bf1bf2 0xb740e08d7b0dae 0x2b94004866f121e)) (q (w 0x20441818aef115a 0x1e5c04989030cb2 0x2fc013809b023a 0x2640598f2d0076) (w 0x3d345b9412b8006 0xe146e087788277 0xaa47218a790dae 0x5543e5417d8a72))) (q (q (w 0x5560c881ed04f6 0x325c4dc85c502fa 0x18a416e87550ebe 0x25441dd8b41121e) (w 0x204418188ad0516 0x26c08e87970cb2 0x2cf401d80bf004e 0x143c5778b5500e6)) (q (w 0x240598f2d1062 0x15bc485853915ca 0x240c57b812b02de 0x5f600180990126) (w 0x5f436e81550551 0x4ac0b780731062 0x2cc05f8f2d167a 0xa2c32c88110606))))) (q (q (q (q (w 0x2644818aef115a 0x4743cb80030126 0x1b92001c0270136 0xe846fe407381d6) (w 0x27344a688ab154e 0x13443b6876b1262 0x14e465b85d309aa 0x16ec22686290b22)) (q (w 0x165c26a8cb68127 0x8601080a68133 0x37dc16481cb0645 0x227c423409b852a) (w 0x2eec084810d0032 0x2ce72387d0814f 0x1f3a095c1691ef1 0x29aa095c12b1e2e))) (q (q (w 0x5f608881559b56 0x63676c8ebb0fcd 0x6be00c81571045 0x208c0b680790f59) (w 0x1e43d5416d8fe6 0x5b40ab81610032 0x4a4679812f0212 0x29c0c3807981ca)) (q (w 0x4f41a9811d029a 0x1e4387812f00f2 0x29e731878680f3 0x384094cda9127d) (w 0x1e40868109014e 0x29e30b8b1080f3 0x1f0a03cc07901ca 0x1f9a0b6c7a902ee)))) (q (q (q (w 0x5520c3c17302f2 0xa5454741b780f2 0x78e72d87d48377 0xaba0ddc0790376) (w 0x20aa0f2c2951b6e 0x215c41884ef074e 0x28c022808e83db 0x3c0441884731756)) (q (w 0x91c12081ed02de 0x7b603c83310486 0x1a441884411d1d 0x2bc441284b5011e) (w 0x2ac0898b9f104e 0x185c07882951046 0x2194674408f82de 0x23c6508ae308de))) (q (q (w 0xb2404d823f048a 0xc9c0a881ed152e 0x5740f282e90646 0x6dc30b81e3052a) (w 0x353c3f7408f80f2 0xabc0a882e91e02 0x4f414a80d5138a 0x26e0b7833f0c2e)) (q (w 0x11cc3f785bb08fd 0x28a0f1c16f0882 0x1f9428781e30482 0x12c0228a970376) (w 0x1f4419f809b022a 0x12e03c81b7011e 0x296a04dc50f0859 0x1f9408a87b101aa)))))) (q (q (q (q (q (w 0x21c42b87ef0136 0x1e404787d10096 0x2ca025c1b7027a 0x12c667804b00f2) (w 0x12c6db80a68097 0x209a025c0790256 0x48453640798ff2 0x66414589a11f2e)) (q (w 0x1da2043c74b17b2 0x3482047c16f1e82 0x29643d38c1709f6 0x210c0e0833b0586) (w 0x3fc04783bb01ee 0x5bc16f877f0f02 0x18ec105408f86f2 0x219a04dc03706f2))) (q (q (w 0xde43bf809b18ce 0x23c2ba85e48137 0x1dfc33587970b96 0x1e0c04d8379040a) (w 0x1df420a840b07d2 0x23e3bf8ae9045e 0xe6a04dc5670efd 0x23e047877f1756)) (q (w 0x23e0478fa10efd 0x3c62051c7af0efd 0x5bc043883f1402 0x1e1c1c0877f0146) (w 0x1e5c1bc8781011e 0x1e5c1bc408786f2 0xeec16f80f68147 0x2b44ce883e814f)))) (q (q (q (w 0x1dfc05388430ae6 0x23c3c380a306f2 0x185c56540a7810e 0x12741bc8f41107e) (w 0x1da4051811d010e 0x9fc63f40a7814e 0x28c102839b15fa 0x29c0b7877f0aea)) (q (w 0x2ce047878706f2 0x3dc3c180ad1085 0xb7c05983bb133e 0x28c043808f0f0e) (w 0x21e1bc80a702de 0x23c051c1770f0d 0xde43cb8a611086 0x29e3bf80870ace))) (q (q (w 0x23c3c38f431e31 0x21c1bc877f0f2e 0x1e0c7a08dc6811f 0x159c053816f011e) (w 0x63c3b487970efe 0xb42043c08706f2 0x3bec689408f8c32 0x21c0a6884302d2)) (q (w 0x180c58680a2814f 0x1dfc3c081851002 0x5344218087138e 0x1dfa051c77d014e) (w 0x29e051877d03fe 0x1e0c056822f0f0d 0x28c05387811a7a 0x1df43bf814d1086))))) (q (q (w 0x1dfc2ba8a608147 0x3bc55e40a78146 0x2f6408e813d010e 0x271c1dd81850f02) (w 0x8bc3c3816f010e 0x1f52059c2df01ee 0x161a059c0b30006 0x2cc00c8efb0642)) (q (w 0x29c3bf8667010e 0x1e1a051c0a30efa 0x1df411780a79c76 0x2cc0018dae8167) (w 0x28c1f583f707e2 0x167 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1581209),(2,6003756666483628574841076931772422),(4,14362550358),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,454896551404675113),(16,1365185175439756402694),(17,886472673890805449248135880745),(19,12953264180),(20,16175112393),(23,1031430429486719028),(24,8117414159882394960005),(26,14161658060),(27,15101255881),(30,963854438668697652),(31,108202587359051218980012073),(32,309519165886913840869634662453),(33,262464748901864310168371920935),(37,12281454644),(38,13423403151),(39,1108003719927357575),(40,15369576601),(41,117659958190103),(43,1333088032106160135),(46,10920927381589449711621),(47,10330505473188882989061),(49,33853649479773122499780633),(54,557110800779703144673484120088),(55,4612194980716456935455),(56,932355636938809479),(57,94001730670565404002672693),(60,1013396233592930334),(61,936859236700397701),(67,108311694327940),(69,1860039978256883737),(70,84121834545192),(71,7932924208294592167999),(73,309519165886913842518969303093),(74,2535581006945598197925843233734722),(75,14429905049),(76,563012082338496589),(77,1049464617057697924),(78,869299743725125656),(80,77379665039914377115738140),(81,734167012603887740),(83,1008886589873487897),(86,436896996973273113),(87,74357276821027540949966995),(89,869275001425002620),(90,125908510998661),(91,24181209932209558795919368),(92,1491011),(93,1396146124611641369),(94,4612194976867025346601),(101,1033125766064871882756),(102,196819359768623),(104,90170222338100),(107,125907571548307),(108,10000425012),(110,9445602257236074447005),(112,84122371399732),(114,10268876852),(115,86321663090740),(117,126038264890353077132386357),(118,10000310324),(119,5756068780064155664437),(121,6287809440369651736244738735775769),(123,12952928328),(124,1540278906215718937),(125,3579060201954503745577),(133,118210923012243),(139,131948912115776),(141,819739251532431414),(145,72543444770686603943551014),(147,532374972757682964120619630737),(148,15033565249),(149,10470228033),(153,14094540948),(154,37783027477041820805316652),(155,1044931881580167208),(156,1387199398966370324),(157,30528587007539471519629343),(159,14020088513049064087579),(161,11806208975237974040597),(164,968380034971336758),(165,13171538247721515458585),(168,16913277052),(170,15033630785),(182,1008889889078910992),(183,1376296),(190,1008924526313136193),(191,72846488539933675336630447),(192,4501446954581060010003),(193,139103322169492),(195,123155503390737),(197,96718677764131257546350633),(198,123155772538945),(207,77380587633869427217940681),(208,18777495591302951449146026684263497767),(209,508962287592595497),(210,95119098552372),(211,30527590793275403088855048),(212,92919806599220),(213,125905154768936),(214,1860048775021256726),(215,702641815212294209),(216,594281345004065825439253545012),(217,774711505958502453),(218,1026915284316102788),(223,28412966863738020437499911),(228,262460819745340580137078677510),(232,95668787273862),(233,4706086072595375068549585390731317),(235,130868618329269356340879401),(237,123615100264526885496700934),(243,279807395833728110513388732462),(249,10920981434131766648868),(250,1080989819751440537),(251,1085491218207965359),(253,307041168638452088749129302044),(257,10537345174),(259,309519165886913839771062698049),(260,135802303840308),(262,1878069771674361924),(263,102266259734690),(264,1031427681042202664),(268,1724926489730007071),(269,114859316620756203868667949),(270,3969679664935280474793129573946818689151483950),(271,1396146124611723286),(272,105016045478050),(278,105563586043968),(279,2072801),(280,131957302001805),(282,869298640253255708),(283,139104731668649),(285,196819158556719),(286,210015110283311),(295,1900755),(298,20771479608895619358073083140461797396),(303,123615026459538941398024208),(305,277330607695589446404865884176),(306,11007057972),(307,900805692213436441),(309,9445602261083559796881),(310,1080973871396167761),(311,1085469776657268881),(313,8194355942810861777645007886712854),(315,1085473625552068770),(316,16175079639),(320,9298167940976811319452),(322,1860048775021256783),(323,139101711081605),(329,13577312605488510787657),(330,12282388532),(331,12550823988),(332,64986884071752070709035060),(335,11363649245956354228265),(342,103366039732276),(343,103366039601204),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(349,15237506048676554334263),(351,109955995148313),(354,4612194973017727901727),(355,104465886920854),(359,1139543209829220404),(361,37783101282031965806452767),(362,307041168638461097597651427356),(363,309521886043794948979329105940),(364,126035017979635242799349786),(365,9076847541189870796937),(366,548888),(367,80273342496881),(368,1108003719927685270),(370,1080994217999245484),(374,508958439301898281),(377,106115556941876),(378,11363649248705133297709),(381,114859759342613973703311405),(382,68915486895888775774740533),(383,1026935627428962436),(386,1044949476249747465),(387,262462633392378466706752110620),(388,1153060609405231261),(389,106115557187636),(390,487335527000796349506957941368260634419220),(392,103916399468596),(393,1139514621251829812),(394,9445872504003666608328),(395,106115557072948),(396,100065759912069),(398,1139543212245352612),(402,7895755963181138632742),(403,139100905775156),(404,13134536697924198768681),(405,7084410015748688412725),(406,4612109404625277739030),(411,4169419075902467743775),(412,196271215091774),(420,262462633466165444101101944862),(421,16980516904),(422,16980295766),(423,269902968640626434001976442908),(426,819740900598489142),(427,4612194955425407557657),(430,45943682574278498869100568),(439,80273342496835),(441,465523892125549896040162830812614827892740),(442,115465033783040500491018265),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(449,968383883329609862),(451,1459208065542299657),(452,99143871148959455724503044),(454,1860047125753815062),(459,4612194960923435655216),(461,1026932878649892996),(463,508954591950872584),(466,12617996332615961337863),(470,108210888641607658765926472),(471,968384433688936512),(474,14899929223),(475,114912388505734),(476,14094924896235055620179),(479,1139523418888609949),(480,1657456611449118793),(481,15369576631),(482,1657386790648406057),(485,12101424440460393652249),(487,103366039478324),(489,51343966918200530299349478621498015797),(490,762635748851974184258674958361),(491,131951932645510),(495,139102986444988),(499,15053020595190753755202),(501,923326993851793540),(502,495430047562637353),(503,4612109404625479065625),(504,932334193106534532),(505,111234309995293603084910637),(506,4612194960923569913904),(507,986377388634980484),(508,309521886228302930912385663017),(509,135800693096500),(513,114860939934234693262360653),(515,4169419072054177046559),(518,4169356013962476838937),(520,594278926303840326245927731336),(521,11363649242107862130708),(523,140750441807933),(524,1135037413527888044),(525,140752589652175),(527,4501514521223411400766),(529,1153045214564901064),(530,2150170653798176453410861072367660),(531,11363487112520941248532),(532,1860048774350102601),(534,62128715915337),(535,59152937974807478257833098148273266694),(537,4612122897831369629721),(538,932341889620869256),(539,7181353014),(540,549501283724935238),(541,7896062248092404195380),(543,4169401057654660735001),(546,517249969199440316076081236839647364349993),(552,1013416027419975781),(555,2271892347914856037619194541916176),(556,1080987620258488521),(561,684586729403121688),(562,1108011412615659544),(565,4612194978517903704144),(574,702645114753835061),(577,1400673364880056361),(579,4169419077550728331295),(580,1080982121559285913),(581,9076816019291618295955),(582,812186593374793230411010482246),(583,8744788131264694026292),(588,864753256701173824),(591,1612349146114220115),(593,4868332969419548200909054088970376),(594,6936816843471758707284663626539014),(599,74356870853012241870020660),(605,10920963413135516311560),(607,126035128804232467466305562),(609,68913383913014029659332649),(610,16510656552),(611,9076816020391130185906),(612,103366375186484),(613,109958746734659),(614,122060556394658),(621,262472305979671133941301526556),(626,9445872513898667016349),(630,3210062270084858322966),(631,563012082606784572),(635,14899929238),(639,6267527032882026087529810676203545),(640,123157516910679),(642,138548733771828),(643,1153039165840719958),(650,15034212566),(652,125357748543540),(653,125906027847732),(665,11363464594522804396052),(669,1153060608935755995),(671,14056914439506095644745),(674,13134644792563807584292),(676,1153060608197230644),(678,127556234248246),(685,103367253191132154259890201),(687,123709420437590),(689,3210048751039303434262),(699,869298643609600052),(702,13134644792563807461417),(707,1153060607593316540),(708,12618009843414642122777),(709,1387177408666705956),(710,508965587604021296),(714,131956228079773),(719,277331515939669825596911108140),(722,60477502054438),(728,684627416702812257),(730,1013419877589385268),(731,4612122903329062166569),(736,508954591950872624),(741,16040706222),(743,563012080190808117),(748,13577366650331427348521),(749,140752789995574),(758,609123930057148817379181649993),(759,60450903103638636088172569),(766,140750441807935),(772,1139542662422175796),(775,127558717841460),(777,9482761489100945563840),(789,4612122919274396909628),(791,549499631839928358),(792,210013029621815),(793,131956965507126),(796,1612350795582988361),(802,4058720575620083081241),(809,85772108046360),(812,123705931047065),(813,609131486839735665730242666549),(818,1139543211977056444),(820,869299743725289634),(826,6652877960071084024494451570294788),(827,4612122897830362996761),(828,1769950938648330244),(829,1787965337157812228),(831,9298271534214339633353),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,140750911381556),(836,15385147558008749203476),(837,4612122915424159850521),(839,138548666663009),(840,3547445),(841,14899929286),(842,37783433282871452972195881),(843,3350793),(844,12987016787982040137801),(845,12617996332615759765525),(846,109957672927297),(847,76171182117838041390915780),(851,16624574865259053319356424),(852,3547417),(853,3219739),(854,563012082606850113),(857,210014908981327),(859,34156213124698791014170662),(862,3449129),(863,3481897),(864,118210789040263),(865,3547433),(866,1769972931565568044),(867,13577312605488510918735),(868,1783483730447679532),(869,126035128822244115048996883),(870,1819512527466643500),(871,1842030525603495980),(872,210014103412795),(874,4169387529263458361375),(876,125908846583941),(877,3121461),(879,15385134050510213914643),(880,3726521556306353266713),(883,3137847),(886,115462211084421),(887,14942340130748496445506),(888,16912449561),(890,100062068219958),(891,188022595969097),(894,1135030266232430748),(895,3547457),(896,1107986125593821247),(898,3252549),(899,105563317608512),(903,86321931657268),(904,1031445275578392782),(907,3449161),(908,3481929),(911,1878068121400131634),(912,1896082519909613618),(913,14610298737421724516418),(914,140750373781558),(915,1927607717301207090),(917,123158187737113),(919,34155733495852522185310281),(921,3449175),(923,3514711),(925,80273342496875),(926,864795044049289269),(929,1589839394113216572),(930,2892105),(932,3514721),(933,1026900988382969956),(936,3416421),(937,3449189),(940,125908041670854),(942,3449191),(943,3481959),(947,2271899778577775274351287710793772),(948,900800198816596040),(952,3481969),(953,10268885125),(955,32038858784290777862602780),(956,1860053722890649650),(957,864771401797632064),(958,1134987379439861884),(959,131951194325124),(960,963850593599782998),(961,819735405523927094),(962,684627416702812184),(963,1008886589873487968),(964,1139528913761910897),(965,9335133491116314910926),(967,89464237222577360865640473),(968,118210922987667),(971,1335320),(973,3137845),(974,55313964661118766353457176),(984,1080982120351064196),(986,1720442135247331383),(989,118209782161543),(990,131948912320577),(996,10920927390935567114248),(1004,8412724226537056411780),(1007,4612235513113841639501),(1008,15385575404921151725609),(1014,1013431976714641553),(1020,123709487816756),(1021,9298240002967956168852),(1024,139104731668681),(1025,1134992872366907445),(1031,14020592917858610585653),(1034,125908511432852),(1037,999917325649092740),(1041,80273342496798),(1047,11806425149670295044137),(1050,139101174472756),(1052,1603336997244936233),(1054,14430011413),(1056,85768417058844),(1058,51177427936563469212387987540404125700),(1060,51177427936563469212387987541813526534),(1061,15237433991081509568534),(1063,1540278906014343187),(1065,1540278906215669779),(1068,8412661163494734856244),(1069,14765236371),(1070,9445818439364641046580),(1071,124828343131207705188556870),(1073,1153060608466002139),(1074,123709756727496),(1076,1616852743728062486),(1079,262472608284849956900842233900),(1085,481940690163900457),(1086,1711436585126060123),(1090,132506252320961),(1091,936859236700323973),(1092,122060220776648),(1093,132506520920279),(1094,15034212557),(1095,1085491220020125903),(1096,118209782268051),(1098,138548666662977),(1100,1135039062526845120),(1109,1711436585125765173),(1119,210015110439006),(1123,30528587007536722740682793),(1129,1049454175321366676),(1130,1657386792661942317),(1134,103366375022644),(1136,508942495712190502),(1141,12101519029247312207942),(1152,1819512527936544812),(1156,125908846616709),(1164,1540282755446358089),(1165,3210062261838185570335),(1166,210015110283326),(1168,4612167959117216260137),(1169,34156213174253781957345348),(1171,3383639),(1172,7379206589574336405571),(1173,3468379739161714933768),(1174,3383607),(1176,3416445),(1177,14499438108649850052614),(1178,1616860993286873153),(1181,131951596798017),(1182,15100780691),(1184,1544786353395785750),(1185,1540282755446104086),(1186,16846127252),(1187,62128917241929),(1188,1396149973036736534),(1189,391851654179627039),(1190,3383679),(1191,120960373170228),(1193,24025899075),(1195,115462210887732),(1196,3121521),(1197,549499632041254953),(1198,11363757328498918924313),(1199,103366375276596),(1200,141295566454848),(1201,196819964174406),(1202,100616321007668),(1203,3121473),(1204,1153060609605869629),(1205,4058738611461351424073),(1206,8855256863844919222326),(1208,1049444273005002792),(1209,1049422282772512792),(1211,3726535069304258691113),(1214,14765711508),(1215,123709152665801),(1216,16979828788),(1217,1720442134173589559),(1218,170981642190886),(1219,37783433377478384651042854),(1220,17181843657),(1222,135802303709236),(1224,112713432014996),(1225,1711436586065436741),(1226,633901471333153050184327233708),(1227,1153054010859290825),(1229,3023207),(1230,1900727),(1232,3726490030008644608022),(1233,8043748802220925706402),(1234,131956428636185),(1235,262470492037476332793191841836),(1236,2097367),(1237,131948911763481),(1238,2097335),(1239,103364630306868),(1240,12617670708),(1241,563012082606710829),(1242,3137879),(1243,465523892125557326400555437718122614956036),(1245,9445872497404247769250),(1246,139102315061396),(1247,132506520838327),(1249,3416373),(1252,1153060607592603709),(1253,1540298698364862486),(1254,3383655),(1255,2941285),(1256,864776900563443776),(1257,1153054008711422004),(1259,13577312605486631624745),(1260,4612194985664729186352),(1261,4169459608299785142320),(1262,563012082606784560),(1263,123155772080193),(1264,968358042658701342),(1265,140748495421492),(1266,968374536339898420),(1267,115461875507252),(1268,1153060605781213341),(1269,1715904446934171668),(1270,3121509),(1271,1391681012522254396),(1272,37783433282875301464145940),(1275,117654254436417),(1276,122060220588185),(1277,37782326356633689086378022),(1278,1396151622304153638),(1280,16174817463),(1284,37783433282875301464260644),(1285,1540282755445891091),(1286,83569393803288),(1287,15237433991082717667369),(1288,4501428926438655279142),(1289,1540278906215882774),(1290,1080982121559040052),(1291,37783433377471237355864141),(1292,1661854653530554376),(1293,100067236438153),(1294,1387141674270367780),(1295,11990861078954968186946),(1296,37782916814576383022219300),(1298,1540284404713799750),(1300,8412706204991989809284),(1301,97868145918004),(1302,4612194980714175078429),(1303,28412966863738020437475350),(1304,4058738588918745473062),(1305,1396151622304178214),(1306,97866803617844),(1307,208915598639164),(1308,139103053660256),(1309,4612122897831168360479),(1310,1085473625350619293),(1312,8855464076159572877366),(1313,633901471333153050184327495884),(1314,10469777473),(1315,28412966809694825110355993),(1316,932334193576419462),(1317,105559626350617),(1318,3514697),(1321,12101455965657785245721),(1322,1720571877820973126),(1323,139102315061300),(1324,3547447),(1327,99136086609449551411879961),(1329,12101573072442572193860),(1330,1396163716931960851),(1332,309519165702432890982991708228),(1333,123155503644737),(1335,77380587620358628872519732),(1337,1860038327513047062),(1339,109957672927257),(1341,105563586043929),(1342,210013029646387),(1343,47832447000583),(1344,140752589668509),(1347,11437373169107630104601),(1350,100059920719926),(1351,801736402056486964),(1352,1080949679992872985),(1353,4612100397425888780319),(1354,30528070417631267571154969),(1355,104465886666804),(1356,126035128835757662777286697),(1359,139103590686868),(1360,16979828883),(1361,563010433071112265),(1363,14020088513050473570349),(1364,4612077876679644028959),(1366,7084252354570109820981),(1367,563012083076808752),(1369,26296424243129542303227924),(1372,123151745294361),(1373,1008859098927800343),(1374,14430011540),(1375,3137893),(1376,7600959387707968512150),(1378,767595366621231942009599991839),(1379,10920801280799883444249),(1384,1860047125082587158),(1385,120960708714548),(1386,968377283910877236),(1387,53881908879382),(1388,210014909112414),(1391,135256105353441),(1392,12886466733),(1393,117657945956485),(1394,15101255873),(1395,1607853794636169276),(1396,16175079607),(1397,135254360244374),(1398,76170591758966841065111705),(1399,15101075639),(1400,16510656713),(1401,864738961506115607),(1402,4095582550115855319084),(1403,15571099841),(1404,1107994922022486151),(1405,100616321081396),(1407,127554355929140),(1408,4169459615997574561840),(1409,563012082606669862),(1410,1031424930250530868),(1411,4612181450124217982998),(1412,2535581006945081567480293695553577),(1413,34156249986663390040768556),(1415,563012082606768166),(1416,1107986123714625588),(1420,4169459615997775708196),(1421,14020390255875379257397),(1422,104465886683271),(1426,14020088513050473963580),(1427,14647106643980540108804),(1428,140754400804918),(1429,1135012671898640540),(1432,1612350795784314959),(1435,140753999110345),(1436,132506252443793),(1437,1013416031782412340),(1439,9445872513900143747260),(1440,1080981571735781447),(1442,563012082137169968),(1443,74356059173768746019111074),(1446,1711436585461653596),(1447,77380144799410672321093833),(1449,1080925489058996247),(1451,1612349145577234470),(1453,4612100397426224365599),(1454,900805693891215385),(1455,210014103363639),(1456,8265109703064537825376),(1458,196819964174374),(1459,116009483796532),(1460,76170739215810441159163958),(1461,14094924861596077269086),(1462,72846230258488445951311925),(1463,202317723697200),(1466,4612077876679308206102),(1467,9076662876008936013876),(1468,5756068781163868618805),(1470,8855337954475728314409),(1472,8597128604234179313716),(1473,3726665689087957319702),(1475,8276163990502839726534314276036674),(1476,139103322128532),(1477,140752589652063),(1480,549501281107370025),(1481,210015110414398),(1483,936859236566106183),(1484,9297978754048064987190),(1485,9298059818841827450941),(1488,1720443782971244575),(1490,17181769943),(1491,17181769911),(1492,1900759),(1493,16175079625),(1494,100062068129817),(1499,10920981420936351916049),(1500,1153060608666992797),(1502,1153060609606516893),(1503,14056927951404959309865),(1504,106115154288692),(1505,125909182669001),(1506,100616321048628),(1507,262463237744544753136515039236),(1509,1612350795784052777),(1511,626470203840285498541820240044),(1512,13577312605488041173069),(1513,1612349146516611113),(1514,14094280846850437333102),(1516,8412152194057900466201),(1517,1396163717401862163),(1518,105557411749943),(1519,120960373202996),(1520,138546787024920),(1525,139102315454665),(1526,14765039668),(1528,196820165500998),(1530,4169405535964379774984),(1531,1108003719927685143),(1532,85768416772121),(1533,10469777433),(1535,1603350194404761668),(1536,1603420021110743107),(1537,85768416755737),(1538,208924121587772),(1539,1711436585461653564),(1540,208915598762076),(1542,1711436584052031547),(1543,14362091615),(1544,14094969864054763257903),(1545,2804229396311583113222),(1546,135254830145559),(1547,1720443783441031223),(1548,549499634457174063),(1550,139103322202327),(1551,14905446628856040955950),(1552,195720318328900),(1553,16980517089),(1554,25636462686),(1555,63472786966907651102848931733105393708),(1556,11363433067675876794373),(1557,12101424440460527869977),(1558,14020088513049668231213),(1559,135248252502080),(1560,1333088032240345093),(1561,563012082607046697),(1562,12885696537),(1563,563012082606768176),(1564,64682143544355128818966553),(1566,995374690807808016),(1567,126035128867268016761905172),(1568,9298127371192272715900),(1569,117654254436377),(1570,29319919527915765965029384),(1571,968389382095954055),(1572,76171440408285519812329668),(1573,1860048774819668009),(1574,12101519016052702519301),(1577,2398346975800010866710),(1578,10537345160),(1579,13208868674100882423846),(1580,100059920646169),(1581,1026936177184374916),(1582,1396163716931960863),(1584,138546787393631),(1585,16912449632),(1587,16980517079),(1588,2941239),(1589,14942340134597927993410),(1590,1720443783642538031),(1591,125354795368513),(1592,16174997697),(1594,106113879220276),(1597,1843324),(1600,1868003),(1601,1044949476249747589),(1603,1135042362135544000),(1604,999917328266616967),(1605,210015110414430),(1606,16980517096),(1607,117651435364375),(1608,16980558017),(1611,13134644785966536564809),(1612,1261090910469521416),(1613,1396151622304153647),(1614,421967748591690496340042742049644080152580),(1615,16980517065),(1617,14020088513050138124341),(1620,16175136961),(1621,16174883009),(1623,1022641842617888116285437976646),(1624,10268770437),(1626,1080987617908883520),(1627,563012083076792400),(1629,16980558049),(1630,4612122915424361177113),(1631,15385147562956551528489),(1632,9335178533710866424028),(1633,16980385975),(1635,9445872513900143747292),(1637,118209782161556),(1638,118210654445701),(1639,9664208921),(1640,9076622340863711936647),(1641,12886081561),(1642,131954281152537),(1644,262472003526792244406432153644),(1646,16980558065),(1647,109964048474184),(1649,117660629868630),(1650,7084207323526202138649),(1651,9076766473647127969926),(1654,118207768756359),(1655,9076667379610442629270),(1656,139104396050647),(1657,10268868743),(1658,262470492037476332793527459884),(1661,7464206541237011115812727172841516),(1662,11363757328498919055401),(1663,140753999110373),(1664,139104731668709),(1666,138546787393601),(1668,16980304065),(1669,4058725100662469214230),(1670,1607818055877165076),(1671,824245053740425329),(1672,549501284194697296),(1673,14765711556),(1676,1855527031841275912),(1677,14698127508),(1678,9335133483415370596380),(1679,195720318328868),(1681,1139528913493172289),(1682,8412661166796424061076),(1683,4612194980714980483113),(1684,123709958095041),(1685,14765670533),(1687,120960708747417),(1688,564564134120622557243135541312),(1689,226506643906596),(1690,1540284404982276118),(1691,11363757335096324431892),(1692,16175112375),(1693,135254830145734),(1695,14093875475599671697463),(1696,123160269398222),(1698,120959769223301),(1700,36875853429412795251048468),(1701,74357203052068943492169878),(1702,125908847091913),(1703,16510755041),(1704,1603336997177827369),(1709,1153060609606557853),(1710,123155772080153),(1713,1139548160517439645),(1719,139102650605716),(1723,9335061425821332537372),(1725,1387141674270367764),(1727,8818588620008420090052),(1729,139102315061401),(1732,1112516666678911140),(1742,1396151622304153622),(1744,11437373174605322559513),(1745,1135039063399170237),(1749,10201342017),(1750,30528587007530124731269128),(1754,14430027871),(1755,10537312308),(1757,3579060199205053571094),(1759,2941237),(1762,16980123831),(1765,16321605477540953281576964),(1767,67073900716079),(1768,139104328851662),(1769,15238406781245405315094),(1771,968389931113570457),(1772,109958679560256),(1773,16980517047),(1776,1026906483659120665),(1779,11437373172956055117849),(1781,1720443784515035223),(1782,10920927384338698674184),(1783,11363649245956488470569),(1784,10268860552),(1785,1711436585126035507),(1786,309519165997544756919495245870),(1788,1396149973036736553),(1790,210015110438974),(1791,15369691337),(1794,17181843685),(1796,454893802491346985),(1797,1337624618357661737),(1798,37783433354930146722947097),(1800,8560226109437932413073),(1801,1477228511902638148),(1802,12101455965657785245703),(1804,1612349144436236329),(1805,1013431425078657052),(1806,900773258164101192),(1814,139103322169477),(1815,4612194980714309394473),(1816,1860038328989589566),(1817,262463237560108839246212947972),(1819,10268868631),(1822,563012082607046716),(1825,195719848296484),(1834,14094753691269427855407),(1835,1873531533537984534),(1839,210563859267622),(1842,2150170652891482066175843270770732),(1843,16175136993),(1846,16980517033),(1848,32039855025575894636969988),(1854,8560253131035562279046),(1855,1612350795784314953),(1857,2150158273491163044391430960373764),(1858,1112516666678870180),(1859,7932987261437885997188),(1860,195724143591525),(1861,74356280534697629862477956),(1863,4169356017811304136712),(1868,197369921257534),(1870,486444288784637993),(1872,1932095923027591238),(1873,1860087259002028119),(1875,1049438775446929462),(1876,140753999012041),(1878,1139543209761308724),(1880,227061969952881),(1881,689132111680225296),(1884,125351037247553),(1886,227057339318366),(1887,3579060203603771187241),(1891,16980386007),(1894,4169356009563759222815),(1897,18777495611114828371331422552001462316),(1899,12617996332616565047303),(1900,85772108308545),(1901,13208377711367587029033),(1906,139104731594977),(1907,1010196854899879905402200621122),(1908,131948912058393),(1909,125351036985369),(1911,1008906376451637273),(1912,131948912320537),(1915,135256105328833),(1919,864791190523265049),(1920,4612194960923569913897),(1921,13577312605488510771273),(1922,139103053660188),(1924,100061934182454),(1925,1387141674538803220),(1926,15032918041),(1927,702645111263600664),(1928,105563317608472),(1929,125908712800453),(1935,188022595969046),(1936,1396146124611772457),(1937,864776900563443736),(1938,13208323668172058583081),(1939,124825317378752370132221993),(1940,14765744324),(1941,16980336836),(1943,13134536697924534214661),(1944,11474329707649832394781),(1947,77380587593335930254500013),(1950,391851654179528729),(1951,83568722632727),(1952,391853303446970393),(1953,132506520658103),(1961,123709152592029),(1965,123151745540183),(1966,968389382028697748),(1968,5838921759),(1969,123151745474615),(1971,210014304952407),(1972,1365185175439622160390),(1973,99143871148963304418385990),(1977,1860034479759302687),(1978,1008868445381124169),(1979,900825486174380096),(1981,3210062261838185570326),(1982,1044949476249731207),(1983,1026882844159041609),(1984,1540282755445891079),(1985,24026939459),(1986,1860047125082218503),(1987,123151745278007),(1988,1080987062314393673),(1989,1724939136999809097),(1991,8855337980865685413952),(1995,3726548576804404535316),(1996,37783101282014371338551316),(1998,14429757573),(2000,16175112417),(2005,262469585527588075255755751428),(2008,139104395911369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c140e08f311465 0x2db424987830e96 0x197c73689ad02de 0xdf4043837f0efe) (w 0x1dec3be80a307e2 0xdf404389e70166 0x5dc51c40d58146 0x1dec1be80870926)) (q (w 0x1df406a87850166 0x3ba051c0a307e2 0x2ce24b849309ea 0x116206ac23702dd) (w 0x61c0b6412188da 0x5b62c28b1a829b 0x19fa0c2c4eb0fd9 0xa43fd41878052))) (q (q (w 0x6de14a8b46831f 0x33420ddc0370845 0x15fc2cf41e38c2e 0x7b62e38c1883cb) (w 0x1d9a057c0b1015d 0xbe461f40b18afe 0x4ee1d1813a83ff 0x2100c6291ca9)) (q (w 0xa2c1394001832e 0x82e2ba816e840b 0x5ba0d2c1a502dd 0x9f40b7421384f6) (w 0x8de2b7816e8447 0x5ba11fc57902dd 0x9fc0b742418ad6 0x91e134816e848b)))) (q (q (q (w 0x5ba0f4c1e902dd 0x2240b740838106 0x1f603e816e8113 0x5ba03bc07702dd) (w 0x72c0b741a98352 0x7360e6816e8397 0x5ba040c08102dd 0x73c0b741eb83d6)) (q (w 0x7be0f7816e839f 0x7420b7c1f102dd 0x7540da41d183aa 0x6ce0ea81b2836b) (w 0x15ea0f8c1d50505 0x128c28a41d583aa 0x92e0d585528493 0x185475485dd07b5))) (q (q (w 0x154c11581b284b7 0xfc444441b38a9e 0xfc41fb888b0a2e 0x26c1bf854f04b6) (w 0x26e043877f06f6 0x96e45d80511169 0x1892134ce6715d9 0x90412542718416)) (q (w 0x9ce1058e668497 0x18ec043877f15da 0xfdc1f5837d0146 0x1dfa13ac11d0f2e) (w 0x28c31d808704d2 0x1e5c1fb83eb06fa 0x21c4f34269823a 0x9ee08e879706fa))))) (q (q (q (q (w 0x1e0c30b8d4f15d9 0xdf431d80870036 0x4743cb83f707d6 0x1dfc13485670e96) (w 0x9d413d80a305f2 0x6ca134c0030ef6 0x82c5d442758ace 0x339213ec77f04f7)) (q (w 0x3d4c3c38ba50cda 0x12040438abd01de 0x9fe3bf82690f0a 0x28043c181c11529) (w 0x15cc3b481770ef6 0x9f413a874b04fe 0x2af40778f530f0e 0x1e141bf80870efe))) (q (q (w 0x3d4a13ac48104d2 0x13ac442841b006a 0xd63bf8671010e 0x9a43c281531045) (w 0x1dea00cc0350032 0x352201ac019035e 0x31347198bc70c5a 0x14e438a8731109e)) (q (w 0x69c12883a31b5a 0x1da43a580690fc2 0x187459b85670416 0x19ac7a9860308f2) (w 0x1e043bf873b06de 0x1dec05182f904ea 0x2fc13487850032 0x21c01a84eb0936)))) (q (q (q (w 0x19b4105861e8033 0x1e1c13485b0806b 0x2eac3bf40198032 0x265411581ee834f) (w 0x6be2dc81b90bce 0x3dc3368aa31706 0x2b4281877b0446 0xb7c105824b0e96)) (q (w 0x18ec1bf80870efe 0x1e1407f80190146 0x32f43bd422b84d2 0xb7c1158f4101ee) (w 0x28e13487850146 0x69c3b48f4104e1 0x1dfc05187870cd6 0x29a051c2690f0a))) (q (q (w 0x28c3c186171a9e 0x28e13487850efe 0x29e051827d0f01 0x26c2b381890aa5) (w 0x1e041bf80870efe 0x2f643c340878146 0x9a43c2877f04f2 0x29c05187810032)) (q (w 0x741534087810e 0x22f200ec0c7024a 0xc84272409b81ee 0x1d8452a40a38c6a) (w 0x3404340a78f4a 0x19d2006c0170026 0x2b1c0f081c3004a 0xe8c39986bd10a6)))))) (q (q (q (q (q (w 0x4e38b8a5300d2 0x21a00bc5bd0525 0x6266f8812d021a 0x69e0c48b1d010d) (w 0x1dcc3dd80cf010d 0x78608880cf9996 0xb1c6eb804f19cd 0x2b02115c1110c32)) (q (w 0x18642408aeb05c2 0x18c19d86e08497 0x30414782a680c7 0xa7426389a284a3) (w 0x12dc3c38aeb1902 0x21541c8838b1d0e 0x9a62408c470c32 0x9f60868109010d))) (q (q (w 0x21a13fc2371751 0x206a040c08100ee 0x8fc311428381d2 0x1bbc59382048527) (w 0xccc00042058e46 0x13cc1ca849a8003 0x12140f180868543 0x40f941e38c22)) (q (w 0x1afc15e8a651936 0xa2c36b86dd125a 0x6a45e240018382 0x6c4300869e8553) (w 0xb1e1c7856d15e2 0x1de2168c39d04a9 0xb7e4e6894d0772 0x20a2171c39d1b69)))) (q (q (q (w 0x3a43d842e786ae 0x13046a084f905c2 0x120430a8abd1a26 0x13ec0dc8c5685df) (w 0x27344a68b6b17aa 0x120c6fc430f8b76 0xc7e6bb89048637 0x2bfa0c4ccb10311)) (q (w 0x8dc4ce43238356 0xcce1d18406865f 0x234a191c2370645 0x26740728bc503c6) (w 0x21a1b7cb0506d3 0x25921bcce8b0d82 0x2fc21bdc0ed1f3a 0x13dc1ce84fb1d32))) (q (q (w 0x2fc21bec61515d6 0x8fc1ce84131b7e 0x6ca1bfc3e507ba 0x120467341b38c1a) (w 0x1260248aea8743 0x1221d3c02d1999 0x2ac6a54045808a 0x120455e8d131036)) (q (w 0x90c0e840498c2a 0x44c44880ab8596 0x11043ac41d1853a 0xa7405582cc8597) (w 0x1d403f87870212 0x185c14940758c2e 0x240c199882880ff 0xcbc47e899d0416))))) (q (q (q (q (w 0x239428080031172 0x37f42dd8e5e8157 0x2ac03f85008667 0x188c30b85008157) (w 0x15cc0d189028773 0x23f405580031172 0xe7444343e98ada 0xcfc4ed83370882)) (q (w 0x1e1c41485bb0a1e 0xfa4452810d0212 0x240c12c856d11fa 0xc45c83b90ae6) (w 0x1402084c12d0156 0x1d6055810900ea 0x191c23c8b751209 0x20a45f688d301e2))) (q (q (w 0xda45e284c91622 0x22e44d6899d01ca 0x140430b80750006 0xba40c8831c8213) (w 0x34dc15282a7120a 0x7641c4410d8516 0x307c3858143143a 0x30c434086850196)) (q (w 0x1be470c85c7021a 0x270c35f87190ebe 0x1ba449681050202 0x23f44818f7b0dca) (w 0xcec470828b1466 0x23fc46681c1118e 0x203c482410d8746 0x17c42b38d010aa2)))) (q (q (q (w 0x229430b8f890a6e 0x1d44728109021a 0x47400188b90156 0x1b4419e8ed28287) (w 0x1dac3d1882f0bae 0x1d8c4e6875f0dfe 0x9642dd842d0c72 0x34e447f88cd1206)) (q (w 0x2294498814303b3 0x1d44728109021a 0x47400188b90156 0x4340ec88a48287) (w 0xc45c807511ca 0x4240558193023a 0xc761ff845683b3 0x77c1e485bb04ae))) (q (q (w 0x70c02c8e150aca 0x2464287850d1b96 0x1bdc0ec85f7094e 0x1aec38a87310eb6) (w 0x6440cb81930286 0x233414f82a311fa 0x42408683a311fe 0x22e4055807511ca)) (q (w 0x7520a1c11d0006 0x125432f81e31212 0x202427a89ad133a 0x22e417c82f7120a) (w 0x229405f81430006 0xc45c88e5021a 0x2ac03a8109023a 0x1d47c488e48287))))))) (q (q (q (q (q (q (w 0x2aa46ed890483b3 0xe8c2fd81d91052 0x22e4472810d114a 0x1d4084811d0006) (w 0x3dcc41441d98156 0x7640a181df8dae 0xc45c807511ca 0x7662dd83d28287)) (q (w 0xa942fd8aa91051 0x50c03a88e50746 0x42400188b905f2 0x22e403a88e503be) (w 0x197c7c441438006 0x22940a18905135a 0x1d44728109021a 0x47400188b90156))) (q (q (w 0x2ae0d5896480eb 0xf9a084c2f11e15 0x37d42cb858b03b6 0x7ac0688086821b) (w 0x7ba068c08d00fa 0x2e4a0a1c2c90442 0x23820edc33d0b8e 0x6cc24941df8382)) (q (w 0x10920d9c56d071e 0x195c4b18c8b0476 0x7ae314853915ea 0x2b9c2ce819d0a81) (w 0x6da110c3010b3a 0x6de18b85770396 0x11c10781a5026d 0x7c42f541cb839a)))) (q (q (q (w 0x22b20e6c5cb1e6e 0x72c0f741f19e82 0x11a42d685ea8397 0x11ec61489b68477) (w 0x6212bc9190bf6 0x23a200cc08d00fa 0x4544f2407d8782 0x1d4478408d839e)) (q (w 0x5dc02587da8547 0xcde0dc8b56862f 0x4c4316829105b1 0x98436986ab0d8a) (w 0x135431e8cfa8263 0x7940ff426189a2 0x84c1b242918212 0x8cc207847486cb))) (q (q (w 0x24604880a5086a 0x32052c2a30fcd 0xba41b2423388d2 0xab614b82ac86cb) (w 0xc607380310565 0x1f6a073c773034d 0x33f21dcc89b004e 0xbc460643d38516)) (q (w 0xfae17c8a0887d3 0x2b520ebc2f903ad 0x2b4c0728647095e 0xff660f884487ef) (w 0x540058011010d 0x4620e800c8017 0x560fc80b11155 0x11342ec82610619))))) (q (q (q (q (w 0xbdc18f41f98212 0xbe4556426185f2 0x8b6522822c863f 0x23b45be826d0bad) (w 0xa240478a7c87ff 0x33f414f81e4811f 0xa9416a82a6880f 0x102e14988a085ab)) (q (w 0x2232207c20b1749 0x9fc1cd44158a3a 0x3204057439b882a 0x37c6d540af801a) (w 0x10562678a4512fa 0x20e220dc2370c3d 0x432211c1991a1a 0x11345a244258386))) (q (q (w 0x10ae3f787e304b2 0x23a21ec8391215 0x2ea222bc74f129a 0x19840aa44598ace) (w 0x133c69781559352 0x20ac0ae87e888bf 0x108c535888b08c3 0x344c4be8381017e)) (q (w 0x2d3c432446f85f2 0x14d411984738cd6 0x9ea119c88f0cd6 0x24ea237cd2f08de) (w 0x13ec17c84611c7a 0x29ac28985111e26 0x2c63184cd1a26 0x117c6978c6308de)))) (q (q (q (w 0x229222fc415099e 0x742230c1df03c2 0x37d2007c615001e 0x16ec55789d90886) (w 0x1f4419f8f0083a3 0xe5c54644438fde 0x2ba1cbc2591e02 0xe841708d4d0716)) (q (w 0x34ac23e8b7901de 0x18542408d1312fa 0x172c137823a815f 0x1cf40e68637041e) (w 0x16a423486651982 0x3074330888f001a 0x133c05740ef8016 0x8aa107c45f039b))) (q (q (w 0x108c485423b8662 0x14441c080bf1e26 0x1334689897d0a26 0x1e440d3426f8016) (w 0x4442408d2b006e 0x3c04198833f103a 0x200c119826f03be 0x69e4ef8ec718c6)) (q (w 0x34c043801919d9 0x9be240897d1a56 0x133c22f820f034e 0x2b8419541a7882a) (w 0x195467e8134841f 0x1a444a68109011e 0x1a41e3871d0e26 0xe7413d808f8c52)))))) (q (q (q (q (q (w 0x22d445888c30fba 0x3a1c3608c471172 0x2fc68983811402 0x216c13a804f12fa) (w 0x18542678d2b015e 0x207a195c00b0902 0x230c3ee889b0866 0xeec3ec438b9172)) (q (w 0xcac1c58ef701ee 0x133c2408d131a56 0x69c27d85cd0c2a 0x19b4138432b98ce) (w 0xe860e084fe8717 0x269c07986e70d65 0x7041458109054e 0x4261e986291b9e))) (q (q (w 0x2c267832b0999 0x1056322881e8657 0x69c64887071171 0x293452f44238c2a) (w 0xedc04f445f814e 0x272400d409f809a 0x16ec20f43b79d3a 0x35340fc88b4883f)) (q (w 0x1dc45ff88bb12e2 0x1e8c34887510eba 0x2b643d3879f0f42 0x2e9427d8381017e) (w 0x18a42668d1312fa 0x22c446188c10ce6 0x69c26788b9117a 0xe84084446f8016)))) (q (q (q (w 0x207441684d509a2 0x42605c815f0d1e 0x11d647785ef1141 0x4262678d4d0212) (w 0x11de4578c33114d 0x11dc0e08985043d 0xf3408b8aeb01e2 0x185408481d50776)) (q (w 0x2fc26684fb1a26 0xf3600584cf12fa 0x1f6c31481c106b9 0x2e944d683cd0fe2) (w 0x2c26784cd09f6 0x245c46d808e86bb 0x2df44ed408f822e 0x23c13685bb08be))) (q (q (w 0xd841af854b0122 0x7541ce83310cd2 0x1ec43608ba90496 0x133427d8d2b188e) (w 0x11405f8d130702 0x133c4be83d7009e 0x11600584810c2a 0x23e48580631159)) (q (w 0xa2c3228f971055 0x42404785bb08ee 0xe0426684fb008a 0x2bc4be80bf1a26) (w 0x116005835d099e 0x1d743b881f90fc5 0x1e843d18d4d0d22 0x30cc45f87e90f4e))))) (q (q (q (q (w 0xb743f587f10fde 0x108c23781a7008a 0x2fc26684fb0656 0x11600584cf12fa) (w 0x23e1e3839d0d81 0x23941738069114a 0x23f43d08d4d0e2e 0x318c4818c33117e)) (q (w 0x13ec21180450fce 0xf5c6898381099a 0x133c057832b12fa 0x24c3f440458016) (w 0xa4c26287d88123 0x13346898d2b008a 0x2c30a84cf0902 0x42634882d4808b))) (q (q (w 0x10a0fcc3010a65 0x8fc31240cd819a 0x1444289871084db 0xcae572804485ab) (w 0x14741aecec718c5 0x13321e6c04506bf 0x332211c00b099e 0x10e45b28aaf1156)) (q (w 0x2a9c26288bb0b22 0x1e841ab89310eba 0x13ec45f881f0f3e 0x16ec1e686290846) (w 0xcac45e87dd1182 0x1332066c615034e 0x75416a83cd8016 0x318c01b86151dca)))) (q (q (q (w 0x30cc45d446f8a3a 0x2c26684fb05aa 0x163c29b8b0088fb 0xe7401585570aa6) (w 0xae1c98c8307ca 0xcac460847d08dd 0x133c02281a7019a 0x3e5c22b8328819b)) (q (w 0xe0405f8e87009e 0x25f469580371a62 0x133c30a84811a26 0x226c00588bb0a72) (w 0x22ec0e6840f00c6 0x14b427d832b0fba 0x19ac239800d08d2 0x3342e6888b111e))) (q (q (w 0x1160d384cf008a 0x1f62027c5090da9 0x13346898d2b0526 0x9fc30a84cf0902) (w 0x83c11540cd8016 0x18d402786511136 0x7542a3878b103e 0x344c5d48c671182)) (q (w 0x2bac1d982e10006 0x34ac13a8615021e 0x34e4be80d30902 0x133c3ff84d71186) (w 0x11400181a71172 0x1142678d2f019a 0x736267826e819b 0x23041ae84cf08f9)))))))) (q (q (q (q (q (q (q (w 0xcae0e680030a3a 0x54418f801b0e49 0x222c33580ef1176 0x73400184cf0656) (w 0xcae5ee83ec81df 0x230444d835d8b76 0x734077823303c2 0x69c0228003019a)) (q (w 0x27bc6bd4045899e 0x13cc271800c819b 0xbc418086c881df 0x736005885c834f) (w 0xfc2119c00b0625 0x2c54743138016 0x9de00582768767 0x3721f8c00b1345))) (q (q (w 0x2c4dd40dd8016 0x115e0058e86881f 0x206a135c00b04d5 0x2c52444698016) (w 0x11ce0058a3c88df 0xb3a093c00b024d 0x2c0e942cf8016 0x6c600581b083a7)) (q (w 0xa6223ec00b0cb1 0x2c14142998016 0xde600583788507 0x72a163c00b058d) (w 0x2c02441cb8016 0x6de00581b68093 0x2d2005c00b0285 0x36fc20940e381c6)))) (q (q (q (w 0x259c0c541439796 0x62e17c833f146e 0xf1412681bd1431 0x1f143e38092849b) (w 0x20b4410809288ff 0x32440af868f1056 0x2222049c615098a 0x121605786fd1a82)) (q (w 0x1fc2049c0931de1 0xb743f587ef0122 0x185464884c50126 0x3a41cd84928127) (w 0xe6e4de84f50506 0x30d2248c8410ffd 0x12041cd44a18126 0x128404987dd1e1e))) (q (q (w 0x1fc420d80908737 0x1fac3f7839b0ce6 0x185404984a105ba 0x3a405a40918a3a) (w 0x297c17185248127 0x1a9435487190e9a 0x13ec22f42e3889a 0x185457584f7073a)) (q (w 0x2fc6b787f28737 0xb8c1cd80f1024a 0x3bc4034815f02d6 0x297c3a285248737) (w 0x2bac27b839d09f6 0x207220dc44d0c2a 0xf2c38e8a59043e 0x2d424b87b10702))))) (q (q (q (q (w 0x106c0788125017e 0x113403482e302be 0x326420d445f8902 0x30f2171c06905c6) (w 0x1a4c600809f08fe 0x311438a84fb0ea2 0xb401980070796 0x125c4be8c5b0702)) (q (w 0xb8c05f80c502ea 0x1a4226848108be 0x1f42016cef10736 0x37143ed809f809e) (w 0x188a171cf110fde 0xb4171439b83aa 0x2d4074848485c7 0x3a604e824b0f62))) (q (q (w 0xbe4215886f07e9 0x1f6c07487dd04b2 0x26465b8599013e 0x11343f582dd0a3a) (w 0xb417187f10fde 0x11404886150736 0xdf4198824a805b 0xb46848cde8123)) (q (w 0x3a626288e68133 0x127404c88ef012a 0x23a44628615008a 0x11d2171c02d11da) (w 0xd84208439b856e 0x92c17082db009a 0x1ec2026c48115d6 0x1dc41ff804d0126)))) (q (q (q (w 0x121428488bf0f46 0x18544d68ba9104a 0x23b42dd88ef0a3a 0x22d43f1839b1142) (w 0x127404a88e702ee 0x23b43f188e9118a 0xb4171809911de 0x21a45f8402d808a)) (q (w 0x196c1be839d01e2 0x16ec24086150676 0x22940be8090809b 0x3b1c47e88b9009a) (w 0x240c30a8c9104fe 0x207a048c02d1d8e 0x47c72b409386ae 0x18a419d80cd01d6))) (q (q (w 0x24c04cc2f90516 0x14fc65b417d8902 0x92e2dd8591169a 0x92c45d42db91fa) (w 0xb6e57282da85c7 0x34ec1ce86ad1055 0x1e344a688bf09f6 0xb8c17c8a3702ba)) (q (w 0x185413f82db06af 0xcfc6fe42db98c6 0x28dc3c6894d0fa2 0x1f9c57287dd05f2) (w 0x335216dcc6305b6 0xb6c3f7890315ca 0x246022802d0122 0x23bc45a820701d1)))))) (q (q (q (q (q (w 0x185424e8ec715ca 0x24447288ed11d2 0x2022048c02d008a 0x3a605f80c51ade) (w 0x218c3538bf70f15 0x229430e828b0382 0x120430a8dc50cc6 0x55445c40e981d2)) (q (w 0xb5423440e981d2 0x2e240aace2d09d2 0x240a074c48101d2 0x2d43d842db85ce) (w 0x23a141c4f70506 0xe643d087870e2e 0x223417788bf0702 0x3c242828309f6))) (q (q (w 0xb6c452890318c6 0x23e03480e918c6 0x32141c66f0375 0xb5628982d509ce) (w 0x26446042838506 0x1204022828302fa 0x1ff4062825482fb 0xc32141c0b9115a)) (q (w 0x1e640c989530d22 0x1a2432189f10eb6 0xb6e18f81938c52 0xb6c40881691181) (w 0x2b943d880b5017e 0xe740be84370506 0xf3427b8d3b09d6 0x318c047886505aa)))) (q (q (q (w 0x1854022849d01d2 0x23e0488069005a 0x23f41258ab912c1 0xd5c66a40e99206) (w 0x3a4772866f18c6 0x11404781d50c3a 0x23e048802d0c2a 0x1ec452c821f0fb5)) (q (w 0x2fc32180b50f32 0x318c18182550c52 0x13a4078839d0f9e 0xf3427b8d3b09d6) (w 0x1fac16e861505aa 0x318a074c7e70fde 0x3a43f48ec70496 0x23c3f787e710ca))) (q (q (w 0x23e048802d008a 0x18740ea82d50375 0x3a643286150cde 0x239407482bf1169) (w 0x244016808f0fc6 0x23e001822c805b 0x2b84446820f179d 0x2bac1708af91ba2)) (q (w 0x444115838313f2 0x2042048c4811b06 0x23a074c8c102e2 0x5f601684811b06) (w 0x4b44f080db0fe5 0x226206dc171025e 0x4b6016800302fa 0x1854048804d1149))))) (q (q (q (q (w 0x22e413f88fd1206 0x23f412589050006 0x9fc022812d1206 0x11bc097404d805a) (w 0x9bc29383b51112 0x42c00c86150c42 0x36a026c02d009a 0x23bc65d88e502ca)) (q (w 0x6430a849d040e 0xc45a88e90216 0x134476827f11ce 0xb82026c02d008a) (w 0x38c6e88313021e 0x19cc0ea8d8301a6 0x185424089a90c46 0x1942048c10b0006))) (q (q (w 0x182c1078f290a8e 0x2be46c1878b1ba2 0x2bac17081d50ce6 0xe0c4ce89ad0456) (w 0x12040ef86f50222 0x24604880030c2a 0x1be4417833101cd 0x229417b8111061e)) (q (w 0x22e423081df1012 0x24608580030122 0x18a432181e1063d 0x330c18781510f1a) (w 0x16ec195889b0222 0x1e6451b40d38006 0x36e19d82f903ae 0xb402681df01a5)))) (q (q (q (w 0x8ec40e40e7808a 0x5440c582f907ea 0x34c07382591d8e 0x114016804d0122) (w 0x245c0b88d1c8123 0x23043de890281a7 0x36c0a840e78006 0x11400188c11d8e)) (q (w 0x2042026c02d009a 0x4444188157019e 0x2304073804d115a 0xb601680030122) (w 0xa4a026c5bb0829 0x2543f440918c2a 0x2d3416f878c819f 0x20aa073c6290a72))) (q (q (w 0xa2c07387e90866 0x2e404a88a681cf 0x244016410f886e 0xa2c0a1882a825b) (w 0x1fca0a1c56d009e 0x2fc0628d6f009e 0x188c1dd81170286 0x13ec60a41438c2a)) (q (w 0x5f64968c4b043e 0x45c0a1804f1065 0xeec08b809f0776 0x1854617812d005a) (w 0x3cc63589848287 0x18fc15386cd0b2e 0x1e3436b83411812 0x5f41f686951b9e))))))) (q (q (q (q (q (q (w 0x2e414585bb0c52 0x45c30a81c1056e 0x205407340f38776 0x11407980bf0c2a) (w 0x4b401683bb022e 0xeec08b809f0286 0xb9a04fc12d005a 0x39e1dd8117006e)) (q (w 0x39c7178dff0fd1 0x45c0968143013e 0x22ea04fc02d0776 0x39e48688a71b8a) (w 0x12624080490165 0x20e42fa8ebd0e9d 0xc6402483811f2e 0x142429d800d05c2))) (q (q (w 0x185444d881d0cc6 0x922024c4810a3a 0x10c41d3839100f6 0xfc417086930f62) (w 0x1e2405784e11ba2 0x18545f58049188e 0xeec08b85bb0a3a 0x130434940498902)) (q (w 0x10e203dc28107a2 0xf742fa839d18c2 0x1bb41c8807b06fe 0x3c13a8d2b074e) (w 0x1244578c470c46 0x14741dd81170c2a 0x1266ff80e70902 0x1a4c1d684c10021)))) (q (q (q (w 0x3e0c499839d0e1a 0x1b0c4e6805717e2 0xe0441c87570e9e 0x2fc55e897d0266) (w 0x37fc07381990092 0xeec08b849d0902 0x234412a880a8023 0x6642c882d68093)) (q (w 0x1ec5cb8048815f 0x34ac1d386ed0722 0x2bc311800f04ea 0x311c314863b0c2a) (w 0x122c1f840498902 0x115c3bf8aeb053a 0x2af44be81330722 0x43c6238049017e))) (q (q (w 0x10dc30a8dff1902 0xeec08b851d093a 0x33a008c0110902 0x1f6c6e287f11bfe) (w 0x10dc1dd82dd0fba 0xeec08b8011093a 0x318c76388a48023 0x1ee0088961135a)) (q (w 0x37fc52083f9114d 0x124134883c815f 0x16ec0578dff006e 0x127421b83bb022e) (w 0x27c008807b0c52 0x46096802d008a 0xdc55c40499b56 0x4601680110092))))) (q (q (q (q (w 0xb400880370fcd 0xdc48140118092 0xeec1ae81168093 0x1ec244889a80f7) (w 0x3c9a03dc0030122 0x1bd204fc6b905d6 0x1ec04881df0912 0x2ce01b88a4815f)) (q (w 0x2bc048807b03be 0x44244802d0022 0x36c06940af805a 0x33c24488ac819f) (w 0x2bc024809100f6 0x46022802d0022 0xb60f78a1b026d 0x1c1c024cc710021))) (q (q (w 0x1ec13c88b880f7 0x42024c0110092 0x5dc024407b98ce 0x3cbc6a88bc6815f) (w 0x1e3c3e4858b04a2 0x57441581990a72 0x10dc36186910ea6 0x28dc06d87990f26)) (q (w 0x1a403d8c6305f2 0x239203dc045093a 0x9ec22c807b04f2 0x1ee05780490022) (w 0x1f9a024c049141a 0x4403d804904f2 0x442b98ba88093 0x8c45d40498092)))) (q (q (q (w 0x1d4435f875f0ace 0x1b943748cf11386 0xd1c51d82bd1186 0x28a203dc28b0382) (w 0xb84003888d1a82 0x1854240838313f2 0x226c057c9bf0222 0xc13d881f00f6)) (q (w 0x17c450840cf8a3a 0x13ec1ce80d38636 0x70414584b70972 0x1bd42db8d0481cf) (w 0x33c28e8d23015e 0x2d8407340cf84f6 0x270c6f788fd01c6 0x9844528df90dca))) (q (q (w 0x20a445c80af067e 0xc30a848104f2 0x244057c0cf04f6 0x33c03d881e819f) (w 0x15cc4ce407b8006 0xc03d889a81c7 0x310203dc0af01c6 0x38441f281270726)) (q (w 0x1f34409808508e2 0x8c0bc8171121a 0x270c3a886bf0ebe 0x70451986e50dd2) (w 0x2bc2b98fb101b6 0x1ec37a80cf00f6 0xeba011c0af01c6 0x36c631407b8006)))))) (q (q (q (q (q (w 0x2bc011807b1f62 0x8c07180b3019e 0x1140088049015e 0x16642148cf48023) (w 0x25747068ab30dae 0x18a406284d309b2 0x217a011c3030516 0xe8c2dd89cd066e)) (q (w 0x22ac608821c808b 0x1d3c3b587a3164a 0x12f4286875f0f1a 0x10b473f8539008a) (w 0x301a022c5910c52 0x126181895d0db6 0x1ee73f89cf0af9 0x21620284011245))) (q (q (w 0x18a41d4850d0871 0x379c3738b92815f 0x21620480848167 0x10e405385f31d41) (w 0x1dba053c3a90a1a 0x4e12c89d70026 0x336467a85c30165 0x2ce18082f10a1a)) (q (w 0xd246fa8449083d 0x3272067c629134e 0x86c00e85590dbe 0x18a414582c10c62) (w 0x3c7a06dcc8b1262 0x1cdc7c040e7936a 0x1b3464e86810dd6 0x22c3c686d70436)))) (q (q (q (w 0x18a414580c70182 0x1a2c1a083450a06 0x3ce2c58bc68117 0x24c4060821b0261) (w 0x1b9455982391386 0x368419d8c53160e 0x18a417c828b01fe 0x249c50982a4821f)) (q (w 0x49435186a11386 0x28dc1a786408223 0x66414841278c52 0x7e41558409047a) (w 0x270c34481ff129a 0x49417c86a30d42 0xa2c0e08562825b 0x2a9c4ac85d88263))) (q (q (w 0x190420184068267 0x50e3c686d70e82 0x113429287430e5d 0xe8c0e080d282fb) (w 0x283c68c40d38516 0x19e22780670746 0x62e63686e71e41 0xfe01f8c69043d)) (q (w 0x201205bc3a3016d 0x1f920ddc811128e 0x8c06641d782d6 0x8e3148303018a) (w 0x1f42066c00903ad 0x23e0b58159011e 0x300c3e780030921 0x3574052408f811e))))) (q (q (q (q (w 0x67a047c011011e 0x67e30e85ff0c06 0x75e3f580031179 0x7863f880031185) (w 0x81e3f480031175 0x83e3f880511219 0x2daa10dc0030fb5 0x30ca10ec9cd129a)) (q (w 0x124479422b8a06 0xd3447d8625046e 0x8e6337828b0022 0x24b411c8c8f043d) (w 0xc0c0628d7b0dae 0x8e6008834d11f6 0x8e411dcaef1145 0x8e600888f9116e))) (q (q (w 0x23a11ec22f18c5 0x124473424998f6 0x1f1c01140498516 0x1240b3836b0426) (w 0xcc43378625046e 0x12618180c51566 0x12445a88bd0045 0x2284784842c8047)) (q (w 0x8e05c80230093 0x35ec36b892d043d 0x14c088421f81fe 0x4410f88a100d2) (w 0x14e1818239018a 0x59c1b582130f95 0x2304559866f0662 0xc0c0298023115a)))) (q (q (q (w 0x23c11c80c50492 0x25c402282e28047 0x22c430b8623098a 0x2bbc45a8045917a) (w 0x442029c23918f6 0x2bbc45a806915e6 0x8e463d830300a6 0x23c0118cb5018a)) (q (w 0x14e00487e48047 0x142c26c822119e9 0x92c29c80af09de 0x8dc31482070872) (w 0xc0c0eb82dd0c4a 0x84e00880530746 0x19bc10982c50fa1 0x4402980030fc6))) (q (q (w 0x8c63d80030fb6 0xaec6fe4213811e 0x37d211cc5bb129a 0x3d9c5af86410a1a) (w 0x1a444a68799117e 0xa2c6e782a50dae 0xb7412ac6290b76 0x2a4a130c01100a6)) (q (w 0xc0c130881f028a 0x226c011801100a6 0x84e0478c7b0426 0x98646080030fdd) (w 0x318c4b8806f103d 0x1be4ce851d1986 0x1e3436b8aa70619 0x133c36c827d043a))))))))) (q (q (q (q (q (q (q (q (w 0x2b643d0875d0326 0xd0c16c421d8c52 0x2a9c32186c90282 0x6f40e185f90cf6) (w 0x18e406180c91262 0x1d7410e879f16ae 0x207c2878ad90f42 0x16ec314806f03aa)) (q (w 0x14c0eb82dd133a 0xc0c45a82610022 0x14743ee8cc318c6 0x8c130821315de) (w 0x1be0b48023811e 0x31ec2e781571039 0x2092064c023011e 0x20c0c4414182ae))) (q (q (w 0x1fa441581610f8a 0x20e1d1832f0d5a 0x239a0c4c01100a6 0xbdc0c4806d065e) (w 0x136466c81d08313 0x64e0c981f909a6 0x2dbc4eb84210849 0x1dc452a8b571ece)) (q (w 0x1e343ca89cd129a 0x64c0618145146e 0x3c040ec8335067a 0xe8c12c82f70b76) (w 0x4402982dd0b1a 0x50463d818904b2 0x1bc011808f0192 0x30e0ab883080df)))) (q (q (q (w 0x9b2011c02300de 0x31412a406f8cde 0x96a064c0b90606 0xc0c06487dd00da) (w 0x4403788b71136 0x141a064c3bb022e 0x22dc451866f1c5e 0x61c75441418022)) (q (w 0x229c0c3861c828b 0x15f20c3c3bb1d4e 0x61c0a5c1990296 0x31410f889b0cde) (w 0x81a0c4c3030c76 0x1f6c3378e2f028a 0x96a0c9c63b0fba 0x64c00181c3945a))) (q (q (w 0x3240a083bb0312 0xf6a064c3bb022e 0xe3c09084cf05a2 0x22c42b68bc303a6) (w 0x626062811d117a 0x52e0c4814b1175 0x2bbc0a581c30fb9 0x45c064807f0776)) (q (w 0x92404780230776 0x7d42e787da8193 0xeec0b4806d05fa 0x9240118303011e) (w 0x52e06480c30192 0x20aa0c4c02300fe 0x349c0ab81938786 0x924064814b0046))))) (q (q (q (q (w 0x8e06480c30312 0x19bc31282370141 0x20140a2880a8143 0x1ff40508f411c5e) (w 0xc3e7866f15de 0x44403822f1026 0xcbc356880a8143 0x5162e787fc8193)) (q (w 0x4440383a30192 0x512064c0a10ffe 0x1ffc064880500fe 0x204404782490142) (w 0xcfc3f940c98046 0x20443ff82f91e02 0x324124808f0142 0x23ea011c0231022))) (q (q (w 0x13d41ef408f869a 0x13d420740a18642 0x251c63189610642 0x28447740c9811e) (w 0x3e3c45c40c98192 0x8c04780c9028b 0x191441940c98022 0x198c0f088af0b76)) (q (w 0x52e03f826d12c2 0xa4c0c4c6031b05 0x230c44d804d0fba 0x32403f814b1172) (w 0x10fc3db404d8046 0xedc47e414b82ea 0x89421a814b114a 0xf641728231001a)))) (q (q (q (w 0x161c0cf81b3077e 0x28c1438dc51772 0x8c19084f50cc6 0xa340de81fa8147) (w 0x10bc20982ab17ea 0xfcc12880571826 0x14e40cc883917a2 0x1b5c3a7876b121a)) (q (w 0x185c7518af10d72 0x16ec21f8503115e 0x318c48988df0776 0x324011813d0146) (w 0x28e008808f009a 0x67c3ed83b712e5 0x78427a86631b8a 0x13401180030146))) (q (q (w 0x1cac051c0c90776 0x207c027889a8297 0x1f7406f8d8303c6 0x22e446182870296) (w 0x13401180c90146 0x23040508916809b 0x5dc026c023009a 0x2860268ab9009f)) (q (w 0x1a7a051c45d0019 0xe3c1f284930c1a 0x37c00c812e8193 0x8c3f18aa10033) (w 0x624205414b8142 0x93c6c141898fb6 0x67c76687d0833f 0x52c11f807f0312)))))) (q (q (q (q (q (w 0x294011808f128e 0x52e02680110142 0x34120c4c67304d9 0x4405080a50296) (w 0x35140d9414b809a 0x37b43828388833f 0x1ae4389872300be 0x2b4428584490d42)) (q (w 0x16ec21685c11d1e 0x23fc46680690746 0x79c0738f6680bf 0x29c5188b19037a) (w 0x23f42dd819912ee 0x96402f88e5033e 0x13d4008808f119a 0x8c0278abb18c6))) (q (q (w 0x1340a58011011e 0x37c0f18d82809f 0x209414387d1103a 0x29401181df02ca) (w 0x13c008804d0296 0x1a0421383fc80bf 0x1adc03085bf0196 0x41405b81010002)) (q (w 0xe8c16e82590382 0x251c02f40a7889a 0x4402780a5011e 0x343c0bc87cc80bf) (w 0x4c4065c8af016f 0x29c06540e78746 0x1fc4489813d01ce 0x12546a281e2814f)))) (q (q (q (w 0xbd404f40cb81be 0xa2c00081f3053e 0x83c0cc80b7115e 0x244c3f880a711de) (w 0x52c02780a500be 0x134008808f0046 0x1d3c028843c809f 0x140c75f8a7311da)) (q (w 0x78c36c81d480bf 0x27e06f899d0196 0x27c4568b5300bd 0x360c24d83810032) (w 0x2843f780df1542 0x13c481891709ea 0x440478023009a 0x44621404d98f6))) (q (q (w 0x17e00888f1009f 0x162400e8d351ce1 0x140c505828b01fe 0x27e4a38a76803b) (w 0x174c2468993143d 0xe8c2dd86291c26 0x1e34216850d0a16 0x190a050c76b0e26)) (q (w 0x28422480b309b6 0xe8c31482390f1a 0x29e216850d0a16 0x27c059cf7511c9) (w 0xd94602409f80be 0x74198816d0f8e 0x2eb431d80ff1292 0x1ccc3a4840302ea))))) (q (q (q (q (w 0x296435486911262 0x1e9c3cf87a10f4a 0x1fc31485031bd6 0xb9c452401d8b76) (w 0x13404f801d00fe 0xec42ca401d80be 0x20406483e11cfa 0x17e11f838f01ae)) (q (w 0x1f60b6895900f9 0x5e598899b002d 0x19ea00ec01d1349 0x37cc4e58c2901fa) (w 0xfa43648df50c7e 0x20641084fd0a42 0x24a434c84d504ad 0x214c1e085d90102))) (q (q (w 0x249c14287750e8e 0x293438c86911262 0x93438e87150e26 0x1134034815f14be) (w 0xea434d40818746 0x148c1e2810d1092 0x190c5058f8109a2 0x1ccc3b88aa70c82)) (q (w 0x1e843d186911262 0x18a445f87a70f3e 0x1340408a76813f 0x2bc2040c01d009e) (w 0x67c2b684f31892 0x140c02740b7871e 0x35c7be80868193 0x3a9c23b802b071e)))) (q (q (q (w 0x17440c985bb0776 0x111431e846b0882 0x27c3cf83011262 0x18ec21f88bf1866) (w 0x13c04080c902be 0xae011804d003a 0x185c578822b11a1 0xf0c483409f8172)) (q (w 0x10fc2818c331152 0x13c040809f0056 0x23f2015c04d003a 0x2cc31d8c33016e) (w 0x4401588f11eb6 0x269400e804d0046 0xae001881e803b 0x140c052404f8fa2))) (q (q (w 0x20600e801100a6 0x287415283a50949 0x1c743898691124e 0xc45a409f8516) (w 0x3264a380b78fc6 0x1c2c00f869700d5 0xec5318f6b0792 0x24243ed8087013e)) (q (w 0x113409e87e9065e 0x216c0bc801910b6 0x1cc43658b0a8033 0x24644b5819d0cf6) (w 0xf5c23c8f990076 0x1c8c24d8493017e 0x29a400b8381070a 0x1f400c85390b22))))))) (q (q (q (q (q (q (w 0x5f41d184cf09aa 0xb74226862b02ca 0x32434e82f906a6 0x29402680530046) (w 0x5e0408011003a 0x189433980410435 0xeec00e81d7040e 0x5c02f807f047e)) (q (w 0x44011804d0c76 0x38f475c40198102 0x20417c863b00be 0x4405280170032) (w 0x5e0268023003a 0x1f8a00cc28b1235 0x294029801f928e 0x1ee2020c011003a))) (q (q (w 0x6444d8d0f02c6 0x10400188b50056 0x7405280530046 0x14a020c0170022) (w 0x7400880a5128e 0x6fc0108a2e80d7 0x8142258a168043 0x65c01085f308f6)) (q (w 0x41e98d37143a 0x343c450828b0382 0x107470e81790f7e 0x1ac47382a1001a) (w 0x96417c82dd027a 0x283406f8d1b1a4e 0x134029835300fa 0x7400880a50082)))) (q (q (q (w 0xb2a000c023002e 0x133c05e846b073a 0x867178207033e 0x185c3118c3312e5) (w 0x207a020c3bb0fb6 0x226c68787b902c6 0x140c01080410006 0x29402980170002)) (q (w 0x8c026801d0022 0x10602685cf0043 0x532035c11b0fb5 0x13cc0c783d700e2) (w 0x1fa41c7819f0b2a 0x4a2038cd270c76 0x10403580711a1e 0x41dd80211a4e))) (q (q (w 0x740268023002e 0x43de82608003 0x6008801d014a 0x5e45e80a71169) (w 0x4f40088d29116e 0x4275851d009a 0x7615b80b90046 0x8602680111871)) (q (w 0x8dc3124041885a 0x22d4473866f00e3 0x7427d80010082 0x3d4c69582fe8083) (w 0x19bc29a86210c06 0x14f400b807d89d6 0x1474026813d0082 0xadc05c80230002))))) (q (q (q (q (w 0x1c403e40178042 0x5c44d40218cde 0x4445b804d008a 0x8c0008021116a) (w 0x10623e87dc802f 0x8c0008021002e 0x1162e7804c802f 0xcd40214071802e)) (q (w 0x13bc5878043867a 0x23cc03ec9b30d5a 0x4447a88a3065e 0x23540e4408185f2) (w 0x1dc42b281db0da2 0x1e544e6894d1f0a 0x16ec1d181270142 0x27e216850d0a16))) (q (q (w 0x27c483832f1151 0x13ec29784410996 0x147409e842d0d5a 0x5c17c80810746) (w 0x4038802309d6 0x1f44734081809a 0xbe447488a1065e 0x5c02680710102)) (q (w 0x173c04187da80e3 0x1c4029847d0fc6 0x1340118011002e 0xe841ea40178002) (w 0x4447a88e3116e 0x22fa038c2b70172 0x1c45438a590f4e 0x5c026801d09f6)))) (q (q (q (w 0x8ec45b401d808a 0x24c408688aa808b 0x1c7438a80cf0d22 0x4cc126803b01ea) (w 0x11040438e8f1856 0x22f445d852f1212 0x142c2878d291162 0x1ec216839f09f6)) (q (w 0x1a449e84eb0c52 0x2bbc450403b8746 0x44022803b116a 0x5c000804d0046) (w 0x574413401d803a 0x1ee00e80110077 0x14bc22084cb0025 0x349c2dd842d09f6))) (q (q (w 0x7403d82bf09d6 0x5c0008023009a 0x37d43b58f028027 0x2734129834119ea) (w 0x2c24199850b0a1a 0x16ec05e8dcf1db6 0x761d181c10c52 0x3dec00c802b1e7d)) (q (w 0xb7400e402b8516 0x2bbc3ed401d83ae 0x74020807b8006 0xbe4221401d816e) (w 0x4c029847d003a 0x40268011002e 0x24c44d40138046 0x1fc03785cf002f)))))) (q (q (q (q (q (w 0x7602680010026 0x13bc58789b30085 0x7445488a716d2 0x17c037801705f2) (w 0x18ec011801100fe 0x5e0098001009a 0x19bc54084fb117d 0x38bc52c88bb0f4e)) (q (w 0x13415b8141150e 0x13ac0098017033e 0x30ca00ec0230002 0x2bbc0c3804189f6) (w 0x10e31d866f1502 0x2edc3dc80410309 0x6642be87570d86 0x13400e80431176))) (q (q (w 0x13ac0098017033e 0x3baa00ec0230002 0x5c0cf801d1a4e 0x42758013009a) (w 0x1bc3ee40178046 0x32c3ee401d88fa 0x81c717807b1136 0x13ac026801d033e)) (q (w 0x5c00980230002 0x1fc02f82fc803b 0x1b431d80230022 0x7417c83bb0002) (w 0x10600b8013009a 0x67c3f480cb05f9 0x7417c806d0082 0x13400983bb002e)))) (q (q (q (w 0x4e011800109d6 0x98457781f10041 0x43a00bc8ed1182 0x5741f7850b02e6) (w 0x5c23e893a803b 0x4009801111f2 0x743f740218046 0x4f403f847d115a)) (q (w 0x1061dd8117121e 0x10e1dd8ee9022d 0x1fbc0658ac51061 0x242c3f086e50086) (w 0x45c17c8041033e 0x4c47c80210776 0x8c008800109d6 0xe2c45b4001809a))) (q (q (w 0x27dc009c0010022 0x2e2c60b40218022 0x26407584cf0f3e 0x187430186171146) (w 0x18a401088f10cd6 0x23c17c80010416 0x1f02009c0110026 0x10cc451826b02ea)) (q (w 0x23c0b58807104e 0x400888b70cda 0x23c403880448043 0x445b8cab0042) (w 0x4401d80130022 0x8607f81108027 0x6e4348813902dd 0x140c2c48a470e72))))) (q (q (q (q (w 0x1943d682451052 0x82c4a5802100aa 0x8600983a30002 0x356c011c16b0ff9) (w 0x229444d80d50bfe 0x860108001115e 0xee3d581751011 0x10645c81750f71)) (q (w 0xd42ff8d5b1065 0x314000803b0082 0xee00983a31296 0x20cc3f989e9103d) (w 0x44a5803b048a 0xee06280130746 0x226c3fe830901a9 0x84062803b115e))) (q (q (w 0x86000820b174e 0x10632f866d1185 0x84174822306d9 0x422010c0010082) (w 0x71439c894102d6 0x3fc01d8a470952 0x226c28183a30516 0x4c01088b9117a)) (q (w 0x41058041174e 0xe342ad884a8043 0x22d201dc503124e 0x84021c0f71312) (w 0x31ec00080410b9a 0x1362fe8ab28043 0xec045878d1809 0x13441480ff0c76)))) (q (q (q (w 0x4c1d1894b082e 0x88c1058ba70172 0x2eb4452404d8002 0x41058ba7009a) (w 0x29643d280da809b 0x1cc439b86a10dae 0x3fc2c4803b0e72 0x226c28183a31b9e)) (q (w 0x18a402688b9117a 0x82c5d380b90026 0x42e680430002 0x19b439540438042) (w 0x2021c0010086 0x252c40f404d8716 0x1b9c32e40558746 0x207c28783470176))) (q (q (w 0xa44bf8a430b72 0x18a402a88b508da 0x187430186171136 0x18ec021866b009a) (w 0x410580130042 0xdd407c88288043 0x1bac39b8a590f4e 0x10e01080131b42)) (q (w 0xa941748bbd0319 0x26f4404404d823a 0x13602680bf018a 0x134631895d0039) (w 0x239459b85ff0c06 0x1e9c1ba88ff0086 0x1bac52c89c30e6e 0x42e68da10dca)))))))) (q (q (q (q (q (q (w 0x76009828b0042 0x3bba021cf0d0041 0x1ca00ec021003a 0x13617c8da10c52) (w 0x17fc66389970629 0x4105861d09d2 0x13200ec01d02a2 0x4c30e804d8c06)) (q (w 0x7401080010416 0x82c5d3802118b2 0x19ac021401d8002 0x303a00ec001003a) (w 0x3d0440e40218022 0x10e00e801302be 0x3fc4d080291175 0x10c07b88b51136))) (q (q (w 0x7400980010b9a 0x1edc2758b388087 0x20740a9815b0ffa 0x47a088a500ab) (w 0x17e0218013003a 0x3dc45a8bab1171 0x42e6804300be 0x17e11e88a48087)) (q (w 0x740218f4118b1 0x5dc02140658026 0x8bc4c488e480db 0x23f2038cc630cbe) (w 0x229447280630052 0x13445040638b9a 0x18c3358bab0c42 0x10c032806d00e2)))) (q (q (q (w 0x10e0008013003a 0x40b584730fe5 0x3ca026c15f0086 0x14e46d682210d22) (w 0x18e06087390332 0x1360af804d103d 0x457784731ab9 0x2ce2032c04d0086)) (q (w 0x207c66981531c36 0x402680651172 0x160c7c58c24809b 0x2ce466740658b02) (w 0x574000882909d2 0x30aa036c04d02ee 0x1e4c38b8a53063a 0xe8c285850d024e))) (q (q (w 0x12ec19a81e480fb 0x328c4c98201123a 0x1bfc36189310f4a 0x12a439c87310e6e) (w 0x18a417c83a31256 0x49c2fd89ea8103 0x20e17c86f71232 0x1e9425d82011091)) (q (w 0x1bfc361869103fe 0xbe439c87310e6e 0xa943cd8c8a8117 0x246404185fb0b8a) (w 0x1a407e811f0116 0x20e0b482f902ee 0x12a404080c700c5 0x5cc03e8083025a))))) (q (q (q (q (w 0x318c17c862902d2 0x1a400085cd00da 0x7402681770746 0xca446840638026) (w 0x187438a85670ea2 0xddc4668a530cd6 0x74009800106e2 0x33fa034c0430c2e)) (q (w 0x23fc43d89070cd6 0x1340bb806900c6 0x185c00e80010746 0x132031c0130086) (w 0x2b7c472406982ee 0x2cda03ec0290ace 0x239c47e80838cd6 0x166c68f408b80fa))) (q (q (w 0x25343a9858b03d6 0x1e343c98691139a 0x142c28681270f32 0x14e4110819905f2) (w 0x17434040938c52 0x282c48e83591202 0x1aec398879f00ae 0xbe40b48093197e)) (q (w 0x13411081990026 0x18c0458539003a 0x18a400080430c2e 0x4e034806d18c6) (w 0x15e46280831199 0x22c02b89210025 0x134034806d18c6 0x185c00e800100c6)))) (q (q (q (w 0x3da450e40138086 0x1b5c00ec28b054a 0x36ec7188101020a 0x140c0b882f90676) (w 0x10e008801300a6 0x252c312866d0a99 0x4c029804f0746 0x136000820b0022)) (q (w 0x22ba02bc2710001 0x207202ec8331ec2 0x267402e81650086 0x4c02980570cbe) (w 0x134000820b0022 0x162c7978bc68087 0x1cc434887510dbe 0xb742548b830e72))) (q (q (w 0x4400980530746 0x32ba026c5390332 0xba414f86d7124e 0xa2414d827706ce) (w 0x2747a182070bda 0x1f743ed866d0c2e 0x4c02983a30002 0x38dc02640578022)) (q (w 0x1ffc29c80df0442 0x159c0ac8629040e 0x226c4d6899d0082 0x75c00080570006) (w 0x4c02980190a06 0x10c009804f0022 0x13444a68c268033 0xa7c1f5859b0dae)))))) (q (q (w 0x14c28182dd1442 0x18a417c80110026 0x2a64398404d8332 0x17ec1468a25026a) (w 0xb7429c8221009a 0xbe4008801300a6 0x15e2e285c70c52 0x19ec0a180a9084d)) (q (w 0x134439180150162 0x1d0432186410806 0x1cc449386911262 0x12a402c80610e72) (w 0xb7400085cd0102 0x171c31482f90a06 0xe8c55180570b8a 0x56008801300a6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966133),(1,1581209),(2,6003756666483628574841076931772422),(4,14362550358),(5,609136623999638260204197675048),(6,14631420108),(7,118209782112297),(8,1761333),(9,434201),(10,309517049934562005208046837782),(11,72543851112517164434382912),(12,53331213418549),(13,454896551404675113),(14,762589200116469023058555977734),(15,7379382238756098203672),(16,6510338101),(17,819740900598399001),(19,12953264180),(20,16175112393),(21,3210062266786323537961),(22,8560109002102114910248),(23,1031430429486719028),(24,8117414167029220417588),(26,135256105033768),(27,15101255881),(29,15237447501880391573526),(30,963854438668697652),(31,30527517015309056485957654),(32,141303418421312),(33,53331213328424),(34,1013427569674420278),(36,900819988616241206),(37,12281454644),(38,170158797780176935779895153684557907460137),(39,4295213080),(40,15369576601),(41,14362001432),(42,1085491217468669977),(43,2535576055185441056392647599890473),(46,138550679928919),(47,100063880413238),(50,58830181032009),(51,29319919505393918329298961),(53,819710112595099672),(55,123708548587560),(56,132499473432648),(57,94001730670565404002672693),(58,123155570753623),(59,110510113611816),(60,1013396233592930334),(61,123708010577944),(62,1108018014853005384),(63,13490380840),(66,4169459612149284053069),(67,9798992004),(68,110511187370024),(69,1108018006195961928),(70,968374534258720808),(71,14362312790),(72,14430052392),(74,2535581006945598197925843233734722),(75,14429905049),(77,61579832393792),(78,869299743725125656),(81,981899631423725713),(82,123159664394264),(85,1031424929914322984),(86,436896996973273113),(87,563012082606989391),(89,1008916275277856855),(90,125908510998661),(91,109955995140120),(92,1491011),(97,131948912058397),(102,117654254436381),(104,1049422835011190824),(105,28412966823209472417505321),(106,139104731668520),(108,10000425012),(110,1153027619291512989),(112,84122371399732),(113,16174882999),(114,10268876852),(116,1080969474155085921),(118,10000310324),(119,14832746653),(123,12952928328),(125,3579060201954503745577),(133,118210923012243),(139,131948912115776),(141,819739251532431414),(144,123709689569481),(145,72543444770686603943551014),(149,10470228033),(155,1044931881580167208),(157,3726634156192776372255),(159,14020088513049064087579),(162,8855446071661164159040),(164,968380034971336758),(166,123155504037953),(168,16913277052),(170,1139536614907371669),(191,72846488539933675336630447),(192,4501446954581060010003),(193,139103322169492),(196,9298240000218975698984),(197,37782510923150869070733353),(198,123155772538945),(208,18777495591302951449146026684263497767),(209,508962287592595497),(210,95118829191208),(211,14610384314609596538926),(212,90718635196456),(213,125905154768936),(214,1860048775021256726),(215,5192920853160968408138134008954919),(216,72544109497566629081940020),(218,1026915284114505769),(219,9076667382909312073768),(221,8855337961074476113948),(229,70124560519167615516966952),(230,1153054008711503924),(231,100616522227752),(234,1080992018976014377),(235,7181172760),(237,210015110045743),(240,138546787123224),(244,128104984256552),(246,67076987740207),(247,1044931881714614312),(251,1085491218207965359),(256,14094753692918695297071),(257,10537345174),(259,125351036977176),(260,135802303840308),(261,16175145000),(262,1878069771674361924),(264,1031427681042202664),(268,1724926489730007071),(272,4612235513113841410093),(273,132504104607784),(278,12886179937),(279,2072801),(281,139100905914420),(282,869298640253255708),(283,15638241320),(287,15638011944),(288,132506789388328),(291,132503030849576),(293,563012082607030345),(301,864775247806136384),(303,123615026459538941398024208),(304,131948912050200),(305,277330607695589446404865884176),(306,11007057972),(307,900805692213436441),(310,17181515816),(312,17181843496),(313,16175079464),(316,16175079639),(317,16174997544),(318,100615582834820),(319,15369691176),(329,16510427176),(330,12282388532),(331,12550823988),(332,7932969247040047595572),(337,123159664861280),(340,824242853374230568),(342,103366643712052),(343,103366039601204),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(354,4612194973017727901727),(355,1135039062862274612),(359,139104395730996),(361,37783101282031965806452767),(362,1031448024693031127),(366,548888),(368,1108003719927685270),(374,508958439301898281),(377,106115556941876),(381,114859759342613973703311405),(386,1044949476249747465),(387,262462633392378466706752110620),(389,106115557187636),(392,103916399468596),(395,684600474036781108),(401,125904349462568),(402,7895755963181138632742),(403,139100905775156),(406,4612109404625277739030),(407,15369429032),(412,196271215091774),(421,16980516904),(422,16980295766),(426,819740900598489142),(431,15101255804),(436,900820541056778292),(439,1031434278112796724),(441,465523892125549896040162830812614827892740),(444,9076766458802244567172),(445,118209781997620),(451,1459208065542299657),(453,16174817320),(459,6715177854910467637289),(467,14429528197),(473,97868213100596),(474,14899929223),(476,819690320177823768),(486,14899970263),(487,103366039478324),(491,131951932645510),(499,15053020595190753755202),(507,9482765999846794141748),(509,135800693096500),(513,114860939934234693262360653),(517,1107985568723550248),(518,4169356013962476838937),(524,1135037413527888044),(527,549501284194582590),(529,14899929181),(534,62128715915337),(538,932341889620869256),(540,549501283724935238),(541,7896062248092404195380),(543,4169401057654660735001),(552,1013416027419975781),(556,16175112407),(561,684586729403121688),(562,1108011412615659544),(574,15100780697),(577,1400673364880056361),(579,4169419077550728331295),(583,8744788131264694026292),(588,864753256701173824),(591,1612349146114220115),(607,126035128804232467466305562),(609,68913383913014029659332649),(610,16510656552),(630,3210062270084858322966),(631,563012082606784572),(642,138548733771828),(652,125357748543540),(653,125906027847732),(674,13134644792563807584292),(676,1153060608197230644),(687,123709420437590),(708,12618009843414642122777),(722,60477502054438),(730,1013419877589385268),(731,4612122903329062166569),(749,140752789995574),(758,609123930057148817379181649993),(772,1139542662422175796),(775,127558717841460),(777,9482761489100945563840),(791,549499631839928358),(793,131956965507126),(796,1612350795582988361),(809,85772108046360),(827,4612122897830362996761),(828,1769950938648330244),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,140750911381556),(837,4612122915424159850521),(840,3547445),(854,563012082606850113),(857,210014908981327),(867,13577312605488510918735),(870,1819512527466643500),(871,1842030525603495980),(888,16912449561),(890,100062068219958),(891,188022595969097),(894,1135030266232430748),(895,3547457),(896,1107986125593821247),(903,86321931657268),(908,3481929),(911,1878068121400131634),(912,1896082519909613618),(914,140750373781558),(915,1927607717301207090),(921,3449175),(923,3514711),(936,3416421),(942,3449191),(943,3481959),(955,32038858784290777862602780),(974,55313964661118766353457176),(986,1720442135247331383),(1004,8412724226537056411780),(1007,4612235513113841639501),(1020,123709487816756),(1024,139104731668681),(1050,139101174472756),(1068,8412661163494734856244),(1074,123709756727496),(1086,1711436585126060123),(1092,122060220776648),(1093,132506520920279),(1098,138548666662977),(1100,1135039062526845120),(1119,210015110439006),(1134,103366375022644),(1141,12101519029247312207942),(1152,1819512527936544812),(1166,210015110283326),(1168,4612167959117216260137),(1174,3383607),(1176,3416445),(1178,1616860993286873153),(1185,1540282755446104086),(1186,16846127252),(1187,62128917241929),(1190,3383679),(1191,120960373170228),(1195,115462210887732),(1197,549499632041254953),(1199,103366375276596),(1200,141295566454848),(1202,100616321007668),(1204,1153060609605869629),(1206,8855256863844919222326),(1209,1049422282772512792),(1215,123709152665801),(1216,16979828788),(1217,1720442134173589559),(1219,37783433377478384651042854),(1220,17181843657),(1222,135802303709236),(1224,112713432014996),(1226,633901471333153050184327233708),(1230,1900727),(1236,2097367),(1237,131948911763481),(1238,2097335),(1239,103364630306868),(1240,12617670708),(1246,139102315061396),(1249,3416373),(1254,3383655),(1256,864776900563443776),(1257,1153054008711422004),(1262,563012082606784560),(1265,140748495421492),(1270,3121509),(1277,37782326356633689086378022),(1278,1396151622304153638),(1280,16174817463),(1286,83569393803288),(1287,15237433991082717667369),(1288,4501428926438655279142),(1290,1080982121559040052),(1301,97868145918004),(1306,97866803617844),(1312,8855464076159572877366),(1313,633901471333153050184327495884),(1317,105559626350617),(1323,139102315061300),(1324,3547447),(1335,77380587620358628872519732),(1341,105563586043929),(1343,47832447000583),(1352,1080949679992872985),(1355,104465886666804),(1359,139103590686868),(1361,563010433071112265),(1367,563012083076808752),(1372,123151745294361),(1374,14430011540),(1375,3137893),(1385,120960708714548),(1387,53881908879382),(1393,117657945956485),(1394,15101255873),(1396,16175079607),(1399,15101075639),(1403,15571099841),(1405,100616321081396),(1407,127554355929140),(1409,563012082606669862),(1415,563012082606768166),(1416,1107986123714625588),(1427,14647106643980540108804),(1428,140754400804918),(1429,1135012671898640540),(1435,140753999110345),(1436,132506252443793),(1437,1013416031782412340),(1439,9445872513900143747260),(1440,1080981571735781447),(1446,1711436585461653596),(1453,4612100397426224365599),(1454,900805693891215385),(1458,196819964174374),(1459,116009483796532),(1467,9076662876008936013876),(1472,8597128604234179313716),(1473,3726665689087957319702),(1475,8276163990502839726534314276036674),(1477,140752589652063),(1480,549501281107370025),(1484,9297978754048064987190),(1485,9298059818841827450941),(1488,1720443782971244575),(1492,1900759),(1493,16175079625),(1494,100062068129817),(1503,14056927951404959309865),(1504,106115154288692),(1505,125909182669001),(1509,1612350795784052777),(1513,1612349146516611113),(1516,8412152194057900466201),(1517,1396163717401862163),(1519,120960373202996),(1520,138546787024920),(1526,14765039668),(1532,85768416772121),(1533,10469777433),(1535,1603350194404761668),(1539,1711436585461653564),(1547,1720443783441031223),(1552,195720318328900),(1553,16980517089),(1558,14020088513049668231213),(1561,563012082607046697),(1563,563012082606768176),(1574,12101519016052702519301),(1578,10537345160),(1580,100059920646169),(1581,1026936177184374916),(1582,1396163716931960863),(1585,16912449632),(1587,16980517079),(1591,125354795368513),(1592,16174997697),(1594,106113879220276),(1597,1843324),(1603,1135042362135544000),(1604,999917328266616967),(1605,210015110414430),(1606,16980517096),(1608,16980558017),(1611,13134644785966536564809),(1615,16980517065),(1620,16175136961),(1626,1080987617908883520),(1629,16980558049),(1630,4612122915424361177113),(1631,15385147562956551528489),(1644,262472003526792244406432153644),(1646,16980558065),(1649,117660629868630),(1655,9076667379610442629270),(1657,10268868743),(1658,262470492037476332793527459884),(1666,138546787393601),(1668,16980304065),(1669,4058725100662469214230),(1672,549501284194697296),(1673,14765711556),(1677,14698127508),(1679,195720318328868),(1682,8412661166796424061076),(1685,14765670533),(1689,226506643906596),(1692,16175112375),(1695,14093875475599671697463),(1696,123160269398222),(1713,1139548160517439645),(1727,8818588620008420090052),(1732,1112516666678911140),(1742,1396151622304153622),(1745,1135039063399170237),(1755,10537312308),(1757,3579060199205053571094),(1769,15238406781245405315094),(1772,109958679560256),(1776,1026906483659120665),(1790,210015110438974),(1791,15369691337),(1794,17181843685),(1796,454893802491346985),(1797,1337624618357661737),(1816,1860038328989589566),(1822,563012082607046716),(1825,195719848296484),(1842,2150170652891482066175843270770732),(1855,1612350795784314953),(1857,2150158273491163044391430960373764),(1858,1112516666678870180),(1860,195724143591525),(1870,486444288784637993),(1878,1139543209761308724),(1880,227061969952881),(1881,689132111680225296),(1887,3579060203603771187241),(1891,16980386007),(1899,12617996332616565047303),(1900,85772108308545),(1907,1010196854899879905402200621122),(1908,131948912058393),(1912,131948912320537),(1915,135256105328833),(1919,864791190523265049),(1924,100061934182454),(1926,15032918041),(1937,864776900563443736),(1938,13208323668172058583081),(1941,16980336836),(1943,13134536697924534214661),(1950,391851654179528729),(1951,83568722632727),(1952,391853303446970393),(1966,968389382028697748),(1968,5838921759),(1969,123151745474615),(1979,900825486174380096),(1983,1026882844159041609),(1987,123151745278007),(1988,1080987062314393673),(2000,16175112417),(2005,262469585527588075255755751428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696161 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1bd202cc0131419 0x18e000865f135a 0x5c407882030fe5 0x18c6828165002a) (w 0x140c75f806500b2 0x4c02980190086 0xac02940158022 0x1ffa00cc0130022)) (q (w 0x224027815918aa 0x3dc00980b70fba 0x2015c0010b9a 0x14c15b805d0696) (w 0x22ba021c0130022 0x82c021899d0696 0x1a4400e40438002 0x305c08081050f4e))) (q (q (w 0x4c02981711b76 0x10c01582f90022 0x2072021c0150042 0xac0218165133a) (w 0xae00a80010416 0x4c3f18c9f0fe1 0x25a400d40438002 0x15cc30e8e9d0bfe)) (q (w 0x2dc02081e104b6 0x4c00085cd01ee 0x193c27a880a80b3 0x5c400e82e9167e) (w 0x40437286271386 0x36ec4fe83ab1422 0x14c14580fb0676 0xac0e080110026)))) (q (q (q (w 0x6a00ec0010cbe 0x16400e8e0906b6 0x5401580210086 0x4402982b700ba) (w 0x104392401d8026 0x742e680f700c6 0x22ba010c001002a 0x7401088ef01c6)) (q (w 0x1f7200ec0150002 0x2c9a010c0130b6e 0x69c131803f00b6 0x3a7410b81dd05e2) (w 0x382c0c5801b0332 0x75c12d81c11c12 0x44009805305ba 0x42e680f70042))) (q (q (w 0x38c44d40218b6e 0xfe2e680f7016e 0x26742b3857311cd 0x41c4a1404180d6) (w 0x1341d58683051e 0x247435980571202 0x18a411082011916 0x14c17c850302ca)) (q (w 0x248429c80110026 0x32fc37d87310f3e 0x8401f82f90082 0x4c00a8001003a) (w 0x9cc00040158056 0x760088013014a 0x2940008c2318c5 0x2e2a010c0110026))))) (q (q (q (q (w 0xcec4fd80d3099e 0x640e082f90516 0x19ac008801300a6 0x2ce43db40198002) (w 0x20745ad8161099e 0x1ec39282f9135a 0x19ac02980210032 0x54052801d0002)) (q (w 0x200cc0110026 0x3d84027402180e2 0xae008801300a6 0x18a44fe860300e5) (w 0xbe414580010116 0xbe400d801d0382 0x5400e80210056 0x2eac450401b8032))) (q (q (w 0x19ac00c801b135a 0x440098015014a 0xa7467740018002 0x28a008c6190226) (w 0x1354773401388ce 0x660198434802b 0x44d4861507ed 0x7600085050037)) (q (w 0x8600083271ac5 0x1a1a015c0010645 0x144019c0010cbe 0x3afc17688ec807f) (w 0x1441b740418a06 0x25b408d40438002 0x14f401f80410086 0xfe004802b00a2)))) (q (q (q (w 0x39401f8a9f0545 0x251c03a403f8002 0x22d47568a9f04c2 0x14400e8009007e) (w 0x47407280270a0a 0x1844159401d8002 0x46db832714ae 0x13d44a28020804f)) (q (w 0x230c00e8894807f 0x1360bb88c28087 0x204c11a8db71701 0x1fc42408ba902d6) (w 0x46ff8c63003a 0x166007837880af 0x2d2021c0570085 0x5540c1405781da))) (q (q (w 0x1f7450687e700b7 0x260202ec043003a 0x295c53d40638002 0x22e2032c0010902) (w 0x295c032805b031a 0x10c240801d00ba 0x10e0218d090002 0xfe0008db7007d)) (q (w 0x26f4010848f0935 0x427a8db7064e 0x16e000804a8043 0x13d46db89450041) (w 0x1bc43f840218002 0x8dc646405d803a 0x11946c487e280cb 0x29403287ef128e)))))) (q (q (q (q (q (w 0x40d58237045e 0x1b632f8e0480d3 0xbb44b9899d00d5 0x1522035c503128e) (w 0x1ac3ee88350cc6 0x1a429e806d0fde 0x8bc052801d011e 0x1a6000804300ba)) (q (w 0x6ac1c78e850525 0x2a035c001046e 0x2ac21d82330486 0x6ac30b82950422) (w 0x2392005c001046e 0x5ac0dd407196ba 0x10344b0862480e7 0x1c40398903114a))) (q (q (w 0x1944c0806b0016 0x23c034801d046e 0x402e822f0086 0x239405688a08017) (w 0x2b421f8116803b 0x2674010802280cb 0x2604039402380ca 0x8e00080230ada)) (q (w 0x202400981670f85 0x15b40d880211e56 0x8bc01188e5071e 0x10b477840138002) (w 0x1b40098f890a06 0x10c04780690016 0x256a005c05d045e 0x4fc25f40138b76)))) (q (q (q (w 0x8e0008c748043 0x992021c00100ad 0x403c40578002 0x4002405d8fe6) (w 0x183c0238086800b 0x21a023c13703de 0xa64008851b022a 0xa5440387ff005e)) (q (w 0x88c02340118002 0x40d580570482 0x18bc1a3804e805f 0x9840e086290b76) (w 0x9fc00583b908b2 0x4c3f740478002 0x18ec64340698fb6 0x11c1a986150016))) (q (q (w 0x42c095406d88b2 0x1fe416a83b5010e 0x37fc023806d10ca 0x10e00080530086) (w 0x4aa023cb99072d 0x408e8f0d0ff2 0x368c2ef802c80db 0x15446db83951656)) (q (w 0x189430083fb1d0a 0x6ac11b84c50412 0x1c6000800b0c76 0x13ac30e860317bd) (w 0x201c0bb88f10cd6 0x1e6000856702d2 0x4005863b058d 0x70403c812280f7))))) (q (q (q (q (w 0x1b4451835300e2 0xbc45b406d8086 0x19dc40f407984fe 0x3bdc45c889b0382) (w 0x10c00586151116 0x22da03cc06d00f2 0x1b42b380791952 0xd8c18581ca80f3)) (q (w 0x431186250412 0x22dc30780870103 0x6ac13f823700ae 0x3d7463a40838002) (w 0x42408db7103e 0x37fc33b8bf90113 0x18ba045c1c10016 0x22c48185bb1f0e))) (q (q (w 0x22e00586290382 0x16ec40f83470c5d 0x22c57288c10382 0x1e4021800b0c52) (w 0x1ff2045c06d0106 0x5240af816b0112 0x10c6ff808b1136 0x16ec192404380da)) (q (w 0x23e40e0800b0c52 0x1e404180431146 0xd4c038404380da 0x317475987e280db) (w 0x5e46db81c11d7e 0x469f87a714b2 0x20e0b8880480f3 0x2f7a03cc0791d7e)))) (q (q (q (w 0x194c044c00109d6 0x19ac343861d0c06 0x424e8079014a 0x1f430180888117) (w 0x1a2c7a08029003a 0x1b401485670116 0x7619d80430016 0x22c00e8f4104cd)) (q (w 0xa4005806d0086 0x1443f7401d8ace 0x2c281807905da 0x6c45e1812080a3) (w 0x1f6000838f0ada 0x22e23e80c31021 0x14405280690026 0x18a40368043093a))) (q (q (w 0x240a009c01d0016 0x1e9c6fe88ed00fa 0x3d040e082c314b2 0xcec005868b01fe) (w 0x1b4021801d0026 0x761d184ec8027 0x1d2028c92d1ba5 0x1a63ed8fa10dea)) (q (w 0x11a03ac0130de9 0x22b403a80a508fa 0x2c31d87db00d2 0x4c0368043093a) (w 0x1a40098c5880d3 0xac01787dc8027 0x77401283c680d3 0x18638986b900c2))))))) (q (q (q (q (q (q (w 0x11ec37b80210e61 0x1494223817b07ce 0x2c9c34286af002a 0x17143c6874100c2) (w 0x140c5518067141e 0x4140e083a30c52 0x1a400e81030202 0x2e40058029016e)) (q (w 0x5600981d70086 0x7e015806b003d 0x2c31d82c7016d 0x40c02740218002) (w 0x7c00ec021003a 0x4c021801504c2 0x7e0178070802b 0xa400f8f411bb1))) (q (q (w 0x10c00a80130b9a 0x21c0408070803f 0x8dc30781ab00ae 0x3d0403240218002) (w 0x8400f8043002a 0x3d047d080a4802b 0x17340148dd90042 0x74010401f893a)) (q (w 0x1f445c401d803e 0xb144124029916a 0x2c7a0811700f6 0x84021801d003e) (w 0xee200ac013002a 0x40098015175a 0x1f402488ac8027 0x5400988a51f42)))) (q (q (q (w 0x5669c80138086 0x185c0298059065d 0x7600082950a36 0x414a861700b1) (w 0x8633989ac803f 0x5428e800b0c76 0x42005c3530026 0x7c45b8bc102d6)) (q (w 0xa5428d832f003a 0x2e000800b0026 0x46000804b0025 0x2dc45a8bc116b9) (w 0x98200ec00100f6 0x2fea00ec01d128e 0x4400e8a4b1782 0x400980150016))) (q (q (w 0x23c402d80448017 0xcbc00f800b056e 0x400982950a36 0x7e0dc8700803b) (w 0xa2015ccb51205 0x54015801d0932 0xa6009800b0022 0x1ec0148aef0165)) (q (w 0x4400a802b003a 0x1f92005c0130016 0x21a008c001007a 0x43878cf301c2) (w 0x418882ac8027 0x7600082b0802b 0xaca014c001055d 0x415a402b8002))))) (q (q (q (q (w 0xf60008db6805f 0x3b2021c00101b1 0x414a40458002 0x15e00082968097) (w 0x253a02cc0011069 0x44af40618002 0x19e000896480cb 0x274a034c00111b9)) (q (w 0x40e6406b8002 0x1c60008a2a80db 0x295a03ac0011469 0x4537407b8002) (w 0x206000851880fb 0x2f62049c00112ad 0x41d940998002 0x2860008a96813f))) (q (q (w 0x2b4a051c001079d 0x457d40a78002 0x2ae0008afe8153 0x822058c0011d59) (w 0x458840b38002 0x2de000898c816b 0x26ba05dc001060d 0x430440bd8002)) (q (w 0x3060008858817f 0x26c2061c0010eed 0x45bb40c58002 0x3260008b3a818f) (w 0x2d9a065c0010b69 0x45f040cf8002 0x35e00082ce81a7 0x2f0206cc0011429)))) (q (q (q (w 0x45ef40db8002 0x38600080e481bf 0xbca071c00117d9 0x44f140e58002) (w 0x3ae000843a81cf 0x692076c0010351 0x41b440f38002 0x3e6000868681eb)) (q (w 0x232068c00101a1 0x40db408d8002 0x3f6000837a81f7 0xc5a080c0010551) (w 0x41dc41038002 0x60008030820b 0x2e82018c07707c5 0x39401440778432))) (q (q (w 0x32e06587e2820f 0x192084cae50fb9 0x62085c2e90322 0x316c6928abd074e) (w 0x66005803d0902 0x43606280a3010d 0x21a051c0a30369 0x72087c043008a)) (q (w 0x31a00ec04501da 0x7404380430226 0x10e30c804b011a 0x2c02b80a30029) (w 0xbe076802e802b 0x3ec0864057810e 0x2360258619011a 0xba016c0f30059)))))) (q (q (q (q (q (w 0x15a017c087008a 0xf4083404587ae 0xbe062802e80af 0x338a01cc0390369) (w 0x73c08740a384f6 0x26a467140c5859a 0x23c2051c0a30ce6 0x28c478889904f6)) (q (w 0x6c0318ed88147 0x18c00d89d1069a 0x2fa063c0a3069a 0x634005861501aa) (w 0xd3406388b90036 0x1bf444440a38146 0xf462d40c7879a 0x1c06ac00b0902))) (q (q (w 0x24407280bd008a 0x1e0518615006a 0x120469587d91a25 0x3502022c00b018e) (w 0x31c02280bd8dfa 0x28c68480070122 0x15c0668806800f 0x28c47c80350c0a)) (q (w 0x201a022c00711e2 0x133c26b860301be 0x23c47180950526 0x2c47a88f31192) (w 0x1d447448022812b 0x174c26b876d100e 0x164404a844d0496 0x23cc47880450b76)))) (q (q (q (w 0x2c0518007011e 0x26a43098ba8800f 0x23e240807b008b 0x2641d3812f0fc5) (w 0x1c01e808f01aa 0x264791408f8016 0x200404c87ee812b 0x185400380450036)) (q (w 0x22d2022c00b01ee 0x3dc04780450106 0x2640a687dc808b 0x19cc2f08019025e) (w 0x3541d389a91752 0x1204003803d00f6 0x6600580450776 0xde2047c0bd014d))) (q (q (w 0x185402580a381fa 0x31c0478094814f 0x75204ac00b000e 0x6404a8ba919ba) (w 0x1141dd8615000e 0x19b40ea40198016 0xeec00c89a91752 0x660058007008a)) (q (w 0x3c41ce84830585 0x1160e084b70966 0x296427d87a71305 0xcec0e082c3008a) (w 0x12c00780a2808b 0x18a40788045114a 0x1ec0778c6305c2 0x14e430a848101be))))) (q (q (q (q (w 0x2c003801911fa 0x31a022c0191172 0x2ea46338573011e 0x1ee00c80451206) (w 0x22e403d80450319 0x3c05340458032 0x240c638804480f7 0x68c3f440198032)) (q (w 0x1f6a022c00b0fba 0x7042d2408f80f6 0x22ec243881e812b 0x2c2dd81c1012a) (w 0x26a400d86728147 0x28c04780190b9a 0x1c04c80070032 0x121c3e8401b8016))) (q (q (w 0xd4c04c82070382 0x229a047c00b0006 0x1c00d808f00f6 0x18fa051c00b0032) (w 0x290427d8bbf0846 0x173445786291866 0x28c03d800b0b76 0x6400d8d09011e)) (q (w 0x16c452401b800e 0x23f400c80070346 0x30a03dc00b0036 0x7045c88b0304a6) (w 0x16445df8c070c52 0xce468f408f8b76 0x108c5a640a38662 0x30cc2c884fb177e)))) (q (q (q (w 0x1ec45c8d0918c6 0x6400d88fd0b76 0x1f9200cc00b000e 0x23c400380090132) (w 0x182003c00b0032 0x189430180b70c8e 0x3a2004c293047e 0x6606980630696)) (q (w 0x29ea00dc0ad1185 0x6400d806180c6 0xd2c0694019800e 0x40403f80f480c7) (w 0x18e03187ef115a 0x6403180610099 0x106422d817e8033 0x1c462d824701de))) (q (q (w 0x7401e809f01be 0x1814116804d8016 0x18ec10586230c06 0x62433980f880c3) (w 0x6431d80610fde 0x180c302804c80c3 0x1c9a026c20b0526 0x313448e82b91f56)) (q (w 0x1d4438c87a5192e 0x71c39887350e6e 0xe8c5c18ad70b12 0x14e453d804d116a) (w 0x32f445d88bd1182 0x1c281806101fe 0x2e400c86290c76 0xd52030c00b056e)))))))) (q (q (q (q (q (q (q (w 0x13631d807f009a 0x2ac30180ed0181 0x1f6a031c00b0c46 0x13444d407b933a) (w 0x82c03d899d00c6 0x3a0a031c177009b 0x100c62684a90dee 0x1e3438987410e66)) (q (w 0x171448e8e310f42 0xe8c2f68aa30662 0x12c30b807f116a 0x22ec45888bd1136) (w 0x1c281804d00c6 0x22b2026c00b0c52 0x18ec02680218042 0xe200cc0610032))) (q (q (w 0xfc013849b0b56 0x2fc01e800b09ea 0x327c40840278016 0x23b401987e28073) (w 0x9c0b88038807f 0x7540208632804f 0x40a019c00b0066 0x9c01f80331d7e)) (q (w 0x9e00c800701a6 0xa40da864701c5 0x26b4025806700e2 0x2b8c0da40338016) (w 0x9a01cc0b500e2 0x2c4461402782ee 0x188a013c0271182 0x24c0da403f816e)))) (q (q (q (w 0xfc020c603044e 0x2c07086230156 0x1364ce87db007f 0x8602685730041) (w 0x1362b9803f1e7d 0x1343f780e11d65 0x5e419d832d1ec2 0x1c28183bb0042)) (q (w 0x86013863b0032 0x1eda026c079000d 0x16c1aa801302f2 0x134081800b0102) (w 0x4e01380190042 0x8601e80390151 0xfa009c1770025 0x3cbc1b940398ae6))) (q (q (w 0x1d3c5c1873711d6 0x283c0e087610e26 0xe8c29c85031e4a 0x12c03a80f4807f) (w 0x2a8c2e2803f1136 0x22f44588039116a 0xc12026c00b1176 0x14006812508b6)) (q (w 0x264468d86a10d72 0x6041ce813d007a 0x70453d803b14fe 0x267444d80ff1e7a) (w 0x14e445886290ae6 0x2c02687dd1176 0x12c30b8020800b 0x3d040b5889b0ffe))))) (q (q (q (q (w 0x1343ee8005116a 0x127401380131182 0x160058019000e 0x82c4ca81fd0059) (w 0x16e42e2803f0446 0xadc06b80d31546 0xd4c10381d705ba 0x17b2006c00b0cda)) (q (w 0x4140258617013a 0x140c1308207001a 0x2c07b800306a6 0x245c05f8072801b) (w 0x3407b83bb0716 0x3407b8f410016 0x660d78d0a8027 0x4e0028013000d))) (q (q (w 0x2e0a010c00b1bc1 0x2c1d185390032 0x82c30280570042 0x140c33680350446) (w 0x31347d540198c76 0x1d4438c871f192e 0x15c39887350512 0x20442c48ad7038e)) (q (w 0x5ac5a085391706 0x140c24e890f1216 0xadc05c80ff0776 0x62010c00b0c52) (w 0x3fc07b80211e82 0x1c0028013001a 0x229c06d8de08027 0x1b45d640198016)))) (q (q (q (w 0x2a42010c00d0cda 0x3401088ad01b6 0x1600380050026 0x239c07082ed0011) (w 0x3600588bb0fd2 0x13a004c0e10011 0x4e0d181c1090e 0x3628189470019)) (q (w 0x173405f80090105 0x1c4a3818d0016 0x2c00285cd017e 0x1f7400481448043) (w 0x173400380d30042 0x2fc53d4021800a 0x1c010801b004f 0x6e00580050b9a))) (q (q (w 0x1c06980130019 0x6c21f801b000a 0x3d2006c005000e 0x118c00488a10202) (w 0xd5444d4009928e 0x173405f80e10066 0x40c3ee40138016 0x2606980090026)) (q (w 0x173401386731651 0x1c002800d0012 0x3e43f140098016 0x2da006c625047e) (w 0x3e431080e70082 0x251c006804501c2 0x10fc13640138016 0x1c0098cbd028a)))))) (q (q (q (q (q (w 0x1734004863b0ce6 0x29045574013800a 0x251c00689ad04b2 0x2c2e685030e4a) (w 0x18ec33980131dfe 0x1c00280090b9a 0x2431d8673135a 0x32004c0050b9a)) (q (w 0x360698663128e 0x15c009c16b1025 0x251c47782930c0a 0x5640dd400d801a) (w 0x2fc03e8293104a 0x251c00680590cc6 0x14003800b0b9a 0x1f4648400d8012))) (q (q (w 0x34c00dc0590cc6 0x32010c00b0b9a 0x140048021087e 0x36c009400d800e) (w 0x3400d8021115e 0x2c00480050b9a 0x8fc018802e801b 0x1f8c174839d0882)) (q (w 0x30cc71e84391a22 0x140c1038591128e 0x202a009c00b0c52 0xa4c0b5860500ae) (w 0xc009894711ce 0x97a00dc00b06a6 0x1e342298b87042a 0x7b40d68d11155e)))) (q (q (q (w 0x18a4281880d1c7a 0x862c882b70172 0x8c0c881ad1a65 0x6c2c8816b0042) (w 0xd4c001801301fe 0xd4c0018013087e 0x2dc4a3840a8037 0x8607280db007a)) (q (w 0x843fe807f0375 0xc00985cd02d6 0x62010c01b06a6 0x4c00d80211866) (w 0x140038503001a 0x16004800306a6 0x1c24e8ab90149 0x28044524009800a))) (q (q (w 0x22e407b838b1e82 0x127405289030012 0x1882006c005000e 0x22e44b0805900fa) (w 0x241400685cd0012 0x1a004c00b000a 0x2d2003c0051ec6 0x37f2009c04b018a)) (q (w 0x27344a68b65003e 0x3447e85bb0012 0x1c45286170096 0x347a00cc00b000a) (w 0x1e343a78c070216 0x164400388a50032 0x1447e8009001a 0x9e448540058016))))) (q (q (q (q (w 0x1e005800511e6 0x2c002822f1219 0x1fa44c480f88013 0x3600580050cd6) (w 0x9c40e080771055 0x2c19d80050cd6 0x2c004890b000e 0x242c002866b0bb6)) (q (w 0x3d0445340098016 0x3dc0058aef0716 0x1c00680091176 0x1e00580051216) (w 0x34462a81571021 0x1413c8ba91062 0x3613c80048013 0x345d4803703a9))) (q (q (w 0x260058009000a 0x14c004800d0fdd 0xc13c88c08013 0x1400480110212) (w 0x26021889a8007 0x19c407281f701b9 0x57400140118446 0x1ac00a83508033)) (q (w 0x39400880c903ee 0x143358019116e 0x14574800d104e 0xc0a988268023) (w 0x360068011100e 0x2b944608ee90005 0xe00688f9000a 0x3606880e1025d)))) (q (q (q (w 0x66c0ee83871c85 0x1b3c366870b0d02 0xac11481b48023 0x2c01e814f0002) (w 0x9cc00240018c22 0x665d58004802b 0x27f460b81db1cc9 0x1e8c3148c9705f6)) (q (w 0x1bfc52c87511262 0x1d8c3ad875f02a2 0x3c940e0833b045e 0x3e43f587db0a72) (w 0xc00380190196 0x2e400a80050cd6 0xe407b87dc8037 0x4ec027401f8776))) (q (q (w 0xc003801f0196 0x41400a81c1000a 0x1dc412401b8036 0x1411781510382) (w 0x6462c8f410676 0x6600d80150006 0x17ec66c8ed70021 0x6542cd83450682)) (q (w 0x390c61082c30582 0x1ae43a78a590e6e 0x1441c087630ec2 0x6042dc8d7f17a6) (w 0x70407f8a430c52 0x226c4bf81510a72 0x3dc04d86030162 0xeec2368573166e))))))) (q (q (q (q (q (q (w 0x19ac001849d000e 0x6400d80b9002a 0x152003c00b000a 0xc0038dd91e82) (w 0x6400d8015000a 0x22c003c00515d2 0x5743f74011800a 0x1c41880070022)) (q (w 0x20444d582608023 0x45c1dd8003002e 0xe0038011000a 0x1e00185bb0129) (w 0x362008c00b114e 0x5602980030b9a 0x2ea400a81d50019 0x2c02980030b9a))) (q (q (w 0x1e7c1de820c801b 0x16443568dfd083e 0x3b1c3f181510c52 0x1f6c19d80450526) (w 0xc1a9800d0fd2 0x2c00280530c2a 0x4543ce84ee801b 0x6e416482cd0662)) (q (w 0x1fa42dd893516ca 0x12c65d8151012e 0x140298615001a 0x2ffa006c00b0006) (w 0x5740064015957e 0x5a402e8004802f 0x157a006c017001a 0x22ea00bc00506be)))) (q (q (q (w 0x22fa00cc00b15ca 0x344c27d8381002a 0x92c2678003079a 0x3400c8091116a) (w 0x145728003000a 0x1b1c67a4015802e 0x2ec00dc76b09b2 0x21f44e68b4d185a)) (q (w 0x2efc1a089871606 0x7046198bcb03da 0x22f444d85bb1722 0x642c880b90c52) (w 0x6a00fc003000a 0x21f44e68b4d185a 0x2f2c0478bbf1606 0x16ec5c881c11866))) (q (q (w 0x6e00185910c52 0x1400a8ae5003d 0x2200ac017001a 0x26006808d056e) (w 0x32241748069010d 0x7545df84fb180e 0x3c31185bb1866 0x642c886190b9a)) (q (w 0x240018005001a 0x2600b80150016 0xc4798451002d 0x24002800d116e) (w 0x51c16940098016 0x31ba006c0090006 0x3e005800508fa 0x180c04481691015))))) (q (q (q (q (w 0x17e431c88e70526 0x3c3f480ff1b3a 0x1e9c3d08a590eba 0x4411781511bfa) (w 0xc00288a70676 0x12007c00b0012 0x9433c4011845e 0x2f6c5ff85410e5a)) (q (w 0x1f7c52c875108aa 0x107c3d3879f04ba 0x147419d87b513ba 0x2bc2c88629000a) (w 0x24d473f85390b76 0x2400186ad0756 0x15144f68c06802b 0xe04014819105d2))) (q (q (w 0x22424d8611019e 0x1400184eb007a 0x147400a8c62802f 0x6842774015800a) (w 0x22a45878c370d5a 0x318c00b80151732 0xc002851d0022 0x4600780b90012)) (q (w 0x627580010111 0x318c00b8007008d 0x44002851d045e 0x12003c00f0006) (w 0x127c390400f98f6 0x1e343c982b9139a 0x301c2778e3d161e 0x143c0068e3c8023)))) (q (q (q (w 0x22006c0090006 0xc2dd86290022 0x3440f40118a72 0x3c45d80170ffe) (w 0x239a006c00b000e 0x2c00480031efe 0xd9c758874e802b 0x2cc0c881e91a3e)) (q (w 0x542c8801105d2 0x1bc3378af70c42 0x140078003001a 0x226c03780488023) (w 0x2400180050022 0x3940004011800e 0x30b40428cd88003 0x2efc5818341169a))) (q (q (w 0x30cc5c8853903da 0x75c2c885bb0382 0x1c05c8009040e 0xc00786290022) (w 0x130c00140078016 0x6a00cc00b0012 0x6400080b9101a 0x440078005001a)) (q (w 0x54c416801a8003 0x4405c80190002 0x30ca000c007001e 0x4453805f1e12) (w 0xc002851d0022 0x16c000c00b0012 0x13bc1d18b9a800f 0x18ec00480030d5a)))))) (q (q (q (w 0xcc400a8017001e 0x20413e81190142 0x127400e807f0026 0x430b804b0012) (w 0x3dda006c00b001e 0xc0028aef00fe 0x3600680010012 0x81c619850f009d)) (q (w 0x1c006800f0012 0x12008c00b0006 0x3aa002c00115de 0x19401481910146) (w 0x4745df8c0705d2 0x2424e85bb0022 0x164400680010096 0xc00380051176))) (w 0xb001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h44 h51 h52 h58 h59 h63 h64 h79 h92 h106 h108 h122 h124 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨⟨Z183,Z4032,Z183,Z183⟩,Z1228,(R u121 (R u106 Z2093 106) 121),Z3325⟩,⟨⟨Z528,Z4136,Z528,Z528⟩,Z1518,Z2387,Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R u37 (R u21 Z2716 21) 37),Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3967 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R Z403 u80 80),Z4053,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,Z2188,Z3432⟩,⟨Z567,Z1542,(R u16 Z2439 16),Z3663⟩,⟨Z906,(R u51 Z1771 51),Z2777,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),Z2011,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z462,Z4075,Z462,Z462⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2304 101),Z3514⟩,⟨Z678,(R u63 Z1566 63),(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨(R u51 Z945 51),(R (R Z1839 u44 44) u52 52),(R u63 Z2814 63),Z3908⟩⟩,⟨⟨⟨Z157,Z4009,Z157,Z157⟩,Z1205,Z2046,(R u124 Z3302 124)⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R u85 Z1487 85),(R u106 Z2361 106),Z3570⟩,⟨(R u16 Z785 16),Z1641,(R (R u51 Z2617 51) u52 52),Z3791⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z1868 u108 108),Z2903,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3952,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z187,Z4037,Z187,Z187⟩,Z1235,(R u121 Z2106 121),Z3331⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,Z1524,(R u63 Z2392 63),Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1737 u42 42),(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3972 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z414 1),Z4059,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1313 u58 58),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1546,Z2469,Z3680⟩,⟨Z923,(R u51 Z1782 51),Z2793,Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2023,Z3204⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R Z1389 u92 92),(R u101 Z2317 101),Z3521⟩,⟨Z707,Z1574,Z2580,Z3762⟩,⟨Z957,(R (R Z1843 u44 44) u52 52),Z2842,Z3913⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,Z1215,Z2051,Z3306⟩,⟨⟨(R u106 Z503 106),Z4108,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1500,(R u106 Z2367 106),Z3577⟩,⟨(R u16 Z789 16),(R (R Z1655 u80 80) u92 92),Z2685,Z3823⟩,⟨Z1028,(R u101 Z1889 101),Z2908,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,(R u57 Z1248 57),(R u106 Z2161 106),Z3339⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,Z1532,Z2409,Z3649⟩,⟨Z883,(R u106 Z1753 106),Z2764,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3977 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z441 65),Z4065,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1338 u92 92) u122 122),Z2214,Z3488⟩,⟨(R Z640 u5 5),Z1553,(R (R Z2484 u80 80) u108 108),Z3718⟩,⟨Z929,Z1798,Z2797,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,Z2030,(R Z3209 u122 122)⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,Z1393,Z2332,Z3545⟩,⟨(R u16 Z725 16),(R (R Z1605 u79 79) u127 127),(R Z2589 u122 122),Z3776⟩,⟨(R Z985 u115 115),Z1850,Z2875,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z174,Z4021,Z174,Z174⟩,Z1219,Z2056,Z3310⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1507,(R u106 Z2372 106),Z3598⟩,⟨(R u16 Z793 16),(R u37 (R u1 Z1666 1) 37),Z2689,Z3829⟩,⟨Z1038,(R u101 Z1894 101),(R u57 Z2923 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3963 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R u121 Z3041 121)⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,(R u121 Z1271 121),(R (R u106 Z2168 106) u122 122),Z3412⟩,⟨(R Z560 u79 79),Z1538,(R (R Z2433 u79 79) u127 127),Z3656⟩,⟨Z898,(R u106 Z1758 106),Z2768,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R Z3155 u127 127)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1352,(R Z2220 u108 108),Z3508⟩,⟨(R Z669 u69 69),Z1559,(R u57 (R u51 Z2490 51) 57),Z3724⟩,⟨Z936,(R Z1817 u115 115),Z2806,Z3903⟩⟩,⟨⟨⟨Z151,Z4002,Z151,Z151⟩,Z1200,Z2042,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4094,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1470,Z2349,Z3564⟩,⟨(R u16 Z781 16),(R u16 Z1614 16),(R u51 Z2607 51),Z3784⟩,⟨Z1001,Z1860,(R (R Z2885 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,Z1224,Z2064,Z3319⟩,⟨⟨Z519,Z4129,Z519,Z519⟩,Z1513,Z2379,Z3614⟩,⟨(R u16 Z797 16),(R u101 (R u65 Z1692 65) 101),(R u124 Z2693 124),Z3833⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),(R u57 Z2927 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3948,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨⟨Z184,Z4034,Z184,Z184⟩,Z1229,(R u121 (R u106 Z2096 106) 121),Z3326⟩,⟨⟨Z531,Z4137,Z531,Z531⟩,Z1519,(R u63 Z2388 63),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),Z1724,(R u37 (R u21 Z2719 21) 37),Z3841⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3968 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R Z404 u80 80),Z4055,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨(R u16 Z570 16),Z1543,(R u16 Z2450 16),Z3665⟩,⟨Z908,(R u51 Z1773 51),Z2790,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),Z2017,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z465,Z4077,Z465,Z465⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2310 101),Z3515⟩,⟨(R u16 Z683 16),(R u63 Z1569 63),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨(R u51 Z946 51),(R Z1840 u44 44),(R u63 Z2815 63),Z3909⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,Z1206,Z2048,(R u124 Z3303 124)⟩,⟨⟨(R u106 Z500 106),Z4104,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1488 85),(R u106 Z2362 106),Z3572⟩,⟨(R u16 Z786 16),Z1647,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3792⟩,⟨Z1016,(R Z1869 u108 108),Z2905,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z188,Z4038,Z188,Z188⟩,(R u57 Z1239 57),(R u121 Z2109 121),Z3333⟩,⟨⟨Z542,Z4144,Z542,Z542⟩,Z1527,(R u63 Z2394 63),Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1749 106),(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3973 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1314 u28 28) u58 58),(R Z2196 u59 59),Z3443⟩,⟨(R (R Z615 u92 92) u108 108),Z1547,Z2475,Z3689⟩,⟨Z924,(R u51 Z1785 51),Z2794,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3993,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2025,(R Z3205 u122 122)⟩,⟨⟨(R Z481 u42 42),Z4084,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1390 u92 92),(R u101 Z2320 101),Z3522⟩,⟨(R Z718 u80 80),Z1580,Z2583,Z3763⟩,⟨Z967,(R (R Z1844 u44 44) u52 52),(R (R Z2858 u115 115) u127 127),Z3914⟩⟩,⟨⟨⟨Z162,Z4018,Z162,Z162⟩,Z1216,Z2052,(R u124 Z3307 124)⟩,⟨⟨(R u106 Z504 106),Z4109,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1501,(R u106 Z2368 106),Z3578⟩,⟨(R u16 Z790 16),(R (R Z1657 u80 80) u92 92),Z2686,Z3826⟩,⟨Z1031,(R u101 Z1890 101),Z2909,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3341⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1533,Z2413,Z3652⟩,⟨Z894,Z1754,Z2765,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3979 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u101 Z1987 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z443 65),Z4066,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1339 u122 122),(R Z2217 u108 108),Z3491⟩,⟨Z650,Z1554,(R (R Z2486 u80 80) u108 108),Z3719⟩,⟨Z930,Z1800,Z2802,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,Z2031,(R Z3210 u122 122)⟩,⟨⟨(R u106 Z489 106),Z4088,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1447,Z2339,Z3546⟩,⟨(R u16 Z778 16),Z1606,(R Z2591 u122 122),Z3778⟩,⟨(R Z988 u115 115),Z1851,(R (R Z2880 u52 52) u64 64),Z3920⟩⟩,⟨⟨⟨Z175,Z4022,Z175,Z175⟩,Z1220,Z2057,(R Z3314 u127 127)⟩,⟨⟨Z515,Z4125,Z515,Z515⟩,Z1510,(R u106 Z2373 106),Z3602⟩,⟨(R u16 Z794 16),(R u37 (R u1 Z1672 1) 37),(R u124 Z2690 124),Z3830⟩,⟨(R Z1039 u92 92),(R u101 Z1895 101),(R u57 Z2924 57),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3964 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u124 Z3083 124)⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,(R u121 Z1274 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3417⟩,⟨(R Z564 u79 79),Z1539,(R (R Z2434 u79 79) u127 127),Z3658⟩,⟨Z899,Z1761,Z2770,Z3880⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z3158⟩,⟨⟨(R u65 Z450 65),Z4071,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,(R Z2221 u108 108),Z3509⟩,⟨(R (R Z670 u69 69) u79 79),(R u63 Z1560 63),(R Z2537 u115 115),Z3735⟩,⟨Z941,Z1818,(R u63 (R u51 Z2811 51) 63),Z3904⟩⟩,⟨⟨⟨Z153,Z4006,Z153,Z153⟩,Z1201,Z2043,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z496,Z4095,Z496,Z496⟩,(R u85 Z1475 85),(R Z2351 u42 42),Z3566⟩,⟨(R u16 Z782 16),(R u16 Z1620 16),(R u51 Z2613 51),Z3786⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1865 u108 108),Z2898,Z3924⟩⟩,⟨⟨⟨Z180,Z4028,Z180,Z180⟩,Z1225,(R u57 Z2076 57),Z3321⟩,⟨⟨Z520,Z4131,Z520,Z520⟩,Z1515,Z2382,Z3615⟩,⟨(R u16 Z798 16),(R u101 (R u65 Z1698 65) 101),(R Z2696 u115 115),Z3835⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨⟨Z185,Z4035,Z185,Z185⟩,Z1230,(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨⟨Z532,Z4139,Z532,Z532⟩,Z1520,Z2389,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),Z1728,(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3969 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R Z405 u80 80),Z4056,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3436⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨Z920,Z1774,Z2791,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),Z2019,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,(R Z1367 u59 59),(R u101 Z2311 101),Z3517⟩,⟨(R u16 Z684 16),(R u63 Z1571 63),(R (R Z2567 u52 52) u58 58),Z3760⟩,⟨(R u51 Z954 51),(R Z1841 u52 52),(R u63 (R u51 Z2823 51) 63),Z3910⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z1213,Z2049,Z3304⟩,⟨⟨(R u106 Z501 106),Z4105,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1490 85),Z2365,Z3574⟩,⟨(R u16 Z787 16),(R (R Z1653 u80 80) u92 92),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3810⟩,⟨Z1018,(R Z1870 u108 108),Z2906,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z190,Z4040,Z190,Z190⟩,(R u57 Z1242 57),(R u106 Z2148 106),Z3335⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,Z1529,(R u63 Z2399 63),Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),Z1750,(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z1983,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1336 u92 92) u122 122),Z2211,Z3470⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1548,(R Z2482 u108 108),Z3690⟩,⟨Z927,Z1787,Z2795,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,Z2028,(R Z3206 u122 122)⟩,⟨⟨(R Z484 u42 42),Z4085,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1391 u92 92),Z2325,Z3524⟩,⟨Z722,Z1584,Z2586,Z3764⟩,⟨Z968,Z1847,Z2859,Z3916⟩⟩,⟨⟨⟨Z163,Z4019,Z163,Z163⟩,Z1217,Z2054,(R u124 Z3308 124)⟩,⟨⟨(R u106 Z505 106),Z4110,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1504,Z2369,Z3579⟩,⟨(R u16 Z791 16),(R (R Z1658 u80 80) u92 92),(R u124 Z2687 124),Z3827⟩,⟨(R Z1036 u92 92),(R u101 Z1891 101),Z2910,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3961 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3351⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1536,(R (R Z2431 u79 79) u127 127),Z3653⟩,⟨Z896,(R u106 Z1755 106),Z2766,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z446 65),Z4067,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1340 u92 92) u122 122),(R Z2218 u108 108),Z3495⟩,⟨(R (R Z666 u69 69) u79 79),(R u63 Z1557 63),(R (R Z2487 u80 80) u108 108),Z3721⟩,⟨Z932,Z1809,Z2803,Z3901⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z1197,Z2033,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,(R u21 Z1449 21),Z2343,Z3551⟩,⟨(R u16 Z779 16),Z1608,(R Z2592 u122 122),Z3780⟩,⟨Z989,Z1854,(R (R Z2881 u52 52) u64 64),Z3921⟩⟩,⟨⟨⟨Z176,Z4024,Z176,Z176⟩,Z1222,Z2058,Z3317⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1511,(R u106 Z2374 106),Z3608⟩,⟨(R u16 Z795 16),(R u37 (R u1 Z1677 1) 37),(R u124 Z2691 124),Z3831⟩,⟨(R Z1040 u92 92),(R u101 Z1896 101),(R u57 Z2925 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3965 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),Z1958,(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨(R Z400 u80 80),Z4051,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1277 121),Z2170,Z3424⟩,⟨Z565,Z1540,Z2435,Z3660⟩,⟨Z901,Z1765,Z2771,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z3178⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2278 37),Z3510⟩,⟨Z671,(R u63 Z1562 63),Z2541,Z3742⟩,⟨(R u51 Z943 51),Z1819,(R u51 Z2812 51),Z3905⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,Z1202,Z2044,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R u85 Z1481 85),(R u106 Z2356 106),Z3568⟩,⟨(R u16 Z783 16),(R (R Z1628 u28 28) u64 64),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3787⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z1866 u108 108),Z2899,Z3925⟩⟩,⟨⟨⟨Z181,Z4029,Z181,Z181⟩,Z1226,(R u57 Z2080 57),Z3322⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,Z1516,Z2383,Z3617⟩,⟨(R u16 Z799 16),(R u101 (R u65 Z1703 65) 101),Z2700,Z3837⟩,⟨(R u85 Z1060 85),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3951,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨⟨Z186,Z4036,Z186,Z186⟩,Z1232,(R u121 Z2102 121),Z3328⟩,⟨⟨Z533,Z4142,Z533,Z533⟩,Z1521,(R u63 Z2390 63),Z3637⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1734 u42 42),(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3971 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z3105⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨(R (R Z613 u80 80) u108 108),Z1545,Z2464,Z3670⟩,⟨Z922,(R u51 Z1775 51),Z2792,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),Z2022,Z3200⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R Z1388 u92 92),(R u101 Z2316 101),Z3519⟩,⟨(R u16 Z687 16),(R u63 Z1572 63),Z2579,Z3761⟩,⟨(R u51 Z956 51),(R (R Z1842 u44 44) u52 52),(R u63 (R u51 Z2824 51) 63),Z3912⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,Z1214,Z2050,Z3305⟩,⟨⟨Z502,Z4106,Z502,Z502⟩,(R u85 Z1493 85),(R u106 Z2366 106),Z3575⟩,⟨(R u16 Z788 16),(R Z1654 u92 92),(R u124 Z2684 124),Z3816⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),Z2907,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z191,Z4041,Z191,Z191⟩,(R u57 Z1245 57),(R u106 Z2152 106),Z3337⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,Z1530,(R u63 Z2401 63),Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1752 106),Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1337 u92 92) u122 122),Z2213,Z3471⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1550,(R (R Z2483 u80 80) u108 108),Z3716⟩,⟨Z928,Z1796,Z2796,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,Z2029,(R Z3207 u122 122)⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,(R Z1392 u92 92),Z2329,Z3525⟩,⟨(R Z723 u80 80),(R (R Z1603 u79 79) u127 127),(R Z2588 u122 122),Z3775⟩,⟨Z970,Z1848,Z2863,Z3918⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,Z1218,Z2055,(R u124 Z3309 124)⟩,⟨⟨Z506,Z4112,Z506,Z506⟩,Z1506,Z2371,Z3591⟩,⟨(R u16 Z792 16),Z1659,(R u124 Z2688 124),Z3828⟩,⟨(R Z1037 u92 92),(R u101 Z1892 101),Z2911,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3962 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3359⟩,⟨⟨(R Z559 u79 79),Z4163,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1537,(R (R Z2432 u79 79) u127 127),Z3654⟩,⟨Z897,(R u106 Z1756 106),Z2767,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),Z4069,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R Z2219 u108 108),Z3501⟩,⟨(R (R Z668 u69 69) u79 79),Z1558,Z2488,Z3722⟩,⟨Z934,(R Z1814 u115 115),Z2804,Z3902⟩⟩,⟨⟨⟨Z149,Z4001,Z149,Z149⟩,Z1199,Z2035,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4093,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1452 21),Z2345,Z3563⟩,⟨(R u16 Z780 16),(R u16 Z1609 16),(R Z2593 u122 122),Z3783⟩,⟨Z990,Z1856,(R (R Z2884 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨Z177,Z4025,Z177,Z177⟩,Z1223,Z2061,Z3318⟩,⟨⟨Z518,Z4128,Z518,Z518⟩,Z1512,Z2375,Z3613⟩,⟨(R u16 Z796 16),(R u37 (R u1 Z1678 1) 37),Z2692,Z3832⟩,⟨(R Z1041 u92 92),(R u101 Z1898 101),(R u57 Z2926 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3966 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨(R Z401 u80 80),Z4052,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1282,Z2181,Z3428⟩,⟨(R u16 Z566 16),Z1541,Z2437,Z3661⟩,⟨Z903,Z1770,Z2776,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,(R (R Z1364 u28 28) u59 59),Z2299,Z3512⟩,⟨(R u16 Z674 16),(R u63 Z1563 63),(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨Z944,Z1822,(R u51 Z2813 51),Z3906⟩⟩,⟨⟨⟨Z156,Z4008,Z156,Z156⟩,Z1203,Z2045,(R u124 Z3301 124)⟩,⟨⟨(R u106 Z498 106),Z4099,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1482 85),Z2358,Z3569⟩,⟨(R u16 Z784 16),Z1636,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3789⟩,⟨(R (R Z1014 u28 28) u52 52),Z1867,Z2900,Z3926⟩⟩,⟨⟨⟨Z182,Z4030,Z182,Z182⟩,Z1227,(R u57 Z2083 57),Z3323⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1517,(R u63 Z2385 63),Z3619⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3839⟩,⟨(R u85 Z1061 85),(R u37 Z1906 37),(R u121 Z2935 121),Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
