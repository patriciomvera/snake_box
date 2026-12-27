import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 16644833376) (lf 57727112224777) (lf 57727112224777)) (lf 127007486173319) (lf 59930162274341)) (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622097) (lf 6375989319) (lf 1925347)) (node (node (lf 117108525703317) (lf 13087506460) (lf 117108525703317) (lf 117108525703317)) (lf 1116998272785121432) (lf 1761367) (lf 16712130791)) (node (node (lf 1812127759) (lf 12885450816) (lf 1812127759) (lf 1812127759)) (lf 1441187619047702576) (lf 68725987057749) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 876603) (lf 16912449643) (lf 876603) (lf 876603)) (lf 12101532530700077006856) (lf 1062977070777794724)) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12953460905) (lf 53331750412305) (lf 139104127393965)) (node (node (lf 5838659603) (lf 1335363) (lf 5838659603) (lf 5838659603)) (lf 33539064504349) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 123708011454617) (lf 14228676692) (lf 123708011454617) (lf 123708011454617)) (lf 811075) (lf 69825498701915) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3473751) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 745549) (lf 9076870068535266164902)) (node (node (lf 113811198713999) (lf 117657408552976) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136125476) (lf 123709085556881) (lf 140203773452463)) (node (node (lf 10805780629) (lf 2031779) (lf 10805780629) (lf 10805780629)) (lf 139100906021021) (lf 136904298930389) (lf 14020088513050138345532)) (node (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (lf 117111747322053) (lf 140202833862875) (lf 3309863))) (node (node (node (lf 40133852209159) (lf 3375461) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 6241755205) (lf 15638241481)) (node (node (lf 5570224147) (lf 116558433779736) (lf 5570224147) (lf 5570224147)) (lf 1368215) (lf 14430134419) (lf 811091)) (node (node (lf 51131384569883) (lf 138549740404776) (lf 51131384569883) (lf 51131384569883)) (lf 69823350956091) (lf 6376087635) (lf 140204578824415)) (node (node (lf 56628003282983) (lf 15772319828) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 193520556802128) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 10920940888539839889416) (lf 15301697636) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8486466157489704943750) (lf 13134568226422339960868)) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 14027448519) (lf 68726792429613)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (lf 12819341499) (lf 1540282755446358038) (lf 17114783959)) (node (node (lf 6375858199) (lf 117660629778496) (lf 6375858199) (lf 6375858199)) (lf 175926223011888) (lf 68725987057693) (lf 3457285))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 1532077) (lf 16913465468) (lf 1532077) (lf 1532077)) (lf 128107132035271) (lf 13208364209916567371814)) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 12396644407632502292552) (lf 69826438291503)) (node (node (lf 10268893319) (lf 14227767331) (lf 10268893319) (lf 10268893319)) (lf 68723839311925) (lf 9076798001593970114710) (lf 16980599003)) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (lf 1859779) (lf 6510338135) (lf 3244315))) (node (node (node (lf 4765048839) (lf 3178845) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1679555) (lf 57731273498665)) (node (node (lf 44533509398537) (lf 16644177936) (lf 44533509398537) (lf 44533509398537)) (lf 169328817643556) (lf 14027399313) (lf 16040960209)) (node (node (lf 1946378259) (lf 105564391079976) (lf 1946378259) (lf 1946378259)) (lf 139101174472861) (lf 136903762026649) (lf 139105000063164)) (node (node (lf 88253503491431971867082756) (lf 125357748158536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111478853765) (lf 140202699612375) (lf 3424553))) (node (node (node (lf 40133852209157) (lf 3506533) (lf 40133852209157) (lf 40133852209157)) (lf 91277957943850287122137102) (lf 7315496973) (lf 16712016073)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 1482921) (lf 1531274456545771588) (lf 2056439)) (node (node (lf 88521223397525) (lf 13087703092) (lf 88521223397525) (lf 88521223397525)) (lf 8523341883) (lf 16846151899) (lf 1148555360443678910)) (node (node (lf 11745435815) (lf 123159664394326) (lf 11745435815) (lf 11745435815)) (lf 56630687948871) (lf 123709622460577) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 139653278580836) (lf 11879653543) (lf 11879653543)) (lf 57729796874311) (lf 125909316706469)) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783057) (lf 16040714439) (lf 15906676941)) (node (node (lf 6641530511650192507012) (lf 16644276252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845889723) (lf 119311441748167) (lf 2023639)) (node (node (lf 1288081174635429902) (lf 12885778496) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 12953559201) (lf 68725718491165) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 119310502109321) (lf 128108608643239)) (node (node (lf 918828891648401540) (lf 3539327) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482931) (lf 14027448521) (lf 13503584176538449985582)) (node (node (lf 14429642887) (lf 15033720928) (lf 14429642887) (lf 14429642887)) (lf 33538661785629) (lf 119311441764505) (lf 16846119099)) (node (node (lf 1368227) (lf 15436636262) (lf 1368227) (lf 1368227)) (lf 55531042054213) (lf 69825364451415) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1925327) (lf 15638257893)) (node (node (lf 97317584773257) (lf 10200834072) (lf 97317584773257) (lf 97317584773257)) (lf 12148056213) (lf 6107603027) (lf 130857723297968)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 139100905906333) (lf 136903761928345) (lf 2089087)) (node (node (lf 125906229502117) (lf 16644636744) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311429) (lf 1144036915530088654) (lf 3162411))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 15906480325) (lf 9150634525732254580904)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581209) (lf 186923151433796) (lf 2056419)) (node (node (lf 88521223348365) (lf 123157382692916) (lf 88521223348365) (lf 88521223348365)) (lf 12953575599) (lf 1126021967331868826) (lf 9408965512754617893054)) (node (node (lf 11745419399) (lf 15772336214) (lf 11745419399) (lf 11745419399)) (lf 118211393167559) (lf 123709957996704) (lf 3522869)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 15637749925) (lf 138553901154406) (lf 15637749925) (lf 15637749925)) (lf 57729796874249) (lf 1062977070778040516)) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (lf 11879686313) (lf 16040714383) (lf 15906480301)) (node (node (lf 47830433718291) (lf 11275624488) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 122609976631495) (lf 136905708339416)) (node (node (lf 106113677893777) (lf 139650862661696) (lf 106113677893777) (lf 106113677893777)) (lf 1597507) (lf 105181121517887267174711324) (lf 3293453))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 3154255887) (lf 98965710602256) (lf 3154255887) (lf 3154255887)) (lf 1466515) (lf 123709085556937) (lf 17114718415)) (node (node (lf 18790686742) (lf 15436374118) (lf 18790686742) (lf 18790686742)) (lf 106115557187741) (lf 136903762043081) (lf 68726792364093)) (node (node (lf 29140078370853) (lf 2031811) (lf 29140078370853) (lf 29140078370853)) (lf 55531042021381) (lf 6376054863) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 5436448837) (lf 15638257865)) (node (node (lf 7674638256168252850316) (lf 105563317338136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466535) (lf 14430150867) (lf 129757943038128)) (node (node (lf 102265051635858) (lf 126455112319016) (lf 102265051635858) (lf 102265051635858)) (lf 9298010295745849426076) (lf 9150593986187708924056) (lf 1720444884831944766)) (node (node (lf 8412526040113757855906) (lf 123159530176596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412670170696942895236) (lf 1585320401457348688) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (lf 8781505959783715618958) (lf 5436465223) (lf 876643)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (lf 2039961) (lf 118761551708308) (lf 1859763)) (node (node (lf 720662262378037388) (lf 15772057652) (lf 720662262378037388) (lf 720662262378037388)) (lf 17114325167) (lf 68725718605909) (lf 3227907)) (node (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 118210990497927) (lf 6913040483) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727649128457) (lf 138553498501216) (lf 57727649128457) (lf 57727649128457)) (lf 127008023044231) (lf 13134568226422340206660)) (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 7449731143) (lf 2056427)) (node (node (lf 99516071190661) (lf 109961632350236) (lf 99516071190661) (lf 99516071190661)) (lf 4094124059) (lf 52232641470535) (lf 16712130775)) (node (node (lf 4228079639) (lf 13087801408) (lf 4228079639) (lf 4228079639)) (lf 1441187619047702576) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318609442) (lf 16913358972) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 114912455614661) (lf 1892455)) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 5838659591) (lf 1597603) (lf 5838659591) (lf 5838659591)) (lf 68723570860085) (lf 9076798002144061571222) (lf 8523833435)) (node (node (lf 123708011454609) (lf 14362001475) (lf 123708011454609) (lf 123708011454609)) (lf 1614019) (lf 6510338139) (lf 3473689))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 745551) (lf 9076870067985174806694)) (node (node (lf 113261375774854) (lf 123154966773776) (lf 113261375774854) (lf 113261375774854)) (lf 169328817643570) (lf 14027432081) (lf 131407143362735)) (node (node (lf 14563877013) (lf 16912769148) (lf 14563877013) (lf 14563877013)) (lf 139101174472885) (lf 123709622493337) (lf 1711436585126035516)) (node (node (lf 55528088969221) (lf 116561655005256) (lf 55528088969221) (lf 55528088969221)) (lf 125907840344261) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 40134925950983) (lf 3391845) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 7315497029) (lf 15638241449)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 12819161239) (lf 14698569875) (lf 811059)) (node (node (lf 1279072875734867994) (lf 139649252048936) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 4362592303) (lf 8255168603) (lf 140204578693311)) (node (node (lf 56627600613383) (lf 16644735060) (lf 56627600613383) (lf 56627600613383)) (lf 56630687899719) (lf 123710025179345) (lf 3227955)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929608) (lf 15772450916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1646665) (lf 128108474425541)) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 11215841098488869093392) (lf 14966989007) (lf 13429720636300764741676)) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (lf 12685107379) (lf 1540278906820018198) (lf 2089207)) (node (node (lf 6375858191) (lf 123158187999296) (lf 6375858191) (lf 6375858191)) (lf 12953575613) (lf 68725718556749) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 1925293) (lf 17047683198) (lf 1925293) (lf 1925293)) (lf 128106595147913) (lf 13208337187768711561254)) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (lf 3959857203) (lf 12396576851988690042896) (lf 61029808201775)) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (lf 35738221912093) (lf 123709622509781) (lf 16980598971)) (node (node (lf 417827) (lf 15301640259) (lf 417827) (lf 417827)) (lf 1613893) (lf 69825498701903) (lf 3277083))) (node (node (node (lf 9597689991) (lf 3277149) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1794253) (lf 57731273269289)) (node (node (lf 10035244958226898321416) (lf 138548129792016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 103915996995749) (lf 15101206673) (lf 15906709713)) (node (node (lf 3959660571) (lf 11274838056) (lf 3959660571) (lf 3959660571)) (lf 103915996946589) (lf 136904298930377) (lf 16980590780)) (node (node (lf 125905692598437) (lf 126457259802696) (lf 125905692598437) (lf 125905692598437)) (lf 125907571875973) (lf 140202699579599) (lf 3457321))) (node (node (node (lf 40134925950981) (lf 3539301) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 14027432133) (lf 16712016041)) (node (node (lf 10403111059) (lf 10201423896) (lf 10403111059) (lf 10403111059)) (lf 1482905) (lf 186923151433810) (lf 2023651)) (node (node (lf 103914654638235) (lf 109963242962996) (lf 103914654638235) (lf 103914654638235)) (lf 8523341871) (lf 14967070875) (lf 1148555360443547838)) (node (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (lf 56630687883271) (lf 123709958062288) (lf 3424565)))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 15435915366) (lf 11342766217) (lf 11342766217)) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12953460911) (lf 13893165199) (lf 15906676909)) (node (node (lf 7822230218758660702340) (lf 138548935098396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824091) (lf 122610110881991) (lf 16712130793)) (node (node (lf 1288081174635397134) (lf 15772155968) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 106115557105825) (lf 105180088500219139439820828) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 918828892453707908) (lf 83572547584016) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 15101206735) (lf 17114718439)) (node (node (lf 963853893275631750) (lf 15301640227) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570810925) (lf 123709622509769) (lf 9372081034554964132026)) (node (node (lf 1466531) (lf 1925187) (lf 1466531) (lf 1466531)) (lf 46734143692805) (lf 6376087639) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 1794243) (lf 136904835916005)) (node (node (lf 6493974569610265067656) (lf 10939990040) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 5704933395) (lf 1071986469257216176)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 7084401006900703232156) (lf 8265118743802991411352) (lf 69826438225983)) (node (node (lf 125905692565637) (lf 138551887888456) (lf 125905692565637) (lf 125905692565637)) (lf 125908377182341) (lf 1843297) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 13758931085) (lf 1925227)) (node (node (lf 86321931657363) (lf 139648178307096) (lf 86321931657363) (lf 86321931657363)) (lf 2040001) (lf 119311307530437) (lf 2056403)) (node (node (lf 103914654638229) (lf 125356405981236) (lf 103914654638229) (lf 103914654638229)) (lf 17114341567) (lf 53332555817045) (lf 3162371)) (node (node (lf 15503581351) (lf 16644751446) (lf 15503581351) (lf 15503581351)) (lf 127007486189767) (lf 1013431976446263456) (lf 3277117)))) (node (node (node (node (lf 872488965) (lf 3539273) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 139653412798566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077023300) (lf 1062977070778040484)) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 1712209) (lf 139104127590605)) (node (node (lf 1677910023) (lf 12080021539) (lf 1677910023) (lf 1677910023)) (lf 35738222026805) (lf 118211661586583) (lf 2056315)) (node (node (lf 123705863938193) (lf 13422362691) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 105181121531399715324264476) (lf 3457297))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 8560262142083443769480) (lf 9076870068535266394310)) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (lf 12550824083) (lf 14027432137) (lf 17114718383)) (node (node (lf 153933305790472) (lf 1335403) (lf 153933305790472) (lf 153933305790472)) (lf 139101174472891) (lf 119311441666201) (lf 1711436586065690716)) (node (node (lf 24741763391493) (lf 16912449603) (lf 24741763391493) (lf 24741763391493)) (lf 97926090784102505085681668) (lf 8523604055) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 6241787981) (lf 15638257833)) (node (node (lf 7674638256168252850312) (lf 10201096216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466519) (lf 14698586323) (lf 1007715)) (node (node (lf 119859250954395) (lf 11275165736) (lf 119859250954395) (lf 119859250954395)) (lf 9298023808193998979228) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 125358553464916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172895966150788) (lf 193520556818524) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 6376005711) (lf 1007723)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 16711688373) (lf 972894631594852500) (lf 1728691)) (node (node (lf 846764701413228692) (lf 16644472884) (lf 846764701413228692) (lf 846764701413228692)) (lf 1144019871287689390) (lf 51133398294557) (lf 3252619)) (node (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (lf 127007083520135) (lf 15504023779) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 10920688686960707141640) (lf 139653010145376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7896134315035445444742) (lf 13134568226422340206628)) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 26941055115281) (lf 7449862223) (lf 1941613)) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (lf 4228341811) (lf 52232641372183) (lf 2040055)) (node (node (lf 6375563287) (lf 109964048269376) (lf 6375563287) (lf 6375563287)) (lf 175926223028284) (lf 68725987057741) (lf 3416479))) (node (node (node (lf 9592613182895642705925) (lf 3293515) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 1433773) (lf 17046683755) (lf 1433773) (lf 1433773)) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (lf 12953460881) (lf 53331750395921) (lf 1957999)) (node (node (lf 10268893331) (lf 13422362659) (lf 10268893331) (lf 10268893331)) (lf 35738221977645) (lf 9076770979996205891734) (lf 8523833403)) (node (node (lf 864779649611399312) (lf 14362894422) (lf 864779649611399312) (lf 864779649611399312)) (lf 1630403) (lf 53332690001999) (lf 3490073))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 1187857) (lf 126453501706256) (lf 1187857) (lf 1187857)) (lf 169328347856932) (lf 15101206729) (lf 9372022478413690945710)) (node (node (lf 7969714099905612644488) (lf 17046986878) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557073053) (lf 136903762026697) (lf 139105067180221)) (node (node (lf 55528894341157) (lf 117661166649416) (lf 55528894341157) (lf 55528894341157)) (lf 112713432342661) (lf 140202833862871) (lf 3375401))) (node (node (node (lf 13745036271621) (lf 3424613) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 5167947789) (lf 136904835899593)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 1107989973884518550) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 10478164998020038606860) (lf 105565196386356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 69823350956079) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 10846892702916925472774) (lf 138552693194836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 47833655336967) (lf 123710025179297) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331913224) (lf 16644866148) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 44535120453701) (lf 130307497681093)) (node (node (lf 110511187435657) (lf 3359091) (lf 110511187435657) (lf 110511187435657)) (lf 11215908654132681342992) (lf 16040730831) (lf 13429788191944845393964)) (node (node (lf 117110136348821) (lf 126454307012636) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 1540282755446259734) (lf 16577781975)) (node (node (lf 1288081172219478030) (lf 125357211287616) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 12953575601) (lf 51132995575837) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 1433763) (lf 139654889193596) (lf 1433763) (lf 1433763)) (lf 119311039013061) (lf 13208364209916567142438)) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 12396644407632502292496) (lf 69826438094895)) (node (node (lf 14429659287) (lf 14362001443) (lf 14429659287) (lf 14429659287)) (lf 68723839311917) (lf 119311441764553) (lf 17114816731)) (node (node (lf 811043) (lf 15302418532) (lf 811043) (lf 811043)) (lf 46734412161093) (lf 6510338127) (lf 3326235))) (node (node (node (lf 10134560903) (lf 3293533) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 1695939) (lf 57731139051561)) (node (node (lf 10035389073414974177288) (lf 139647641436176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12685058213) (lf 1728595) (lf 15906709681)) (node (node (lf 6107144219) (lf 13087604776) (lf 6107144219) (lf 6107144219)) (lf 139100905971885) (lf 123709622395033) (lf 139105000063164)) (node (node (lf 125906229469349) (lf 13422649416) (lf 125906229469349) (lf 125906229469349)) (lf 125908377247941) (lf 1008928926708973774) (lf 3506473))) (node (node (node (lf 22541666230281) (lf 3359079) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 15906513101) (lf 15638012073)) (node (node (lf 12013756563) (lf 15771828248) (lf 12013756563) (lf 12013756563)) (lf 2039989) (lf 186922681647172) (lf 2023635)) (node (node (lf 86322065875085) (lf 116560312827956) (lf 86322065875085) (lf 86322065875085)) (lf 12953575611) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 11342766215) (lf 126458199326806) (lf 11342766215) (lf 11342766215)) (lf 98531217785703672605851654) (lf 1013431976446263456) (lf 3473717)))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 15772467302) (lf 15637749927) (lf 15637749927)) (lf 57729259986953) (lf 128108474179749)) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879702673) (lf 16040845519) (lf 16980484301)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 122610110881943) (lf 16712130777)) (node (node (lf 88521223381137) (lf 16644571200) (lf 88521223381137) (lf 88521223381137)) (lf 12953460897) (lf 105181121531399715726983196) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (lf 12148170899) (lf 123709085573265) (lf 16040911055)) (node (node (lf 1253401) (lf 15302156388) (lf 1253401) (lf 1253401)) (lf 68723570810909) (lf 136904298930391) (lf 2072701)) (node (node (lf 1859747) (lf 1597547) (lf 1859747) (lf 1859747)) (lf 55530236715013) (lf 8523604059) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 1053962173398220994) (lf 128108608659657)) (node (node (lf 7674566190327676371080) (lf 92369177608216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 6107619411) (lf 130857723101360)) (node (node (lf 120409073885339) (lf 123156577386536) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697964) (lf 9150562459341049888920) (lf 1720444884832075870)) (node (node (lf 125906229436549) (lf 139651399532616) (lf 125906229436549) (lf 125906229436549)) (lf 7822338331541218279556) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 3539303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 1062963875027648652) (lf 893035)) (node (node (lf 99516071190675) (lf 10469269532) (lf 99516071190675) (lf 99516071190675)) (lf 1384601) (lf 119311307415701) (lf 2056371)) (node (node (lf 103914654638221) (lf 126455917625396) (lf 103914654638221) (lf 103914654638221)) (lf 140200686117039) (lf 68725987057755) (lf 3187075)) (node (node (lf 15503515783) (lf 138552827412566) (lf 15503515783) (lf 15503515783)) (lf 113812943986823) (lf 123709555343520) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 385069) (lf 2031723) (lf 385069) (lf 385069)) (lf 12101532526851584983048) (lf 1044961022799544484)) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (lf 12953460909) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 5838675991) (lf 12080930868) (lf 5838675991) (lf 5838675991)) (lf 35738222026781) (lf 122609976533143) (lf 8523849851)) (node (node (lf 123708011454621) (lf 13423370312) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 1826911) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 8560262142083443753096) (lf 9076870068535266394278)) (node (node (lf 5301985295) (lf 109960827043856) (lf 5301985295) (lf 5301985295)) (lf 1482805) (lf 114912724066449) (lf 16040714415)) (node (node (lf 153933305790472) (lf 1925283) (lf 153933305790472) (lf 153933305790472)) (lf 103916399665309) (lf 136903762043033) (lf 1711436586065690684)) (node (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 8523604047) (lf 3211559))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7315529805) (lf 136904835915977)) (node (node (lf 7674638256168252833928) (lf 13087473688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564839) (lf 14295916691) (lf 1007699)) (node (node (lf 119859250946194) (lf 15771959336) (lf 119859250946194) (lf 119859250946194)) (lf 1564735) (lf 6376104027) (lf 1720444884026638398)) (node (node (lf 8412526037914533249156) (lf 126458065109076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1630279) (lf 1585320401457348688) (lf 3440943))) (node (node (node (lf 110510650499207) (lf 3309933) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 7449747535) (lf 1941739)) (node (node (lf 86321931657349) (lf 105563585773596) (lf 86321931657349) (lf 86321931657349)) (lf 16711590041) (lf 117112082825364) (lf 1126035161941164210)) (node (node (lf 846763051944411276) (lf 138550545711156) (lf 846763051944411276) (lf 846763051944411276)) (lf 1581121) (lf 68725718605853) (lf 3260675)) (node (node (lf 26940786663433) (lf 15033262176) (lf 26940786663433) (lf 26940786663433)) (lf 127008023109831) (lf 8634112179769926238370) (lf 3473729))))) (node (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331929636) (lf 126459138850916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8486430125394151096454) (lf 13134550210374361710628)) (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 7449731087) (lf 68726792429645)) (node (node (lf 117110136316053) (lf 117658213859356) (lf 117110136316053) (lf 117110136316053)) (lf 4228341787) (lf 1540282755446358086) (lf 17114783975)) (node (node (lf 6375858203) (lf 116561118134336) (lf 6375858203) (lf 6375858203)) (lf 175926223028272) (lf 53332555702301) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 1417379) (lf 17047576702) (lf 1417379) (lf 1417379)) (lf 119311039013063) (lf 13208364209916567371846)) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 53331750363153) (lf 69826438291535)) (node (node (lf 118207768879251) (lf 13423108168) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977629) (lf 9076798002144061472918) (lf 17114833147)) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (lf 1728707) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 1695949) (lf 57731273498697)) (node (node (lf 44533509398541) (lf 15771762704) (lf 44533509398541) (lf 44533509398541)) (lf 1387141674136125476) (lf 123709085524113) (lf 16040960233)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 119311307448473) (lf 16980590828)) (node (node (lf 55528894275589) (lf 123158724870216) (lf 55528894275589) (lf 55528894275589)) (lf 125908377215173) (lf 140202833862863) (lf 3408169))) (node (node (node (lf 22541666164741) (lf 3457381) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 7315628109) (lf 128108474212521)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 1581237) (lf 1744981) (lf 1666398938913718322)) (node (node (lf 1279072875734867980) (lf 12080144436) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 8523358271) (lf 14967070931) (lf 1148555360443678942)) (node (node (lf 10847144907794593103878) (lf 139652204838996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56629748359175) (lf 123710025113761) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 138553766936676) (lf 11342766245) (lf 11342766245)) (lf 40136939708425) (lf 130307497681061)) (node (node (lf 110512261243017) (lf 3391859) (lf 110512261243017) (lf 110512261243017)) (lf 11879702697) (lf 14966972615) (lf 16980484325)) (node (node (lf 117110136283269) (lf 10469859356) (lf 117110136283269) (lf 117110136283269)) (lf 16845873339) (lf 12617996332616565440534) (lf 2023655)) (node (node (lf 1288081174635429910) (lf 126456722931776) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 12953559217) (lf 68725718556701) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 128107668906181) (lf 128108608643271)) (node (node (lf 774704907479523460) (lf 3506559) (lf 774704907479523460) (lf 774704907479523460)) (lf 11289668610479358230546) (lf 123709085573321) (lf 13503516619794991923246)) (node (node (lf 14429642899) (lf 14362632278) (lf 14429642899) (lf 14429642899)) (lf 68723839311901) (lf 136903762043093) (lf 17114816699)) (node (node (lf 1351843) (lf 15435874371) (lf 1351843) (lf 1351843)) (lf 55530505183301) (lf 8523620447) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 1794255) (lf 1621353597059530792)) (node (node (lf 10035389090457605750792) (lf 85772107743256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685058197) (lf 5839167571) (lf 130857723298000)) (node (node (lf 10404369013426366930962) (lf 109962437656616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905971869) (lf 136904298930329) (lf 16980476092)) (node (node (lf 99517413499013) (lf 15772221512) (lf 99517413499013) (lf 99517413499013)) (lf 117111747289221) (lf 1144037465621479630) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3408231) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 14027432077) (lf 136904835670185)) (node (node (lf 14161240211) (lf 16644243480) (lf 14161240211) (lf 14161240211)) (lf 1581225) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 103914386186381) (lf 117659824472116) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117051) (lf 16846119067) (lf 1148553160883421374)) (node (node (lf 15503532199) (lf 14362173526) (lf 15503532199) (lf 15503532199)) (lf 98531217821735768159698950) (lf 123709958062240) (lf 3506485)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653541) (lf 16644882534) (lf 11879653541) (lf 11879653541)) (lf 57729796874309) (lf 130307497435301)) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 14966972559) (lf 16980484269)) (node (node (lf 1677910035) (lf 11274616867) (lf 1677910035) (lf 1677910035)) (lf 9224227824150620029082) (lf 119311441649815) (lf 16712016089)) (node (node (lf 123705863938201) (lf 138551351017536) (lf 123705863938201) (lf 123705863938201)) (lf 869299194305052832) (lf 105181121531399715726917660) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 8560226109437932765320) (lf 127008828350631)) (node (node (lf 1140973575) (lf 92368640737296) (lf 1140973575) (lf 1140973575)) (lf 1532083) (lf 14027448465) (lf 16040911023)) (node (node (lf 153933305790472) (lf 15435874339) (lf 153933305790472) (lf 153933305790472)) (lf 95509714816837451367415836) (lf 123709622509721) (lf 68727732019293)) (node (node (lf 1351717) (lf 2031683) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 69825364418639) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 1679437) (lf 16712016103)) (node (node (lf 7674638247921714299016) (lf 98966247473176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1564851) (lf 5839151123) (lf 130857454665904)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808194401697948) (lf 9150593986187843141784) (lf 1720444884832075838)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412634141899923931268) (lf 1585320401457348688) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 1695823) (lf 909419)) (node (node (lf 117108257235091) (lf 10940022812) (lf 117108257235091) (lf 117108257235091)) (lf 2039977) (lf 118761551708356) (lf 1859795)) (node (node (lf 103914386137229) (lf 12080472116) (lf 103914386137229) (lf 103914386137229)) (lf 17114325179) (lf 53332555816989) (lf 3195139)) (node (node (lf 8486285992611741450374) (lf 139652339056726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023060679) (lf 1859683) (lf 3375425)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 876591) (lf 2031851) (lf 876591) (lf 876591)) (lf 12101532530700077023240) (lf 1062975421309026468)) (node (node (lf 9887797121270329483268) (lf 3441021) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 44535523123217) (lf 130307497500845)) (node (node (lf 47830433718279) (lf 12886237248) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311931) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 123705863905425) (lf 14227767363) (lf 123705863905425) (lf 123705863905425)) (lf 680003) (lf 53332690034775) (lf 3408153))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 647245) (lf 9076843046387410583718)) (node (node (lf 96216999387271) (lf 116557896908816) (lf 96216999387271) (lf 96216999387271)) (lf 1387141674136125476) (lf 15101206733) (lf 140203773452495)) (node (node (lf 18790686728) (lf 2031651) (lf 18790686728) (lf 18790686728)) (lf 139100906021045) (lf 123709622493385) (lf 1711436586065559612)) (node (node (lf 29139809902597) (lf 17046683715) (lf 29139809902597) (lf 29139809902597)) (lf 97926681115943859833552900) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 22541666164743) (lf 22541666164743)) (lf 3288719375) (lf 5436448781) (lf 16712016101)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 1564823) (lf 14698602707) (lf 1007667)) (node (node (lf 1286173) (lf 16644374568) (lf 1286173) (lf 1286173)) (lf 4362592315) (lf 6241869851) (lf 14093884496544365527102)) (node (node (lf 1368103) (lf 14227955796) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 193520556818512) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (lf 26941189333009) (lf 5436465167) (lf 1958123)) (node (node (lf 99516339658901) (lf 10469531676) (lf 99516339658901) (lf 99516339658901)) (lf 16711688361) (lf 118761551593620) (lf 17114800375)) (node (node (lf 846764701413179532) (lf 139650057355316) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738356260913) (lf 53332555767885) (lf 3293443)) (node (node (lf 26940786647049) (lf 15772418144) (lf 26940786647049) (lf 26940786647049)) (lf 118211393151111) (lf 1876069) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a517c3e30a0d 0x1d32518c3e90b4a 0x224c42b4a338632 0x28de2ed8a358f42) (w 0x142251cc71d0eb1 0x1b742744a3b899e 0xdd411a4a3d8e76 0x1b743ac436f86de)) (q (w 0x290644e8862947f 0x1e743c8883b0a19 0x16a4522c13d1487 0x29262d4850c948f) (w 0x292e38485cb0a3d 0x2044526c8a91075 0x294644e889a949f 0x176c39d8a5390aa))) (q (q (w 0x295e343858514ab 0x296602f80670005 0x1bbe37786f90c79 0x13e4347803507ad) (w 0x136c394874709ee 0x5a4072815894b7 0x5fc186815c81cb 0x29343ce416982f2)) (q (w 0x4f452fc50914bb 0x1b942844a6180de 0x299637984f894c7 0x1c9c3a34a678e8e) (w 0x29ae26784ea94d3 0x229a536c7090a45 0x1d6444c8a6f9152 0x29c638e85bb0e7e)))) (q (q (q (w 0x148629086ed0a4d 0x13ea293c5c307e2 0xb0a539c10f0792 0x29de3728a75864e) (w 0x25fa524c11d1491 0x25ca53cc97d14d2 0x1d1a53dc97d0d1e 0x17e43134a7d8dd2)) (q (w 0x25ac2a2896c94ff 0x15144c34a8192f6 0x270a541c995130a 0x278a542c5490aa2) (w 0x2a1654289d10a8e 0x23bc46f854511c1 0x153c4e34a87950a 0x15344e84a898aa2))) (q (q (w 0x2392544ca891402 0x2a2447788df0a96 0x1ebe44e87ae9517 0x20ba546c7270e95) (w 0x2a4641d8a8f9152 0x59c3f588930f61 0x22743fc42bf857e 0x2a5644b881e9527)) (q (w 0x214a54bc4c50bd5 0x2a6e4538a999152 0x22343734a9d8bbe 0x224c3f5488d8f22) (w 0x21cc4458840953f 0x2a8e35987689543 0x20c2552c6e10c0d 0x2aa642a8aa7913a))))) (q (q (q (q (w 0x1862555c68f0c31 0x2a6441d4aad8cce 0x2abe42e885a9533 0x2ace2ef8ab18ffe) (w 0x149255aca930fd1 0x224c4194ab787ee 0x59c27787b11573 0x2af636e87549577)) (q (w 0x13da55fc89d10a9 0x1c9c3a44ac18782 0x2b1645487f69587 0xb22563c8a91131) (w 0xe04564c7fb153e 0x25ac2a8897a9597 0x2b3e1e084fe959b 0x27da568c4c50be9))) (q (q (w 0x251a569c6ff0e06 0x1d3a56ac951020e 0x1e343d94ad78d1e 0x1f6442888248f67) (w 0x8d256cc223088a 0x5a56dc67f0d76 0xd0c3a54add87f2 0x88c3c187da95bf)) (q (w 0x2b8626c84f88fb7 0x1d2a571c6e30c0d 0x91c11a4ae5869e 0x2ba644e87e895cf) (w 0x26e64a089b9002d 0x1fba575c6950e9d 0xb14576c83710ba 0x27ca578c4ed15df)))) (q (q (q (w 0x2712579c53b0aa2 0x2bce57989d10a7a 0x2bd6433888b1069 0x178257bc60709da) (w 0x3e427f4af99552 0x1c3c3204afb8782 0x2bfe1bb823495fb 0xe1c580cac5114d)) (q (w 0x2c1655a83889607 0x2c1e16386e509dd 0x20da57ccaf909e1 0xe9456e4b0990ba) (w 0x2c2e342874e95bb 0x2184586c8a910d9 0x2c463918758961f 0x15c2589c68f0d9d))) (q (q (w 0x1b942764b158e52 0x1f663ec8222962f 0x1b3a58cc4910d89 0x54c2b84b1b88e2) (w 0x28fc2844b1d89c6 0x2c7e3c8883b114e 0x227a590c58902cd 0x224c44f4a9f953e)) (q (w 0x2c9654f873e9647 0x9ec1c44b278592 0x2cae34286d29653 0x2cb617c82ed11ad) (w 0x226a597c2f911c1 0x2cc61c28a939526 0x1fa4599c89d0f8d 0x1f2444987fa966b)))))) (q (q (q (q (q (w 0x2ce61e3861c966f 0x10f259dc7310df9 0x2cfe1e08b3d8976 0xb0a5a0c5450e31) (w 0x1c045a04b438dca 0x1c0438c4b458c6a 0x22025a4c635168f 0x2a563578445152a)) (q (w 0x224c41f4b4b86ca 0xe1a5a7c8ad169b 0xd9c51f4b5186ce 0x1e4441d88a70a0e) (w 0x1b5c13d8b510fee 0x224c40a4b538b4e 0x107c42bc857102b 0xb743b74b558bbe))) (q (q (w 0x1c045a988f316af 0x2d66393876696a7 0x2d4c5adc2f311b1 0x2d7603888b296a7) (w 0x1f545afc8910ef1 0xd3411a4b618006 0x1f2644987c896c7 0x28e219fc33f16c5)) (q (w 0x2d7c4104b6386ce 0x1cfa5afc4450006 0x1cfa5b2c7851136 0x2da62f08b6794a6) (w 0x18125b5c8911041 0x123c5a94b6d8db6 0x14bc47184050912 0xf741d28b451692)))) (q (q (q (w 0x2d1631c863500b2 0x204a5a4c5a70a0d 0x8d25a9c831113a 0x181a5b7c34106a2) (w 0x2a6c3ac4b718382 0xd9c2d785df16e7 0x1e063c1878096eb 0x20723c1c2b501e1)) (q (w 0x2dde2228795112a 0x13a45bcc6e10c05 0x2dee3c2883110c6 0x210a5bec2b70df9) (w 0x704103484390ba 0x1e4442985da96ff 0x2e0e2838b819076 0x2d8a5c2c581099e))) (q (q (w 0x160c2754b878b3a 0x115435082349713 0x1d3c3a587290e56 0x6c40f98b8b96de) (w 0x1a143674b8d91da 0x160438e873b171f 0xfcc2138b8d11e2 0x1c041d287190aa6)) (q (w 0x140431c86350ba6 0x20bc5c488cf1132 0x169c283883b0f22 0x2d1447084cf07ba) (w 0x2e4e34286d09723 0xc9c4788b8b119d 0x1cfa5cac8ed0652 0x2afc3f44b978e3a))))) (q (q (q (q (w 0x1cec52985e0957f 0x115439488f10b02 0x1b4424d846d0d0a 0x294e38d88ed0dae) (w 0x16044678b8d11e1 0x2e361d285e10b06 0x1cf411a872b11e1 0x126c36786850496)) (q (w 0x1e3444d885b171a 0xe243fc87ff0f0a 0x23b431c8a5304f6 0x23645ca8b4511c2) (w 0xff459681f305e6 0x1bf438d83a50362 0x1c0438c851105b2 0x18dc5c888e30c6a))) (q (q (w 0x19343034a5391e6 0x126c5c74b8d8382 0x2e5616e87689723 0x2e6638c851316ad) (w 0x1b5a5cdc4cf11c6 0x20ec2834b9d884e 0x238c39f88990f22 0x1da42ce85130e36)) (q (w 0xf7419482dd0ede 0x16041798b2d11b2 0x2d144708a531736 0x18d438087190c72) (w 0x176c5588384968b 0x2e563938b949737 0x294c5ca8b4511e1 0x2612529c6390e02)))) (q (q (q (w 0x18625a2c98d0762 0x2cc439f4b9f8d22 0x2e8e55a83849743 0x1a6422a4ba58586) (w 0xe9436b86d10912 0x2ea634c86ce974f 0x2ea25b3cb670bb5 0x8d42898553084e)) (q (w 0x1cb439784550e32 0x1dbc3b4848f0d06 0x6c42e983a505ba 0x92c3674bab89ce) (w 0x2e04524424b8dae 0x1c040f98baa975b 0x2d5a5d5c6390c6a 0x1c642a28405091e))) (q (q (w 0x2d5e02c83a513ae 0x144e3b785130e31 0x1c625abcb9916ad 0x1cb42e64b998a5e) (w 0x2ebe3b78769091e 0x2ec6367824b0d45 0x2eba5d9c4270495 0x174c380850105ba)) (q (w 0x1cbc11a4baf8c72 0x2eac5d78b56976b 0x2d5e31c86350e02 0xe245d5ca930e79) (w 0x25bc5dbc329175f 0x1a1417982ed1312 0x1c7436b86cf04f6 0x15145dcc4050912))))))) (q (q (q (q (q (q (w 0x1641d289f713ae 0x18d438087190c72 0x2ef624486d69777 0x2efe1d28b9d080a) (w 0x1cc523c11d148d 0x2f0e54189491783 0x2eba5e2c71907ba 0x2ebe367827b0d0a)) (q (w 0x18e431a84890dae 0x109c5d78b9c978f 0x2a041948bc7080a 0x18e431a8059074a) (w 0x2ebe5e08946973b 0x1b5a5c7cb8f176d 0x12245d78b8f04f6 0x2f145ce840b080a))) (q (q (w 0xf741d2871d05da 0x1c645dd82f300b2 0x2e3e31a86390e02 0x1f345cec85d1031) (w 0x15145e089d4975f 0xf745c7896313ce 0x2eec31a87010e32 0x2e3c1088bbe971f)) (q (w 0x1c0438c863900b2 0x126c5ba4b8f8c6a 0x1e7c09f4bbb8dae 0x1e9a5e3c785178b) (w 0x2f2609f87a78f1e 0x4fa5ddc71d1775 0x1fec5e5c7870f42 0x9ec5e7c389179b)))) (q (q (q (w 0xbb44b683291776 0x254403986390c6a 0x261a5ddc9c303de 0x279c5dd8bd185e6) (w 0x1c045c783f71732 0x2e3e5ab8a530c6a 0x13a25ddc1150279 0x2ae444f4bd38762)) (q (w 0xeac39d84f11573 0x2f5630d861d0d0a 0x1cfc5ebc6dd09d5 0x1e1c3c6889f106e) (w 0xa3f5c7eb0fde 0x284241bc77b0ef2 0x1b7c0db81c117aa 0xca43f582c30592))) (q (q (w 0x20cc2754bd98b02 0xb0c44f86e50f0e 0x26625edc7eb0e7e 0x18d44b18bd905e6) (w 0x2e3c5ab81ef0c6e 0x2f76179898897b3 0x133c2758a911691 0x2f7c1fb8bdc97bf)) (q (w 0x1c745ed832907ba 0xe945dc4be18b02 0x2f7c31c863500b2 0x2f645f083dd0b02) (w 0x2ccc4184bb9971e 0xec432684f10412 0x115439882349667 0x1b5c368846d0d26))))) (q (q (q (q (w 0xcc017817c97c7 0x91c11a81d7062a 0x264c47e86fd17c6 0x7cc0d882f305b2) (w 0xe9438c8bd50a22 0x18dc31c86350e02 0xbcc4c24be387fa 0x26125f3c07317cb)) (q (w 0x2f9c179898d1666 0xc6415e81df17c6 0x1c745ed83350652 0x7bc5ec8be10b02) (w 0x2cce5dc8b8f14a6 0xb145dcc6e509d5 0x4fa5f0c7e91062 0x1cc2d78a37946e))) (q (q (w 0x2f54179898c97c7 0xca459981b70382 0x160431b863517b6 0x2cce5ec871d171e) (w 0xca45f3c2f31291 0x2f6438e8b3317b6 0x2cce5c781ef0b02 0x10725ecc2ed128d)) (q (w 0xbb44b94be98c9a 0x9ec5c9860297d7 0x1f34274820b0dc2 0x1e143c6883110c6) (w 0x193420e88131032 0x2fac1d88bd900e6 0x1cca3c6c58103be 0x25e40eb844b0452)))) (q (q (q (w 0xb6417683d50dfa 0x1a1430d8619006e 0x1cd40d8871d0e76 0x218e176897e9033) (w 0x1604273889b1032 0x2e4e2d785da9033 0x1e1442a858110c6 0x1c642a985111032)) (q (w 0xf743c685d309ce 0x294c0f78b330816 0x18e431b8b57171e 0x1e361d287010c6a) (w 0xfdc4b785a71759 0xbb42c083dd12d6 0x294c5c78b330f1a 0x1e365ab8b3310c6))) (q (q (w 0x2cea40cc06d0279 0x8d422a8b3389be 0x2d5e33e86930d22 0x25ca5c7c07317d1) (w 0x2f6a5d6c96b0762 0x1f6c4444bd98652 0x2fae08a813897d3 0x1fc23e7c78f0f9d)) (q (w 0x2d84111478f8f1e 0x1fae3f582c28fe3 0x2f641948b618dbe 0x2fb64a4894717b3) (w 0x180a3eac7d50445 0x1cc20e4bef8db6 0x2fce410844497e3 0x2fd61a5833d0469)))))) (q (q (q (q (q (w 0x226c27486dd0e7d 0x106a5fbc7851062 0x2df25fcc5e110ae 0x92c13582350e56) (w 0x4fa5fdc1b10dae 0x1a3c30d4bfd80ba 0x1fa444e879e97ff 0x300e52088129803)) (q (w 0x20c4602cb170589 0x302644e8c078fd2 0x1e8c605c88b102d 0x303e0538256981b) (w 0x5fa608cb5309d9 0x1fec1c34c138146 0x1cc03788b6982b 0x306651a85e0982f))) (q (q (w 0x1a7430d4c1b827e 0x307e1d584ec983b 0x1a845d382490e9d 0x1ca43958455046a) (w 0xb6437e86830d43 0x18d438081b1074a 0x7cc1fe86370c72 0x308428887189843)) (q (w 0x1d62610c6350e02 0x2a9c3cf4c238dbe 0x309e2bf84e8984b 0x30a63ba87730005) (w 0x283c0db8b570c35 0xf741d28b8f180e 0x283c5ab8618980f 0x205c60383ab0762)))) (q (q (q (w 0x1e7c3d187850f16 0xbb416c897d027e 0x258403981b1074a 0x18d438081ef03e6) (w 0xfdc4e983fd0c6e 0x205e17989968f17 0x294c3c68c210f15 0x2d5e3fc83888f17)) (q (w 0x1e8c3e5c88b0f95 0x16743b78a2c980f 0x1c041ee85071692 0x47409c4c218c72) (w 0x20ec3c8879d1857 0x308626782dd1842 0x27d2616ca5d0a15 0x3086529878b1842))) (q (q (w 0x2e12617c5830bb5 0x4542864b858b4e 0x30ce3c782c49863 0x4e25dac6831769) (w 0x30de2758c35984a 0x30e60d381ab0589 0x1e82610c78d1841 0x30ee3fd87a19126)) (q (w 0xadc18b4c3d8272 0x169c5c08b48987f 0x31062678c369703 0x2d22621c7270ed1) (w 0x29244fb4c45899e 0x160c3c28be0988f 0x27ac48387f90382 0x31141c4895312de))))) (q (q (q (q (w 0x1bcc3a58319188e 0x19f43478b8b17f6 0x310c36b86cf04f6 0x7bc0f982ed05ba) (w 0x18e40d883dd074a 0x154c1f984270c6e 0x18d43808c210e32 0x294c2e984e70f16)) (q (w 0x2e2448a4be19076 0x27dc51384cf1716 0x1c040f982dd1886 0x1a0c3a34c478362) (w 0x1b7c3aa4c498cfa 0x11140e0847d058a 0x22b44028821077a 0x1de43c387750ef6))) (q (q (w 0x177c2bf85730ee6 0x19c52c84ed107e 0x31142d38b810232 0x23fc48788f9099e) (w 0x1dce48388fb11ea 0x25bc3baca771711 0x1dcc2c185db0b4e 0x31245c58139027e)) (q (w 0x311c0f781f305da 0x18e40d883dd074a 0x1c642a983f30816 0x1e2c31a87011842) (w 0x1e7452985d309ce 0x1e44429882f0fce 0x2e544cc477397c2 0x2e2447e477985e6)))) (q (q (q (w 0x6c44c981f31716 0x20ec3c8882f05e6 0xe945ee84cf188a 0xf7438086390ef2) (w 0x1c642a983f30ee6 0x1c04273878b1842 0x10123b9c6350ba6 0xe944eb87798a8a)) (q (w 0x1e1e12a83528ef7 0x99c357836117d1 0x1c623c5c7550eb2 0x164410c501177e) (w 0x20fe38086390c6a 0x23d609f8c010589 0x29661b381c11595 0x2f0454089d51392))) (q (q (w 0x1a3c379874b0632 0xb7462186cf17f6 0x1fdc1c44b8184f6 0x1d2c41d83190f22) (w 0x2fec26686f31692 0x11442448b8112c6 0x14041ee83a5080a 0x9ec02c82dd1886)) (q (w 0xe24562883a8f23 0x241426683271692 0x27844f38b8b17f6 0xfcc2a284271502) (w 0xf741d287910816 0x1c643b98a530c6e 0x7cc16e8c4305da 0x1c0431c86350362)))))))) (q (q (q (q (q (q (q (w 0xf745e1883f04f6 0x1c0438c877314a6 0x84441047918c6a 0x1c0431c80590f22) (w 0x15144eb42118c6a 0x1a8437e479187ee 0x27842a983fd0a22 0x18e431a85d3074a)) (q (w 0xb660d882d90c6e 0x1d2c4f5831914b1 0x2fec36786f30d1e 0x27dc2448bbd04f6) (w 0x254c3bd89f112de 0x310c16c852f1312 0x1e440f782ed05ba 0x18e402c81f30422))) (q (q (w 0x1c0438c87730c6e 0x1872108c2f30c6a 0x1cc09e42d987a6 0x1dcc3c689e48a23) (w 0x193410446a18422 0x29c06c47738382 0x1e4636f873e8ef7 0x1fa444d88218586)) (q (w 0x1fe41c247858f0a 0x143454c85de8fd3 0x226e606813c907f 0x29662ef8a991691) (w 0x23e2562c3d309fd 0x1cc3b94b8180e6 0x254c2d389629717 0x137415c86fc972b)))) (q (q (q (w 0x2e3c5d78772977f 0x2f044b04baf80e6 0x1e344fa89d305ee 0x294c1ee83fd07e6) (w 0x2e643bc42118422 0x20823bcc3a50e32 0x1de23c6c8a30fde 0x16438086a10422)) (q (w 0x1f12108c2f90c6a 0xcd43f546a19152 0x294e5d182c08fd7 0x1bf25d1c4d90a45) (w 0x1782189c3150626 0xc5642e84a710b6 0xd5242dc5a91705 0xa241c44bc3861a))) (q (q (w 0x2fa609a8b2c97c3 0xd5e1ab822906b5 0x10121adc5490e31 0x2ed424787191766) (w 0xb7428987690ede 0xe9438081b103e6 0x144e31c863500b2 0x20c25d7c3b1175d)) (q (w 0xeac2768bb3978e 0xb2459a8204978f 0xca45e3861d036e 0x1b3c13d868f145a) (w 0x1cc4f389990dae 0x2ebc508896313aa 0x279c4ea84cf0912 0x15042a589f7080a))))) (q (q (q (q (w 0x25fc17987190a6a 0x28140f7896305da 0x77c17c851311e6 0x1641d283dd0e02) (w 0x84431c86370c6a 0x1874238861a8a27 0x18de3e782068c6b 0x13ea5d7cc3d0711)) (q (w 0xcbc1c44bc789b2 0x1fae2c787ea97f7 0x1d62606c8a910c1 0x2f6a610c5bb06ce) (w 0x181261ec3350b1e 0x311e1628c458dc6 0x163c5358ab90e7d 0x11b43684c49866a))) (q (q (w 0x1cc1054c4b8dae 0x189c36d875e989b 0xf8c2dd850c8ebf 0x31463708626989f) (w 0x163c5354c538a16 0x315e2c784ea98ab 0x2b6262cc4c70869 0x229a62dc14b029a)) (q (w 0x224c4564c5d981a 0x894114837a98bf 0x194c2fd863e98c3 0x140994c638e02) (w 0x1b0411a4133800e 0x319e5a9842098cb 0x2c8e39e8b2310c9 0x147a634c5c30a3d)))) (q (q (q (w 0x1492635c4df0b7e 0x31b6388812f09c2 0x1daa637c12f1371 0x31c638883730b8a) (w 0x31ce51d8a9109d5 0x31d6039806d1179 0x31de19c83450469 0x21b263ccb4509d9)) (q (w 0x1072563c627158e 0x1aa456c4c7b9806 0x1b843154c7d8d4e 0x3206262843c98ff) (w 0x18f2641ca4f0839 0x2a442854c858bf6 0x2a4626783e314d6 0x2c1e19a858f160d))) (q (q (w 0x1d02643c4b90be9 0x224c4324c899572 0x322e33489ce90cb 0x58a646c85d10d1) (w 0x8404f4c8f829a 0x317e62f88709923 0x21ca453ca8f114d 0x12cc2f948739116)) (q (w 0x12cc2e185f2951f 0x325625f85f49927 0x21b264bc5bf0bdd 0x19a44e146a18d42) (w 0x2dc05c87f090db 0x63c0c9814b0292 0x20d43f68b069933 0x219e4458866960f)))))) (q (q (q (q (q (w 0x1d2264dc52b1745 0x1d245114c9d8d1e 0x20ee606883a9447 0x1da2573c26d15cd) (w 0x1c1c3218c0d8de2 0x32863598766993f 0x316a3c0c7810005 0x328e0b181670136)) (q (w 0x1482652c7070c79 0x1c3431f4ca78b8a 0xdea654c5fb0ca2 0x6140b14cab8612) (w 0x224c41e87b10a0e 0x6164188833113a 0x2bfa3d8c36714e1 0x17e4314483186f2))) (q (q (w 0x29c62e28a6c9067 0x107257fc68f0c3d 0xc3c37e4c119822 0x20064018800995b) (w 0x32be1f185f90c55 0x16ec6108b4f0a11 0x2ed43b44cb18e3a 0x131432c843a9967)) (q (w 0x323664687a4996b 0x1862438c89310e1 0x8d2449c6910786 0xd6265bc3470676) (w 0x18ea1acc225045e 0x133c6394cb98bf6 0x1ee640187b898e7 0x32d265dc71d0ead)))) (q (q (q (w 0x1c746104cb587f6 0x1dac35d8bb4997b 0x2dac4034cbf8ede 0x2c0a5b5c3bd088a) (w 0x187a660ccbd06ce 0x33163a38cc38de2 0x1db63b686e90edd 0x1dbe4e983b1141d)) (q (w 0x76a663c5bb1471 0x33260d7802f049e 0x1b12399c6830e65 0xe9420446c58cfe) (w 0x101e1d284068813 0x10122fec3a90bf9 0xe9c2724405874a 0xf6e1d183da89cb))) (q (q (w 0xf5a1eac3a307a9 0xe8c1ec43d78746 0x149e299852687b3 0x1a8a0fbc1b103ed) (w 0x6bc0ed46a38cfa 0x75e0d781d683b7 0x7620eec1af03b9 0x19fc58c41d9835e)) (q (w 0x2e663818b989633 0x1a32573c1af15cd 0x19d4345468d8cea 0x7960d481e48d17) (w 0xaba0f3c1a903cd 0xe6c1df42af8356 0xef61cd83bc877f 0xfb21f7c39d07dd))))) (q (q (q (q (w 0x69c0e443ed873a 0x1ac633b86b08393 0x1aba1ddc39b0775 0x191c65746af8cee) (w 0x313e08e8c4e995f 0x296a5d3c22b174d 0x19dc63e4a5b88a6 0x1dfe3bf800298fb)) (q (w 0xa3bbc7770005 0x1e2401240038efa 0x1df63e88222804b 0x88a3c4c7d30445) (w 0x1f7413442238fae 0x1f463f182ae84d3 0x1112157c7e5055d 0x207c22247d3903a))) (q (q (w 0x1f7641184448faf 0x11123f1c8250889 0x211c2b24445904e 0x1b9e44786e68acb) (w 0x15923dbc8a90f6d 0x22743734565913a 0x1e6e445879a8dcf 0x1e92012c88b0049)) (q (w 0x200c3da47a590ba 0x1df644a877c8f6b 0x1dda3e9c8950fa5 0x225c3c44777912e) (w 0x1f5e44b87d68f13 0x1efa3ddc8910f75 0x224440347bf9122 0x200e448880c8fcb)))) (q (q (q (w 0xa3e8c8910fa1 0x22141114003910a 0x1f7644287dc8447 0x20223ccc8510f31) (w 0x2144415480790a2 0x2036428884c9013 0x1f8a3bfc8510efd 0x1fd43d647e390a2)) (q (w 0x1f0e3fa87c28f5b 0x5a226c44d002d 0xe8c00b43a7874e 0x1fd64da80168747) (w 0x5a1ccc399002d 0xea400b43a5874a 0x112622480168753 0x5a229c453002d))) (q (q (w 0x26b400b481d929a 0x208e4ce8016903f 0x5a412c9a1002d 0x26f400b48279306) (w 0x211e4e080169057 0x5a426c9a5002d 0x237400b48519362 0x22164d4801690bb)) (q (w 0x5a445c969002d 0x240400b488f9176 0x5600a8454802f 0x1152448c92308a9) (w 0x4422a400b8016 0x115649e88908023 0x1fd22fec1b50bf9 0x24841cc47f59276))))))) (q (q (q (q (q (q (w 0xea60da83a88733 0x207a40ec9191039 0x249c411481f926a 0x209649588249047) (w 0x20aa413c91f104d 0x2514423482b9286 0x2136497884c908f 0x2172428c93910a1)) (q (w 0x24c4442485d91a6 0x222e48e888a910b 0x5a447c8b5111d 0x112c52d401791ee) (w 0x22560e08c469123 0xb0244bc1c10c11 0x32d244ec1c115c6 0xf241d348a980fe))) (q (q (w 0x22d627c84ff09ba 0x22ee19383291225 0x237615682ab0fe1 0x23de16482c3037e) (w 0x240633083c70879 0x22765748a411139 0x2c00880151371 0xf2c21e4921943e)) (q (w 0xe8a491c661098a 0x26e249ec129024a 0x18fa4a6c129024a 0x61454849698e1e) (w 0xf8c267833518ae 0x12fc36741858b1e 0x41440e49838d22 0x118c56c499d81ee)))) (q (q (q (w 0x18143038675047e 0x25ac1f189749343 0x135c1f28836934b 0x1f8a4d4c5090a1a) (w 0x23ea4d6c5b90b66 0x17aa4d8c329065e 0x26f62e389b58966 0x27061dc80991575)) (q (w 0x1acc52dc1ef0c79 0x2a4638586630bf6 0x2b8e3f688670c09 0x2d7a623cb050581) (w 0x13c265ac4d309a2 0x332e09f8c25984a 0x2c5c1614ccd8b06 0x2f6a667cae9154e))) (q (q (w 0x78c3f84b6196c2 0x1c9c3b54bdb83c2 0xa6c148823499a3 0xa6e2d08b108523) (w 0x176a588c6f30a49 0x16743b34cd38b46 0x2a6c2ed4cd58d4a 0x335e2b985a10536)) (q (w 0x176a66cc57309d1 0x33762b98cdb8b42 0x334a66fc70919a1 0x45c09c4ce18ae6) (w 0x29bc51f84ea99c7 0x176c42a8853154e 0x339e2e4892099cb 0x1fca674c72b0e95))))) (q (q (q (q (w 0x336a111c3370446 0x11cc05943378aee 0x336e01b83d68fe7 0x292a675c10d09f1) (w 0x544134a4b87e2 0x1082676c00b0022 0x211a677c0730762 0x33c6513800b0022)) (q (w 0x33ce051808501b9 0x4f267ac3690eb1 0x1e7267bc05f0236 0x1ee40c74cf994de) (w 0x16042f04cfb9162 0x33fe33d873a99fb 0x1cfa680c52d09f1 0x13646804d038e42))) (q (q (w 0x31ba682c10d1a03 0x9843ab4c6f8262 0xe6c2744d0784ba 0xac416a4d09873e) (w 0x1f4c43c868c9a17 0x343e11f8d0d8cea 0xa36146877d0fbd 0x12ac688c7d31051)) (q (w 0x1c341fb851e9a27 0x345e11f868c9a2b 0x346626c852d0a45 0x346e1ce839b171d) (w 0x1f5268ec6790c09 0x33fa182c3050fa2 0x17e437347d18cea 0x347e11d874299ff)))) (q (q (q (w 0x2dee34383b716f5 0x1cea681c31f1a05 0x2fbe343845917de 0x20ca690c0470c55) (w 0x4fa691c26104b6 0xedc65a4d2580ce 0x349e68484eb09e2 0x1204694c4850c4d)) (q (w 0x7fe0ff813e9a57 0x1b5a690c0451a41 0x17e43014d2d8d66 0x34c60a781909a5f) (w 0x12aa699c49d17e5 0x182269ac4430882 0x1d2a304c46108ce 0x21fa69bc2d50dea))) (q (q (w 0x345e33a8d170fb6 0x34e633d86770ea9 0x34ee1b087250eb1 0x1db269ec4670c05) (w 0xfdc31d4d3f8d66 0x350e26c84fc9a83 0xd7c1c283030321 0x351667b88370faa)) (q (w 0x107a6a3c3190709 0x11f43aa4d4980e6 0x34726a5c5ab0bbe 0x8ec39e4d1d8cea) (w 0xd841c24d4d8d12 0x354624e841e9a9f 0x4fa6a9c0370745 0xd7c1c24d5580e6)))))) (q (q (q (q (q (w 0x97c6984d57863e 0x1a245b68d4c9a63 0x35660f982e49a9b 0x592070c0e109d5) (w 0x4440f4165830e 0x347a0c3c00b002a 0x14b455b4d1f847e 0xd8c1c34d5b89b2)) (q (w 0x357e3d281389abb 0x358609f8c070419 0x358e38486b30c81 0x13f26b2c6db1a95) (w 0x354a6b3c4d9021a 0x6242ed4d53835e 0x33b64c98cec9ad3 0x1cea6b5c05f1a4d))) (q (q (w 0x2fcc27485630c02 0x3840228837196a 0x35ac09e820d0416 0x11ec6848d250fa2) (w 0x158e44186ae808b 0x1d5a684c7bf03cd 0x168c2224d6b8e4a 0x35be35c8b589adb)) (q (w 0x35c61a686971585 0x35ce08a81df05c9 0x28f26bac0150749 0x2d7a51ec45908ba) (w 0x34946708cf719c6 0x1f8c43e868a9aef 0x35ee44486ae9af3 0x349467b8ce30fe1)))) (q (q (q (w 0x9f440087a71aae 0x11ec56c4d7d8506 0x176c6708d03147a 0x20e442f88a50bc2) (w 0x1604141827d1afa 0x35fe34286d89afb 0x338c1b1832d0fe1 0xe246ab8d2519ee)) (q (w 0x20043d387f1870e 0x36062c085db10be 0xcfa6c1ca350279 0xc7c6a74d858d76) (w 0x9f414187d89a9f 0x1adc0f9863c9b0f 0x2c008884c9b13 0x206a6c5c9f1002a))) (q (q (w 0x17542108d8d9792 0x30c06b4d8f80e6 0x23240ae800d0122 0x8a412384470896) (w 0xf5c24d84a7044a 0xdc210817d03b6 0x4d46858d8d1992 0x1cc6b383ab03f2)) (q (w 0x136427c852d13a2 0x27cc2c48911021a 0x1082685c58113c6 0x82242bc5df10ae) (w 0x1f2409e81ff1ae6 0x2b646ab87fb0f42 0x964388893f0506 0x7fe4db8a1d06f2))))) (q (q (q (q (w 0x363c0ff849d10ad 0x161415889951456 0x1cc6b383ab0aea 0x136427c852d13a2) (w 0x27cc2c48911021a 0x353a0ffc58113c6 0x2b6440d8d739002 0x16142ea85ab0842)) (q (w 0x29bc3ac45d58aea 0xd846a78d8d8fee 0x175442b849d15b2 0x2f3c14181ff0e3a) (w 0x342c18c8bf504b2 0xeac29689d100e6 0x13640868d6709f2 0x16142ba89e31222))) (q (q (w 0x24fc4a085810b12 0x27cc4db8a1f143a 0x35f44f141ff932a 0x26dc50e893f1a0a) (w 0x2fd66aa89d08bab 0x217c3d38d0b8baa 0x16b456c4d8f8bc2 0x1d0c39f86870e3e)) (q (w 0x340c6c78911065e 0x24fc2f0885514a2 0xa0c13e89b7143a 0x340c5498d569b1f) (w 0x168c6c9cad91b23 0x17544e884a31b2b 0x27cc4db8a1d127e 0x365e23d828304fa)))) (q (q (q (w 0x20043da81650709 0x1a1c22f8743114a 0x365c4888d95065e 0x9f41418d8f08f6) (w 0x27cc4db8a1d127e 0xd8c56c4165941a 0x278c5bd85a30b5a 0x26dc50e893f1a0a)) (q (w 0x2944681838713e6 0xcbc488832d10aa 0x363e42f88010712 0x178442f87a717ea) (w 0xcb41b18d929b2b 0x1e843fd8389070e 0x1bdc31d4d779aee 0x19641fb86b30a52))) (q (q (w 0x24fc2d18d769b27 0x365423d89b7143a 0x274468289e31b1e 0x1e7c3f84d7793e6) (w 0x278c6bb8b7b0ff2 0x26dc50e893f1a0a 0x31ba3f8c9d113e6 0x13642968d1914e6)) (q (w 0x1f245f7804513c6 0x2a9c5208a510f42 0xcbc1c487f90ff6 0x24fc4e887f11222) (w 0x36542ce89f30e22 0x2b643fd8d5c808b 0x2f3c18f832d1796 0x1fc64db8a1d127e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc25bdcbc910bd 0x128c6ca847b0b46 0x5946ca804500e6 0x1cc5e64045941a) (w 0x1cc5dd41658712 0x196431889d105ca 0x172449084c30da6 0x1bf42fe86b30ee2)) (q (w 0x2b644f1847709b2 0xd7434286871afa 0xe143a1871b0e3e 0x1c444db8a1f16ce) (w 0x1e9c4008a2b0562 0xa24464827b10be 0x21545288d0304fa 0x24fc50e8a0d0bb6))) (q (q (w 0x342c48846318506 0x1e9c4f98631065e 0x1fc602285db10be 0x24fc6828d8113c5) (w 0x24444f989b7143a 0x217c4008389065e 0x1e9c3f88bf50bb6 0x11602285db10be)) (q (w 0x1fc61c38b370415 0x29bc5a8837f1471 0x2d9c42f88531002 0x11438e85af0bb6) (w 0x2442022c99503fe 0x16240ffc9e31a0a 0x1bc43b84bcf8b02 0x364c31d82e317df)))) (q (q (q (w 0xfdc38686b31ac6 0x34162d78a2a85c7 0x2442171c59d05c6 0x2f3c31885d5065e) (w 0x360419781fe8bab 0x287449f85d50712 0x176c42f8801136e 0x132446441ff979e)) (q (w 0x2d4413d82890db2 0x7fc38e873b0d0a 0x217c42a880114a2 0x19144ca82e30bb6) (w 0x27445e78649142e 0x2e420ffca0d0c9a 0x7fc02242e38d4a 0x31bc291404593e6))) (q (q (w 0x4c429241ff8e22 0x13e22eac71107f2 0x17544dc863181f6 0x10d25c8c4d914e6) (w 0x13449084bb0782 0x292c28f85250b92 0x2f3e1fc84d90e12 0x1c9c6b888310ed5)) (q (w 0x358e40083849a17 0x18aa6bbc4d90a51 0x342c6824d7d83c6 0x28a450f89410b3a) (w 0x34164f98711008a 0x20c46218d851519 0x28a450f89411ae2 0x36341c24d0b8e22))))) (q (q (q (q (w 0x16646c2c31d1b03 0x2b6442483610e4a 0x77c1044d8f8fa6 0x206c63087cf05ca) (w 0x6dc01b841d03b6 0x4346b382d50756 0x363c2bb8911069e 0xf745aa845b093a)) (q (w 0x287449f81f90a52 0x28343268a29136e 0x342c51582b10e22 0x139c4ca828304fa) (w 0xc0c1114d9389b2 0x1fec0c7838502c2 0x1e743d083670f6e 0x287449f8115027a))) (q (q (w 0xc0e5bd85de82c3 0x173c16a844719b5 0x24441a7810d1ace 0x12746c7855b0aee) (w 0x139c6c9830308b6 0x26dc50e893f0ba6 0xa0c0b082b11452 0x1cc6858a2b04fa)) (q (w 0x58615e899513a2 0x1c945e488b10eb1 0x215c24e8ad906c2 0x278c2bf85730762) (w 0x24fc13e828302c2 0x283432689b7143a 0x342c51589d100e6 0xd9c60a4161932a)))) (q (q (q (w 0x5840398bcb9796 0x26546858a2b13a2 0x336e69d8ad882c3 0x28da69dc4d109d1) (w 0x1144f98d0502c2 0xe120b0c9d100e6 0x2e42682c7a10ff6 0x1c943ad4b918a5a)) (q (w 0x35141c284870446 0x1e9c400836719c6 0x214c537885f0f72 0x24fc15e828304fa) (w 0x2d44243c9b7143a 0x363e033885f1002 0x22c440087b91a89 0x20dc3ea87250eb6))) (q (q (w 0x9f402f806719c6 0x1d723adc3670506 0x1d6c3ce8d9394de 0x26dc50e893f06ce) (w 0xe1c580875c8eb7 0x11f423f875b1b2b 0x160c1b38d8f0bbe 0x336a3adcb9113c6)) (q (w 0x29bc1c3827d0506 0x177c42f88531002 0x15fc1b3875b1a26 0x26dc50e893f0ae6) (w 0x1b45c889e30816 0x1d6c1b38ce48eb7 0x1146858a2b0b5e 0x5845c889e3132a)))))) (q (q (q (q (q (w 0x1e9c692475b93e6 0x3512243c85f090e 0x1e9c3dc8d2519c6 0xd9c3ae88b11002) (w 0x121c2ef847d08fe 0x287449f827d0506 0x6f41024487936e 0x454172822303be)) (q (w 0x4f41ae836106ca 0x1e9c3e783870712 0x1cac3a642059002 0x363e1b38d949a8b) (w 0x81442f85df08fa 0x24fc15e8583090e 0x278c1588711143a 0x336a102ca371722))) (q (q (w 0x9f41418d13153a 0x15cc2bf8bcb0512 0x28dc4db8a1d127e 0x2e444f1875b040a) (w 0x342c5158a0d0b5e 0x102c4ca89f3008a 0xdbc65f404582c2 0x116173804482c3)) (q (w 0xa74149836f1965 0x121e1fe8642840b 0x34523adc3b50839 0x8d25c8c52d09b2) (w 0x1cac31f863b04ea 0x1d3c3a586970de2 0x32ce35a89209797 0x342e25884bb1241)))) (q (q (q (w 0x2e5a68ac0a301b1 0x11ec2ed4b319662 0x11617680449b2f 0xe1a6cccc8d027d) (w 0x349441b4d9b979a 0x2d9a67bccf719c6 0x367e2d78d9d8e3a 0xf5a6d0c0111aa5)) (q (w 0x1bc431e4da38016 0x195c35987671b4b 0x1d9c378863a9b4f 0x195c6d386b30422) (w 0x16241978ba09b4f 0x2eae5d583849743 0x36a62d585a10fc5 0x36ae2d585a117e5))) (q (q (w 0x13b26d6c58319c9 0x134466c4daf954e 0x36c659b838099b3 0x33c6513801519e1) (w 0x13e26c9cd9310a5 0x28e26d9c4d90a5e 0xf745c74db594de 0x2ac42ed4db79816)) (q (w 0x36e61a78aea9563 0x82c603cc070279 0x36f63d081369b77 0x17826dfc5810bb5) (w 0x16242ed4dc1894a 0xa7414982349b87 0x1a0c3b38a269b8b 0x43c00b4dc78cfe))))) (q (q (q (q (w 0xfe46ba4dc9821a 0x1c6c39d4d7587e2 0x2a4e54983889b97 0x30526e4c0fb1b91) (w 0x1a042fe4c158f42 0x10ec01584328bfb 0x373e1ed84329b9b 0x13aa6e8c0fb09f5)) (q (w 0x37562ed8dd39552 0x2141e284bd0869 0x375e3348718878b 0x37661fc81310a41) (w 0x21d26edc4e1074d 0x2a6c3aa4ddd8f4e 0x1c743aa4a9b8bb6 0x378635c8bb09bbf))) (q (q (w 0x1da26f1c0a902fd 0x1a545344de58d76 0x363e2d78d8e9bcf 0x177a6f4c6ff0e31) (w 0x120624e841b0902 0xe1a6f5c2811ab9 0x1a1c3014d239a46 0xf7428f4ded875e)) (q (w 0x37c623883d69bdf 0x37ce24e85ad0bbd 0x21f2695cd2b0bbd 0x37d634583bd100e) (w 0x189a6cbcd970bc1 0x34ac6fbc47d08f2 0x220644086b09a57 0x147a6fcc2870711)))) (q (q (q (w 0x196431d4dfb8b92 0xee42784dfd8d66 0x144e289863c9bff 0x380637f87510c76) (w 0x101a701c3290e79 0x1012319c6330922 0x381602b848f0a3a 0x177a703c3110e65)) (q (w 0x12942ee4e09894e 0x382e25785f2894b 0x310a706c48f0811 0x1a3c3a34e0f8e16) (w 0x13ba709c7291c23 0x1acc1024e159612 0x14420342058e0e 0x386634886d89c2f))) (q (q (w 0x142270dc3e316a9 0x2a642844e1d8dba 0x2d944554e1f8bb6 0x1a5c3a74e218e3a) (w 0x9d431c81f69c47 0x2ddc04f4e2580b2 0x389e03f83a696ef 0x38a6291848f080d)) (q (w 0x38ae38184e10a4a 0x38b65b386dd1c3d 0x38be61488050779 0x28ba718c4db09f9) (w 0x74430d4c7f98fe 0x126c06d4e338d26 0x18ec108863c9c6b 0x38e62d485de9c6f))))))) (q (q (q (q (q (q (w 0x142271dc5fb0c35 0x17ec30c4e3d949a 0x13642924e3f8ca6 0x43c07d881c9c83) (w 0x39160fa8c629c87 0x2dd442986dd1c79 0x126c36a4e3d8bbe 0x13c2724c6851c8f)) (q (w 0x2dcc2ed4e4b8762 0x194c2fd8e3696e7 0x47c3c04e4d8e02 0x2fcc22289a90232) (w 0x143455086269c9f 0x7243dd8bf29ca3 0x1eee550862a8393 0x3342729c4d909ed))) (q (q (w 0xf1c27b4e558dfe 0x2b8272cc53f1caf 0x2c346294ae18a56 0x9ac0fb4c53949a) (w 0x397626286d89cb7 0x387a72fc1311c81 0x15d42cf8e6189aa 0x347e68f83889cc7)) (q (w 0x13142f94e65865a 0x15842754e678a66 0x17ec37e4e698aba 0x357e6af87ee9cd7) (w 0xd427c4e6d8586 0x19a43194e6f89ee 0x39ce2c184f09ce3 0xb0a617c5a7185d)))) (q (q (q (w 0x14cc2f54e7595da 0xf2427f4e77898a 0x132c2f84e798216 0x248e04389229cf7) (w 0x328273ec3f30c75 0x1c346a04ca18e0e 0x1ae42e3876c9a83 0x3a0638685249cff)) (q (w 0x1d3a741c25103ad 0x1afc3214e858692 0x2ade3868ab69d0f 0x13f2744c3490e95) (w 0xf1c27d46178c2e 0x373e6e68dce89f7 0x397426285330d2a 0x3a361a387489d17))) (q (q (w 0x3a3e1d0839b16e1 0x17ca31bc63710d5 0x1e3c4354e91896a 0x3a5652e81389d27) (w 0x3a5e291848f0a49 0x3a66381852f0a45 0x37a274ace950a15 0x1f9c1614e9b8cd2)) (q (w 0x123c2e74e9d911a 0x20041c44e9f8a4a 0x3a8e3e3820c9d43 0x3a62752c54109f1) (w 0x1ae43b64ea78b96 0x3aae14483869d53 0x1c62756cc5f0c4d 0x2d1a757c7010cae))))) (q (q (q (q (w 0x6742f84eb18ca6 0x3ad632f87189d67 0x3ade28f80570a45 0x3ada1ffc3ff0a41) (w 0x3ae638184d90a5e 0x1c6275dc7030e31 0x187275ec7030a6a 0x1542924ebf87aa)) (q (w 0x369e3808da680ab 0x3b061cd839f09d9 0x17aa700c6b31c01 0x3b1624d8ec38b3a) (w 0x13fc37686130e31 0x1a541eb4ec794ce 0x14b45604ec98d1e 0x40427c4ecb89b2))) (q (q (w 0x3b3e26c85311d9b 0x1d2a768c4b10879 0xc645754ed38de6 0x1ba43798eb69dab) (w 0x399e2e28e669daf 0x3b6608383c709fd 0x13e276dc5c50bd5 0x1a3c6a24edd89ba)) (q (w 0x3b8613686d49dbf 0x13ea1ffc12b07fd 0x16fc58a4ee389ba 0x3b9673a84ec962b) (w 0x3b9e2e0872d0ae1 0x13dc774c6f30e8d 0x3bb6235846d1dd7 0x3bbe38683f70c81)))) (q (q (q (w 0x30f2778c4df1d6d 0x20543fd4c3d8e3a 0x3bd62708ab69de7 0x36ca77bca9d0eb9) (w 0x2a406e4ef98202 0x19c277ec4c31df7 0x16a42ed467183f2 0x3c06203851e9dff)) (q (w 0x394a76cc5471db1 0xd741724e53878e 0x3c1626f85229e07 0x3a0e30e8e830c31) (w 0x3dc7714f078dee 0x3b8e349862081ef 0xb92784c2f9136d 0x1c9c7084f0b8e22))) (q (q (w 0x3c3e22585ce9e1b 0x2e8a788ca6f1841 0x1c747884ba38e22 0x3c4e2e287669e23) (w 0x75a6b7c5c71add 0x54c0784f15849e 0x1a4c30d4f1789c6 0x3c6e19483849e33)) (q (w 0x10cc6e6847107b5 0x111c2598de09e3b 0x2c00a88249bc3 0x376a78fc9e10022) (w 0x1c3429085230806 0x124402884089bb7 0x18ea790c433087a 0x7ec20e4f238e0e)))))) (q (q (q (q (q (w 0x1112792ccaf07c6 0x356a793c4670aba 0x1c3c5be4d5b8e1a 0x1acc38386409e53) (w 0x3cae2a087188c83 0x3cb62c0871d14a9 0x934797c03703ad 0x1bc430d8f318c32)) (q (w 0x3cce3478ad70e8e 0x79279ac34f11f9 0x796313862b04ca 0x3cde2c0871d1535) (w 0x3ce611a8b6f1a89 0x21725fbc58117ed 0x23b40058011002a 0x2c5626f8b149e77))) (q (q (w 0x8d2707c8311c1d 0x1d2c3a382550612 0x237646e82c29e7b 0x37ee38484df1bf5) (w 0xd56112822f06a9 0x3cfe2c4832f16cd 0x291a682cd050271 0x366a7a0c07307c6)) (q (w 0x35a6cdc06d0512 0x24fa0b8c0db02e2 0xec43034f4385da 0x3d1e0d681a71e8b) (w 0x4ea7a4c3670709 0x29bc51f4f4b823a 0x32160f98c849e9b 0x36a7a7c3f71951)))) (q (q (q (w 0x14227a8c4cb033e 0x1b409f4abd957a 0x3d5634a8ac29ea7 0x2ce260ec1d11839) (w 0x1c1c6214f578dee 0xf527adc6b31eb3 0x169c3aa4f5d88e2 0x16045354f5f8e3a)) (q (w 0x3d8e08a85289ec3 0x3d9631e84910809 0x3bfa7b3c3c709f9 0x151474d4f69955e) (w 0x3db62a587189ed7 0x2b427b7c2f7122d 0xc645854ad18a9a 0x24947a389329ee3))) (q (q (w 0x1fbc3d28c2a9e8f 0x3d0c48d8c391ee7 0x3dd649f82f911a2 0x13f27bbc7051e55) (w 0x1aec65b4f798de6 0x3df624585f49ef7 0x17d27bfc45b0b31 0x2d227c0c4c50a7e)) (q (w 0x3e0e6a584790dba 0x177a642c70f1909 0x195c7004f858936 0x2ca65948e5c9c03) (w 0x14e44688d551249 0x23467ba892d0a7a 0x191432f86691e8d 0x219c3d288d10e32))))) (q (q (q (q (w 0x24b438187ed0fde 0x30e417b89171eea 0x18aa468cf431236 0x219c1048607081e) (w 0x1f9c3f68b0d0f96 0xb140d681a70352 0x195c4998925126e 0x2e64322865f0cd2)) (q (w 0x3d0c48d81a70356 0x3dd449688d11252 0x16045b041a79ede 0x6ae0938ef48353) (w 0x1b4436c848d0d89 0x103e01b83d4835b 0x234634a84bf0db1 0x17ca48bc53b156d))) (q (q (w 0x2baa48dc19f0996 0x69c49f49258692 0x236e78488da834f 0x394a494c4d91d31) (w 0x151c07b492d8a5a 0x6ae29d81aa81ef 0x236a454c54d1151 0x1c0471b49339a36)) (q (w 0x24fe26c8ea6926f 0x397a55bc7011cd5 0x15344914b618e22 0x30e633a8f269247) (w 0x38aa45ac53f1169 0x11446f04d1b801a 0x33be3268cee88a3 0x35325e7c52d179d)))) (q (q (q (w 0x169c71e4d4d8472 0x24c00280949bc3 0x25632f8f328127 0x26e251ec58b1479) (w 0x1112715c95f0102 0x2dc271bc5730afe 0x1bcc30b4b718bf2 0xd3c3a5874f1a6e)) (q (w 0x546d04617821a 0x10b436b86bd1b43 0x76c1eb8219042e 0x13f411a803708e2) (w 0x1ca40d7825109f2 0x1d3c34186f30e56 0x4341a78ae51a6e 0x31d45ae88de842f))) (q (q (w 0x2b960e382c48433 0x2d760f1805f0411 0x1b6263ac1a71c5d 0xb2269bc697053e) (w 0x1bc430d4e2f95da 0xbe446c4e3d993a 0x397e79286069ca7 0x17d274cc4710e9d)) (q (w 0x4642854ea7898e 0x3c261f18ef589ae 0x107c302827b1c91 0x1f2c6058867041a) (w 0xb1474986069c93 0x17c426285549d27 0x297451d4f258bde 0x2ae462b4f278272)))))))) (q (q (q (q (q (q (q (w 0x2ae636f86e50e7e 0x17e4799c3e30c4d 0x61e50581869e87 0x1c9c7a3c70b0df9) (w 0x1a5c1a6874e9edf 0x95479e8cbe869b 0x61c2e08b590d76 0x35bc54687470d2a)) (q (w 0x3dd639389351416 0x3e1e262853f0bd5 0x17d27c4c1190a11 0x3e2e262853f033a) (w 0x141c08c83e916bd 0x142a5afc1a71476 0x16a44fb4f8d87c6 0x2a642864f8f8b5e))) (q (q (w 0x190c33f8c649f23 0x9043464c658e0e 0x3e4e37086070c06 0x14a27becf7d0bdd) (w 0x17c27cac7090b8a 0x14ac27b4f97897e 0x3e6e52088949f33 0x31aa7cec32d0e7d)) (q (w 0x1d527cfc70d07ee 0x14227d0c7230b62 0xb0a7d1c11d0b66 0x12d40054fa58556) (w 0x1bdc27e4fa78982 0x177c22d85da9f53 0x1e2e0d3878a9f57 0x316a64cc1a71931)))) (q (q (q (w 0x69c6514c5b834e 0x31f60d38c7c9947 0x2f6a47bc1a711ed 0x69c4d04bdb834e) (w 0x30a60d38c289343 0x1dda001c1a70005 0x69c65a4777834e 0x1e060d38780996b)) (q (w 0x1dfa41bc1a7106d 0x69c3ec477f834e 0x1f6e0d387da8fb3 0x1df23eac1a70fa9) (w 0x69c3c4477d834e 0x26a60d389a88f13 0x336a693c1a71a4d 0x69c56c4cdb834e))) (q (q (w 0xc160d3830495b3 0xa326c3c1a71b0d 0x69c111428d834e 0x33de0d38cf68447) (w 0x393a68bc1a71a2d 0x69c46e4e4f834e 0x237624e8ad8834f 0x27ca7d6c0f91039)) (q (w 0x238a7d7c8ef0a62 0x3ebe7d7852f0a92 0x3ec64eb853d11c1 0x3ece07980fd1371) (w 0xd9c2d78c231749 0x3ede3ee884a9f6b 0x1040c84f7f9efe 0x198459c4041831e))))) (q (q (q (q (w 0x3eee3bf87d89f73 0xf9435788371105 0x220e5178b490906 0xa1e689828715b1) (w 0x254a7d8cfaf1f61 0x35a7dec9eb0382 0x1a5c12786d30932 0x358e6b188b09f7f)) (q (w 0x1a327dac3671f6a 0x17e45b8860508c6 0x5740be4fc18382 0x3f0e0038033005e) (w 0x3f1612882470da5 0x1dc3c9cc290f25 0x1f643d48d3080ef 0x2d623d4c77f106e))) (q (q (w 0x15cc6ea4d318dfe 0x1c0450d4fc78b3e 0x1e042224fc98dfe 0x3f360cc83969f97) (w 0x148a7e7c6e30c51 0x3f462708711025e 0x310a7e9c1c10589 0x1bd43a34f7b9ef6)) (q (w 0x312436f87ea9fab 0x31ee63d86029893 0x164a5d1c12d1745 0x14822c9c7d31092) (w 0x3c9a424cddb080e 0x8bc1a94ddb823a 0x46c41b4fd7844a 0x3f6e13086ae9fb3)))) (q (q (q (w 0x2944574858f1041 0x1dc641887709043 0x10d27eec3ad1f95 0x3f7e1e484ff004e) (w 0xc5a7f0c10f09f9 0x14227f1c6f10df2 0x28e27f2c5bb023a 0x1c3c52d4fe79f1e)) (q (w 0x3fa6328863c94b7 0xfb27f5c1c10419 0x31f21f6cbf31006 0x200e3ab8a390b6a) (w 0x3c027f6c7a70275 0x3fbe3818eb909b2 0x18127f8c1c10591 0x1c4437e46378c6e))) (q (q (w 0x3fce340868309b2 0x1da27fac1a30be9 0x1f6c6bd4ff78e0e 0xb941ee8c309af7) (w 0x287a7fcc70f0c86 0xd41ea4ffb85e6 0x186c79786189ffb 0x1a0433e822b1fff)) (q (w 0x1b9e26b86e6a003 0x27fc801c4cb0d9d 0x1a0433e867f126e 0x3f407983a4a00b) (w 0x287a079c195028a 0x3fec11582a7200a 0x1cc7a550058462 0x401432b8a1ea00f)))))) (q (q (q (q (q (w 0x1a0433f8a5aa00b 0x14d42a584048d03 0x3e6626c8f9894b7 0x1a02804c4d91cdd) (w 0x288a340d0050cb6 0x19f434183190652 0x40165f582e49447 0x5a2805c1210f01)) (q (w 0x3c4a806c031006a 0x3c4e33f86830e12 0x1f6a807c2f7143d 0x28ba808c31b064a) (w 0x404e5268a6f147e 0x2ad41c150158fee 0xaac1568bda956b 0x40662c08bd8a02f))) (q (q (w 0x36aa80dc7050e31 0x7046b04dab906e 0x40040398a0b203b 0xbe417688ed12f2) (w 0x1a0450a864b04f6 0x1cc3f8500192ba 0x132480089ce8fe3 0xa9c33e867f0d9e)) (q (w 0x8ae1188ffb0456 0x8aa118c5a71c35 0x6fc160422ba01e 0x203e3c0880e939f) (w 0x2b6270dc37b05c9 0x8ac50f5001865a 0x403e35487d48457 0x31fa80fc3b116e1)))) (q (q (q (w 0x1e4c03a4c7f87c6 0x1e4e176897880eb 0x1fec3e4820d0382 0xe1c0398a0b04f6) (w 0xd747fd899304f6 0x408e17c88eca043 0x1bfc32f87692042 0x8ac322867f0d06)) (q (w 0x322c50f5021943e 0x287a810c22b2042 0x8ac810895d0cd6 0x409608e8a44a043) (w 0xed41d786a71c9d 0x141c3038f4309aa 0x1f144208a41161a 0x7041068e490f8e))) (q (q (w 0xbb4476897900e6 0x26cc339867f05f2 0x4084513864504f6 0x197c50585f912ba) (w 0x28541158c8b07c6 0x408451385bb0d02 0x3fcc15482c08ce7 0x290480f89e11446)) (q (w 0x70410687c715d2 0x19143408a1504f6 0x19cc4f8865f1416 0xbe447680731326) (w 0x8ac7fd8c8b12ba 0x8ae115866b0f26 0x512339c0730419 0x287a340c5251c2e))))) (q (q (q (q (w 0x16402a422b8456 0x29345868c7e80ab 0x26ce02c84068f27 0x27865bf86a11065) (w 0x8ac33e867f0da1 0x39261948fb498ff 0x1f027f9ca4d1f19 0x31f23e0c1e50efe)) (q (w 0x6dc1644ffb8aea 0x28bc3708f32a043 0x180c601841aa04f 0x2ac655883889807) (w 0x20044bc8a230709 0x177c1f1885f008a 0x371c2ce864516aa 0x195c50a865f06ba))) (q (q (w 0x8ac33e86d50936 0x289c3b482f31326 0x1cc33f86830e26 0x31fc335895d1916) (w 0x27c41f190248d07 0x1cc34189ff1e26 0x25746458dc70b3a 0x289c32b8a150cd6)) (q (w 0x1a0e8118c7f0e26 0x3ed2389c1c10581 0x8c402289791446 0x19fc36a849b0c8a) (w 0xbcc4c9822b0cfa 0x285432f88ed00e6 0x322c335895d0cae 0x832118c68318fe)))) (q (q (q (w 0x704341c389166e 0xa2417689791446 0x8c44ff84cb118e 0x282c03982f31326) (w 0x19ac32f86d512ba 0x8ac33e867f1916 0x8ae4768c7f0c8a 0x8aa118c053080d)) (q (w 0xec4665422b85f2 0x19fe1d884ec8cfb 0x1d52463c03303ad 0xaac16048ed98fa) (w 0x16ac353875492bb 0x264e1d88cce92f3 0x34ea0e4c6890391 0x141a4f8c3b10af2))) (q (q (w 0x27fe1f184d50b62 0x18aa505c77d10f1 0x1dfc6c34a1597b6 0x6f4141820c9447) (w 0x12b668884ac944f 0x128c21084610bc1 0xebc69e85e0966f 0x1ddc3f04c7f8946)) (q (w 0x322e145806900c2 0x35aa115c22b143d 0x1cc2104a1f86c2 0x34ee26385ec9a23) (w 0xb126b5c4d7106d 0x47c3c04dc794c6 0x15fc2f04f138232 0x40a63c487bca047))))))) (q (q (q (q (q (q (w 0x40ae1b283610fb1 0x18a2562c10b1589 0x16146e0502d8db6 0x98c13386289b83) (w 0x37ac2508ad884c7 0x40c624d8434a05f 0x2a965e983b11549 0x2f4e3c78aa70ee9)) (q (w 0x40ce02f811f0275 0x3c4c3c083eb0a15 0xedc69e84e8a06b 0x884157888c89d3) (w 0xfa469442218cf6 0x120c6ef42af96be 0x2fca694c5b70a0e 0xc41b8221055e))) (q (q (w 0x8865868a4d099e 0xabe3ee884b0b2d 0x3cd23eec6890e79 0x96c0f3484b8686) (w 0x38da69ec209041a 0x1241044f359e26 0x40de14187d48093 0x40e60e083270591)) (q (w 0x90e16482430d19 0x1a2a81dc87f0d19 0x714164503d9f3a 0xcb43ee503f864a) (w 0x402e80584448fbb 0x410632c84c50865 0x402e02383e92015 0x410e34786610db1)))) (q (q (q (w 0x41161d983df1f95 0x18fa684cd090fa9 0xbac478504783ea 0x412e32c8640a093) (w 0x1f52826c7bd1a79 0xc94164504f84fe 0x1c9467a50518372 0x414e391844499eb)) (q (w 0x90e0e082431129 0x194435985fb1e45 0x415e0cb8ad0a0ab 0x20c282cc70b05c9) (w 0x416e1158373123e 0x41762c5857917e5 0x413a82dd05b20b1 0x19843104285850a))) (q (q (w 0x1d4104504f8d1e 0x20dc3ea828504b6 0xc8c4ae407591b6 0xd7c1b187d492bb) (w 0x2f6c03a8206a0bf 0x1f0c0f3407591b6 0x1f0e1ef83e3088a 0x13ac276846118e9)) (q (w 0x418e786897ca0c3 0x3312121c87f0485 0x1a3c56b83192042 0xeb41f29044a043) (w 0x142c01f8048a08b 0xbc78a40498246 0x1c2c1b98cd09e2b 0x419e091850aa0cb))))) (q (q (q (q (w 0xb22834cbdb0c51 0x1e02835c1b90662 0x1acc7fb506d855a 0x18242ae8596a0df) (w 0x17ec3598fe88b2f 0xdcc3b546098e0e 0xf948334fe98e16 0x41c63788618a0cf)) (q (w 0x41ce2fd86510c31 0x41d64b9897514f6 0x8d21b7c22b06dd 0x8ac5b742358456) (w 0x31de1158c7696df 0x2b9a5d8c22b1761 0x8ac4184ae78456 0x32de1158cb69063))) (q (q (w 0x2a19fc22b067d 0x8ac148400b8456 0x4611580108523 0x2f2a00ac22b0029) (w 0x8ac0b04bcb8456 0x368e1158da282c3 0x8126e2c22b1b89 0x8ac6ba42058456)) (q (w 0x3cf61158f3c9aeb 0x3ce2707c22b1c1d 0x8ac7d34f398456 0x36861158da09f4f) (w 0x3dea3b8c22b0ee1 0x2c445422b8456 0x41de00a882a9ef7 0x2c00a801110a1)))) (q (q (q (w 0x23c3368c80a0f3 0x540088f7aa0f7 0x41f62ce90649ef7 0x41fe00580151039) (w 0x1d1a840c5f90c09 0x34840f2508388da 0x3486194874283cb 0xb02842c03f0a15)) (q (w 0x4483b50878dbe 0xc943ec50778016 0xcbc47c50898636 0x421e843873ea117) (w 0x1882846c6bb067d 0x153483d508f8d1e 0x177c02e9030a0f7 0x12443b35031827e))) (q (q (w 0x1732848c409091e 0x17366688c43092a 0x1592849c69714d1 0x8c83045658e3e) (w 0x41fe008907ea12b 0x245284bc36d0469 0x47446f50998b06 0xdc61b89096a137)) (q (w 0x1aba7eec3b31fb9 0x17e427446af84ce 0x17c2274ca41154e 0x1a3c83850978966) (w 0x4276708866320e3 0xe5a84fc4b10d89 0xcd464450a19b8a 0x2502644cc570b1e)))))) (q (q (q (q (q (w 0x429648e90a385da 0x3cf27b2cf650c7d 0x16a450050a786f2 0x42ae08e8cb0a153) (w 0x374a856c461055d 0x30be2678c2f0b06 0x1dfa6e9c23715b1 0xba44bd50af8032)) (q (w 0x1adc31e42e985ee 0x12d42608920a163 0x133c2d48e1ea167 0x30d661a8c56a16b) (w 0x1b5285bc4cb0be9 0x2a847a150b98d7a 0x3fb67f688449543 0x187430d80351eb9))) (q (q (w 0x26946418f8c9ebb 0x2592641c96b12ea 0x4f285dc8fb0692 0x66c73d4c15982a) (w 0x2d6413b8f3c9cf7 0x22bc3af50bd9caa 0x141c420884310e6 0x1d7e1f485b70d4e)) (q (w 0x188285fcff30f39 0x2482860c6910786 0x3802861c5c10b8e 0x160c61b50c58bf6) (w 0x22ac65e50c791f6 0x16dc1f48e50a193 0x432e8558a2a9ca3 0x12e449050cd899e)))) (q (q (q (w 0x4346375861ca19f 0x28ba869c2f511dd 0x16a46ed4aa19542 0x36be1d58daea1ab) (w 0x1a2a86bc4931241 0x41142764a0b9416 0x15e45538b4d0a0e 0x1ec409088ab115a)) (q (w 0x1ec66588cbd0b76 0x417a86cc4bf07a9 0x133c85550db906e 0x3e345488a16a1bb) (w 0x1e744c98a4d141a 0xca426781390f3e 0x2a4686682e9023a 0xfc05084a90199))) (q (q (w 0x20a481f88c90086 0x2dac0cd88370f2a 0x142c792905d0fa6 0x298c156859d0b72) (w 0x1e6c16482c30046 0x15e45748ccf149a 0x1e7c3ce87a30b16 0x30d44888139186e)) (q (w 0x26dc267850109ce 0x47450081350652 0x434c51482e91522 0xba44ca9019132a) (w 0x2aa42eb403f9452 0x12ec36c404389d6 0xfe177803e8953 0xfa548cbcd0709))))) (q (q (q (q (w 0x215477f403f85ee 0x216e1f1885a9e4b 0x3f2a866c58f119d 0x4ea7e5c3eb07d2) (w 0x47c3cf883d210a 0x13ac1dc8f34a10b 0x365279ac4cf09da 0x1b8c16350df8502)) (q (w 0xb1e2768aed15ee 0x1d3c870c6970469 0x43967ad8a16a1c7 0x42b2873c5bb1bb5) (w 0x13b46ed85b30b72 0x4e461b879f154e 0x1cd4267815f023a 0x42b686989b7007e))) (q (q (w 0x1674853d0a719a1 0x293453a8a6321d3 0x1e74393870b15d2 0x439c09c8a2b0f3e) (w 0xfc8568911023a 0xfe17490d31282 0xfa856d0b10469 0xb2201fd0d321aa)) (q (w 0x2ba45538ccf212a 0x16ec8328a2aa12b 0x129c20f50d38b3a 0x43b65b7874aa1d7) (w 0x43be0e083b115e1 0x2e22577caef09d5 0x225a878c7ef1612 0x12242f848978d0a)))) (q (q (q (w 0x154438c50f3891e 0x281a87ac7010cba 0x394a87bc6570cbe 0x70416350f985e6) (w 0x125466842c78762 0x2b0a87dc7270ed2 0x20d418c8867112e 0x26345a28c79058e)) (q (w 0x21cc72f42c7930a 0x20f44208a411816 0x25cc5d68b490bf2 0x102c267894712e2) (w 0xbb44b2489787c6 0x31e63718af6968b 0x3fb451d4e5fa1de 0x43be32e8f6c9fdb))) (q (q (w 0x397e0e083b11cbd 0xb226ebc54b1bad 0x16ec7f650fd8632 0xe6c7ee50ff823a) (w 0x440603990fe9fbb 0x20d43c788671129 0x435487c51039072 0x441e2ce8ddaa20b)) (q (w 0x1e3c52086851129 0x1424422883d0e9e 0x1a9449b5109899e 0x44363c782c8a217) (w 0x442451d8319108a 0x3dc444a51098382 0x375c4c24f718592 0xbdc4a484cf1cbe)))))))))) (q (q (q (q (q (q (w 0x375e17991051316 0x2612887c6651ed9 0x375c4c6910f2202 0xbdc4a491051316) (w 0x18126ebc2f321f2 0x263c2fc8a3b1076 0xb1c3a390ef0d0a 0x252426785ff0382)) (q (w 0x1c9c882898b05ee 0xb1e1798dd71332 0x443c4c280731fd9 0x43e44a482c7131a) (w 0xbcc882898b05ee 0x2664393891f21d2 0x43e408e82f31bae 0xb1e38282f3168a))) (q (q (w 0x2bf26ebc2f31321 0x43c416450e98d6a 0x4446394874aa1e3 0x4ea889c6971061) (w 0xbdc4a451159802 0x44664c2864d222f 0x7e488dc2ed0129 0x152c88c898d222e)) (q (w 0x441432287191316 0x253a163c2f3058e 0x75a2a8c8d50aa2 0x1c141635105849a) (w 0x445e35a86d6858f 0x1cac4908d0b1b8a 0x3cbc74689410e52 0x1a3c30c861b0786)))) (q (q (q (w 0x23ba746c6550bf6 0x187288cc2c705e2 0x1b6288ec3cb03aa 0x37141e18da10962) (w 0x1bc430d86190e52 0x36863478c9d1dbe 0x328a360c6c11eb1 0x2252651c167013a)) (q (w 0x3d665748a411616 0x30da88fc2ef12bd 0xdbc3605121823a 0x772360ccb7068e) (w 0x70450651238066 0x449e8739118a24b 0x3682894ca8d1455 0x13148214da18cc2))) (q (q (w 0x28ac8839064a087 0x44661639119224e 0x418676082ad20c1 0x208a893c69520fd) (w 0x44ae00a800b0022 0x397a896cc010591 0x3b7c6e24e5f8c9a 0x43a61f990e89dbf)) (q (w 0xb1e88c82c71329 0x8d288bc4b1222d 0x234c35b8ce999d2 0x44be378874aa233) (w 0x446688c9131926e 0x1ca449083f31795 0x1c3c575874b1282 0x1acc34b8e0e87e7))))) (q (q (q (q (w 0x44644724bcb9586 0x388c87a870121de 0x115411a43f387e6 0x1cac49b86b70d6a) (w 0x1a5434b86f10e52 0x33c288cc74f0e96 0x383a678c6b30d6a 0x44ce48e897f0d66)) (q (w 0x446450289311795 0x439c894870121de 0x362487143f387e6 0x2f2e3a586f10e56) (w 0xfcc4e88701124e 0x195c32c89d087e7 0xb2288cc3f321c7 0x44d60e091299ee6))) (q (q (w 0x1ca43a35133a266 0x1b6436884bb19e2 0xc6489986970492 0x44de14a86d6a267) (w 0x412a899d0e72265 0x44e612582dd084e 0x44ee3598f5b1c1e 0x1b5c422827b1d41)) (q (w 0x2bf41ee84271692 0x233c5b786b703e6 0x234c89d88f3185e 0x43d45a391331516) (w 0xc6487182c7099e 0x1a5c12486d0884f 0x3a863598e0f185f 0x3ed416351339282)))) (q (q (q (w 0x2347a8513d8632 0xa2488b88c90186 0x3f5c1b38acb04f6 0xdf450090571152) (w 0x23bc4bd831921c6 0x44d48998a2b1f6a 0xb1c213897b0382 0x2842213c31921c6)) (q (w 0x2d1c473913b21ce 0x109c506893521ea 0x3a82213d0e32232 0x237a750c92721c6) (w 0x3a844ea82f921ce 0x438c21389d107e6 0x109e18c8fb487e7 0xb1273ec6b51cf9))) (q (q (w 0x167c2ec4ea19846 0x20b471b84450956 0x3d4c09c8a311e26 0x20f442a83b9076e) (w 0x17e47ac8af70f3e 0x284450d81c10c92 0x133c51289bf11e6 0x383a7a8c2f9151a)) (q (w 0x2b0c87ac6970d8e 0x445e334892713aa 0x44664ea854b1409 0x30aa899c54b13f5) (w 0x44fe41c913b8f4e 0x1c1438c8a8d2231 0x3d461f991171ea2 0x3d467a88a8d12fd)))))) (q (q (q (w 0x18dc5a486250ea9 0x218413d8a4d14de 0x12c435e86050dae 0x3cec32485f9046a) (w 0x70487388e911a6 0x239a312c5a7099e 0x1cac3128f3ba1aa 0x1a5c34a871b0e52)) (q (w 0x154c3a7874b0d0a 0x1c6428084e70ba6 0x90a312c70505f2 0xab43c78867206a) (w 0x13ac5778839106a 0x17e457b83b70772 0x90e32484cf0382 0x414415682ab1f75))) (q (q (w 0x218412c878f111a 0x1cac302823510d6 0x1d2c34286970e36 0x2bdc84283b90e9e) (w 0x19242fc888d9eb2 0x24c44fe8aef8382 0x133c4fc89fb134e 0x2bbc4e54fbb858e)) (w 0x2734493899b1392 0x18945458fbb0a96 0x1c1416384cf0e32 0xc4b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,15680038727219794739205),(31,9150346227176918655041),(32,1288081174635429895),(33,3579091739247865643088),(34,8412530502476195242009),(36,846840451219166216171825692679),(42,9076770979996205637767),(58,27038962371691806019827908198121344988148683292676),(59,178283314408939000453610389508),(73,900812294652559497),(74,1139547610291798184),(112,1531274456545288211),(114,102265387180181),(121,4381493223491685054086858595696774),(123,1031441426146336915),(153,117657945956485),(176,9408947485158948569250),(178,2693517401725944012825),(180,8043501078399339872396),(184,62870636581021727692275848),(194,37782732284096247601995805),(195,1026940575633997924),(211,6247244621162532862840330510188548),(212,563003285440004149),(213,1040449724912705683),(214,9372008966515296960686),(228,1393944955634461165888940487110925186152833028),(235,810742502202318980),(236,1026919682631073957),(237,1026915284316102788),(238,1026919682362613892),(242,886453928013460644046087454743),(243,1324114368627269638),(251,1035923583082487942),(255,9150584978438899777668),(258,1148544911525945506),(264,1121523314164293729),(267,1139536064345972893),(268,900803498021822473),(272,309052791132707841708386536293634101717952687639674884),(273,307041168527758110209454997532),(277,77078356160925530878091426),(280,1035941177416278159),(282,102266259734690),(289,465526883071116765086488139905742011703321),(293,130857454665901),(305,13208337187768711503919),(308,126941269622481847775969294),(322,14610298719827592028177),(323,144294679032498808326202026140991415001134),(326,32038895664264827462058000),(328,869296994543485073),(333,1720444883154198590),(343,2515281263158786803703400460992540),(351,27807507699143586621923340),(355,139094060081216),(364,8560320698775009263749),(369,127550798798929),(372,1384500),(385,436900846270357512),(386,32038858743756181790359570),(393,1108009767241474203),(394,1932097572630503441),(411,1585336894333083677),(415,1139514621721690274),(422,16980025517),(426,1135012671898681519),(427,1135012671898681500),(428,1135011022027219100),(429,1121531562716471449),(439,1148524020670759074),(440,106115691282594),(460,80273342496835),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(477,11953868503918762827780),(478,11953940561512800755716),(479,11953940565911115702276),(482,7969916788280344584325),(490,954875284611965060),(491,1026932878649892996),(492,1026937276696404100),(493,1026937276964839556),(502,2150187984958800258232302042628102),(503,12027736550504854511622),(505,626467483757011157312739016745),(511,8191327264457945718919),(514,963883583378350214),(515,1035941177416278150),(516,1035945575865442438),(519,954875284611965093),(531,851250155071479861),(546,15053020595190753755202),(548,923326993851793540),(550,932334193106534532),(552,9408974512256620175567),(553,986377388634980484),(554,119860593524899),(576,106397573658627413702680644),(579,74357719596934553157623974),(594,12986944728738600427537),(596,1062977069167222960),(598,262472305868950137102397882384),(626,981902380739747986),(628,126034354081518715711144013),(637,8449581680390569533588),(648,1261048030589820950),(649,616568497283720817802066059390),(656,999917878962077846),(659,1013428127551529110),(680,9187455922190305001496),(689,1783486482179801134),(690,126035128804232467466305562),(713,2150173130585465956269840052797468),(715,59157704398011392666285937046048768028),(742,77078356160942575187574974),(746,972895731106521223),(766,15436906723),(772,140203236565158),(779,1139536614101786781),(786,2821383227403854478642760194527079936666542121),(792,972894631594729619),(793,1076488417469587590),(794,1044961022799618212),(795,267426484283635801780595769380),(800,1148545463832068262),(824,9150634525732254580777),(825,89464347903039054343864345),(830,3726656680789190844424),(831,1531279404348096585),(832,334876068736615116461166612390952561721492),(833,31434469656952309457125384),(837,1639370194458083372),(838,1639378441399271468),(848,2941225),(849,1135037413527748780),(855,1648378493358686271),(856,1648386740299874350),(864,9408979015304142626978),(866,1144045712428351662),(883,15385134050510213890067),(887,1071984270166614182),(905,11363649245956354228265),(921,1144052860663316666),(941,99135754586070623149162501),(943,38387232159450403762200638),(950,140203706269886),(951,9298185943824139460677),(952,77078245480485829779751074),(953,89464237222577360865640456),(954,102770058298488782395449373),(955,1769950938648330244),(956,75264709114047156589224070),(957,62870636653085369849487502),(958,1751958533056086060),(959,1823994134176776196),(960,1842008532686258180),(961,7748447747163028619411),(962,1878069770264739893),(963,8744621485983115149468),(964,1769972931565568044),(965,7748194942241065255946334895611948),(966,1927609366165815349),(967,3547445),(968,1711436584052031539),(969,124825428261900238379884582),(972,3318029),(973,3481873),(976,3449113),(978,3514649),(979,3547417),(980,26125523834746536901935366280785028203013233229828),(982,3350811),(983,3416349),(984,21104029996755581542543994788197703740),(985,3514653),(986,3547421),(987,3383583),(988,3547423),(989,12654934865557425012774),(991,3252519),(992,59485062437019034444379781391863300100),(993,17614096576439003086086871210206224390),(996,3449129),(997,3481897),(999,3547433),(1000,208915598762076),(1001,14352044320389790793794),(1002,1783483730447679532),(1003,14499618272979467206722),(1004,1819512527466643500),(1005,1842030525603495980),(1006,14020088513049668362285),(1009,14942340130748496445506),(1010,3252549),(1012,228702781161532),(1013,562996686222671901),(1016,257513593465923043311625748505),(1017,887303695062114436),(1018,80273342496875),(1024,3547457),(1025,63473212974271282552515532387802103852),(1027,3318085),(1028,3318097),(1030,3318109),(1031,1472713363241877508),(1034,3449161),(1035,138555176222784),(1036,1261030437330010129),(1038,756685010740740136),(1039,1026900988382969956),(1040,15385147554160458506269),(1041,900800198816596040),(1042,954843394345042004),(1043,864771401797632064),(1045,1134987379439861884),(1048,140200551743650),(1049,13208364209916567396390),(1051,1787965337157812228),(1053,2924887),(1055,3579091736498750930966),(1057,3514711),(1059,1143994578694602878),(1060,4503229787095005882048728666259588),(1061,1139514621720789020),(1062,963850593599782998),(1064,1035908187637710950),(1067,31435650401713008532815880),(1069,3800466178931396591689),(1070,684627416702812184),(1073,139654687866932),(1074,3449189),(1075,3481957),(1078,1121524414547656776),(1080,3449191),(1081,3481959),(1088,1765480330611507246),(1089,3813600310836138461948333715317828014259191812),(1090,1008886589873487968),(1093,810728206269186100),(1094,12706006470301848429323092833492459009959157866126585467535385),(1095,657604719426961424),(1096,1139531116745236680),(1097,1044961022799618249),(1098,107605761626497342771732521),(1099,310374740667027571220771672108735759196212),(1101,180871340670984),(1102,126034354072493372836585513),(1107,3137877),(1108,1040455222470844551),(1114,8301994210401719582854),(1117,1134992872366907445),(1123,810742502202318997),(1128,1139538264174731440),(1133,548888),(1134,17614238560735380151456110419145769004),(1142,63473212966837899587181743815665336364),(1146,238718270457454600),(1147,6247244621162532862840330510475270),(1152,8449581680390435315848),(1163,8523364151435908554902),(1165,1013431976445812881),(1168,136354073264332),(1169,1031448023216103557),(1170,139101979811997),(1172,1121518367436087446),(1174,125908511531209),(1177,1477236208014221353),(1179,9187550532977523703905),(1182,887298197302730884),(1183,9408960992110882447510),(1190,136349710737540),(1198,1387177408666705956),(1204,1044962122311188646),(1212,14093884496543895789647),(1217,1071984270032773325),(1225,15385039467770274086965),(1230,7859069664260307075112),(1232,484579372508127609298420768501293839138852),(1234,8486403092793753395252),(1236,983027757818548728225922727940),(1238,14942340133497879494722),(1240,810733703222796349),(1241,1035941177416278183),(1242,123709958062287),(1244,136349240836228),(1246,140202833805519),(1248,250091696365813772688004620293),(1255,11363464594523139940357),(1264,272378244514577812723161440294),(1272,12544348975607361216585),(1279,12618144960200965808201),(1285,32947139744644019507281964),(1290,3991977687542609296293890848450006720660520964),(1295,1720444884026400827),(1297,2150098845719447346883892655210500),(1299,89464348029149190027550728),(1303,12618036868861838114889),(1304,12618036870511105556559),(1305,139105000063037),(1306,2892057),(1307,436900847075663880),(1308,1720444885033271358),(1309,1540282755446382614),(1310,14021056788617746849869),(1311,1720444882952806462),(1312,3416421),(1313,1265563178176659478),(1314,3468379737509561810952),(1315,436896997308571656),(1316,1540284404713701401),(1317,9408812373322977894601),(1318,3383639),(1319,2810185),(1320,3416445),(1321,2398355985748044693540),(1322,4612235516962065334364),(1323,4612235513113774637133),(1324,38386973864500975182151750),(1325,9187491977934352736390),(1326,2810137),(1327,1265563178176757782),(1328,28412966863747914364272657),(1329,1540282755446104086),(1330,138003206545556),(1331,1139540462594072724),(1332,17114833132),(1333,186923151450197),(1334,9408839395470833500310),(1335,3383679),(1336,9408852906269715611798),(1337,7969952822025367494789),(1338,1387144422915194909),(1339,1387154319325175837),(1340,1062948476562669620),(1341,1067452076055625780),(1342,16980566252),(1343,13208364209916567396422),(1344,977380080823631924),(1345,977386677893398592),(1346,119307279958088),(1347,119302649348120),(1348,119307280056392),(1349,119303454654488),(1350,17114833084),(1351,1013431976446255264),(1352,292768064666279944),(1353,209461327659056),(1354,274854729019115366590001463342),(1355,123709958062281),(1356,2892119),(1357,4686022494356415168604),(1358,210562987049040),(1359,3121461),(1360,272378244514577835265767391305),(1361,1148555360443621566),(1362,881516070503235680685217357860),(1363,3416405),(1364,2892117),(1365,1139538264443338948),(1366,8707894651363880632489),(1367,3514721),(1368,3579091739246523285552),(1369,176478126587984),(1370,1391648023146627120),(1371,9224493560170953719986),(1372,4612100396326377119773),(1373,27808430166961558508511244),(1374,115465033918161135642271766),(1375,2892085),(1376,972894631594926281),(1377,140204713017532),(1378,1031443076219117701),(1379,14056914437307206746182),(1380,176475643224100),(1381,2398355985748044677156),(1382,977380085454143540),(1383,972894631259349140),(1384,123708548317337),(1385,136905774579798),(1386,6198795141428650868776),(1387,16980418748),(1388,262470492037476332793191841836),(1389,1148549309102653602),(1390,7933005284632488460420),(1391,139104999710901),(1392,123709488275604),(1393,11400574283493642354724),(1394,1387164214124494853),(1395,105015844151461),(1396,3416373),(1397,16980222140),(1398,2793781),(1400,3136315825087020679204),(1401,119307279974472),(1402,2924885),(1403,31435797993682746101760036),(1404,436899747094724676),(1405,7969952819276588228755),(1406,1071984270166769830),(1407,1139536614974324900),(1408,3137857),(1409,210560839303216),(1410,169878909059120),(1411,128150748948012475185659933),(1412,3514709),(1413,16980082797),(1414,3383655),(1415,2941285),(1416,9261373529272213880982),(1417,1139541563179573456),(1418,1139534415481462938),(1419,186922681532467),(1420,1144045712428294318),(1421,1071984268623323333),(1422,1126021967331434643),(1423,15237582613719651172374),(1424,10478313637150787346444),(1425,1607853794636169276),(1426,1391681012522254396),(1427,4612235508163488948260),(1428,96722773477331946982350908),(1429,1071984268623085677),(1430,16710533144),(1431,136903425425432),(1432,4686035995257544884284),(1433,9076816018191838306482),(1434,2531625),(1435,106397573658627413568462856),(1436,8560320698775009566884),(1437,9076816018191502762162),(1438,8560262140434176311432),(1439,8560262144832491298952),(1440,1121531562716471497),(1441,169330361204789),(1442,136902083084340),(1443,136904768807128),(1444,12618144956902162448454),(1445,21103746043025664075431042373938323519),(1446,3449175),(1447,3137879),(1448,175930383802416),(1449,2793801),(1450,31435650401713008532832264),(1451,228702781145136),(1452,1148557009711120606),(1453,136899398729752),(1454,89464348038143194538647559),(1455,31240779577655527425639675988981227375052806209540),(1456,972895731307823239),(1457,1720444885033271361),(1458,1878069772278267964),(1459,4612235510914550038588),(1460,4612235510914415722556),(1461,2150183033198643116711202311913476),(1462,13134635782615975370788),(1463,1139514621251829917),(1464,107598235332395619655786537),(1465,4686022487209388245054),(1466,572024229395562561),(1467,2150158270771006118234128973406212),(1468,13134568226422340083780),(1469,23689633800),(1470,1126035161941164219),(1471,89464348029142593159110694),(1472,6198808610442332807177),(1473,3579091739247999860806),(1474,4686035998007800537158),(1475,1720497661725876289),(1476,1531277205324840989),(1477,89464237222577360865640473),(1478,107598124629397786098835497),(1479,99135643779503741924089881),(1480,1040453574143418569),(1481,193522570109020),(1482,9371909852130196578344),(1483,1711437685778513980),(1484,136904768676053),(1485,3579091739246523301948),(1486,3514697),(1487,1044961022799618244),(1488,4612235510912603635741),(1489,999917878962200729),(1490,292768064666509362),(1491,8781695134059420057773),(1492,1071984268623323309),(1493,4612235516959917588540),(1494,8412616116498780954676),(1495,292766964349345814),(1496,9298230997419579539660),(1497,22884327432),(1498,1148555905367113890),(1499,4612235516959917514800),(1500,186923151433779),(1501,153941761531912),(1502,1071984268556165296),(1503,1126035161941188755),(1504,3579060203604106616857),(1505,9298023808193998979227),(1506,27917492232),(1507,972895731307806868),(1508,29058342920),(1509,9335160514364218769570),(1510,21542150152),(1511,9408956488511255027847),(1512,136903425425472),(1513,130881604994736979389620253),(1514,574473397570256365456716431445),(1515,186925231865941),(1516,563000536660975669),(1517,2150190453584585897409895756611588),(1518,136903559659584),(1519,4685909894469455093830),(1520,1441187618913329169),(1521,4685909894468515209241),(1522,136902620020800),(1523,136900472471592),(1524,16711360564),(1525,18791718937),(1526,58035080926042198874169384),(1527,9408947493957323702462),(1528,99135754459968184181399577),(1529,14610298737421724516418),(1530,1261144248527691801),(1531,15385147560759206117436),(1532,31435650392705809278091332),(1533,1441220604597764125),(1534,18791604249),(1535,1139538264443338916),(1536,2531609),(1537,267426484283635819374929559620),(1538,12545173125541533229092),(1539,163279154626568),(1540,1878047778421514276),(1541,3481929),(1542,1148553160883462334),(1543,71333560125763489279221905),(1544,31435207625808195483107336),(1545,6936696433976766767237),(1546,2398355979149095649288),(1547,756683907134595081),(1548,154487894016080),(1549,436899746758729736),(1550,9335097462319832539309),(1551,186930197864530),(1552,1720444884831887425),(1553,1720444882952634419),(1554,154487558414404),(1555,12544222866021097775172),(1556,1751936540138848260),(1557,18791194649),(1558,1265559329550417942),(1559,1139541563179245741),(1560,1540314091997552710),(1561,238047824592932),(1562,4612068869477637496854),(1563,414377900465397782),(1564,15053034108739421585474),(1565,2629913),(1566,572025877857476637),(1567,1126004373065261210),(1568,414379000178352150),(1569,1148557009711120574),(1570,13134568226422339821604),(1571,2398346974700297912356),(1572,562997787881807901),(1573,130857454641328),(1574,89464347903039054343880729),(1575,12618144960200697258009),(1576,13208364209916567248966),(1577,124825649627337670324174870),(1578,1531292598621872157),(1579,1531292598487629853),(1580,68010047252095123510665352),(1581,262466865186185465618499870747),(1582,3137893),(1583,3137895),(1584,139650863194285),(1585,1121523316177813670),(1586,631419243840446821342454792354),(1587,12581147876616525348872),(1588,74357239914028594649227462),(1589,9076811514592278274246),(1590,118761685827731),(1591,136353871487108),(1592,1148555359034204353),(1593,423388948346871830),(1594,247610980104290664207699984388),(1595,869298643609600157),(1596,31435797935134300738838564),(1597,267426484283635815526437519368),(1598,314470321470415540720478142508),(1599,881519697280694527872081698889),(1600,8560302678878136598664),(1601,38219361806426911104218923137335738376),(1602,1071984270167023791),(1603,1013428677173125280),(1604,37783433354946641343717405),(1605,12130544221903226470881691335905116169),(1606,2924825),(1607,1279072877815496733),(1608,9887797135016103903245),(1609,1013428677844263072),(1610,123709555318944),(1611,1013430327178879136),(1612,47522051017481406482645613344060481540),(1613,9076811516241478590614),(1614,139105000005820),(1615,9408911461310067622054),(1616,140204511650014),(1617,5760466798533574741501831530389521),(1618,9408911461862038323366),(1619,9408852906269715513494),(1620,1040457422433992870),(1621,1144019871287713966),(1622,9076816013242291151026),(1623,13208332683068834390054),(1624,4686035992509906690070),(1625,1117024114731335884),(1626,262468981064678267941168398340),(1627,1139516821281816738),(1628,9076870068535266418886),(1629,1720444885033402430),(1630,1720444885033214017),(1631,9408947485158747242658),(1632,572025877991792688),(1633,1130533264211607716),(1634,1139540463466348708),(1635,1720444885033214014),(1636,125355601207437),(1637,414377899525873672),(1638,3579051193653321211912),(1639,1878047778421571637),(1640,1148557009710989502),(1641,193520556802139),(1642,1148555360442638431),(1643,572010485097603134),(1644,1531277205727518788),(1645,519972560299795235629690440237428496515116),(1646,1585336894333083733),(1647,1148557008100319422),(1648,193520556793941),(1649,18790686739),(1650,4685909895569302265918),(1651,9408956492909435797708),(1652,1139514071496097954),(1653,972894631594729629),(1654,981897982156210240),(1655,99135643833552435346219033),(1656,1076487319165960318),(1657,62871559003799854209179781),(1658,210015244501051),(1659,1788082988123496473),(1660,3137817),(1661,1724930338490368022),(1662,1585335794821406800),(1663,15385134053259932745778),(1664,118211795820692),(1665,1711436584052072507),(1666,292768064666279958),(1667,1720444884831576111),(1668,32040297616812779986280454),(1669,136354073288905),(1670,37480722203628425615786028),(1671,37480722203628425615786033),(1672,99135754491495030840434713),(1673,262470492148165809933201719312),(1674,62870636594536924620898437),(1675,37480722140567033904218156),(1676,9076798001594171465878),(1677,75264118746180302954217619),(1678,1603340298196131876),(1679,114859759342597481028878381),(1680,14020088505352482988085),(1681,886461786031288140784655122479),(1682,153934379556869),(1683,841831266974935055394060419076),(1684,115465033918169381509677135),(1685,108211847831768195333365839),(1686,1148545463832150192),(1687,13134568226422474448964),(1688,1148557009912447198),(1689,980480551227314684194674253890),(1690,1513259508011958288),(1691,1139538263033618577),(1692,210015244607582),(1693,8302034751047320469649),(1694,732949363142068955020605325318),(1695,140203236507838),(1696,8781695141208057897161),(1697,118211795779732),(1698,139104060145851),(1699,175934544551998),(1700,99135754491495030974652441),(1701,14094897809210108289103),(1702,114861087508177387602190381),(1703,1441221708136063035),(1704,99135754568059523376398344),(1705,108312969494662),(1706,153936527171609),(1707,175930249584699),(1708,9076838520244573429910),(1709,1040449725718405270),(1710,175926222913583),(1711,20736843798),(1712,3837138962656105013256),(1713,210560839303228),(1714,14094897809208564785231),(1715,968391031027835037),(1716,1585320401322893335),(1717,14647106653327127003140),(1718,123314344747337198137344066),(1719,1148557009711014095),(1720,140204712566957),(1721,1950128466028929083),(1722,65894390187793823386845316),(1723,9076798001594171441302),(1724,269902968788186869195566759980),(1725,33551602663459632861003820),(1726,108202698242201285109817351),(1727,127557308907629),(1728,4686022485558174400572),(1729,194065480204296),(1730,38387896201692564689477661),(1731,14905446628855839596585),(1732,1108013067185963183),(1733,981902380337037398),(1734,1445725307562344510),(1735,572017632325673008),(1736,68725651284027),(1737,1589840494832894014),(1738,4685968442362645954608),(1739,193520556802127),(1740,23958069256),(1741,292768063391211537),(1742,4686035998008270356540),(1743,572025878663102524),(1744,9335083936125573103778),(1745,8412697195593711812805),(1746,9261373541367982907558),(1747,1148554809681100897),(1748,122408425186410819356295234),(1749,2576128492272046993798198600974340),(1750,4685909895568832315421),(1751,229261395533906),(1752,1337604827618181168),(1753,136903627808916),(1754,1860056473481756734),(1755,128455710593099385316646937),(1756,139101979713693),(1757,31433842382079911780335624),(1758,231448875548680),(1759,1585335794821480533),(1760,1585335794821341201),(1761,1585335794821480477),(1762,106115355779234),(1763,103374521194786396806873110),(1764,959366236432547868),(1765,1711505855499567196),(1766,8560262142083443769477),(1767,574473094970082798742581878982),(1768,7969952822025031950483),(1769,428359293447726618612752400430),(1770,436900847076155474),(1771,16710983744),(1772,999917878962102407),(1773,51682885672985),(1774,2941209),(1775,1720444885033402462),(1776,4685909891720206098454),(1777,7564011834922329342097),(1778,1148555360443285679),(1779,17114833101),(1780,140204444549336),(1781,175926222905361),(1782,107599010100150317097787465),(1783,9076798002144061571143),(1784,1067478469435760772),(1785,193520556695625),(1786,32946918275626545650696196),(1787,13208337187768711651407),(1788,1441187618913361937),(1789,1148538315999994054),(1790,9408947490108965724358),(1791,1531279404817883141),(1792,140204444541154),(1793,14020088513050138124341),(1794,122608969900183),(1795,1144052860663316671),(1796,1585320401457192977),(1797,8302034751047723458720),(1798,1035950524204638342),(1799,1148557009173708962),(1800,16980590821),(1801,16980418779),(1802,1932094823381745732),(1803,1035941177416278153),(1804,1044961021591658672),(1805,628947895979266971046371442838),(1806,1540298698834763798),(1807,3579091739247999860758),(1808,1724948484660625468),(1809,16980082861),(1810,131404995559591),(1811,63778253305456582278062212),(1812,4990042280206309504225034221305990),(1813,9150490364358582894632),(1814,37782510954696409709248534),(1815,187470759501860),(1816,120410819035284),(1817,1044961022799421613),(1818,6493974569610265034833),(1819,123314344747336099095494722),(1820,193520556761168),(1821,1062977070912282788),(1822,9335115478367810846884),(1823,1121526065091354820),(1824,9076770979996407218326),(1825,7859128219301800099880),(1826,1121523316177813639),(1827,130857722839121),(1828,572025878662881333),(1829,1531279404817883209),(1830,1121527164602982497),(1831,465523892125557326400555437718122614956036),(1832,314470019275912684101796749334),(1833,136902083084312),(1834,1148557009912316094),(1835,1031443076219551945),(1836,1031448024021876937),(1837,1035925232349929606),(1838,1062977070509400240),(1839,3726625153942532038697),(1840,3579091739248268337174),(1841,563003285842878486),(1842,14020966716625669070893),(1843,1148541614467653792),(1844,186923352809557),(1845,9224480049372071608498),(1846,270245118056013846),(1847,118761551708293),(1848,1121527714492768390),(1849,1531277205324726301),(1850,187470759501874),(1851,123709958054089),(1852,972894630990553221),(1853,123709957578897),(1854,9076843046387410657481),(1855,140202833731774),(1856,8523368657784919343254),(1857,70126147164355531113824388),(1858,139104060186781),(1859,77078097838972647616594086),(1860,139104999710877),(1861,5132024102819174754963721633185968),(1862,626472621802645722990141407400),(1863,13134550210372281212969),(1864,8302034751047723122833),(1865,31435797993673398306619428),(1866,391858252255797270),(1867,9076770979996205965462),(1868,139101979844796),(1869,140204444418249),(1870,4501446951832616607794),(1871,5152341173534926822957440892027030),(1872,115463779539555325151977508),(1873,15348159470078624301064),(1874,1121520016569286804),(1875,1013428676904353937),(1876,140202632405182),(1877,1441187619047546897),(1878,14130701413602044952646),(1879,16711999704),(1880,136904701681880),(1881,1013431975909269661),(1882,136905708314840),(1883,9076798002144061571207),(1884,1121518367436087431),(1885,136904768684247),(1886,136904768757975),(1887,574473397570472581674774593668),(1888,22817710147),(1889,123709555343455),(1890,123709554417745),(1891,76473745600617078876430484),(1892,1139541011276013700),(1893,118211795853513),(1894,972894631594533017),(1895,118211795460249),(1896,8560262141533687939208),(1897,16980271292),(1898,16980222013),(1899,1130525566757953671),(1900,1031441426146566297),(1901,1148541614534877392),(1902,118761551200403),(1903,9335083931727190958242),(1904,1071986467646464175),(1905,1044961020786090148),(1906,3136315825087490465842),(1907,1148541614736162970),(1908,16980476115),(1909,1139540462594072772),(1910,1139529467276435661),(1911,8781695141207319584934),(1912,9076798003793396162695),(1913,2695489),(1914,1540278906014343187),(1915,4685968444013859700798),(1916,1121514519010713753),(1917,62871706577752443885592712),(1918,7563957791726800871560),(1919,193520556802135),(1920,4990042282019735149658621567631494),(1921,1107983376009314367),(1922,9076798003793396162710),(1923,70126147096801536703266948),(1924,12618036865012607426579),(1925,968378385436033174),(1926,17114833125),(1927,1144037465621381325),(1928,1860056473481699393),(1929,15089828501747556081668),(1930,98967322140813),(1931,8080475631340185878675),(1932,1044961022799356068),(1933,1441220604597878837),(1934,586853704731496090487578239174),(1935,981901280825409620),(1936,591805464962424588981524570308),(1937,9408911461862038323398),(1938,228704928890967),(1939,423386199433093142),(1940,1126026915603955899),(1941,1121531562716569813),(1942,4686036004055785652309),(1943,887308094182588581),(1944,584377824689863841435209760933),(1945,108202919607636519910301769),(1946,56494340006370119272365526436832026647),(1947,4686036005155297280085),(1948,9335115446478148223133),(1949,8412399899737007513685),(1950,1139548157497426082),(1951,4612235510914549817373),(1952,3800466176181677662233),(1953,108202919607636520111628361),(1954,107598235323386772274618404),(1955,1148555359101272242),(1956,175930383802428),(1957,153937466564616),(1958,1860056471401291838),(1959,1040457422434017446),(1960,42041886251246757815569121995095867433),(1961,153934379556881),(1962,140204712763580),(1963,8560320691628049768612),(1964,126039851594060299824963625),(1965,140204712976574),(1966,70126147164364328548991125),(1967,14093884498193632993367),(1968,1531292599292977237),(1969,9076798001593970114583),(1970,609136625549358436973267959942),(1971,1031441426750709908),(1972,235851754471511),(1973,140204444393673),(1974,1121531562716569801),(1975,1148557008368713906),(1976,881506404593822013361802780708),(1977,20737351705),(1978,9408979023552828940388),(1979,136904768757973),(1980,138003005079700),(1981,981897982156111924),(1982,123709555335328),(1983,20605184100368234344513846969725632540),(1984,123709353959584),(1985,945892588104301574292467490895),(1986,193528073035870),(1987,123709958037705),(1988,12617996332616565071891),(1989,1013427027637182621),(1990,12618036865013211799574),(1991,139652338819167),(1992,1589822351347335190),(1993,901327947572963502295234478148),(1994,9408852905719624155286),(1995,123709957972128),(1996,123709488275652),(1997,126041880375620437686001705),(1998,14020088513049064382509),(1999,8523409192380991725769),(2000,1720444884026613847),(2001,1540281106178916377),(2002,169328817692725),(2003,1013429776952729733),(2004,124808865546388),(2005,193520556818509),(2006,64381498707634834069553192),(2007,119311306506264),(2008,1121515609998917656),(2009,1116979029519540358),(2010,572010483352567861),(2011,12876304794493026664514),(2012,1031448573777617060),(2014,8412679160296561352741),(2015,5132024096773881398442093855252616),(2016,7383678546517717019819654160678953),(2017,8043627195132965789829),(2018,1071984268623061157),(2019,436899197473169490),(2020,136905774579814),(2021,2150190460839210870385628521054212),(2022,7121298999746992775313),(2023,13208364209916566986790),(2024,122060287959187),(2025,1387164214124494889),(2026,16980476083),(2027,864795044384989340),(2028,14647012045846229434372),(2029,1648378493358686257),(2030,262470492295739760873408970758),(2031,7969952820925856006277),(2032,959382182505652357),(2033,1022421581635739802),(2034,1540300897388216345),(2035,115461787683026678271713342),(2036,140204511576257),(2037,89464348029142593159110664),(2038,3468379745755899019272),(2039,616563660990074482535658275016),(2040,1387164214594281513),(2041,15237474523479968129046),(2042,1013428677374386321),(2043,1148555359906750654),(2044,6937173413731375992848760355668055),(2045,21104030009139818081447655068085469228),(2046,954875284611965077),(2047,71335183677961894102401192),(2048,20771337592410081520240230993746149422),(2049,1071986469257355409),(2050,10331284671251233423385),(2051,1261055729318830105),(2052,118761685950597),(2053,2150190460839210870385628521095172),(2054,8043667713235424002181),(2055,119688342114800850189107244),(2056,15089914069593136472110),(2057,124826276812127629019258942),(2058,97020982960991158001016894),(2059,2150190453584401461496005454520324),(2060,563003285440045109),(2061,16712007896),(2062,31435797791000419153158152),(2063,881444743842984925567394422825),(2064,1387247788820561973),(2065,1585320400853270605),(2066,423386198426460168),(2067,886468435344661454830715985993),(2068,1328620168083259436),(2069,14905541226988472623148),(2070,13208422760010325221414),(2071,435579043897361968613270922097335309008913),(2072,7140101492196798544311467505336345),(2073,1261055727171215367),(2074,8296352310013454361379438493581316),(2075,119687567144357779625852969),(2076,11363649248705133223965),(2077,1837536825003573292),(2078,7708216907519667877398570030694465),(2079,1387164214929825837),(2080,8523409190730717511876),(2081,1139536614907257008),(2082,2150158273491421285300415744196626),(2083,9076843046387410583687),(2084,138550612819992),(2085,1148544912062988454),(2086,970634455147771775115824529414),(2087,1139536613296603300),(2088,1387144422915153961),(2089,123315119627687931564097602),(2090,140203236565190),(2091,123708548292761),(2092,1148522370530853014),(2093,9408641212894684561472),(2094,119688268305299409180672066),(2095,1783483730917580844),(2096,6896266878942124277324317242474500),(2097,1148543811141468212),(2098,140204712902849),(2099,1540278906820042759),(2100,3991983132392807325053001755931206494487461892),(2101,1387137825308483613),(2102,15089733919010300411908),(2103,140204511649982),(2104,1139548710005153988),(2105,129757876101316),(2106,7231934393003637768244),(2107,1135026966690889852),(2108,1035947774888738918),(2109,1013420430231675033),(2110,140204712665183),(2111,981897982156013608),(2112,13134568226422474448932),(2113,139104999841997),(2114,1873545279245066247),(2115,114859316620739711664037924),(2116,14905446628856040955950),(2117,6198808639032118452264),(2118,9408979019701920637090),(2119,1139538264443093156),(2120,77078245480481431196590214),(2121,17114833069),(2122,69288037731723697356598501551661793286),(2123,123709957988512),(2124,9371648620262064889941),(2125,900803494196871191),(2126,139103590449321),(2127,9372022476213258363054),(2128,7121298999747663904928),(2129,1482915),(2130,1335348),(2131,9408979025753060130978),(2132,136354475008087),(2133,4686035992509906690073),(2134,609136625549358421578226122914),(2135,1824030971037630470),(2136,9076843046387410395302),(2137,1117016417277452433),(2138,436899747228983318),(2139,123709554950289),(2140,1062963875161702575),(2141,9334903780586948034588),(2142,77078356178970719471517858),(2143,10367534088020646502422),(2144,1044961021390299300),(2145,1148554259522642124),(2146,140204444541157),(2147,445705565828753070852944371734),(2148,1873567272363810881),(2149,76775939693587300212023321),(2150,5756068766866458976280),(2151,9150598490336890831049),(2152,1112516666678870180),(2153,1139547058119368791),(2154,53332153114649),(2155,1117012568047149199),(2156,8301989711202689261700),(2157,262463238002884740209226858500),(2158,4686035992510108016665),(2159,38387453479834795660140561),(2160,1139541010336301218),(2161,15638257736),(2162,1148557009844944998),(2163,69824827531289),(2164,1044962121036144806),(2165,99135754568056224639754248),(2166,1139548156356477085),(2167,1121531562649460937),(2168,29319587441475446460678173),(2169,123708951290016),(2170,1148557009107099810),(2171,136904834859108),(2172,16710631448),(2173,1148557009710866622),(2174,169337474687012),(2175,572004987136319496),(2176,4685864854623950807065),(2177,12581165904211053289513),(2178,851279296895164548),(2179,122601385664537),(2180,5131707151780889301370978032754710),(2181,9187523510829667180641),(2182,238048294379556),(2183,1121531562515243209),(2184,16980336828),(2185,1148557009106755746),(2186,169876224393224),(2188,9372067505057135591496),(2189,139104932896936),(2190,8560320698774204096645),(2191,16644579368),(2192,414379000178819097),(2193,1026919682362613909),(2194,1117018055470555173),(2195,9335119974269313155112),(2196,391846156487131161),(2197,981897982156275784),(2198,154485410668580),(2199,16980402364),(2200,76473745641158272823558241),(2201,9187514495932153249888),(2202,3726634149045816598553),(2203,1071984268623077521),(2204,631421359682140711660104966317),(2205,29058850841),(2206,76471531531895642339844149),(2207,22884835353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e417c888d11bd 0x266c4e489cb0382 0x191433489cd124e 0x3d441f984cf0c4a) (w 0x133c6ea4625858e 0x18948738b2c911b 0x2e2448646259ea2 0x1aec3f78b6f1612)) (q (w 0x286c49c8e0f0592 0x1aec7074aef8632 0x3eee886886a9ea3 0x2bbc32485f90c0a) (w 0x70418c86850d2e 0x28c479a813895df 0x1fbc52687a51612 0x286c47982c90fce))) (q (q (w 0x1d1c3938a25137e 0xc6426781c115de 0x3d42577c2f91e76 0x420279acb6f06a2) (w 0x44cc4e54f3b8c92 0x42064338f3a9ea3 0xb243a387ed0d0a 0x3dd44fc51178382)) (q (w 0x44643938f51222e 0x27543939116a233 0x1c6433489c91396 0xc641f98aef2232) (w 0x2b2a577c7050c4a 0x442408a82e506ba 0x77c1a9815f0b2e 0x361c7e08207046e)))) (q (q (q (w 0x34743bf884f10fe 0xab41558243206a 0x29343e58867210a 0x2ba41cd83b91d3a) (w 0x1c6c39587e70fda 0x445c1648af70dea 0x133c0e086490bf2 0xb1c18c837d0e6a)) (q (w 0x27242a589f8840f 0x1c145458f51040e 0x272c10388de8487 0x1c6433482f91392) (w 0x1c14577913d0486 0x431a103c62507e6 0x24742678f35023a 0x21044398d2a8487))) (q (q (w 0x8845af8bf310a6 0x2bda110c4cf106e 0x15fc11081c30772 0x3f1c6ea811f0232) (w 0x17e432484cf1e4e 0x25c4121897f0b4e 0x1c1438c8b2d0a96 0x25ac334896712ee)) (q (w 0x90e5808c228443 0x8844ba4597870a 0xfcc312820712e6 0xc6c0908074840f) (w 0x3cea03aca1d064a 0xb243f688671616 0x12451d80750443 0x2bdc3e3883d0772))))) (q (q (q (q (w 0x70416384cf1eb2 0x244203ac5f90c92 0x2a3418c8f3521e2 0x28340e08941099e) (w 0x1e7a312c20712f6 0x1d2577cc2b1eb2 0x19245778a8b1d86 0x1d650089d1098a)) (q (w 0x167451d900b0a0d 0x13ac545857b0bd6 0x29343d28b091856 0xee41db87e70fde) (w 0x3cd44888af70592 0x280426280750632 0x28742678a2b0c4a 0x7044e88941136e))) (q (q (w 0x285c2fc864912f6 0x1d61038a0d07e6 0x1dfc5ed8d870c6d 0x4144162831b055a) (w 0x3cec435878f0592 0x2bdc1dc874f0d0a 0x70441e80490bf2 0x133c1638f590f8e)) (q (w 0x18964db8a1d0c92 0x232431bc2891595 0x23bc568819f06ce 0x70416389d121ce) (w 0x189489e8a010632 0x28341f98a1700ea 0x1b6203ac20712f6 0x186c2168207848e)))) (q (q (q (w 0xfce32f86191ffe 0x186a216c09500e9 0x2b5a103cfff040e 0xb1c7868a2b084e) (w 0x91c30d462592f6 0x2a2448d4a3b9ffe 0x92424a82a70602 0x1bc42fd8c9d0d8a)) (q (w 0x1b3c1378f0d1476 0x1a3c5009043098a 0x28aa544c9d10cc2 0x2d7e79a8aef9f6a) (w 0xb1c1be86251511 0x1d3203ac075085a 0x43542a8442d8e52 0x253c33487050e32))) (q (q (w 0x19a42a5901a8aa3 0x18942a889548c4b 0x1d603a895f129e 0x1c1438c82f90aa5) (w 0xab41558a148aa3 0x43d43a34a898dc6 0x24d45088dd58e4e 0x13927a8c4cf1cbe)) (q (w 0x4c0d986fd0ace 0x1c1436390f516b2 0x3d442a84f598e4e 0x139c280840b0ba6) (w 0x1d541b08c7c9ea3 0x31f47994fc18eb2 0x41447e086db0e4a 0x15cc3c78873115e)))))) (q (q (q (q (q (w 0x211442088430afe 0x43dc1f18a2f17be 0x19142678e5f1356 0x174c2a88f510b4e) (w 0xb1c27385010816 0x25fc7ac8a788db7 0x17f436d8975112e 0x139c2a886450cae)) (q (w 0x1d420587350a02 0x33c449b46db8ba6 0x1a141ee8c02912f 0x1b5c36886410936) (w 0xc2411a826d04e2 0x1acc7ad85f7185e 0x1072138c6571c02 0xbe44744bdf8432))) (q (q (w 0x397e2678e5e9807 0x1cac7a8cd890469 0x439c4734f598de2 0x27e47ba82f91422) (w 0x1b6c03a87051cbe 0x320c1388a8c8db7 0x2474205897f023a 0xbe487f88d684e3)) (q (w 0xbe446b807304e2 0x19342058bad099e 0x9c603a86db12e6 0x186430d8e99081d) (w 0x197c3478c9d0de2 0x9c604a82708db7 0x133c1d8913f09d9 0x255a641c2f911aa)))) (q (q (q (w 0x1d41388c83012a 0x186c1268ad684e3 0x19442fd8fff1907 0x2b5c5064f758d1e) (w 0x2d7c4884fc79cbe 0x28bc41e8aa71712 0xb1c4a084cf0b52 0x3f1c18c8a171402)) (q (w 0x257c72f8a0d1eea 0x2d7e03a827112f6 0x29ac73485b7055d 0x1fbc5268b090a0e) (w 0xeac1d690210fce 0xabe2e98735099e 0x18c3c7905111ed 0xabc2768c111072))) (q (q (w 0x285c1f182c7099e 0x1bc47ff86450ca2 0x3c3470882591456 0x28740af835116de) (w 0x28343478941136e 0x2d7c7e383191cbe 0x1d4138897b12be 0xabe3288e3a80c7)) (q (w 0x18ac608806b17b5 0x21bc37182ad0556 0x19146678ee507c6 0xabc30d83ab142e) (w 0xd4c11b824d198a 0x133c70886f10e56 0xb1c4db8a1d06fa 0xc6472f8a0d0d1e))))) (q (q (q (q (w 0x257c031897b1f8e 0x2bf2031c07504e2 0x1c04877407585ba 0x2d7e0368d6084e3) (w 0x40aa608c69b0e8d 0x1cc1814e3b8fc6 0x153c0cb85f49cbf 0x320e34e8c829dcb)) (q (w 0xf0c25e80a908e9 0x6e41604fc78d36 0x304e07e8c12a017 0x572121c2431749) (w 0x15b427250358ad6 0x3ca418b80ef81de 0xc43f9456d856e 0x3e7e2998f9e8fe7))) (q (q (w 0x40225d1c5311745 0x198486050098a56 0x431e32c90e8a183 0x36225b8c64916e1) (w 0x196473e4d898e1e 0x32d61cf8cb49cfb 0x3e8a68bc23f1a2d 0xe6c63a4fa389aa)) (q (w 0x1dc6385877098eb 0x407a7f7c52f1fdd 0x1cd483a501f8c9a 0x2ae62c78ab8a0eb) (w 0xfb25b5c39b16d5 0xe7482243ed873a 0x3f2e1ce8fcaa08b 0x2782745d0431d15)))) (q (q (q (w 0xa7c7df49e18c92 0x1f0e1f287c29f7f 0x85a3c5cd390f15 0x191c7a142178c2e) (w 0x208619a88208c2f 0x1f0a7a1c4b71f7d 0xbb403147c3873a 0x1cac8704fbf85ee)) (q (w 0x2dbc870c74b0e9e 0x12c435e86d6a1d3 0x43c6037813ea1df 0x18aa840d0810fd9) (w 0x439c51550f59f96 0xb1a87fcfbf11de 0x3efc0318a1d007e 0x1ba437a82e4807f))) (q (q (w 0x43fc175803e80c7 0x35566aa895e858f 0x43fe25c84af0015 0x4236546908d1c1d) (w 0xb1c6b8cd711282 0x3a8201fcfbf007e 0x6fc16242c795d2 0x1fe453782c69d43)) (q (w 0x90c1c242c78fee 0x442602784369f7f 0x1f1a60ac06d1829 0x17421b5117913a) (w 0x20e0418144a233 0x1d22899cd711455 0x1acc4188697185e 0xf52617c7271eb6))))))) (q (q (q (q (q (q (w 0x108e211913d88d6 0xaba89fc3670eb9 0xfb2798c5fb1e62 0xd743ae43ed88f2) (w 0x2bf437c86a505ca 0x14241ee81150c7e 0x1c3c5268a6f1692 0xcfc67451418b4e)) (q (w 0x25143598ca499d3 0x279a652c1b1036a 0x27628a1ca2b1682 0x30ca8a2ca011682) (w 0x344c2ef51478382 0x2abc6a58f531f56 0x1f9c3f78a6f0f4a 0x452e0e09149858a))) (q (q (w 0x28744bd895f141a 0x277c8a58950a29b 0x1c64540854513b6 0x453e1938fb4a297) (w 0x16748a8c3671f7d 0x2f2c7c3831922a7 0x455613889e312f6 0x209486387790c7d)) (q (w 0x3c0d881b51282 0x1de632c80130012 0x431e4778a870e31 0x455e615811d14bd) (w 0x450c2d3840b218e 0x19643878779185e 0x452c8a65159807e 0x1b9436e839f09aa)))) (q (q (q (w 0x102c86385a722b2 0x1c3c3bc8c2f2286 0x2322863c03f0cb2 0x45548a2514b80da) (w 0x1de46179143218e 0x1de601f86590e1e 0x225459b831b1a2d 0x2904605885f0592)) (q (w 0x1e8c3d3827d15d2 0x431e09f8d610f3e 0x450e03981c10c9a 0x27544b18a1112fe) (w 0xb248a087e6a28b 0x2f2c874831903e6 0xcdc1f6514d8e1e 0x42145a48fab0bbe))) (q (q (w 0x1fbc5748a4d155e 0x240c19382c90fce 0x27342d38623229a 0x1b7426a914887db) (w 0x27340e083ed0dca 0x25ac4cd894f1392 0x1e7480243ed8b4e 0x3efc37c914106ba)) (q (w 0x43a418c8d8903e6 0x40162d3870f1796 0x42164a3864d12e5 0x169c20a841914b1) (w 0x2d2420885de882b 0x1e743d38a4d10be 0x10562d38415027e 0xb941ee8a4d1861))))) (q (q (q (q (w 0x1be457e835d0fce 0x1adc0f98fbf0586 0x2f2c87483191b12 0x29dc5c04a598e1e) (w 0x2e063d3878f027e 0x28fc3aa8d4b1695 0x217c4588fab1a72 0x135452c8b811697)) (q (w 0x105437286dd073e 0x10562d38623210a 0x4504618c79d027d 0x43a44a381f300e6) (w 0x104c2ef5005a00a 0x1fbc5268aaf1692 0x3efc815903f0fce 0x255c47c877f064e))) (q (q (w 0x1cc034894b12b6 0x4e409f8119023e 0x8e43c551498b4e 0xb0c16483890dbe) (w 0x2d241ef8bcb0632 0x2ba45268a6f0ffe 0x45243cf879d0f4a 0x45262d3870f0c46)) (q (w 0x82c19b827d19b5 0x1f2c42f81df144e 0x1e8c3d38a6f2282 0x4fc24e84a30f3a) (w 0x259c47d80731cbe 0x45244a3897712e6 0x105620a85a7200a 0x129c36b82951171)))) (q (q (q (w 0x251c35b8e5f0936 0x29662d38a5921d2 0x2d2e1cf86dd1695 0x2e0409f8073128d) (w 0x135452c8b4b0f4e 0x188c1f684150dca 0x1cd461791450b4e 0x105679589c687db)) (q (w 0x225252cc9d11386 0x2ba452084cb1afe 0x9ec144879f117e 0x7040398d61027e) (w 0x25b44a889d90c9a 0xaac684489593b6 0x1f2c16287730092 0x9f41418ae9149a))) (q (q (w 0x35843cf879d0f46 0x1cc32681c1027e 0x1264aa89f913fa 0x2f2c0e08ae921f9) (w 0x35544af8a0d0f3e 0x1245c0c70f1e56 0x3cac4b840498c46 0xfc44a804912f6)) (q (w 0x70447a40498e1e 0x25c46aac07311eb 0x25ea6bfc95513f2 0x1b946bf8f2b1702) (w 0xfc52c88950092 0x431a024c3ed0e1e 0x3dc21f6c1c100e6 0x22560e08ae91482)))))) (q (q (q (q (q (w 0x22545c0c79f1855 0x195c4bd895f141a 0x1263bc80490c8a 0x3cac32683ed1261) (w 0x247449388250cae 0x3c4a08919126a 0x1cd402480130012 0x1263bc870f007e)) (q (w 0x77c2ef84130ee5 0x45043e58aaf1692 0x1f9c3f687ef149a 0x453446783270592) (w 0xfb62d381c111a6 0x1354162878f1695 0x70431183ed0dca 0x30bc47288f30b4e))) (q (q (w 0x234c47086571e56 0x235c46a88e711be 0x1c3c3bc804911de 0x297c09c4049807e) (w 0xb1e163838687db 0xab408c8d5f0589 0x422458290508ef3 0xb1c3bf83652056)) (q (w 0x19c02f85a70ef2 0x135c08c83ec858f 0x290e521813887db 0x40fc16481c7034d) (w 0x2c168158fbe94bf 0x79a5a5cae91f35 0x1a3c1f9403d807a 0x24820f3c5fb1d5e)))) (q (q (q (w 0x3dd402443f389b6 0x357e07c8edc8093 0x197401f8b4117a1 0x1e7a32ec0490e02) (w 0x3b7609f8d7f912a 0x26347b8c0730c9a 0x25927cdc2f3130a 0x3e6e7cd900585e6)) (q (w 0x2cdc155825b1a2d 0x302c42f82c50ee6 0x1e9c5748b4b0f96 0x4fc6b0879f0f46) (w 0x3e6a863c1c100e6 0x262a32ec0490cba 0x28d409c4f9b85e6 0x28d62d4811d0bbe))) (q (q (w 0x1245f380950cb9 0x1b5a32ec04916b6 0xc645e551418d6e 0x1c3c3cf8ae90592) (w 0x7044a090e31856 0x451432690c6a28b 0xf3465950c78e6a 0x186451d86d11122)) (q (w 0x3a34328868f0aae 0x431c5064a3b8bf6 0xfc4f185011476 0x174c4af88ef12f6) (w 0x2ba45268dc69967 0x13fa6e3c79f0f3a 0xf4c16c8e8d8066 0x1246598994a18f))))) (q (q (q (q (w 0xe4c8a04cb38cba 0x3e0432c8bcb196e 0x3d2a5e5c70f098a 0x451644a91418f3e) (w 0x28344e880730c9a 0x25ec4a08f751796 0x280401f89e312be 0x197447789951966)) (q (w 0x6fc69e40498092 0x2f2e29f8ea68cbb 0x32ce051810b02fd 0x19562fd86551671) (w 0x455a753c48b01b5 0x8d27bac2c30dca 0x2b04490426d84da 0x3dd28a4c6f30e52))) (q (q (w 0x3dd609c879f15d2 0x2a3438d8c211455 0x16747ba514d8e96 0x28ac1ae87270ed6) (w 0x453418c8f491a0a 0x1e743d28a6f0ffe 0x2654387811d1856 0x1e728aac2f712f6)) (q (w 0x16ec61591571e9a 0x45540244f4d86ce 0x34a8aac04905de 0xcac3ec40d382de) (w 0x11ac1eb416f863a 0x456e00f8606a2b3 0x3ba634a8ee91581 0x387661085bb1c39)))) (q (q (q (w 0x1248aa82f711dd 0x137474481108093 0x14fc72c84ff0de6 0x3e44455155878e) (w 0x457e07c89b8a2bb 0xc9416482390711 0x458618c874a8473 0x8328b1c3b51d25)) (q (w 0x541d151658512 0xf4c1e684550022 0x541d384fca2cf 0x1154008800b1b46) (w 0x6c40f990e89b47 0xe741cf8506a2d3 0x26a42418562a2d7 0x29122b1c50d157a))) (q (q (w 0x220a8b6c06107ca 0x13547d0829b06ca 0x220e2d3849d1c9e 0x45b23bbc7772099) (w 0x99c51f504d823e 0x158e2b18abd0a12 0xe7e1ce839f1691 0x158e5268a6f0ac5)) (q (w 0x361a55ec5411d5d 0x45b61c4838506c2 0x2baa8b7c801070d 0xf0427e51719e6a) (w 0xc401580d4a2e7 0x135428440d587ae 0x26a28bbc5b122eb 0x34ca091c8370246)))))))) (q (q (q (q (q (q (q (w 0x34ce7d585df066e 0x233a8bcc2ad0efd 0x45470e517ba29e 0x1d1c15b87869c3b) (w 0x1e1e03182e50e96 0x1004321849900b5 0xe9c1d184f68933 0x44005801508aa)) (q (w 0x17d47be8891097e 0x28328bec54315a2 0xbd4708895f0e26 0x2ba46108c230e36) (w 0xe143fb87f914de 0x24441b385bb064e 0x65c0d08a2b132a 0x1c4a8bfc04922fa))) (q (q (w 0x2802622c1c1188a 0x13da8bfc97b22fe 0x2cd4164518187ae 0x45fc2a48eae966b) (w 0xe447b517f8092 0xfc8bf89e2a307 0x2ad655a8712a30b 0x27648c2854f1d5d)) (q (w 0x4616024803f22fe 0x1a140e090810e25 0x461e7868a69141a 0x1b064a086c11519) (w 0x8aa8c4c4db09ed 0x2ba453b422b86e6 0x462e61591570f3e 0x46364a087271e79)))) (q (q (q (w 0x123c202518f86f2 0x6d465286430cb2 0x3dd2321c00f0362 0x464e4779191823a) (w 0x1a3c798c6511e61 0x30ac0e08dc6a32b 0x28ec08e8a0d1b8f 0x257c15e850111de)) (q (w 0x169c2e982ef05e2 0x1b842834a3b9456 0xd4c1858f6ea32f 0x136c78690930bfa) (w 0x28343728aa08617 0x310c3528f0d230e 0x1c2c79a8fd7231a 0x250415e895f0c96))) (q (q (w 0x285c2d4872722c2 0x461e6b8897a9543 0x4636464806f13a1 0x6d422a84db0df9) (w 0xc2c2e651998366 0x3f5c79e830b9eb6 0x46642e985011e6a 0x1d2c39386ff1bce)) (q (w 0x92436a45cd8e4e 0x20ec284519b8d2e 0x4740e084cd1e76 0x190c49a86fd10a2) (w 0x3c0da88d31232 0x3cd400981b30012 0x3c34534868505ee 0x1404184919b06a6))))) (q (q (q (q (w 0x43ec17c87270ea2 0x34c4245859d0dfe 0xc2a2e6c5cd0d72 0x310c35d874b21da) (w 0x122c8cd430b8e4e 0xe9c08884fc8c87 0x115400a800b0022 0x13da41dc69b22ce)) (q (w 0x34c63a38e6f1be2 0x1c4c876c6e51691 0x21ac430878f149a 0x467e3348b40a33b) (w 0x2752146c25b0519 0x1dca8d0c8f31e82 0x4fa350ccaf0d42 0x468e193912da25a))) (q (q (w 0x1ba437687151a61 0x226e44d841e8e2b 0x38fc35a8e1322cd 0x24e2709c68f1c9a) (w 0x44249cc1b51c02 0x6848be51a5802a 0x224425f907ea34f 0x46a67c085f51efa)) (q (w 0x12fc6d1800b2349 0x3e042fa8f7d1122 0x46968d383490722 0x1b528d5c6f309ed) (w 0x46b62599097092a 0x231e30f88c709f9 0xcec65b8dc52171 0x1c2c418830a8677)))) (q (q (q (w 0x24c628090931262 0x1c2c707864316b1 0x170465046438d72 0x42e60b98a669c1f) (w 0x42328d7d00713a1 0xd343858d6f2332 0x35a846cde70e4e 0xed43035199817e)) (q (w 0x46ce32691b18386 0x368a870ccb721c1 0x368e4488a670d2a 0x17aa8c0ce6f2301) (w 0x46de29f91b5895e 0xfca8dcc0e30221 0x24c21f9ce59236e 0x7048d1493185da))) (q (q (w 0x1a5437991809cb3 0x46948dbc74f0e96 0x1d2c6f891aaa34b 0x46ee167810f0e9e) (w 0x1bcc3c791610591 0x1a5479d918110d6 0x2dc28dec1c10d0a 0x13dc3f683ab10ce)) (q (w 0xc643798a5f237f 0x22da8e0c74f0e8e 0xc424b806f01ae 0x37c42f58c7b0056) (w 0x12cc34286cd0756 0x253c6d18a6709fe 0x13342ce9156a387 0x1a5436591810bd6)))))) (q (q (q (q (q (w 0x92436286d4a2af 0x46041a984471dda 0x5cc379872b1fae 0x470c8ab874f0e8e) (w 0x46a44a78dd507c6 0x455e2fc837d1232 0xc6437991bf0591 0x7048de874f0e8e)) (q (w 0x3abc38a871922ae 0x1cc8a251578a82 0x3abc8ab89cb12b2 0x125c06b51458a82) (w 0x1fcc2f581a50056 0x12cc7be86cd1be2 0xd346d18a6709fe 0x16742668a2e8057))) (q (q (w 0x126c1d585eb09ee 0x29346058d49083a 0x1cc09f879d0f46 0x43dc1f182f911ce) (w 0x27242a087150e32 0x1ba479546cd92ae 0x299e32f8e110fe7 0x368e2a08ec71d49)) (q (w 0x1d3c3a586132355 0x459c41d8eea8c27 0x3b1e22a83a69077 0x2b143798c110022) (w 0x459c41d84f71abe 0x1d2c30987f29077 0x1b947c646138a82 0x33a61a68ce88fe7)))) (q (q (q (w 0x42f2775c5bb2049 0x1d1c34a8f1f0b82 0x24ac39386ff1ade 0x44de35d9136a17b) (w 0x11128abc24b1061 0x361a8d4c4a3093a 0x161c2f051bf8fc6 0x9f41c351c38946)) (q (w 0x45960389164a38b 0x1a1479d51c7836e 0x3f861e48fe0a393 0x3ffa8e5c3652389) (w 0x2b5c37883470686 0x18a8e6c68f1c22 0x473e1ae811503be 0x474666282d309f9))) (q (q (w 0x42ea8e9c2950469 0x151c27b484b9096 0x46ac3a550bb878e 0x26a40908122a357) (w 0x26a67db85988247 0x177a7dbc0671e25 0x3e0e5378a4d1f06 0x11e44568b4d1691)) (q (w 0xa0c1c451d59a96 0x1abc3aa51d78656 0x201661488048d5f 0x1ac2129c2530469) (w 0x79428646b183c2 0x79651783e30dc2 0x189c31588890d61 0x140e26b85030f02))))) (q (q (q (q (w 0x2fca358c36b0eb9 0x1b7426a87bf12f2 0x2c345268a2f03ca 0x20c20f2ca6f1a72) (w 0x185c5094c29a126 0x99444051d98cee 0x476430b8caf0fae 0x106c00f83be8c2f)) (q (w 0x71c8ad47d7883e 0x2abc7c24881827e 0x11b423586189f0b 0x1bac10782e4a2b7) (w 0x43f43a6420f8df2 0xf8c5f850fd8de2 0x16ec36e8a2e97e3 0x47665378a4d1842))) (q (q (w 0x3c1a774c53f1dd1 0xeac66251db820a 0x10f40288432998b 0x477e1938384a3bb) (w 0x14323adc0690eb5 0x3e228f0c11f07d6 0x3c243e04f8989ae 0x66c69d47c187c6)) (q (w 0x317e62f8f329a77 0x33a21b6c36d187d 0x2eba117c233045e 0xbc44ca4baf84f6) (w 0x2a328f1c2f9187f 0x47961be8aa19542 0x404c8b091cf0a19 0x21848ce8a4d0f26)))) (q (q (q (w 0x404e2d483e30c92 0x225438d88ab1841 0x3cec34286490e8e 0x47945159013233b) (w 0x404e4af8a170382 0x25ea8e7d1d910c1 0x28044e88a0d2026 0x263a809d1e305f2)) (q (w 0x479650b91e385e6 0x23625f3cbe712bd 0x3e6c50051e79e82 0x47ae7a088eea3d3) (w 0x404c8f582f323cd 0x47968f291e917ce 0x2f968f28be513a1 0x25c44b58f41128d))) (q (q (w 0x2b0a8f2c97511ae 0x14042e6830b2226 0x2c343e0430b8dfe 0x1840348853149a) (w 0x1f061f18b550bbe 0xdf455085cd1519 0x24c450045cd97ca 0x17365f2837d0b9a)) (q (w 0x1f7e145877d0fbd 0xe240e2836106ca 0x1a1418c8605070a 0x449a498c7470e96) (w 0xa5436b86d90d7a 0x2a8648c8d37046a 0x4e481f8f132075 0x220427b83ab1a5e))))))) (q (q (q (q (q (q (w 0x1ca455087170bf2 0x218449886f30e56 0x22dc3fb879d0fce 0x126c25184a703ca) (w 0x258c2fc86470f82 0x255c4a588d5172a 0x1cd44af895912b6 0x473c8ce41e58a02)) (q (w 0x3d0447388f30382 0x281c8a188e88f83 0x79639a81e50f82 0xf8c3e0c0731dd5) (w 0x255450288e51103 0x2f942e681e513f6 0x192476e41e5a026 0x1dfc8448b048b9b))) (q (q (w 0xb1c3bc827d0506 0x266c4e685cd00ce 0x27542d388df0382 0xfac52242c7938e) (w 0xb1c2e6c11f00be 0xdf418589d50b4e 0x271c46f892713a2 0x404c4e4894f1396)) (q (w 0x404c8f28be503ca 0xb1e17c895e83cb 0x3a8a185d0f91329 0x70444a828900e2) (w 0xbe4498ca0d1192 0x67c163864b0616 0x4702185d1a722fa 0x32bc8de81e303c2)))) (q (q (q (w 0x192c87c889510de 0x235447388eb0a82 0x79446d830b11de 0x45148d289488617) (w 0x257c4ab85410c8e 0x192c76e86cc9543 0x1e7c8d746cd80e6 0x192c3668a0d112a)) (q (w 0xc2e18581e51542 0x46944c791451805 0x281c4ac85410c9a 0xc2e0f2830b142e) (w 0x261417c914511bd 0x253c2a08649234a 0xc2c4e889cb1392 0x3bac4bf430b83ca))) (q (q (w 0x3cac5968dd500e6 0x25ac4a389a50e2a 0x794185897b123a 0x79417588ee83cb) (w 0x1b360f282ed0617 0x293453791b11105 0x4fc3cf879d1482 0xb9c4ca8a450232)) (q (w 0x16a45158b550946 0x17e432480731ae2 0x26dc50e8a0d12be 0x1b340f283e31402) (w 0x285a366c1e505da 0x1b3636681e505da 0x2742441c36115b1 0x1b3636681e505da))))) (q (q (q (q (w 0x1cc6b88eeb1455 0xf8c4af81e50616 0x3caa185c9d1142e 0xbec8dd87150056) (w 0x85c185854105fa 0x28ea015c6cd03ca 0x3d6a0f2c97b0d82 0x225442a42fba31e)) (q (w 0x1bcc06a84fc85fb 0x3ed449091610182 0xa540ca86d50d2a 0x129c7bf88c90ab6) (w 0x3eac2ed849b093a 0x43a435b82fd0bbe 0x1cd48a789110202 0x250450e89b7007e))) (q (q (w 0x1934024897b0b4e 0xbec51589d1141a 0x257c01581e5132a 0xbac7a688ee8183) (w 0xb9c4ca8d711456 0x40a2060ca010182 0xe241b0803d064a 0x7041c3820d16fe)) (q (w 0xf640091cb0f9e 0x3563c5872319b5 0x361c81582ab14a5 0x472c06a41e58506) (w 0xebc1ef880114de 0x215c5aa885f10a6 0x3562d3864d0bbe 0x12217dc3671455)))) (q (q (q (w 0x1c0432b835b05da 0x2d5a060c02b0182 0x2af401542fd913a 0x24c44bd430b8182) (w 0x45f44ca819f05d6 0x257c506864d234e 0xc647a4913286b7 0x1e9453787ff229a)) (q (w 0x257c4ca91af0f3a 0x27441ad804911de 0xb9c060830b0056 0x304015835b0092) (w 0x245a060c30b13a2 0x2e9c11a435b825a 0x1cb43978d890c76 0x1acc1028ff70de2))) (q (q (w 0xca45d543af86e6 0x1b3617689768d83 0x2bda48bc6571bd1 0xec4498ce930dca) (w 0x282251dc1c10c9a 0x27344ef8a3b218a 0x256c48b85390a5e 0x2a86512867905ee)) (q (w 0x1b3255ec5351bd1 0x284c50e89ef1542 0x219c4508e028d9b 0x19ec33a81c11a3a) (w 0x2af433484069143 0x3adc16f876d0922 0x17143888a710a3e 0x2bd657a8d2e9543)))))) (q (q (q (q (q (w 0x2b0e34e83511585 0x4400580150fe9 0x395487d85c9160b 0x243c6088ac31062) (w 0x1e7c5748aa70eea 0x28ec0398a09027e 0x1c9c38886791276 0x3a6a3bad0191442)) (q (w 0x1dd44e68ac38a72 0xaa48a3886a8eeb 0x17f40e08f6f1a3a 0x25dc17b895b1412) (w 0x22845104b5785da 0x191432f8a0916ae 0x1dd44ef84d91732 0xbcc4ad89771322))) (q (q (w 0x188c50e82f705da 0x23ac36689ef144a 0x22861798a1c8eeb 0x337c393893b1e79) (w 0x14d450e4b578b8a 0x2d5a5d3c9fd172b 0xde62e28cdf06f2 0x2af25abc2ed1439)) (q (w 0x2c343138a1d0c8a 0x2d5c4bb8e031132 0x329c1ee83791442 0x19dc33d8675174e) (w 0x27f445089910cf2 0x22865288e0286f3 0x145c28d8aa11439 0x1bcc3b5451b8c46)))) (q (q (q (w 0x171428d82df0a3e 0x27f41bc8b950e22 0x1b3451289ef0eea 0x146e17c8a1c86f3) (w 0x2e542f5437986f2 0x32e2366c4b313de 0xca44bb47758d6a 0xd9c5d54aa185da)) (q (w 0x288433d86751542 0xde450e8aa19bae 0x2c168418b04974f 0x2f962918f050de6) (w 0x2c1637984df1609 0x10a44e680731135 0x454582851f07ba 0x256c24d864517ca))) (q (q (w 0x14d417b85eb0e32 0x1c443668ba7143a 0x1b364f7851b11d6 0x2254582c0951411) (w 0x25dc1b3875d1156 0xbb44c8864512b6 0x19dc179871905ee 0x1b025d3ca1d0e22)) (q (w 0x2e9c55046c186ce 0x2e9e6e683a29543 0x16745ca8aa11439 0x1b364f783790d9a) (w 0x31b45b08e6f0fe9 0x2882550c4d90a5e 0x16bc33a8f2d012a 0x2a844ef8a3b1412))))) (q (q (q (q (w 0x25dc33c82f712b6 0x2d0c2754aa1943a 0x256c51d8b04972b 0x277c4e6867905ee) (w 0xbdc04a4b0592ee 0x29447018dd6812b 0x2545108d391156 0x2f964bb867b0cea)) (q (w 0x191c69c8c5d1a5d 0xeac1d184031426 0x36cc73784f701f2 0x277c48784d90a5e) (w 0x19d452a8f2d0b12 0x34e233dc67b1276 0x19e433b86471d5a 0x2c142978eae9277))) (q (q (w 0x19ec510893b1426 0x27342d78be51412 0x28744e68aa107ba 0x29fc5878d1c8cf7) (w 0x24ee33b86490382 0x24ec50486650e31 0x14e438882f712b6 0x24ee1fb8a1307ba)) (q (w 0x13644ef8c1f2061 0x2a9c45887a7099a 0x29fe4578aaf1156 0x1e9c53f8beb0a49) (w 0x16bc3888d391162 0x287433d85391276 0x1b344fe8b5712ee 0x27bc1bc851b11d6)))) (q (q (q (w 0x12ec3628fc486f3 0x13da28dc225088e 0x27a366c4ff23b6 0x11ec8cb409f88d2) (w 0x39d462b44699bee 0x6fc1d98af09277 0xc340b5815894ff 0x32348784aa181d6)) (q (w 0x27ac1d886471a5e 0x271446088e313da 0x3abc70886cb1d76 0x2c1639487470d0a) (w 0x1b2c75d889113ad 0x1ca43a384c5160a 0x2c3e1198158960b 0x564290800d080d))) (q (q (w 0x2d5e3a5830d1542 0x2d5c386812d1e09 0x5ac3a54be5962a 0x2fae39485ef162a) (w 0x1b2c36482e10c79 0x3c14550912f0e9e 0x113c58a8b570e1a 0x17bc0ce85eb0e52)) (q (w 0x17ac2f784cb034a 0x132c5824aa197d6 0xfc2f58aa113e6 0x27ca550c5eb098a) (w 0x2a5c5f28b0585f2 0x113c01f8aa1032e 0x392550c5ef0e52 0x136c27c8571061a))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c38c45718e52 0x278c38287470bd6 0x17bc394874b0ae2 0xab484a45719542) (w 0x6d437e46cb8dca 0x4c5874aa18366 0x2d5e02c82e4961f 0x1ca40ac830d0e95)) (q (w 0xdc46ac8234861b 0x2fae1a38e2297cb 0x3b4294840717ca 0xc3400680eb02ae) (w 0x113c0ce8b0f01db 0x14cc26f8711162a 0x3b20abc5bf0ae2 0x2c5426f8711089e))) (q (q (w 0x3b62df85710a66 0x371434b8371072d 0x3b41a48e8502aa 0x39ec05840ed962a) (w 0x44c587834902fe 0x3b411380130012 0x2c543948adf0896 0x16fc2b8852b0a6e)) (q (w 0xfc4b740b182ae 0x17047f440ed92da 0x1ca41c8874a8227 0xc3617989f282af) (w 0x384401540b18162 0xfc17989e30a7e 0x1ca456f81350092 0x25ea1c8c1f90162)))) (q (q (q (w 0x17bc179859d2326 0xc640ab8adf0722 0x4d439480b10e96 0xe46179911e82af) (w 0x469c4f1415782ae 0xfc0ab82f311de 0x40144bd40b18162 0x2b7e7c0802a82af)) (q (w 0x2b7c587c2f313c5 0x384417782e70092 0xe3c8d6916695bf 0x2c41a38745118e) (w 0x1bcc17386f105de 0xd1e56f8b0f15ae 0xbcc29f8f7d2291 0xb9c0248b0f0056))) (q (q (w 0xae1778adf068e 0xf8c50b82e722fd 0x41944e8806f148a 0x68c46485e50a7e) (w 0x174c86988ef023a 0x123c7ef434785e6 0x111c1f99155095e 0x1bc1f18a4487e7)) (q (w 0x20ec50b83f313a2 0x23bc05882e70092 0x19246bf43f385e6 0x285c177895f1856) (w 0xfcc506804902ae 0xdf408e90d3068e 0xac0d188c911de 0xae58782e705e6))))) (q (q (q (q (w 0x13e20abc3f10a3d 0x136429590090222 0x3a647be8454868f 0x3e641a38349033a) (w 0x4c497892b0a56 0x35d463683a287e7 0x40248d28ecb0baa 0x2c426c852b1f32)) (q (w 0x832247c2f313e6 0x704039877304b6 0xbcc24789e28bcb 0x2c401582e707e6) (w 0x123e2e191b487e7 0x40240ff85c31075 0xbcc4f984d90a56 0xb9c1f98b0f0162))) (q (q (w 0x18bc2fe402b8056 0x18be1d88d2e87e7 0x3ffa3a2c4910da9 0xa4241dc61b049e) (w 0x3f4a148c38f1a8a 0xfc186438f95c6 0x14cc0ab430d8056 0xc6456b41578b86)) (q (w 0x22545068ae90586 0x13b41d59020918f 0x2ba44638adf8dca 0x25ec44a8a0d154e) (w 0x2f1401582f305ce 0x231e17988c900da 0xfbc53f8117101d 0x17e409d8479008e)))) (q (q (q (w 0x108420e86e30dc2 0xec451d879f1026 0x11e039803f112a 0xe2c03182750da9) (w 0x1d3c1488747196e 0x27440238a0d0d36 0x170c29985151242 0x26dc01585f10bea)) (q (w 0x25ec05890b30346 0xbcc4a088c705ce 0xbcc177895f061a 0x3a2c1c9874e808f) (w 0xfdc29985f51e3a 0x193450b89d11a16 0x47343228a0d0c92 0xe9a13ac64512be))) (q (q (w 0x55c6ec8fd11b9a 0x1c4429984af07e2 0x9d402342918b86 0xac27380b111de) (w 0xae18682f305de 0x1d3c276868516f1 0x382a023caa71482 0x4102058c5330b86)) (q (w 0x2c83c83a31aea 0x9d62998011002a 0xc366c5803f1e3d 0x147a015c2f10055) (w 0x44203438b8dee 0x12fc7bd43938912 0x11541d18f9887df 0x3e9c78f8011002a)))))) (q (q (q (q (q (w 0x170c74844af8982 0x231e2df8570901f 0x1d1c53fc6e91621 0x2c3e0398d8295c7) (w 0x148429285670b9d 0x1afc1fe8f229623 0x4c409783a28d7f 0xa0c1968682962b)) (q (w 0x1c242e28cd08d07 0x4fc01d8d2696f3 0x18ea5f2cdff0272 0x307e38085fb0ca6) (w 0x182682a80590c11 0x402a62bd16709ed 0x15d42224c5d8666 0xec00f8cb4991b))) (q (q (w 0x4e409f84f109d6 0xa061408d12994f 0x3c2657c10d15c1 0x32e627082b9025e) (w 0x147a668c7f91e91 0x337e29a87191ce2 0x377a68ec6530c39 0x16245cd4d27a216)) (q (w 0x36c41064d458b52 0x2d526acc28900e2 0x46c480b4d71894e 0x1f9c4308a270e26) (w 0x36c632385f90f8a 0x29346298cd50a19 0x375e17b895099ab 0x121437291630a05)))) (q (q (q (w 0x2c34629850d1f1a 0x1a840f18db1149a 0xbdc4a880730382 0x23844ef899f0652) (w 0x191c2fc875105f2 0x276c85e89e507c6 0x158430b448597a2 0x29345868ded1f1a)) (q (w 0x1e7c3ce847b1482 0x188c522813d1136 0x140e1f186470bf2 0x12142b0c2ed12d9) (w 0x121617c88e1023a 0x1c1455186f11c01 0x132c14f86d69547 0x356445f86570d66))) (q (q (w 0xdcc41889870652 0x704326892b06ba 0xaf402489e51546 0xbdc4a8856105f2) (w 0x12164ed848513ba 0x140420586570aa1 0x2f046eb455193ba 0x12144ec855107c6)) (q (w 0x2542242c2f911c2 0x12144f382f71102 0xf22a8c2f911c2 0x1e2c3f188b103ca) (w 0x70434180d5093a 0x277c4cf80730c9a 0xca45b3857514ae 0x279447085a70e3a))))) (q (q (q (q (w 0x277417c82bd0092 0x279c17b89510ac2 0x12144ed855117a2 0x35678887c4807b) (w 0x227c3c788651889 0x1b643428e03114a 0x9ec14488bf0996 0x1c740e080d5041a)) (q (w 0x1244f286570652 0xbcc4c382ed12da 0x2384039848513ce 0x193401e89d905f2) (w 0xf8c775403d93b6 0x2384039803d13ba 0x375c24289e705f2 0x293453b8f8c807b))) (q (q (w 0x4e43cf879d15d2 0x251c8428d1081ab 0x7964b68bad12d6 0x121651d86e10cfd) (w 0x15460d881b50c7d 0x15862e585c91ef5 0x14ec2198055174d 0x1e2e1fb870d0356)) (q (w 0x25023e2c65f1d05 0x234e4698a7785f2 0x2a825d3c68f055d 0x3c7b24c4589b2) (w 0x164a6d8c1b50362 0x1c9c6224dd788ce 0x106e1f0841a988b 0x1c246224dd99bee)))) (q (q (q (w 0x37fe3938c9c988b 0x2bfe0da81af15fd 0x382e0da81af1f71 0x14a26f7c59d1bdd) (w 0x1bcc35c8e23880e 0x39c6384876b0eda 0x175a73ac489080d 0x6bc31a45d78b5a)) (q (w 0x372416a4635836a 0x113c3994e83923a 0x8cc3818fef1542 0x171464d4e9189b2) (w 0x3a442df87329d47 0x1c0c26c8aa10466 0xca41978e829d23 0x6bc00781b30632))) (q (q (w 0x3ab687984049d07 0x147a301cb0b0c05 0x1714585c7030a6a 0x16246e484fc9dd7) (w 0x3c461588f469b93 0x13fa78ec54509ed 0x16fc75b4f1f8a86 0x3cf62658ff49e47)) (q (w 0x98e2fc82631a45 0x1d0a691c7051681 0x348a7a3c7f914a2 0x29448434d238cd2) (w 0x3d9624886d29e9b 0x2ba452887910e25 0x3d365748f4c8f23 0x34aa49dc3351275))))))) (q (q (q (q (q (q (w 0x1de27c0c5f90c92 0xbdc5154fa78382 0x3f7e603820c9f73 0x3fd625185850bc1) (w 0x6b2805c3fd0ee9 0x6b6112824704a2 0x3caa123c8631455 0x404e38288638cbe)) (q (w 0x40a615e803303ba 0x40c601b861503b9 0x1c148148f2b09fe 0x772814c541057a) (w 0x40ee27b8e6f078e 0x40c4332912309fd 0x3a3601b8e8c8ccb 0x40ec33283c71e0d))) (q (q (w 0x44b2332ce8d03ba 0x2d1c0d6503b8652 0x3a340ee81d70cbe 0x286a5a3ca2b057a) (w 0x75c1288e3f1e82 0xaf401984f503ba 0x14bc4fb9029140a 0x258c479854513aa)) (q (w 0x41968d08a1a9d1b 0x151429789f71c7e 0xf74722508384a2 0x33c40a98847148e) (w 0x28148d08a1b126e 0x245447989d500e6 0x275403989992346 0x18441e6817d11e6)))) (q (q (q (w 0x93412790832062 0x40a450282bd03ae 0x2454746852f13ee 0x1cc0db89992346) (w 0x258c479854513aa 0x1a4444b906482a7 0x13f47d484db0c32 0x54c502865f07a6)) (q (w 0x3a3429789f72052 0x5720a9c9630a8a 0xdc27e817d09b6 0x774114824d000e) (w 0x24540a98cc903b2 0xaf40db89992346 0x23cc2a289d500e6 0x54e1798e8d12c6))) (q (q (w 0x2d1a0aec65f173d 0x28ac17c8a2b02a6 0x169424e883e82a7 0x91c7dc815283b3) (w 0x1254290415393ce 0x301c3b942478922 0xff4634461180e6 0x17e474948978e1a)) (q (w 0x301e2fd8968968f 0x3742634c3350591 0x11ec2554cc989ba 0x176a255c5e10bb6) (w 0x2f0c0bf4cf19f1e 0x11641df4bc382f2 0x2d1e0e08b46877f 0x35c17282130121))))) (q (q (q (q (w 0x924630800d0186 0xd4c1a38fd7034a 0x3f542fa872b02e6 0x37c427c87470e9e) (w 0x11cc23584472012 0x46943888f992302 0x1b84301421389b2 0x290466784ed0632)) (q (w 0x16fc7824603954e 0x34762fd8d1c9ba3 0x2452746c3f72081 0x40478f4e938202) (w 0x18c626e86309e3f 0x322636f86e51911 0x2f4e42f8bd310a9 0x17c039846518e9))) (q (q (w 0x4fc0b384f101c2 0x1ecc58481391a4a 0x19a475d44658f4a 0x144c60f4c758a72) (w 0x1db2289c5fb1f92 0x1db27dcc63305be 0x3b5c53882df19be 0x171429a87050de6)) (q (w 0x337e25f85ea94e3 0xb7c1238dd11ef6 0x1c14538876b0ece 0x4712123c5c50a6a) (w 0x399467b87d520be 0x20043d38a511aae 0x16746df885f10aa 0x29c62c0897712ce)))) (q (q (q (w 0x1f8c56c8d871ab9 0x178467084a3093a 0x1ffc42f8d031cca 0x1e7c3d287a714a2) (w 0x40f439d4d5d8b02 0x12745f989f10e3e 0x2a9c43d85810946 0x417c1c3487b94a2)) (q (w 0x217c4008e6513e3 0x340c6c3887b0bc2 0x46a243dc58114a2 0x21ec42a85e119c2) (w 0x144408d877f0f02 0x357467b8ce31a4a 0x47485a487b8b02 0x36a43ec4d5d92de))) (q (q (w 0x1a642544fc9a396 0x36762d38d9c9fab 0x35d66ba83f10015 0x13fa587cb0f0bbd) (w 0x12d47bd5029879a 0xd9c59850318982 0x3aaa820c32f207b 0x67c85b50659002)) (q (w 0x421e1448cc0a107 0x2e62337c66f1681 0xfcc29250958cbe 0x1bfc16b82df0dfa) (w 0x14bc4be8b990e4e 0x34c216bd09509b2 0x43ec2e48f7b1d96 0x136484a82d71caa)))))) (q (q (q (q (q (w 0x25f439386ff0a5e 0x1d443638a7885af 0x25f437f8de91886 0x151417b830a87e7) (w 0xb5c4b7897d07e6 0x25f448e8c2885af 0xb5e83182d70617 0x8d21f9c0731999)) (q (w 0xbdc4a346c784ee 0x332c85ac07314f3 0x160c83189730762 0x3b41858b7912e2) (w 0x235c16b896d12fa 0x15847aa8b6f11f6 0x31d44b5891d1caa 0x25f416b80ed0616))) (q (q (w 0xc2c62186bb17d2 0x3b216bc97d0dfe 0x25ac4be84e718ea 0x25b4691896a8617) (w 0x446c060430b8616 0x25f428080ed1cab 0x3d5617b830b0816 0x392a831c66b1d75)) (q (w 0x29ec5d6864715ea 0x102c4be86850d1e 0x2bd67eb86c494f7 0x39cc72583ab20e9) (w 0x1cc4be8bb30b06 0x41d617b89470616 0xbdc4a380731765 0x123457a4bb38616)))) (q (q (q (w 0x9ec36886d905e6 0x197c31081b71ac2 0x39cc1d58bad0db6 0x188c3258a7b1766) (w 0x102c16b897d20ea 0xbdc4a3830b00e6 0x123647d858309ce 0x13e453dc0050221)) (q (w 0x149474b8d1b080e 0x2bd626c852f0e06 0x25bc26c852f1cdd 0x46e427c4bb39eaa) (w 0x3abc57a8bb320eb 0x12344b6852f09b2 0x25bc185840b026a 0x43a2246cb2d1eaa))) (q (q (w 0x2bf257ac91d0d6e 0x1d225d9c65722d2 0x1a141ae88011a8e 0x2e3c63d8f0b1036) (w 0x2ecc1ee85170422 0x102c4b99085175a 0x251c039852f12da 0x3abc29e88d705ee)) (q (w 0x24dc2fb86f90de2 0x25bc246865715ea 0x39344be830b1eaa 0x8464be848d15ea) (w 0x212c32b8af52261 0x25f4108848d02be 0x25604a897c8423 0x18bc7c08c7f1a19))))) (q (q (q (q (w 0x2c3442c8a2719b2 0x302c3e78aa71482 0x192c40d88131022 0x3e4c33f448d8bf2) (w 0x4fc3cf8aa71482 0x336228bc7e310fa 0x128c28b8cdd1552 0x79624681e5093a)) (q (w 0x235c5d68073200a 0x259c297853d12da 0x3d544b7840b12ee 0x25d432582d712fe) (w 0xc2c17b89470422 0x792246c09512e6 0x25dc4b384e7175a 0x1cc4b9864b0816))) (q (q (w 0x36dc3d141e5928e 0xeac58a813f14fe 0x136427b8e6f1a62 0x247403981e512da) (w 0x251c20582d712fe 0x8444ba830b05ee 0x25bc246809512e6 0x4014596897d1eaa)) (q (w 0x324c64a8f7a812b 0x12cc1f741e5918e 0xd4c362919a8423 0x2eec53f43539fae) (w 0x143fd84070f42 0x11d414483d90702 0xd4c0cd81751172 0x1d1c3a7872b0632)))) (q (q (q (w 0x17ac2e18f7b0d2a 0x844179896506ce 0x3b429a88c703ca 0x102c16b897f09ce) (w 0x1cc2ff862312fa 0x25c45f488d70616 0x4bc44541e5812a 0x25bc10990090262)) (q (w 0x7944b680c10a82 0xc2c20582d703f2 0x25f404a897117d2 0x14d483141e58bfe) (w 0x7944a3809512e2 0xb5e3358f2a8427 0x251c10980ed0e2a 0xc2c20585ff03ca))) (q (q (w 0x79604a897112fa 0x25c44be8a6701d9 0x3b60f28973012a 0x84e38185351d69) (w 0x25c40f2897301da 0x70c6b040ed812a 0x7960cd85f48387 0x1244b785351d5d)) (q (w 0x25c45f480ed12ea 0x40c204ac97d012a 0x66c2f785f50b7e 0x17ac73a8b0a81db) (w 0xc2e38184df1e46 0x167418582110bd5 0xe1c3fb8a6f1472 0x3abc205809506ce)))))))) (q (q (q (q (q (q (w 0xc2c1448a788617 0x91c4bf80ed1172 0x46e468d430b92ca 0x36cc7378eaf0222) (w 0x2542c7896d09b2 0x26c481e88fb17d2 0x2594123897f0616 0x3522185c40b012a)) (q (w 0xbcc18543538936 0x3b5c3198eea87df 0x954363448d8de6 0x145e18486d90dae) (w 0x1b12319c3e70839 0x2d82363c6cf0526 0x160444647158806 0x1bfc60689368e93))) (q (q (w 0x216663b83969097 0x25ea43ec0ef0625 0x1b1c36c488b85e6 0x16046ae88d68d8f) (w 0x22365408acd0a72 0x307c31e80591d59 0x1c0488786530bf6 0x1bf42b787329553)) (q (w 0x12ec70c47338626 0xa4c65b8ede959b 0xaee15d80f095eb 0x39c29185690df9) (w 0x1c3480540e781c6 0x2eb634890728ad3 0x7d46544bb3a2ce 0x3bc42034bbb8806)))) (q (q (q (w 0x18441b4c0d9bf6 0x18242024c1f80d2 0xf847ee4609a0aa 0x1bfc75a4c7b87ce) (w 0x14bc26c851e98ff 0x1a4c839451f8e06 0x32de5188ad89953 0x44fa66cc5611941)) (q (w 0x35d42904d318b5e 0x35760438e269a8f 0x2d626dbc4471e1d 0xa947e64b598e12) (w 0x1ae42e58b589c4f 0x1cd404a897a96b3 0x309e1d68c269dbf 0x1d622b4c6510ad1))) (q (q (w 0x1c240b046af8d5e 0x3a062018e809de3 0xf1c26e80f909f9 0x28bc6b58bf29e1f) (w 0x17526b5c5a70d4e 0x3d564b5852d09b2 0x148c1ee859d16a9 0x168c56c4f938a4a)) (q (w 0x40166f887469f9b 0x25aa805c2f912f5 0x222c381830b233e 0xd9c2d78db48617) (w 0x25ac4a385110f3a 0x24a408a919f0cd6 0x25c45cc80950e06 0x259480588d70616))))) (q (q (q (q (w 0x15d47e04db59116 0x1f2c42f8a270bb6 0x1e743d187a714de 0x1cc09f871d14ae) (w 0x25ac4ba894712e6 0x467c757866b0cbe 0x1914381809512ce 0x235c18589711732)) (q (w 0x167444589652016 0x36dc1eb430b9b6a 0x40c6085915c9b6b 0x3ae449480e30749) (w 0x42d409f50638a3e 0x29ee0068a7aa16b 0x25ea185c30b12f5 0x350a185c30b0a5e))) (q (q (w 0x1cb458e50bd87a6 0xf0481884fea18b 0x3d564b58f550a5a 0x3b7c47d858912f9) (w 0x17144b885611eaa 0x72276fc30b12fe 0x181c5c7875b0902 0x2904605885f1a5e)) (q (w 0x191c3cf87a30f4e 0xf744ba90b50bf2 0x2c545b089731d02 0x13dc81883ab079a) (w 0x259c2978e6f1b66 0x158422b891d12ee 0x3b7c26c900b11ae 0x25c42c488fb0aea)))) (q (q (q (w 0x726185897f0b8a 0xe1c1c483632001 0x7244bd46079aae 0x7246f3897c8393) (w 0x726185897f0ac2 0x36ca2b0c727214d 0x13642978e6f20c6 0x17b60cd85ec91f7)) (q (w 0x24740e488fb12f5 0x2e3e6f98bf28393 0x25fa56dcadb0ee1 0x3ee4297830b1bd2) (w 0x25ec28f8eb91252 0x2e2228fc30b12fe 0x2a9c42f878f1686 0x2c546ad4b4390aa))) (q (q (w 0x11cc1ea43c98792 0x119c3f140318062 0x1cf439f85b72056 0x22947d08ddf0eae) (w 0x1c743f3878f14de 0x11a623c84689713 0x2092740c5a71f05 0x9b276fc129024a)) (q (w 0x385a136c3090492 0xc2674b85250856 0x11d2215c6230c2d 0x436a30bc3cf014a) (w 0x3f6270bc1170236 0xd7c3be4f55822e 0x66c5e54f8386c6 0x166c22085949797)))))) (q (q (q (q (q (w 0x1c3c1fd90468883 0x16562718b3a87f7 0xb922cdc2e10f05 0x1c3c0f98c8504ee) (w 0x5444984048f07 0x17ec4b484911127 0x2cee27184e1001a 0xf547d0ce7d0029)) (q (w 0xb3430e861b08e2 0x1c2fd870f0ada 0x138c27084dd0de6 0xb7459d863c89c7) (w 0x138e2fd870f09c6 0xb94248812f1125 0x1cc400689690c7a 0xac427186fd0622))) (q (q (w 0x3e82248c70f0bf6 0x3d7430e861b08e2 0x12442cd80fb05a2 0x138c37e83130e62) (w 0x124615885fb0e1e 0x17ec0f98e330469 0x3c62271c4910026 0x38c3c1823505a2)) (q (w 0x17ec24880130562 0x186c12a82d48b37 0x2e144f9489383a2 0x2cee4f18a011456) (w 0x138c2cd88932159 0x17ec38780130922 0x139465644918562 0x1a4c22782d5046a)))) (q (q (q (w 0x447430d84051eba 0x28a2271c00503aa 0x3d643a5459b9676 0x25a402b8783067e) (w 0x3074158870f03ea 0xfc4264b3b8bf6 0x2cee2488b3b104a 0x3d743c1833f05a9)) (q (w 0x2cec0ea911d0266 0x4ce17582b10bf6 0x4ce09981af174d 0x166a59dc11d2091) (w 0x3cdc479459b8266 0x141408e88e111ca 0x4cc17589f31676 0x3cdc4c545058b36))) (q (q (w 0x28ac65885bb130e 0xc3c37e84cd1452 0x224c16a89f3046a 0x26e40ea911d1eba) (w 0x15440f981f50a0a 0x1c3c2cd83dd0c7e 0x4cc24882b10bf6 0x138c1d2413385ce)) (q (w 0x18ec64281b103ea 0xac42fd870f0c7a 0x141635984e38922 0xd47ae83fb0745) (w 0x17ec0e888930c3a 0x17aa01ac4910562 0x112c1ea86190d92 0xc4437e84e50ace))))) (q (q (q (q (w 0xbac17285550266 0x7d44b4805705da 0xac42fd870f07f6 0x166e27186a50922) (w 0x166c449c2ed1371 0xd428282350922 0x2c2b385ea8b37 0xc3c35a86c90dfa)) (q (w 0xf4416a81330aaa 0x187430d8f5d05da 0x166c17581d5223a 0x17ec38782350a0a) (w 0xd427186a50562 0xe9488e84048267 0x1b0c3c1896900ae 0xac42fd813303e6))) (q (q (w 0x4ce85184e30922 0x42271ce0b1b61 0x1bf426d9167173e 0x101402b82e50622) (w 0x38cc11a82b10c72 0x4cc27185fb1b12 0x26e2188c6b50e1e 0xe8a202c1f503aa)) (q (w 0x101216cc61d05b2 0x18fc0fa82d905da 0x138c2fd84910622 0xb62188c70f0266) (w 0x18ec0fa83a503aa 0x138c24885fb0c7a 0x224a099c70f0266 0x4cc18883fb223a)))) (q (q (q (w 0x224a099c4910bf6 0x124416c831183aa 0x411a16cd0a30bf6 0x2a202c70f0806) (w 0x14161d183d10d6a 0x2ccc28283110c39 0x15440f98035046a 0xac4387863f0c76)) (q (w 0x4cc20282d90922 0x2ccc7a843118bf6 0x75430e83d10016 0xac43878035074a) (w 0x17ec20282d90922 0xd6099831107fa 0x240d786351d7d 0xb6418883f7006a))) (w 0x19442fd8133080a 0x6b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,15680038727219794739205),(21,16980385985),(24,116561655931021),(26,15504023733),(30,9187505485976468881481),(31,16979255381),(32,1288081174635429895),(33,3579091739247865643088),(34,8412530502476195242009),(35,126039851594060299825225796),(36,1139537711398584407),(42,9076770979996205637767),(49,138001461330070),(58,1071984270166769855),(59,178283314408939000453610389508),(65,65287897906426778783719557),(73,900812294652559497),(74,136901278269492),(79,9887945740058032709636),(88,1013428127551529120),(96,9335079439123485098071),(105,467994533489602041545992814728),(106,255041944922882352690147565590),(112,1531274456545288211),(114,102265387180181),(115,609134811717862121814629720211),(118,68010047315135620071956532),(119,117661972979867),(121,4381493223491685054086858595696774),(123,1031441426146336915),(137,1148555359034237121),(145,119998505593084561551015940),(169,139649050722388),(171,9076811512392852299977),(174,1121522216464916676),(176,9408947485158948569250),(178,2693517401725944012825),(180,8043501078399339872396),(183,14905446628856040898589),(184,62870636581021727692275848),(194,37782732284096247601995805),(195,1026940575633997924),(211,6247244621162532862840330510188548),(212,563003285440004149),(213,1040449724912705683),(214,1144041864137384101),(225,31435797768478571651727365),(228,968391029953372212),(235,810742502202318980),(236,3579060206902843064342),(237,1026915284316102788),(238,1026919682362613892),(242,1013428677374091409),(243,76473745609631424151191720),(251,1035923583082487942),(255,9150584978438899777668),(258,1148544911525945506),(259,71335183677961895981514920),(263,1022421580360491158),(264,1013429776953016372),(265,136904567431383),(267,139102516584605),(268,900803498021822473),(272,626454483192408482405606039588),(273,307041168527758110209454997532),(277,9408979023550479835298),(279,16980074677),(280,1035941177416278159),(282,102266259734690),(284,1441321209911746605),(289,97020982920442816758251573),(291,9408960997608574582836),(293,130857454665901),(297,851282595832676493),(305,108210667240147478123126831),(308,126941269622481847775969294),(310,105016045478050),(312,136904701649097),(314,557138912068617926376649146470),(320,17614096561584327188257083269163917359),(322,14610298719827592028177),(323,144294679032498808326202026140991415001134),(326,32038895664264827327799312),(328,8560302678328783478946),(333,1720444883154198590),(343,129757876101284),(349,7748474768760792842387),(351,27807507699143586621923340),(355,11275542568),(363,1121531562246709417),(369,127550798798929),(372,1384500),(381,139654620258367),(382,257522056057354327554863267881),(385,436900846270357512),(386,32038858743756181790359570),(388,609136927743874817037295599753),(389,968391029953650740),(390,9335034403677772824780),(393,1108009767241474203),(394,1932097572630503441),(411,1585336894333083677),(413,76473265890690621108625570),(415,1139514621721690274),(419,68010010412640273331060882),(422,16980025517),(425,99139628415836901037383705),(426,1135012671898681519),(427,1135012671898681500),(428,1135011022027219100),(429,1040449725517078681),(438,1126006022332702874),(439,1148524020670759074),(440,106115691282594),(444,876630),(453,9076820523440800456902),(455,267426484283635804529978843172),(456,1581096),(457,8486484173537817460935),(460,80273342496835),(463,1540300898059345987),(465,887298196832829572),(467,950348591616016516),(468,124804368744580),(471,9408947490659057016994),(477,11953868503918762827780),(478,11953940561512800755716),(479,11953940565911451246596),(482,7969916788280344584325),(484,8523364153085176357026),(490,954875284611965060),(491,1026932878649892996),(492,1026937276696404100),(493,1026937276964839556),(502,51682885181459),(503,75263934278739564515893300),(505,29319587400947447055491097),(509,1044962122311213191),(511,8191327264457945718919),(514,1044962122311327879),(515,1035941177416278150),(516,1035945575865442438),(519,954875284611965093),(522,75264709114047156185727048),(525,99135754595081671299113028),(529,954878033323925636),(531,851250155071479861),(533,59485508650031222213458178638443257922),(534,139104060399804),(544,12839492374438441811996),(546,15053020595190753755202),(548,923326993851793540),(550,932334193106534532),(552,9408974512256620175567),(553,986377388634980484),(554,119860593524899),(562,1062182780246930390111800762393),(564,108211478896886720404004943),(576,106397573658627413702680644),(578,12544240880419003080745),(579,74357719596934553157623974),(582,42374233867021091497122782124558704840),(583,1013428677844263113),(588,609136323133350497794323972231),(594,12986944728738600427537),(596,1062977069167222960),(597,106397868775004646683508752),(598,262472305868950137102397882384),(599,68010121102127861117100116),(625,74357498236007317843386531),(626,981902380739747986),(628,126034354081518715711144013),(637,8449581680390569533588),(641,20937876489859058136833828505528745992),(648,1261048030589820950),(649,75264413966151874383954022),(651,8560226103939770482850),(653,76775349870719781553152165),(655,8191322759758337179700),(656,999917878962077846),(659,1013428127551529110),(688,1148557009710989474),(689,8376949633909195151592244694401028),(690,126035128804232467466305562),(692,127008962699471),(694,619039843447665090482360778939),(696,1139534415682822360),(713,2150173130585465956269840052797468),(714,9076816018189959184531),(715,4685896368825488080947),(742,3800452665380647936007),(746,972895731106521223),(747,1585320401323032655),(754,732891939054826197901163962393),(758,8302034751047790207121),(766,15436906723),(769,126039851215756280784781365),(771,6490680590218210865775342848057392),(772,9408879935014238273736),(776,30528070408617471045214230),(777,9335174023513430991036),(779,8707822583874506072197),(786,16711950537),(791,107598382910852910686052425),(792,118761551470739),(793,99135754595077822269685767),(794,127558718431395),(795,19647332235247981525499921),(800,1148545463832068262),(801,1148557007093473442),(810,1040457422299799716),(814,6004321182859828933574743132520453),(818,75263602223827742281236645),(823,1121531561441304745),(824,9150634525732254580777),(825,89464347903039054343864345),(829,7933000770585151496289),(830,3726656680789190844424),(831,1531279404348096585),(832,334876068736615116461166612390952561721492),(833,37782769078483210838769672),(837,1639370194458083372),(838,1639378441399271468),(848,255046176679795866753950859272),(849,1135037413527748780),(855,115465919361883271307444302),(856,1720444884026638383),(863,9408884439714182652111),(864,4686036011753105006645),(866,1144045712428351662),(867,76775497453693314849685697),(869,8458012418422933938069032061526022),(870,574473397201542199400822276249),(877,9335174023512558469308),(883,15385134050510213890067),(887,1071984270166614182),(905,11363649245956354228265),(906,1040450275608535175),(921,76776087812551869449257115),(930,1062963875161890992),(932,563003286044205141),(941,99135754586070623149301765),(943,38387232159450403762200638),(950,140203706269886),(951,9298185943824139460677),(952,9408965508355497230498),(953,89464237222577360865640456),(954,9076843046387611984070),(955,49183545467200383874201322732220628996),(956,391842307055493139),(957,62870636653085369849487502),(958,1751958533056086060),(959,1823994134176776196),(960,1842008532686258180),(962,1878069770264739893),(963,626472015900714225994057351318),(964,1769972931565568044),(965,4706091021332848757699276466045081),(966,1927609366165815349),(967,3547445),(968,126035128835757662777286697),(969,124825428261900238379884582),(972,3318029),(973,3481873),(976,3449113),(978,3514649),(979,3547417),(980,26125523834746536901935366280785028203013233229828),(982,3350811),(983,3416349),(984,21104029996755581542543994788197703740),(985,3514653),(986,3547421),(987,3383583),(988,3547423),(989,12654934865557425012774),(991,3252519),(992,4685864848026679713817),(993,262470492369517729969126883367),(994,75264081897717705106325636),(996,3449129),(997,3481897),(999,3547433),(1000,208915598762076),(1001,14352044320389790793794),(1002,1783483730447679532),(1003,6653432566578965862614287772098630),(1004,1819512527466643500),(1005,1842030525603495980),(1006,14020088513049668362285),(1007,32038674262801896899411984),(1009,14942340130748496445506),(1010,3252549),(1012,228702781161532),(1013,562996686222671901),(1016,257513593465923043311625748505),(1017,12618036865012607639574),(1018,80273342496875),(1024,3547457),(1025,63473212974271282552515532387802103852),(1026,1463706163987136516),(1027,3318085),(1028,3318097),(1030,3318109),(1031,8302007728900203085969),(1034,3449161),(1035,138555176222784),(1036,1261030437330010129),(1038,756685010740740136),(1039,1026900988382969956),(1040,1878069769794920477),(1041,900800198816596040),(1042,954843394345042004),(1043,864771401797632064),(1045,1134987379439861884),(1048,140200551743650),(1049,13208364209916567396390),(1051,1787965337157812228),(1053,71335183677961894102368397),(1055,3579091736498750930966),(1057,3514711),(1059,1143994578694602878),(1060,4503229787095005882048728666259588),(1061,77078208550965587410927713),(1062,963850593599782998),(1064,1035908187637710950),(1067,31435650401713008532815880),(1068,58337681351883070110957725),(1069,3800466178931396591689),(1070,684627416702812184),(1073,1121531562515243221),(1074,3449189),(1075,3481957),(1078,1121524414547656776),(1080,3449191),(1081,3481959),(1085,2535563673064374704558034179661849),(1086,9076816015442857910427),(1088,4685936913317500362777),(1089,21103644591356310488466182758950354988),(1090,1008886589873487968),(1093,12953485364),(1094,616559731206235304822644998196),(1095,657604719426961424),(1096,1139531116745236680),(1098,15385724025360873857065),(1099,8523409190731657134287),(1101,31435023117833409453539336),(1102,126034354072493372836585513),(1104,15385147574504644943925),(1107,3137877),(1108,1040455222470844551),(1114,8301994210401719582854),(1117,1134992872366907445),(1123,1139534415481471191),(1128,1139538264174731440),(1129,1335320),(1133,548888),(1134,17614238560735380151456110419145769004),(1142,63473212966837899587181743815665336364),(1146,3726481021160122425352),(1147,6247244621162532862840330510475270),(1149,1121518367436087458),(1152,8449581680390435315848),(1163,140204444541144),(1165,1013431976445812881),(1168,136354073264332),(1169,1031448023216103557),(1170,139101979811997),(1172,1121518367436087446),(1174,125908511531209),(1176,31435797993682745162113060),(1177,1477236208014221353),(1179,9187550532977523703905),(1180,140204443983974),(1181,4612068869479248314397),(1182,887298197302730884),(1183,9408960992110882447510),(1190,136349710737540),(1198,1387177408666705956),(1212,14093884496543895789647),(1217,1071984270032773325),(1225,15385039467770274086965),(1230,7859069664260307075112),(1232,484579372508127609298420768501293839138852),(1234,8486403092793753395252),(1236,2515281262251981731506388558430236),(1238,14942340133497879494722),(1240,810733703222796349),(1241,1035941177416278183),(1242,123709958062287),(1244,136349240836228),(1246,140202833805519),(1248,250091696365813772688004620293),(1255,11363464594523139940357),(1264,33249260523574189116170278),(1272,14611262516537202180140),(1279,12618144960200965808201),(1285,32947139744644019507281964),(1290,3991977687542609296293890848450006720660520964),(1295,1720444884026400827),(1297,2150098845719447346883892655210500),(1299,89464348029149190027550728),(1303,12618036868861838114889),(1304,12618036870511105556559),(1305,139105000063037),(1306,53332153073689),(1307,436900847075663880),(1308,1720444885033271358),(1309,3726683702386955296809),(1310,14021056788617746849869),(1311,1720444882952806462),(1312,3416421),(1313,423386198426460182),(1314,3468379737509561810952),(1315,436896997308571656),(1316,1540284404713701401),(1317,9408812373322977894601),(1318,3383639),(1319,2810185),(1320,3416445),(1321,2398355985748044693540),(1322,4612235516962065334364),(1323,4612235513113774637133),(1324,9076843029336255266888),(1325,9187491977934352736390),(1326,2810137),(1327,6247244631740855199448113017634822),(1328,28412966863747914364272657),(1329,1540282755446104086),(1330,138003206545556),(1331,1139547610292166869),(1332,17114833132),(1333,186923151450197),(1334,9408839395470833500310),(1335,3383679),(1336,4523423037810976155588368028475417),(1337,7969952822025367494789),(1338,1387144422915194909),(1339,1335449),(1340,136901277679656),(1341,810733705035423879),(1342,16980566252),(1343,1130522268155822230),(1344,977380080823631924),(1345,977386677893398592),(1346,119307279958088),(1347,119302649348120),(1348,487301963811353665401371977905545115148292),(1349,119303454654488),(1350,17114833084),(1351,1013431976446255264),(1352,292768064666279944),(1353,209461327659056),(1354,274854729019115366590001463342),(1355,123709958062281),(1356,2892119),(1357,4686022494356415168604),(1358,210562987049040),(1359,3121461),(1360,137455463973027),(1361,140204444541118),(1362,881516070503235680685217357860),(1363,3416405),(1364,75264413961647174977241248),(1365,1139538264443338948),(1366,8707894651363880632489),(1367,3514721),(1368,3579091739246523285552),(1369,176478126587984),(1370,250083535267882063511752671273),(1371,9224493560170953719986),(1372,562996686692442141),(1373,27808430166961558508511244),(1374,1148554809748234455),(1375,2892085),(1376,972894631594926281),(1377,140204444410057),(1378,1031443076219117701),(1379,14056914437307206746182),(1380,176475643224100),(1381,2398355985748044677156),(1382,1044961021390299312),(1383,972894631259349140),(1384,123708548317337),(1385,136905774579798),(1386,6198795141428650868776),(1387,16980418748),(1388,262470492037476332793191841836),(1389,9408965499556988289186),(1390,7933005284632488460420),(1391,102770059001129490444623923),(1392,123709488275604),(1393,9335115469570778382486),(1394,1387164214124494853),(1395,105015844151461),(1396,3416373),(1397,16980222140),(1398,2793781),(1399,9372062935482716618805),(1400,3136315825087020679204),(1401,119307279974472),(1402,1139536612759576738),(1403,31435797993682746101760036),(1404,436899747094724676),(1405,7969952819276588228755),(1406,1071984270166769830),(1407,139103590449315),(1408,3137857),(1409,210560839303216),(1410,14362550358),(1411,128150748948012475185659933),(1412,3514709),(1413,9187491980683735875782),(1414,3383655),(1415,29319919473868719998050326),(1416,628947897159993720095716720790),(1417,1139541563179573456),(1418,968382232652865668),(1419,186922681532467),(1420,1144045712428294318),(1421,1071984268623323333),(1422,1126021967331434643),(1423,15237582613719651172374),(1424,10478313637150787346444),(1425,1607853794636169276),(1426,1391681012522254396),(1427,4612235508163488948260),(1428,96722773477331946982350908),(1429,1071984268623085677),(1430,16710533144),(1431,136903425425432),(1432,4686035995257544884284),(1433,9076816018191838306482),(1434,163281503690788),(1435,106397573658627413568462856),(1436,8560320698775009566884),(1438,8560262140434176311432),(1439,8560262144832491298952),(1440,1121531562716471497),(1441,13023838211936069525533),(1442,136902083084340),(1443,31435871794160492026937385),(1444,12618144956902162448454),(1445,15385071003414905135145),(1446,3449175),(1447,3137879),(1448,175930383802416),(1449,2793801),(1450,31435650401713008532832264),(1451,9076694405056497369223),(1452,140204712845519),(1453,136899398729752),(1454,89464348038143194538647559),(1455,3837138962656105013265),(1456,972895731307823239),(1457,1720444885033271361),(1458,1878069772278267964),(1459,4612235510914550038588),(1460,4612235510914415722556),(1461,262473514794756239832910438404),(1462,13134635782615975370788),(1463,1139514621251829917),(1464,13134545706772720951337),(1465,4686022487209388245054),(1466,572024229395562561),(1467,2150158270771006118234128973406212),(1468,1148557008301646014),(1469,23689633800),(1470,1126035161941164219),(1471,89464348029142593159110694),(1472,27918000153),(1473,3579091739247999860806),(1475,1720497661725876289),(1476,51344007512730298545539453113579569196),(1477,89464237222577360865640473),(1478,107598124629397786098835497),(1479,980554900497293907360884531266),(1480,1040453574143418569),(1481,193522570109020),(1482,12545173129390964834357),(1483,1711437685778513980),(1484,136904768676053),(1485,3579091739246523301948),(1486,3514697),(1488,4612235510912603635741),(1489,122060220833945),(1490,292768064666509362),(1491,139103724937380),(1492,1071984268623323309),(1493,4612235516959917588540),(1494,127008962617540),(1495,797172872199217174),(1496,9298230997419579539660),(1497,8523427206229543993549),(1498,1148555905367113890),(1499,4612235516959917514800),(1500,186923151433779),(1501,127008962699399),(1502,1071984268556165296),(1503,1126035161941188755),(1504,3579060203604106616857),(1505,623979814880775734392358338700),(1506,27917492232),(1507,972895731307806868),(1508,29058342920),(1509,1013427027636887697),(1510,21542150152),(1511,9408956488511255027847),(1512,136903425425472),(1513,13023838211936405069853),(1514,574473397570256365456716431445),(1515,186925231865941),(1516,563000536660975669),(1517,2150190453584585897409895756611588),(1518,136903559659584),(1519,6653125571957956327228293180325929),(1520,1441187618913329169),(1521,4685909894468515209241),(1522,841883855432596268745663037465),(1523,11274813480),(1524,16711360564),(1525,16980123821),(1526,58035080926042198874169384),(1527,9408947493957323702462),(1528,812120101642940573180854870041),(1529,14610298737421724516418),(1530,1261144248527691801),(1531,15385147560759206117436),(1532,31435650392705809278091332),(1533,1441220604597764125),(1534,18791604249),(1535,1139538264443338916),(1536,2531609),(1537,136904633532440),(1538,12545173125541533229092),(1539,1044962122512515238),(1540,1878047778421514276),(1541,3481929),(1542,5172623584951930333818784113606856),(1543,71333560125763489279221905),(1544,139105000005837),(1545,6936696433977102311557),(1546,19647332181198187853430801),(1547,756683907134595081),(1548,154487894016080),(1549,436899746758729736),(1551,14647043593583743614985),(1552,1720444884831887425),(1553,1720444882952634419),(1554,154487558414404),(1555,12544222866021097775177),(1556,140204712648866),(1557,18791194649),(1558,1265559329550417942),(1559,1148557008771539106),(1560,27649056776),(1561,238047824592932),(1562,4612068869477637496854),(1563,414377900465397782),(1564,15053034108739421585474),(1565,2629913),(1566,572025877857476637),(1567,16644251712),(1568,414379000178352150),(1569,1148557009711120574),(1570,1148557007630540963),(1571,2398346974700297912356),(1572,562997787881807901),(1573,130857454641328),(1574,89464347903039054343880729),(1575,12618144960200697258009),(1576,13208364209916567248966),(1577,124825649627337670324174870),(1578,1531292598621872157),(1579,8449590689239293116622),(1580,68010047252095123510665352),(1581,262466865186185465618499870747),(1582,11363757328498919055401),(1583,115758705980227952252215369),(1584,139650863194285),(1585,1121523316177813670),(1586,631419243840446821342454792354),(1587,12581147876616525348872),(1588,1387177408263913501),(1589,9076811514592278274246),(1590,118761685827731),(1591,136353871487108),(1592,1148555359034204353),(1593,423388948346871830),(1594,16711868617),(1595,869298643609600157),(1596,31435797935134300738838564),(1597,262474421489152474352848510994),(1598,314470321470415540720478142508),(1599,140204444524760),(1600,8560302678878136598664),(1601,1139538264443338925),(1603,1013428677173125280),(1604,4612172453919945285661),(1605,12130544221903226470881691335905116169),(1606,1010196854899879905402200621122),(1607,1279072877815496733),(1608,9887797135016103903245),(1609,1013428677844263072),(1610,123709555318944),(1611,1013430327178879136),(1612,47522051017481406482645613344060481540),(1613,9076811516241478590614),(1614,139105000005820),(1615,9408911461310067622054),(1616,140204511650014),(1617,5760466798533574741501831530389521),(1618,127558852305022),(1619,841883855432555732500256227353),(1620,127008962543789),(1621,1144019871287713966),(1623,1013428127954018461),(1625,7859159740101682143365),(1626,32039670540121858879045636),(1627,3813571725788089097428966604677465285943738412),(1628,118207835963539),(1629,1720444885033402430),(1630,1720444885033214017),(1631,9408947485158747242658),(1632,572025877991792688),(1633,1130533264211607716),(1634,1139540463466086469),(1635,1720444885033214014),(1636,972894630655205523),(1637,414377899525873672),(1638,3579051193653321211912),(1639,1878047778421571637),(1640,228706941935676),(1641,193520556802139),(1642,8377266591295115421459993787416598),(1643,572010485097603134),(1644,77078245412919189777580084),(1645,519972560299795235629690440237428496515116),(1646,1585336894333083733),(1647,123709958062285),(1648,193520556793941),(1649,18790686739),(1650,4685909895569302265918),(1651,9408956492909435797708),(1652,139100369043618),(1653,972894631594729629),(1654,981897982156210240),(1655,99135643833552435346219033),(1656,1585406721173233756),(1657,62871559003799854209179781),(1658,210015244501051),(1659,1788082988123496473),(1660,3137817),(1661,1724930338490368022),(1662,1585335794821406800),(1663,15385134053259932745778),(1664,118211795820692),(1665,1711436584052072507),(1666,292768064666279958),(1667,1720444884831576111),(1668,32040297616812779986280454),(1669,136354073288905),(1670,37480722203628425615786028),(1671,37480722203628425615786033),(1672,99135754491495030840434713),(1673,262470492148165809933201719312),(1674,62870636594536924620898437),(1675,4575283464424686755886),(1676,9076798001594171465878),(1677,75264118746180302954217619),(1678,1121523316177797284),(1679,114859759342597481028878381),(1680,14020088505352482988085),(1681,16711852233),(1682,153934379556869),(1683,7748497032860723172618638864425054),(1684,115465033918169381509677135),(1685,108211847831768195333365839),(1686,1148545463832150192),(1687,13134568226422474448964),(1688,1720444884026662977),(1689,8032705751221024315005589015511069),(1690,1513259508011958288),(1691,1139538263033618577),(1692,210015244607582),(1693,8302034751047320445073),(1694,732949363142068955020605325318),(1695,140203236507838),(1696,8781695141208057897161),(1697,118211795779732),(1698,37782510923156367232958493),(1699,549711271869839665271319838870),(1700,99135754491495030974652441),(1701,14094897809210108289103),(1702,114861087508177387602190381),(1703,1441221708136063035),(1704,99135754568059523376398344),(1705,108312969494662),(1706,3726571094802541387801),(1707,175930249584699),(1708,257513593465923049908695498769),(1709,1040449725718405270),(1710,7785431311701242953865),(1711,118761551274131),(1712,3837138962656105013256),(1713,210560839303228),(1714,14094897809208564785231),(1715,968391031027835037),(1716,1585320401322893335),(1717,31241013746371141844342455478259598410942477549572),(1718,123314344747337198137344066),(1719,1148557009711014095),(1720,31435650401709160040374280),(1721,1950128466028929083),(1722,8043748802220925706402),(1723,9076798001594171441302),(1724,269902968788186869195566759980),(1725,33551602663459632861003820),(1726,108202698242201285109817351),(1727,10368209637311875817513),(1728,4686022485558174400572),(1729,194065480204296),(1730,38387896201692564689477661),(1731,14905446628855839596585),(1732,127558852821167),(1733,981902380337037398),(1734,1445725307562344510),(1735,572017632325673008),(1736,68725651284027),(1737,1589840494832894014),(1738,4685968442362645954608),(1739,193520556802127),(1740,23958069256),(1741,292768063391211537),(1742,4686035998008136097852),(1743,572025878663102524),(1744,9335083936125573103778),(1745,9335174023513430990996),(1746,9261373541367982907558),(1747,1148554809681100897),(1748,122408425186410819356295234),(1749,2576128492272046993798198600974340),(1750,4685909895568832315421),(1751,229261395533906),(1752,9076843046386605293731),(1753,136903627808916),(1754,76775202269755489650253956),(1755,139653010940109),(1756,139101979713693),(1757,31433842382079911780335624),(1758,231448875548680),(1759,1585335794821480533),(1760,1585335794821341201),(1761,1585335794821480477),(1762,106115355779234),(1763,30528845324997551448072214),(1764,527425932573040667241065750621),(1765,1711505855499567196),(1766,8560262142083443769477),(1767,574473094970082798742581878982),(1768,9076811514592278274198),(1769,428359293447726618612752400430),(1770,140204712992930),(1771,2211045119104011747347490360803356),(1772,886464203882927368394676707396),(1773,51682885672985),(1774,2941209),(1775,1720444885033402462),(1776,4685909891720206098454),(1777,7564011834922329342097),(1778,1148555360443285679),(1779,17114833101),(1780,140204444549336),(1781,175926222905361),(1782,107599010100150317097787465),(1783,9076770979996205047879),(1784,1067478469435760772),(1785,193520556695625),(1786,32946918275626545650696196),(1787,13208337187768711651407),(1788,1441187618913361937),(1789,1148538315999994054),(1790,9408947490108965724358),(1791,140204712960188),(1792,140204444541154),(1793,14020088513050138124341),(1794,122608969900183),(1795,1144052860663316671),(1796,1585320401457192977),(1797,125908377215139),(1798,1035950524204638342),(1799,1148555359436939483),(1800,16980590821),(1801,9335174024613211054177),(1802,1932094823381745732),(1803,262463238002884740209696759812),(1804,1044961021591658672),(1805,628947895979266971046371442838),(1806,14094852786408309579841),(1807,3579091739247999860758),(1808,1724948484660625468),(1809,4990042282019698233650276585357446),(1810,131404995559591),(1811,869299194304897169),(1812,4990042280206309504225034221305990),(1813,9150490364358582894632),(1814,37782510954696409709248534),(1815,187470759501860),(1816,120410819035284),(1818,6493974569610265034833),(1819,123314344747336099095494722),(1820,193520556761168),(1821,2576128490155799620174094575067180),(1822,9335115478367810846884),(1823,1121526065091354820),(1824,9076770979996407218326),(1825,7859128219301800099880),(1826,1121523316177813639),(1827,130857722839121),(1828,572025878662881333),(1829,1531279404817883209),(1830,1121527164602982497),(1831,465523892125557326400555437718122614956036),(1832,314470019275912684101796749334),(1833,136902083084312),(1834,9335174014715659878487),(1835,1031443076219551945),(1836,30527775260712291088408584),(1837,1035925232349929606),(1838,1062977070509400240),(1839,3579091732649990234137),(1840,3579091739248268337174),(1841,563003285842878486),(1842,14020966716625669070893),(1843,1148541614467653792),(1844,186923352809557),(1845,9224480049372071608498),(1846,270245118056013846),(1847,118761551708293),(1848,631418941461494533986939224198),(1849,1531277205324726301),(1850,1035942826683719814),(1851,123709958054089),(1852,972894630990553221),(1853,123709957578897),(1854,1108012517094449353),(1855,140202833731774),(1856,15238595941778422685775),(1857,959356339216719933),(1858,139104060186781),(1859,77078097838972647616594086),(1860,139104999710877),(1861,626467785877943291241995747504),(1862,8523409190731657060548),(1863,13134550210372281212969),(1864,5152356036371442906053851458633891),(1865,9371905340287721914396),(1866,391858252255797270),(1867,9076770979996205965462),(1868,139101979844796),(1869,140204444418249),(1870,4501446951832616607794),(1871,5152341173534926822957440892027030),(1872,1387137825644027909),(1873,9408947486809692741782),(1874,1121520016569286804),(1875,67405252188283597323616392),(1876,140202632405182),(1877,1441187619047546897),(1878,8301998713454074265734),(1879,16711999704),(1880,136904701681880),(1881,1013431975909269661),(1882,136905708314840),(1883,9076798002144061571207),(1884,1121518367436087431),(1885,136904768684247),(1886,136904768757975),(1888,22817710147),(1889,123709555343455),(1890,123709554417745),(1891,65894242622850078675615876),(1892,1139541011276013700),(1893,118211795853513),(1894,972894631594533017),(1895,118211795460249),(1896,8560262141533687939208),(1897,16980271292),(1898,16980222013),(1899,1130525566757953671),(1900,1031441426146566297),(1901,1148541614534877392),(1902,76468395468285329061126152),(1903,954847243776589908),(1904,1071986467646464175),(1905,1044961020786090148),(1906,1121520016233308313),(1907,1148541614736162970),(1908,1139534415078727881),(1909,9408960997608574828742),(1910,1139529467276435661),(1911,8781695141207319584934),(1912,9408839394919600980130),(1913,2695489),(1914,1540278906014343187),(1915,4685968444013859700798),(1916,1121514519010713753),(1917,62871706577752443885592712),(1918,7563957791726800871560),(1919,193520556802135),(1920,4990042282019735149658621567631494),(1921,1107983376009314367),(1922,9076798003793396162710),(1923,70126147096801536703266948),(1924,12618036865012607426579),(1925,968378385436033174),(1926,17114833125),(1927,1031441426146369683),(1928,1148555359101272245),(1929,15089828501747556081668),(1930,98967322140813),(1931,8080475631340185878675),(1933,1441220604597878837),(1934,1121513419298119876),(1935,1013427027301343385),(1936,591805464962424588981524570308),(1937,74357239927539943622721671),(1938,228704928890967),(1939,423386199433093142),(1940,1126026915603955899),(1941,1121531562716569813),(1942,4686036004055785652309),(1943,887308094182588581),(1944,8707903660211597377704),(1945,108202919607636519910301769),(1946,1148557005885292701),(1948,9335115446478148223133),(1949,13134568225872583925796),(1950,123709555220625),(1951,4612235510914549817373),(1952,3800466176181677662233),(1953,76473118312215738227761288),(1954,107598235323386772274618404),(1955,1445724207111176252),(1956,175930383802428),(1957,153937466564616),(1958,15385147558008749203492),(1959,1040457422434017446),(1961,153934379556881),(1962,1787965337627713540),(1963,8560320691628049768612),(1964,76473819464163364680597666),(1965,140204712976574),(1967,14093884498193632993367),(1968,1531292599292977237),(1969,9076798001593970114583),(1970,8707908152267560771760),(1971,1031441426750709908),(1972,235851754471511),(1973,140204444393673),(1974,1121531562716569801),(1975,1148557008368713906),(1976,9334507404995129057305),(1977,20737351705),(1978,3468379732013882744854),(1979,136904768757973),(1980,138003005079700),(1981,981897982156111924),(1982,123709555335328),(1983,20605184100368234344513846969725632540),(1984,108211847827263496127111209),(1985,1751958533525987372),(1986,235859270705246),(1987,123709958037705),(1988,1540282755445891091),(1989,1013427027637182621),(1990,12618036865013211799574),(1991,139652338819167),(1992,1589822351347335190),(1993,40878142403238242885338575753989136392),(1994,9408852905719624155286),(1995,123709957972128),(1996,123709488275652),(1997,136904230830144),(1998,14020088513049064382509),(1999,1040455223679312073),(2001,188022595969049),(2002,169328817692725),(2003,3726634145196720463891),(2004,124808865546388),(2005,193520556818509),(2006,64381498707634834069553192),(2007,119311306506264),(2008,1121515609998917656),(2009,1116979029519540358),(2010,572010483352567861),(2011,123615875086324775648419849),(2013,196266852524068),(2014,8412679160296561352741),(2015,4685896368825488080949),(2016,63473212966837899587181743815665393708),(2017,8043627195132965789829),(2018,1071984268623061157),(2019,9335083938325132976273),(2020,435582533303409925842092692381444505698345),(2021,262474421489161483201370275844),(2022,2150175607069564678944540112306220),(2023,13208364209916566986790),(2024,122060287959187),(2025,1387164214124494889),(2026,1044947826982125741),(2027,864795044384989340),(2029,1648378493358686257),(2030,262470492295739760873408970758),(2031,31433842382078812268707848),(2032,959382182841196677),(2033,1022421581635739802),(2034,1540300897388216345),(2035,115461787683026678271713342),(2036,140204511576257),(2037,89464348029142593159110664),(2038,3468379745755899019272),(2039,75264118773201901591314632),(2040,1387164214594281513),(2041,15237474523479968129046),(2042,1585335794821341257),(2043,1148555359906750654),(2044,6937173413731375992848760355668055),(2045,21104030009139818081447655068085469228),(2046,954875284611965077),(2047,71335183677961894102401192),(2049,1071986469257355409),(2050,9335178526561624694916),(2051,1261055729318830105),(2052,123709488275589),(2054,8043667713235424002181),(2055,119688342114800850189107244),(2056,15089914069593136472110),(2057,136904567431381),(2058,97020982960991158001016894),(2059,2150190453584401461496005454520324),(2060,563003285440045109),(2061,16712007896),(2062,31435797791000419153158152),(2063,107598198429891477224464425),(2064,1387247788820561973),(2065,1585320400853270605),(2066,423386198426460168),(2067,886468435344661454830715985993),(2068,1031443076219510932),(2069,14905541226988472623148),(2070,13208422760010325221414),(2071,435579043897361968613270922097335309008913),(2073,1261055727171215367),(2074,122608030015634),(2075,119687567144357779625852969),(2076,11363649248705133223965),(2077,4611978781542641246216),(2078,572025878327337020),(2079,1387164214929825837),(2080,572025878327336989),(2081,1139536614907257008),(2082,262470492369558262365773406226),(2085,1148544912062988454),(2086,423386198627786759),(2087,1139536613296603300),(2088,1387144422915153961),(2089,123315119627687931564097602),(2090,140203236565190),(2091,123708548292761),(2092,1148522370530853014),(2093,9408641212894684561472),(2094,119688268305299409180672066),(2095,1783483730917580844),(2096,6896266878942124277324317242474500),(2098,1950094376940412945),(2099,1540278906820042759),(2100,3991983132392807325053001755931206494487461892),(2101,1387137825308483613),(2102,15089733919010300411908),(2103,140204511649982),(2104,1139548710005153988),(2105,129757876101316),(2106,534854480019622002423021887620),(2107,1135026966690889852),(2108,1035947774888738918),(2109,1013420430231675033),(2110,140204712665183),(2111,981897982156013608),(2112,11400574282943886073892),(2113,123709554892945),(2114,8412526037910505988148),(2115,4686035992508765642769),(2116,14905446628856040955950),(2117,6198808639032118452264),(2118,1148557008301629621),(2119,1139538264443093156),(2120,77078245480481431196590214),(2121,17114833069),(2122,136904567349461),(2123,123709957988512),(2124,9371648620262064889941),(2125,900803494196871191),(2126,139103590449321),(2127,9372022476213258363054),(2128,7121298999747663904928),(2130,1335348),(2132,136354475008087),(2133,4686035992509906690073),(2135,1824030971037630470),(2136,9076843046387410395302),(2137,1117016417277452433),(2139,123709554950289),(2140,76473265926722716393808029),(2141,1031441426750709913),(2142,1031442526463230085),(2143,10367534088020646502422),(2144,125907840344228),(2145,1148554259522642124),(2146,1148539965468287123),(2147,8560320698775210991749),(2148,1873567272363810881),(2149,76775939693587300212023321),(2150,5756068766866458976280),(2151,9150598490336890831049),(2152,1112516666678870180),(2154,53332153114649),(2155,1117012568047149199),(2156,8301989711202689261700),(2157,262463238002884740209226858500),(2158,4686035992510108016665),(2159,38387453479834795660140561),(2160,139101174349986),(2161,15638257736),(2162,1148557009844944998),(2163,69824827531289),(2164,139099899183261),(2165,99135754568056224639754248),(2166,12618144956902162350131),(2167,1044948926493753519),(2168,153936527040529),(2170,487301963811353673864738312059618219671556),(2171,136904834859108),(2172,16710631448),(2173,1148557009710866622),(2174,11364333889868414754852),(2175,1013429776953188485),(2176,4685864854623950807065),(2177,12581165904211053289513),(2178,851279296895164548),(2179,122601385664537),(2180,70125372288515545213755527),(2182,238048294379556),(2183,1121531562515243209),(2184,16980336828),(2186,169876224393224),(2187,89766579484054497595400233),(2188,8560226109437932765193),(2189,139104932896936),(2190,8560320698774204096645),(2192,414379000178819097),(2194,1117018055470555173),(2196,391846156487131161),(2197,981897982156275784),(2198,270245117116489736),(2199,16980402364),(2202,3726634149045816598553),(2203,1148545462288375953),(2204,631421359682140711660104966317),(2205,29058850841),(2206,954878033391034500),(2208,228704257253384),(2213,1116971875176751113),(2215,572010483352510493),(2216,572008834085126197),(2217,1004372540254552117),(2219,9408911461860494532770),(2220,1026935627428962436),(2221,1044961022799651021),(2223,9150544413602230616196),(2224,16980590653),(2226,89464347903048400192700433),(2227,1031444175731146949),(2228,139103724429469),(2229,188022797295683),(2230,122113314269300151913250857),(2231,238048629997616),(2232,1148557006959034525),(2233,959382183109795988),(2234,1540282755714834454),(2235,1540300897656692758),(2236,14942159966420623998980),(2237,47153715347179428869742616),(2238,1139534415078359193),(2240,8412688192243150454984),(2241,6247316433774291003500496737894441),(2242,9372085527155850346583),(2243,140204713115700),(2244,120411020501188),(2245,3468379734762661847065),(2246,1117002668414541833),(2248,423386197755600921),(2250,9335092958717722132648),(2252,62870636662084321626095751),(2253,1139541561568633005),(2255,136905708183753),(2257,2398315440155648008200),(2261,1139529467276329148),(2263,10331293683941938372633),(2265,13134536697924534214661),(2267,9335079440773625217212),(2268,6641530511650326749316),(2271,2150158270771006118245676664365097),(2273,1585320400316342301),(2275,89466598545441380863647761),(2276,13135149190224514719780),(2277,1441221704109383721),(2278,1139538264443068584),(2280,626468994951327850161744879797),(2281,837766849014022289),(2282,871548175553122928988525305935),(2283,1441187617906696221),(2284,15237582618667453587521),(2286,8560262142083443753095),(2287,1441187619047645213),(2288,12618036868861837647879),(2289,136904633532480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2752099ccbd12c5 0xb664e989c5197a 0xc46470803f11c5 0xe964a8803f12a5) (w 0x1862248cab90fd5 0xfc4f94505a2ce 0x1bec27b455193c6 0x1c3c2008e868aab)) (q (w 0x15e42b2440183ea 0xac4180456589a2 0xa245fd456785ca 0x18e61e38ca88b37) (w 0x1d0c12e845d15b1 0x39946818389070a 0x1b0e819883688bb 0x194c28947839a4a))) (q (q (w 0x1a3c330861a8a27 0x3a8a0d7c1b5035e 0x15d446e41b58e12 0x1fae7d585db0bbe) (w 0xcb41c1823f0e79 0x28e41338dde9127 0x25a671784ec91bb 0x144a04fc245013d)) (q (w 0x17042b845138c46 0x2cee0ca8c129573 0x44a560c53f1581 0x14cc24741138e5a) (w 0x1dd63288774891f 0x13da5c2c4df1e45 0x19845664b9f8a82 0x2fee2998e8c959b)))) (q (q (q (w 0x12ba1d7c70b075d 0x151433244af896a 0x19963258bf0896b 0x124228bc26d0a2d) (w 0x19dc6bd4491866a 0x304e3538e5097e3 0x9d260ec6e91eb1 0x6c43c5427588aa)) (q (w 0x7661ef81d888ab 0x2d7a3c5c649168d 0xa2460a4b478512 0x48e8b5812296bf) (w 0x3dfa60ad1d10e9d 0xcbc6a24c8588b6 0x87e10f82809953 0x70a140ce970d01))) (q (q (w 0x87c14341c380ce 0xa1e3e8845c843f 0xdb222ec4c51a59 0x5563988c7702aa) (w 0x383a1b6c3c31759 0x322449d46818e5a 0x24ee15c8f168fa3 0x37e25d6c831197d)) (q (w 0x1c2c5d64c89865a 0x32b61d59118975b 0x34b258dcb1b1761 0x9ac31e4cb1840a) (w 0x9ae38386f1176a 0x222422285b10d5d 0xf0c13a46afa0a6 0x188c5fd85691f3e))))) (q (q (q (q (w 0x1c7c2ae873e84eb 0x12fc25981868abb 0x27ac01f89da9113 0x32f45808f4897f7) (w 0x35162519022997f 0x2b46bdc69908e9 0x340978e229bf3 0xcd41614e0f8e22)) (q (w 0x1a3c6618c9c9c47 0x38ce176896a9c5f 0x394638485c51d6d 0x310646f858f1881) (w 0x361c05080b90195 0x1f6c45e8219037e 0x41441648fa50f2a 0x1e6c3e984451cf6))) (q (q (w 0x16742dc89ad15d2 0x1e7c3d1858b0af2 0xca409c8c371eea 0xbb4179896b130a) (w 0x253c4cd89cd023a 0xfc4e989d1099e 0x3102050c15f026a 0x4d401f89d3023a)) (q (w 0x12ba050c0a11206 0x2e60cd85f5192e 0x285a065c19b216d 0xfc4f680cb0a6a) (w 0x285c2a090b6895f 0x12be0cd84af13ba 0x286c4c7831922a1 0x1ca455c8e890e96)))) (q (q (q (w 0x3df42f790790b3a 0x285c10b89750a82 0x1e564f6803f13ba 0x179c2b884b320f1) (w 0x285c2a08eed0f2a 0x1e564f6803f13ba 0x1914455889512b1 0x286c7958c210cde)) (q (w 0x1ba438d8a0707ae 0x46ac3098e99151a 0x25d408581730e96 0x17d40ce898f042e) (w 0x277450b85410f2a 0x302309c9ed007e 0x368c376919f05ae 0x285c2a0861309f2))) (q (q (w 0xb5e4f6803f13ba 0x123c2f583931615 0x1a541c9d0790b86 0x5cc3a5874f0de6) (w 0x123e16b8535118e 0x17d47be84bf20f1 0xb5c29a88c7091e 0x5e40758d1a891f)) (q (w 0x184e29a85e702d2 0x184c76b84071615 0x11bc25c87470de6 0x111c29a88c708da) (w 0x43dc0e086368973 0x286c1b3866b12b2 0x12bc46285eb0b8a 0xb5c29a87030e32)))))) (q (q (q (q (q (w 0x25d41a4898f0632 0x170c4da44af869e 0x12bc25c90790c27 0x123c16b8535118e) (w 0x1a5429a8392891f 0x123c3a5874f0de6 0xb5e16b8535118e 0x285a1c9c3671b01)) (q (w 0x4c478542d785ae 0x107c1df841c891f 0x12be3348ebc877f 0x18ca25cc2f911e1) (w 0x37645f98cb5183e 0x2582319c4d109a6 0x133c33f463785ee 0x1e563268fea8cdf))) (q (q (w 0x1f4e51d86e315e1 0x2524d6c6e11c29 0x29742884b0b85da 0x47452ec4cf1f1a) (w 0x27d431b8a19186f 0x279417c88f10a6a 0x15bc7e14c418a82 0x5f40778313156e)) (q (w 0xaa448983190066 0xb148d182c903ae 0x38fc0db8f1504a2 0x2a9c27683ab1a3a) (w 0x205c09f879f15d2 0x1c140fc8c410bf6 0x133c31b89d300e6 0x23c415e853513ea)))) (q (q (q (w 0x15044f28b0b05f2 0x1dbc0e087d281df 0x133c58580ef141e 0x14d42a089f513ca) (w 0x30ca077c9d30c6e 0x121451d88390dc6 0x40744be44858382 0xbe4478807305da)) (q (w 0x274c31b8a0f0c9a 0x232c06589128edf 0x1dbc4be82891cb2 0x18dc4e9807305da) (w 0x205c50782f911e2 0x20141df463781de 0x3bc75a8636877f 0x2bc2077c6250e0a))) (q (q (w 0x217c740463798f2 0x28a23b7c79d0f4e 0x44e441847d381de 0x2c2c51448058d66) (w 0x232e359884a902f 0x25f6712910903ed 0x28a417c8ddb11e1 0x1f4e3e98a030b52)) (q (w 0x291a51dcdaf0f3d 0x136c7354b0b87ba 0x8d483b82b70e62 0x250c3878d891cfa) (w 0x30ce1b686390bf6 0x13ac26884d31fb9 0xbb44f94c4189e2 0x28da63cc48512de))))) (q (q (q (q (w 0x2b0c4b54a3780e6 0x25ec494859d146e 0x25b418581c912fe 0x2a9c792430b822a) (w 0x25bc494c4cf09d6 0x3edc09f4da392da 0x2a0474d4daf8272 0x25ea70ac96b12f6)) (q (w 0x3d1c1c44e25a036 0x3996141832d0d12 0x389629c86691c49 0x368a743c5a711b9) (w 0x27c26d1c4e70b02 0x33dc82f49f199ee 0x2a046d189709d1b 0x2a064b585390a96))) (q (q (w 0x7262c081c912d9 0x1bc410891571fed 0x247470086b30d02 0x3a8e08e85028423) (w 0x14321f7c53507dd 0xf7c6a84eb5823a 0x3afe1e784fe9aa3 0x474a76bc3ab0cc9)) (q (w 0x43744b64eed853e 0x195c1088f2b12fe 0x235c4458965012a 0x3d2a108c70517d2) (w 0x25b4267811d185a 0x2fa446b80731e56 0x269438282f7128e 0x409278ac2110816)))) (q (q (q (w 0x1f0446b4f178b3a 0x269417b894717d2 0x25cc751840b0422 0x8444ba8f150cbe) (w 0x235c039809512ce 0x84617b894717d2 0x19a404a8a812035 0x25aa108c21112d6)) (q (w 0xfbe108896f07de 0xe1445c80ed1361 0x25bc29a80951d56 0x363444589650422) (w 0x25438e859d06ce 0x25fc2f5888b12ca 0x14d417b8947048e 0xfba076c21112de))) (q (q (w 0x2dca076c0ed098a 0xc543ff42118b5e 0x9ec15183871172 0x222c4b280ed12e2) (w 0x25c40e48094848f 0xd9c10841c981da 0xc5667b87d48423 0x29c404a43efa396)) (q (w 0x3b44b8888b12ca 0x26c418581389363 0x1e9c17b894711ae 0x3b44b885db10be) (w 0xc2e17c81c90b3a 0x3ce1fc808d01e5 0x25dc28f887b12d9 0x222c4b2809512ce))))))) (q (q (q (q (q (q (w 0x25ac18582f7128e 0x2cb407689711c4a 0x12f48c48f7a8617 0x10f421c88b90912) (w 0x368c4b6805d00da 0x3b44b880950616 0x12d47ab43f98cd2 0xc1467f44b59e3a)) (q (w 0x46442a848317e2 0x176c5c1831f06ca 0x39946ce8b731c3e 0xc162d3871d1536) (w 0x472c3ee8d2919b5 0x20045288a4d14de 0x1c7442f885510a6 0x2b646b988b08907))) (q (q (w 0x47542ef44bd99b6 0x2a4c3ee451f8b4e 0x472a45cc32d0506 0x12f451c89b19602) (w 0x120c28f87e32056 0x259c4bb83050aea 0x1c7445c85a714ae 0x222c4b280ed12e2)) (q (w 0x2c047434305812a 0x2abc7404483a396 0x20da28fc7f70ffe 0x147c6a787d51a4a) (w 0x120c25e876f2066 0x22e418284d509ae 0x25dc38e85a714ae 0xbdc4a3896f12ce)))) (q (q (q (w 0x25c4185888b12ca 0x3a8a26bc09501da 0x245c70a897500e6 0x25bc4b384d712fe) (w 0xc2c17b89471b46 0x135e0768971012a 0x2b646b581bb0d05 0x47843258b550946)) (q (w 0x6ee5a484d50b4e 0x25ac25ac3c70969 0x120c4b389770376 0x25e451c8361149a) (w 0x377c3528e4d12ea 0x29bc38e896f0b4e 0x25cc32f8de912fe 0x251c6d1896d09ae))) (q (q (w 0xc2c445896505ee 0x6ee0768971012a 0x39340dd84b51349 0x169c5378ddf0d4a) (w 0x25cc32f8de912fe 0xbdc6d1896d09ae 0x25bc0768971012a 0xfe20ddcc310616)) (q (w 0x6ec039896b078e 0x368c4b684d712e6 0x25c404a82f7128e 0x235a0ddc30b01da) (w 0x3bfa0ddc1bb05f2 0x2d92185c5a91f22 0x3bfc5c188550dba 0x12d624d824a87f3))))) (q (q (q (q (w 0x12742228daf14f1 0x16143d38aaf0bbe 0x2a6c45888af0aea 0x195c49b86a51ebe) (w 0x38044bf871d0b4e 0x2544b3897712de 0x3b44b888d712d6 0x195c5378d2689af)) (q (w 0x3b44b88dbf10a6 0x14bc2d7809512da 0x25fc07689710376 0x2d5226bce0109ae) (w 0x12f44d2c49d07be 0x120c45c8a5709aa 0x25dc38e85a7060a 0x3b44b8809512ce))) (q (q (w 0xc16039888b12ca 0x47441884b5161d 0x369c35988cb0b3a 0x251c842830512fe) (w 0x25c446b891d05ee 0x25bc32b897301da 0x312c1238946860b 0x232c66c8a7106ba)) (q (w 0x259404a8da70d66 0x195c07689711116 0x6ec297896d0392 0x3b45b98970848f) (w 0x16bc04a871d0392 0x91c4bf80ed12e2 0x222c4b283670de2 0xc14378824712fe)))) (q (q (q (w 0x235c4b584d70bf6 0x160410841c997d2 0x12741f08bf8848f 0xbdc43d8946860b) (w 0x167c26a8b828907 0x12f6439842a896b 0x3b44b88f4114f1 0x25d45f4896b11ae)) (q (w 0x25dc24141c98392 0x2fa446b896b12ce 0x222c4b280ed12e2 0x7244b7852f12da) (w 0x22320e4c0950376 0x25c40dd81c90816 0x2564bd809501da 0x91a076c6ef05c9))) (q (q (w 0x19441d741bb8e3a 0x91e2c485e08393 0xebe11a8bb51e51 0x75a241c27d0fa9) (w 0xf0c491851b20f6 0x4fa26bc6612182 0x338c5f98873983e 0x223624e85de9117)) (q (w 0x33846a28df31115 0x20e07e80829117 0x162419782870bc1 0x96c130862c81fb) (w 0x235e51e8d128c5b 0x350248ec5751529 0x1a4210438b8716 0x248e79089828843)))))) (q (q (q (q (q (w 0x2a3a118c4930461 0x171c84b44938b8e 0x131432c8cb0928f 0xd0e1a1809492cb) (w 0x259e2e085c71b15 0x325a4b5cc7913ad 0x16a4587496d8a56 0x25c62c189e492df)) (q (w 0x1c341fb85330715 0x9961328bf08717 0x27924b9c5cb19cd 0x2524bac9f50fa6) (w 0xcc3e2497785da 0x19a41e384fb1672 0x9dc84f44fb8a8a 0x9de1c686d10db2))) (q (q (w 0x33921c6c1c118d1 0x4204634497b8b5e 0x169c3a4497f8d0a 0x387c36e8b728e93) (w 0x2c7456e4a718b4e 0x37d253cc72d0b92 0x17247824a8188c6 0x163c5924a8f8e12)) (q (w 0xfd42194a93866a 0x2a566cb8be487eb 0x1b9a173c2e70129 0x17145d646e7855a) (w 0x19641fb8dcc963b 0x2cb63308e5c964b 0x4bc6368dd11ae9 0x39da5b2c7110a66)))) (q (q (q (w 0x14fc5674be58b7e 0x7c405f827897d3 0x16042c4890483e3 0x2fe62c28ffa84f3) (w 0xb02618c03721b1 0x22b43c78b4d21da 0x13c2636cf5f1162 0x127472f4b5396a6)) (q (w 0x31e68e58fc915b2 0x31e4658c31b1f49 0x217c8288d4519ba 0x1e943d38ae90ffe) (w 0x31e6039813f0f3e 0x414450f91cb0fb5 0x2ba453787ff0d5e 0x1e743d2876f0946))) (q (q (w 0x1cc09f8e5f0f3e 0x42248b646af8b4e 0x1abc4fa4a1fa396 0x26ec63c89e50a5e) (w 0x14e44ba46af9442 0x23c435789d31866 0xbdc758896105f2 0x1a9401a80950c46)) (q (w 0x38045168653126e 0x39240a94c338bf6 0x2547008cd98c36 0x339632985fb006a) (w 0x154a2cac5950029 0xf4c1e5800b1666 0x1a4411a85950746 0x174c3808ce50d26))))) (q (q (q (q (w 0x17ec49b86b51b12 0x25480c81350ca6 0x31b44834595806a 0x20ec0db815302fa) (w 0x2e84342861b1e62 0x39ac38d856f1756 0xd7427a84f322ce 0x15c172855307ba)) (q (w 0x7d41fd84051c8a 0x1a942e987010b2a 0xbdc19486b51c02 0x4d432985fb126e) (w 0x5f601a80952032 0x136c5378f5f13ad 0x1cc470186fd1132 0x2c11a871d1666))) (q (q (w 0x574342869302a6 0x5f471f8d1d0f8a 0x362470086a50e02 0x17ec49b82f70d6a) (w 0xd404a90190ca6 0x8d43498cd882bb 0x3624700815d056e 0x25480c86530bf6)) (q (w 0x14bc271415d806a 0x1c0480c815d1256 0x57601a80950ca6 0x15240bece4911e5) (w 0x3d7a1fdcb2f012a 0x1a9417c88f31c42 0x17ec7008653126e 0x160401a80950652)))) (q (q (q (w 0x38040be8094880b 0x30cc2fd815d006a 0x14f472489f682fb 0x5741fd840502fa) (w 0x25461985fb1c02 0x21520aeceb1006a 0x446a0bec5db1e9a 0x1b6a0aec15d05ee)) (q (w 0xfee01a82f7232a 0x1a4415b8b330015 0x10167ff823503ae 0x74c30c913d040d) (w 0x154c5ea84050d26 0xd43808eb105f2 0x261c48f86531b12 0x26641fd89970e3a))) (q (q (w 0x174c17985fb1c02 0x17ec32989370d6a 0x261c1fd89970b02 0x1e9c80343fb85e6) (w 0x14bc4c48f5f1162 0x194c49b89490d4a 0x38044cc8e13132e 0xbe446c8eb10bf6)) (q (w 0x57417b898507f6 0xb8429243fb85e6 0x14e47a783f709be 0x136c27d42e18e02) (w 0x22ac5538f61130e 0x33b417089891ebe 0xfec0f3836d132e 0xbcc35a899905ee)))))))) (q (q (q (q (q (q (q (w 0x24dc35280351c02 0x5760ae86530bf6 0x1c741648a9f0e79 0x26144ea81e78652) (w 0xfee29a88c685c3 0x380a202c3d10015 0xb0c34284df8dbe 0x6dc3c788a30c36)) (q (w 0x13b44b488391612 0x280a271c329099e 0xfc4f444fb81de 0x15be1948cbe8aa7) (w 0x14bc4c589e9140a 0xbcc01a80950a82 0x446c27d85fb1c02 0x262c0f38a048b2b))) (q (q (w 0xca416441e7812a 0x32f480388f29077 0x1fbc53787a505b2 0x29bc09949378fce) (w 0x4ce41d87e7126e 0x27dc360c71d0d81 0x2a7c70141338266 0x4ce09980949077)) (q (w 0x26144cc91011311 0x4cc4a488d9130e 0x15b6398856c8267 0x4ca49bc0732345) (w 0x79c2a5854f0a6a 0x38fc68e8685036e 0x17ec70082f3006a 0x4ce2ca911b09f6)))) (q (q (q (w 0x79e30d8c31040d 0x14d42f486c91551 0x2c16e856c840f 0x3ab41ab84950c7e) (w 0x1c045e185f11552 0x1401a86530bf6 0x275c65f89e68adb 0x4fc60b82d88bd3)) (q (w 0xb66667879f1156 0x238c47990871165 0xb662f482d911aa 0x26644c485bb2321) (w 0xd5c0cd82d911b2 0x262216cc0950632 0x2edc46c898721ce 0x1ad428986d704f6))) (q (q (w 0x194c38d8731080a 0x318a1abc035012a 0x139416e844f14b6 0xb641ab8ab7062e) (w 0xeac88d8e010ada 0x3ff434280310a9e 0xf540028007056e 0x8d443e82070d22)) (q (w 0x362401a81e70d26 0x14d4329854b1b62 0x2392018c7010bf6 0x138c4f441e785f2) (w 0x262c2fd89d90ca6 0xeac17985950062 0x25488d84fb0266 0x1cc5e24207806a))))) (q (q (q (q (w 0x14e447289c7199e 0x2764194820705f2 0xeac01889551316 0xd404a85950266) (w 0x3abc88d84fb05e6 0x2842018c2f702ba 0x270a099c9eb21ba 0x3e243c1403d807a)) (q (w 0x81e26085f482bb 0x11e09f80470f3d 0xb0a16cc32d0fb5 0xca437286dd1076) (w 0xd5e26f82c2862f 0x137e482803f120d 0x275c271c4851389 0x2612272c3a513d6))) (q (q (w 0x144e4c68987090a 0x7042a7cae90591 0x165612d87c28adb 0x16046df879110a9) (w 0x1faa2f4c5a90652 0x355c1c4828304fa 0x1604552463f8b52 0x1fbc58487ed10ce)) (q (w 0x1d603a884a8ca7 0x179433986e31341 0x257438985751aa2 0x29043c888150f92) (w 0x7043fc87fb15d2 0x1214485473180e6 0x37bc44d47c39206 0x1cc7c98115161e)))) (q (q (q (w 0x212e2428a0e9077 0x21f62d78ab316a1 0x240a022c0450129 0x14444e94969a29e) (w 0x25be08e896e9343 0x280e2428c75138d 0x276252dc56d19a1 0x27e432b8a031732)) (q (w 0x2b245f04a038062 0xca489481e6953f 0x27a44ec803f0fa6 0xc44fc81c11406) (w 0x79e38089c7233e 0x153c039914113d1 0xca417c88e50382 0x12144ec80c109f6))) (q (q (w 0xc450189e913f2 0x3e6c0fc81e70816 0x79c17b895483cf 0xf44eb41e792ee) (w 0x138e27189ea807b 0x2e322a7c3671ab1 0xb2443387ef135a 0x163c0e08335160e)) (q (w 0x280e24289d4935b 0xca48944aa59422 0x2a9655289629553 0xbdc16f803d1546) (w 0xbb404a8ebd04e2 0x1c0432b8f2b0062 0x144c2b784e29547 0x254c2b789489567)))))) (q (q (q (q (q (w 0xbb404a8aa31566 0x9c401e82f705e6 0x1c0432b8f2b1d7a 0x1242724aa38062) (w 0x2a8c0774ab3812a 0xbdc75e82711566 0x1c04795803105f2 0x2522551c65705da)) (q (w 0x2a8c0f34ab78a26 0x253c4c98b809547 0x2b26194895312ae 0x61c4448ba91061) (w 0x114424286f10ed2 0x28470086b30d02 0x2540188701154a 0x4ca050c65705da))) (q (q (w 0x2b2427180a10ea2 0xf404a82f3156e 0xbe417b8ab301de 0x1c0432b8f2b05da) (w 0x400a099c1e70062 0x1a245c488bd0d4a 0xb841648a9f0d0a 0x12140e089cd1336)) (q (w 0x138c05087510266 0x2adc07783291592 0xbe4018803d1566 0xbb404a87011e56) (w 0xbdc179865703ce 0x380c3428b288143 0x2ba43c787f9114a 0x2ff2099c3290e3a)))) (q (q (q (w 0x2820c3c43d0f4a 0x79c75e81e704e2 0x22743f440a18cae 0x2cbc1d880950652) (w 0x235401888e70c9a 0x3cac17c836705ee 0x195c0f382ed0e02 0x3af41884271a1f2)) (q (w 0xb8413880ee85c3 0x79c3808f2b05f2 0x178c8ab42718cae 0x1acc37887670ed2) (w 0x195c38089171c02 0x9c45458eae85c3 0xbe405082e111e6 0x24e470d40a183ce))) (q (q (w 0x6cc0d8822d0466 0x1c0431182f30142 0x21945c640a19546 0x2afc3f541b1913e) (w 0x3efc1b2836114be 0x6ce2d3904d0652 0x3a042ed8a571239 0x1c742d38f5f1d0e)) (q (w 0x228c557889914de 0x3d7a0d9c1b30fba 0x26644c48f61114e 0x2cdc6d441e7a032) (w 0x12144f242718fd6 0x23e2170ca0f12c2 0x121448c914f21d2 0x3ed418c912e89c7))))) (q (q (q (q (w 0x2a9427185e39b12 0x138e2428919185e 0x255c6178c791549 0xde427189ab126a) (w 0x121447344e38a02 0x2adc05084e311aa 0xbcc17b8eaf0a5e 0x195c176809505f2)) (q (w 0x178c87444e38062 0x3964482892b0bc7 0x2544617807313ce 0x138c4958b2f13b6) (w 0x14bc55b80a105c2 0x25417982f71d5e 0xb86018865705da 0x30bc55285e312d1))) (q (q (w 0xb8449389c313a6 0x284018852f156e 0xbdc32b82ed012a 0x2712170c2f31d5e) (w 0x241a271c9d30092 0x238c0398e590bc6 0x254c4f589f717ba 0x2840188049185e)) (q (w 0xbdc32b82ed012a 0x193480e45e385f2 0x126c72f47dd80e6 0x1a943ee827b0dae) (w 0x25431185a70d5e 0x25840188a0f13ea 0x178c4cb84b905ee 0x1c046d882ed09c6)))) (q (q (q (w 0xb8475782f90cae 0x1d2357c0a105e6 0x1abc51686b31616 0x258425c89f500e6) (w 0xb846d884e30bc6 0x195c17680a10e02 0x38da170c2f905ee 0x13ac8e58d4b0fb6)) (q (w 0x29bc3ff885f20a2 0x1e943d38ae9154e 0x1b94155879f0f3a 0x12e647a813f0dbe) (w 0x1fbc50f91791fa5 0x1adc07644e38ffe 0x137c5b7851722d2 0x45454a85830e96))) (q (q (w 0x1e945848aaf0272 0x132469b8c1d09c6 0x19c02f806d1182 0x2f7461789f70972) (w 0xde44f589a313ae 0x12418883a5125e 0xb848cf853912ea 0x25405080310e02)) (q (w 0x3abc17b865705da 0x16b43f540ed85f2 0x16142ba85e515b2 0x1e443e5885f12ba) (w 0x1e7c3d187a715d2 0x193403986830652 0xc46039912c85c3 0x40644eb919f138a))))))) (q (q (q (q (q (q (w 0x254c7de8bdd0652 0xbdc05080310e02 0x12e6176809501da 0x25444e181c10621) (w 0x2adc194901913b6 0xc425c852f0a72 0xbcc75782f70142 0x12e6176809501da)) (q (w 0x1b7c37181b10e7d 0x19341d886530e26 0x160429c832911be 0x3ec447190f90382) (w 0xc425c88d511ce 0xbe475782f70142 0x6c6176809501da 0x25487c83291fe1))) (q (q (w 0xc447380ed05da 0x12e617c82f711aa 0x2ba455787f90c7d 0x236c0d884b90fde) (w 0xbe447582f711aa 0x25487c83290142 0x2a1a25cc0ed05da 0x239c87c84b90bd2)) (q (w 0x254050803111aa 0xbe475782f705da 0x3cb225cc1b101da 0x133c0f3804305c6) (w 0x169c3a885010b02 0x467c0d9894e8087 0x252c4ab89511292 0xc4380862312b6)))) (q (q (q (w 0x12e4021871d05ee 0x25417980ed0362 0x6ce32b80a105da 0x20fa0f3cae912b9) (w 0x1d412583dd0936 0x195c35988cb1062 0x12e40d8811d0b52 0xb8428842e38142)) (q (w 0x28940e0919f13aa 0x258c50889e7137e 0xc4380901905c6 0x3b417b82ed012a) (w 0x28425c81b1023a 0x2612171c657194a 0x1d440283dd1782 0x26644a486b31196))) (q (q (w 0x28432b8ca505c6 0x6c41798eaf05ee 0x16547ef40758972 0x1cc3268611148e) (w 0x264454181c114ae 0x10c0d98e63131a 0x47403a871d1c92 0x3b40d884b90b52)) (q (w 0xbb404a8eaf05e6 0xc605086570062 0x10e35a83fd15f9 0x39bc41380f909f1) (w 0x28680c804480eb 0x28e2076c2ed17d9 0x392447841b19602 0xb8e17c88f28367))))) (q (q (q (q (w 0xff601f8f610fa5 0x1a8a07ec55d01f9 0x3ec16a44b984aa 0xc1c56c42b5856a) (w 0x20c03c83a6860f 0x167c8ba4079828a 0x138e29784f689bf 0x361c1c3459589b2)) (q (w 0x17a6557878c8bc7 0x347a329cebf0015 0x1e7c3d28a510ffe 0x154c4ec4657865a) (w 0x1abe26d84f88aa7 0x1d3235acb6d1c05 0x1ca426d8e6b0596 0x253c1d889508597))) (q (q (w 0x1f7687f8dcc8e03 0x2582402c00b1d8d 0x27aa432c9492116 0x66c103488992d6) (w 0x262c29a8988840f 0x201600888049133 0x229e2cf85771cc1 0x232e4ba853913a5)) (q (w 0x245e2a2852f1389 0x245c4e1853913ad 0x24766c985da922f 0x232e465854513a5) (w 0x1a409f8c0115c9 0x24ae3568ef6924f 0xc6c5d24935893a 0x25ae80c89d69273)))) (q (q (q (w 0x1e3c43388a50d69 0x1ad619482c10fda 0x1e5252bc79f21e1 0x307c09e4a9f84f6) (w 0x2a9688a8e229547 0x1bfc3b5848d0ed9 0x3972246c5c50a6a 0x2c6413782250d46)) (q (w 0x1a8e2628dcf1762 0x31aa559cde912c5 0x47474a4ab78e06 0xc44ac83e3099e) (w 0x39541d24abf91aa 0x210c4578cbd01de 0xc44ac8501189e 0x81c83f4ac9929e))) (q (q (w 0x203e29a880f192e 0x2bf645b8c1721d5 0x2582580c5c920fd 0xc6434287390e9e) (w 0x29044c984f10c5e 0x3bea583c647154e 0x2bea585c199054a 0x372404a4afb8a5a)) (q (w 0x13e48b985569633 0x2cce2e085ee9653 0x2caa5b6c6591ddd 0x15741434b2b8d4a) (w 0x2e060858fac8abb 0x2d642b08de71601 0xb0a580c7091232 0x16424780950552)))))) (q (q (q (q (q (w 0x2e261bf835d05da 0x2ea64ac803112bd 0x1b325d8c54b12bd 0x1172366c547078e) (w 0x32bc04a445d8cb2 0x4360868094976f 0x252439a88650652 0x2a3c74b907e9783)) (q (w 0x203e0cd880e97ab 0x2fb66498c9520fd 0x41fa600cccf0f3d 0x30be2e28b5919be) (w 0x30c6347916720e5 0x30ce35d8ee10ed1 0x2522631c2f911a9 0x25dc4a882f32032))) (q (q (w 0x17a62f485da98d7 0x1e3c78d8b890711 0x3d545d74b899002 0x1d6c57e8bf302e2) (w 0x2e2440d885f0902 0xc2440e83dd0462 0x2c541d58d5f1c82 0x39bc2ca88f922b2)) (q (w 0x23542f485750b12 0x2f0417682f9012a 0x13e44a7859d12ae 0x467c7f786450cbe) (w 0x31ac5cc852f09b2 0xc448c895b1296 0x115c22382f31292 0x12d20b8c9610e06)))) (q (q (q (w 0x169444642ed8aea 0xaac12e8cb68613 0x15d478d83890dca 0x29343ff82c30472) (w 0x1e743d28ae90f0a 0x30ac240c3290f3e 0xc44ac895b1296 0x17a6179894908ae)) (q (w 0x167c2d2823d060d 0x370c590816304ba 0x21543d983850712 0x16243c2878d0ff2) (w 0x17a4631423d8652 0x5c44b0897712a6 0x160417980ec82e3 0xc1e4a880ed92c2))) (q (q (w 0x17a64a985811251 0x23e443280fd1b85 0x28c45ec809501fe 0x200452688551146) (w 0x20e44178aa71612 0x252c267858107fa 0x2524018895912c2 0x117c0b340fd85e6)) (q (w 0x1e3442a87b30bc2 0x23e42c4823d0f0a 0x254456a8bc10202 0x25844ad894b01fa) (w 0x258a07ec2f31292 0x3a5c83f85c91c92 0x13644ce8eb70256 0x367a11ec95115aa))))) (q (q (q (q (w 0x172c1ff43fd8b02 0xff44b18a8f20fe 0x3d4432881d0256 0x2f6404a810301fe) (w 0x1c0c29e823d0b02 0x25244b080fd12a6 0x6c207ac17105e6 0x25247a483670b5e)) (q (w 0x207207ec2f31782 0x136407181311cde 0x258c5ea80ed12a2 0x3b44a884d901fa) (w 0x3b60b889610e06 0x4742d48f7512ed 0x17a44a88bc112a6 0x16143c240fd85e6))) (q (q (w 0x31aa07fc79f0902 0x235407e80ed0a5e 0x3032076c96101ea 0xc1a07ac44f0b92) (w 0x2d9a076c0ed1b66 0x3dd207ec71f0aea 0x47417989490652 0x254c4bb8c630b52)) (q (w 0x309a081c96101da 0x1b7c5d24171954e 0x3afa0d8c3271742 0x252082c543020a) (w 0x73c04a423d8696 0x41e0838094839f 0x44216ac2d50129 0x42404a4111857a)))) (q (q (q (w 0x3ee07d80948213 0x252167c2cf0129 0xb4404a410f821e 0xbae175809485a3) (w 0x252158c2b10129 0xcf404a42b38566 0x7360e68094860f 0x2520e8c1d10129)) (q (w 0xaf418041d583aa 0x75e15e81d68603 0x2520eec2bd03b9 0xb4c04a42cd859a) (w 0xcf61a7809485a7 0xd6219fc33f0129 0x33ac04a434b857a 0xd666dc8094869f))) (q (q (w 0x2521feca730129 0x3b6404a43ff9c86 0xd5615e83548903 0x2522f4c2bd1e0d) (w 0x85c04a434d869a 0x20be15e8f2e842f 0x252494c2bd1fad 0x423404a4a73a23a)) (q (w 0x1e1e15e878695ab 0x25257ec2bd2309 0x8bc04a4b89982a 0x2e866748094845f) (w 0x19ea3e2c2bd0f89 0xaf4024467b857a 0x2ebe15e91b88093 0x2521a3c2bd068d))))))))) (q (q (q (q (q (q (q (q (w 0xaf45e146318c62 0x2f5678880949787 0x252606c2bd2209 0xaf483a4c159992) (w 0xd601a8094984f 0x135a53dc2bd14f5 0x359c04a44d7857a 0xad615a809498d7)) (q (w 0x252636cfe10129 0xaf436640958596 0xee458b8ae4857b 0x7c00e8c048597) (w 0x278c01889dc8d9b 0x2a41e1847495cb 0x31e60dc82c8962f 0x329632f90711939))) (q (q (w 0x32be572803f13d9 0xace159830705a9 0x17d2183c19d1221 0x2c42998c97219e) (w 0x14ac26c8c568163 0x32de3848d76992f 0x457a16cc31f05b1 0x170473d4cc99cf2)) (q (w 0x366c3b78e3a99b3 0x161c2bb832b1ea6 0x29343d0815c99cb 0x40aa673c7f70ff6) (w 0x2fcc673838523ae 0x161c2bb85a70fc6 0x40cc1f6883699d3 0x472c69283610faa)))) (q (q (q (w 0x147c3b7838523ae 0x336a674c5a719d2 0x29bc42f83371f56 0x475c3ce87a70ede) (w 0x3e048724cdba396 0x2f841c28d1306ba 0x283406083190816 0x26dc50e8f0d151a)) (q (w 0x15dc280855103f2 0x28a42ed85df1f56 0x2c3442f8a2b1b86 0x1e0c3ce87a719b6) (w 0xfb44db8a1d19ce 0x339e36e8f3e99b7 0x33ae5378a4d1c39 0xd5e5748a5106ad))) (q (q (w 0x2d94560c4d91581 0x45445154b658026 0x2c2df8a9699db 0x136438881570a66) (w 0x12bc4dc41579582 0x14cc26c85d502ae 0x11841dd415796ca 0x200e38e88028777)) (q (w 0x1c2439685c90ecd 0x16142ba8d788ecf 0x1c7439f873d12f2 0x40247648f989583) (w 0x2fca5b2c1570e9e 0xfc3e94cff9f56 0x2ba45538b948fa7 0x1a443308618972b))))) (q (q (q (q (w 0x3ed44fb4d1d8786 0x29bc5288ac09a3f 0x1a2a560c7f70ff2 0xca439f8e0308ce) (w 0x205455782708d17 0x21fc345889f1146 0x472c50f8d4f0fb6 0x1cc18881b91582)) (q (w 0x9c632583290e3a 0x1b42188c3b11359 0x1b6a345cc4304da 0x475c4414427884e) (w 0x240239fc3852396 0x3dc7058d5d0a8e 0xaf633082bc90ff 0x220e19a85890f09))) (q (q (w 0x10e423684891009 0x151c1e38667155a 0x382c6ae84db0dee 0x120415e887f01ee) (w 0x34436b40f7a176 0x431c08842bd8be6 0x13dc27f86f709ba 0x10e633080f7078e)) (q (w 0x34740408ed10021 0x1bdc26d85e9074e 0x382c27b8ac51abe 0x20621c8661078e) (w 0xfd600884b107e9 0x305470583a709ed 0x477221cc3c70102 0xff21fac3f50976)))) (q (q (q (w 0x10e21feca730dee 0x2041fe83c707ea 0x136c72b40818cc2 0x169c18140818102) (w 0x23bc60c8f5287eb 0xff650088c912be 0x201221cc8310ed1 0xb92236c4dd09b6)) (q (w 0x13e21b804f009a 0x188202bc05716ad 0x2fba240c69303a2 0x2cac52a46678dd6) (w 0x13a43fc71d1536 0x3394674404f80ae 0x20c47f38152913f 0x44ec458415386ba))) (q (q (w 0x20c45158f8f1472 0x2a1c705804f06ba 0x14fc50084e70816 0x27cc1e390d10902) (w 0x1be404085450a5a 0x228a480c6611672 0xc643a188a39ed2 0x2c644dc82b50e87)) (q (w 0x1d0c16a42b58dee 0x14b44f982b5021e 0x2c6431086850df2 0x14fc2a28a011202) (w 0x2ce437b83c70102 0x1e9c7a942b58cc2 0x2a1c2d385df10be 0x10e451582e912be)))))) (q (q (q (q (q (w 0x126c26486c91192 0x2ce431086f1056a 0x382c273840b21a2 0x15144f9853f1402) (w 0x198424080810a5a 0xb9c4ca42b5878e 0x24442c483fc8e87 0x11b47b38a01021a)) (q (w 0x126c26484bb0962 0x2042a2853f01ee 0x29521fec2b5039a 0x2f52480c71d0b4e) (w 0x29444808a2b1b96 0x27ca4d6c9f310aa 0x1514500852d1dfe 0x26b252ac0810a7e))) (q (q (w 0x1c2c02789b909ba 0x24045378a2b02a6 0xac42738a5510a6 0x27cc1fe86190d0a) (w 0x120415a81d50a5a 0x280470583c70cc2 0x54e040853f0a8a 0x26e402788312195)) (q (w 0x3d9c37684cd09ba 0x54c2c48911021a 0x2804273840b150e 0x27cc1fe82b10a7e) (w 0xad40ea85450a5a 0xf1c33080810902 0x2042a287431c16 0x240633086ce82a7)))) (q (q (q (w 0x8d42b380eb1fc5 0x1b64375826f1cb6 0x13c4dc82cd1202 0x1204040854501ee) (w 0xac401a81d5078e 0x54c375860f05ce 0x198415a81cd07fa 0x9ec66040eb9c16)) (q (w 0x3ac4188a2b0db2 0x54c30782e71506 0x139c2058e0b07fa 0x1984240852d13e6) (w 0x2042a282b5078e 0x54e2d489f281d7 0x151429f8a010a5a 0xb4c3a642b58102))) (q (q (w 0x186437886f71ece 0x3ac514868f209e 0x2042a28661078e 0x1a144518d2081d7) (w 0x47843bc90ae859b 0x2fc43ec81d7149a 0xccc150885304ce 0x176c5b98a9b0646)) (q (w 0x28744db8d9d10fe 0x342c2d3871d036e 0x11b2133c92108ee 0xf1c7b38fa91a3a) (w 0x27cc15a919087fb 0xca42a28a870a5a 0x2042738a8301d6 0xd7410742b58816))))) (q (q (q (q (w 0x1fe46068ceb070a 0x2ba43a68a330066 0x28ac3788fa90fce 0x1a3c786861921fa) (w 0xf1c54182b51452 0x27cc273840b0cc2 0x3ac040852d0a8a 0x42748e6420f836e)) (q (w 0x183e177820e8acf 0x21fe027849b1469 0x9de43f837304ed 0x4746638cf90271) (w 0x21fe1ae83731456 0x1bac78782771371 0x18e434986190df2 0xf1c330860f03ae))) (q (q (w 0x14b44f980eb041e 0x102c543853f1402 0x9de040854509ce 0x29ec5d781f705c9) (w 0x1bac37c887f04ee 0x89431c86930c32 0x2a1c2f481d71ece 0x14b44f984e70816)) (q (w 0x198410785671452 0x183c07580f7078e 0x1b0a13bc0810a8a 0x21145f987a70ef2) (w 0x99c5a485750b0a 0xf7470681611456 0x11dc2588e7d086e 0x1bb426684db1a3a)))) (q (q (q (w 0xa47b38fa907fa 0x1400c803303a6 0x28a4307895f04ee 0x382c0db820f0ace) (w 0x102c5438661078e 0x280450e89b709ce 0x14b42a289f30a7e 0x13a00cc0eb0102)) (q (w 0xc0a019c7690d92 0x13c24d84c92296 0x416c35d897c809f 0x3674515836f0ed2) (w 0x38c4888589066a 0x28aa071c37d01f2 0x9c6ce84372122 0x29ec0888589066a))) (q (q (w 0xca013c9f31222 0xdc4027403386de 0x26e40198a2b0b4e 0x27cc07180270216) (w 0xdbc3b4402792be 0x232403683f51456 0x9c24d84c90d92 0x139c2058a871c16)) (q (w 0x14b44f9853f1402 0x413c514865521a2 0x188434986f90de2 0x198400c8b391f52) (w 0x257c07580f7078e 0x1112013c0810a8a 0x3fc41e8a311b5e 0xd5c18b85750b0a))))))) (q (q (q (q (q (q (w 0x9c54182cd0652 0x139c2058a8712be 0x14fc5008a1d136e 0x285c075852d13e6) (w 0x15148278a290caa 0x6431086850102 0x28a2013c3c70cc2 0x2042a2904f056a)) (q (w 0x9a00cc3c70032 0x2d7200cc01905de 0x36bc3c087a30f96 0x7ec80b82c4804f) (w 0x13e081895e8067 0x127c066408192aa 0x16f42c940bb8176 0x73c16a40cd8b6a))) (q (q (w 0x74416a40e3847a 0x3de2d78cf481d7 0x467a0e7cb0112c5 0x257a0fdc95f0e06) (w 0x453c47c420f9b66 0xbcc4a48b8107fe 0x346a107c20f12be 0xffc4ce881d175e)) (q (w 0xc475290091702 0x99e4af852f09b2 0x99c4aa820f039d 0x83e4af8703233e) (w 0x174c2e781311d2d 0x1364381820f1d6e 0x257c29788910ea2 0x5cc1a3426783f6)))) (q (q (q (w 0x2d945f682cf0282 0x224427c826712aa 0x344af852f09b2 0x360e781fb041e) (w 0x2acc0da82df0919 0x25540ab852f12c6 0x73e4af800d01da 0x7ee4af891911f5)) (q (w 0x13e451c8bc11ac5 0x25240fd859d06ce 0x258429784d905e6 0x364af81cf001a) (w 0x2b2444d86451565 0x126c26583e3182e 0x4747c385eb129e 0xbcc4a4803112b2))) (q (q (w 0x257c2a0800d12a6 0x15820e7c95f18c6 0x467c06041fb8dfe 0x40c00689532236) (w 0x1c144af81cf12aa 0x446c4af41cf92be 0x99e69180c0841f 0x257c0068953041e)) (q (w 0x23e41038c1684ef 0x19a44a7918b0a06 0xc44ac89491296 0x25dc4ab89610b3a) (w 0x1d443828f2b0a82 0x171c2e0907f05e6 0x9dc0818955023a 0x344a981cf12be))))) (q (q (q (q (w 0x258a0e7c2c711aa 0x25dc19481cf197e 0x344a982f31292 0x364af827712c2) (w 0x9dc081901312a9 0x2552006c00d12be 0x443a076c21301da 0x28bc4a781cf8e0a)) (q (w 0x40c4a98955099e 0x2d344af911b01da 0x258213bc00d12a2 0x83c13b88ad16c6) (w 0x1a6c83f420f97ce 0xe9453485cb0b92 0x24644af810303f6 0x9de1078963001a))) (q (q (w 0x9dc4aa821312bd 0x253c1638abe856b 0x257c166c6ff221e 0x9dc4aa82b512a6) (w 0x344a8820f12c6 0x6dc602420f9752 0x9de30c861b0756 0x14d455b8b85080d)) (q (w 0x446c07642b58e06 0xbbe56f8a7481db 0xc5e2da85bd0889 0x96e683825b2059) (w 0x35d2076c0ed12bd 0x181a1e3c42908ea 0xb344a943f5843e 0x257c081895512a2)))) (q (q (q (w 0xb3600680ed074a 0x254c16685bb12c5 0x1f4a076c20f01da 0x113c15a420f9892) (w 0x1fe48ef42b58062 0x25444bb8327172a 0xd9c1798949001a 0x2542166c2f31292)) (q (w 0x257c4a9800d157e 0x222a1fec94f058e 0x10a63d383ff955e 0x329a24fc97712bd) (w 0x15722b3c4f108b2 0x3d322aec47b0652 0xca46908bf70c02 0x257a2c9ca510b02))) (q (q (w 0xb6418b45b598ea 0x40c79a8a8c862f 0x18ca2f4c95f1232 0x17e449846019a8a) (w 0x3b44ab803112b2 0x1c044bb800d12a2 0x3b44ab8647001a 0xc44ac85b5129e)) (q (w 0x3514686460f92be 0x21544378d2b19ba 0x344a8894b160e 0x3b44ab86470bf2) (w 0x258c01889590e6a 0x235430084ec8c67 0x2c345848aaf05f2 0x18cc317886110d2)))))) (q (q (q (q (q (w 0x183c24f81c7038a 0x2544380894b12b6 0x191c2fc804f001a 0x16d44a780ed12ae) (w 0x17a44af803112b2 0x204c583849e809f 0x257c0188959009e 0x16d4380894f12a2)) (q (w 0x13e0768957001a 0x3b44ab86471751 0xad45f641c7929e 0x13c4aa85350b6a) (w 0x25445838a56893f 0x255c0068701129e 0x65c46a897701da 0x255440788b7093e))) (q (q (w 0x13e4af85b5009e 0x2ea2064c0c90711 0x1ce4278404f809e 0x19a422886a2893f) (w 0x17aa276d07f0062 0x131422586a30b82 0x3b400684ec8b6b 0x17ac74d85d089db)) (q (w 0x19a42da84ed088e 0xe940768bb1098a 0x13c006895f0062 0x13b402783fc89db) (w 0x3402783a50102 0xb1c89088d4809f 0x25443e9858f099e 0x20602788f9001a)))) (q (q (q (w 0x23e4163c32722a5 0x2a4c53a43a5809e 0x2c2427786e50dba 0x21944bb83fd8f1a) (w 0x13c47c895112c2 0x3438082f31292 0x258a276c0ed12ae 0x23e42768c2f059a)) (q (w 0x254c15a8535009e 0x343c1c442cd8102 0x302c3ff862f1bb2 0x1e8c3d28a41161a) (w 0x4fc18c879f0f3a 0x25da276c5f9008e 0x305c26585eb074a 0xbcc4a4894b09da))) (q (q (w 0x3b44ab8701129e 0x258c2c6857b038e 0xb342c78961185e 0x13c47c800d12a2) (w 0x2044a982b50a6a 0xbe446a803112b2 0x9046708d0c859b 0x219c42a862f1e8a)) (q (w 0x2be441a8aa70946 0x160c39a83051c96 0x71c16689550206 0x25444a5894f0e02) (w 0x17e402788f9001a 0x3b44ab803112b2 0x257c040895318ea 0x13e8be8550801b))))) (q (q (q (q (w 0x12d2040c5bf1241 0x23406040ed8aee 0x1dfc50f408b8116 0x1f943eb41039a4a) (w 0xe2a0e3cbf3095a 0x14cc69d42cd8cb2 0xba6174800c860b 0xe2e3f58df31f99)) (q (w 0x244a1d2c6470c5d 0x1ec213cc27912e2 0x38f225ac4cf0652 0x2f12276c68f0cbe) (w 0x446c27244ef972a 0x25dc79587190a96 0x1e1a272c2f70e0a 0x24a409b81151956))) (q (q (w 0xa2446084cb03ca 0x1f1c3b9879503be 0x46dc18c856d0f3e 0x1cc2a08dd512ee) (w 0x19a44f589c51112 0x344c484e50cbe 0x24bc17b87050056 0x347a272cb0511c6)) (q (w 0x3964483892f1e6a 0x19a44e2807313d6 0x2c14471865f008a 0x347a2dac4e513d2) (w 0x27a402285b5151a 0x2c14471865f09ca 0x1a146cc86048b6b 0x16d418c85e98e9e)))) (q (q (q (w 0x27142fc8fbd00e6 0x197c33489eb008a 0x27a401889ed0c8a 0x2c1447181f909ca) (w 0x238c03985e88b6b 0x27b432485f9160a 0x362a2f4c1c10062 0x43a4394829521de)) (q (w 0x2304575892f0e96 0x17a42da89c51ea6 0x238c18c8327120e 0x27b43248d7f160a) (w 0x6b441745e98062 0xc46ff84ed194a 0x18042f489ea8c03 0x17a60fc85b50632))) (q (q (w 0x882033c0672259 0x27b430089eb1f7a 0x17a40fc85b50062 0x1f3c5ae81028443) (w 0xef2300c8010f4e 0x15fc5788c7d1066 0xa0c10181fd100e 0xab407084d306c2)) (q (w 0xe141c48a1f19ba 0x1cc02f80670206 0x2c243f38b0d225a 0x4e457487f9155e) (w 0x17e16487ef0f4a 0x39cc17283ab12f9 0x2dbc11a8907056e 0x27dc56991371886)))))))) (q (q (q (q (q (q (w 0x45428b8d3700be 0x271448b81390992 0x1cc3d28b091182 0xb2489687ef00da) (w 0x27b449789a313de 0x238c27289e90062 0x2c140fc85b52036 0x3ef2070c2210bd2)) (q (w 0x25dc0fc80e12236 0x7f617b800c81c3 0x32070cbdd01c2 0x33ec3ac420385ea) (w 0xbd60cf8ad08443 0x321deca6f1005 0x73400642a18542 0x270c2c18902839b))) (q (q (w 0x49c09589b889cb 0x4ae2d489d8824f 0x3228bcb2f13c5 0x2cd43ca45b58cd6) (w 0x1a4c36a45e98382 0x18241028bbc8c1f 0x18be32890550d66 0xe241b082830fb5)) (q (w 0x18ce8e59011070a 0x39e231cc29d04ad 0x14fc6af46558a7e 0x24f478f8ede8d37) (w 0x5e0928129002e 0x49605684bf1af5 0x3baa094c6631555 0x3a4426c8447080e)))) (q (q (q (w 0xc410983d907ae 0xe8c63a89408d47 0x1b2610989b88d87 0xe8c39a86a31371) (w 0xd1c16746a38d86 0x2b8464a817314ee 0x14ac3518943236e 0x1b0c36483d907ae)) (q (w 0xbdc4a043478746 0x204a361c0c10d47 0x343328e830ada 0x234c428891f12ee) (w 0x250401882f305ee 0x1b0c415881f0756 0x21341e083cd1046 0x26e2361c3a3068e))) (q (q (w 0x19a480d46c985e6 0x1b0c1eb853f1282 0xe8c4a090130746 0x197c37f8f2a8d87) (w 0x18d40e783d48e03 0xe8c36189410cbe 0xa9c068843a8c6b 0xbdc36c84090bea)) (q (w 0x19a4223847105e6 0xf641ed84c50a96 0x1b0c4a080310c6a 0xe8c1168227068e) (w 0x89e80c897681a3 0x1b3c3628a691056 0x19a40688885045a 0xe8c179891f0062))))) (q (q (q (q (w 0x111c1ec84bb104a 0xd1e4dc83db08e2 0x1e3c48f8e830591 0x2dc40e0886b05e6) (w 0xeac17b800d008a 0x214440f80d1110a 0xe8c4a083470062 0x1b543e38a9e8813)) (q (w 0x34362889d00e6 0x19ac2238319059e 0x45646f884f91d32 0x311475d882307ae) (w 0xeac204894318ea 0xc426c881f045a 0xd1c1d189410a5e 0x19240fe422d909a))) (q (q (w 0xc4428822d0813 0x234c40f83a31282 0x234c1d1422d8746 0x3e9c300886a8977) (w 0x211c4bb81c116e2 0xc42a28e9b10a2 0x1fd4364891f1282 0x207c1d183ab0732)) (q (w 0xd1e11684bb068e 0x204c5208b7112ed 0xeac01888510cca 0x26e425d822d103e) (w 0x25040fe83471046 0x1024428422d8746 0x26e4116881f0062 0xbcc113891e845b)))) (q (q (q (w 0x22844094227904a 0x213455086650e36 0x25146f48b9909e6 0xbcc382891f04e2) (w 0x22141d583990fea 0x214446985ff01a2 0x1a145ff882b0062 0x354c1d4865f0c36)) (q (w 0x8b41d18e0b1046 0x89c4bb82f7001a 0xea432f8bff1056 0x34444283a31aa6) (w 0xdcc71340d1845a 0x8b63888f02844f 0x26e2068c0d11371 0x2502138c0d10b2a))) (q (q (w 0x2bfc42680c11a46 0x4292060c27101a2 0x2bfc40f8823090a 0x31d44dc427181a2) (w 0x1f4c4268271068f 0x20ac00680c1104a 0xbe44dc40c18d46 0x11244bb892084e3)) (q (w 0xe8e060844d08a6 0xe8c17b87c504cd 0x113406883a91242 0x20ac060844908a6) (w 0x213427189b884cf 0x34406083a704ce 0xbde336800c84cf 0x114c18683472255)))))) (q (q (q (q (q (w 0x30422684491056 0xec4301430d84ce 0x248424281fc868f 0x304226844908a6) (w 0x99e1338825061a 0x32094c1290f89 0x99c40f42ff85fe 0x3441d489210252)) (q (w 0x1134224882b08a6 0x2012094c9770182 0x4c0604267802a 0xc362e289668183) (w 0x3fba1d1cc550fa5 0x6bc6d044098062 0x5561198154835f 0x194a041c1950105))) (q (q (w 0x111c5d942338216 0x113629f8c868893 0x2c2a07ac70901e9 0xdd46f244538986) (w 0x12ee6df87d286eb 0x383a271c64d0bc9 0x1c2c21c44e189c2 0x13ce33a8a0a8873)) (q (w 0x3a2a0c2c1850fa5 0x3a407345e582ae 0x3a633a8d7881cf 0x2692079c53b01e5) (w 0x98412d46358b4a 0xd5e194835684b7 0x1f4a329c0072019 0x65403c466b8e92)))) (q (q (q (w 0xaf626582bc80f3 0xff21e3c425078d 0xa5c00643fd866a 0xa6614c800c852f) (w 0x32212c6630019 0xa8c006465b8cb6 0xa3e147800c8547 0x32047c08f0019)) (q (w 0x854006407b80f6 0x7a60f4800c842b 0x320f5c1eb0019 0x72c00641ef83de) (w 0x226044800c8397 0x320f6c1ed0019 0x7e40fb400d8436 0x76e0fc81da83ef))) (q (q (w 0x7720ebc1f903ad 0x7e404941dd83f2 0x86e0fc82a68127 0xc02048c1f90121) (w 0xca407f41f983f2 0x4a609489b881ff 0x2fcc153c57519a5 0x187412881d68603)) (q (w 0x1c1c6fe46638c32 0x19d60df8a888cdb 0x221455e8133108d 0xbcc33488272032) (w 0x1a8e4dc88230252 0xca4361c6c9104d 0x70424286a30592 0x197c33146a38252))))) (q (q (q (q (w 0x1a8c40f89b90cc7 0x264a351c3a901a2 0x2a9c1d883a5093e 0xbcc41343a59482) (w 0x26e435181fc893f 0x1a8c5cc88248d47 0x1cc81d849e8d47 0x70435186691046)) (q (w 0x4a40fe8663103e 0x9c442e83a901a2 0x1a8e60f8b8e893f 0x8341048d4d0519) (w 0x1ce624f89b8851b 0x3a723a4c1c1126d 0x1d6c80b8bdb0e42 0x17e4409883d1dea))) (q (q (w 0x17a414183e30d42 0x208c40f80730ada 0x467c322865f0b6a 0x214437684cd0e32) (w 0x1fd41cc8031173e 0x4a41948739109a 0x9c442e86c9104e 0x26e2364c9b901a2)) (q (w 0x1ad2364c6c90a82 0x18d422290170d0e 0x1cc17686830d42 0x19243bc802707c6) (w 0x9e19481c100ce 0x1fe43cf90330205 0x3a6c2b688470d43 0x9c3bc88230a8a)))) (q (w 0x7f4331881f0382 0x1fd41cc803110a2 0x1ce442683a901a2 0x1b0c194827110ba) (w 0x26e409486c9110a 0x4f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,8560081975006121230376),(8,119860593524871),(10,119860593524883),(11,68008054787536537946587164),(12,15369674953),(18,15680038727219794739205),(19,959346993972412469),(21,16980385985),(24,2040039),(25,51177428028172845508226540979454287876),(26,15504023604),(30,9187505487084370067540),(31,16979255381),(32,1288081174635429895),(33,1044962121573064870),(34,8412152194057900466201),(35,626454483229301984297926991880),(36,1139537709519003701),(39,9335169517714041733273),(42,9076770979996205637767),(43,1107994922492248199),(47,1416241616946047097328129009699623623763197977),(49,138001461330070),(51,2213848002167801323525),(58,65289853518026861104382016),(59,178283314408939000453610389508),(60,4381522934052627903213456376086673),(61,79723788034088),(64,9150598493086072553676),(65,7969700589106730508421),(68,110510113595432),(69,76472970765273749857050711),(71,110511187370024),(72,7379382251952721133609),(73,900803498022608937),(74,5132058767558347808823805551616052),(79,1207024624592855044),(80,564538440425052069116923682841),(88,1117016417076060320),(92,8302007728896847519828),(93,10035384600601873711112),(96,89619191332988),(100,11806281034482084618249),(101,123709554925713),(102,2576128491969815615465634470051868),(104,108311694327940),(105,467994533489602041545992814728),(106,255041944922882352690147565590),(112,139104932773974),(113,6567820099297731452980),(114,102265387180181),(115,74357276821028091041325203),(116,32946918338680239438708780),(117,8449455560357066211380),(118,436899197473046557),(119,138555177050236),(121,532374972757682964120619630737),(122,9408875425917187055816),(123,210015244525627),(125,117107988783156),(126,563003286044237884),(127,5699666615676275420161756730236981),(129,435607955214782188190436114303638191620102),(130,1013427027905290373),(131,117108257234996),(132,86321663090740),(134,117108525670452),(135,117107988668468),(136,5756068780064155664437),(137,140202833830081),(145,14648255077280830267396),(146,1013422629254963357),(147,1117010915356762244),(148,80273342496892),(149,1008922871139590228),(153,765117070277842784901568929845),(169,136353803935839),(170,986394433817002141),(171,123709488275657),(174,983027764680769056539849072665),(176,9408947485158948569250),(178,2693517401725944012825),(180,8043501078399339872396),(183,14905446628856040898589),(184,15385021453372368724041),(190,37782510954696407897251876),(194,3800421139085892427805),(195,129665854415811062430990361),(211,6247244621162532862840330510188548),(212,563003285440004149),(213,1040449724912705683),(214,1144041864137384101),(215,1139536613296578748),(216,4612122903329531928605),(217,76167935017930529062690840),(218,1148541614467752086),(221,572025878663045185),(225,3837377657284981891077),(227,29961965646353113882593929260879361990813391798288),(228,1148544913941995682),(229,125905692565544),(230,125905154768936),(231,136904567431369),(232,125905692565556),(234,125905155432500),(235,774709854475821097),(236,436896997912944662),(237,1026915284114505769),(238,1026911433608568873),(242,1013428677374091409),(243,1878069768050090020),(244,11745419304),(245,127005338427432),(246,11208286248),(247,15503515688),(248,8781505959783715446919),(251,1035923583015108649),(252,1116998270905131049),(253,1148557009912316066),(254,2039848),(255,9150584978438899777668),(257,1253416),(258,1148544911525945506),(259,1013428677172764817),(263,47834460495901),(264,572024229395660865),(265,136904567431383),(266,15637733416),(267,139102516387892),(268,900803498021822473),(269,7084346957107567919145),(271,17614096561584327188257083269163991089),(272,4686022485557972779030),(273,307041168527758110209454997532),(275,1148524020469309585),(277,9408979023550479835298),(278,968371787560828991),(279,16980074548),(280,126457260597391),(281,8043753310768690602117),(282,102266259734690),(284,1441321209911746605),(286,103915459944500),(289,97020982920442816758251573),(291,1585335794821365789),(293,130857454665901),(297,851282595832676493),(301,115465624213968196416708655),(305,108210667240147478123126831),(306,4095636594410358407207),(307,119860929085644),(308,126941269622481847775969294),(309,631425288912419899384035377314),(310,105016045478050),(312,84122438516868),(314,1040457423105220809),(315,841892322710077077191563845685),(316,1135023664799686749),(320,40878426359450087458611458900663386260),(322,14610298719827592028177),(323,63144820480369490933441471402446692412),(326,34714633822169376530274928229000724087436835160072),(327,11879702568),(328,8560302678328783478946),(331,97318390079528),(332,11879686184),(333,1720444883154198590),(336,12953460776),(337,11879456808),(339,193522435891291),(343,129757876101284),(344,1466420),(345,842263300809064500),(346,1121520016971981000),(349,7748474768760792842387),(350,71939646569752613572714633),(351,27807507699143586621923340),(355,1004372540254494749),(357,12545173134338767101957),(358,8781690634309627207881),(359,12684795956),(360,11074183220),(361,103914923008052),(362,846774597487591476),(363,1139537164662710374),(364,15089999660526313381934),(368,3133424859191332728320037192133794054908706841),(369,139654687866904),(371,1581108),(372,426024),(373,1253428),(374,563003285842878534),(375,841892323337252785723164499997),(378,123708548259985),(379,15638011944),(381,139654620258367),(382,257522056057354327554863267881),(383,16711688232),(384,980554901198310718406918766658),(385,436900846270357512),(386,8302034750497564631185),(387,1117016415599337500),(388,1585320400987480137),(389,436899747228860438),(390,1148541615004549206),(392,37782658488106155097006109),(393,1108009767241474203),(394,693278460969264193416408145945),(395,2576175536713622932381563565350958),(411,1585336894333083677),(413,76473265890690621108625570),(414,139100905775156),(415,1139514621251829812),(417,139101174472756),(419,126039851215756280784822325),(421,1135011021691519029),(422,16979959860),(423,972894631594532916),(425,99139628415836901037383705),(426,1135012671898640437),(427,1878069771338522677),(428,139101979516980),(429,1040449725517078681),(438,127008962617545),(439,1148524020670759074),(440,106115691282594),(442,1148555360443310255),(444,876630),(453,58488567378209362450430675359273173036),(454,11363757354887399415837),(455,267426484283635804529978843172),(456,1581096),(457,572024229194113084),(463,1540300898059345987),(465,186922815889437),(466,126035128844769811512238133),(467,950348591616016516),(468,124804368744580),(471,77077544414123639885365410),(477,11953909040713455673348),(478,8376949640860850606226244760977452),(479,446467747392665424327541270107945043017732),(482,7969916788280344584325),(483,584378126515440842473337012364),(484,8523364153085176357026),(490,954875284611965060),(491,1026932878649892996),(492,1026937276696404100),(493,1026937276964839556),(502,51682885181459),(503,53174799220554466331840348733311361049),(505,29319587400947447055491097),(506,435582200996393644221407934470768676053050),(508,37782510954696409709330492),(509,1139547610023682263),(510,37782326446710080351412253),(511,1062237182425375939430101565465),(512,1148544913740783751),(514,1031444175261311109),(515,1035941177416278150),(516,9187478466036428816584),(519,954875284611965093),(522,75264709114047156185727048),(525,99135754595081671299113028),(528,99135754491495030840303621),(529,954878033323925636),(530,15638241320),(531,5132066193082262229850078413594677),(532,1072185735226439626566052364313),(533,59485508650031222213458178638443257922),(534,139104060399804),(540,1148555359906267298),(544,12839492374438441811996),(546,15053020595190753755202),(548,1040457422635442381),(550,1013427027905683616),(552,9408974512256620175567),(553,923344037020311688),(554,574474001627545014367587459225),(558,1148544913673625776),(562,1062182780246930390111800762393),(564,108211478896886720404004943),(566,117112150016204),(576,1044961020786090036),(577,119687567144357779625836585),(578,454910296507981865),(579,74357719596934553157623974),(582,77078208528443739909718206),(583,968378385436033159),(584,68725181423645),(585,1148541614534811808),(588,609136323133350497794323972231),(591,9187446902900583858229),(594,12986944728738600427537),(596,1062977069167222960),(597,106397868775004646683508752),(598,262472305868950137102397882384),(599,136904298913993),(602,2576175536713327825012629216698421),(604,1135037413527748797),(605,1585320401457307733),(606,70617793114729892649027562768291143746),(619,628943061641223229214865694773),(623,1540284404982276118),(624,8486502191234996043923),(625,89464237222577361268318233),(626,7822320292946741272648),(628,126034354081518715711144013),(630,1139547610291863716),(631,3394583748519789797384),(633,4021840609816753848364),(637,138555176222816),(641,20937876489859058136833828505528745992),(642,71335183677961896652873934),(648,1261048030589820950),(649,68916594038346598693904425),(651,14227767320),(653,76775349870719781553152165),(655,1445725305884565583),(656,999917878962077846),(659,1013428127551529110),(679,314468204743313971908394123281),(680,139104865665236),(681,1139533865390080096),(682,118761551593651),(686,7708107968795214563182757821292597),(688,1148557009710989474),(689,8376949633909195151592244694401028),(690,15385147559110341468186),(691,841883855432555732500457570329),(692,127008962699471),(694,1878056573977665577),(695,572025877991792693),(696,1139534415682822360),(713,126035128835760413234176053),(714,136903627808964),(715,4685896368825488080947),(717,11806479192864413949969),(730,16712015912),(742,3800452665380647936007),(746,972895731106521223),(747,1585320401323032655),(753,122113314174702019548758057),(754,76473118393303623680966832),(756,30528070440149266177794056),(758,8302034751047790207121),(766,15436906723),(768,4828284216538656316666435257155900582643572754),(769,126039851215756280784781365),(771,6490680590218210865775342848057392),(772,9408879935014238273736),(775,1071982619355644077),(776,30528070408617471045214230),(777,123709555400911),(779,8707822583874506072197),(786,16711950537),(790,13208337187766832341039),(791,77077544427636639535734946),(792,118761551192116),(793,123624471543818438381576233),(794,3837359664329499680776),(795,31435797935134300738854948),(796,8707732500884695056524),(799,479170744280076426255796091080669873537065),(800,1148545463832068262),(801,1148557007093473442),(809,981893031400808581),(810,1013427027636887685),(811,1265580220942393389),(813,15638257704),(814,6004321182859828933574743132520453),(817,75264081897717701884157993),(818,99135717629532080812924953),(819,1148548762098712766),(821,69825498636373),(822,1148544913740734662),(823,1531279404482338889),(824,9150634525732254580777),(825,89464347903039054343864345),(826,487301963811353665401371977905545115148325),(829,7933000741446751100981),(830,3726656680789190844424),(831,1531279404348096585),(832,140203236532443),(833,37782769078483210838769672),(837,631425893670504636228209975458),(838,1639378441399271468),(845,1013427027636887699),(848,69122431909304874053482025743905136658),(849,58488181990141856741371449810043944969),(855,120411020501140),(856,1720444884026638383),(863,9408884439714182652111),(864,572025879401078837),(866,1144045712428351662),(867,76775497453693314849685697),(869,8458012418422933938069032061526022),(870,12545173125540526235653),(877,9335174023512558469308),(883,15385134050510213914643),(887,1071984270166614182),(896,1148554809546907861),(905,11363649245956354228265),(906,1040450275608535175),(920,3579439762829638192208754087988385202726838297),(921,76776087812551869449257115),(924,968354193227153461),(927,435582533303392589543607963695422059651101),(929,16643522612),(930,1062963875161890992),(932,30528070462667263844786201),(943,38387232159450403762200638),(947,140203706245335),(950,140203706269886),(951,1265581320789745743),(952,9408965508355497230498),(953,89464237222577360865640456),(954,1108012517295775942),(955,49183545467200383874201322732220628996),(956,391842307055493139),(957,62870636653085369849487502),(958,1751958533056086060),(959,1823994134176776196),(960,1842008532686258180),(961,119996218165282677155110930),(962,1878069770264739893),(964,1769972931565568044),(965,3800484180133484576809),(966,1927609366165815349),(967,3547445),(968,126035128835757662777286697),(969,124825428261900238379884582),(970,89464237222577361335427080),(972,3318029),(973,3481873),(976,3449113),(978,3514649),(979,3547417),(980,26125523834746536901935366280785028203013233229828),(982,3350811),(983,3416349),(985,3514653),(986,3547421),(987,3383583),(988,3547423),(989,12654934865557425012774),(991,3252519),(992,4685864848026679713817),(993,68916151118271621449981980),(996,3449129),(997,3481897),(999,3547433),(1000,4612172453921891459101),(1001,8322211925),(1002,1783483730447679532),(1004,1819512527466643500),(1005,1842030525603495980),(1006,70125999554385140944257157),(1007,32038674262801896899411984),(1009,14942340130748496445506),(1012,228702781161532),(1016,257513593465923043311625748505),(1017,12618036865012607639574),(1024,3547457),(1025,7748194943147648823083879971110956),(1028,3318097),(1030,3318109),(1034,3449161),(1035,16912449588),(1036,1261030437330010129),(1039,1026900988382969956),(1040,1878069769794920477),(1041,900800198816596040),(1042,954843394345042004),(1043,864771401797632064),(1048,140200551743650),(1051,1787965337157812228),(1053,40878142403238241188206586428999933977),(1055,3579091736498750930966),(1057,3514711),(1060,4503229787095005882048728666259588),(1061,76170738909512337499529257),(1064,1035908187637710950),(1067,31435650401713008532815880),(1068,58337681351883070110957725),(1069,3800466178931396591689),(1070,684627416702812184),(1073,1121531562515243221),(1075,3481957),(1078,1121524414547656776),(1080,3449191),(1081,14647975842557651525650),(1085,2535563673064374704558034179661849),(1086,572010484359241776),(1088,4685936913317500362777),(1089,1878069770600226845),(1090,1008886589873487968),(1092,8412679184485817327657),(1094,1585320401457242185),(1095,657604719426961424),(1096,1139531116745236680),(1097,114859759342613973703311405),(1098,15385724025360873857065),(1099,8523409190731657134287),(1100,9187455935386055524416),(1101,31435023117833409453539336),(1103,172881056634404904272801227465333502320657),(1107,436899197472710678),(1108,1040455222470844551),(1114,8301994210401719582854),(1116,4612235513111626752041),(1117,1134992872366907445),(1123,1139534415481471191),(1125,1135044009858662472),(1128,1139538264174731440),(1131,517285692445210994337682371364177278681104),(1133,548888),(1134,1720444885033271343),(1142,63473212966837899587181743815665336364),(1146,3726481021160122425352),(1147,6247244621162532862840330510475270),(1149,1121518367436087458),(1165,1013431976445812881),(1166,4685968444013859799102),(1168,136354073264332),(1169,38552277399015948238422725936553730244),(1170,139101979811997),(1171,3726571094802541256709),(1172,864795044049289269),(1173,38386973864497126689980463),(1174,125908511531209),(1177,1477236208014221353),(1178,38386973864496576531513391),(1180,292768064599400498),(1181,986374640124461203),(1183,9408960992110882447510),(1187,140202833731744),(1190,136349710737540),(1198,1387177408666705956),(1202,9408879932814342496418),(1204,60452046936892939937783861),(1205,64685353331873199203819573),(1206,1013430327111753888),(1207,3579060207452598640665),(1209,1148554259388358860),(1210,138552828133500),(1211,2039860),(1212,14093884496543895789647),(1213,572010485164711998),(1215,586821361353617379350236397597),(1217,1071984270032773325),(1225,15385039467770274086965),(1232,84634105432825289790136342),(1236,2515281262251981731506388558430236),(1240,1724948480633724969),(1241,1035941177416278183),(1242,123709958062287),(1244,136349240836228),(1246,140202833805519),(1248,250091696365813772688004620293),(1255,11363464594523139940357),(1264,33249260523574189116170278),(1272,6491064351629503831382833722892313),(1279,12618144960200965808201),(1281,76774168810667520505061417),(1290,3991977687542609296293890848450006720660520964),(1295,122113314269300151913193513),(1297,2150098845719447346883892655210500),(1299,89464348029149190027550728),(1303,12618036868861838114889),(1305,139105000063037),(1306,53332153073689),(1307,3579091739247060000793),(1308,1720444885033271358),(1309,154494604845138),(1310,14021056788617746849869),(1311,1720444882952806462),(1312,3416421),(1313,423386198426460182),(1314,3468379737509561810952),(1315,436896997308571656),(1316,1540284404713701401),(1317,9408812373322977894601),(1318,3383639),(1319,2810185),(1320,3416445),(1321,2398355985748044693540),(1323,228703317729297),(1324,9076843029336255266888),(1325,4685927894022745399337),(1326,31133049971391629963239446),(1327,6247244631740855199448113017634822),(1328,28412966863747914364272657),(1329,1540282755446104086),(1330,138003206545556),(1331,1139547610292166869),(1332,17114833132),(1333,186923151450197),(1334,9408839395470833500310),(1335,3383679),(1336,4685909894469454905366),(1338,1387144422915194909),(1340,631415616657173125778357067908),(1341,702645114753835061),(1342,16980566252),(1343,1130522268155822230),(1344,4021840607618468773892),(1346,119307279958088),(1349,119303454654488),(1350,17114833084),(1351,1148538315999994006),(1352,292768064666279944),(1354,7140250064340820585500927364603929),(1355,123709958062281),(1356,2892119),(1358,210562987049040),(1361,119996218102232281298157586),(1362,37780887443024900887068680),(1363,3416405),(1364,4612077867332654104601),(1367,3514721),(1368,3579091739246523285552),(1370,250083535267882063511752671273),(1372,1148557008301678808),(1373,27808430166961558508511244),(1374,1148554809748234455),(1377,140204444410057),(1379,14056914437307206746182),(1381,2398355985748044677156),(1382,125907840344240),(1383,972894631259349140),(1384,123708548317337),(1385,136905774579798),(1386,1148557008301629492),(1387,16980418748),(1388,262470492037476332793191841836),(1389,9408965499556988289186),(1390,7933005284632488460420),(1392,123709488275604),(1393,9335115469570778382486),(1394,14227914836),(1395,105015844151461),(1396,3416373),(1397,16980222140),(1398,2793781),(1399,9372062935482716618805),(1400,3136315825087020679204),(1401,119307279974472),(1402,1139536612759576738),(1403,31435797993682746101760036),(1405,7933059331129169125523),(1406,9372085527150213128245),(1409,210560839303216),(1410,14362550358),(1412,3514709),(1414,3383655),(1415,29319919473868719998050326),(1416,628947897159993720095716720790),(1417,1139541563179573456),(1418,968382232652865668),(1419,71335072902910316207382673),(1421,9298230997419579539653),(1422,1148541614467416226),(1423,15237582613719651172374),(1424,10478313637150787346444),(1425,1607853794636169276),(1426,8523368657784785150085),(1427,4612235508163488948260),(1428,614085967227612881314546647188),(1430,1062975421241958576),(1431,136903425425432),(1432,4686035995257544884284),(1433,1148541614736212128),(1435,106397573658627413568462856),(1437,846763051877277829),(1438,8560262140434176311432),(1439,8560262144832491298952),(1440,1121531562716471497),(1441,13023838211936069525533),(1442,136902083084340),(1443,3837215523849770311697),(1445,15385071003414905135145),(1446,3449175),(1447,3137879),(1448,175930383802416),(1449,180875837481028),(1450,31435650401713008532832264),(1452,140204712845519),(1453,136899398729752),(1454,89464348038143194538647559),(1455,2398355975300804952081),(1456,972895731307823239),(1458,1139534415213011132),(1459,4612235510914550038588),(1460,4612235510914415722556),(1461,262473514794756239832910438404),(1462,1071983719337238694),(1463,1139514621251829917),(1464,13134545706772720951337),(1465,4686022487209388245054),(1466,572024229395562561),(1467,2150158270771006118234128973406212),(1468,1148557008301646014),(1469,23689633800),(1470,1126035161941164219),(1471,89464348029142593159110694),(1473,3579091739247999860806),(1475,1720497661725876289),(1476,76473265985269512959197236),(1477,89464237222577360865640473),(1478,107598124629397786098835497),(1480,1040453574143418569),(1481,193522570109020),(1482,1878051627853119541),(1483,1711437685778513980),(1484,136904768676053),(1485,3579091739246523301948),(1486,3514697),(1487,1121520016569286852),(1488,139099899183156),(1489,122060220833945),(1490,292768064666509362),(1491,139103724937380),(1493,4612235516959917588540),(1494,140202632118434),(1495,5756068781163868618805),(1498,1148555905367113890),(1499,1013428127953821748),(1500,186923151433779),(1501,127008962699399),(1503,1126035161941188755),(1505,623979814585573784367605579829),(1507,972895731307806868),(1508,29058342920),(1509,1013427027636887697),(1510,21542150152),(1511,9408956488511255027847),(1512,136903425425472),(1513,13023838211936405069853),(1515,186925231865941),(1516,563000536660975669),(1517,2150190453584585897409895756611588),(1518,136903559659584),(1519,6653125571957956327228293180325929),(1520,1441187618913329169),(1521,4685909894468515209241),(1522,123709756727497),(1524,1013427027905683604),(1525,16980123821),(1528,4095636594410358423596),(1529,14610298737421724516418),(1530,1261144248527691801),(1531,15385147560759206117436),(1532,2576175538225075449395465035399212),(1533,1139536064413335652),(1534,18791604249),(1535,1139538264443338916),(1536,1265558229099184181),(1537,136904633532440),(1539,1044962122512515238),(1540,1878047778421514276),(1541,3481929),(1543,71333560125763489279221905),(1544,139105000005837),(1545,38387232159456451411697686),(1549,436899746758729736),(1550,9335183032362355490978),(1551,14647043593583743614985),(1552,1720444884831887425),(1553,1720444882952634419),(1554,154487558414404),(1555,534854480019513913832874475573),(1556,140204712648866),(1557,18791194649),(1558,1265559329550417942),(1560,9335092958719668560078),(1561,9408965512754483560623),(1562,4612068869477637496854),(1563,3800421139085892329497),(1564,15053034108739421585474),(1565,2629913),(1566,572025877857476637),(1567,16644251712),(1568,102762605791365006472323078),(1569,1148557009711120574),(1571,2398346974700297912356),(1573,130857454641328),(1574,89464347903039054343880729),(1575,12618144960200697258009),(1576,13208364209916567248966),(1577,124825649627337670324174870),(1579,8449590689239293116622),(1580,68010047252095123510665352),(1581,262466865186185465618499870747),(1582,11363757328498919055401),(1583,115758705980227952252215369),(1584,139650863194285),(1586,631419243840446821342454792354),(1587,12581147876616525348872),(1588,1387177408263913501),(1589,968391031027638324),(1590,959382182840803380),(1591,136353871487108),(1592,1148555359034204353),(1593,423388948346871830),(1594,16711868617),(1595,869298643609600157),(1596,1387141674136084521),(1597,262474421489152474352848510994),(1598,314470321470415540720478142508),(1599,140204444524760),(1600,8560302678878136598664),(1601,1139538264443338925),(1602,2515281262251981731508037960089628),(1604,1441220604597739537),(1605,12130544221903226470881691335905116169),(1606,1010196854899879905402200621122),(1607,1279072877815496733),(1608,9887797135016103903245),(1609,1013428677844263072),(1610,123709555318944),(1611,8449622215536330580174),(1612,47522051017481406482645613344060481540),(1613,9076811516241478590614),(1614,139105000005820),(1615,9408911461310067622054),(1616,140204511650014),(1617,5760466798533574741501831530389521),(1618,1139547610291929276),(1620,4612122915424361234461),(1622,8560226109437931724809),(1623,1139537163924963430),(1624,169329153237045),(1625,7859159740101682143365),(1626,32039670540121858879045636),(1627,9408839394920943370390),(1628,118207835963539),(1629,1720444885033402430),(1630,1720444885033214017),(1631,572025877991792700),(1633,1130533264211607716),(1634,1139540463466086469),(1636,74961370768924083443900550),(1637,414377899525873672),(1638,3579051193653321211912),(1639,1878047778421571637),(1640,228706941935676),(1642,8377266591295115421459993787416598),(1643,572010485097603134),(1644,1148541614735728785),(1645,8052730660229118212312928069328921),(1646,1585336894333083733),(1647,123709958062285),(1648,193520556793941),(1649,18790686739),(1651,4612122919273859915805),(1652,172881056634404904272801227475779668123673),(1654,9372062933833449177141),(1655,99135643833552435346219033),(1656,1585406721173233756),(1657,62871559003799854209179781),(1659,1788082988123496473),(1660,3137817),(1662,1585335794821406800),(1663,980554900497293909560847351874),(1664,118211795820692),(1665,1711436584052072507),(1666,292768064666279958),(1668,32040297616812779986280454),(1669,136354073288905),(1672,99135754491495030840434713),(1673,262470492148165809933201719312),(1674,62870636594536924620898437),(1675,4575283464424686755886),(1676,9076798001594171465878),(1680,14020088505352482988085),(1681,16711852233),(1682,153934379556869),(1685,108211847831768195333365839),(1686,1148545463832150192),(1687,13134568226422474448964),(1688,1720444884026662977),(1689,8032705751221024315005589015511069),(1690,1513259508011958288),(1692,210015244607582),(1694,732949363142068955020605325318),(1695,140203236507838),(1697,118211795779732),(1698,1585320400853246025),(1699,549711271869839665271319838870),(1700,99135754491495030974652441),(1703,1441221708136063035),(1706,3726571094802541387801),(1707,175930249584699),(1708,257513593465923049908695498769),(1709,1040449725718405270),(1711,118761551274131),(1712,3837138962656105013256),(1714,14094897809208564785231),(1716,1585320401322893335),(1718,123314344747337198137344066),(1719,1148557009711014095),(1720,31435650401709160040374280),(1722,8043748802220925706402),(1726,108202698242201285109817351),(1728,4686022485558174400572),(1729,194065480204296),(1730,38387896201692564689477661),(1731,14905446628855839596585),(1732,127558852821167),(1735,572017632325673008),(1736,68725651284027),(1738,4685968442362645954608),(1740,23958069256),(1741,292768063391211537),(1742,4686035998008136097852),(1746,9261373541367982907558),(1748,122408425186410819356295234),(1749,2576128492272046993798198600974340),(1750,4685909895568832315421),(1753,136903627808916),(1754,76775202269755489650253956),(1755,139653010940109),(1757,31433842382079911780335624),(1758,231448875548680),(1760,1585335794821341201),(1761,1585335794821480477),(1762,106115355779234),(1763,30528845324997551448072214),(1768,9076811514592278274198),(1769,428359293447726618612752400430),(1770,140204712992930),(1771,2211045119104011747347490360803356),(1772,886464203882927368394676707396),(1773,51682885672985),(1774,2941209),(1775,1720444885033402462),(1776,4685909891720206098454),(1777,7564011834922329342097),(1779,17114833101),(1780,140204444549336),(1781,175926222905361),(1782,107599010100150317097787465),(1784,1067478469435760772),(1785,193520556695625),(1787,13208337187768711651407),(1788,936861435589664925),(1789,1148538315999994054),(1791,140204712960188),(1794,122608969900183),(1795,1144052860663316671),(1796,1585320401457192977),(1798,1035950524204638342),(1800,16980590821),(1803,262463238002884740209696759812),(1804,1044961021591658672),(1811,869299194304897169),(1812,4990042280206309504225034221305990),(1813,9150490364358582894632),(1814,37782510954696409709248534),(1815,1139536612960993444),(1816,120410819035284),(1817,136902620020788),(1818,6493974569610265034833),(1819,123314344747336099095494722),(1820,193520556761168),(1824,9076770979996407218326),(1827,130857722839121),(1828,572025878662881333),(1829,1531279404817883209),(1831,465523892125557326400555437718122614956036),(1832,9408852906269715611783),(1833,136902083084312),(1836,30527775260712291088408584),(1838,1062977070509400240),(1839,3579091732649990234137),(1842,4612140932571649646633),(1843,1148541614467653792),(1844,186923352809557),(1846,270245118056013846),(1847,118761551708293),(1848,631418941461494533986939224198),(1850,1035942826683719814),(1851,123709958054089),(1852,972894630990553221),(1853,123709957578897),(1854,1108012517094449353),(1855,140202833731774),(1858,139104060186781),(1860,139104999710877),(1862,693278460969295727959648575513),(1863,13134550210372281212969),(1865,9371905340287721914396),(1866,391858252255797270),(1867,9076770979996205965462),(1869,140204444418249),(1870,4501446951832616607794),(1871,5152341173534926822957440892027030),(1872,1387137825644027909),(1873,2555893126203498307718973206241288),(1875,67405252188283597323616392),(1876,140202632405182),(1877,1441187619047546897),(1881,1013431975909269661),(1882,1540282755446259737),(1884,1121518367436087431),(1885,136904768684247),(1886,136904768757975),(1888,22817710147),(1889,123709555343455),(1890,123709554417745),(1893,118211795853513),(1894,972894631594533017),(1895,118211795460249),(1897,16980271292),(1898,16980222013),(1899,99139185689483229163495449),(1901,1148541614534877392),(1902,76468395468285329061126152),(1905,1044961020786090148),(1906,1121520016233308313),(1907,1148541614736162970),(1908,1139534415078727881),(1910,102266460979345),(1912,9408839394919600980130),(1913,2695489),(1915,4685968444013859700798),(1916,1121514519010713753),(1918,7563957791726800871560),(1919,193520556802135),(1920,4990042282019735149658621567631494),(1924,12618036865012607426579),(1925,968378385436033174),(1926,17114833125),(1929,15089828501747556081668),(1931,1004350550357254152),(1933,1441220604597878837),(1935,1013427027301343385),(1936,591805464962424588981524570308),(1938,228704928890967),(1939,423386199433093142),(1941,1121531562716569813),(1945,108202919607636519910301769),(1946,1148557005885292701),(1948,9335115446478148223133),(1949,13134568225872583925796),(1950,123709555220625),(1952,3800466176181677662233),(1953,76473118312215738227761288),(1956,175930383802428),(1957,153937466564616),(1958,15385147558008749203492),(1961,153934379556881),(1962,1787965337627713540),(1965,140204712976574),(1969,9076798001593970114583),(1970,8707908152267560771760),(1973,140204444393673),(1974,1121531562716569801),(1975,1148557008368713906),(1976,9334507404995129057305),(1977,20737351705),(1978,3468379732013882744854),(1979,136904768757973),(1980,138003005079700),(1985,1751958533525987372),(1986,235859270705246),(1987,123709958037705),(1989,1013427027637182621),(1990,12618036865013211799574),(1994,9408852905719624155286),(1995,123709957972128),(1996,123709488275652),(1998,14020088513049064382509),(1999,1040455223679312073),(2001,188022595969049),(2002,169328817692725),(2004,124808865546388),(2005,193520556818509),(2007,119311306506264),(2008,1121515609998917656),(2009,1116979029519540358),(2010,572010483352567861),(2013,196266852524068),(2015,4685896368825488080949),(2016,63473212966837899587181743815665393708),(2018,1071984268623061157),(2019,9335083938325132976273),(2021,262474421489161483201370275844),(2023,13208364209916566986790),(2024,122060287959187),(2025,1387164214124494889),(2026,1044947826982125741),(2029,1648378493358686257),(2030,262470492295739760873408970758),(2031,31433842382078812268707848),(2033,1022421581635739802),(2034,1540300897388216345),(2036,140204511576257),(2038,3468379745755899019272),(2040,1387164214594281513),(2041,15237474523479968129046),(2042,1585335794821341257),(2044,6937173413731375992848760355668055),(2046,954875284611965077),(2050,9335178526561624694916),(2051,1261055729318830105),(2052,123709488275589),(2055,119688342114800850189107244),(2056,15089914069593136472110),(2058,97020982960991158001016894),(2059,2150190453584401461496005454520324),(2060,563003285440045109),(2061,16712007896),(2063,107598198429891477224464425),(2064,1387247788820561973),(2067,886468435344661454830715985993),(2068,1031443076219510932),(2069,14905541226988472623148),(2071,435579043897361968613270922097335309008913),(2073,1261055727171215367),(2074,122608030015634),(2075,119687567144357779625852969),(2076,11363649248705133223965),(2077,4611978781542641246216),(2078,572025878327337020),(2079,1387164214929825837),(2080,572025878327336989),(2081,1139536614907257008),(2082,262470492369558262365773406226),(2085,1148544912062988454),(2086,423386198627786759),(2088,1387144422915153961),(2090,140203236565190),(2091,123708548292761),(2092,1148522370530853014),(2093,9408641212894684561472),(2094,119688268305299409180672066),(2095,1783483730917580844),(2096,6896266878942124277324317242474500),(2098,1950094376940412945),(2099,1540278906820042759),(2100,3991983132392807325053001755931206494487461892),(2101,1387137825308483613),(2102,15089733919010300411908),(2103,140204511649982),(2105,129757876101316),(2110,140204712665183),(2113,123709554892945),(2115,4686035992508765642769),(2116,14905446628856040955950),(2119,1139538264443093156),(2121,17114833069),(2122,136904567349461),(2124,9371648620262064889941),(2125,900803494196871191),(2128,7121298999747663904928),(2132,136354475008087),(2133,4686035992509906690073),(2136,9076843046387410395302),(2137,1117016417277452433),(2140,76473265926722716393808029),(2142,1031442526463230085),(2143,10367534088020646502422),(2144,125907840344228),(2145,1148554259522642124),(2146,1148539965468287123),(2148,1873567272363810881),(2150,5756068766866458976280),(2154,53332153114649),(2155,1117012568047149199),(2157,262463238002884740209226858500),(2158,4686035992510108016665),(2159,38387453479834795660140561),(2160,139101174349986),(2161,15638257736),(2164,139099899183261),(2167,1044948926493753519),(2168,153936527040529),(2170,487301963811353673864738312059618219671556),(2172,16710631448),(2173,1148557009710866622),(2177,12581165904211053289513),(2179,122601385664537),(2182,238048294379556),(2183,1121531562515243209),(2184,16980336828),(2186,169876224393224),(2187,89766579484054497595400233),(2194,1117018055470555173),(2196,391846156487131161),(2198,270245117116489736),(2199,16980402364),(2202,3726634149045816598553),(2215,572010483352510493),(2216,572008834085126197),(2217,1004372540254552117),(2221,1044961022799651021),(2224,16980590653),(2226,89464347903048400192700433),(2227,1031444175731146949),(2228,139103724429469),(2231,238048629997616),(2232,1148557006959034525),(2235,1540300897656692758),(2237,47153715347179428869742616),(2238,1139534415078359193),(2240,8412688192243150454984),(2241,6247316433774291003500496737894441),(2243,140204713115700),(2245,3468379734762661847065),(2246,1117002668414541833),(2248,423386197755600921),(2252,62870636662084321626095751),(2253,1139541561568633005),(2255,136905708183753),(2257,2398315440155648008200),(2263,10331293683941938372633),(2265,13134536697924534214661),(2267,9335079440773625217212),(2271,2150158270771006118245676664365097),(2273,1585320400316342301),(2275,89466598545441380863647761),(2276,13135149190224514719780),(2277,1441221704109383721),(2283,1441187617906696221),(2284,15237582618667453587521),(2289,136904633532480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c842198e0d0579 0x223c262854b087a 0x209c80c8b47110a 0x192441182f30cd2) (w 0x198c40f84850382 0x26e401881fd10a2 0x4a439c8027104a 0x9c442e83a901a2)) (q (w 0x9c4bb89b8804f 0x4a629f8c5881a3 0x1bfc2808b4112e9 0x1e9c4d081fc84e3) (w 0x274c1f18a49108a 0x9c627d811d04e2 0x32145f981491545 0x1ee4457818f0536))) (q (q (w 0x76442288430f3a 0x28844dd8c4f23b2 0xc450c85a90fa6 0xd9c5388de108b6) (w 0xa6a0c7c4fb023a 0x1de464286011162 0x17e40e086491826 0x7f48a78019141e)) (q (w 0x29c40c789d312ee 0x9c451683671bc2 0x1f4c51089bb132e 0x13ec2808975023a) (w 0xbcc33480311432 0x196c006418f93a6 0x1b94830427183de 0x1bd408480e2857b)))) (q (q (q (w 0x426647891081c7 0x6c15f86e51575 0x261200dc01d003e 0x76179898918ea) (w 0xe3a00fc7291d11 0x440c27586e50dc2 0xc460142bf8382 0xa641478234871f)) (q (w 0x27445798d46851f 0x113c22385011282 0xea62c08d208733 0x10ce514832919d9) (w 0x3322040c5c30101 0x136429684f90baa 0x46c08b87a8887b 0x278c1658cdd0272))) (q (q (w 0x2a9c5578b51087a 0x20043d387b90f1e 0x287445888ab115e 0xc9418d8367136e) (w 0xb2e8a789111f6a 0x13641e7810b09f9 0x34222dc9e3079f 0x2e00a80110016)) (q (w 0x184a008c5350bdd 0xf3431040158a6a 0xa8436c45458d22 0x1ad622584488cc7) (w 0x1b0e4778aa91329 0x1bc43a38a290cc6 0x1a440db81cd0a0a 0x285c32584bf0a8a))))) (q (q (q (q (w 0x19144f989d10d6a 0xf347cc844b088e 0x15162a0853f0a86 0xa8615084250db1) (w 0x1674352836f0ed9 0x313c75a8c531456 0x29341f18941023a 0x12fc34882a086df)) (q (w 0x198e0eb82e68543 0x3f8c85046c9805e 0x2bc0ce817702da 0x1b2430f8fa9005a) (w 0x3774313402d86e2 0x187c35285f721e2 0xb414e824f0daa 0x151446484bf08ea))) (q (q (w 0x23bc15083e31282 0x285c29f89d10a86 0x15041e68f9913e6 0xd2c0fb402d8d22) (w 0x2ebc1cb8a7b05ca 0x1be47d482a505ce 0xac2a1861f0dd6 0x2ac1b886630346)) (q (w 0x130430b84750152 0x25041508691005a 0x71a016c541079a 0x59c20f857d08d2) (w 0x29345868c0b065e 0x1e743d18a290f5e 0xb4c09f8aeb0f3e 0x26dc50e85d308ae)))) (q (q (q (w 0x71a0b6c07307c6 0x28bc20f857d08f6 0x1ebc5268c0b02ce 0x4fc3cf879d0f46) (w 0x28a4197817787c6 0x3de427e8747099a 0x174c22b81d702da 0x28742a285ff09ce)) (q (w 0x1cc0168995136e 0x14fc4e8854311de 0xf347cc89f3142e 0x11f40e3416d8a82) (w 0x302c26a8f33083e 0x1e743d18177161a 0x1d1c514813f065e 0x5b430f8cc30bee))) (q (q (w 0x25c05480ab1222 0x174c22b861708ea 0x28742a285ff09ce 0x27cc50b83e3136e) (w 0xb44ca83cd1f32 0x23bc29f89d100e6 0x130406285410a86 0x78c01183be8157)) (q (w 0x1f247848c4d041a 0x199403983e3169a 0x1a44055416d902a 0x6dc08e8fde8157) (w 0x2444158810d05aa 0x2bac514859b0652 0x1fec1448be10632 0x2ac464828902da)))))) (q (q (q (q (q (w 0x15142ff84e700e6 0x285c2a188ef136e 0x27441e68f9913e6 0x150401689950a7e) (w 0x1d1c3618a288157 0x188437881b7039a 0x111c34884250a0a 0x3e644f985430896)) (q (w 0x2ac0168541079a 0x37402580d8805b 0xb635a802c8157 0x11d4127802f03ad) (w 0xbe25f86910c3e 0x7d411a815101a1 0x1ac32e40dd83e6 0x63df81230002))) (q (q (w 0x1ae73c8a791bf5 0x27e20a8c1510575 0x1a9421c417798fe 0x7367148e40838f) (w 0x2f1a0fbce6f175d 0x198459e424f87a6 0x3eec80f42a18786 0x2c0c3ab42bb8382)) (q (w 0x4c474f8eb885a7 0xd2e44884d90e06 0x36cc6af810b01a1 0x73626c81cc877f) (w 0x13602680511c81 0x192c0f187bb20cd 0xc8c7d2443987c6 0x11a623384f28647)))) (q (q (q (w 0x32ea260c2f91401 0xb22282c3650d52 0x405c87a4545a22a 0x15e439b8e9d055a) (w 0x2c2479d84eb0d12 0x1fb43f78b0d10ce 0xb241db83b90fce 0x17e432481c115ee)) (q (w 0x40ca2fbc7d3099e 0xfae08f83eb185a 0x2c8c34481c50c09 0x1d120e2c3330d12) (w 0x3c06046058912 0x156429040c18012 0x1842290c407196e 0x11bc36a455983be))) (q (q (w 0x14a2237c69904ae 0x7ac85846118916 0xbdc25441eb8cb6 0x2ffc468840e8953) (w 0xc3c378828f0c32 0x1cd40608ad71c22 0x1b52060c4250d1e 0xc3e362919b0436)) (q (w 0xa3a207c02b130d 0x185e36786d50ce2 0x1b6230fc03703ad 0x189e21286930532) (w 0x1c242e28e511e01 0x2bc01786268cbb 0x13dc23a81070dee 0x420c8b390290d22))))) (q (q (q (q (w 0x32540cb84bf020a 0x443443a40af8a86 0x19444c141058382 0x9ae125826a820f) (w 0x2792331c6b31a5a 0xf4466146b59096 0x3e5a0e9c69f03a6 0x183c33843d1833a)) (q (w 0x183e25986b90dae 0x17c234fc19d10b1 0x12cc00546c38b82 0x12fc34c86d48d93) (w 0x2400780268dd7 0x4c402b8f948ddb 0x1b6433881d3004e 0x1bd43768b1d0d32))) (q (q (w 0x171463884e10de6 0x39fc00584bf0e16 0xba013c11306e6 0x312c33886f1079a) (w 0x138664a800a805f 0x1382376cc930015 0x13862958c9312da 0x2a157c693055d)) (q (w 0x131436185f30b8e 0x17d2226c53f089a 0xa5c12b46c38a66 0x186a12bc1cb014e) (w 0x175a0e5c69d0396 0x168c2b24297893a 0x1584608830c8acb 0x337c00545a38e4e)))) (q (q (q (w 0x186e34a800a8baf 0x4c004800f01a1 0x1c242e285608013 0x4e01588f0801f) (w 0x1d3c2e486971759 0x45c479a8b590016 0x1dc6f587d48df3 0x1b34671811b1eaa)) (q (w 0xbbe55382ee80ef 0x8e46588ec100ed 0x1b362e28e7680ef 0x1c8619184f306ad) (w 0x239212bc69d04ad 0x12fc00544c18982 0x1bc433186bf0e6f 0x1afe34085c51942))) (q (q (w 0x2d646f387670015 0x1d1683390da8e73 0x2a1e2c51d0789 0x1476379872d112e) (w 0x303a075c23d01d5 0x1a7619e81d10d3a 0x1f8a3accff50715 0x1d6e6708d451be6)) (q (w 0x69a3b3c6f91215 0x118c279478786c6 0x1ea63d38cf688c7 0x9aa3d8c1e30f0d) (w 0x1acc837845d0cb2 0x29c31c426b898a 0x15c42eb445d8d26 0x15c62e287091ade))))))) (q (q (q (q (q (q (w 0x39fc3b5872d0015 0x1f622ebc5c50e12 0x118a3ddc35f0eb6 0x16041d48bf71a06) (w 0x283a1d4c32914a2 0x1aec19f44638ece 0x2cb239ccdff0e72 0x81c18647678d26)) (q (w 0xe2a2f9c19b0be6 0x183c005438b86be 0x1b340cd8cd91f2e 0x41c005460f853e) (w 0x2b62083c6b30d02 0xa7401347bf88ee 0x322a013c2e7163a 0x1c242b047c580de))) (q (q (w 0x1f9623b800a8faf 0x3c2a3f5c10b2179 0x2b6c35c82b71366 0x2ed23b8c0090ee2) (w 0x243b8806303d2 0x2432d86be83d3 0x1afc4de865c8d7f 0x1dc6295815709b2)) (q (w 0x2a3fad1671a85 0x65477e48059bce 0x203e0f78640900f 0x53a40ac4251c31) (w 0x37e0c9819101be 0x389a0c8d09913cd 0x8b4611481d8692 0x18cc71b422d8552)))) (q (q (q (w 0x128c3198444903f 0x1ac456c48238b42 0x80c47746b198fa 0xaac49c482583fa) (w 0x1ffc3d083fe904f 0x8e43dd43ff8ff6 0x1e7c574836307fe 0x18b23ddc7a710be)) (q (w 0x1e9c438813f0826 0x127445888ad15b2 0x31f477b8d950eba 0x104e4138fbf064a) (w 0x1e3c55380770271 0x217c42a88010f4e 0x2daa03bc5df0606 0x1f9456c40238046))) (q (q (w 0x18b618c832515d6 0x1f96400878f0471 0xc6418d91110c59 0x3ed400490e904b2) (w 0x20ae2d589348c5b 0xeac0db8425211d 0x264c66782c9141a 0xe143fc882f95d2)) (q (w 0x217c145916e9067 0x1f8418185df00de 0x2b643c48da9093a 0x209c41983252112) (w 0x177e4db8a1d06ce 0x1d744588429115d 0x104c1ff83871fb6 0x28ac2ef83650b5e))))) (q (q (q (q (w 0x26dc3f188870df2 0x15cc2bf81fd143a 0x177c1b2882b0012 0x7f44e886f91456) (w 0x104e00485730afe 0x22c412f87b901bd 0x87435486b11b2a 0x8763d685af01bf)) (q (w 0x16ac24e86a71ded 0x1a3c12b8f3884bf 0x209212bc009141a 0x40fc01144138826) (w 0x8e5748ccf0592 0x21d44588d651a55 0x1be417d442990be 0x20ae00481fd05f7))) (q (q (w 0x2b6480880230fd1 0x209c2bf85731c6e 0x12841458d8e8fd3 0x1e243f0807708fa) (w 0x1fa42d58fbf064a 0x1be451589b7143a 0x209441588270816 0xa2e00481fd0826)) (q (w 0x363c0f786a516d9 0x1dc06f821f142e 0x57c71b87ad0b5e 0x26dc50e857f0ae6) (w 0x209c20586f91456 0x95a03bc009104a 0x1d7425088c90596 0x1dc2d586ad1dee)))) (q (q (q (w 0x20ac145825916de 0x1be45158413104a 0x19fa10fc00903fa 0xa2e5538a6f147e) (w 0x15fc2b985df1049 0x104e00486f91456 0x1d3479c86f10395 0x245b78a0d0d1e)) (q (w 0x22c420c8bc88397 0x2d441308d311dee 0x287441285af07fe 0x1be45158365136e) (w 0x104e004821f0826 0x365425083250fbd 0x16ac3538ef71f7e 0xbea20cc8270fd2))) (q (q (w 0x404443b42fb8012 0x10642d5864f1f7e 0x26dc50e82fb0fd2 0x104c37c8a2b043e) (w 0xb2c3ae42fb8012 0x1dc0e585ab0d5a 0x28ac17d825906ca 0x104c4e886f9104a)) (q (w 0x7f4004821f0c8a 0x15846f3897280ef 0x24aa10fc0090e12 0x3ed419290112056) (w 0x16ac24e884f101a 0x26dc50e89a90b32 0xc9418d87de85f7 0x2abc1c283871c12)))))) (q (q (q (q (q (w 0xa6c45888af1002 0x129c18144138b42 0x2744464918d0607 0x21c413182568833) (w 0x22c445682591002 0x95e50e829b0826 0x1cac35b837b00c5 0x116c51986d318de)) (q (w 0x10c49086950986 0x95c50b865b03de 0xa8c1b38fb50632 0x28ac2ad85a10832) (w 0x23bc4e8837d043e 0x1f7a12bc9e31d9e 0xc9418d80c50d52 0x3ed443e84191dee))) (q (q (w 0x23bc1b38a1d0b5e 0x278c10f8a2b1d9e 0xdee1308bf084c7 0x21f477b83250636) (w 0x11f62d783671f6a 0xbec21f84a304c6 0x57c39a89d104ae 0x95e03b821f1456)) (q (w 0x3ed45ba871b1465 0x28ac3238a0d0d1e 0x10fc251847d043e 0x10f412b89d11456) (w 0x98e03b89e3043e 0x72c12c83670825 0x27445158a1d0c8e 0x72e322821f087a)))) (q (q (q (w 0x28cc60e8c6100c5 0x24515837d1f6a 0x248434a845b18de 0x72c50b81ef0086) (w 0x191413182fb0ab6 0x28ac21e89d104ae 0x278c0af8735043e 0x28aa021c1fd00ee)) (q (w 0x72e10f8077a29e 0x10e02182579222 0x29a40fd85c90c35 0x10a0fdc00916b2) (w 0x16d475d404383fa 0x2c2fe80e684c7 0x73474b8ecb125a 0x13645d78a7b0222))) (q (q (w 0x37e47c287fe81cf 0x241ae88311e36 0xddc3b286168223 0x85458d42fb8012) (w 0xae45df8f0b0ec2 0x385c73642158e12 0x8d44938237174a 0x416405f82a9056e)) (q (w 0x34403d81ed01ae 0x106415182fb042a 0x11ac2398a0d0bfa 0x28746a187f508e2) (w 0x27445148329136e 0x172c2e489730b3a 0x1a8c09f407b8012 0x1fbc08b87a5155e))))) (q (q (q (q (w 0x416415482c31cda 0x3e408880d103da 0x14541e7807b09ea 0x26dc50e859d12e6) (w 0x1ee4e88a290652 0x2fcc682811710e5 0x1ffc3d08aaf1be6 0x4461948f1b0ff6)) (q (w 0x14840f484771ba5 0xb6c37e41e9996e 0x1efc49041ed8e12 0x7b438d872d038a) (w 0x17f42fc864703d2 0x42c85e83cf141a 0x13644db8a1d000a 0x1daa0e2c9d1142e))) (q (q (w 0x32dc0f4805900c6 0xd8c1af81c518de 0x174c03d811106ba 0x15d42c289b7143a) (w 0x4d4384891113c6 0x16042c4882513a2 0x106202cc0431452 0xa3c239846b01ae)) (q (w 0x13402b82b70aaa 0x31bc72081cd0462 0x16744b985cb0466 0x18e00480f50e12) (w 0xd740318e6f03fd 0x28744e880590222 0x24442ba8585136e 0x28ac41289e309b2)))) (q (q (q (w 0x10c51485810b12 0x3324567892080b3 0x14b45e78a4b00d6 0x3c2a031c00909b2) (w 0x18f437786671c0a 0x4441ae81ef0c82 0x274438489b7143a 0x18c02c86b30cb6)) (q (w 0x15d42c28a2b104a 0x1624488858113c6 0x28a472480431452 0x2b62021c1fd0086) (w 0xc6c12f8e37043a 0x15cc7da8367064a 0x349470b40598afe 0x12742d687a7161e))) (q (q (w 0xd8c1c58ad910be 0x7e2035c11106be 0x248203dc37d026a 0x1a0a0e2c5690892) (w 0x3ebc76641e98372 0x1364280807b11de 0x26aa03dc9e31222 0x70403589bf18fe)) (q (w 0x3924039903b0372 0x7047dd8b7083db 0x172c8b389c9042b 0x7b44e589d501ea) (w 0xca42808e4906f2 0x16541d5852f0062 0x1aa0f6c00911f6 0x270c325807303d2)))))))) (q (q (q (q (q (q (q (w 0x7b457289df133e 0x16242c2857500f6 0x342035c0430b02 0x392448a80f90baa) (w 0x36cc7378ac309b2 0x279a0f4c53909b2 0x16240f48e491586 0x162403d806b0b02)) (q (w 0x23a2035c0430b02 0x242a0f4c90d0202 0x23ca0f6c8e70202 0x7b463f8e491d26) (w 0x36cc1d581e9042a 0x7a601883290b2a 0x1ec0358fb10a2e 0x10c28085810b12))) (q (q (w 0x20346c3887c80d7 0x1ee4d48599093a 0x128c77b837b10f9 0x1fc20f6c367087e) (w 0x8761b38d8f04ca 0x1f3c3dc80411a79 0x34c4020c7bd1162 0x87413e837b0f12)) (q (w 0x2874506864d0382 0xc941b389d100e6 0x7145158fb50636 0x156c2af821f142e) (w 0xc6c0f6807b0886 0x26dc50e8fb5064a 0x167410f8a2b09ce 0x10c4e8806b1452)))) (q (q (q (w 0x19340e28a0c8467 0x244421e823284cb 0x1ac2b08a288467 0x2450b82330e1a) (w 0x34c40e0804085b7 0x9f41bd8a0d0f12 0x157c132821d038a 0x7b403d84430ab6)) (q (w 0x3ed41b383250636 0x1ac16d8a2b0b5e 0x1cc27389b7143a 0x285c1198b9113a2) (w 0x118442b40418086 0x40a03dc07b190a 0x45c0f6c8010f4e 0xa6c11088b10236))) (q (q (w 0x97c03d87230abe 0x1cc7da83670636 0x87c515807b8c96 0x139c4db8a1d0b3a) (w 0x10c4e8806b1452 0x1f5c514421d8082 0x1ea110c00900d6 0x884515807b8b5e)) (q (w 0x287402189d1043a 0x104273806b136e 0x2832020c911087a 0x39640db821d974e) (w 0xc9c4e88073225a 0x14b40fb8d5a8443 0x136409a82211a02 0x10a439f422182be))))) (q (q (q (q (w 0x1e9c10f87ff1456 0x1cc325813f0f4a 0x8ce4db8a1d13a2 0x283427b83ab0429) (w 0x285c11980190a5a 0x161c2bb83270442 0x28a402184d90082 0x1a3c13b404180d6)) (q (w 0x2a9c110c5fb0ca2 0x12143cf8a0d15d2 0x1be2119c9d117ea 0x32b447a42db8012) (w 0xb2c51f8c2315e2 0x2a165c3670382 0x1dd4347836d085a 0x232426482cb141a))) (q (q (w 0x3ed41b383191b36 0x28ac32c83f70e1a 0x16bc50b823305b6 0x160c48882db1456) (w 0x1ac514804113c6 0x1ea43ea42338086 0x363c698827d1162 0x3ed4192831b18fa)) (q (w 0x287402182db1456 0x15cc0358a29136e 0x278c2c189110afe 0x95a020c2330082) (w 0x1ac4f18a291d9e 0xd6a119c04111de 0x28ac7da83191da6 0x1a94698425785b6)))) (q (q (q (w 0x75c455915b1f8a 0xeac01b8c0907aa 0x1a3c83981b71456 0x17ec5d386511e1a) (w 0x10c4e88485141a 0x8cc273806b1452 0x23bc0358a2904ae 0x8cc2c189110082)) (q (w 0x1be45154257942e 0x26dc50e80590597 0x160c488806b1452 0x16600482570466) (w 0x49c38880f31621 0x2b6446484771676 0x31f46c7827d0512 0x3ed418c83250636))) (q (q (w 0x28ac4db8a1d0ba6 0x274457982db0012 0x28a4021850100b2 0x15cc02088ef00d6) (w 0x8cc2c189110afe 0x197c6da404184ae 0x16542978e6f1732 0x7ec63a84d911f6)) (q (w 0x18b448640598012 0x15fc4d785730b06 0xc40fd8a1b1426 0x174c50c805915ca) (w 0x166020803100d6 0x7843c7842915b1 0x70c6b089e10066 0x49e63e86490382)))))) (q (q (q (q (q (w 0x36a45a588ab0eb9 0x9f46c38d1706fe 0xc9418d8c7d024e 0x17e32481c100be) (w 0x1e9c3ff8429103d 0x7ec4f341278f4a 0x1d8c51641c393ca 0xaa457586fd1e16)) (q (w 0x8ce10a878b0632 0xf5c11984631421 0x197c09880550bfa 0x467c5cc83ab093e) (w 0x16542978e6f1abe 0xc40e184d911f6 0x8ce004815f0e06 0x1bc45ff861f0c31))) (q (q (w 0x29bc11642579c22 0x4c402a82fb90c2 0xeac24f878b16e2 0x14bc7378d5f0b3a) (w 0x279426c88fb0b2a 0xefa1b6c0090e06 0xeec3c5437b8696 0x349409f82ad00e6)) (q (w 0x2d74319880b0206 0x1f1c3cf87f90382 0xdb4324889506f2 0x10402c82330a02) (w 0x23821bfc04300d6 0x31d42808fb106f6 0xdfc499899a8717 0x31d444a88130716)))) (q (q (q (w 0x8cc3a885d306da 0x10c324806b0082 0xdb602082f900b2 0x23c400c807b13a5) (w 0x26ec51089e5141e 0x31d4297837a80f7 0xdec21389da86f7 0x57c2e9807b18ea)) (q (w 0x10402c82330ea2 0x1ee1b6804300d6 0x276c1bfc65f1d75 0xdb403d853d1df2) (w 0x39bc073407b8082 0xc426c852f1b66 0x320c11a436d8e06 0x384449486f10e56))) (q (q (w 0xdb44ed86db0cbe 0x7321ddc00918ea 0x39bc00c8a7b175e 0x283c26c852f1b66) (w 0x1c0c01883bb13ca 0xefe1be82f90777 0x2384482874909c9 0xbe41df8c7506da)) (q (w 0x104035804300f6 0x197c347825680f7 0x4fc0938a1084af 0x2724473864b00e6) (w 0x89412b8a091356 0x2463a81fb21d2 0x1cc093813e877f 0x1eec2f141278c96))))) (q (q (q (q (w 0x217c3d287ff0eb6 0x1e7c5748cb10f4e 0x232c039813f07ab 0x283c478865f0e32) (w 0x1c0c1df89bb1442 0x237c4cd805e877f 0x15fc2b98379090a 0x140463a81fb1406)) (q (w 0x1e2c37286368827 0x28b221fc6490382 0x1ad402f89d31586 0x104c4dd8a2111e2) (w 0x15cc27383bf0bfe 0x233a1dfc2f90afe 0x160c48788ff024e 0x31d40c884e505f2))) (q (q (w 0x139c1df827903f6 0x1ac020805900f6 0x5cc5b240418086 0x276c021cae109c2) (w 0x3b5410a405993f2 0x14bc73783ab07ae 0x95c63a84d90b2a 0x1ae00490e9044a)) (q (w 0x14d405c854f117d 0x277c4ec89c32112 0x1cd4119864900d6 0x1640e0825918ea) (w 0x24874822504ae 0x49e16b89fa80f7 0x16d45cc8ebd13b1 0x2034018812700f6)))) (q (q (q (w 0x57c02087350882 0x1674194915080f7 0x5de0bb8a0482e7 0x5dc10985c51421) (w 0x23120c8c52f02e6 0x272c322819b22ca 0x12bc75e84e10f96 0x85416489fb0fda)) (q (w 0x16541d581910382 0x24194803111f6 0x8ce5f282b48323 0x279c3e587fd16a1) (w 0xa2476d806d041a 0x2c25f8207117e 0x276c0e086490466 0x23841098535002a))) (q (q (w 0x6460c88ae513b2 0x3b9413cc2330e6d 0x3be44ec82d7802a 0xefc0c881fc877f) (w 0x10403d819189f6 0x95c24289f880f7 0x43a411281fd077f 0x104e0048c75138e)) (q (w 0x23ca220cc01026d 0x22cc0e08d5906ce 0x45422088df11ce 0xf64002840714fe) (w 0x8640ba84750756 0x1d1c18c8ee50bea 0x1a5457584bf040e 0x1c64131800b0c8a))))))) (q (q (q (q (q (q (w 0x84c29a801507f6 0x1c0c63a81fb0826 0x104203c03109ce 0x30ec5f0441380f6) (w 0x3d22221d0f10883 0x271c0398449979a 0x116e27d88e50652 0xef2220c4411ea5)) (q (w 0x16f43fb87f90046 0xd9c8a88f49104e 0x15e4194845b0816 0x269c4fe84fb0b16) (w 0x61a011c03113f6 0x230c3f786690992 0x2d1c16483ab138e 0x70432482150576))) (q (q (w 0x13ec194802302ee 0x8e472803113f6 0x1cc27d83290891 0x23940118539138e) (w 0x1bc434981c682ef 0x405c30e86210c52 0x2c3416183ab0dc6 0x1e7c3ce8ae9199e)) (q (w 0x4fc0db81b9037e 0x197c0bb8a05225a 0x1214039864b13f2 0xca40118539138e) (w 0x27ec4d389fd09f6 0x7f400488e50062 0xbe4020807b0826 0x19240e08b468047)))) (q (q (q (w 0x286c50888cd11e6 0x81c76d85eb02e6 0x54119800b097e 0x13ec29a80310426) (w 0xb5c01180410826 0x94a011c1fd0046 0x1d1c49484750e56 0x1a5425f8aeb0756)) (q (w 0x541dd800b042a 0xc9c1be800907f6 0x98c03dc36d120a 0xdb457289d90a6a) (w 0x2e1c4f3417389f6 0x1f9c76d85eb14de 0x276c0059039097e 0x14d410980150466))) (q (q (w 0x5cc4ec890503fa 0x1bc4641417386da 0x1a5c4fc87470cbe 0x31d44e383bf090a) (w 0x163c27d81fd02ef 0x3bb437541879212 0xc3c39582350d8a 0x12fc57587471252)) (q (w 0xc400a800b0d2a 0x71e00483fb03f6 0x94e0c3837d09f6 0x242c33481331fe1) (w 0x163c19482130f86 0x17ac4da82788267 0x245213cc5350b8a 0x9e4129858f0266))))) (q (q (q (q (w 0x1040b981fd030e 0x332011c2f90046 0xd9c3608d8108ce 0x1c7419489b7143a) (w 0x278c0af80431452 0x33601180411402 0x197425f851d1941 0x1714099c9bd1db6)) (q (w 0x55c26c80cd1456 0x8c50089e30a56 0x1dc451540cd8082 0xeac66787f882e7) (w 0x5d414484750702 0x81c18c85f51192 0xd9c5758695097e 0x5d646386131242))) (q (q (w 0x1e7c0db8cc5199d 0x1a3c18c813f225a 0x1cc2428a0d15ae 0x23bc0ba853313a2) (w 0x27441a38a5682eb 0x20542548645141a 0xd04464828f11a2 0x2bac34a84bf040e)) (q (w 0x2446386131242 0x2045fe8efc830f 0x232473d819b0546 0x43a2129c8ef21e2) (w 0x44bc50b870d03d6 0x20bc30183190c8e 0x28341d882530f3e 0x61c29989d10182)))) (q (q (q (w 0x2427388ef02ea 0xe1c61d8bf482eb 0x1040ba8a0083d7 0x2742147c023019a) (w 0x3a450b8993059a 0xb24352824118fa 0x1fe45378ae91976 0x209c2ce85bd0fee)) (q (w 0x33b41b386c11e92 0x1d444db80411402 0x3342c585790652 0x906011828f1452) (w 0xd7458e81250bad 0xca466783810756 0xa245068f0d1452 0x1e943ff879f090a))) (q (q (w 0x171473d88c921e2 0x49600486cd13a2 0x6dc1d584251dc5 0xe948968ccf141a) (w 0x1be458e8a290652 0x1e7c09286bf142e 0x2744464918d21e2 0x171447786cd1cf6)) (q (w 0x3341208a2b0012 0x33601180411402 0x17d42f784bf0101 0x90629b8197024b) (w 0x8c0208a01019a 0x16742e28cec819b 0xbba147c911064e 0x28a43cf8a0d15d2)))))) (q (q (q (q (q (w 0x27442c78bf5090a 0x2804295853313c6 0x33448888ef0082 0x184c00542bb8046) (w 0x36f2166ccdf118e 0x3d2429187fb022a 0xa3c47783270e22 0x278c26c80411402)) (q (w 0x8c06689110b1e 0xb5c0998a2a85af 0x13640ab89d100e6 0xb34514858f13c6) (w 0xa3c47789110576 0x8c0208a01019a 0x2e9483684448267 0x18421983670b7a))) (q (q (w 0x274451582d700d2 0x16444f181570ee2 0xb34514858f0afa 0x23bc19389b7143a) (w 0x2804066828f1222 0x18609980230082 0xc9c514882f19a1 0x2de41ae88328577)) (q (w 0x163c51482bb1456 0x14ac29989e313a2 0x2444193813300c2 0x8c0208a01019a) (w 0x4ce0fb84f880c3 0x2b2c0db81c10439 0x23241be8289061e 0x2bac1b389290406)))) (q (q (q (w 0x2040cf85e70d2a 0xdf416681250b86 0x1d4429b8911064e 0x280403080cd024b) (w 0x24420fbc0410046 0x2e8c01180cd058e 0x28a42c789e300c2 0x8c066891103ee)) (q (w 0x2c34080f4819b 0x3b6c4de84c5097e 0x33410eca2b03ef 0x8c50080610a6e) (w 0xdec4c340238082 0x2412020c02305e6 0x144a020c04106da 0x104273806185e6))) (q (q (w 0x8c1318c750ea2 0x182020cebb0cbe 0x197c020815f06da 0x8c63a82631d76) (w 0x1d5462e8bf88083 0x1e3c5378323045a 0x192c20e881b1022 0xf740fe871d00e6)) (q (w 0x26044cb88d9131e 0x2d842ea898b130a 0xeac01882f3162a 0x357c24f80550b2a) (w 0x13643818e6f06da 0x8c5e8859d0012 0x16044cb40618082 0x18417980cd9316))))) (q (q (q (q (w 0x144a030c0230082 0x43a411281fd04ae 0x262c4c3858311fa 0x1c5c36b42258012) (w 0x7c005848b092a 0x248708293124a 0xb1e2c187c28577 0x276c039864b1db9)) (q (w 0xaec1638fb115ca 0x7429c852f04ae 0xaee5f585010046 0xaec0bbc17713b1) (w 0x14bc011822505fe 0x261a15dc0610a72 0xb1e17980cd819a 0x8c030852f0576))) (q (q (w 0x10401182c680c3 0x106004806111f6 0x23ec01182f30449 0x24020853900c2) (w 0x8c03088fb058e 0xccc63c40418012 0x70c035836c80c3 0x2fac12b8a11090a)) (q (w 0x7ec00e89991436 0x8c39a80310a02 0x7ec17f8998803b 0x366200ec023003a) (w 0x7f4035cb7100e6 0x2c4c683c1130a 0x17242e583ab22ce 0x263c06688fb0b2a)))) (q (q (q (w 0xbcc00480311332 0x104011801d16b6 0x26541a48ad6803b 0x12247b185108083) (w 0x21ac36b87a70916 0x3363118f3b0ce2 0x33450b9169090d 0x24946e289210d7a)) (q (w 0x7c38884d921c2 0x3a143428349225e 0x10f44e88e890e56 0x28340e08009141a) (w 0x7e01189950082 0x2c5430286110675 0x408439483d322ce 0x2b5c3478af51c22))) (q (q (w 0x2ba4004871109b2 0x2744039813f0f3e 0x10601189950032 0x39a066cf7113a1) (w 0x340427b8e6f0792 0x283406680e78a5a 0x23bc388801f0082 0x7e004801d09b2)) (q (w 0x2438884d901cd 0x3361c889948083 0x7c1c840e78046 0x7e011801d132a) (w 0x39f411a81551241 0x3cec3228a171b12 0x3d4c3cf8a41112a 0x1c441b8881d1192))))))))) (q (q (q (q (q (q (q (q (w 0xe440e0848513a2 0x2b5c8978685141a 0x23bc5f58e85124a 0x278c2c189110692) (w 0x744ca8a01003e 0x25e200fc0090046 0x35c20e1c49d153a 0x8964e888c9231a)) (q (w 0x39d411281991a29 0x8c600283dd0462 0xaee4e8852d1cf1 0x38d2163c06d0605) (w 0x8945aa8199054a 0x100c0288a170c96 0xf744e8807300a6 0x183473a8f6480a3))) (q (q (w 0x37140e287f50c16 0x54449d8d430e66 0x34407c82b91972 0x1fac637852900a2) (w 0x2438884d90032 0x2d5435b8e4680a7 0x1c4429483dd0462 0x7160048c770816)) (q (w 0x29443e5895d0519 0x1e7c3d18ae91482 0x12e40e281150a22 0x32cc05181690896) (w 0xb1c4648199054a 0x8c4ca80730c9a 0x28340e084d9143a 0x16044f1810b000e)))) (q (q (q (w 0xaec51485891222 0x1624488858113c6 0x435c06d41699452 0x126c07c893b08a6) (w 0x3440488199054a 0x1cc326822516aa 0x14a44e883dd00a2 0x28340b48c6f1a32)) (q (w 0x2444011899500a6 0x16044f184d90b12 0x1c4407385af0ea2 0x7c5148a0111de) (w 0x1843584051803a 0x1e745748a6f0646 0x1c740e1813f0f3e 0x2eec50b405380e6))) (q (q (w 0x36e4db8a1d00a6 0x183424a848b0da5 0x1ccc6e287f50c16 0x32e40a8893b1a86) (w 0x36c06880f90572 0x643f589d118de 0x28a4388875109b2 0x40d40bc40db8012)) (q (w 0x66465980a30672 0xaea003c10b000e 0x28e00388c9058e 0x23d409f8cf90459) (w 0x28740298a1703ea 0x3a9a029c073136e 0x3e449d85cf092e 0xa9402980d10122))))) (q (q (q (q (w 0x102c16388c90332 0x28044778c6f0ea2 0x42e49d8d7480a7 0x14942ea8cc915ba) (w 0x31bc02989d10a5a 0x36dc06d8a0d0146 0x8c4ca871100a2 0x162448885750b0a)) (q (w 0x1d442c089e309b2 0x7c51480e70b5e 0x2400e8a0111de 0x14e00e80e680a3) (w 0x32dc37a80571ce1 0xdcc6378fe90392 0x2403187090fd6 0xf3c0ee86388147))) (q (q (w 0x1ae449080ad0d32 0xdcc7f4876d0e5a 0x2477883450146 0x18c72f89d08147) (w 0x1624488858113c6 0x3640258090815b 0xa9400384530152 0x126c25388c90332)) (q (w 0x28c2ce8973015a 0x18c4e88023132a 0x162448888ef00a6 0x16044f180511456) (w 0x74500801f1452 0x16fc2e18c96800f 0x7e1d98420803b 0x13e40998a7b1091)))) (q (q (q (w 0x12e00484d91cde 0x278c2fa858f060d 0x28a40ab8533098a 0x25fc36340518056) (w 0x179c50686710382 0x28a450b804b003a 0x7dc27089110056 0x12a029c52b0c26)) (q (w 0xed4012404b8a56 0x45c08d87770132 0x1e7c3e387ed026e 0x28340e0856d18d2) (w 0x12c2df801d04ca 0x184c46480530c46 0xcd44f1852b1e7a 0x28a44db89110b1e))) (q (q (w 0x274407380730056 0x1c011899500a2 0xdac134402591de 0x3d546dd404b98fa) (w 0x417456c81e104fe 0xc8c00f841f07c2 0x1e8c5748c0b00c2 0x126c4648bf50f3e)) (q (w 0x26dc50e8eb31cf6 0x162c2bc88ef00e6 0x940ce84e113c6 0x39c325802b1452) (w 0x8c4ca805113a2 0x31f46ef4053800e 0x2ba453780610646 0x26dc5fa879f0f3a)))))) (q (q (q (q (q (w 0x1714515858b0af2 0x28a450b80530b3a 0x67427089e30056 0x14447780e7004a) (w 0x14e0038023132a 0x2a9c11a869304ed 0x36243cf815515d2 0x19441e8892117ea)) (q (w 0x121450685690bf6 0x23bc0ce84e113c6 0x9da051c00913a2 0x2fd43cf8ae9154e) (w 0x17ec05180810d22 0x121450680530ca2 0x940ce84e113c6 0x23bc02889d101ce))) (q (q (w 0x960038023132a 0x261a028d0cd11c1 0x14e1b688fd0b1e 0x144a051c2f30049) (w 0x2bac34a81c72172 0x17d4109826318ea 0x54119800b097e 0xbec5c640ad8a6a)) (q (w 0x2c544c280550f16 0x39bc0ab80750756 0x14d438184d90b2a 0x26342fc82791332) (w 0x3660048031131e 0x7f406c84af0a25 0x28c05680ef00a6 0x2c25f85eb0b3a)))) (q (q (q (w 0x14d410980150466 0x1e0118007004a 0x8e011899505e2 0x3a5c291856b1241) (w 0x1c17c8022804b 0x134c2688c7a800f 0xecc0348ccc8047 0x46342538c1a80a7)) (q (w 0x1762051c9d11192 0x7fa06cc0cf0316 0x36e26c8db71cf2 0x1f5a073c36712f5) (w 0x217c51485db0b3a 0x1c3cf87a71106 0xa5c6b640ef8012 0xe1208dc5db2386))) (q (q (w 0x217c40087e51c2e 0x1a408b87810236 0x3bc09c813f0076 0x2874003914f1456) (w 0x24444ca8327136e 0x274450088ef0722 0x176c2ae85e08237 0x1e9c52887ff10be)) (q (w 0x1f12099c79f0f4a 0x4e409f8261022e 0x217c40087a7070e 0x16bc5c98325123a) (w 0x26dc0038fb506ce 0x546500899513a2 0x1fe442a8d691e35 0x4cc19487850272))))) (q (q (q (q (w 0x2a8a0b4c007136e 0xa9c0888bf30312 0x4cc2ed8ff5052e 0x1be40b48a288223) (w 0x28044ca81511456 0x23bc1c8811b0012 0x346459f89728237 0x4e409f811500ba)) (q (w 0x14b48a78a2b01de 0x69a0a8c711132a 0xec00d878f0fca 0x4e409f883904ba) (w 0x11ec2b383850712 0x176c2f087f90f3e 0x5444f18b43172a 0xc9c4db8a1d000e))) (q (q (w 0x54617b803b932a 0x149407c8afb0215 0x1c442ea8c6f01a2 0x244426c852d1cf2) (w 0x28aa07cc00902a2 0x406451482db01ce 0x1c07c89e301cf 0x46c0a88911132a)) (q (w 0x3e61c88a0111de 0x2ba45538bb91fa5 0x217c5c98a2a8217 0x1cc09f87a701de) (w 0x280407c800713a2 0x106488804111de 0x3be10f8be31455 0x3fd456c84e301d1)))) (q (q (q (w 0x217c03083230e76 0x1e9c5748a510f96 0x16842d5879f0f46 0x1c740398a37027e) (w 0x3bc41a282268237 0x28dc08d859d1456 0x27440778a290146 0x23bc4db8a1d000e)) (q (w 0x2402080f91402 0x332465c80d08147 0x36c38880251cf2 0x9626c852d0baa) (w 0x18c0128e7918dd 0x1044ca80a30a5a 0x12744118a2a8147 0x217c51485e1043e))) (q (q (w 0x1e943d381330ffe 0x27440398a37027e 0x10f44db8a1d000e 0x3e450088ef0146) (w 0x360c5c940418082 0x127440088228147 0x2e5c5b48b67114a 0x285206dc3290e3a)) (q (w 0x1b842698417081a 0x13ac19085e1142e 0x2c3442f822120d6 0x28345748aa7172a) (w 0x14c3cf879d0f4e 0x27445fa848507e6 0x124451489b7143a 0x1e9c198831480a7))))))) (q (q (q (q (q (q (w 0x217c5a1836906d6 0x3be2d78b931b5a 0x42c42a907d0bb5 0x1c241158dff141a) (w 0x1c4ca80ef1456 0x124451489b7143a 0x278c07c88ef1402 0x40e2077c0090082)) (q (w 0x1e7c5068a9515da 0x2f4c01d8b950cc2 0x14c077837d064e 0x280407c8a1d000e) (w 0xee477804113c6 0x38bc074873b1451 0x127416281b70372 0xc642f086e50dba))) (q (q (w 0x2e5442f84eb1cd2 0xeb45748aa714a2 0x332c3cf87a70756 0x1cc4db8bf5146e) (w 0x1c4e88485141a 0x1044f18a0101f2 0x3a84540405391de 0x13ac278873b0dca)) (q (w 0x3be5748aa714a2 0x42c42a8b930595 0x1c1a481af141a 0x42c077411b8012) (w 0xccc5c9871d10aa 0x2f5c07741518352 0x89c46440ef954e 0x42c07741699ea6)))) (q (q (q (w 0x54451581690f3e 0x28a40d483330632 0x2654029840b0236 0x278c50080f9000e) (w 0xec48888ef0082 0x278c01d891101ce 0xee50080070082 0x59c0df814d16ed)) (q (w 0x41ac3d7912d02c6 0x10609f879f15d2 0x1b644b986931de1 0x14e0048661159a) (w 0x3d540c08285019d 0x52c0368099026e 0x39e2e58ea8819f 0x14ac4b690b30be9))) (q (q (w 0x2d4c00f40ef8346 0x463409f401f8766 0x149c6e8800a81f3 0x2411a411b8a66) (w 0x5a6004883082a3 0x22d20bcc009067d 0x241d341818012 0x58600481608313)) (q (w 0x8120c5c0091b89 0x246ba41998012 0x6be0048f388353 0xdc20e2c00918c9) (w 0x2460e41dd8012 0x81600490e883eb 0x190a110c0091e69 0x246ea42258012))))) (q (q (q (q (w 0x8ae0048ba0844f 0x1582116c0090521 0x2413642318012 0x8d60048bac8467) (w 0x3bb2130c009075d 0x2407942638012 0x1e6004807881e7 0x2592132c0091639)) (q (w 0x241e3426d8012 0x9fe004868a84ef 0x2b72142c0091851 0x24317428d8012) (w 0x5e00480168523 0x168a0e4c0090391 0x2400742978012 0xae6004869e801f))) (q (q (w 0x198a06ec00901b9 0x2413542bb8012 0xb1e004873884d7 0x82a004c009004d) (w 0x16f464c4027a02e 0x27427980e906d6 0xc8c3a0814d0132 0x1edc0b1816700c2)) (q (w 0x1e743d78ae914a2 0x1c7419a81370f3e 0x27600e8c9a8133 0x1c2ff8099022a) (w 0xac51489b7143a 0x1c4447780cd00e6 0x67448880ef1192 0xb2e01d899509c2)))) (q (q (q (w 0x58c0b380c7019d 0x1fbc3cd87a50f66 0x7042f48c690fda 0x22063c33500e6) (w 0xb2c004ca2b0392 0x232448880c7141a 0x1c27080ef033a 0x28a447789b7143a)) (q (w 0x33401d89950056 0x1e7c5fa40c793a2 0xcd4077cb95019f 0x26540158a29000e) (w 0x23bc06389e30076 0xd4c75941c9819a 0x1a4c1ee86210c8a 0xe5c16f81dd0a52))) (q (q (w 0x12a165c19d0e22 0x2b6450b80b703c6 0x248423b8569196a 0x9ec0c5829302aa) (w 0x26dc50e83d10596 0x12a165c4d1099a 0x2b6413d8bdb016e 0x2ec1cb8a17196a)) (q (w 0x188404b81dd0ca2 0x12fc34884751bf2 0xb140db82cb0102 0xc6437284d309a2) (w 0x302c030832309d6 0x2ba45538b950f36 0x1e841d583b3075a 0x3e4665879f0f46)))))) (q (q (q (q (q (w 0x26dc50e8007018a 0x2834039802b1452 0x274406389e3090a 0x24440ce80cd11de) (w 0x12e01d89950392 0xb140ee81b708b9 0x13ac18c86e51c4e 0x33c5748aa7172a)) (q (w 0x2654003804b1192 0x31c4f18485141a 0x244406688ef13a2 0x121450680090392) (w 0xec4e880c713c6 0x262004c0cd132a 0x46c464811500da 0x1b1c36186910346))) (q (q (w 0x26dc50e80070ea2 0x8b438885ff098a 0xac51480cd04ea 0x198401d88ef132a) (w 0xa74029404b8012 0x13140258a2b04ca 0x12e4ca803b0012 0x17e463e802120d1)) (q (w 0x17d2010cb710c92 0x285c8718e5d072a 0x1a1434486870042 0x2874003871d0e82) (w 0x1314299840b136e 0xac5148911066a 0x45440c4053941a 0x68c37988c914da)))) (q (q (q (w 0x28ac2e28e6718e2 0x4240a5814900a6 0x1ecc452816302ce 0x1e3c58688670f4a) (w 0x31a43f387ed0fde 0xcd40258a0d0382 0xac51480071222 0x244ca8533019a)) (q (w 0x2c2025c8ef0076 0x240258053833a 0x148a004c03b132a 0x14ac8048c27051e) (w 0x2401d89e309b2 0x140438482968097 0x2665ec89e2812f 0x2de295801d0599))) (q (q (w 0x40f205dc03b0182 0x244888327000e 0x31e01d8173018b 0x1c05d8a290132) (w 0x1ba480240bb8012 0x278c02590091f32 0x191c697404b8076 0x9c43cb8a17013e)) (q (w 0xa8c15681b7183e 0x1bc53a82c902ce 0x219c02e918d00d2 0x20d4665878f0f6a) (w 0x26dc72583b11072 0x1be19388ef13a2 0x278c02580c71451 0x244405d8a0d00de))))) (q (q (q (q (w 0x302025c009000e 0x740ff406f8086 0xec26c852b0fd6 0x1c0378a290132) (w 0x7602580090076 0x278c1d88c2504a5 0x1be01d80070086 0x14ac0fb903d1455)) (q (w 0x24194803b000e 0x1bc04cca290132 0x1c025801d141a 0x278a00ec9d10012) (w 0xa3c166404b81de 0x1be01d852b0012 0x1bc51480c50439 0x2444193804b0a56))) (q (q (w 0x74004803b000e 0x25c515404b91de 0x278c2428175141a 0x2744004803b0086) (w 0x1c04c804b003a 0x6a42f2401d8012 0x12e29988c711a2 0x17d402582a30349)) (q (w 0x241be84c505ee 0x1be01d801d0a66 0x1bc51483272079 0x87400380091222) (w 0x1be01d801d0a66 0x278c299818711dd 0x1bc01d801d02ae 0x25e194903c80df)))) (q (q (q (w 0x1b34515806f1452 0xec00e8009000e 0x9bc11686c4803b 0x410c33082751626) (w 0x7e400e403b898a 0xe62004c00906fa 0x12444f1401d8b96 0x266178800880df)) (q (w 0x49451540bb932a 0x24060c5370ae2 0x24440e580ba818b 0x2ec8a78910818f) (w 0x475c24e8c5a819f 0x1fe41b181630bba 0x220c0d887b3155e 0x80c077c3270f1a))) (q (q (w 0x33c515897308ae 0x2e8c2ce80c71452 0x24444db8a1d000e 0x280400480bb13a2) (w 0x33e24e841a818f 0xe0207cc2030011 0xa24253807101b2 0x244403b80ba81b3)) (q (w 0x5ce10f81099402 0x5cc51480c700dd 0x40f4514406f9222 0x1c0da80c51456) (w 0x2ec0378911064e 0x1ba062c009025a 0x30605d80090182 0x3045148c3d0439)))))))) (q (q (q (q (w 0x14dc48880c513c6 0x82037c00900de 0x9140a6814b0292 0x1ecc79d816302ce) (w 0x1fbc1db8b0d10ce 0xb2410a87e70fda 0x1dc48840218382 0x28a40e0817c80ef)) (q (w 0x2e8c10f8a0d0b3a 0x1bc00480070032 0x86a060c911064e 0x37fc566808d049a) (w 0x2dfa062c2a12182 0x21e45ed877d04fa 0x914346814b0292 0x1ecc79d816302ce))) (q (q (w 0x1fbc1dc87cb10ce 0x192481c82150fda 0x30cc0628a0d0382 0x26dc39a87270d2a) (w 0x115c193837d143a 0x59c3cc8c90818b 0x1ecc5f091d70fb2 0x1e343fc835f06c6)) (q (w 0x28a41fe88210362 0x115c06089e3018a 0x745478d0b1242 0x1dc38480f9025a) (w 0x1c50b80bb064e 0x14ec2058911143a 0x1de500800900de 0xd6c58886f71cf9)))) (q (q (q (w 0xfdc386853b025a 0x1bdc68584548183 0x316336904b1bf6 0x1dc32c83f70212) (w 0x1de004806f0a76 0x31e03b81250011 0x23c64083ab07f9 0x2429d800705ee)) (q (w 0x1dc0ab89e31222 0x23e0638a2900de 0x40e408d84d71419 0x22943c78711011e) (w 0x4b40638a29172e 0x28ac04c8995064e 0x1dc4888009000e 0x1bc03b86cd00de))) (q (w 0x22a459289b8811f 0x1dc262808f0356 0x1be004806f0a76 0x2154354817115b1) (w 0xc9418d825f0dba 0x84466b85db123a 0x1de2d78fb506ce 0x8f93c6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,1805979735667294212),(3,14429167669),(4,136353871495221),(5,14631420108),(6,8560081975006121230376),(7,140204712927447),(8,1121520017173307552),(9,1013416029232005144),(10,136904298913999),(11,8301723966934272868380),(12,15369674953),(13,27808430067874118288613381),(14,77078171553880899432136776),(15,31435465893739874790612997),(16,172881056756119170447198071400549425946653),(17,32040334631918460255920197),(18,628948501622899022710829195414),(19,3300654586388159899672982579552849538878341124),(21,16980385985),(22,1031448024290336973),(23,341684707284274555806393549352441309732905),(24,2040039),(25,51177428028172845508226540979454287876),(26,15504023604),(29,9372085526059359592649),(30,9187505487084370067540),(31,16979255381),(32,1182064732394664517314975906574187946185981960),(33,1139534415213011101),(34,8412152194057900466201),(35,626454483229301984297926991880),(36,1139537709519003701),(37,9335097460120071250096),(38,9076770979996406718599),(39,9335169517714041733273),(40,7822122132365992763416),(41,9150598488687086411933),(42,9076770979996205637767),(43,1107994922492248199),(44,76472970774283145114812500),(47,95044010285573654491657997639353773731454627634028569),(48,1387177408263987241),(49,9408956488511255027869),(51,2213848002167801323525),(53,31133566426179750328606745),(55,136353871527989),(58,65289853518026861104382016),(59,21103644623548494497910622544781123637),(60,534853873601235722806479700113),(61,2821383226240475567912657930600190903660748841),(64,1117016417613045964),(65,7969700589106730508421),(68,110510113595432),(69,76472970765273749857050711),(71,337595335103587750111809143717294246469685),(72,7379382251952721133609),(73,900803498022608937),(74,5132058767558347808823805551616052),(75,572025878327337013),(78,9076829532289255514262),(79,1207024624592855044),(80,564538440425052069116923682841),(81,4685909894465293828104),(85,7674638256168252833927),(86,76473745582602129200644149),(87,69219305189672520131387545),(88,1117016417076060320),(91,1139536614907371733),(92,8302007728896847519828),(93,136353870774325),(96,9371986444118107168921),(98,5172628537316882413029175491870873),(100,11806281034482084618249),(101,123709554925713),(102,16643522600),(103,99135754595091017147949124),(104,9798992004),(105,467994533489602041545992814728),(106,255041944922882352690147565590),(108,58492522859078168159205406148867203089),(109,21104029996758604115306912148063952937),(110,8523170473009478852740),(111,211029054255711108461383086262315783107970575255330844),(112,139104932773974),(113,1130498624762978356),(114,102265387180181),(115,140202162643134),(116,32946918338680239438708780),(117,8449410521610939695156),(118,436899197473046557),(119,1393940870750534647453278591457141921809768477),(121,64987179291706597158600849),(122,9408875425917187055816),(123,210015244525627),(124,136353870684200),(125,117107988783156),(126,563003286044237884),(127,5699666615676275420161756730236981),(129,435607955214782188190436114303638191620102),(130,1616847795590176809),(131,1148544913942257870),(133,15385039471619370033193),(134,117108525670452),(135,117107988668468),(136,479138343962291102029631371005531292639250),(137,140202833830081),(141,9076811512392449597590),(145,14648255077280830267396),(147,1139537160098857056),(148,68009936571630681253355656),(149,1008922871139590228),(153,84931650950845872730546229),(168,12483674284),(169,136353803935839),(170,986394433817002141),(174,983027764680769056539849072665),(176,1148553159809441964),(178,2693517401725944012825),(180,17114325164),(182,573052787948141379859885676550055677730841),(183,14905446628856040898589),(187,626472923775783165261521526825),(188,139100905914420),(190,37782510954696407897251876),(192,1013427027636813958),(194,3800421139085892427805),(196,116008275722372),(197,12953534641),(199,9298280477632389251097),(200,623997043364909738834084241461),(204,140203236270257),(211,6247244621162532862840330510188548),(213,1040449724912705683),(214,1144041864137384101),(215,1139540459775164573),(217,76167935017930529062690840),(221,572025878663045185),(225,38387896242242555669504073),(226,77077544414117043620905126),(227,626472923812676642417850884137),(230,609136020532996767301737037958),(231,136904567431369),(232,125905692565556),(233,1130529414310109317),(234,125905155432500),(235,774709854475821097),(236,436896997912944662),(237,1026915284114505769),(242,1013428677374091409),(243,1878069768050090020),(244,338957130970386367362445049009011712819224),(245,74960779806504556513533977),(246,71947041400341473385902101002742546438),(247,15503515688),(248,8781505959783715446919),(250,1139548710005170348),(251,140202833805527),(253,140204713124055),(254,2039848),(255,9150584978438899777668),(257,1253416),(258,16979968157),(259,1013428677172764817),(263,47834460495901),(264,572024229395660865),(265,136904567431383),(267,139102516387892),(268,900803498021822473),(269,7084346957107567919145),(271,140204713115863),(272,140204712632477),(273,307041168527758110209454997532),(274,140204712779965),(275,17114833129),(277,16979968052),(279,16980074548),(280,140204713099486),(281,12819341489),(282,17114579116),(284,1441321209911746605),(286,103915459944500),(288,1117016417075699865),(289,97020982920442816758251573),(291,1585335794821365789),(293,130857454665901),(295,8449581681490282053765),(299,9335174023509872910377),(301,115465624213968196416708655),(303,4685936918815461417022),(304,9408879933364702134444),(305,12483698833),(306,140202833797292),(307,119860929085644),(308,126941269622481847775969294),(309,1148544913673625790),(310,1148544913673625793),(315,71335220521904399715983500),(316,140204444491991),(319,77078356160950272977076413),(320,40878426359450087458611458900663386260),(322,17114833087),(323,63144820480369490933441471402446692412),(325,1032566819040810269695499903038),(326,968384434159108228),(328,9408879935014238224577),(332,11879686184),(333,1720444883154198590),(336,1031443075682607240),(337,11879456808),(339,193522435891291),(343,127008962355364),(344,1466420),(345,842263300809064500),(346,1121520016971981000),(348,8301904132362797957277),(349,1148555909259911376),(350,841829452995819733505047314436),(351,32644834507276464907788329),(355,1148557008570081332),(359,12684795956),(360,11074183220),(361,4686022494354267422768),(362,846774597487591476),(364,15089999660526313381934),(365,140204712845469),(368,3133424859191332728320037192133794054908706841),(369,139654687866904),(371,1581108),(372,426024),(373,1253428),(374,563003285842878534),(378,123708548259985),(379,15638011944),(382,257522056057354327554863267881),(384,980554901198310718406918766658),(386,8302034750497564631185),(388,1585320400987480137),(389,436899747228860438),(390,1148541615004549206),(392,37782658488106155097006109),(393,1108009767241474203),(394,693278460969264193416408145945),(395,2576175536713622932381563565350958),(401,169333179768885),(411,1585336894333083677),(414,139100905775156),(417,139101174472756),(421,5152358512251300075353120095928455),(422,16979959860),(423,972894631594532916),(426,1135012671898640437),(427,1878069771338522677),(428,139101979516980),(438,9187446939735699947573),(439,8377249242904642378504770446499865),(442,1148555360443310255),(444,876630),(445,76776124719549716574675101),(447,136904567357655),(453,5152358512251300070817630536761368),(454,11363757354887399415837),(455,16710942744),(456,1581096),(457,572024229194113084),(463,1540300898059345987),(465,186922815889437),(468,8458074319959292453412463599534124),(482,552186547448562092710214901893),(490,46691283527549217101363653676062023705),(491,1026932878649892996),(492,1026937276696404100),(493,1026937276964839556),(501,3800421137434477273095),(502,51682885181459),(503,53174799220554466331840348733311361049),(506,435582200996393644221407934470768676053050),(508,37782510954696409709330492),(511,97020208170713515693719577),(512,1148544913740783751),(514,1031444175261311109),(515,626472923443480499383949598773),(516,9187478466036428816584),(519,1139534415010627648),(522,75264709114047156185727048),(524,9150485859656759230489),(529,954878033323925636),(531,5132066193082262229850078413594677),(532,15938558894019246301263),(533,59485508650031222213458178638443257922),(534,139104060399804),(540,31133455808773400778055687),(543,3800484189480340070441),(544,292766963879583761),(545,2693517401725474119697),(546,15053020595190753755202),(550,1148541614333436064),(552,9408974512256620175567),(562,1062182780246930390111800762393),(564,4021840619162602684460),(566,117112150016204),(567,8781573520375263109284),(576,1044961020786090036),(577,119687567144357779625836585),(578,454910296507981865),(582,77078208528443739909718206),(583,968378385436033159),(584,68725181423645),(585,1148541614534811808),(588,609136323133350497794323972231),(594,12986944728738600427537),(597,106397868775004646683508752),(598,262472305868950137102397882384),(599,136904298913993),(602,2576175536713327825012629216698421),(605,1585320401457307733),(606,70617793114729892649027562768291143746),(608,15033171992),(623,1540284404982276118),(624,123709488275616),(625,89464237222577361268318233),(628,126034354081518715711144013),(630,1139547610291863716),(631,3394583748519789797384),(637,138555176222816),(641,20937876489859058136833828505528745992),(642,14093884498193162969135),(648,1261048030589820950),(649,68916594038346598693904425),(653,76775349870719781553152165),(655,1445725305884565583),(674,2213847999418284032008),(680,139104865665236),(681,1139533865390080096),(684,50476379540005569981259798),(689,8376949633909195151592244694401028),(690,15385147560759608909850),(692,127008962699471),(694,1878056573977665577),(695,572025877991792693),(696,1148557008301654231),(713,126035128835760413234176053),(715,4685896368825488080947),(717,11806479192864413949969),(730,16712015912),(742,3800452665380647936007),(747,1148541614467678398),(756,30528070440149266177794056),(758,8302034751047790207121),(761,77077323008157658444341334),(763,2150190464163756914855506216394793),(766,15436906723),(768,4828284216538656316666435257155900582643572754),(771,6490680590218210865775342848057392),(772,9408879935014238273736),(775,42374172972746327403024976074647937065),(777,123709555400911),(786,16711950537),(787,125908041441320),(792,118761551192116),(793,123624471543818438381576233),(794,3837359664329499680776),(799,479170744280076426255796091080669873537065),(809,981893031400808581),(810,1013427027636887685),(811,1265580220942393389),(813,15638257704),(814,631418941572179510276503748808),(818,99135717629532080812924953),(821,69825498636373),(823,1531279404482338889),(825,89464347903039054343864345),(826,487301963811353665401371977905545115148325),(829,7933000741446751100981),(830,3726656680789190844424),(832,140203236532443),(845,1013427027636887699),(846,76473007492139706985095220),(848,69122431909304874053482025743905136658),(855,120411020501140),(856,519972560299817519759766127567471764783148),(858,76170739305850545184874537),(868,123709689569484),(869,8458012418422933938069032061526022),(870,140202833797321),(877,9335174023512558469308),(883,15385134050510213914643),(885,1071980420131061933),(886,8302016736649750872224),(896,1148554809546907861),(905,11363649245956354228265),(906,1040450275608535175),(912,8458527413569567915116554631888940),(920,3579439762829638192208754087988385202726838297),(927,435582533303392589543607963695422059651101),(929,16643522612),(930,465523891983560647902682038612027393589252),(940,7139717697535322551235190590914604),(943,38387232159450403762200638),(947,1031448023216292013),(950,140203706269886),(951,1265581320789745743),(953,89464237222577360865640456),(954,1108012517295775942),(955,49183545467200383874201322732220628996),(956,391842307055493139),(957,62870636653085369849487502),(959,1823994134176776196),(960,1842008532686258180),(961,119996218165282677155110930),(962,1878069770264739893),(963,51177427936564980738660442645259665412),(965,3800484180133484576809),(966,1927609366165815349),(967,3547445),(968,126035128835757662777286697),(969,124825428261900238379884582),(970,89464237222577361335427080),(973,3481873),(976,3449113),(978,3514649),(979,3547417),(982,3350811),(984,3434459057412439687420889861312265125129150468),(985,3514653),(987,3383583),(988,3547423),(992,4685864848026679713817),(993,68916151118271621449981980),(996,3449129),(997,3481897),(999,3547433),(1000,4612172453921891459101),(1001,8322211925),(1002,1783483730447679532),(1005,1842030525603495980),(1006,70125999554385140944257157),(1009,14942340130748496445506),(1013,1031442526463303813),(1017,12618036865012607639574),(1024,3547457),(1025,7748194943147648823083879971110956),(1026,140204712870094),(1027,7563957790077264994440),(1028,3318097),(1031,1148545463832068136),(1035,16912449588),(1036,1261030437330010129),(1041,3568292112821534112499934936021202642653323305),(1051,1787965337157812228),(1053,40878142403238241188206586428999933977),(1055,3579091736498750930966),(1057,3514711),(1069,3800466178931396591689),(1073,1121531562515243221),(1075,3481957),(1078,1121524414547656776),(1080,3449191),(1085,2535563673064374704558034179661849),(1086,572010484359241776),(1088,4685936913317500362777),(1089,1878069770600226845),(1092,8412679184485817327657),(1094,1585320401457242185),(1097,114859759342613973703311405),(1098,15385724025360873857065),(1100,9187455935386055524416),(1101,31435023117833409453539336),(1103,172881056634404904272801227465333502320657),(1107,436899197472710678),(1108,1040455222470844551),(1116,4612235513111626752041),(1117,1134992872366907445),(1123,1139534415481471191),(1131,517285692445210994337682371364177278681104),(1133,548888),(1134,1720444885033271343),(1142,63473212966837899587181743815665336364),(1147,6247244621162532862840330510475270),(1165,1013431976445812881),(1166,4685968444013859799102),(1168,136354073264332),(1169,38552277399015948238422725936553730244),(1183,9408960992110882447510),(1187,140202833731744),(1190,136349710737540),(1198,1387177408666705956),(1204,60452046936892939937783861),(1205,64685353331873199203819573),(1207,3579060207452598640665),(1209,1148554259388358860),(1210,138552828133500),(1211,2039860),(1217,1071984270032773325),(1240,1724948480633724969),(1244,136349240836228),(1246,140202833805519),(1248,250091696365813772688004620293),(1255,11363464594523139940357),(1272,6491064351629503831382833722892313),(1279,12618144960200965808201),(1290,3991977687542609296293890848450006720660520964),(1295,122113314269300151913193513),(1297,2150098845719447346883892655210500),(1299,89464348029149190027550728),(1303,12618036868861838114889),(1306,53332153073689),(1307,3579091739247060000793),(1308,1720444885033271358),(1309,154494604845138),(1310,14021056788617746849869),(1312,3416421),(1313,423386198426460182),(1314,3468379737509561810952),(1315,436896997308571656),(1316,1540284404713701401),(1318,3383639),(1319,2810185),(1320,3416445),(1321,2398355985748044693540),(1324,9076843029336255266888),(1325,4685927894022745399337),(1326,31133049971391629963239446),(1327,6247244631740855199448113017634822),(1328,28412966863747914364272657),(1329,1540282755446104086),(1330,138003206545556),(1331,1139547610292166869),(1333,186923151450197),(1335,3383679),(1336,4685909894469454905366),(1338,1387144422915194909),(1342,16980566252),(1346,119307279958088),(1349,119303454654488),(1350,17114833084),(1351,1148538315999994006),(1352,292768064666279944),(1355,123709958062281),(1356,2892119),(1362,37780887443024900887068680),(1363,3416405),(1367,3514721),(1368,3579091739246523285552),(1370,250083535267882063511752671273),(1372,1148557008301678808),(1374,1148554809748234455),(1379,14056914437307206746182),(1381,2398355985748044677156),(1382,125907840344240),(1384,123708548317337),(1385,136905774579798),(1386,1148557008301629492),(1387,16980418748),(1388,262470492037476332793191841836),(1392,123709488275604),(1393,9335115469570778382486),(1395,105015844151461),(1396,3416373),(1397,16980222140),(1399,9372062935482716618805),(1406,9372085527150213128245),(1410,14362550358),(1414,3383655),(1415,29319919473868719998050326),(1416,628947897159993720095716720790),(1417,1139541563179573456),(1419,71335072902910316207382673),(1423,15237582613719651172374),(1424,10478313637150787346444),(1427,4612235508163488948260),(1428,614085967227612881314546647188),(1430,1062975421241958576),(1431,136903425425432),(1432,4686035995257544884284),(1433,1148541614736212128),(1435,106397573658627413568462856),(1437,846763051877277829),(1442,136902083084340),(1443,3837215523849770311697),(1446,3449175),(1447,3137879),(1448,175930383802416),(1450,31435650401713008532832264),(1452,140204712845519),(1455,2398355975300804952081),(1458,1139534415213011132),(1459,4612235510914550038588),(1464,13134545706772720951337),(1465,4686022487209388245054),(1466,572024229395562561),(1469,23689633800),(1470,1126035161941164219),(1473,3579091739247999860806),(1476,76473265985269512959197236),(1477,89464237222577360865640473),(1478,107598124629397786098835497),(1482,1878051627853119541),(1483,1711437685778513980),(1484,136904768676053),(1485,3579091739246523301948),(1486,3514697),(1487,1121520016569286852),(1489,122060220833945),(1491,139103724937380),(1493,4612235516959917588540),(1499,1013428127953821748),(1503,1126035161941188755),(1505,623979814585573784367605579829),(1509,1013427027636887697),(1512,136903425425472),(1516,563000536660975669),(1517,2150190453584585897409895756611588),(1518,136903559659584),(1519,6653125571957956327228293180325929),(1520,1441187618913329169),(1524,1013427027905683604),(1529,14610298737421724516418),(1530,1261144248527691801),(1533,1139536064413335652),(1539,1044962122512515238),(1541,3481929),(1549,436899746758729736),(1552,1720444884831887425),(1557,18791194649),(1560,9335092958719668560078),(1562,4612068869477637496854),(1563,3800421139085892329497),(1564,15053034108739421585474),(1565,2629913),(1567,16644251712),(1568,102762605791365006472323078),(1569,1148557009711120574),(1571,2398346974700297912356),(1574,89464347903039054343880729),(1576,13208364209916567248966),(1579,8449590689239293116622),(1582,11363757328498919055401),(1583,115758705980227952252215369),(1587,12581147876616525348872),(1589,968391031027638324),(1590,959382182840803380),(1591,136353871487108),(1593,423388948346871830),(1594,16711868617),(1598,314470321470415540720478142508),(1599,140204444524760),(1602,2515281262251981731508037960089628),(1604,1441220604597739537),(1606,1010196854899879905402200621122),(1610,123709555318944),(1614,139105000005820),(1615,9408911461310067622054),(1616,140204511650014),(1617,5760466798533574741501831530389521),(1618,1139547610291929276),(1620,4612122915424361234461),(1623,1139537163924963430),(1628,118207835963539),(1630,1720444885033214017),(1631,572025877991792700),(1633,1130533264211607716),(1637,414377899525873672),(1639,1878047778421571637),(1642,8377266591295115421459993787416598),(1643,572010485097603134),(1644,1148541614735728785),(1645,8052730660229118212312928069328921),(1646,1585336894333083733),(1647,123709958062285),(1651,4612122919273859915805),(1652,172881056634404904272801227475779668123673),(1655,99135643833552435346219033),(1656,1585406721173233756),(1657,62871559003799854209179781),(1659,1788082988123496473),(1660,3137817),(1662,1585335794821406800),(1663,980554900497293909560847351874),(1665,1711436584052072507),(1668,32040297616812779986280454),(1669,136354073288905),(1672,99135754491495030840434713),(1673,262470492148165809933201719312),(1680,14020088505352482988085),(1681,16711852233),(1682,153934379556869),(1689,8032705751221024315005589015511069),(1690,1513259508011958288),(1692,210015244607582),(1695,140203236507838),(1700,99135754491495030974652441),(1703,1441221708136063035),(1706,3726571094802541387801),(1707,175930249584699),(1708,257513593465923049908695498769),(1711,118761551274131),(1712,3837138962656105013256),(1716,1585320401322893335),(1719,1148557009711014095),(1726,108202698242201285109817351),(1728,4686022485558174400572),(1730,38387896201692564689477661),(1731,14905446628855839596585),(1732,127558852821167),(1735,572017632325673008),(1736,68725651284027),(1738,4685968442362645954608),(1741,292768063391211537),(1742,4686035998008136097852),(1746,9261373541367982907558),(1748,122408425186410819356295234),(1749,2576128492272046993798198600974340),(1750,4685909895568832315421),(1757,31433842382079911780335624),(1760,1585335794821341201),(1761,1585335794821480477),(1763,30528845324997551448072214),(1771,2211045119104011747347490360803356),(1772,886464203882927368394676707396),(1773,51682885672985),(1777,7564011834922329342097),(1779,17114833101),(1780,140204444549336),(1782,107599010100150317097787465),(1784,1067478469435760772),(1785,193520556695625),(1787,13208337187768711651407),(1788,936861435589664925),(1794,122608969900183),(1795,1144052860663316671),(1800,16980590821),(1813,9150490364358582894632),(1814,37782510954696409709248534),(1816,120410819035284),(1817,136902620020788),(1820,193520556761168),(1828,572025878662881333),(1831,465523892125557326400555437718122614956036),(1833,136902083084312),(1836,30527775260712291088408584),(1838,1062977070509400240),(1842,4612140932571649646633),(1846,270245118056013846),(1847,118761551708293),(1851,123709958054089),(1852,972894630990553221),(1853,123709957578897),(1854,1108012517094449353),(1855,140202833731774),(1862,693278460969295727959648575513),(1863,13134550210372281212969),(1866,391858252255797270),(1869,140204444418249),(1872,1387137825644027909),(1873,2555893126203498307718973206241288),(1877,1441187619047546897),(1886,136904768757975),(1889,123709555343455),(1890,123709554417745),(1894,972894631594533017),(1895,118211795460249),(1897,16980271292),(1899,99139185689483229163495449),(1907,1148541614736162970),(1908,1139534415078727881),(1913,2695489),(1918,7563957791726800871560),(1919,193520556802135),(1926,17114833125),(1929,15089828501747556081668),(1931,1004350550357254152),(1935,1013427027301343385),(1938,228704928890967),(1939,423386199433093142),(1941,1121531562716569813),(1949,13134568225872583925796),(1952,3800466176181677662233),(1953,76473118312215738227761288),(1956,175930383802428),(1957,153937466564616),(1958,15385147558008749203492),(1961,153934379556881),(1965,140204712976574),(1973,140204444393673),(1974,1121531562716569801),(1975,1148557008368713906),(1977,20737351705),(1978,3468379732013882744854),(1979,136904768757973),(1980,138003005079700),(1985,1751958533525987372),(1987,123709958037705),(1989,1013427027637182621),(1990,12618036865013211799574),(1995,123709957972128),(1996,123709488275652),(1998,14020088513049064382509),(1999,1040455223679312073),(2001,188022595969049),(2004,124808865546388),(2005,193520556818509),(2007,119311306506264),(2009,1116979029519540358),(2010,572010483352567861),(2016,63473212966837899587181743815665393708),(2018,1071984268623061157),(2019,9335083938325132976273),(2021,262474421489161483201370275844),(2023,13208364209916566986790),(2024,122060287959187),(2026,1044947826982125741),(2030,262470492295739760873408970758),(2031,31433842382078812268707848),(2034,1540300897388216345),(2038,3468379745755899019272),(2041,15237474523479968129046),(2042,1585335794821341257),(2044,6937173413731375992848760355668055),(2046,954875284611965077),(2051,1261055729318830105),(2052,123709488275589),(2055,119688342114800850189107244),(2058,97020982960991158001016894),(2059,2150190453584401461496005454520324),(2060,563003285440045109),(2061,16712007896),(2063,107598198429891477224464425),(2067,886468435344661454830715985993),(2068,1031443076219510932),(2069,14905541226988472623148),(2071,435579043897361968613270922097335309008913),(2073,1261055727171215367),(2075,119687567144357779625852969),(2076,11363649248705133223965),(2077,4611978781542641246216),(2078,572025878327337020),(2080,572025878327336989),(2082,262470492369558262365773406226),(2086,423386198627786759),(2088,1387144422915153961),(2090,140203236565190),(2091,123708548292761),(2092,1148522370530853014),(2093,9408641212894684561472),(2094,119688268305299409180672066),(2095,1783483730917580844),(2098,1950094376940412945),(2099,1540278906820042759),(2103,140204511649982),(2105,129757876101316),(2113,123709554892945),(2115,4686035992508765642769),(2121,17114833069),(2122,136904567349461),(2125,900803494196871191),(2132,136354475008087),(2133,4686035992509906690073),(2143,10367534088020646502422),(2145,1148554259522642124),(2146,1148539965468287123),(2148,1873567272363810881),(2154,53332153114649),(2158,4686035992510108016665),(2159,38387453479834795660140561),(2167,1044948926493753519),(2168,153936527040529),(2172,16710631448),(2173,1148557009710866622),(2179,122601385664537),(2183,1121531562515243209),(2187,89766579484054497595400233),(2194,1117018055470555173),(2196,391846156487131161),(2198,270245117116489736),(2202,3726634149045816598553),(2215,572010483352510493),(2216,572008834085126197),(2217,1004372540254552117),(2224,16980590653),(2226,89464347903048400192700433),(2227,1031444175731146949),(2231,238048629997616),(2235,1540300897656692758),(2237,47153715347179428869742616),(2238,1139534415078359193),(2240,8412688192243150454984),(2241,6247316433774291003500496737894441),(2243,140204713115700),(2245,3468379734762661847065),(2246,1117002668414541833),(2248,423386197755600921),(2252,62870636662084321626095751),(2255,136905708183753),(2257,2398315440155648008200),(2263,10331293683941938372633),(2265,13134536697924534214661),(2267,9335079440773625217212),(2271,2150158270771006118245676664365097),(2273,1585320400316342301),(2275,89466598545441380863647761),(2276,13135149190224514719780),(2277,1441221704109383721),(2284,15237582618667453587521),(2289,136904633532480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755209 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2660378ecf0011 0x28744db8007011e 0x2ec50b8a2b13a2 0x2f6416d8a28811f) (w 0x1c29889e3018f 0x23c05d806f0012 0xa241d582fc8213 0x40a446484ff141a)) (q (w 0x2e8c1408973032a 0x13645148329025a 0x244f1821f0202 0x23c38480bb00de) (w 0x285c07c864b0212 0x2ec04780c713a2 0x23e500806f000e 0x31e506868f0859))) (q (q (w 0x20c43590651191 0xeac50683db16e2 0xfc421d84350cc2 0x14ec03784470962) (w 0x129435840838012 0x1a9c5378aaf0536 0x3aac6c787f70ffe 0x4261b385af0512)) (q (w 0x23407980831621 0xc9418d81091192 0x1c440128fb506ce 0x26dc0038a2b025a) (w 0x14ec500806f143a 0x285c04780f90012 0x9ec40340258176 0x1fe45f083891192)))) (q (q (q (w 0xca41508a0d0f22 0x6e425080e88107 0x2abc2ee85651a42 0x51c52887911e9a) (w 0x32e43fc87ff0b3a 0x26e47d98be11fa2 0x234043807f1192 0x26dc00384570106)) (q (w 0xca4004853b00de 0x74547892080ff 0x28a44f1807f025a 0x3e401282db00c6) (w 0x23c205853b0176 0x90403780091402 0x3e200ec00900de 0x3f12012c9d1090a))) (q (q (w 0x41cc0d784050846 0x1a3c063863b1b12 0x28a418c86a5174e 0xd9c7248fb5123a) (w 0x28342fd86510b5e 0x3c3480c8a2880c7 0x28344f180631456 0x278c0128a0d0ad2)) (q (w 0x1c3403780070132 0x90405d8a01003a 0x72012c06f0012 0x18e00480250182) (w 0x19641fb853b0189 0x22a43ee89b880df 0x196403780631f3e 0x9429d81ab07ee))))) (q (q (q (q (w 0x82a004c009003a 0x208a00ec1e104b6 0xf9c6d540259876 0x13ac6a485d909a6) (w 0x1e9c5538c0b10be 0x4fc1d6879f0f46 0x7e00f80731996 0x13ac62086e11af9)) (q (w 0x12745538b0d00c7 0x7c206879f0f3a 0x7e0398ccb027e 0x13aa037cc6709e1) (w 0x1e745538b0d18a2 0x332c09f840d0f3e 0x13ac0118d4880ff 0x1e7c3d18aa71816))) (q (q (w 0x1fc011c07300de 0x1fe19384ee80df 0x1be039806f027d 0x20e516901913cd) (w 0x17e42a8cdd00bd 0x22010c3270041 0xbcc004408783fa 0x405c3e58b8a811f)) (q (w 0x35541da823b0f46 0x1ac8968d61027e 0x2762035c0730382 0x1aa04cc9f9090a) (w 0x263432589911302 0x23640438031131e 0xdfc004808f130a 0x261a05dc0090a5e)))) (q (q (q (w 0x260400380bb003e 0x21c32588d91322 0x23c4c78999130a 0x123a00fc0090062) (w 0x15415486fd1c0e 0x2e7c1d580750f16 0x144c26c80ad06da 0xad410985fd131a)) (q (w 0x263c00f88991316 0x1c0c0188501011e 0x201200fc0870012 0x1ac4ed405596b2) (w 0x18a03ac64b133e 0x2a9c586849d081a 0x4fc3cf879d0046 0x14bc44c89871996))) (q (q (w 0x1cc4c8850118fe 0xc44c7864b11b2 0xb7c49f4023930a 0x1ac4c6406381ce) (w 0x263c4c8864b0046 0x23c4c288d91302 0xc40038087003e 0x109c4e9401f8012)) (q (w 0x8e4ea89c32032 0x2382043cbd909f5 0x36c50c408f80ee 0x4fa056c9af1436) (w 0x12740398a37004a 0x2d9c3a98ac6804b 0x2cc45cb839d0742 0xca432580db0e3a)))))) (q (q (q (q (q (w 0x25e04b84fa8177 0x26bc060c0251835 0x1cc06040c580e6 0x109c27789e68183) (w 0x7f403986db0632 0x26ec06040dba12a 0x20c062c0c50176 0xc4280837901b6)) (q (w 0x4254011909503fa 0x20e10981768047 0x425401189d9010e 0x23a011c1fd0426) (w 0x237c47988e5212a 0x8c46d88eb11d2 0x274a011c0310426 0x28a043c9c32032))) (q (q (w 0x73408a896900e6 0x1c0c018834b06f6 0x14bc2e9800703fa 0x92047c01f0012) (w 0x192c05d883b1376 0xc4003867b015a 0x2429784d90e06 0xca438e8b26804b)) (q (w 0x944e489d30382 0x240fe8023011e 0x1aa012c01f000e 0x28944ea8a110c96) (w 0xc40128a1b137e 0x1c00481fd0046 0x12144d54025803e 0x8c33d80c1133e)))) (q (q (q (w 0x7c012800703fa 0xedc02f408f8012 0x27244e1843f0216 0x23c4cd89cd1396) (w 0x7f401180310e6a 0x7c01280070012 0x21c1bc80c480bf 0x7f4018850100be)) (q (w 0x940038009003e 0x279c2428a1080bf 0x9402f808f93aa 0x2400f81fd0046) (w 0x39644864025800e 0x1ea02fca07024e 0x1cd427389f900b2 0x241bd890880b3))) (q (q (w 0x1ee021807a8147 0x17c02c8e590146 0x2439a84e70062 0x240038073012e) (w 0x139c39a807a80b3 0x272c4e3809700f7 0x7f4011803100b2 0x9400f80070012)) (q (w 0x139c0c8800880b3 0x281403d836d0147 0x7f401880591436 0x166012801f0012) (w 0x276c03f84071215 0x2bac18c8d588177 0x184c45f800b06ce 0x71a05cc9050172))))) (q (q (q (q (w 0x70424280b902be 0xad475e86450176 0xdf403980990a6a 0x1f0a05cc1fd0046) (w 0x266c26581e50042 0x272401889cb139a 0x22543e340218a6a 0x86445e8289041a)) (q (w 0x270c0e086490042 0x2e44e589c71392 0x25c0fe80230062 0x8c0128059011e) (w 0x7c003800903fa 0x7c1c5917a8043 0x24273802111e6 0x8447981b30ba6))) (q (q (w 0x22ec81e4025803e 0x239403d80a311e2 0xc447481fd004a 0x2400f802111e6) (w 0x236c03b4025800e 0x237c47088e911d6 0x1de81c88ce80b3 0x1dc103819b0dd9)) (q (w 0x1644728535056a 0x1f3c3c791651166 0x94470901f10d6 0x23cc473864b0382) (w 0x7f401088e911be 0x2401880070046 0x37dc1434021803e 0x1e3c38f85dd114a)))) (q (q (q (w 0xb2459387f910aa 0x17e41948791020a 0x272c4e489d30382 0x1aa011ca371336) (w 0x27e44e389fb134e 0x102432e859d0046 0x16d402a806306f2 0x2e6463f80f50c8a)) (q (w 0xc428084d90a5e 0x277480c8a188047 0x16604f8166804b 0x4e442a81170221) (w 0x1de09983290f0a 0x344406784a30081 0x217c31080d90756 0x6dc3cd8c0b0ffe))) (q (q (w 0x44b43d187a50f4e 0x2414039864b027e 0x1064e189dd133e 0x29d401982011f9d) (w 0x11943f782c920a2 0x1cc4cd89cb1206 0x1e7c4378d25027e 0x9fc3528041172a)) (q (w 0x1b6c34782db0632 0x17fc01187030062 0x14040fe83790cbe 0x267c03b89e48067) (w 0x4fc4dd83d48083 0x21c03980412032 0x8c28083790066 0x1d44ee403383fa))))))) (q (q (q (q (q (q (w 0x1ecc02c40759386 0x40e467b87ef0f2e 0x272c4e48649057e 0x1b4039879f1336) (w 0xc9c03f801b172a 0xb6c1bc80750f86 0x7f401180310a02 0x2400f80210066)) (q (w 0x277c020401b800e 0x6c04386b50142 0x8c28081fd0066 0x1c004801f0042) (w 0x13ec19484ee8037 0x271c0fe80730106 0xce011821313b2 0x7f413c8099138d))) (q (q (w 0x1c011801b0066 0x6e0048021003e 0x239422b80ef03d1 0x102432e800b0b3a) (w 0x16d402a806311e2 0x13642978b9901ea 0x237c47588db0062 0x7ec80c88f08047)) (q (w 0x22ca019c02311c2 0xc446ac88cf0336 0x23c41ae81c10652 0x4447386450b6a) (w 0x84c55e8571091a 0xcc47285350b8a 0x6c46f802311c2 0x24003801f0042)))) (q (q (q (w 0x2432003c00918ea 0xbe40034011a29e 0xb449040078012 0x3fc09c400998ae) (w 0x7e1938f748037 0x863ce86e51fe5 0x4741948c2b1cda 0x4ea011c00713e6)) (q (w 0xe440398aa50042 0x23bc00389d113e6 0x28ac1488a0c8043 0xa947a988c8805b) (w 0x17dc3d38a0d165a 0x1f4419a88390d0a 0x28a450e89b70746 0x1c4f984cf0056))) (q (q (w 0x43bc490403391de 0x17dc5068661159a 0x26dc1cb82b90632 0x10600389f3143a) (w 0x23bc50b8f410199 0x15600389d113e6 0xdcc64f85591419 0x158c51582910d66)) (q (w 0x2ba45268a631d42 0x291c3cf879d07ba 0x188c06680730a22 0x26544db89d100aa) (w 0x27cc2d488ef023a 0x4746e34055800e 0x278c00c8a0d0b52 0x27cc2d488ef1bb6))))) (q (q (q (q (w 0x1560668055000e 0xf8c03985bb1489 0x27cc08e80cd13a2 0xdd202cc8ef000e) (w 0xae449086bb005e 0xdcc3858113128e 0x29744f180591456 0x84488819d13a2)) (q (w 0x3340158a29142e 0x23bc00389f3023a 0x8602a8a01132a 0x23241b7879d1031) (w 0x192c01082a5053a 0x27cc08e8995142e 0x3344e888ef000e 0x7042dd802c8043))) (q (q (w 0x47419a85451eea 0xac514800713e6 0x1cc4ca80551402 0x8447789d1019a) (w 0x362416e82b8805b 0xbe32885fb180e 0xbc506864d1bd9 0x14247508e4f0dc2)) (q (w 0x29045268a631f46 0x1e741ee83df15d2 0x26dc09e8a450f3e 0xac514811d143a) (w 0x1cc4ca80551402 0x8447789d1019a 0x28ac2dd802d1222 0x3422017c00713e6)))) (q (q (q (w 0x1dcc27183e518ba 0x1f2c4ae850d14c6 0x1e743d18ae9149a 0x1660e080730f3e) (w 0x7cc82d8e050389 0x1bc437a872f068a 0x1da469f83970572 0x1c3c01786b306e6)) (q (w 0xb4488819d0042 0xbe02a8a01132a 0x283426687750011 0x16453083dd13c6) (w 0x20642dd8a451bb6 0xa4c4648a2b02aa 0xbc152818b0332 0x188c387802d1222))) (q (q (w 0x274406680730042 0x1c4f9811d143a 0x28040158a2911de 0x2832004c99500aa) (w 0x1e7c00c8ae9071a 0x27cc0198c2b13c6 0xac51488ef000e 0x244ca80551402)) (q (w 0x23b2010c0cd142e 0x1e3c45780610646 0x162c2bc88451086 0x1c742dd8c731fca) (w 0x582016c4cf023a 0x44c020829d220e 0xb451583730e16 0x24447c5819d13c6)))))) (q (q (q (q (q (w 0x26dc50b80cd0042 0x28a4477800713e6 0x265402a8a010056 0xcd47ba40218012) (w 0x376c4f1402f823a 0x16ec01789111f16 0x24010826d1456 0x28a4477800713e6)) (q (w 0x265402a8a010056 0x1a407f813e8013 0x16142228f751e26 0x1c742d38d9d0386) (w 0x16a452140218652 0x27cc50b83e3023a 0x23bc500800713a2 0x4742d48f748067))) (q (q (w 0xcc0248a290652 0x24500800713e6 0x321451b403391de 0x27fc0f688448083) (w 0x29145aa81190082 0xf8c3e985a7209a 0x156039864b0c6a 0x4fa030c2211519)) (q (w 0x2442031c5890266 0x16ec06a8a2b00c2 0x274400488ef023a 0x27cc5148049142e) (w 0x4745214069800e 0x12450b83e311de 0x274400389f31452 0x7bc6d2406980d2)))) (q (q (q (w 0x1acc3838ca10cb6 0x32fc0118a2b142e 0x23bc00389d113e6 0x167400480690652) (w 0x30e411f87da80eb 0x1cf42828d4f0712 0x294453787ff172e 0x1c743cf879d0f4a)) (q (w 0x29343f982c280ef 0x4ec3cf879d15d2 0x2e5c6eb873c80f7 0x3b5c661407f8e3a) (w 0x285c1578a0c8107 0x44b401181b70382 0x274403a823500e6 0x23bc65f8a2b0b3a))) (q (q (w 0x1c4f980090652 0x297c234402380d2 0x1e141ab87ff0472 0x4fc3cf87a515d2) (w 0x196c40740758652 0x28ac1ee83e3142e 0x27cc08e8cbf148a 0xca4477800713a2)) (q (w 0x21e011800900d2 0x1d2047c3611445 0x41346c0836506c2 0x27ca03ac71d0652) (w 0x1a41948007197e 0x415450640978012 0xf741f18a1700b2 0x28ac08e9007148a))))) (q (q (q (q (w 0x27cc50e8087012e 0x1a4477800713a2 0xbc48840598046 0x8c034800713e6) (w 0x430c2f8402391de 0x28ac011819b1dfa 0x1cc26582a3012e 0xcc02c805d231a)) (q (w 0x1542011c8ef13a2 0x16ec4f9402f9f0e 0xbc8544033800e 0x8c00389f300b3) (w 0x117c68940698b3a 0x1fe459082470192 0x1e343c287b3155e 0x167c2d2858900c6))) (q (q (w 0x3e1c4f14063864e 0x4fc3cf8aa70746 0x23bc011800713e6 0x1cb416e876a810f) (w 0x11441288921001a 0xa643138e5d1faa 0x8d438584c505ee 0x25e7b99038801b)) (q (w 0x232414f8767141a 0x21c02e800d00da 0x8c00389f3046a 0x18c50088ef0012) (w 0xcc51580691452 0x27cc50e89b71222 0x102c4778009000e 0x28a202ec59d0046)))) (q (q (q (w 0x1662ce89f300b2 0x38aa034c00702a5 0x3f540448921218a 0x34313829908a2) (w 0x3611a84c505ee 0x278c50b83eb0579 0x6fc506801920aa 0x142c1ee800d0382)) (q (w 0x2934161811d0dca 0x1e7c3ce8ae9154e 0x23bc4f9813f225a 0xca439a859d0816) (w 0x1c011805d00b2 0x28040198a2b0012 0x39ec464408780d2 0x1cd4043800d00da))) (q (q (w 0x1a450088ef00b2 0x167402e80331456 0x462c006c0070046 0x1c4f980091222) (w 0x29348bb403391de 0x29c43ce876f190a 0x47451a83671856 0x1aa486f40598fa6)) (q (w 0x20dc3bf87d52056 0x26dc02c405d80ca 0x24019815f143a 0x16600389f311de) (w 0x28a402c80611455 0x17409b40598066 0x22c445587a70dce 0xc6c3a5871b1842)))))))) (q (q (q (q (q (q (q (w 0x4748a88319064a 0x3444648a2b0072 0x195434d8bcb2186 0x164500802f1dd2) (w 0x285c00c8a0d0bf2 0x26dc51480490aa2 0x2400389f3143a 0xcc006802311de)) (q (w 0xbe3488b168047 0x23bc003919113e5 0x240118329001a 0x368618f868013) (w 0xbc4004402397d2 0x2d5201cc9950067 0x1e4a024c3e30c96 0x40541c240598c96))) (q (q (w 0x453c01c405d8b4e 0x80c00440659456 0x1c4253804880d3 0xcdc18484448093) (w 0x1fdc42986332386 0x2265778038810f 0x266253828910f9 0x137423684990311)) (q (w 0x22c1eb84fd1f52 0x29c0eb80dd174e 0x2cec0bd817f129a 0x26446481951bc6) (w 0x1a44e88a2b0e1e 0x154408089f30632 0xe404483291452 0x240328911000e)))) (q (q (q (w 0x27fc5a7829a8117 0x214c6788e39190a 0x285c1b391d904be 0x22419487d30116) (w 0x28744db89d100ca 0x1c4f98a2b0072 0x2a147698ecc80cb 0x28a4488831913c6)) (q (w 0x39248a78fb50cd6 0xe4004800713e6 0x196032840b1456 0xa0c0df8a4d0e89) (w 0x2ac40be88530242 0x339c6e18ca91c5a 0x2262d483270b12 0x424c2fe8b7d02a1))) (q (q (w 0x310c23686bb1e1a 0x1c9c3858f5b21f6 0x28a4045c2851bce 0x1a410789e30112) (w 0xe40328a1d136e 0x22600389f313a2 0x317482f81bf0245 0x1e3c52683850582)) (q (w 0xca442f88531002 0x2ba44e781228133 0x1fdc3fc8bf3149a 0x26431f8ff50612) (w 0x26619485a901fa 0x141c51784110001 0x1fec5f98a4d0f92 0x18fc71c83090fee))))) (q (q (q (q (w 0x619485a901fa 0x9f414183df15b1 0x200452683890a0e 0x1614000885f10a6) (w 0x1b7c37282ab16ce 0x1a42d480fd0132 0x26dc0308a290652 0x274401c8065143a)) (q (w 0x224488800713e6 0xa0c0e083a88113 0x2ac40be885504ba 0xca42c084bb1736) (w 0x1a42d4809f8fa6 0x11e428740a193c6 0x22940b182870306 0x2c9c3c787b30dba))) (q (q (w 0x20f43fc90390f1a 0x34d419381c11e9a 0x16a47c185dd1052 0x1fe442a859b070a) (w 0xc9c2c48e651e9a 0x27cc50e89b71222 0x70401c840b000e 0x22400c8a0d00d2)) (q (w 0x28e032808b1452 0x1a400c856d1419 0x1940458a290652 0x51205cc0890072) (w 0x2342648cf3129a 0xe24464827b032a 0x40405c87f917c2 0x22c51480a30652)))) (q (q (q (w 0x194004854700d2 0xe405080890072 0x56201cc00713e6 0x1cb47738313177e) (w 0x2652032c70b09b6 0x28744db82f1096a 0x28ac3e989d10012 0x30a044c00713e6)) (q (w 0x924053877b0156 0x2860bf8bc306aa 0xa241c091d90fed 0x2654464832706ce) (w 0x1c4f981a1033e 0xe450080690012 0x28a419a8cbe8147 0x27cc10789e322fa))) (q (q (w 0x28ac50b80a3000e 0xbc44ca89d11222 0x28e00480391402 0x2652044c08913c5) (w 0x29e19a82f1197e 0x28ac0518afd1452 0xe4004800713e6 0x7840d340a39222)) (q (w 0x82c0dc81bf03c6 0x1fec57487c922ca 0x28744db83890ff2 0x2744038864b064e) (w 0xcc4ca80690512 0x170405740ab9222 0x3942f740afa186 0x24842368ee709f2)))))) (q (q (q (q (q (w 0x17ac11a84bf0452 0x242f48a0d015e 0x27440388911064e 0xcc4ca80690512) (w 0xe450080a3137a 0x2ae0558a16815f 0x154205cc18513c5 0x430c48d40bb8116)) (q (w 0x30e0cf8543192a 0x285c05588c90172 0xe4500800913e6 0x1c051891113a2) (w 0x28042a180ae8157 0x3562057c0090072 0xaec3228651224a 0x12cc73f8ca106ba))) (q (q (w 0xc9c4e880690b8e 0x265401c8a010156 0xce48880a30066 0x283418880af13c5) (w 0x28040348033020e 0x28a448889d10072 0x2ac00380a30176 0x1a1432886ce8067)) (q (w 0x133c18887d1141a 0x232426580c313c6 0x28a405586b30066 0x27cc48880a30176) (w 0x28040348009000e 0x28a2019c9d10072 0x1c4f9917d210e 0xbc44ca8069032e)))) (q (q (q (w 0x2401c8a010066 0x13e2051ca2b0112 0x194c00b8d5f00f2 0x139c0cb815f089e) (w 0x5e0808f1f0a86 0x40400b86af0ba1 0x2401985430bda 0xe450084cb000e)) (q (w 0x5e05188c90112 0x19343ca83b1222d 0x107c779838080f3 0x1dac1f1864b06ba) (w 0x2484340872d142e 0x251c2f88f970936 0x6e40df87b08113 0x1e3c1c091650416))) (q (q (w 0x28bc42288010f9e 0x28343048a170c96 0x150c4f184cf00f2 0x167486184bf0bea) (w 0x26dc03882890112 0x274403489f3143a 0x1c0278a290652 0x251c38582f1132a)) (q (w 0x28040198197002e 0x282038c0090072 0x420c49080a90286 0x1c446484cb19b2) (w 0x65c02782f1128e 0xcc00b80070012 0x2ad200bc0391402 0xc9c14483670b2e))))) (q (q (q (q (w 0xac00c8995141a 0xe450080690aa2 0x27cc51585bb002e 0xce4648911000e) (w 0xcc5149087187d 0x27cc515800900d2 0x2482b88c9000e 0xce00b80391402)) (q (w 0x28a44f980a71221 0x2804019819f009e 0x28ac00380090072 0x5148c18fb280e3) (w 0x9ec13e8cf3129a 0x1e3c52883831126 0xd9c45888ab1002 0xbc44ca8329197a))) (q (q (w 0x13c514871d00e2 0xcc263808d033e 0x27cc50e89b71456 0x5c2a68069000e) (w 0xce01c8a010012 0x2400b854d152d 0x2852027c0391402 0xfa40a485f90c92)) (q (w 0x328c0b18a170136 0x2c343d9826b02ce 0x1fbc1ae835f06c6 0x270481c8acb0fce) (w 0x2fa44f184cf0b1e 0x28744db81c10282 0x2ec514832713e6 0xa24003804f2186)))) (q (q (q (w 0xcc03481a1132a 0x244401c8a01002e 0x41c49140698012 0x1a450686610786) (w 0x1c02790c30b8e 0x5c26280090a9a 0x2b4401c8a010066 0xe45008009002e)) (q (w 0xcc17a88c88067 0xe45008009002e 0xe4500801720ae 0x6fc03340098012) (w 0x2ac408f808e802f 0xbe400940339736 0xe658288e28027 0x137a027c0e113e9))) (q (q (w 0xc48f14067949a 0x1c6528807e80d3 0x291203cc16d0ff5 0x27a203fc89b1d8a) (w 0x944fd408992d6 0x240038bdc804b 0x26e2d581c2811b 0x240278e490119)) (q (w 0x7f400440a1800e 0x1c8413e83888147 0x4cc57487ff0b0a 0x4fc0dc879f0f4a) (w 0x192c194806b2076 0x2b4c8cf89c500e6 0x27b44f789a30142 0x23405189d70062))))))) (q (q (q (q (q (q (w 0x1ae0038009009e 0x3cac32f8a5b13d5 0x23402783290e0a 0x275c03589e90146) (w 0x17ca050c0070012 0x17a414488c10996 0x242a0804f0652 0x468c48340a7800e)) (q (w 0x1cc05089f7014e 0x3cac32f89eb0382 0x1ac4f4808d0e0a 0x28c003800913ae) (w 0x1ac8cf89c480d7 0x1c00489d70e0a 0x23048a98e7a80d7 0xca42488443120e))) (q (q (w 0x28c027808d0112 0x2403584e7000e 0x1f2c01382c28143 0x1e7c3d181b915d2) (w 0xa248788b47002e 0x39ea013c0730c96 0x18844838691061a 0x333c5ca83ab0b1e)) (q (w 0x4fc896879f036e 0x2844fb80271182 0x268c44480730cbe 0x28c01889ed13de) (w 0x139c04680890652 0x1c004804f00d6 0x9c31289c4804f 0x1ac273808d0112)))) (q (q (q (w 0x9e0048007009e 0x8c2035c2f30011 0xbb401040898dfe 0x15bc013402187c6) (w 0x2860348008811b 0x2c3c3ce80670081 0x10600f81d90a22 0x19e1938ce90181)) (q (w 0x139c39a811d0081 0x26bc50980a10b4e 0x2401880270146 0x1dfc28f8a1e8083) (w 0x3c4c08c80a7888a 0x16142ba80171eea 0x10450c80ad0652 0x1d4405185a7209a))) (q (q (w 0x240188a13135e 0x2862020c0a1004e 0x3cac32f805f0ade 0x1cc050804113f6) (w 0x1c1405180270062 0x467c4e540418012 0x1c1401880410153 0xd4412b40418012)) (q (w 0x1a3c004874f0157 0x9c7a080a2815b 0x28c4408026815f 0x19c02a40b98082) (w 0xe7c527866480ab 0x317c69c40678736 0x15205dc6770cf2 0x169c03380bb0042))))) (q (q (q (q (w 0x11643f140218c96 0x302c3ff8665143e 0x226c09e87a30f4a 0x16c41f1864b00e6) (w 0x23c54840558b6e 0x1cc1938165002e 0x23e261800a80cf 0x40c03380710ff1)) (q (w 0x15403b8119023e 0xca401085b10b6e 0x26aa02ac07300ea 0x204c32f8a41171a) (w 0xe844d386651e56 0x1c1405180270736 0x467c4c240718012 0x2405c82f30e0a))) (q (q (w 0x33a400b803280eb 0x169c193801f07da 0x272405689028067 0x2438280a3233e) (w 0x161478980a680ef 0x3f400b8119023e 0x169c194801b1b3a 0x1de444a86a0814f)) (q (w 0x10403b81c10c92 0x28c03a80330172 0x24053818f004e 0x9c05c80410146) (w 0x1924747407780ea 0x6441e89ab1482 0x273205dc99b073e 0x28c05d8077233e)))) (q (q (q (w 0x2e402080270e0a 0xc6452d40418012 0x197c38b89c9236e 0x1c14051919f14b2) (w 0x1d405c84e70012 0x197c20a40778082 0x467c4e440b98032 0x23403a40b98172)) (q (w 0x24020807709f6 0x1d605780a08083 0x1d40108caf0049 0x9c0048031000e) (w 0x862e980410146 0x9c020866b130d 0x95a012c00905e6 0x29c4f2902b046e))) (q (q (w 0xc44ee89df133e 0x169c04f80410012 0x90c01280270146 0x277c00b877f143e) (w 0x27742e683ed133e 0x1040048031013e 0x9c05185a7004a 0xf2c0d681d680ef)) (q (w 0x1dc18c8ca509da 0x279443689c30ea2 0x844ef899f014e 0x27c020803113ba) (w 0x9c01280a30b4e 0xa5410240778012 0x3cec26486850db2 0x18045a3886b117e)))))) (q (q (q (q (q (w 0x1dc5fd81c10c92 0x29c48289e507da 0x270c436899f0066 0x9404f89dd13be) (w 0xc400385a70042 0x10401380a30012 0xfc20785528043 0x26040168986804b)) (q (w 0x28c01882f3131e 0x8401289750012 0x960208007004e 0xb600480ab1209) (w 0x35408c811f00cd 0x9405186db005a 0x277c01889dd004e 0x102c003803d133e))) (q (q (w 0x25d2016c0410012 0x277c4cf802d00aa 0x24018800713ba 0x28c01380250082) (w 0xce86e87d2805b 0xb60128027005a 0x270c4368f6d13b1 0x8402080090e0a)) (q (w 0x940138033005a 0x2417989808043 0x262c380898c804b 0x13ea016c2f31332) (w 0x262c79582271d46 0x1a4016806b1332 0x1cc5e8802500ea 0x2438280a3004e)))) (q (q (q (w 0x467c4c340258042 0x1c1401282f3130a 0x30dc05040258012 0xb601280270146) (w 0x9601390d50049 0x944c5854b1d35 0xb417989851332 0x2862012c0210012)) (q (w 0x29340568a630132 0x401c00f879d121a 0x9c503811d0b52 0x284c4d780250146) (w 0x361a016c0090062 0xe243bf87c703ce 0x5c39890330eee 0x18450c832905c2))) (q (q (w 0x193472c8779121a 0x284c50d802d0382 0x9c0048031135e 0x9405180730042) (w 0xb605180271e82 0xca42b6879f200d 0x1c0402f8a0709f6 0xc450d89dd13f6)) (q (w 0x940108009004e 0xfe01680a300e6 0x279c50888631409 0x15678b80888083) (w 0x13ec194811d00f5 0x28c039802500aa 0x104013803f07c6 0x243828021005a))))) (q (q (q (q (w 0x150408e807e8083 0x22427d4055940a 0x47452285030b3a 0x1042ff803d00aa) (w 0x102c0108009000e 0x28c325802d00e6 0xf6013803f07c6 0xfc01e8071133d)) (q (w 0x411474a402d805a 0x1e7c2d982ad199e 0x47480391911cda 0x133c00480311426) (w 0xb401387d30652 0x5a201ec0a3004a 0x30dc01e403f8496 0xb60518027005a))) (q (q (w 0xf601880a913b9 0x279c020d19f13a9 0x243828021005a 0x220c42a8dc280ab) (w 0x167c07e405f80c6 0x6346ab814e80c7 0x211423f88010f72 0x11143d58a49107e)) (q (w 0xe2c280031f96 0x240c030801b13a5 0x266c84d85a9003e 0xf409a919f139a) (w 0x940138705005a 0x241200dc00900aa 0x94095918b00c2 0x6c02a85d3004e)))) (q (q (q (w 0x38b43c08002803f 0x4ac08e85cd07da 0xca4031801700be 0x277c4cf801f12ea) (w 0x28c00385d30036 0x1c14016803d004a 0x22f2001c0270012 0x15b43cf88190196)) (q (w 0xca484d80971206 0x1504795822709f6 0x2e4020919f138e 0x940518027026a) (w 0x243828021005a 0x152c6f440178006 0x279c43689c313b2 0x840048003002e))) (q (q (w 0x1b2c3cf4003805a 0x17dc00bcc2b1cda 0x27344cd909b07d6 0xca426781351396) (w 0x704503401b8fa6 0xc44fd910f2252 0x5e08e8016803f 0x1f4c80c8329134e)) (q (w 0x443c4d580168043 0x44d43e983290042 0x406400d801f07d6 0xc3e984cf0652) (w 0x28c0138031005a 0xe01280090e0a 0x2200bd1b317b5 0x98a00dc00321f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a9417286d1056e 0x143481381df022a 0xd745268b0d00b2 0x233c193805d010e) (w 0x236c32f80ad0d1e 0x22cc1f1864b11d6 0x23a438285a70092 0xc00380390062)) (q (w 0x3b4c27c401f8012 0x3ed40808a190632 0x23a400885491c92 0x4600180090062) (w 0x239c3a781c12391 0x476400f831910c2 0xc01c81b31f6a 0x22008c011000e))) (q (q (w 0x2cbc008801f85f2 0xc00d80a30012 0x2400182e28023 0xe3a008c0110043) (w 0x2012c0090006 0x1b942c28a2f1532 0xca42d4809907f2 0x236c786800191e2)) (q (w 0x23ac003803907c6 0x161c25e40278006 0xc2c45381d91082 0x5a016c3e30a1a) (w 0xd7c141805910ce 0x294c62387e70fda 0xc01c88db0e26 0x5e2fc81c1000e)))) (q (q (q (w 0x3dbc23682251519 0xb409080170552 0x22446791610b3a 0x236c03087271bce) (w 0x23ac00380390ea2 0x239c00480310bfa 0x23ac0008003004e 0xc01c83e311b6)) (q (w 0x2400882f9000e 0x2cbc01280a30036 0x237a000c0030012 0x2400180119a46) (w 0x2cbc004800105f2 0x3dda000c0030012 0x2400184c10b6a 0xc52d88e6802f))) (q (q (w 0x102c53391b70632 0x8417c80090a82 0x2427d80131ca6 0x4322009c0030982) (w 0x1c6432f88e70ada 0x1c01c88f30e0a 0xbcc72983290a82 0x4c17c80090006)) (q (w 0x426080170012 0x2ae400540138006 0x239a010cde71ade 0x242a08c7f0ada) (w 0xeac6ec40278006 0x133426a84f70856 0x16740058a2f08ae 0x1d444de85eb00ca))))) (q (q (q (q (w 0x22cc265819b0bf2 0x204c41e886f22ca 0xe446d80270f8e 0x37a432285fd000e) (w 0x150463f88e70382 0xca4004803111d2 0x2ccc00540278006 0x15040138c950926)) (q (w 0x2400182f31ca6 0x1bfc01084fb05f2 0x13042a080170026 0x600480030002) (w 0xc00082f90021 0xc0048b2f0012 0x160442d80248003 0xe400084cf0fa6))) (q (q (w 0x9a2008c0070006 0x21c43558d87017a 0x3f743bf88f70f0e 0xab480b84390c56) (w 0x414419183b30dc6 0x236c5748ccf0586 0x1f4c00d8329099e 0xe41f188eb0002)) (q (w 0xc4474864b000e 0x4e05180030012 0x48473d8fdd17bd 0x3e34833859d0b72) (w 0x133c409883d145e 0x4c32583e30816 0x1304273857900a2 0x23ac00087d30022)))) (q (q (q (w 0xc447480070072 0x4605180030012 0xb0c16490510ce9 0x2e5441c886f0f1e) (w 0x6c19488db14d6 0xf8c47580010fa6 0x23a432580070072 0x28c00180090062)) (q (w 0x4600482f90022 0xc46f81cf0011 0x4c80c84c08027 0x4417988d911ce) (w 0xe400087d30012 0x3c92009c0070006 0x4c3e985810b26 0x400482f311b2))) (q (q (w 0x600380030072 0x19a40008a8b2035 0x24008800311be 0x12fc3644001803e) (w 0x36a444687e28007 0x30c2003d1c3066e 0x16f407440098ad2 0x4e2c28c8c8023)) (q (w 0x1e003816f0e7d 0x1d3200bc00105d5 0xba200dc001067a 0x1bec16a401f8002) (w 0x4086833d069e 0x2404a8ba68043 0x26000868f0e1a 0x6a012c00105cd)))))) (q (q (q (q (q (w 0x440b402794ca 0xc6087824e805b 0xdfa01cc0b71401 0x140400b88ef1f5e) (w 0x126c13186d2807b 0x1af42d78b750832 0x1c6c3958921035e 0x3ac16a83cd0c2a)) (q (w 0xcf4635801b085a 0x1a3c01e8995021a 0x6401682c71456 0x1a020c0010562) (w 0x10a400e83372386 0x29bc3e587ff10be 0x1e8c3d287a7161a 0x4fc003c64b0f3a))) (q (q (w 0x28ac50b80411222 0x287401682c70012 0x265400f8073136e 0x400c89d1007a) (w 0x9484a802d0072 0x336c0768bf28013 0x762d389b7143a 0x9e000810d004d)) (q (w 0x169c66d8b7b1a65 0xb603989b7143a 0x2444016808b1455 0x644e8868f004e) (w 0x23bc00c85d30aae 0x28a400489f3002e 0xe22016c01f132a 0x194413d8a1700f2)))) (q (q (q (w 0x1af458986d50c8a 0x1ca45c491670966 0x384411583190de6 0x139c2ff868f15ae) (w 0x23bc00c89d1136e 0x265400489f3002e 0x28a40168a01003e 0xd0c56b40098002)) (q (w 0x2651480090002 0x24016c00112ed 0xc600080308013 0xc4097813101a1) (w 0xc6388852b013a 0xe600082eb11dd 0xb6201ec5af0725 0x4c18f87ad01be))) (q (q (w 0x84401e85850aea 0x287438e85af06ce 0x285c38e809b136e 0x280400489d1006a) (w 0x4e00080190062 0x1c74009832f0079 0x244f980311402 0x9cc0b580d28027)) (q (w 0x26e404890591972 0x98c0f887eb18de 0xc6435d84411192 0x4d415982d502a2) (w 0x5a400c8039003e 0x408682b101d6 0x355c8df8606807b 0x1ff459b82a71be6))))) (q (q (q (q (w 0x1f343e58b9d155e 0x31bc82c81df0412 0x287401e81b703aa 0x7c3258073136e) (w 0xe401a8a1713a2 0x240188a010032 0x43415880eb02d2 0x217c3ac403d8002)) (q (w 0x1e9c32b836306be 0x1624197813f1522 0xc4500803d1222 0x274401c801f00e6) (w 0x2450e89b70032 0x1d0c4f980131456 0x1f0400f40098002 0x274400483e30072))) (q (q (w 0x401a8a170032 0x335460580828027 0x474803879d0f46 0x74434983e30c96) (w 0x28ac3858f17046a 0xe400f80730026 0x644e8800907c6 0x260008035142e)) (q (w 0x22009c001069d 0x13a004c00112ee 0x21406840198fa6 0x411e403180fa) (w 0x10600082d4807b 0x3ea024c0010219 0x4167404f8002 0x156000810e80a3)))) (q (q (q (w 0xac202cc00105a1 0x419e405d8002 0x186000817880bf 0x88a031c00106b1) (w 0x402240658002 0x19e000834c808b 0x2d12034c001042d 0x48c3406b8002)) (q (w 0x1d60008ad480e3 0x8aa03bc001045d 0x45db40798002 0x1fe000863080f7) (w 0x38ca01ac0010069 0x463640838002 0x21e0008480810b 0xb1a044c00101c5))) (q (q (w 0x434e408b8002 0x20e04189d08003 0x1542046c4fb1451 0x244200cc9750032) (w 0x27cc2678019186a 0xb400489e28033 0x2c35e81ae8123 0x1b4c4648fc70002)) (q (w 0x1a3c00f827b0512 0x17c0638d0b0cc2 0x33dc67f40018bfe 0x1ffc35387a1155e) (w 0x16bc5a88d8f0ff6 0x244204ac36719ae 0x16bc04a80011b5a 0x14041bc801f06ce))))))) (q (q (q (q (q (q (w 0xd450b89b70122 0x600b88ef1402 0x3dc45887a717e9 0xfbc0038064812f) (w 0x472c1c28283012e 0x26dc1b383ff012a 0x7c00089d100e6 0xd450b850106f2)) (q (w 0x28a400b88ef1402 0x22c51540018122 0x600080079452 0x1d5c18c871b1939) (w 0x1b5435283671e92 0x9ec14488c90996 0x1ffc3ce8a6f0d1e 0x5c4778bf50f4a))) (q (q (w 0x19600f87510076 0x32740208ffd1985 0x19cc18c81b715d6 0x241b380650702) (w 0x2744325868f00ba 0x1e8c3e58035142e 0x23bc5fa87a50ffe 0x7c3a8803b002e)) (q (w 0x600380011452 0x33dc6ab8483070d 0x6ec00040079d1a 0x20201dca010122) (w 0x1964888305005e 0x192045c4c50b1e 0x40458b31065e 0x33da032c4c50122)))) (q (q (q (w 0x22e3ea880319f2 0xc7c5d580111b01 0x14041bc85ff0116 0xd450b871d136e) (w 0xa0c13e801711de 0x42bc858b003e 0xeb466540118122 0xc7c00f80730116)) (q (w 0x1944e880111662 0x9f414182891192 0x26dc048850106f2 0x23bc0008035142e) (w 0x4601d801f002e 0xc5201dccf720b9 0x1e8401d8f9d1a06 0x1fec35486a714a2))) (q (q (w 0x441c382d30ff2 0x26dc048850106f2 0xd450b80010e3a 0xd9c00f801711de) (w 0x35c25b808e8023 0x33f451e84aa8077 0x1e9c5538a5110be 0x202467b80658f3e)) (q (w 0x9f42c08d870faa 0x364443d82890506 0xde400f808b8b02 0x26dc00080910a02) (w 0x28f467b8300811f 0x2abc67e85db08f6 0x1ffc5538a510f42 0x23c1c387f90ff6))))) (q (q (q (q (w 0xde400f801711de 0x28042c089b70a02 0x22a047c0910002 0x28044db850106f2) (w 0x5c477801f0002 0x370481740958122 0x1e9c42f8cfd054e 0x2062003cc89000e)) (q (w 0x1ffc3d08aaf1ad2 0xd7c2c080070ff6 0x27c44168064800f 0x16041c4832d05b2) (w 0x11ec46b406590f6 0x2abc67e85db054e 0x1fe43ff8aa714a2 0x21ec1b1800700ca))) (q (q (w 0x23bc04a80078b02 0x7c500808f002e 0x244000850106f2 0x163c0374065936e) (w 0x183c36a89110d4a 0x9ec14488c90996 0x1714000850106f2 0x23bc04882650d26)) (q (w 0x445158065002e 0xd450b89d10c96 0x7c0f58001803e 0x4162037c01711de) (w 0x31340e981df18de 0xd743e585d70ed6 0x2fd4037864b0f46 0x23bc36689d10002)))) (q (q (q (w 0x19400b85c504ca 0x285c388801f00ba 0xb40088a2b006a 0x242a889748003) (w 0xb401c40118002 0x437400089f280cb 0x194004801113c6 0x2b3486182348023)) (q (w 0x1aec10d406f8ece 0x8d48618983005e 0x1bc33084c5003e 0x274485f91ae805f) (w 0x28ec615406f823a 0x1bc330802f010e 0x285c86a8a010032 0x27cc08e84cf1456))) (q (q (w 0xd4004801113c6 0x7c032800106fa 0x944ca4001805a 0x601680010013) (w 0x342008c045003d 0x23ba017c04f00aa 0x450080170022 0xd601b81da8023)) (q (w 0x76a027c02d0021 0x39e401380210d2e 0x1a5c01a40558002 0x4013802109fe) (w 0x3eac3c18bf28043 0x2ac41b09036804f 0x18467482591736 0x232201ac5a70632)))))) (q (q (q (q (q (w 0x2c218889f1e86 0x1ca47bc8a6516e6 0x1a5c28d874d0e36 0x169c66d80350ea2) (w 0x2e0a037c9b7143a 0x10dc1ee801d0b0e 0x38c42668d0b0ebe 0x76c01b8029010a)) (q (w 0x192431185a700de 0x299200ec001141a 0xa63a58f79085e 0xa0c1958ce91561) (w 0xa400e406f8b4e 0x28742d38cdb006a 0xc74807401d936e 0x1f52014cb9b123a))) (q (q (w 0x74043c36506c2 0x336c01a804100de 0x26dc2d380691222 0x365200ec05d143a) (w 0xc7463e87d504fa 0x169c2c38ce90aee 0x21c03785a70052 0x1244888cdb00de)) (q (w 0x28744db85a7003a 0x1a5473e8266803b 0x21400d8fa91c62 0x1c3c0ed81f5006e) (w 0x17402f80410cb2 0x2ca400540298002 0x6c37886f31cfa 0x17c0148697085a)))) (q (q (q (w 0x1c946c2401b8e1e 0x2abc14d80268053 0x1ffc28f8a6f0f42 0x1f548e587f70ff6) (w 0x1bc2d383ed0052 0x169c66d806f010e 0x285a013ca1d136e 0x4d4280801d0036)) (q (w 0x13c01389110092 0x6c2ab80208037 0x28a401389110092 0x265402781350a02) (w 0x1f4c4f1801f0072 0x5743ea401b809e 0x22b418f87a7169a 0x169c51c8d811162))) (q (q (w 0x26dc1b3871d1172 0x760008a0d143a 0x169c00e89b111b9 0x7c01c8995009e) (w 0x6e012802d0036 0x6c00ec02d1401 0x40168a0c8037 0x18c00a800a8043)) (q (w 0x60200ac4af056a 0x20473b4027805e 0xea014c05f15d6 0x29f402680bf052a) (w 0x37c4239802f034a 0x2b84270918100c2 0x13645b290091f32 0xd62958001118e))))) (q (q (q (q (w 0xe0423c82890959 0x15ec2c6841d19de 0x332c60587ff0632 0xec43d187a5008e) (w 0x27444888bf500e6 0x1ac4ca4037943a 0x9dc052828c8077 0x1464028804b01e2)) (q (w 0x1dc571829502b6 0x2bac66f869500f2 0x17429988c70236 0xf14040404b8e22) (w 0x6940258c6f1cee 0x14cc26285f50052 0xa62e9808d095e 0x27441d88073008d))) (q (q (w 0x10c02f801513c6 0x278c1b38036802b 0x8400d85d3136e 0x8400a8035005a) (w 0xa400f85d3011a 0x5600d813506fa 0x174c046802b0051 0x54015803a8053)) (q (w 0x6c2e9808d00ca 0xae07089f2802b 0xa44e8864d003d 0xac00a86451d7a) (w 0x8400d85d3011a 0x28e200ac065026a 0x3aac3fb8a6f1d86 0x14cc058819b1192)))) (q (q (q (w 0x2652014c3670036 0x6c262802900a6 0x39ec6cd88c88053 0x1e7c145879c8057) (w 0xc5a01ac9d117ea 0x2a440f5803504fa 0xd9c4e88073136e 0x332c01080650b16)) (q (w 0x27441d8806500e6 0x265400f80290042 0x6c03d89e3004a 0x285a014c379002a) (w 0x7fc38a859d1f82 0x14ac27c8e6f005e 0x1fdc4f18a6f09b2 0x16442be858f0d12))) (q (q (w 0xcbc8208bab070a 0x26dc38e801b06ce 0x278c2c7867c806b 0xd400440379222) (w 0x5401080291222 0xb44f94015805a 0xc48cc4015802a 0x140d282950166)) (q (w 0x17d403c806700fe 0x162628ee9004e 0x14514832f197d 0x133485540059222) (w 0x14fc02a80131452 0x16ec58f40218036 0x84002402786ce 0x9c3ce91af0a7e)))))))) (q (q (w 0x265408e81350036 0x1401989e2800b 0xe400f8025132a 0x11b2002c02d002a) (w 0x1240098be9137a 0xb451540138a7e 0x3dac5004015800a 0x3dac0388a288037)) (q (w 0x19461580448043 0xfd2013c001003e 0x38e41538fab08f2 0x1ffc42f8a491aae) (w 0x1e743d287a7149a 0x19402285a9004e 0x3dac4db8a1d0042 0x86000801f002a)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,15101280465),(2,127),(3,20771337609743357321480494269187039257),(4,2031680),(5,14631420108),(6,9408956494008813191369),(7,140204712927447),(8,16644833366),(9,1148541614333436061),(10,254),(11,153),(12,74961296977419445133844502),(13,1148541064577622112),(14,1835104),(15,40),(16,959377228058656833),(17,9408956494008813166740),(18,193),(21,614086269753963408847869911065),(22,249),(23,14295408774),(27,614082338309935348177262813192),(28,2031640),(29,1572928),(30,12684992669),(31,1148548762434142399),(32,103366039732372),(34,1026874047126118425),(36,14295474325),(40,1548437),(43,1107994922492248199),(44,1351829),(46,179),(50,24),(56,17114833144),(58,140204712927445),(65,1638472),(68,138000320405637),(69,2535563673064374673032285958512665),(70,16912449632),(73,900803498022608937),(148,68009936571630681253355656),(180,17114325164),(251,140202833805527),(281,12819341489),(304,9408879933364702134444),(305,12483698833),(306,140202833797292),(309,1148544913673625790),(339,193522435891291),(492,1026937276696404100),(512,1148544913740783751),(550,1148541614333436064),(567,8781573520375263109284),(628,126034354081518715711144013),(747,1148541614467678398),(771,6490680590218210865775342848057392),(794,3837359664329499680776),(823,1531279404482338889),(832,140203236532443),(870,140202833797321),(885,1071980420131061933),(940,7139717697535322551235190590914604),(950,140203706269886),(978,3514649),(979,3547417),(987,3383583),(997,3481897),(1001,8322211925),(1036,1261030437330010129),(1207,3579060207452598640665),(1299,89464348029149190027550728),(1318,3383639),(1363,3416405),(1388,262470492037476332793191841836),(1395,105015844151461),(1455,2398355975300804952081),(1616,140204511650014),(1707,175930249584699),(1757,31433842382079911780335624),(1788,936861435589664925),(1853,123709957578897),(1855,140202833731774),(1873,2555893126203498307718973206241288),(1919,193520556802135),(1931,1004350550357254152),(1939,423386199433093142),(1957,153937466564616),(1973,140204444393673),(1987,123709958037705),(2031,31433842382078812268707848),(2038,3468379745755899019272),(2044,6937173413731375992848760355668055),(2091,123708548292761),(2103,140204511649982),(2145,1148554259522642124),(2231,238048629997616),(2263,10331293683941938372633),(2275,89466598545441380863647761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2755209 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x6a004cf6b0011 0x20c00a80090042 0x8601680228037 0x11ba006c3c10019) (w 0x164861876504c6 0x3e1c1bb816900a2 0x1f4006812900ae 0x4c0d28021005e)) (q (w 0x1740328135089a 0x6c00a802d0e16 0x20c00a800906fa 0x3601689e28013) (w 0x9f430340098012 0x289c6ab82a70eb2 0x128c3e587ff10be 0x18d43d187a50f4e))) (q (q (w 0x28a43268f4b12de 0x1cc50e8a0d136e 0xb4000801f008a 0x6e01680708027) (w 0x19400d80130039 0xea009c0150012 0x4e009801b804a 0x7da00ec27b0dd5)) (q (w 0x3a8c50b40218a56 0x174c03a808d00e6 0x7c0168a0d136e 0x982011c0050002) (w 0x77c0f98dbb003a 0x167437886f31ff2 0x39fc3b6906f0016 0x7c34086b300ba)))) (q (q (q (w 0x1048e388c8803b 0x1934024803d1cf6 0x9e000801f141a 0x954200802f0081) (w 0x1bac36a800b04a2 0x2444197838104f6 0x17465086f1004e 0x174c03a808d005a)) (q (w 0xe34080030d66 0x77c16f805b005d 0x8cc6dd80930082 0x2d413d826315ce) (w 0x3c5c0c986eb07ba 0x5a4001859d2186 0x1ffc00e835d06ee 0x1e943db8a4d0f96))) (q (q (w 0x4747a5879d0f46 0x844f980230d66 0x102c0168a0d0c9a 0x240328073026a) (w 0x7c02e8013002a 0xe00d800d0002 0x14515400989ce 0x217c003916e800b)) (q (w 0x1f4c2c08eff0116 0x5c477801f0006 0x444ca89b7143a 0x1b3400240079402) (w 0x2b62005c9d1000e 0x16e42d981bd09d2 0x3f7c3cf835f06c6 0xa2440c8b5f1fda))))) (q (q (q (w 0x192408e84cf00da 0x3c9a006c01f0006 0x344648e7b0b3a 0x4744db8a0d143a) (w 0xc82b88ef13e6 0x196401f400d8002 0x46262826b0d66 0xc4f9811d0031)) (q (w 0x285c00680390012 0x1c4e8800b0022 0x28a2005c005132a 0xac00f400d801e) (w 0x2241ec8df8801f 0x1c242eb876b097e 0x4600080090b8a 0xdc008835d001d))) (q (q (w 0x5c13288ef00e6 0x2c2058995001a 0x1400385c5141a 0x160008009003e) (w 0x46bc3cf8aa70cdd 0x2834205801711de 0x400f800313e6 0x94016800b000a)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h16 h28 h44 h58 h59 h64 h91 h92 h110 h120 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z4138 u60 60),Z1005,Z1005⟩,Z1810,Z2560⟩,⟨⟨Z177,Z3820,Z177,Z177⟩,Z1190,(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z498,Z3948,Z498,Z498⟩,(R u92 Z1446 92),Z2170,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z735 15),Z4065,(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R Z1627 u16 16) u28 28),Z2341,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1057 21),Z4158,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z1844 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R Z272 u5 5),Z3877,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1226 120),Z2020,Z2799⟩,⟨⟨(R u15 Z525 15),Z3991,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1506,Z2218,(R u57 Z3112 57)⟩,⟨⟨Z822,Z4082,Z822,Z822⟩,(R u37 (R u1 Z1678 1) 37),Z2385,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),(R u37 Z1875 37),Z2645⟩,⟨⟨Z336,Z3908,Z336,Z336⟩,(R (R Z1310 u28 28) u58 58),Z2052,Z2850⟩,⟨⟨(R u92 Z603 92),(R Z4012 u60 60),(R u92 Z603 92),(R u92 Z603 92)⟩,Z1536,Z2261,(R Z3183 u58 58)⟩,⟨⟨Z898,Z4102,Z898,Z898⟩,Z1749,Z2411,Z3505⟩⟩,⟨⟨⟨Z150,Z3775,Z150,Z150⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z421 1),Z3929,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R u91 Z1375 91) 92),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨Z681,Z4032,Z681,Z681⟩,Z1557,(R u37 Z2287 37),Z3251⟩,⟨⟨Z943,Z4119,Z943,Z943⟩,Z1771,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1013 u28 28),Z4142,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1817,(R Z2567 u58 58)⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,Z1199,(R u101 Z1985 101),Z2771⟩,⟨⟨Z502,Z3952,Z502,Z502⟩,(R u85 Z1475 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z743 15),Z4069,(R u15 Z743 15),(R u15 Z743 15)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2345,Z3334⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1062 85),(R Z4165 u60 60),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1850,(R Z2616 u59 59)⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,Z1235,(R Z2032 u56 56),Z2824⟩,⟨⟨(R u91 Z546 91),Z3995,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1513,Z2222,(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4086,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),(R u15 Z2389 15),Z3445⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z1890 101),Z2651⟩,⟨⟨Z372,(R Z3915 u60 60),Z372,Z372⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u120 Z2056 120),(R u120 Z2888 120)⟩,⟨⟨(R u15 Z619 15),Z4019,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1542,Z2265,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z904,Z4106,Z904,Z904⟩,Z1753,Z2420,Z3510⟩⟩,⟨⟨⟨Z156,Z3782,Z156,Z156⟩,Z1154,(R u37 Z1915 37),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z441 65),Z3933,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R u91 Z1422 91) 92),(R (R Z2138 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨Z698,Z4037,Z698,Z698⟩,(R u15 Z1569 15),(R u101 Z2316 101),(R Z3259 u128 128)⟩,⟨⟨(R u91 Z967 91),Z4124,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1782,Z2479,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1020 92),Z4147,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1824,Z2577⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,Z1216,(R u101 Z1996 101),(R u120 Z2791 120)⟩,⟨⟨Z506,(R Z3958 u60 60),Z506,Z506⟩,(R u85 Z1488 85),Z2198,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R u15 Z748 15) u16 16),Z4073,(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,(R u92 Z1644 92),Z2349,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),Z1859,Z2624⟩,⟨⟨(R Z296 u69 69),Z3886,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2043 120),(R Z2830 u56 56)⟩,⟨⟨(R u91 Z558 91),Z4000,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1517,Z2253,(R u121 Z3150 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4090,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1726,Z2394,Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u101 Z1896 101),(R u120 Z2674 120)⟩,⟨⟨Z396,Z3920,Z396,Z396⟩,(R u92 Z1328 92),(R u57 Z2070 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z650,Z4023,Z650,Z650⟩,Z1546,Z2269,Z3211⟩,⟨⟨Z927,(R Z4111 u60 60),Z927,Z927⟩,Z1757,(R Z2434 u79 79),Z3517⟩⟩,⟨⟨⟨Z160,Z3787,Z160,Z160⟩,(R u85 Z1166 85),(R u101 Z1937 101),Z2697⟩,⟨⟨Z455,Z3938,Z455,Z455⟩,(R u92 (R u91 Z1426 91) 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z708,Z4041,Z708,Z708⟩,(R u91 Z1584 91),(R Z2325 u110 110),Z3263⟩,⟨⟨(R u91 Z979 91),Z4128,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1796,(R (R Z2485 u110 110) u128 128),Z3570⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨(R u92 Z1030 92),Z4152,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1837,(R Z2588 u122 122)⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,(R u120 Z1221 120),(R u101 Z2000 101),(R u120 Z2795 120)⟩,⟨⟨Z516,Z3982,Z516,Z516⟩,Z1500,Z2207,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z817,Z4078,Z817,Z817⟩,Z1659,Z2354,Z3378⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,(R u21 Z1077 21),Z1868,Z2639⟩,⟨⟨(R u15 Z308 15),Z3901,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u121 (R u91 Z1277 91) 121),Z2048,(R u120 Z2840 120)⟩,⟨⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z4004,(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,Z1529,Z2257,Z3178⟩,⟨⟨Z894,(R Z4098 u60 60),Z894,Z894⟩,Z1732,(R u15 Z2400 15),Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u37 Z1906 37),(R u120 Z2679 120)⟩,⟨⟨Z403,Z3925,Z403,Z403⟩,(R u92 (R u91 Z1369 91) 92),(R u121 Z2093 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4027,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1551,Z2275,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z931,Z4115,Z931,Z931⟩,Z1762,(R (R Z2457 u16 16) u44 44),Z3524⟩⟩,⟨⟨⟨Z172,Z3810,Z172,Z172⟩,Z1180,(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z492,Z3943,Z492,Z492⟩,(R u92 (R u91 Z1430 91) 92),(R (R Z2166 u110 110) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R Z719 u110 110),Z4045,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u91 Z1597 91),Z2335,Z3321⟩,⟨⟨Z989,Z4133,Z989,Z989⟩,Z1800,(R u57 Z2490 57),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1008,Z4139,Z1008,Z1008⟩,Z1811,(R Z2562 u58 58)⟩,⟨⟨Z178,Z3821,Z178,Z178⟩,Z1193,(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z499,Z3949,Z499,Z499⟩,(R u21 Z1455 21),Z2181,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z736 15),Z4066,(R u15 Z736 15),(R u15 Z736 15)⟩,(R (R Z1628 u28 28) u64 64),Z2342,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4159,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1845,Z2594⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,(R u120 Z1227 120),Z2022,Z2804⟩,⟨⟨(R u15 Z530 15),Z3992,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1507,Z2219,(R u57 Z3117 57)⟩,⟨⟨Z823,Z4083,Z823,Z823⟩,(R u101 (R u65 Z1692 65) 101),(R u15 Z2386 15),Z3436⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z2646⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3909,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u120 Z2053 120),Z2851⟩,⟨⟨(R u92 Z607 92),Z4014,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1539,Z2262,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z899,Z4103,Z899,Z899⟩,Z1750,Z2413,Z3506⟩⟩,⟨⟨⟨Z151,Z3776,Z151,Z151⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z434 65),Z3930,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1384 91),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4033,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R u15 Z1561 15),(R u37 Z2290 37),Z3253⟩,⟨⟨Z946,(R Z4121 u60 60),Z946,Z946⟩,Z1773,Z2466,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u28 28),Z4143,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1818,Z2570⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,(R Z1205 u56 56),(R u101 Z1986 101),(R Z2776 u56 56)⟩,⟨⟨Z503,Z3953,Z503,Z503⟩,(R u85 Z1478 85),(R (R Z2194 u44 44) u59 59),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u15 Z744 15),Z4070,(R u15 Z744 15),(R u15 Z744 15)⟩,(R u92 Z1633 92),Z2346,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1064 85),(R Z4166 u60 60),(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1854,(R Z2618 u59 59)⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,(R u57 Z1242 57),(R Z2034 u56 56),Z2825⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,Z1514,Z2250,(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4087,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1712,Z2390,Z3446⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z2657⟩,⟨⟨(R Z374 u16 16),Z3916,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1319,(R u120 Z2057 120),(R u120 Z2897 120)⟩,⟨⟨(R u15 Z621 15),Z4020,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1543,Z2266,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z922,Z4107,Z922,Z922⟩,Z1754,Z2425,Z3512⟩⟩,⟨⟨⟨Z157,Z3783,Z157,Z157⟩,(R u85 Z1156 85),(R u101 Z1932 101),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z443 65),Z3934,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u91 Z1423 91) 92),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z700,Z4038,Z700,Z700⟩,(R u15 Z1573 15),(R u101 Z2317 101),(R Z3260 u128 128)⟩,⟨⟨Z969,Z4125,Z969,Z969⟩,Z1785,(R (R Z2482 u110 110) u128 128),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1023 92),Z4148,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1825,Z2579⟩,⟨⟨Z192,Z3861,Z192,Z192⟩,(R u120 Z1217 120),(R u101 Z1997 101),(R u120 Z2792 120)⟩,⟨⟨Z509,Z3959,Z509,Z509⟩,(R u85 Z1490 85),Z2201,(R u92 Z3087 92)⟩,⟨⟨(R (R u15 Z749 15) u16 16),Z4074,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,Z1646,Z2351,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z1865,Z2626⟩,⟨⟨(R Z298 u69 69),Z3895,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),(R u120 Z2045 120),(R u120 Z2837 120)⟩,⟨⟨(R Z560 u79 79),Z4001,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1518,Z2254,Z3155⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4092,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1727,(R u15 Z2395 15),Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u101 Z1898 101),Z2675⟩,⟨⟨Z400,Z3921,Z400,Z400⟩,Z1331,(R u57 Z2074 57),(R u120 Z2908 120)⟩,⟨⟨Z651,Z4024,Z651,Z651⟩,Z1547,Z2271,Z3231⟩,⟨⟨Z928,Z4112,Z928,Z928⟩,Z1758,Z2435,Z3519⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,(R u85 Z1167 85),(R u101 Z1938 101),Z2700⟩,⟨⟨Z486,Z3939,Z486,Z486⟩,(R u92 (R u91 Z1427 91) 92),Z2145,(R u121 Z2940 121)⟩,⟨⟨Z709,Z4042,Z709,Z709⟩,(R u91 Z1586 91),Z2330,Z3317⟩,⟨⟨(R u91 Z980 91),(R Z4130 u60 60),(R u91 Z980 91),(R u91 Z980 91)⟩,Z1797,(R Z2486 u128 128),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3660,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z4153,Z1038,Z1038⟩,(R Z1839 u44 44),(R Z2589 u122 122)⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,Z1222,Z2011,Z2796⟩,⟨⟨(R u15 Z517 15),Z3983,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1501,Z2211,Z3105⟩,⟨⟨Z818,Z4079,Z818,Z818⟩,(R u37 (R u1 Z1666 1) 37),Z2355,Z3395⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),Z1869,Z2641⟩,⟨⟨(R u15 Z309 15),Z3905,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u121 Z1280 121),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4007,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1530,Z2258,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z895,Z4099,Z895,Z895⟩,Z1734,(R u15 Z2401 15),Z3491⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u120 Z2680 120)⟩,⟨⟨Z404,Z3926,Z404,Z404⟩,(R u92 (R u91 Z1370 91) 92),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4028,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1552,Z2276,(R Z3235 u64 64)⟩,⟨⟨Z932,Z4116,Z932,Z932⟩,Z1763,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨Z173,Z3813,Z173,Z173⟩,Z1182,(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,(R u92 Z1433 92),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R Z720 u110 110),(R Z4047 u60 60),(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1603 u79 79),Z2336,Z3322⟩,⟨⟨Z992,Z4134,Z992,Z992⟩,Z1801,(R u121 Z2516 121),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1010 u28 28),Z4140,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1813,(R Z2563 u58 58)⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,Z1194,(R u37 Z1972 37),Z2753⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,(R u21 Z1458 21),Z2188,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u15 Z737 15),Z4067,(R u15 Z737 15),(R u15 Z737 15)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2343,Z3331⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3668,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨(R u85 Z1060 85),Z4160,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1847,Z2613⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,(R u120 Z1228 120),Z2026,Z2806⟩,⟨⟨(R u91 Z541 91),Z3993,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1511,Z2220,(R u57 Z3118 57)⟩,⟨⟨(R Z824 u79 79),Z4084,(R Z824 u79 79),(R Z824 u79 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2387,Z3437⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1086 21),(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨Z353,Z3911,Z353,Z353⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 Z2054 120),Z2858⟩,⟨⟨Z613,Z4016,Z613,Z613⟩,Z1540,Z2263,Z3193⟩,⟨⟨Z901,Z4104,Z901,Z901⟩,Z1751,Z2414,Z3508⟩⟩,⟨⟨⟨Z152,Z3778,Z152,Z152⟩,(R u21 Z1142 21),(R u37 Z1912 37),Z2687⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1393 91),Z2112,(R u57 Z2928 57)⟩,⟨⟨(R Z695 u16 16),Z4035,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1562,Z2299,Z3257⟩,⟨⟨(R Z957 u27 27),Z4122,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1774,Z2468,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1015 u28 28),(R Z4145 u60 60),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1819,Z2573⟩,⟨⟨Z185,Z3833,Z185,Z185⟩,(R Z1206 u56 56),(R u101 Z1987 101),(R Z2777 u56 56)⟩,⟨⟨Z504,Z3954,Z504,Z504⟩,(R u85 Z1481 85),(R (R Z2195 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R (R u15 Z746 15) u16 16),Z4071,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,(R u92 Z1637 92),Z2347,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1065 85),Z4167,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1855,(R Z2619 u59 59)⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,(R u57 Z1245 57),(R Z2035 u56 56),Z2826⟩,⟨⟨(R u91 Z548 91),Z3997,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1515,Z2251,(R u121 Z3143 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4088,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1723,(R u15 Z2391 15),Z3449⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u101 Z1894 101),Z2663⟩,⟨⟨(R Z375 u16 16),Z3917,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u92 Z1325 92),Z2064,(R u120 Z2898 120)⟩,⟨⟨(R u15 Z622 15),Z4021,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1544,Z2267,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z924,Z4108,Z924,Z924⟩,Z1755,(R Z2430 u79 79),Z3514⟩⟩,⟨⟨⟨Z158,Z3784,Z158,Z158⟩,(R u85 Z1157 85),(R u101 Z1934 101),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z449 65),Z3935,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R u91 Z1424 91) 92),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨Z702,Z4039,Z702,Z702⟩,(R u91 Z1580 91),(R u101 Z2320 101),(R Z3261 u128 128)⟩,⟨⟨(R u91 Z970 91),Z4126,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1788,(R Z2483 u110 110),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1024 92),Z4149,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1828,Z2583⟩,⟨⟨Z193,Z3866,Z193,Z193⟩,(R u120 Z1218 120),(R u101 Z1998 101),(R u120 Z2793 120)⟩,⟨⟨Z512,Z3960,Z512,Z512⟩,(R u85 Z1493 85),Z2203,(R u92 Z3088 92)⟩,⟨⟨Z814,(R Z4076 u60 60),Z814,Z814⟩,(R u92 Z1649 92),Z2352,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1866,Z2630⟩,⟨⟨Z300,Z3899,Z300,Z300⟩,(R u121 Z1271 121),Z2046,(R u120 Z2838 120)⟩,⟨⟨Z565,Z4002,Z565,Z565⟩,Z1519,Z2255,Z3158⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4093,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1728,(R u15 Z2398 15),Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z2676⟩,⟨⟨Z401,Z3922,Z401,Z401⟩,(R Z1339 u122 122),(R u57 Z2076 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z654,Z4025,Z654,Z654⟩,Z1548,Z2273,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z929,Z4113,Z929,Z929⟩,Z1760,Z2437,Z3521⟩⟩,⟨⟨⟨Z163,Z3792,Z163,Z163⟩,(R u85 Z1168 85),(R Z1957 u110 110),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z488,Z3941,Z488,Z488⟩,(R u92 (R u91 Z1428 91) 92),Z2158,(R u121 Z2941 121)⟩,⟨⟨Z711,Z4043,Z711,Z711⟩,Z1588,Z2332,Z3318⟩,⟨⟨(R u91 Z982 91),Z4131,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1798,(R (R Z2487 u110 110) u128 128),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),(R Z4156 u60 60),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z1842 u44 44),(R Z2591 u122 122)⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,(R u120 Z1223 120),Z2016,Z2797⟩,⟨⟨(R u15 Z519 15),Z3984,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1503,Z2214,(R u57 Z3106 57)⟩,⟨⟨Z819,Z4080,Z819,Z819⟩,(R u37 (R u1 Z1672 1) 37),Z2382,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),Z1870,Z2642⟩,⟨⟨(R u15 Z320 15),Z3906,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1288,Z2050,(R u120 Z2842 120)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4008,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1532,Z2259,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z896,Z4100,Z896,Z896⟩,Z1735,(R u15 Z2402 15),Z3500⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z1908 37),Z2681⟩,⟨⟨Z405,Z3927,Z405,Z405⟩,(R u92 (R u91 Z1372 91) 92),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4029,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1553,(R u37 Z2278 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z933,Z4117,Z933,Z933⟩,Z1765,(R (R Z2459 u16 16) u64 64),Z3539⟩⟩,⟨⟨⟨Z174,Z3816,Z174,Z174⟩,Z1187,(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z496,Z3946,Z496,Z496⟩,(R u92 Z1436 92),(R (R Z2168 u110 110) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z722 u110 110),Z4048,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1606,Z2339,Z3323⟩,⟨⟨Z995,Z4135,Z995,Z995⟩,Z1808,Z2537,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u28 28),Z4141,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1814,(R Z2565 u58 58)⟩,⟨⟨Z182,Z3824,Z182,Z182⟩,Z1196,(R u37 Z1974 37),Z2770⟩,⟨⟨Z501,Z3951,Z501,Z501⟩,(R u21 Z1461 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨(R u15 Z740 15),Z4068,(R u15 Z740 15),(R u15 Z740 15)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2344,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1061 85),Z4161,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1849,(R Z2615 u59 59)⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,Z1229,Z2029,Z2823⟩,⟨⟨Z542,Z3994,Z542,Z542⟩,Z1512,Z2221,(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4085,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1703 65) 101),Z2388,Z3439⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1889 101),Z2650⟩,⟨⟨Z369,Z3913,Z369,Z369⟩,(R (R Z1313 u10 10) u58 58),Z2055,(R u120 Z2886 120)⟩,⟨⟨Z618,Z4017,Z618,Z618⟩,Z1541,Z2264,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z903,Z4105,Z903,Z903⟩,Z1752,Z2416,Z3509⟩⟩,⟨⟨⟨Z155,Z3780,Z155,Z155⟩,(R u21 Z1144 21),(R u37 Z1913 37),Z2689⟩,⟨⟨(R u65 Z440 65),Z3932,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u91 Z1421 91) 92),Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4036,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R u15 Z1563 15),(R u101 Z2313 101),(R Z3258 u128 128)⟩,⟨⟨(R Z962 u27 27),Z4123,(R Z962 u27 27),(R Z962 u27 27)⟩,Z1775,Z2470,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1017 92),Z4146,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1822,Z2574⟩,⟨⟨Z187,Z3835,Z187,Z187⟩,(R u120 Z1215 120),(R u101 Z1995 101),(R u120 Z2790 120)⟩,⟨⟨Z505,Z3955,Z505,Z505⟩,(R u85 Z1482 85),(R Z2196 u59 59),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R u15 Z747 15) u16 16),Z4072,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,(R u92 Z1643 92),Z2348,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z1858,Z2623⟩,⟨⟨(R Z294 u69 69),Z3885,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1256 u27 27),Z2042,(R Z2829 u56 56)⟩,⟨⟨(R u91 Z554 91),Z3998,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1516,Z2252,(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4089,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1724,(R u15 Z2392 15),Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u101 Z1895 101),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R Z378 u16 16),Z3918,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u92 Z1326 92),(R u57 Z2067 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4022,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1545,Z2268,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z926,Z4109,Z926,Z926⟩,Z1756,(R Z2432 u79 79),Z3515⟩⟩,⟨⟨⟨Z159,Z3786,Z159,Z159⟩,(R u85 Z1159 85),(R u101 Z1935 101),Z2693⟩,⟨⟨(R u65 Z450 65),(R Z3937 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u91 Z1425 91) 92),(R (R Z2142 u10 10) u58 58),(R u121 Z2938 121)⟩,⟨⟨Z705,Z4040,Z705,Z705⟩,Z1583,(R u101 Z2322 101),(R Z3262 u128 128)⟩,⟨⟨(R u91 Z971 91),Z4127,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1791,(R (R Z2484 u110 110) u128 128),Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 Z1026 92),(R Z4151 u60 60),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1830,Z2586⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,Z1220,(R u101 Z1999 101),(R u120 Z2794 120)⟩,⟨⟨(R u15 Z513 15),Z3981,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1496,Z2205,(R u92 Z3098 92)⟩,⟨⟨Z816,Z4077,Z816,Z816⟩,(R Z1656 u128 128),Z2353,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z1867,Z2636⟩,⟨⟨(R u15 Z305 15),Z3900,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2047 120),(R u120 Z2839 120)⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4003,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,Z1525,Z2256,Z3166⟩,⟨⟨Z883,(R Z4097 u60 60),Z883,Z883⟩,Z1729,Z2399,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z1905,(R u120 Z2678 120)⟩,⟨⟨Z402,Z3923,Z402,Z402⟩,(R u92 (R u91 Z1368 91) 92),(R u57 Z2080 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z663,Z4026,Z663,Z663⟩,Z1549,Z2274,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z930,Z4114,Z930,Z930⟩,Z1761,(R (R Z2456 u44 44) u64 64),Z3522⟩⟩,⟨⟨⟨Z164,Z3800,Z164,Z164⟩,(R u85 Z1170 85),Z1958,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z489,Z3942,Z489,Z489⟩,(R u92 (R u91 Z1429 91) 92),(R (R Z2164 u110 110) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z714,Z4044,Z714,Z714⟩,(R u91 Z1592 91),Z2333,Z3319⟩,⟨⟨Z985,Z4132,Z985,Z985⟩,Z1799,Z2488,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1052 21),(R Z4157 u60 60),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R Z1843 u44 44),(R Z2592 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3876,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1224 120),Z2018,Z2798⟩,⟨⟨Z521,Z3988,Z521,Z521⟩,Z1504,Z2217,(R u57 Z3111 57)⟩,⟨⟨Z821,Z4081,Z821,Z821⟩,(R u37 (R u1 Z1677 1) 37),Z2383,Z3433⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1873 37),Z2644⟩,⟨⟨Z332,Z3907,Z332,Z332⟩,(R (R Z1309 u10 10) u28 28),(R u120 Z2051 120),Z2849⟩,⟨⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R Z4011 u60 60),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,Z1533,Z2260,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z897,Z4101,Z897,Z897⟩,Z1737,Z2409,Z3501⟩⟩,⟨⟨⟨Z149,Z3764,Z149,Z149⟩,(R u21 Z1132 21),(R u37 Z1909 37),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z417 1),Z3928,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 (R u91 Z1373 91) 92),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨Z671,(R Z4031 u60 60),Z671,Z671⟩,(R u15 Z1556 15),(R u37 Z2285 37),(R Z3237 u59 59)⟩,⟨⟨Z936,Z4118,Z936,Z936⟩,Z1770,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨Z176,Z3817,Z176,Z176⟩,Z1188,(R u37 Z1962 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z3947,Z497,Z497⟩,(R u92 Z1438 92),(R (R Z2169 u110 110) u122 122),(R u121 Z3026 121)⟩,⟨⟨(R Z723 u110 110),Z4049,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1608,Z2340,Z3325⟩,⟨⟨Z1001,Z4136,Z1001,Z1001⟩,Z1809,Z2541,Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
