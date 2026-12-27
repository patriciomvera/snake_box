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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960827043856) (lf 57349) (lf 57349)) (lf 3288719375) (lf 14966972615) (lf 16040911055)) (node (node (lf 110511187435657) (lf 16912769148) (lf 110511187435657) (lf 110511187435657)) (lf 1482905) (lf 9076798002144061571270) (lf 2072701)) (node (node (lf 14429642887) (lf 17047249022) (lf 14429642887) (lf 14429642887)) (lf 17114341567) (lf 6510338135) (lf 3408159)) (node (lf 125906229436549) (lf 127008023044231) (lf 128108608643239) (lf 3359063))) (node (node (node (lf 565253) (lf 116558433779736) (lf 565253) (lf 565253)) (lf 1450033) (lf 14027448521) (lf 130857723101360)) (node (node (lf 113261375774854) (lf 138549740404776) (lf 113261375774854) (lf 113261375774854)) (lf 12685107355) (lf 123709622493385) (lf 1720444884832075838)) (node (node (lf 6241361947) (lf 15772319828) (lf 6241361947) (lf 6241361947)) (lf 565315) (lf 140202699612375) (lf 3260715)) (node (lf 15503515783) (lf 119311039013061) (lf 136904835916005) (lf 3473761))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 12953460909) (lf 6107603027) (lf 2056371)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 68723839311901) (lf 6376104027) (lf 3227907)) (node (node (lf 1288081174635397134) (lf 138553498501216) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 97926681115943859833552900) (lf 123709958062240) (lf 3408193)) (node (lf 368675) (lf 1925327) (lf 9150634525732254580904) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 14227767331) (lf 40133852209157) (lf 40133852209157)) (lf 1482805) (lf 14497259730) (lf 16712130777)) (node (node (lf 10182981046451145162756) (lf 14228676692) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 139100905906333) (lf 68725987057749) (lf 3522833)) (node (node (lf 1466531) (lf 17046683755) (lf 1466531) (lf 1466531)) (lf 47834058006599) (lf 130307497681093) (lf 3162443)) (node (lf 7315267629) (lf 15906480269) (lf 16980484325) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 4228243471) (lf 14966972559) (lf 16040714415)) (node (node (lf 112709673787525) (lf 105564391079976) (lf 112709673787525) (lf 112709673787525)) (lf 2040001) (lf 9076798002144061472918) (lf 1711436586065559612)) (node (node (lf 153933305790472) (lf 125357748158536) (lf 153933305790472) (lf 153933305790472)) (lf 1144019871287689390) (lf 69825364451415) (lf 3227943)) (node (lf 8412526037914533249156) (lf 1646665) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 35737416605737) (lf 123709085556937) (lf 1007699)) (node (node (lf 97317584773257) (lf 13087703092) (lf 97317584773257) (lf 97317584773257)) (lf 16845856923) (lf 119311307448473) (lf 14093884496544365527102)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 1614019) (lf 1843297) (lf 3211569)) (node (lf 26940786647049) (lf 8560262138234951729288) (lf 136904835915977) (lf 3375461))) (node (node (node (lf 13355835527) (lf 139648446742556) (lf 13355835527) (lf 13355835527)) (lf 12953460881) (lf 14430150867) (lf 1126035161941164210)) (node (node (lf 5704458259) (lf 117660629778496) (lf 5704458259) (lf 5704458259)) (lf 106115557187741) (lf 104576584825608357357961242) (lf 3326211)) (node (node (lf 123705863938193) (lf 16644866148) (lf 123705863938193) (lf 123705863938193)) (lf 125908377215173) (lf 1859683) (lf 3522881)) (node (lf 1433773) (lf 5436448837) (lf 876643) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 103915996995749) (lf 1761367) (lf 8523849851)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 9298023808194401632412) (lf 68725987057693) (lf 3293461)) (node (node (lf 24741763391493) (lf 139654889193596) (lf 24741763391493) (lf 24741763391493)) (lf 56629748359175) (lf 1062977070778040516) (lf 3293515)) (node (lf 12685025453) (lf 6376005711) (lf 16980484269) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 44535523123217) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 116559507521576) (lf 918828891648401540) (lf 918828891648401540)) (lf 16711688373) (lf 136903762043093) (lf 16980590828)) (node (node (lf 102814874558611) (lf 16644636744) (lf 102814874558611) (lf 102814874558611)) (lf 1441187619047702576) (lf 6376054863) (lf 3408169)) (node (lf 10846892702916925472774) (lf 12101424440460528091144) (lf 9076870068535266164902) (lf 3178845))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 11215841098488869093392) (lf 123709085556881) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 123157382692916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738222026781) (lf 136904298930329) (lf 1148555360443678910)) (node (node (lf 103364831715482) (lf 15772336214) (lf 103364831715482) (lf 103364831715482)) (lf 1613893) (lf 1585320401457348688) (lf 3391797)) (node (lf 10920940888539839889416) (lf 745549) (lf 15638241449) (lf 3506533))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 14430134419) (lf 2040055)) (node (node (lf 3557007385) (lf 12885778496) (lf 3557007385) (lf 3557007385)) (lf 139100906021021) (lf 16846119067) (lf 3514795)) (node (node (lf 864779649611399312) (lf 15772467302) (lf 864779649611399312) (lf 864779649611399312)) (lf 117111747289221) (lf 1876069) (lf 3342661)) (node (lf 1433763) (lf 6241755205) (lf 1925347) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 15435874339) (lf 92918464454791) (lf 92918464454791)) (lf 1466519) (lf 1540282755446358038) (lf 8523833403)) (node (node (lf 5838659603) (lf 15436636262) (lf 5838659603) (lf 5838659603)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 55528088969221) (lf 118211393167559) (lf 1062977070777794724) (lf 3293521)) (node (lf 15906218149) (lf 7449731143) (lf 9298226494919463764140) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 53331750363153) (lf 15906709681)) (node (node (lf 43433863536647) (lf 126455112319016) (lf 43433863536647) (lf 43433863536647)) (lf 4094124059) (lf 123709622509721) (lf 16980476092)) (node (node (lf 102265051635858) (lf 123159530176596) (lf 102265051635858) (lf 102265051635858)) (lf 12953559217) (lf 140202833862875) (lf 3522857)) (node (lf 11342766215) (lf 114912455614661) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 12953460911) (lf 14027399313) (lf 2023635)) (node (node (lf 221203) (lf 15772057652) (lf 221203) (lf 221203)) (lf 35738221977629) (lf 9150562459341049888920) (lf 9408965512754617893054)) (node (node (lf 6375858199) (lf 125359358771296) (lf 6375858199) (lf 6375858199)) (lf 46734143692805) (lf 123710025113761) (lf 3178813)) (node (lf 15637749927) (lf 1679555) (lf 16712016073) (lf 3424615))) (node (node (node (lf 40133852209159) (lf 1335363) (lf 40133852209159) (lf 40133852209159)) (lf 12148170899) (lf 6241820741) (lf 16577781975)) (node (node (lf 5704687641) (lf 139650862661696) (lf 5704687641) (lf 5704687641)) (lf 139101174472861) (lf 53332555816989) (lf 3326221)) (node (node (lf 417827) (lf 2031723) (lf 417827) (lf 417827)) (lf 8412634141899923931268) (lf 13134550210374361710628) (lf 3424585)) (node (lf 1053944579064430754) (lf 15906513101) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 1925283) (lf 84122371432581) (lf 84122371432581)) (lf 12819161239) (lf 122610110881991) (lf 17114816731)) (node (node (lf 10268893319) (lf 2031811) (lf 10268893319) (lf 10268893319)) (lf 8523341871) (lf 69825498701915) (lf 3277083)) (node (lf 125905424130181) (lf 118210990497927) (lf 13208364209916567371814) (lf 3424597)) (node (lf 8707709976289488437388) (lf 100949364644900102929432590) (lf 69826438094895) (lf 9663963152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116557896908816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 16040714439) (lf 16040911023)) (node (node (lf 7379454317793297612932) (lf 17046683683) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 2039989) (lf 8191327264458147414166) (lf 68726792364093)) (node (node (lf 963853893275631750) (lf 116561655005256) (lf 963853893275631750) (lf 963853893275631750)) (lf 140200686117039) (lf 69825498701903) (lf 3522847)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 131407277777095) (lf 3408215))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 15101206735) (lf 130857454665904)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 16845873339) (lf 136904298930389) (lf 1720444884831944766)) (node (node (lf 51131384569883) (lf 16644735060) (lf 51131384569883) (lf 51131384569883)) (lf 581699) (lf 140202699579599) (lf 3309867)) (node (lf 8486285992611741450374) (lf 128107668906181) (lf 16712016103) (lf 3490145))) (node (node (node (lf 10134560903) (lf 125354795368476) (lf 10134560903) (lf 10134560903)) (lf 11879686289) (lf 5704933395) (lf 1859795)) (node (node (lf 945853788618670227) (lf 13087801408) (lf 945853788618670227) (lf 945853788618670227)) (lf 68723570810925) (lf 6241869907) (lf 3252619)) (node (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 117111747322053) (lf 123709957996704) (lf 3440961)) (node (lf 483373) (lf 1794243) (lf 1925227) (lf 3244397))) (node (node (node (lf 40134925950981) (lf 14228414548) (lf 40134925950981) (lf 40134925950981)) (lf 3557187621) (lf 118761551708356) (lf 16712016089)) (node (node (lf 10182981059645553131524) (lf 14362001475) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 7084401006900703232156) (lf 53332555767837) (lf 3178773)) (node (node (lf 1859747) (lf 17047576702) (lf 1859747) (lf 1859747)) (lf 56630151028807) (lf 125909316706469) (lf 3195211)) (node (lf 7315234853) (lf 1062963875027648652) (lf 15906676941) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 16644177936) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 16040714383) (lf 140203773452495)) (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 1384601) (lf 9076798001593970114710) (lf 14020088513050138345532)) (node (node (lf 972865490711134344) (lf 126457259802696) (lf 972865490711134344) (lf 972865490711134344)) (lf 1581121) (lf 6376087639) (lf 3309863)) (node (lf 1368103) (lf 57729796874311) (lf 9076870068535266394310) (lf 3539287))) (node (node (node (lf 11074117765) (lf 10201423896) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 14027432137) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 109963242962996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9224227824150620029082) (lf 136903762026649) (lf 140204578824415)) (node (node (lf 103914386186381) (lf 125358687682646) (lf 103914386186381) (lf 103914386186381)) (lf 1630403) (lf 53332690051153) (lf 3227955)) (node (lf 57727649128457) (lf 8560262142083443769480) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 11208417415) (lf 11274616867) (lf 11208417415) (lf 11208417415)) (lf 7084346957107568115856) (lf 14698586323) (lf 17114800375)) (node (node (lf 3557007379) (lf 123158187999296) (lf 3557007379) (lf 3557007379)) (lf 139101174472891) (lf 14967070931) (lf 3350935)) (node (node (lf 123708011454621) (lf 138553766936676) (lf 123708011454621) (lf 123708011454621)) (lf 117111478853765) (lf 6913040483) (lf 3547567)) (node (lf 1417379) (lf 6241787981) (lf 1007723) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 15033720928) (lf 40134926082057) (lf 40134926082057)) (lf 12685058213) (lf 52232641470535) (lf 8389615707)) (node (node (lf 1677910023) (lf 15301640259) (lf 1677910023) (lf 1677910023)) (lf 9298023808193998979228) (lf 68725718556749) (lf 3375385)) (node (lf 55528357437477) (lf 56630687948871) (lf 1062977070778040484) (lf 3342667)) (node (lf 15906250925) (lf 7449747535) (lf 15906480301) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 53331750412305) (lf 16040960233)) (node (node (lf 918828892453707908) (lf 117659019165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 16711590041) (lf 119311441764505) (lf 139105000063164)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 175926223028284) (lf 8523604055) (lf 3424553)) (node (lf 10847144907794593103878) (lf 12101532526851584983048) (lf 9076870067985174806694) (lf 3277149))) (node (node (node (lf 1006706695) (lf 139648178307096) (lf 1006706695) (lf 1006706695)) (lf 11215908654132681342992) (lf 14027432081) (lf 1666398938913718322)) (node (node (lf 7674638256168252850312) (lf 125356405981236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311931) (lf 136903761928345) (lf 1148555360443547838)) (node (node (lf 103364630364300) (lf 16644751446) (lf 103364630364300) (lf 103364630364300)) (lf 46734412161093) (lf 193520556818512) (lf 3473717)) (node (lf 10920940892388331929608) (lf 745551) (lf 136904835899593) (lf 3539301))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 11289668610479358230546) (lf 14698569875) (lf 17114783975)) (node (node (lf 5704491033) (lf 15772155968) (lf 5704491033) (lf 5704491033)) (lf 139101174472885) (lf 1126021967331868826) (lf 3547567)) (node (node (lf 1008911880453062808) (lf 16644882534) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 125907840311429) (lf 59930162274341) (lf 3342663)) (node (lf 1532079) (lf 7315497029) (lf 2056427) (lf 3359091))) (node (node (node (lf 110510650499207) (lf 15436374118) (lf 110510650499207) (lf 110510650499207)) (lf 1564839) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 5838659591) (lf 1925187) (lf 5838659591) (lf 5838659591)) (lf 4362592303) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 55528894341157) (lf 127007486189767) (lf 1892455) (lf 3342673)) (node (lf 12684992653) (lf 5302181903) (lf 1957999) (lf 3506559)))) (node (node (node (node (lf 73733) (lf 10201096216) (lf 73733) (lf 73733)) (lf 16040583343) (lf 12396576851988690042896) (lf 130857723298000)) (node (node (lf 9961593105863934074886) (lf 11275165736) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228341811) (lf 136903762043081) (lf 2089087)) (node (node (lf 119859250946194) (lf 125358553464916) (lf 119859250946194) (lf 119859250946194)) (lf 12953559201) (lf 123710025162959) (lf 3162411)) (node (lf 15503532199) (lf 119310502125765) (lf 57731273269289) (lf 3375457))) (node (node (node (lf 2617434119) (lf 109961632350236) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 15101206673) (lf 2023603)) (node (node (lf 1812127763) (lf 16644472884) (lf 1812127763) (lf 1812127763)) (lf 68723839311925) (lf 9150593986187843141784) (lf 3162371)) (node (node (lf 1288081172219478030) (lf 126458870415456) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 55530236715013) (lf 123709622460577) (lf 3277117)) (node (lf 11879653541) (lf 1794253) (lf 16712016041) (lf 3457383))) (node (node (node (lf 40134925950983) (lf 1597603) (lf 40134925950983) (lf 40134925950983)) (lf 1532083) (lf 1531274456545771588) (lf 2023655)) (node (node (lf 3557007365) (lf 13422362691) (lf 3557007365) (lf 3557007365)) (lf 103915996946589) (lf 68725718605909) (lf 3211535)) (node (node (lf 811043) (lf 2031851) (lf 811043) (lf 811043)) (lf 8412670170696942895236) (lf 13134568224772871192612) (lf 3457353)) (node (lf 1417261) (lf 14027432077) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 2031651) (lf 110510650499205) (lf 110510650499205)) (lf 1107989973884518550) (lf 122610110881943) (lf 17114816699)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 12953575611) (lf 6510338139) (lf 3326235)) (node (lf 99517413499013) (lf 127007083520135) (lf 13208337187768711561254) (lf 3473749)) (node (lf 1433647) (lf 14027448519) (lf 13503516619794991923246) (lf 92368640737296))))) (node (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 13893165199) (lf 17114718415)) (node (node (lf 9887797121270329483268) (lf 17046986878) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1581225) (lf 9076798002144061571222) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 17114325179) (lf 6510338127) (lf 3227941)) (node (lf 8412526040113757855906) (lf 8486430125394151096454) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 26941189333009) (lf 123709085573265) (lf 129757943038128)) (node (node (lf 10035389073414974177288) (lf 105565196386356) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16845889723) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 6241624093) (lf 138552693194836) (lf 6241624093) (lf 6241624093)) (lf 680003) (lf 1008928926708973774) (lf 3326251)) (node (lf 1384489) (lf 8560262142083443769540) (lf 15638257865) (lf 3514795))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 12953460905) (lf 6107619411) (lf 1859763)) (node (node (lf 1946361875) (lf 109964048269376) (lf 1946361875) (lf 1946361875)) (lf 68723570810909) (lf 6241869851) (lf 3260675)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 125907840344261) (lf 1013431976446263456) (lf 3473729)) (node (lf 876591) (lf 1053962173398220994) (lf 893035) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 14362001443) (lf 22541666230281) (lf 22541666230281)) (lf 4094074917) (lf 14295908548) (lf 136905708339416)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 9298023808194401697964) (lf 68725987057741) (lf 3227925)) (node (node (lf 1351717) (lf 16913465468) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 128108474179749) (lf 3244363)) (node (lf 7315365933) (lf 1695823) (lf 15906676909) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 139647641436176) (lf 1204359) (lf 1204359)) (lf 7449468943) (lf 1712209) (lf 140203773452463)) (node (node (lf 112710479126669) (lf 13087604776) (lf 112710479126669) (lf 112710479126669)) (lf 2039977) (lf 123709622509781) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 13422649416) (lf 1269787) (lf 1269787)) (lf 35738356260913) (lf 8523604059) (lf 3326247)) (node (lf 56628003282983) (lf 44535120453641) (lf 9076870068535266394278) (lf 3359067))) (node (node (node (lf 13221601413) (lf 15771828248) (lf 13221601413) (lf 13221601413)) (lf 35737416605713) (lf 114912724066449) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 116560312827956) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 136904298930377) (lf 140203773386943)) (node (node (lf 103914654638221) (lf 126458199326806) (lf 103914654638221) (lf 103914654638221)) (lf 1728707) (lf 1585320401457348688) (lf 3277107)) (node (lf 10920688686960707141640) (lf 8560262142083443753096) (lf 16712016101) (lf 3424613))) (node (node (node (lf 13355901063) (lf 11275624488) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 14295916691) (lf 16712130791)) (node (node (lf 5704687635) (lf 125357211287616) (lf 5704687635) (lf 5704687635)) (lf 103916399665309) (lf 14967070875) (lf 3416479)) (node (node (lf 123705863905425) (lf 139653278580836) (lf 123705863905425) (lf 123705863905425)) (lf 125907571875973) (lf 15504023779) (lf 3178821)) (node (lf 1532077) (lf 7315529805) (lf 1941739) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 15301640227) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 103366241173668) (lf 52232641372183) (lf 8389615675)) (node (node (lf 5838675991) (lf 15302418532) (lf 5838675991) (lf 5838675991)) (lf 1564735) (lf 68725718556701) (lf 3408153)) (node (lf 29139809902597) (lf 56630687883271) (lf 1044961022799544484) (lf 3440975)) (node (lf 12684992677) (lf 5436465167) (lf 139104127590573) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 53331750395977) (lf 16040960209)) (node (node (lf 3154255887) (lf 123156577386536) (lf 3154255887) (lf 3154255887)) (lf 1116998272785121432) (lf 123709622509769) (lf 16980590780)) (node (node (lf 120409073885339) (lf 139651399532616) (lf 120409073885339) (lf 120409073885339)) (lf 175926223028272) (lf 8523604047) (lf 3457321)) (node (lf 11745435815) (lf 12101532530700077023240) (lf 1908841) (lf 3293533))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 11879702697) (lf 15101206729) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860085) (lf 8265118743802991411352) (lf 1148555359906676926)) (node (node (lf 103364831715468) (lf 138552827412566) (lf 103364831715468) (lf 103364831715468)) (lf 55530505183301) (lf 193520556802128) (lf 3506485)) (node (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 136904835899561) (lf 3359079))) (node (node (node (lf 13745036271623) (lf 12886237248) (lf 13745036271623) (lf 13745036271623)) (lf 1482931) (lf 8043744303020015894674) (lf 17114783959)) (node (node (lf 3556974597) (lf 16644571200) (lf 3556974597) (lf 3556974597)) (lf 106115557073053) (lf 53332555817045) (lf 3383707)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 125908377182341) (lf 13134568226422340206660) (lf 3375433)) (node (lf 1925295) (lf 7315628109) (lf 1941613) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 876579) (lf 110511187370119) (lf 110511187370119)) (lf 1564823) (lf 1540282755446259734) (lf 16980599003)) (node (node (lf 10268893331) (lf 1597547) (lf 10268893331) (lf 10268893331)) (lf 69823350956079) (lf 1826911) (lf 3522841)) (node (lf 88255274414894044026257412) (lf 113812943986823) (lf 61029808136231) (lf 3375445)) (node (lf 15906349229) (lf 7449862223) (lf 69826438291535) (lf 3539327)))) (node (node (node (node (lf 106501) (lf 13087473688) (lf 106501) (lf 106501)) (lf 16040452239) (lf 12396644407632502292496) (lf 130857723297968)) (node (node (lf 96216999387271) (lf 15771959336) (lf 96216999387271) (lf 96216999387271)) (lf 12819341499) (lf 119311441666201) (lf 69826438225983)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 869299194305052832) (lf 140202833862871) (lf 3195179)) (node (lf 11745419399) (lf 110514274869385) (lf 57731139051561) (lf 3408225))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 1728595) (lf 2056419)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 35738221912093) (lf 9150593986187708924056) (lf 3187075)) (node (node (lf 1288081174635429910) (lf 15772418144) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 55531042086981) (lf 123709958062288) (lf 3350935)) (node (lf 15637749925) (lf 1695939) (lf 15638012073) (lf 3506535))) (node (node (node (lf 13745036271621) (lf 13422362659) (lf 13745036271621) (lf 13745036271621)) (lf 1466515) (lf 119311307530437) (lf 2023639)) (node (node (lf 5704687645) (lf 13423370312) (lf 5704687645) (lf 5704687645)) (lf 139100905971885) (lf 68725718605853) (lf 3244303)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 8412670172895966150788) (lf 13134568226422339960868) (lf 3490121)) (node (lf 3288703013) (lf 15906480325) (lf 13429720636300764741676) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 2031779) (lf 110511187370117) (lf 110511187370117)) (lf 1581237) (lf 119311441649815) (lf 16846119099)) (node (node (lf 14429659287) (lf 16913031292) (lf 14429659287) (lf 14429659287)) (lf 140200686117051) (lf 53332690001999) (lf 3522845)) (node (lf 125906229502117) (lf 127008023109831) (lf 13208364209916567142438) (lf 3490133)) (node (lf 3288719399) (lf 14966989007) (lf 13503584176538449985582) (lf 98965710602256))))) (node (node (node (node (node (lf 1204357) (lf 9664552976) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 16040845519) (lf 17114718383)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 1581209) (lf 9076770979996205891734) (lf 1711436586065690684)) (node (node (lf 1677910025) (lf 123158724870216) (lf 1677910025) (lf 1677910025)) (lf 17114325167) (lf 8523620447) (lf 3211559)) (node (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 127008828350631) (lf 3473751))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 35737416622097) (lf 14027448465) (lf 1007715)) (node (node (lf 10035389090457605750792) (lf 12080144436) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12550824091) (lf 136903762026697) (lf 1720444884026638398)) (node (node (lf 10478164998020038606860) (lf 139652204838996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 811075) (lf 1144037465621479630) (lf 3178801)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 15638257833) (lf 3539297))) (node (node (node (lf 13355786375) (lf 16644276252) (lf 13355786375) (lf 13355786375)) (lf 11879653521) (lf 5839151123) (lf 1728691)) (node (node (lf 3556974611) (lf 116561118134336) (lf 3556974611) (lf 3556974611)) (lf 95509714816837451367415836) (lf 6376087635) (lf 3293443)) (node (node (lf 106113677893777) (lf 15772450916) (lf 106113677893777) (lf 106113677893777)) (lf 112713432342661) (lf 123709555343520) (lf 3506497)) (node (lf 10994736881380318609442) (lf 1679437) (lf 909419) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 14362632278) (lf 40133852274697) (lf 40133852274697)) (lf 1387141674136125476) (lf 14497259716) (lf 2056315)) (node (node (lf 1677910035) (lf 15033172035) (lf 1677910035) (lf 1677910035)) (lf 9298023808194401697948) (lf 53332555702301) (lf 3277077)) (node (node (lf 29140078370853) (lf 17047683198) (lf 29140078370853) (lf 29140078370853)) (lf 47833655336967) (lf 130307497435301) (lf 3260747)) (node (lf 11879686309) (lf 5436465223) (lf 16980484301) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 53331750412361) (lf 131407143362735)) (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 2039961) (lf 119311441764553) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 15772221512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1441187619047702576) (lf 69825364418639) (lf 3375401)) (node (lf 56627600613383) (lf 12101532530700077023300) (lf 9076843046387410583718) (lf 3391835))) (node (node (node (lf 13221798021) (lf 16644243480) (lf 13221798021) (lf 13221798021)) (lf 35737416572945) (lf 15101206733) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 117659824472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35738222026805) (lf 123709622395033) (lf 1148555360443678942)) (node (node (lf 87971467575436) (lf 14362173526) (lf 87971467575436) (lf 87971467575436)) (lf 1859779) (lf 193520556818524) (lf 3375413)) (node (lf 10920940892388331929636) (lf 647245) (lf 15638241481) (lf 3457381))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 14698602707) (lf 16712130775)) (node (node (lf 1946361861) (lf 126456722931776) (lf 1946361861) (lf 1946361861)) (lf 139100906021045) (lf 14698569883) (lf 3449251)) (node (node (lf 123708011454617) (lf 15435915366) (lf 123708011454617) (lf 123708011454617)) (lf 125908377247941) (lf 8634112179769926238370) (lf 3293509)) (node (lf 1925293) (lf 5436448781) (lf 1958123) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 15302156388) (lf 84122371432583) (lf 84122371432583)) (lf 1466535) (lf 1540282755446358086) (lf 8523833435)) (node (node (lf 47830433718279) (lf 15435874371) (lf 47830433718279) (lf 47830433718279)) (lf 4362592315) (lf 105180088500219139439820828) (lf 3424537)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 1062975421309026468) (lf 3178833)) (node (lf 11611185293) (lf 6375989319) (lf 139104127393965) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 53331750395921) (lf 15906709713)) (node (node (lf 5301723143) (lf 125355600674856) (lf 5301723143) (lf 5301723143)) (lf 1531963) (lf 136904298930391) (lf 139105000063164)) (node (node (lf 120409073868947) (lf 117661971955796) (lf 120409073868947) (lf 120409073868947)) (lf 175926223011888) (lf 123710025195735) (lf 3506473)) (node (lf 127005338443943) (lf 12101532530700077006856) (lf 57731273498697) (lf 3342685))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 123709085524113) (lf 2023651)) (node (node (lf 188435) (lf 12080472116) (lf 188435) (lf 188435)) (lf 35738221977645) (lf 9150593986187843240088) (lf 1148553160883421374)) (node (node (lf 6375530511) (lf 139652339056726) (lf 6375530511) (lf 6375530511)) (lf 55531042054213) (lf 123710025179345) (lf 3522869)) (node (lf 11879653543) (lf 1695949) (lf 128108474212521) (lf 3408231))) (node (node (node (lf 22541666164743) (lf 548899) (lf 22541666164743) (lf 22541666164743)) (lf 12550840499) (lf 1744981) (lf 2089207)) (node (node (lf 5704458245) (lf 138551351017536) (lf 5704458245) (lf 5704458245)) (lf 139101174472877) (lf 68725987057755) (lf 3178761)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 7822338331541218279556) (lf 13134568226422340206628) (lf 3408201)) (node (lf 1532067) (lf 14027432133) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 1335403) (lf 110512261111943) (lf 110512261111943)) (lf 1368215) (lf 119311441748167) (lf 16980598971)) (node (node (lf 118207768879251) (lf 2031683) (lf 118207768879251) (lf 118207768879251)) (lf 8523358271) (lf 53332690034775) (lf 3244315)) (node (lf 125905692598437) (lf 127008023060679) (lf 13208364209916567371846) (lf 3391829)) (node (lf 15906218125) (lf 7449731087) (lf 69826438291503) (lf 83572547584016)))) (node (node (node (node (lf 303109) (lf 109961363914776) (lf 303109) (lf 303109)) (lf 8781505959783715618958) (lf 123709085573321) (lf 1071986469257216176)) (node (node (lf 113811198713999) (lf 16644374568) (lf 113811198713999) (lf 113811198713999)) (lf 12685107379) (lf 136903762043033) (lf 1720444884832075870)) (node (node (lf 4093878299) (lf 14227955796) (lf 4093878299) (lf 4093878299)) (lf 1597507) (lf 140202833862863) (lf 3244331)) (node (lf 15503581351) (lf 119311039013063) (lf 15638257893) (lf 3440993))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 11879686313) (lf 5839167571) (lf 2056403)) (node (node (lf 12013756563) (lf 139650057355316) (lf 12013756563) (lf 12013756563)) (lf 68723839311917) (lf 1794139) (lf 3195139)) (node (node (lf 1288081174635429902) (lf 16644833376) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 97926090784102505085681668) (lf 1013431976446263456) (lf 3375425)) (node (lf 385069) (lf 1794255) (lf 136904835670185) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 13423108168) (lf 22541666164741) (lf 22541666164741)) (lf 12550824083) (lf 118761551708356) (lf 16712130793)) (node (node (lf 5704687621) (lf 14227767363) (lf 5704687621) (lf 5704687621)) (lf 139100905971869) (lf 53332555767885) (lf 3457297)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 128108474425541) (lf 3539273)) (node (lf 4094042157) (lf 13758931085) (lf 13429788191944845393964) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 122609976533143) (lf 9372081034554964132026)) (node (node (lf 14429642899) (lf 17046683715) (lf 14429642899) (lf 14429642899)) (lf 12953575599) (lf 69825498701911) (lf 3359007)) (node (lf 125905692565637) (lf 127007486173319) (lf 13208364209366475784230) (lf 3539285)) (node (lf 4228259887) (lf 16040730831) (lf 17114718439) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5a4b5c36508dd 0x1f643cf496d855a 0x19a4351496f8dde 0x25ce21f847092e3) (w 0x25d6342862908b5 0xbf617e830303b1 0x1eaa4bbc6290d45 0x1e0423a49798fc6)) (q (w 0x25ee08486eb0daa 0xf7c048497d8a02 0x2606280847492ff 0x260e32a85230901) (w 0x1d544c2c7ed0f01 0x26263f187e0930f 0x14bc342898b8f3a 0x263e2eb84e5131b))) (q (q (w 0x18ee31d86450b19 0x46a4c8c44b08c1 0x264e09781350542 0x11c44cac9850dd5) (w 0x11c24cbc0670212 0x18fc23049998c62 0x1a424cec6911337 0x1954242499f8ce6)) (q (w 0x268e3f687ea9343 0x144c34486a30fbe 0x18e424449a58cd2 0x146c1b884838906) (w 0x260607689808913 0x269e45e899f117d 0x22ec45584a71159 0x231425388c69353)))) (q (q (q (w 0x12cc48149ab91aa 0x12a449149ad8956 0x20824d6c9ad1222 0x26b4417881f094e) (w 0x12cc2588906935f 0x24fc25789109363 0x12b441249b19362 0x26ce4d8882f103e)) (q (w 0x1d024dac6730d29 0x1f743b149b78fc6 0x26ee21a853c9373 0x1fac4dec7ed0f35) (w 0x18ca4e0c533137f 0x1e1a3e9c6d50fa6 0x1ac24e1c7bb0fa2 0x18b42ac49c58bfe))) (q (q (w 0x27263f18776938f 0x26f43c049cb8f3a 0x27363d287a2937b 0x274629989cf8e8e) (w 0x121a4e9c9b70e61 0x1f643bc49d586ee 0x275e314869e8ef3 0x1a4a4ecc34308bd)) (q (w 0x1fb439f49db8ce6 0x277e3f687de93bb 0x278645584b31175 0x151a4f1c34308cd) (w 0x193c49b49e5886a 0x178434c49e78c96 0x1c8c3cc876893d3 0x7624f5c1c7076a))))) (q (q (q (q (w 0x5a4f6c5cf0c0e 0xb4c34a49ef86f2 0x71c365872493e3 0x27ce22484608e4b) (w 0x1a524fac62f0ab1 0x19dc0ec49f785be 0x27ee4e7831493f3 0x79c0ec49fd8a66)) (q (w 0x28063f1873093ff 0x23e643e88f9002d 0x24ca501c5e70d31 0x2412502c49d0966) (w 0x28165028911093e 0x281e3d787d10ef5 0x762504c65b0b21 0x27743f54a0b860a))) (q (q (w 0xc5a507c315141b 0x1e943be4a1193a6 0x27be19589ee8efb 0x1ed2509c5d50d31) (w 0x19bc3514a158fda 0x28662f0861a942f 0x71a50dc67509a5 0xf7430d47238e46)) (q (w 0x114c08984d2943b 0x1fac4bb8470943f 0x1f92510c6d50f02 0x88418b4a238fb2) (w 0x289e2ea861e944b 0x205a514c56b1235 0x2082515c28f0506 0x26dc3f04a2d851e)))) (q (q (q (w 0x1d0a517c313136f 0x15b2518c7130fb2 0x19f43244a338692 0x28de21583ac946b) (w 0x193451cc4a70cc9 0x14042374a3b8b0a 0x28fe3268664947b 0x26e43e44a418b0a)) (q (w 0x1e124dcc5fb076a 0x290e3f887858fb2 0x25da522c2f70629 0x1fac2378a4785ee) (w 0x291439f86d50f02 0x1fae27f86230442 0x1e7c3acc7d90eb1 0x14cc525c3951493))) (q (q (w 0x293e13986b6949b 0x1fae32687eb1066 0x2062528c6730d5d 0x1fda3f5c7eb0512) (w 0x1f5c3604a5380d2 0x295e001871f14ab 0x1c4a52cc2dd03b1 0xb3c52c4a5b8fb2)) (q (w 0xc52a8764859f 0x1f843444a55876a 0x262c3444a598d9a 0x155a52fc53514bb) (w 0x10043f54a618c4e 0x1244411838307f6 0xd7c1958a3b1482 0x1fae2c48585009e)))))) (q (q (q (q (q (w 0x76251dc4ff08dd 0x1562520c2d105c2 0x26fc3514a6382de 0xbdc283853314cb) (w 0x1b2636586c894cf 0x155212cc2590185 0x1ddc3d5845b0c5a 0x96c32446cb8d9a)) (q (w 0x1e263d2878894d3 0x14ba535c16f035d 0x29b63c086d50f36 0x138421f8a6f88de) (w 0xf142f781d894e3 0x1a6434a86750cee 0x57c0cf8a739482 0x175430d4a75905a))) (q (q (w 0x1384334868514ef 0xdcc1cf8a751062 0x19341958665096a 0x11a42c485850a52) (w 0x1b5406e880f0fbe 0xd7c27f846f0f02 0x28ac3f58821087e 0x29ee2ea861c94f3)) (q (w 0xae44188a73101d 0x1a2253ec82d0576 0x262c29a4a7f8cd2 0x20c427086851317) (w 0xf642ea83c50cea 0x20b4311861d081a 0x29d44184a818cce 0x14d427184e1101e)))) (q (q (q (w 0x19dc4184a758656 0x17540f5868703b2 0x1e8c53a840d0c36 0x1d1c36686d10fc2) (w 0x2a0411083170e82 0x1fac410882d0b12 0x67c144881914fa 0xcac0af837d1456)) (q (w 0x11dc13786490cce 0x208c2c2864d0cca 0x29d6419858714f2 0x29e60b7859d0ab1) (w 0x293a53ec2730d61 0x208c540c66508f2 0xe7c3114a83887e 0x1b543c0846e950b))) (q (q (w 0x199c41186890fbe 0x1adc35884f508f2 0x20641af82bb04e6 0x2a0c27082891456) (w 0x16243f5882114ea 0x1fae2c2864d0cca 0x2a0e29789cf0625 0x20c253ec67314f9)) (q (w 0x193453a8a7d0fd6 0x178c2b447eb8b12 0x29f6517868894eb 0xf12543c9d30625) (w 0x188c30e83fb0bd6 0x17ac30d4a898656 0x297652e852e9517 0x11e425a839f1515))))) (q (q (q (q (w 0x19ec1e2866503b2 0x1ac420085d30cf2 0x14a419582730d6e 0x186a545c45702be) (w 0x2602546c62303d6 0x67c5454a8f94da 0x2a2e2c485850c9a 0x129c1c18401149d)) (q (w 0x13c19589170cca 0x1adc23c8664949f 0x293e5408a4e88f3 0x1492540c4910cc9) (w 0x1adc35884010cf2 0x186c54685f09523 0x2a561cf8a8c9527 0x193423482731521))) (q (q (w 0x762548c5890a52 0x2a445274a978cf6 0x16242c2864d1516 0x2a2e4db8686949f) (w 0x2a6615d8a91862e 0xa2414188c9115e 0x188c30d82210baa 0x129c1c183fb0cd2)) (q (w 0x13c1958937122e 0x161432686650b12 0x2a761fd86229537 0x2a7e1958a850706) (w 0x1ac4bec0ed12f9 0x2a8e4d588891543 0x188a552c66506be 0x17545484a25944a)))) (q (q (q (w 0x188c548c61b0442 0x2a9e2c4858507f6 0xe0c1cf8a911509 0xcac4d482bb154e) (w 0x2a462c48585009e 0x2a62553caa1110d 0x8843114a7794ee 0xe0c1fd8aa714ee)) (q (w 0xa0c5528a910712 0x13c1af832b0cd2 0x19343328a9b0512 0x1d7253bc5850b12) (w 0x2a9638b8a918f4a 0x249c2538aa11229 0x19941af8a771146 0x29de54d85850c9a))) (q (q (w 0x13c53b81b7153d 0x161432686650b12 0x188c2068a6694ef 0x5940b78a289537) (w 0x1d04366873104ce 0xaec54c83170baa 0x22c0fa81328e63 0xf1433e84d103b2)) (q (w 0x188c30e880307b2 0x20f43988221045e 0x1bd2398c92101a2 0x19a454d46f58da6) (w 0x1c4c13181ac9453 0x88418b87430d9e 0x22b415d87311452 0x67c13782830c92))))))) (q (q (q (q (q (q (w 0x62c0af864d0656 0x19a42c385890b0a 0x240c0cd889100d6 0x1c4e14488c68d9f) (w 0x2a0423b89270d9e 0x199453b837706fa 0x293c3f585850c9a 0x1cc607281088d9f)) (q (w 0x20da514c33708b5 0x1de43f24a7781a6 0x1b0c36080028ef3 0x1b0e14488c88d83) (w 0x186a54dc2891189 0xa244444aa7881a 0x1fac06c86ce9553 0x2ab614188869557))) (q (q (w 0x22ca557c59d0725 0x29ec2aa4ab18506 0x116c0d9862d0442 0x1b443bb87ab0e2e) (w 0xe4c3ab875d0d9a 0xcdc556806b0b3a 0x1b46270818b1562 0x60c1dd81cd0cfd)) (q (w 0xa0c1ab86491172 0x15ac2b4802f04de 0x57c33486850baa 0xa0c45f475d8d02) (w 0x115c3f0875d0f57 0x141c297475d89c2 0x1e7427087ab14f7 0x12d423b875d0d9a)))) (q (q (q (w 0x1b4429484570cca 0x66c555838906be 0x161c52786cf0fd6 0xcac32685850b12) (w 0x22bc27f8a8e8da3 0x13841af88ab06ee 0x1b3c55586d10506 0x293c55587ab0fd6)) (q (w 0x1b4603281088d9f 0x2aba3aec44f1469 0xcdc4594a4f80d6 0x1c943e74a8f9156) (w 0x2ab61e986849557 0x76238cc6d30e31 0x1b4c39b4aaf832e 0x1cde52b81c68da7))) (q (q (w 0x71a52bca490a69 0x1ac1c9471f8e3e 0x1d963b283b49563 0x2ace16d82cd03b1) (w 0x1f8422d86290d11 0x29a2366c6cd0eee 0x2a3410781d90cee 0x15aa3bbc15f0c46)) (q (w 0x25e43ab47e18bc2 0x1d6e3e8875a956b 0x36453b4ab78de2 0x2ae6043813494ef) (w 0x1fea55dc7430629 0x15aa55ec06b00ce 0x7a434c4abf8bda 0xf140ec85ef1512))))) (q (q (q (q (w 0x174c2f7c6750cee 0x57c195826f0c92 0x161c2c485850c9a 0x1992560c19f06fa) (w 0x16143268ac108ee 0x2b0e31586a29583 0xa562c4df08b5 0x22f235dc6bd0d76)) (q (w 0x2b1e14186bd81b2 0x2b063f586cf1582 0x1bc438ac7d10e29 0x2b2e4ca84729593) (w 0x29c2563cac70fd5 0x39423a4a7189fe 0x2a5e2e98a96959b 0x1bba563c6cf158d))) (q (q (w 0x2b3e3a186ef8fb2 0x28ea568c25b0555 0x6b2536c4ff14da 0x19cc3584ad382ca) (w 0x17342e9869095ab 0x2b5c5398a7695af 0x57c195819f0506 0x2b1c33284b506e6)) (q (w 0x115c56085850c9a 0xe0a560c7eb0a52 0xcac48b8ac7894e 0x17ec1788aaa95af) (w 0x2aae34f86a30416 0x2a7e2348a9f0cc9 0x19342c48585009e 0x26a4068883a95b3)))) (q (q (q (w 0x18fc34a8a411542 0xc5a56dc15f0eee 0x1e0415686d50e7e 0x10f431f8a3b0d2a) (w 0xfec56d88a30eee 0xd7c19583830782 0x13c1398ad508d2 0x27743c043c18442)) (q (w 0x10f415c8a3b062e 0x249c5398777107a 0x129c1cf89a91242 0xcac1e0838906e6) (w 0x2b043f5858706be 0x9cc56a82830cca 0x16242c2815f033e 0x2a8c56c82210c9a))) (q (q (w 0x199456087eb06be 0x2a7a1e0c5850c9a 0x162402783c1036e 0x245a0dbc5850c9a) (w 0x19221e0c377094e 0x12d41be84770bde 0x1614294832b1242 0x57c13785870b12)) (q (w 0x11de068883e84df 0x1ddc31f86951482 0x2b5c49888af07f6 0xf04141826f0922) (w 0x13c0af819f036e 0x2b043f585870b12 0xa242c2864d0cca 0x9be1988390836f)))))) (q (q (q (q (q (w 0x4221e0c3550ad9 0x161e0358317159e 0x24922f7c06b0211 0x1b560db8ac10d9e) (w 0x1dde0b7859d0361 0x1a224eec08b0161 0x1d041894a738c56 0x11d44de8532953f)) (q (w 0x2ade55b81089547 0x1dda560c1390625 0x13fc4514ad780d6 0x9743244ad99126) (w 0x2a844504adb889a 0x1b3c49a8913051a 0x1fac1af837d06e6 0x2a0456341b7836e))) (q (q (w 0x6dc367c32b0cca 0x1614027864d0daa 0x1b564e78534836f 0x1c3a0dbc28f036d) (w 0x2a1c13347eb8fda 0x2b1e1628a5c950f 0x192256ec4490909 0x14d2153c2a9054e)) (q (w 0x1e8e3d284190f46 0xb9256fc50114dd 0x8bc18b4ae18542 0x2b964bb845a95c7) (w 0xbaa573c1051455 0x1992173c2e7039a 0x2a541c142eb8956 0x1adc54b84010cca)))) (q (q (q (w 0x67c13984790d62 0x13c195864d02be 0x249a23cc5890b0a 0x19942518a9581b2) (w 0x20cc4a18283117e 0x1614326828f08f2 0xf742b54479836e 0xcc423345858ada)) (q (w 0x1a343bc845a95d3 0x1c640d74aeb866e 0x2bbe224846295db 0x1ea2578c2c1062d) (w 0xbdc3514af38fda 0x18bc2ab4af58a26 0x188c1ec861c95ef 0x2bee03581b295f3))) (q (q (w 0x2bf62bb86270d51 0x2bfe1b2851308e9 0x2c06239862d0aed 0xc22581c7d90fe1) (w 0x163a582c1c9039a 0x2c1e32685a10a9a 0x40e00380050205 0x1eb2584c60d03b1)) (q (w 0x1202511c6871446 0x121a585c44f0a2e 0x2c3632e80ff08a2 0x2002587c0ff11f1) (w 0x762588c06b00ca 0x1ed2589c2c905aa 0xe4a4efc57713be 0x17dc4f54b15956a))))) (q (q (q (q (w 0x18b42bd4b178bea 0x2c6e4c383929633 0x1eb258ec54d0b19 0x16e448747ad8fb2) (w 0x281e5038554963f 0x1eea581cb030f71 0x108c2a247bb8fa2 0x108c28d85449643)) (q (w 0x2c9621785469647 0x1ed2593c5170a81 0x16e448147b58fd6 0x1ebe3e887ae8fd7) (w 0x156256ec48d15b9 0x17cc2c54b298662 0x2cb62f086929657 0x1e024afc69312bd))) (q (q (w 0x8444ff478195e6 0x2bce023858e93ff 0x164c597c63d0d61 0x17fc3574b318ca6) (w 0x1b2636480029667 0x163a59ac6530b19 0x2cde2a6859f0cb2 0x26922bec3650af9)) (q (w 0xc1c50549a585ee 0x2ce60e982e89417 0x268259dc54b0af1 0x17842b749a18a3a) (w 0x2cfe1518648967b 0x2d23a4c74b0e91 0x152c2bd4b418876 0x290c2384b4386ca)))) (q (q (q (w 0x2d16334851315ea 0xeaa5a3ca970d61 0x1ee25a4c4350b4a 0xd142b447b98fb2) (w 0xb2c0ec47d98bc6 0xd7c59542cb85ae 0x2d2e2a6858a9657 0x2d22381c74b0e05)) (q (w 0x19a457a4b4986f6 0x1acc3038a96969b 0xbdc5074b4f8d6e 0x18f42b74b51969a) (w 0x1ada5aac69116a7 0x61a35ac6b50c6a 0x25fa35bc02b03de 0x57435b497f805a))) (q (q (w 0x19fe2e9867e8d6f 0xe1a308c5cf0c21 0xcac1c243878656 0x153e197854e870b) (w 0x11521c1c32b0705 0xca41ae4455865a 0xd5e194835686bb 0xd6a1acc32906b1)) (q (w 0x1254244435b8652 0x68e0af81a28913 0x61a2f8c5cd0be1 0x5740c1418782ba) (w 0x6260ae81888307 0x2a020c2c15d0309 0x5744ff4a818c9e 0x177e2e285de93ff)))))))) (q (q (q (q (q (q (q (w 0x6422eec5c50bb9 0x55c0c9419182ae 0x94e0ac82528327 0xdba1a0c3210681) (w 0x171c2fe436f8646 0xcfe190833e8bfb 0x5d22fdc5c70bf5 0x165c5a1417582aa)) (q (w 0x2bfe0768afe9687 0x2b1a544c1cf1511 0x171c58b4ac789d2 0x1b1e3638002962f) (w 0xa35fc6bf0005 0x1c6c0e340038d8a 0x1c6e38e81c68d8b 0x94a0e3c721038d))) (q (q (w 0x1cb4129471d8e56 0x1c863b083b484a7 0xed2395c7630769 0x1da41da472d8ece) (w 0xed63b583b48ec3 0x13221fcc76d07f1 0x1e3c26447638f1a 0x18ce3ea86328993)) (q (w 0x1d8a37fc7ed0dfd 0x1f8c26447638fda 0x18ce3f186328993 0x1bca36fc7d10dbd) (w 0x1d2c37e46f38f4a 0x1b863a586e08dfb 0x1c82362c7db0d89 0x1f7435f47218fb6)))) (q (q (q (w 0x1c6e3ee871a8d7f 0x1b92395c7dd0e55 0x1f5c38246e58fae 0x1c263eb87088e0b) (w 0xa38ec7d70e39 0x1f340e340038f9a 0x1cb63e6872c838f 0x1d3a374c7990dd1)) (q (w 0x1e643b8474b8f32 0x1d9e3cc87948e9f 0x1d82363c7990d8d 0x1cf437d47618f32) (w 0x1c3639e870c8df7 0x5a36cc73d0db1 0xcb400b43bd877a 0xca61948016865b))) (q (q (w 0x5a39ec8f5002d 0xcac00b431f863e 0xcbe19780168657 0x5a1dcc3b9002d) (w 0x223400b43c38786 0x1dae47680168ed3 0x5a3b6c8dd002d 0x230c00b477191c2)) (q (w 0x1e3e47e80168f1b 0x5a3cac901002d 0x23c400b479991ca 0x1f3640e80168f4b) (w 0x5a3e8c8e9002d 0x541e240179152 0x1f5642d83c4802b 0xf12005c00b0789))))) (q (q (q (q (w 0x21e43ea40118022 0x153e0b1854e878b 0xc7a39ec8770e79 0x58c197431f90b2) (w 0x1da64268768865f 0x1db23b5c86f0ed5 0x218c3b8476d90be 0x1e3642a878c8ee3)) (q (w 0x1e523c7c8810f1d 0x219c3cc4795910a 0x1e9643987a48f33 0x1f423e6c8130f99) (w 0x214400b47d190d6 0x1f560b7855c802f 0x1f5e0b789f504cd 0xcb23edc0751691))) (q (q (w 0x1184233844d0696 0x28044bc87d68fbb 0x4400a88f88faf 0x23e23f1c95b0016) (w 0x163a07ac0f901ea 0x10bc30d40f98cb6 0xf4c4f547ed8bc6 0x155c2ac85c503c2)) (q (w 0x22ac1b288b4903b 0x111c1b386c090b3 0x245242dc47108ea 0x20da43bc94d066e) (w 0x14f243cc2bb0582 0x22a628f888d8846 0x17fc461c19b0b19 0x2386508826691bb)))) (q (q (q (w 0xc5a472c33108c9 0x110452a48e9855a 0x295c1cb44438886 0x1a540f589f891db) (w 0x63c39b41eb8d32 0x19cc35948f1831a 0x23f627c8a1691eb 0x14ba480c63f090d)) (q (w 0x13d435749f589f6 0x5540d749f98be6 0x13541da41af82ae 0x285e4df852e9423) (w 0x295e26a84f911fa 0x35c06480eb0d91 0x116a5a4c6f50212 0x13e42974b5789aa))) (q (q (w 0x27d25adc4d516b3 0x14843f14b5d89aa 0x2d860b2826c96bf 0x19dc34a4b6384aa) (w 0xb1c0e3873a96cb 0x296c5b081b4838f 0x1b9e00186e68e77 0x24a5acc4d916b1)) (q (w 0xbc1ac4b6787be 0x260e1b8898296d3 0x1e325b5c0c50d8d 0x2db60058011002a) (w 0x2dbe0358337072d 0x258c00580110f29 0x21c03d80b496e3 0x15c075810896e7)))))) (q (q (q (q (q (w 0x56c2ab886c96eb 0x268c3754b7782aa 0x1fd4381813c96f3 0x2df6270853496f7) (w 0x1a125bfc54b0325 0x123c2304b818b96 0x19b633686889707 0x2c3a5c2c4491705)) (q (w 0x80c3504b0f8202 0x3ac52a4b8783fe 0x2e2e12a826c9713 0x15c084803b0361) (w 0x177a5c6c7190dea 0x2e3e2e287210f82 0x1c9a5c8c5fb0d3d 0x1dba119c2330d8a))) (q (q (w 0x2e5620d8b938e42 0x2e5e32c83770901 0x8419f86c90ea1 0x123c242433f8642) (w 0x17242ab4b998892 0xa6c38e871e9737 0x2e062e28b808e3b 0x1a325cec54b0c65)) (q (w 0xcf43654b9f83be 0xacc33646cb8bae 0x1b9e37380e29743 0x2dfe0d88b7f0ab1) (w 0x2cea5d1c03d0af5 0x15da59dc20303fa 0x1b225d2c3ef07ea 0x6a40b88109016e)))) (q (q (q (w 0x2e8e01d8ba28353 0x15525d3c5ff0c45 0x1ac0d84ba98a96 0x2eb620787649757) (w 0x2dd408480e70d7d 0x6a65ba81a8975f 0xec61d983b10835 0x1e4c06480c509e5)) (q (w 0x2ec63b2872d0d82 0x2ece13686410d29 0x172e2e585c70d3d 0x2ed617886710d45) (w 0x1ad25dbc3d50aa9 0x43c09e4bb98bfe 0x2ef621c861e9777 0x4fa5dfc44908c9))) (q (q (w 0x1c7c17783130532 0xc4a5e0cb750d82 0x17543484bc3855a 0x2f1e1f5869e978b) (w 0x2e6a5e4c5030a66 0x77c3434b9b8b8a 0xbc418941df8bb2 0x2f3620783949797)) (q (w 0xca25e7c0b70dcd 0xbbc38d4bd1805e 0x1a0c0c983130e0e 0x6c42ac855d0a96) (w 0x2e6e5cd805f0042 0x2f4e15982ef0625 0x77e2ec8a6103bd 0x2e325eac19f04f5))))) (q (q (q (q (w 0x7c0d84b6196c2 0x7860f08b9e971b 0x2e7e0b8805f0369 0x2f3a5ebc2f30629) (w 0x6bc0d981090076 0x19542ff859097b3 0x2f763138bc897b7 0x46a5b1cb630369)) (q (w 0x1adc0c38133000e 0x2f8617686a297bf 0x2f625e8c15d17a1 0x4e42974be3973e) (w 0x2d8e38c8b6297cb 0x17ea5b6c8d316d9 0x1c240c94be78f96 0x106c36c877297d3))) (q (q (w 0x2942042c3cf010a 0x17a44ed43cf8c0a 0x62c13d46d985ba 0x541954beb81ca) (w 0xf241e6897497db 0x2dd40648a5497df 0x177252ac0d716ba 0x17ea5f8c7610f8a)) (q (w 0x32439b4bf38f9e 0x1bd45e980d716ea 0x2fd611482230e92 0x2e845f783e913d5) (w 0x1fa429a852f16ba 0x88c5fa877f0f4e 0x1cda5fac4e10452 0x2dd406482f3057e)))) (q (q (q (w 0xc5418b8bd301ae 0x1e9c3a486f50e6f 0x4225fbc4e10a5e 0x181c167496f92de) (w 0x2f2e1598bca97f3 0x2fee11182290e45 0x2ff6301819f0b19 0x5400580110f31)) (q (w 0x5945cd4bff9262 0x2e2c11182290dce 0x1d241308b6316c2 0x2dc3ab89790e32) (w 0x2e6e3af86f50212 0x4245cd82ad1581 0xe5c3af87490dea 0x13a427082550a56))) (q (q (w 0x2840574ac180d6 0x202c08d800d0106 0x7340f383b70776 0xd6420684190392) (w 0xbc1cb8133030e 0x4145c58b9b0d6e 0x252447b887b034a 0x2efc198825511aa)) (q (w 0x1184247891100d6 0x24cc27488470892 0xe5a5c5c4e11246 0x6c2524c5331492) (w 0x296c08481a917d6 0x27ac5e987430dde 0x7ec32e887b0452 0x23dc4ac83b5060e))))))) (q (q (q (q (q (q (w 0x1bbc52d8be28353 0x29225cdc3170e86 0x259c56081a9081e 0x95446a88f710f6) (w 0x2efc19884d709ca 0x1184247891100d6 0x138449189330892 0x2b063a48bca8353)) (q (w 0x140c1cb89eb0ebe 0x14ae26b84e50a56 0x2f8e39f89a30d45 0x103c4f582f11796) (w 0x6a4334852b1492 0x2acc0fd8b9b0452 0x24440358b8b055a 0x2efc2308331091e))) (q (q (w 0x135c49188470892 0x98427084e909ca 0x256c4ac887b10fa 0x2354499894911ee) (w 0x2e145fa89228353 0x14ae47b895910f6 0x42401080b701c5 0x24440358b6f11da)) (q (w 0x1bd4130811d0a56 0x1ba43cf87590f4e 0x1e744c48ba117f6 0x2e2e43d89590a6a) (w 0x175c335850513d5 0x211c160868d0d12 0x1e744c48ba11716 0x23dc4ac887b0a6a)))) (q (q (q (w 0x2f4a5c5c2290446 0x27ac5f5cba1136e 0x244420a84fb1803 0x23dc4ac887b0a56) (w 0xfa411482231266 0x2524601c9331716 0x141417989ea980b 0x2e1449186cb09f6)) (q (w 0x24cc47b895910f6 0x1e744c48ba1062a 0x1e9c3a48317057e 0x1ac5b78bd8980f) (w 0x2e7c1608c071222 0x1bd438c8759062e 0x14d43d3879f0e92 0x3002604c8f704c2))) (q (q (w 0xc5c18a82bf05e6 0x295652a86ef0e86 0x17fc24586430b15 0x2952600c5a506ee) (w 0x23dc4ac887b09f6 0x248c6038c0907d2 0x301e4998911170a 0x1b2c3a086ed0e6d)) (q (w 0x21ec5c28923180e 0x244449988f712b2 0x27ac3a18bd68e6f 0x2e6c15982bf0e76) (w 0x23dc4ac887b04c2 0x29545a487a69737 0x47427d83b51736 0x95447b895910f6))))) (q (q (q (q (w 0x1d0a52acc0907d2 0x211c16083170e76 0x1cdc035841514aa 0x9544a48c051812) (w 0x24cc5c58c0894ab 0x19ac05b8b889693 0x296c3448109173e 0x1d043a189890dde)) (q (w 0x1cdc18b806b082a 0xab45a483e91806 0x23dc4ac887b14aa 0x1ac39847379292) (w 0x16942c0891104f6 0x14843f184330c3e 0x19242a785ff0d72 0x27ac49183e50892))) (q (q (w 0xbb42ea85d717ea 0xc4c34686670cd6 0x197447b895b14ba 0x1bd43a4896704aa) (w 0x8bc40582210f4e 0x1e744c48ba10446 0x21ec4ac89490a5e 0x845bf45818452)) (q (w 0x2fd45ba80e302e2 0x24440358109016e 0x1c1c2c082c10a56 0x8a45fd871b0dd2) (w 0x256443d82610446 0x1c6437a893311ee 0x26245d089790f4e 0x252439b852f0f3a)))) (q (q (q (w 0x2e145fb89228043 0x23dc4ac887b01c7 0x2fdc5ec45819266 0xb042c0891100d6) (w 0x1c640108317173e 0x14bc3d387490dea 0x256443d82610e6e 0x6ca010c94911ee)) (q (w 0x25c22c0c3151462 0x1d244d18a45061a 0x14bc52e87a70f36 0x6a401086690a0e) (w 0x18f435c402191aa 0x30042c582790353 0xddc32c85ff17b6 0xc36283896684f3))) (q (q (w 0x38a13cc4f504f2 0x23dc4ac887b0a56 0x254c2ca88d504f2 0x25242ce89110b32) (w 0x1212010c9330042 0x121a071c65d161e 0x9e632e83790202 0x19cc36c8a0b0d65)) (q (w 0x1ba63a483128a57 0x1cde3a488e916c5 0x14d2474c4490915 0xaf43914a4b9496) (w 0xc5418b82f105ea 0x13d4295830c94ab 0x844b2895b10fa 0x26d2186c9330cba)))))) (q (q (q (q (q (w 0x1b645058ad517f2 0x19744b2895b10fa 0x2d265f183128a57 0x19c42798b638562) (w 0x1c844f5879105e2 0x9ec0c581b096ff 0x61c3af8b050e32 0xcc40b2802f0726)) (q (w 0x211c16f8bbf04da 0xf2c2078b7f09b2 0x694245835f149a 0x259447b895910f6) (w 0x95432e89490b3a 0x8a4111852b12ce 0x2e26224845711aa 0xc4c0918299038d))) (q (q (w 0xbdc37f8743027a 0x39408486eb0dde 0x2efa091c95910f6 0x2da214cca490662) (w 0x2efc293826d076e 0x12fc26c884705be 0xa641e5840f16fe 0x21ec29484571712)) (q (w 0x16744b288f712b2 0x8a409182551292 0x1ac29589670446 0x48e13088d51222) (w 0x2d865b080d71761 0x19c45b087f50d45 0xb7c20789eb05e2 0x135419b88471492)))) (q (q (q (w 0x48c49184df09c6 0x256443d82230452 0x25242ce896511ee 0x259c12a891100d6) (w 0x2ec2091c8d50a56 0x4245cf81b30076 0x29543a186ef14b6 0x1c843b0879109e6)) (q (w 0x2aea52ac06b0b3a 0xb7c39d8b6185ee 0x115c52a84d9108e 0x259447b895910f6) (w 0x295603589490b3a 0xb1c0b581e50ab9 0x1d0c18a831705e2 0x1c8416f87390e76))) (q (q (w 0x138c26a8337108e 0xf2c2078a551246 0x1cdc3d387b30a66 0x23dc4ac82610246) (w 0x1ac4a4859d12ca 0x14ac4b382551222 0xfcc04d412391aa 0xf435f8bc10db6)) (q (w 0x16744768a4b0676 0x42405b87030e92 0x1ac29787a70dea 0xb1e5da89ea83cb) (w 0x25dc099810d0ec5 0xb7c13682f70d6e 0x1d8a1f9c66f1346 0xbdc4bb8313023e))))) (q (q (q (q (w 0x47e33789a30e92 0x211a39cc44108b5 0x1054163811f07e6 0x88c11481e5081e) (w 0x1e6c39b89a3045e 0x259c091852f0f4e 0x69412a830d0a56 0x24cc47b895910f6)) (q (w 0x1674010896511aa 0x47e488806b1292 0x2ec4136803b15a5 0x1bbc52d810901ae) (w 0x71c33886a48247 0x3245e0831307ee 0x1c0c37a874905ee 0x88c3cd89a30f4e))) (q (q (w 0x256443d82610452 0x1d2452281e591ee 0x17c5c289230f4e 0x1d243818bc0861b) (w 0x1c7c33886a50fea 0x15c02f80c90d82 0xfce17b82290446 0x1bac1fbc9a30d4d)) (q (w 0x256443d82f707e6 0x283435343f391ee 0xfb41f986a5862a 0xbdc186853307d6) (w 0xfce5c2892309c6 0xc541118229058d 0x1e9c3cd87491346 0xbdc1f98b950a66)))) (q (q (q (w 0x256443d84d509be 0x2e14491838911ee 0x26c5e043f380ca 0x1b744ac82230452) (w 0x291443d88f70d82 0x1c0c06480d3061a 0x14bc3d387490dea 0x17c02b806507e6)) (q (w 0x8429589670a0e 0x47c5c2892311aa 0x35c0f2430d9266 0x35c0648bc083cb) (w 0x1fd43a486f50e06 0xfac1f682f70d4e 0x88c11481e50a66 0x79647b895910f6))) (q (q (w 0x71c0c5816b0359 0xbc417a80e504f6 0xc5418b810905da 0x71e3a486f50e32) (w 0x1a921f9c6770d2d 0x14cc1f586dd85ee 0x138c0f281c70f4e 0x19744ac887b04c2)) (q (w 0x1cde5c2892304aa 0x1e9c06981e5038d 0x21ec13087370a5e 0x248c12a865d12b2) (w 0x270416341e5970a 0x8bc1118229172a 0x1cdc0918b608e6f 0x137c271884705be))))))))) (q (q (q (q (q (q (q (q (w 0x23dc4ac887b09aa 0x26a091c25512ca 0x2dd45d78bc10db6 0x71c11782230452) (w 0x1c0c06b80c901a6 0x14bc3d387490dea 0x248c18681e50246 0x197412a8507170a)) (q (w 0x23dc4ac887b04c2 0x8429589671292 0x47c1c488d51266 0x47e17e8b4e8043) (w 0xe5a010c27d0041 0x2d1a091c6f10eb6 0x71e120823905fa 0xe4a0f2c37d0b25))) (q (q (w 0x11245cb430d8676 0x17cc34f452b891e 0x162c10c81d88e6f 0x17a431e86770b1e) (w 0x1f8a10cc6990d2a 0x2c239dc4210856 0x28bc53f4763810e 0x285e50b897091db)) (q (w 0x1642010c2830041 0x35c3604a2f8c06 0x297252acb750192 0x2d1e2838ad38cd2) (w 0xd625b0c01117a1 0x18f42c64b698016 0x2dd62d185ff0d5e 0x6dc357863d0b15)))) (q (q (q (w 0x2dd62d18b750bfe 0x29f627482c114f9 0x1d82545ca8b0625 0x1d925bfc50309f2) (w 0x2d5a5c4c50309f2 0x28c41874b578882 0x2e5e16f8bb29717 0x2dc64b1801516e1)) (q (w 0x11825cdc3f70f35 0x14ba5cfc4490922 0x2b240844baf939e 0x14ba5dac1b31593) (w 0x105c29a4bc189c2 0x2f6e274852e97b3 0x2fd6120823903b1 0x173c2e986af12c5))) (q (q (w 0xdc41bc8bec97ef 0x26de4db831697db 0x153a55dc6ef1575 0xa41d2454f8ba2) (w 0x26fc34f4bf98756 0x19a434f49bf8a5e 0x300e04681349803 0x267a602c6070d61)) (q (w 0x141c36e4c078bce 0x302632586648dbb 0x103c1c783ef0a65 0x302e1138bd687df) (w 0x155259dcb3b0629 0xd62606c3350bae 0x14142994c0f87ba 0x2e942994c11881e))))) (q (q (q (q (w 0x304e2fe8576974b 0x30561f583e70aed 0x1f242fe4ba5974a 0x30661168316982f) (w 0x162a60dc5210901 0x237260ec5ff0b4a 0x11e42c648dd8b4e 0x11e6325869b0b16)) (q (w 0xe1260fc2bb0d0d 0xe0a2c1c5830806 0x11fe026840108fe 0x24a610c4190a65) (w 0x9605880b3004a 0x1512611c4170a61 0x10041c34c25883e 0x30a632b8ad4984f))) (q (q (w 0x19d4615c5e10d21 0x194c2ff81c6985b 0x30be0238384838f 0x1892579c04515e5) (w 0xd945264c318bc6 0x14bc4de84709867 0x141c3348ac6986b 0x19a452c87ee958f)) (q (w 0x30e62f48698986f 0xcb261dc62914b9 0x10041c24c3d80ea 0x193c2288487090a) (w 0x29743148c34987f 0x262e4c5868c9883 0x25aa621c44b08c9 0x5f42b54b199632)))) (q (q (q (w 0x10340594c458bca 0x162c0db858c988f 0x312e28085329893 0x11c2626c54d0ad5) (w 0x15342b44c4f930a 0x6845834c518b42 0x1e6c3148c4e98a7 0x1882627c53314ce)) (q (w 0x315e2ea8c55881a 0x3122532ca650a5d 0x316632685a10a9a 0x216c07480ef0d91) (w 0x15da62dc765076a 0x15ea62ec4751386 0x192c47a4c5f9386 0x318e1a4845e98c3))) (q (q (w 0x2c02632c48d13e5 0x1892580c985142a 0x111461a4c67886a 0x31ae26b84f718d3) (w 0xafc0f0c1e1062d 0x31be2a6864898db 0x1ad2638c5b90b05 0x125429e4c738c0e)) (q (w 0xd2c2334c75886a 0x31e621d854298ef 0x2cca63dc3730b15 0x147c35a4b338ca6) (w 0x7c40c14c7d8c0a 0x320616c869898ff 0x1a524eac65913a9 0x159c2324c8385b2)))))) (q (q (q (q (q (w 0xddc21a8bf88acf 0xc9c1908a62990b 0x2bb657687b2990f 0x32262428401090d) (w 0xc5a645c5b91811 0x1c440da4c8d8e92 0x32462518460991f 0x28da649c22f0629)) (q (w 0x168c3324347868e 0x168451f4c958c9a 0x32662d68664992f 0x326e240804d0909) (w 0x199264ec64f0cc9 0x15b264fc64f092e 0x12c2434ca186ae 0x2dd63268b748097))) (q (q (w 0x316223cc5ff08f1 0x13d429e4ca38bfe 0x11242498460994b 0x32a631f8694994f) (w 0x32ae31a863f1935 0x14f2656c34908cd 0x11342304caf8a3a 0x286e28b8a1a9963)) (q (w 0x32ce28c867909a5 0x326a65ac63f0d21 0x1d643a14cb7889e 0x32ee15d82669973) (w 0x1a9a65ec45113a9 0x23405a4cbf9382 0x27a2661c4331983 0x5942b84cc585be)))) (q (q (q (w 0x17060d285c0998f 0x32b2664c5010a5d 0x113c2424ccb8952 0x15b463f8568999b) (w 0x150a667c64318ff 0x23da668c4f5081a 0x144c2374cd3851e 0x335e32e827a99ab)) (q (w 0x28f266cc6731855 0x155251ec3250646 0xeec2934bc5978a 0x33764d18af499b7) (w 0x337e17682210621 0x1aba66ec66919b9 0x147c1e74ce18a3a 0x114c08980c2879f))) (q (q (w 0x339615d831299c7 0x4400580150ee1 0x8d430e4ce79242 0x33a634c8a410c06) (w 0xe4a675c6530b15 0x33b65a18365034e 0x33be1ea84c10769 0x1642678c65b14d1)) (q (w 0x19922c8c5ff0ca6 0xbc0c14cf38946 0x33de2b481ed19eb 0x27a4348863d0ad6) (w 0xb7c41c4cf98bc2 0x15ec103819099f7 0x19a44df41918aee 0x29041f94cfd89c2))))) (q (q (q (q (w 0x37c36443f383b2 0x13843664cff819a 0x4400a87cc9a03 0x286a681c82d0016) (w 0x282c6144a1b889e 0x7d414e81d89853 0x306a682c6950d22 0xb9260dc655089e)) (q (w 0x32ea172c1c903a6 0x297265dc15502b2 0x25f2683c4e90582 0x2eaa684c06b06ca) (w 0x21ea5d5c15502ae 0xbdc1894d0b8506 0x2c760cf8b1c9a1b 0x11c2687c5d50aad))) (q (q (w 0x156443649d793ae 0x12841d683310692 0x56c0aa843f10c2 0x8842f98bbc9a23) (w 0x344e2f389da977b 0x28ca55fc17d157d 0x194c56a4d158c86 0x13fc34f4d178bfe)) (q (w 0x106429a4d198cd2 0x28be0cb8a2e9a37 0xe0a68ec0e50915 0x213a68fc58d0806) (w 0x1192690cd0b1976 0xa2443d4d238692 0x280469088531a4b 0x21b465188709a43)))) (q (q (q (w 0x21a442e859d0b36 0x16546048cf3094e 0x349e2538c8a9947 0x328e6518bab10ba) (w 0x34445de8d1910d1 0x14c3fc84390b72 0x2eac0d8822f10ba 0x1c440aa8157035e)) (q (w 0x21ec39987af0fde 0x1cbc0ad81590fa6 0x1fa433486870baa 0x213c15d8cbb0da6) (w 0x165451c41af9a16 0x143c5e383908ff3 0x3144390833106c2 0x21b42ee88710f82))) (q (q (w 0x2174035859d0b36 0x21d442b81c10ff2 0x130c1ea81af0baa 0x19a453f87d30d0e) (w 0x56c0ac8ca31106 0xaec3f787570e22 0x32ec36987e90e5e 0x342c4278d2110f6)) (q (w 0xa34328884b10c2 0x6be692885310f6 0x20440e0c28f10f5 0x12b433241af835e) (w 0x342c06c884e8723 0x7060e084c39022 0x12bc4f241af835e 0x2ddc1568a128fa7))))))) (q (q (q (q (q (q (w 0x130e14784c28ff3 0x422429c65119e5 0x33e4436485781da 0x342c42781570eee) (w 0x129c42e884b00d6 0x16743fc826690d3 0x28044bc8cf910da 0xa3442588690e22)) (q (w 0x199440884a710ba 0x5540ac865105d6 0x7044308d0b109e 0x11923fcc1af10fe) (w 0x21d634b88698c7e 0x2d0a441c5ad0ff1 0x21744388bab0f6a 0x220c43685b90b46))) (q (q (w 0x20443fc859502ae 0xcc443a4811851e 0x2ddc2ac82ad0baa 0x1edc369897904ce) (w 0x21b44388b430f7e 0x16fc2da85ab10ba 0x56c0aa815902ae 0x7044308d0b109e)) (q (w 0x1fe42ca81af10fe 0x554408884a82ab 0x55e1fe854682ab 0x21ea0acc3cb09e5) (w 0x12842a3415582aa 0x18a451d415b886a 0x2c720d7cbc907ce 0x168c23c41c18cb6)))) (q (q (q (w 0x130c5cf886088f3 0x32f20aac15510ca 0xffc30844c381ee 0xd5a1ffc61d0c4a) (w 0x10bc31245ab805e 0x12744ea45b58bce 0x53421d85448b7f 0x204616c8a028ff3)) (q (w 0x206a0aac15510f5 0x212e06c881b99a6 0x1f6a261c49d0985 0x193462447db895e) (w 0x217632988dc909f 0x33ba430c64d18dd 0x169c51748658b8a 0x1f7625087dc90db))) (q (q (w 0x2dba438c00d187d 0x7740ef48758b3a 0x21ee27f8c4e83bf 0x1b2a43fc5a719d1) (w 0x16b467c46cb89d6 0x23762758bee9107 0x110c67f8a1108b5 0xe4c20a840f00b6)) (q (w 0x27960aa80df071e 0x284626a84df0769 0x2daa517c54b14c5 0x159a531c155019e) (w 0x1a5434c8bb30c7e 0x545b0456785be 0x6ec1d086230c12 0xf740c38359037a))))) (q (q (q (q (w 0x118423281d9005e 0x19dc33a815d03e2 0x2ecc34c85d30c7e 0x207a0ddc2df13ee) (w 0x6c20decb1114a6 0x18921d0c18f00ae 0x27da529c5e90486 0x18f42b54b1d8cea)) (q (w 0xa3c40c4b61965a 0x2dbe676855896d7 0x1dec50a875b0f5e 0x152c21f8a290eea) (w 0x2eae1ee869896ef 0x28425dec4370a8d 0x2f1e0aa8a2919fe 0xd9422380e908e5))) (q (q (w 0x155c1108c5697df 0x1d6c3d781b5072a 0x26544b94c3f8e2a 0x31261b28576932b) (w 0x195c3244c4f8a96 0xb7434c4c578ce6 0x128429e4ca38bd2 0x2dc19f4cbb886a)) (q (w 0x11c265ec1550212 0x52c2a34cd381d2 0x11ca674c4350942 0xe6c2304ced86ca) (w 0x1954227848a8737 0x13ac556845a99df 0x24da556c9891392 0x11d267cc5070a02)))) (q (q (q (w 0x173c5844d0b937a 0x1502584c6530b26 0x10bc2a1415782ae 0x3486246845e9a23) (w 0x2c2a692c2bf0d11 0x1a7a694c65906ee 0x275a695c66f0a12 0x11c2696c0ed0a26)) (q (w 0x2a697c0ed0a16 0x1192698c431084a 0xf2c2974d338c86 0x5545554d358a66) (w 0x2c5e0aa8b169557 0x2072478c15511e1 0x55435d481d82aa 0xe0aa80028d77))) (q (q (w 0x110a35fc1550d7d 0x554364444382aa 0x1b060aa86c08d93 0x1c8a363c1550d8d) (w 0x554392472382aa 0x1c7e0aa871e8e4b 0x1c6a362c1550d89 0x55442d471b82aa)) (q (w 0xb1e0aa82c690b7 0x1c724f5c15513d5 0x5545fd471d82aa 0x8ce0aa823297f7) (w 0x2ec252ac15514a9 0x5543734bb182aa 0x2f3e0aa8bce8dcf 0x316a19fc155067d)))))) (q (q (q (q (q (w 0x55467f4c5b82aa 0x884206862482ab 0x34de20789ea99ff 0x34e641784931265) (w 0x34e424884ab1045 0x245c24f88209a73 0x34f669a83b49a77 0x564396c72d0f25)) (q (w 0x4fc01c86c88f27 0x36c09080cb027a 0x4f401c813e9a7f 0x3340aa810f0073) (w 0x1bec3c88d3f02b2 0x34d41f583b50e42 0x1bfc2e3852f0a66 0x5663a389cd0e7e))) (q (q (w 0x56269fc5af1465 0x25c4353831311ee 0x141c351867111fa 0x1b1c3914d4185ee) (w 0x17ec36087ca9a87 0x25ac51d83f106ce 0x2e5411689ea9a8b 0x34ee69c8d3a845b)) (q (w 0x212c4718b9f11bd 0x1cfc0ac8985147a 0x1a8c3388d410626 0xbdc353897111fa) (w 0x5bc44941598a0e 0x1ba43fa484b9256 0x4ca0acc2f702b2 0x1c01586e98236)))) (q (q (q (w 0x7c40f3861e947b 0x1b435d86d69a83 0x1b5e3258a5080db 0xe3a6a3c6c90769) (w 0xc726a4c40f06c2 0x3fc2424d4b828e 0x20f26a6c4510cba 0x354606c8d4f81a2)) (q (w 0x354e0fb81f50269 0x2abe504815f155d 0x13ba58acb150aa9 0xb8a3c8c7210f22) (w 0x1b026aac1c903a6 0x13dc3b24d5781d6 0x282c35c4d5989fa 0x356e1998d468d73))) (q (q (w 0x35761a584a908cd 0x29e26afc0ed08e1 0x196c4614d618c5e 0x358e2cf858c9187) (w 0x2c5a6b2c16f0369 0x359e35089710a1a 0x1922576caed0aad 0x17442e984490cba)) (q (w 0x35ae32986b09ad3 0x2b325f9c72517e5 0x164c566c27b06be 0xa244ad4d6d8cb6) (w 0x15ac67a85689adf 0x17442e681cf1ae3 0x35d621d861a9ae7 0x17342e7884f127a))))) (q (q (q (q (w 0x50c0854d778ba2 0x92c6bb895a9af3 0x35de0ea8d6f039e 0x256a6bdc06b10ad) (w 0x230a6bbcd770b46 0xe0a2e8c5d10b9e 0x3482461c497095a 0x169c2e84d218892)) (q (w 0xaec4af45d19aee 0x257e2e685d3055a 0x173c2e9865519c1 0x35de146895a99c3) (w 0x35f615782b70e49 0x26144d1897712d5 0xc426c0c73f1aff 0x94447849d393a6))) (q (q (w 0x19443324d83849e 0x31c3608b889b0b 0x35429983351746 0x1bcc4e685590212) (w 0x1c3c38b8979142a 0x152c0b781b50e22 0x22e46b9806b128e 0x170c1478283105a)) (q (w 0x25442cd822111e6 0x16025c4c89d0ba2 0x2e244874d7380d6 0x103421d8439127a) (w 0x92c2e685cf0c36 0x243e0ea8d6f039e 0x243a5c4c4ff1865 0x5b4133490f9aee)))) (q (q (q (w 0x361e184827a9867 0x256a6c4c2bf13d5 0xcdc517490f921e 0x17342e78d749b17) (w 0x2c661b28b189aeb 0xbb427a840d13f9 0x192c35886af0c36 0x258c6ba893d12b6)) (q (w 0x73c6bb824b121e 0x17340ea85cf0ba6 0x73e6b788d30442 0x5bc0eac2831171) (w 0x8843a18a5b036a 0x88418a806b128e 0x243e1768d6f11a6 0x243c4fec28f1059))) (q (q (w 0x174c32585ad0d62 0x256c0e785950b9e 0x243c58f895a921f 0x16ec4ad490f839e) (w 0x243e0e7890f113a 0x1ac6bac0ed12f5 0xcd42fa8c5a9aef 0x156462784450676)) (q (w 0x1e1c4bc8a1508de 0x6d461f87110e1e 0x20b445c806b02de 0x170c2e7828f0506) (w 0x258c2ca822111e6 0x251c2a5889d121e 0x73c58f83650b5a 0x258c28985d112a2)))))))) (q (q (q (q (q (q (q (w 0x93413345c3921e 0x362c490895f1ad2 0x6d43888a0112f2 0x17444a8822102de) (w 0x24c42d689470b2a 0x20b403588d30b86 0x35bc58f889d051e 0x73c2dd81d5039e)) (q (w 0x75603581b4839f 0x170e2438c2f0215 0x12a0e7c1cf12b5 0x285458c404b809e) (w 0x13c1c245d1930a 0x243e132831691e7 0x1872490c59b16ed 0x2c660e785cd0b9e))) (q (q (w 0x33b2617c2bb02b1 0x1b1c3854c3f930a 0x18b46244d698322 0x1e143dc8d6f92d6) (w 0x363627f8d190fe2 0x363e2aa8ab5071d 0x28a25d7cbaf062d 0x257c18947798ef2)) (q (w 0x1e9c01087491172 0x1654526853306ca 0x16b41768bf709ea 0x188420685a312a2) (w 0xa2446981cf0b9a 0x174c32f89630d62 0x227458f806b0b9e 0x35d22e9cb190b76)))) (q (q (q (w 0x24f4670893106ca 0x2fdc27a806b0ba6 0x25442dd889d163e 0x2c6432f89630b46) (w 0x5bc13345d393fa 0x22e44af81588cbf 0x10342ca8b890042 0x73c2e685cf0c42)) (q (w 0x20b4035828911a6 0x22742d189510b5a 0x174c58c8b1f0b76 0xc5c51881b48ba7) (w 0x22e44af816f1263 0x10ec404822f0506 0xa2446985d3127a 0x188444e894700d6))) (q (q (w 0x173c58f85bb0b5a 0x2c642ca81cf0b9a 0x1241c241cf905a 0x73e14781ce8b9b) (w 0x99a2e7c0c71a8d 0x17d434f45d3849e 0x77c6a148098a06 0xcdc26d8738905b)) (q (w 0x1114284846e913b 0x1b143e048b986ca 0x234e3638bfa8f83 0x6d249ecbfb062d) (w 0x10724a3c16b0452 0xf4429a49519726 0x14d24afc415072e 0x258e20a8335176e))))) (q (q (q (q (w 0x18402c86bf0e51 0x73c4ad47298462 0x256e0358396839f 0x1b0229fc4370a7d) (w 0x3bc36449fd888e 0x137c29a4b1981d2 0x2e2638d8706963f 0x2e4e17a82f10e45)) (q (w 0x15e2556c43f1559 0x13945ec46278c4e 0x814105857897b3 0x302c20989ea840b) (w 0x28a419b89c68af3 0x2fde06f86c0938f 0x2c64364836d08e5 0xcf45db845a99c3))) (q (q (w 0x11bc1f88c00976f 0xecc2784d918a1e 0x364e2ec868689e3 0x64a67dc2d319f5) (w 0x36560d881b503fa 0x1c7a6cbc03f0361 0x34942ee4d998452 0x364e15f8d929b37)) (q (w 0x36762f085af0c49 0x367e19c83611a8d 0x163a5f4cbe90e3d 0x6c5c64da18342) (w 0x6c00f81b4971b 0x369614088309b47 0x36526d3c5a50b21 0x89438f4da98e0e)))) (q (q (q (w 0x36ae33783b4844b 0x36b635386a307e2 0x167c2ff854d19d5 0x1f4e0a287d29b5f) (w 0x282a6d8c65704f5 0x36ce0e7830110aa 0x36d627584db0ec9 0x8926d9cdb31b61)) (q (w 0xad42e942258456 0xbbc179871e8457 0xc4417981928ba7 0x13c61d784f09b6f) (w 0xd941da870d0325 0x336445e4db986c2 0xccc1b38d9e9b77 0x11cc01b8d969b3f))) (q (q (w 0x3cc2394d9781e6 0x36f62ff8d6a88e7 0x36fe34683d30bb9 0x194c2a685ff1ac5) (w 0x195c18086b29ac7 0xd9c02d83929b83 0x11ce1b384729b87 0x15a26e2c63d0ad1)) (q (w 0xbf26e3c54d0b3e 0x73c0ec42fd839e 0x29060e78a4083b3 0x2c4a559c1cf1565) (w 0x73c5494b13839e 0x27fe0e789fe9527 0xb2a505c1cf1415 0x73c16742cb839e)))))) (q (q (q (q (q (w 0x2e0e7800a859f 0x420f5c1cf03d5 0x73c00a4011839e 0x8660e78218802b) (w 0x2da208fc1cf023d 0x73c5fa4b69839e 0x71e0e781c697eb 0x34125f6c1cf17d9)) (q (w 0x73c6144d05839e 0x21fe0e7887e9853 0x34c21f9c1cf07e5 0x73c35c4d31839e) (w 0x73e0e78aae8d73 0x5a0bac1e302e9 0x543c741e38016 0x5400887a4955f))) (q (q (w 0x440f14dc98016 0x543b441e3802a 0x152c2ab47698016 0x6465d181909b97) (w 0x99a5d1c2bb0d19 0x445574dcd8c56 0xadc3914aaf8016 0x3644584dcf855e)) (q (w 0x37343444dd1904a 0x374e30382ce9b9b 0x29dc40780dd102d 0x375e06c88269bab) (w 0x8fc0ec4dd99166 0xbcc4f54ddb846a 0x2b5420385249bbb 0x17a44cf452591ea)))) (q (q (q (w 0x132633584c89bbf 0x18726f0c3cb0839 0x378e2d385ff047e 0x7623b4c0110ed1) (w 0xf9c1da4de585f6 0x14cc5ad8d351632 0x379e19184ff01ae 0x37926f4c0ed103d)) (q (w 0x175458a42ff85fe 0xce619c8d5a9bcb 0x356e06480d70d91 0x2eda6f5c20b0bf5) (w 0x2ede4bc89c90a96 0x36d26f6c4230a85 0x116c06680df0d82 0xd9458d846e9bdf))) (q (q (w 0x37162f08dc49be3 0x21f26f9cc2b0b62 0x37de4288df58506 0x20ba68fcd1f0b1d) (w 0x34126fcc84701a6 0x379c2374dfb860e 0x10fc3c489cd12e6 0x37f60768b449bcf)) (q (w 0x1b1a6ffc1db13d5 0x9fc45d4e018032 0x180c2c64e03851a 0x381e2808c349c0b) (w 0x10ec2a34e09887e 0x17842d8856a9c17 0x1de63bc86889c1b 0x3562707c4f51be1))))) (q (q (q (q (w 0x270c6274e118d82 0xe3c2f98aa69387 0x33b2553c365189e 0x22ac45a88591636) (w 0x281e503845a9637 0x384e41b82d91149 0x42255dcabb0211 0x52463c41238246)) (q (w 0x294410d8d049c2b 0x2dd445a4e1798c2 0x1eec3f98afc9c33 0x17d423787870f12) (w 0x1baa57ec36b0a1e 0x17545034c3f987e 0x285419b854b154e 0x28a43bd875b0eea))) (q (q (w 0x1df45144775887e 0x146428f87e2940f 0x18cc1318558954f 0x1fbc5a6426392f2) (w 0x143c1b58c5c9c37 0x38766fe896698bb 0x20ba70fc4290fc5 0x270c4b54e218516)) (q (w 0x388e20287e29387 0x37ba3e0c7c10bb9 0x1e1423783611b3e 0x1fbc3f884db1392) (w 0x144c4d280f101e6 0xd5a4d2cb45169a 0x1b042e94d9f885e 0x389621f8dfc9bdf)))) (q (q (q (w 0x2b7a713c79d1991 0x13b44074adf86ca 0xdb41b58d469c53 0xfb410682c686d7) (w 0x1c0c3f981410d4e 0x25cc1e5878b0f12 0x13fc21f887b1c0e 0x1a924b9c2f714ae)) (q (w 0x17a40ec4d47844e 0x25ca716c6991c57 0x28424b9c159056e 0x345c4a94e2f82aa) (w 0x1cfc37f813e9c63 0x37ec47a4e33821e 0x38d670281d89bf7 0x388670180d91c41))) (q (q (w 0x21b64368a410431 0x25e413186671789 0x2f16520869484c7 0x98a71bc1650ad9) (w 0x3832131c54b066e 0x1cdc4274e0d82ba 0x10041fd85429c73 0x16a425986649c77)) (q (w 0xa245b54e3d8c9a 0x1ac420388f49c7f 0x1eec5b748f58ce6 0x1e0c3c389790eb6) (w 0x22cc5478a3b0a96 0xe2421f88871162 0x2a3c5bb4b6f86ca 0x2292720c3891166))))))) (q (q (q (q (q (q (w 0x16a41c84e438506 0xce619083389c8b 0x213a723c0d91c7d 0x16cc1c84e498be6) (w 0xa247238e429c97 0x393614488d09c8f 0x282a727c6750d29 0xa0c4414e518bd2)) (q (w 0x2054259888e9ca7 0x391c143882e8967 0xd340c0856c9cab 0x3966142889e9caf) (w 0x395472dc0d91175 0x367272ac27d1c8e 0x179c3b44d9d886a 0x378e2f48de29cbb))) (q (q (w 0x391e72a8e4711a9 0x180c5b2cb6503b1 0x18f434a4e559026 0x3954730c84f1cbf) (w 0x1f8c1b982189cab 0x280c34a887d0cea 0x395441242198cb6 0x30e471e864d1c8a)) (q (w 0xf140ec42198432 0x19dc42786030c02 0x179c2f4863d0cea 0x374434c86951cab) (w 0x396c082864d1c8a 0x17fc3008b709cc7 0x22fc2ff8c2896e3 0x398c10c4e6590a2)))) (q (q (q (w 0x19dc5fe8e2c8433 0x217c716c6950c7a 0x86610c89110c9a 0x398e2d185a51221) (w 0x36473242198432 0x2dc433a86909ccb 0x7a4312861d0856 0x2a12732ce650bd2)) (q (w 0x67c18b8a090442 0x379c52087470c06 0x391c27f82ad14ee 0x2a1606c8851116e) (w 0x3742733c23b0c45 0x391471e8e65150a 0x369a542ca3f0c9a 0x39965468273073e))) (q (q (w 0x39a62ff8d171852 0x188c3c582211919 0x28241af839f1476 0x203c5208603033e) (w 0x205c734883301ba 0x28fc54289b31026 0x398c723843f1c7a 0x7a430e439f855a)) (q (w 0x17fc6148a858bd2 0x5647234c8d90fa 0x3744234e3d855a 0x24fc735c7d31cd3) (w 0x259c0ac882f1176 0xe7c45d80d9191a 0x8641568e631c8e 0xa3c06c881e8433))))) (q (q (q (q (w 0x86448888ab073f 0x32362fc86a48433 0x1b74522820d1c65 0xc5fd87230df2) (w 0xabc52b80f30d8e 0xbdc0ac8973056e 0x33406f80dd09fe 0x25ce1568158841b)) (q (w 0x20ca63dc60118f5 0xa3c4da8e3381b2 0x17a43098c289cdb 0x39b44da88be9cdf) (w 0x28ec2ba869e9ce3 0x8844c289a315da 0x18242ab86230f52 0x16642a581d90842))) (q (q (w 0x36441488131a06 0x375c27f843f02de 0x179c33386750cee 0x1a6434a85d50bd2) (w 0x11a422b8529096a 0x15d6328828f0cca 0x15d4576c0d91365 0xe7a2bac6510cca)) (q (w 0x8642ba839f8b72 0xa6c12945759ce2 0x18cc4d180031b5a 0x35c0778b19176e) (w 0x29b43ce879b0192 0x152c21f852f186a 0x1ec42aa425389fe 0x1a642ea8de708b2)))) (q (q (q (w 0x13fc34a866704a6 0x199451584ad1162 0x16e445388b70ca2 0x22cc45a854b0b32) (w 0x86473885751156 0xa6e06c882884a7 0x29042aac6071851 0x3646ea88331026)) (q (w 0x19cc71945758bd2 0x15d614785750d22 0x155652082e10aa9 0x1ebc319c5991b95) (w 0x2bb41cf86649b5b 0x15d62ba8252873f 0x19442ba8e3d073d 0x155453b439f84a6))) (q (q (w 0xdb42bd457590a2 0x8a45fd88f10d8e 0x1ef4189831705e2 0x32406b8de70e8e) (w 0x22c42ba88bf09fe 0x19443328a2b095a 0x229c45b82ad1c8e 0x152c2cc88ab0b72)) (q (w 0xc4c5068ac28aeb 0x22cc2ba88b48f7b 0x86610c8253073e 0x21f44da85551cd1) (w 0x20ba129c2191176 0x259a1cfc0d91cd6 0x391a129c21904a6 0x15d647b8959041a)))))) (q (q (q (q (q (w 0x24442ba839f127d 0x86610c88bb04a6 0x862129c1e70c49 0x94c2b5439f9106) (w 0x25cc4f442539ae2 0x22ec7238cd912ce 0x35c40f3856a8aeb 0xa544d887f895db)) (q (w 0x18440f484070496 0x2bb431e854d165a 0x10d430d821319b2 0x16bc2f0893f1b3a) (w 0x5644b342139222 0x84a576c5551363 0xe7c723830b0aea 0x19d434b42138432))) (q (q (w 0x199406c84b28433 0x221c44785b90ca2 0x16e42568d84873f 0x84c1cf889e8967) (w 0x199414784b48427 0x39bc348439f8ca2 0x1df44f245758ce6 0x98c1b287b10eae)) (q (w 0x255c4b088771b16 0x206c1c4843f129a 0x132c22a487781b2 0x294400981610c92) (w 0x19cc32886131cde 0x21dc339869113cb 0xe7c2d1854f0b2a 0x115c23483890a52)))) (q (q (q (w 0x206c4a7820c90ef 0x1fcc57a420d81b2 0x199c106896b0f12 0x13fc2d1843f0d2a) (w 0xe24294839f10ee 0x25cc723845708d2 0x269a106ce4710ee 0x22d45b788bf13ca)) (q (w 0x16542d1854f041a 0x1a042348457073e 0x83629482130712 0x363a43bcb71109d) (w 0x164420685d506be 0x84410a86230c3a 0x1524542829d03b2 0x168c23c85ff1a2e))) (q (q (w 0x27960de8392842b 0x20a4548823b06ca 0x2ff430487b10c46 0x340c0ec855d0846) (w 0x19d433b85d50bd2 0x1a5450186990c7a 0x115c1cf828f1026 0x1674328838908d2)) (q (w 0xa3c4144b6f866e 0x98c3c18cd49a07 0x2dbc2d18d0306ca 0x10fc2ce816f01b2) (w 0x2dbe5fe81d884c7 0x37626c7c63d0cee 0x39b41318d9d851e 0x204c2aa8dd484c7))))) (q (q (q (q (w 0x33526e5c28f1066 0x180c6f3ca0906be 0x38f64098a41033e 0xe3c27880691bc1) (w 0xd943ba8de18726 0xa3c6ea8e3d1a06 0xcdc2ce8681087e 0x37845bb47759b96)) (q (w 0x1dd42d18d0306ca 0x370c0aa87730f2e 0x3743ab87831036 0x167419b87d701b2) (w 0x98c6ce82ad0d02 0x26d2106c20d0426 0x22fc0768b1b042a 0x38b210ac8510712))) (q (q (w 0x98e32888510b46 0x21642a58a131629 0xe245478263116a 0x205c03588b30b3a) (w 0xd7c4bd4263851e 0x180c504851301da 0x29dc520819f0eeb 0xa3c40b88510b46)) (q (w 0x143c6ad886496ef 0x152c6f88b1501de 0x22d442c8b1b1c82 0x1ac10a826316ee) (w 0x229c21f828f102e 0x22cc2ce8389151e 0x16aa106c213041a 0x18f42b4856b1756)))) (q (q (q (w 0x8562d685e1165a 0x2052106c8830419 0x221c131c28f01b2 0x370c5e3420d841a) (w 0x10fc548877d1a92 0x15722d5c3370b3a 0x99c156859d1426 0xcdc3d88a790c5e)) (q (w 0x256447b85ab0e6a 0x1e0c6f3455d82de 0x1f5c0cf860312ce 0x21f41568a410aaa) (w 0x16ae32d887d1c5a 0x764200819f0b25 0x19d433b85430fc6 0x17a430b86130c7a))) (q (q (w 0x21f450186990d2a 0xd842fd48658cb6 0x19c427a86a908de 0x8a45fd8c791726) (w 0x64c0348a6b1016 0x1b1c3e7870b1b2a 0x1e0c3f78dc302aa 0x7ec4b387110eae)) (q (w 0xab452085550fae 0x167443e88f712b2 0x33406f833702de 0x211c2ae893f028a) (w 0x391c06c882f01ba 0x16742d58865087e 0x157449f8145066e 0x36441780dd108e)))))))))) (q (q (q (q (w 0xe3a2d5c573087e 0x2614548846f19a2 0xd946c587a90f62 0x24fc0a285ab12a6) (w 0x37441788470aba 0x10fc2ce833701b2 0x15744f489488abb 0x37457688468b57)) (q (w 0xab449f8e4710fa 0x83445d889f0b56 0xac4c946a98426 0x17845aa8183000e) (w 0x3352432cc2b0cea 0x13c420e4aed86ca 0x1a41e587730f2e 0x370c1c9838f02aa))) (q (q (w 0x1e1c4e4875b08b6 0x21941988aed0f06 0xd9406c882f028a 0x35c42ca859f12a6) (w 0x336461589670c7a 0x1a0421f811d05c2 0x15744a485e111ee 0x227c35485ab0a52)) (q (w 0x84e109820d1176 0x22ea20ec59f1899 0x83610682131cd2 0x84e31e86671c71) (w 0x30a2278c2731411 0x1934722455d8c1a 0x1c443c18d968b57 0x1aa602b81088c1b)))) (w 0x219625881450a8d 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,810728206269186100),(16,8412530502476195242009),(18,515044718053547161499015979150),(28,1288081174635429895),(37,9076770979996205637767),(54,178283314408939000453610389508),(66,24483625863555102978187268),(113,9150584978438899777668),(122,136349710737540),(124,1044962122311188646),(129,117657945956485),(143,9408947485158948569250),(145,31435023117832309941911560),(170,1842018981268332550),(171,123709555335328),(172,572010483352567861),(173,123709353959584),(186,10773389486384832880644),(193,810742502202318980),(194,1026919682631073957),(195,1026915284316102788),(196,1026919682362613892),(200,886453928013460644046087454743),(201,1324114368627269638),(209,1035923583082487942),(212,9408947493957323702462),(215,945892588104301574292467490895),(219,1121523314164293729),(221,1139536064345972893),(222,900803498021822473),(224,1071984270167023791),(227,1148544911525945506),(231,71939646596761015184359593),(234,89464347903039054343864345),(236,102266259734690),(239,114861087508177387602190381),(240,114859759342597481028878381),(241,981897982156111924),(242,74357719596934553157623974),(245,1139514071697440930),(258,13208337187768711503919),(262,1139509673046237269),(265,945862059296734858826667008094),(266,9335174023512558469308),(268,139104060399804),(274,14610298719827592028177),(277,1387177408666705956),(278,144294679032498808326202026140991415001134),(281,32038895664264827462058000),(297,71335183677961895981514920),(300,945855437886111891),(305,1121488671896674344),(311,12101951365465422479368),(316,972895731106521223),(332,532378596029967665388034007048),(333,1035911484024725557),(339,1108009767241474203),(355,519972560299795235629690440237428496515116),(357,1139516821281816738),(359,1139514621721690274),(370,1135012671898681519),(371,1135012671898681500),(373,1121531562716471449),(382,1148524020670759074),(383,106115691282594),(390,99135754586070623149162501),(399,80273342496835),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(412,262470492295739760873408970758),(415,3099395317541934088198),(416,11953940565911115702276),(419,8560262140434175819909),(427,954875284611965060),(428,1026932878649892996),(429,1026937276696404100),(430,1026937276964839556),(437,2150190460839210870385628521054212),(439,12027736550504854511622),(449,963883583378350214),(450,1035941177416278150),(451,1035945575865442438),(456,1121531562716569801),(461,959382182841344197),(463,9187523506980572004552),(464,89464348038143194538647559),(472,1513259508011958288),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,8560320698775009263749),(481,986377388634980484),(482,119860593524899),(487,1148557009711014095),(503,106397573658627413702680644),(505,9335115446478148223133),(507,1860056472475123774),(508,126941269766614630185615374),(511,9372008966515296960686),(526,129757876101284),(545,262468981064678267941168398340),(554,981902380739747986),(569,1540278906820042759),(571,963856087936049177),(572,140204444541154),(575,122608969900183),(577,999917878962077846),(580,1013428127551529110),(601,16711950537),(609,1040449724912705683),(612,126035128804232467466305562),(632,1071984270166769855),(658,77078356160942575187574974),(661,1040453574143418569),(671,8302034751047320469649),(679,15436906723),(682,1148557005885292701),(686,9408979015302934528162),(691,1139536614101786781),(698,140204712992930),(700,435579043897361968613270922097335309008913),(702,108202919607636519171989542),(704,31434469665959508711882760),(705,1076488417469587590),(706,1044961022799618212),(707,22065294554938933353062422),(712,1148545463832068262),(725,136904701649097),(730,1139538264174731440),(735,8523364151435908554902),(736,9150634525732254580777),(737,40878426359450087458638502489129951382),(741,210015244607582),(742,1035941177416278159),(743,2150158270771006118239077379653636),(744,124825428261900238379884582),(745,1783483730917580844),(750,1639370194458083372),(751,1639378441399271468),(759,1261048030589820950),(760,1135037413527748780),(765,1648378493358686254),(766,1648386740299874350),(774,125732122554547016065908743),(776,1144045712428351662),(787,13208422760010325221414),(793,13134568225872583925796),(797,1071984270166614182),(815,11363649245956354228265),(822,1711436584052031547),(831,1144052860663316666),(850,4685968442362645954608),(852,1261030437330010119),(858,140203706269886),(859,125355601207437),(860,77078245480485829779751074),(861,1751936540138848260),(862,1135006070466060313),(863,1769950938648330244),(864,1787965337157812228),(865,136903559659584),(866,1751958533056086060),(867,1823994134176776196),(868,1842008532686258180),(869,15385147564608570695757),(870,15385147558010427047996),(871,75264709114047156589224070),(872,1261030437330010129),(873,3547445),(874,176478126571600),(875,1148557009912447198),(876,140204712566957),(878,572017632325673008),(879,3481873),(880,3547409),(882,3252501),(883,25389877416327517323706372),(884,8043627195132428828812),(887,3449113),(889,3514649),(890,3547417),(893,3350811),(894,3547421),(895,3383583),(897,3547423),(898,3252517),(900,3252519),(902,3350823),(905,136903425425472),(906,3481897),(908,3547433),(909,1769972931565568044),(910,32038858743756181790359570),(911,1783483730447679532),(912,14352044320389790793794),(913,1819512527466643500),(914,1842030525603495980),(916,12130544221903226470881691335905116169),(917,14499618272979467206722),(918,12876304794493026664514),(920,153941761531912),(923,1720506457818873950),(924,1531274456948449348),(925,136354073288905),(926,80273342496875),(932,3547457),(933,3318085),(935,3318097),(940,3449161),(941,3481929),(942,9076816018191838306482),(944,14942340130748496445506),(945,62870636594536924620898437),(946,14610298737421724516418),(947,3318109),(948,981897982156013608),(949,1026900988382969956),(950,900800198816596040),(952,954843394345042004),(954,574474000151607285549346529288),(955,89464237222577360865640456),(956,309521885785499995704404811836),(958,3514709),(960,2924887),(962,3449175),(964,3514711),(966,864771401797632064),(967,1134987379439861884),(968,2150173130585465956269840052797468),(969,20605184100368234344513846969725632540),(970,1143994578694602878),(972,963850593599782998),(977,1932097572630503441),(978,1035908187637710950),(981,139654687866932),(982,3449189),(983,3481957),(986,2941225),(988,3449191),(989,3481959),(990,4685896368825488080947),(992,32947139744644019507281964),(998,684627416702812184),(1000,1008886589873487968),(1001,123708548292761),(1002,107598382910851808959569961),(1003,126034354072493372836585513),(1004,1044961022799618249),(1005,1040455222470844551),(1006,1013427027636928646),(1008,1139538264443338916),(1009,136354073264332),(1013,1121524414547656776),(1014,1071984270032773325),(1020,1013431976445812881),(1028,14093884496543895789647),(1032,139101979811997),(1037,548888),(1038,484579372508127609298420768501293839138852),(1046,34714633589413080599290772618992969846256446783492),(1061,8412679160296561352741),(1063,9187550532977523703905),(1065,136904768757973),(1067,153937466564616),(1068,8486403092793753395252),(1069,983027757818548728225922727940),(1070,140203236540585),(1072,9224493560170953719986),(1074,1121520016233308313),(1076,16846069956),(1078,626472017376638409371349696669),(1080,75264118746180302954217619),(1082,99135643833552435346219033),(1083,616564265785070720821954068577),(1084,810733703222796349),(1085,4685909891720206098454),(1087,9335115477814028288157),(1089,1139547610291798184),(1094,123709958062287),(1102,12544348975607361216585),(1108,140202833805519),(1116,12618144960200965808201),(1121,9187491977934352736390),(1129,2150098845719447346883892655210500),(1134,14021056788617746849869),(1136,2398346974700297912356),(1138,14295908421),(1140,9076798001594171441302),(1142,4686035995257544884284),(1144,2150190453584585897409895756611588),(1145,1035941177416278183),(1146,1148557009710866622),(1148,136349240836228),(1150,1720444883154198590),(1152,9261373529272213880982),(1159,1441187618443624485),(1168,255046176864326375480163336233),(1176,31434469656952309457125384),(1182,122113314174702019414540329),(1187,89464348029149190027550728),(1192,262472305868950137102397882384),(1197,99135754491495030840434713),(1199,106397573658627413568462856),(1201,881519697280694527872081698889),(1205,12618036868861838114889),(1206,139105000063037),(1207,194065480204296),(1208,1720444885033271358),(1209,851250155071479861),(1210,114860497212369227316109380),(1211,1720444882952806462),(1212,3416421),(1213,3468379737509561810952),(1214,436896997308571656),(1215,108313439240333),(1216,1540284404713701401),(1217,9408812373322977894601),(1218,3383639),(1219,2810185),(1220,3416445),(1221,4612172460519632535612),(1222,4612235516962065334364),(1223,4612235513113774637133),(1224,14698610901),(1225,981872690234278028),(1226,1265563178176782358),(1227,28412966863747914364272657),(1228,1540282755446104086),(1229,16846094549),(1230,139104060375253),(1231,17114833132),(1232,9408852906269715611798),(1233,3383679),(1234,172884213733421723996520405304915589038133),(1235,1062948476562669620),(1236,977380080823631924),(1237,977386677893398592),(1238,119307279958088),(1239,119302649348120),(1240,9372062935482716618805),(1241,119303454654488),(1242,17114833084),(1243,209461327659056),(1244,274854729019115366590001463342),(1245,123709958062281),(1246,2892119),(1247,4686022494356415168604),(1248,210562987049040),(1249,272378244514577835265767391305),(1250,1148555360443621566),(1251,881516070503235680685217357860),(1252,3416405),(1253,2892117),(1254,3514721),(1255,2892097),(1256,176478126587984),(1257,1391648023146627120),(1258,8523368657784919367830),(1259,115465033918161135642271766),(1260,972894631594926281),(1261,140204713017532),(1262,62870636653085369849487502),(1263,14056914437307206746182),(1264,977380085454143540),(1265,118761551667401),(1266,6653125571957956327228293180325929),(1267,136905774579798),(1268,16980418748),(1269,262470492037476332793191841836),(1270,1148549309102653602),(1271,7933005284632488460420),(1272,139104999710901),(1273,14497276117),(1274,193520556802139),(1275,139104999612573),(1276,1148555360442638431),(1277,194068164886576),(1278,14647106653327127003140),(1279,105015844151461),(1280,3416373),(1281,16980222140),(1282,119307279974472),(1283,15827761329388399509577),(1284,1071984270166769830),(1285,140200551743650),(1286,3137857),(1287,210560839303216),(1288,123314344747336099095494722),(1289,16980082797),(1290,3383655),(1291,4686035998008270356542),(1292,1139541563179573456),(1293,1139534415481462938),(1294,1071984268623323333),(1295,1126021967331434643),(1296,15237582613719651172374),(1297,1607853794636169276),(1298,11806988191442735210556),(1299,1071984268623085677),(1300,12544240884268099321929),(1301,16710533144),(1302,136903425425432),(1303,107598235332395619655786537),(1304,2629929),(1305,8560320698775009566884),(1306,9076816018191502762162),(1307,8560262140434176311432),(1308,1121531562716471497),(1309,12618144956902162448454),(1310,8043627195132965789829),(1311,136904768807128),(1312,1139514621251829917),(1313,3137879),(1314,175930383802416),(1315,1720444882952806465),(1316,31435650401713008532815880),(1317,31435650392705809278091272),(1318,31435650401713008532832264),(1319,99135643779503741924089881),(1320,1148557009711120606),(1321,1139538263033618577),(1322,14647975849154721423385),(1323,572010485097603134),(1324,1878069772278267964),(1325,3449129),(1326,4612235510914550038588),(1327,4612235510914415722556),(1328,13134635782615975370788),(1329,1823994134915129350),(1330,4686022487209388245054),(1331,572024229395562561),(1332,1126035161941164219),(1333,89464348029142593159110694),(1334,4685909894469455069254),(1335,3579091739247999860806),(1336,4686035998007800537158),(1337,1711436584052031539),(1338,1044961022799618244),(1339,98966516178969),(1340,107598124629397786098835497),(1341,193522570109020),(1342,4612235510912603635741),(1343,1711437685778513980),(1344,136904768676053),(1345,3579091739246523301948),(1346,1139541563179245741),(1347,2398355985748044693540),(1348,8781695134059420057773),(1349,4612235516959917588540),(1350,130857454665901),(1351,8412616116498780954676),(1352,3514697),(1353,9298230997419579539660),(1354,1144030862040801305),(1355,1148555905367113890),(1356,4612235516959917514800),(1357,136902620020800),(1358,1071984268556165296),(1359,228702781161532),(1360,3579060203604106616857),(1361,3579091736498750930966),(1362,2695465),(1363,1148554259522642124),(1364,136900472471592),(1365,7748194942241065255946334895611948),(1366,15385147574503235821645),(1367,1135026966690889852),(1368,99135754459968184181399577),(1369,851279847053607069),(1370,2924873),(1371,180871340670984),(1372,846764701413154949),(1373,2398355979149095649288),(1374,756683907134595081),(1375,9335097462319832539309),(1376,1950128466028929083),(1377,1720444882952634419),(1378,12544222866021097775172),(1379,572025878662783005),(1380,163279154626568),(1381,1265559329550417942),(1382,846825343151766330858523050071),(1383,2629913),(1384,1126004373065261210),(1385,4686035998008270356540),(1386,1148557009711120574),(1387,89464237222577360865640473),(1388,9371909852130196578344),(1389,1126035161941188755),(1390,9076811516241478590614),(1391,3800466178931396591689),(1392,9298023808193998979227),(1393,1441187618913329169),(1394,945888953394594157173219557438),(1395,16711360564),(1396,14497259589),(1397,309517654545131344502293340220),(1399,118761685950660),(1400,1441220604597764125),(1401,9076843046387410083975),(1402,1720444884831887425),(1403,13134568226422339821604),(1404,130857454641328),(1405,89464347903039054343880729),(1406,38387232159450403762200638),(1407,12618144960200697258009),(1408,124825649627337670324174870),(1409,3137895),(1410,139650863194285),(1411,1121523316177813670),(1412,631419243840446821342454792354),(1413,9076811514592278274246),(1414,118761685827731),(1415,136353871487108),(1416,900799093062967305),(1417,869298643609600157),(1418,267426484283635815526437519368),(1419,314470321470415540720478142508),(1420,15089828501747556081668),(1422,139102919237789),(1423,1585320400853270605),(1424,1013431976446255264),(1425,1013428677844263072),(1426,123709555318944),(1427,1013430327178879136),(1428,13134969046789176180772),(1429,9076843046387409870919),(1430,139105000005820),(1431,1148553160883462334),(1432,9408911461310067622054),(1433,140204511650014),(1434,9408911461862038323366),(1435,1040457422433992870),(1436,9298023808193663434908),(1437,886461786031288140784655122479),(1438,1139536614974324900),(1439,9076816013242291151026),(1440,8301827554674377588872),(1441,13208332683068834390054),(1442,4686035992509906690070),(1443,572025878663102524),(1444,4686022485558174400572),(1445,9076870068535266418886),(1446,1720444885033214017),(1447,9408947485158747242658),(1448,572025877991792688),(1449,1130533264211607716),(1451,1531277205727518788),(1452,1585336894333083677),(1453,1585336894333083733),(1454,193520556793941),(1455,9408956492909435797708),(1456,9335115478367810846884),(1457,38387896201692564689477661),(1458,1139514071496097954),(1459,887303695062114436),(1460,8412697195593711812805),(1461,136902083084312),(1462,981897982156210240),(1463,74357498236005666696560802),(1464,1076487319165960318),(1465,62871559003799854209179781),(1466,1148554809681100897),(1468,3137817),(1469,1724930338490368022),(1470,1585335794821406800),(1471,122408425186410819356295234),(1472,208915598762076),(1473,118211795894473),(1474,14430150857),(1475,1720444884831576111),(1476,1328620168083259436),(1477,1337604827618181168),(1478,1333122667058085893),(1479,37480722203628425615786028),(1480,945896811412547758550583722030),(1481,14905541226988472623148),(1482,262470492148165809933201719312),(1483,139100368961693),(1484,9076798001594171465878),(1485,1589840494832894014),(1486,15385134053259932745778),(1487,16711868629),(1488,1711436584052072507),(1489,14020088505352482988085),(1490,108211847831768195333365839),(1491,1148545463832150192),(1492,13134568226422474448964),(1493,139101979844796),(1494,980480551227314684194674253890),(1495,3579091739246523285552),(1496,20605184100368234123130393486581350404),(1497,139100838863012),(1498,31433842382079911780335624),(1499,126034354081518715711144013),(1500,140203236507838),(1501,5801467373239612149856074912153618),(1502,1013428676904353937),(1503,14430150852),(1504,1585335794821480533),(1505,175934544551998),(1506,1139548156356477085),(1508,14094897809210108289103),(1509,1441221708136063035),(1510,99135754568059523376398344),(1511,25389877416327517659250692),(1512,108312969494662),(1513,175930249584699),(1514,9076838520244573429910),(1515,175926222913583),(1516,1585335794821341201),(1517,1585335794821480477),(1518,14094897809208564785231),(1519,564566551308115938458780082333),(1520,1720480069539807326),(1521,1445725307562344510),(1522,1585320401322893335),(1523,1783486482179801134),(1524,32040297616812779986280454),(1525,68725651284027),(1526,65894390187793823386845316),(1527,12618036865012607426579),(1528,269902968788186869195566759980),(1529,33551602663459632861003820),(1530,106115355779234),(1531,14647097636781151109126),(1532,8560262142083443769477),(1533,14905446628855839596585),(1534,1108013067185963183),(1535,981902380337037398),(1536,1720444885033402462),(1537,923341288442667153),(1538,1148555360443285679),(1539,17114833101),(1540,140204444549336),(1541,175926222905361),(1542,107599010100150317097787465),(1543,1067478469435760772),(1544,193520556695625),(1545,7424248318089640411994315257593902),(1546,13208337187768711651407),(1547,1765480330611507246),(1548,1441187618913361937),(1549,1148538315999994054),(1550,9408947490108965724358),(1551,14020088513050138124341),(1552,1585320401457192977),(1553,12986944728738600427537),(1554,8302034751047723458720),(1555,1035950524204638342),(1556,1148557009173708962),(1557,16980590821),(1558,16980418779),(1559,572025878662881333),(1560,1044961021591658672),(1561,11363464594523139940357),(1562,3579091739247999860758),(1563,1724948484660625468),(1564,16980082861),(1565,4612122919274464043068),(1566,63778253305456582278062212),(1567,10367534088020646502422),(1568,37782510954696409709248534),(1569,14698586308),(1570,1044961022799421613),(1571,6493974569610265034833),(1572,108202919607636519910301769),(1573,193520556761168),(1575,108202919607636520111628361),(1576,1121526065091354820),(1577,1121523316177813639),(1578,130857722839121),(1579,1148557008368713906),(1580,1121527164602982497),(1581,465523892125557326400555437718122614956036),(1582,314470019275912684101796749334),(1583,12654934865557425012774),(1584,1148557009912316094),(1585,1031443076219551945),(1586,15101255893),(1587,1062977070509400240),(1588,3579091739248268337174),(1589,563003285842878486),(1590,14020966716625669070893),(1591,9224480049372071608498),(1592,1121527714492768390),(1593,140202632265903),(1594,123709958054089),(1595,118761551634565),(1597,9076843046387410657481),(1598,140202833731774),(1599,70126147164355531113824388),(1600,139104060186781),(1601,139104999710877),(1602,70126220946839223790018693),(1603,13134550210372281212969),(1604,9076770979996205965462),(1605,140204444418249),(1606,38386863116470442543939631),(1607,15348159470078624301064),(1608,136904298897618),(1609,1441187619047546897),(1610,16711999704),(1611,136904701681880),(1612,136905708314840),(1613,9076798002144061571207),(1614,136904768684247),(1615,136904768757975),(1616,574473397570472581674774593668),(1617,16980025517),(1618,123709555343455),(1619,14430150809),(1620,16980271292),(1621,1130525566757953671),(1622,125908578640073),(1623,1148541614534877392),(1624,14497259667),(1625,1148541614736162970),(1626,16980476115),(1627,9076798003793396162695),(1628,2695489),(1629,123709958037705),(1630,693271812246254257468029861894),(1631,4685968444013859700798),(1632,62871706577752443885592712),(1633,7563957791726800871560),(1634,139103590326429),(1635,1062977070777794597),(1636,193520556802135),(1637,125908377215129),(1638,9076798003793396162710),(1639,70126147096801536703266948),(1641,12617996332616565071891),(1643,968378385436033174),(1644,17114833125),(1645,1144037465621381325),(1646,1860056473481699393),(1647,1441256895997812796),(1648,8296352310013454361379438493581316),(1649,986386185466331283),(1650,1441220604597878837),(1651,981901280825409620),(1652,1013427027637182621),(1653,9408911461862038323398),(1654,12618036865013211799574),(1655,9408839397120100843670),(1656,1126026915603955899),(1657,1121531562716569813),(1658,887308094182588581),(1659,584377824689863841435209760933),(1660,139652338819167),(1661,1139514621720789020),(1662,4686036005155297280085),(1663,129757941997617),(1664,15385147560759206117436),(1665,136904633532440),(1666,1139548157497426082),(1667,4612235510914549817373),(1668,3800466176181677662233),(1669,1589822351347335190),(1670,175930383802428),(1671,13135149190774271000612),(1672,123709957972128),(1673,140204712763580),(1674,8560320691628049768612),(1675,140204712976574),(1676,14093884498193632993367),(1677,1585320401322975249),(1678,9076798001593970114583),(1679,609136625549358436973267959942),(1680,123709488275652),(1681,125908377288905),(1682,14020088513049064382509),(1683,140204444393673),(1684,8523409192380991725769),(1685,1720444884026613847),(1686,14094852773213029195801),(1687,1540281106178916377),(1688,1013429776952729733),(1689,15235457220),(1690,193520556818509),(1691,17614238560735380151456110419145769004),(1692,119311306506264),(1693,1121515609998917656),(1694,1010265461440143036158426333250),(1695,1031448573777617060),(1696,1071984268623061157),(1697,262463237744553761983627837444),(1698,3813600310836138461948333715317828014259191812),(1699,38387453479834795660140561),(1701,7121298999746992775313),(1702,122060287959187),(1703,954848888547090457),(1704,116558701961241),(1705,130303739035805),(1706,864795044384989340),(1707,14647012045846229434372),(1708,119687567288493311217205314),(1709,1842018981268103174),(1710,117111478493317),(1711,1540282755446358041),(1712,107598124516805045628854313),(1713,140203236565158),(1714,89464348029142593159110664),(1715,63473212974271282552515532387802103852),(1716,59485062437019034444379781391863300100),(1717,1148555359906750654),(1718,6937173413731375992848760355668055),(1719,886468435344661454830715985993),(1720,71335183677961894102401192),(1721,257513593465923043311625748505),(1722,423386198426460168),(1723,3468379739161849307161),(1724,7969700589106730508424),(1725,1261055729318830105),(1726,15089914069593136472110),(1727,124826276812127629019258942),(1728,97020982960991158001016894),(1729,2150190453584401461496005454520324),(1730,16712007896),(1731,628947895979266971046371442838),(1732,20771337592410081520240230993746149422),(1733,881444743842984925567394422825),(1734,314474552969101674194794111049),(1735,76473819464163364680597666),(1736,115465033918169381509677135),(1737,14020088513049668362285),(1738,732949363142068955020605325318),(1740,119687567144357779625852969),(1741,7708216907519667877398570030694465),(1743,8301989711202689261700),(1744,9076843046387410583687),(1745,1333122667527872517),(1746,138550612819992),(1747,1148544912062988454),(1748,970634455147771775115824529414),(1749,123315119627687931564097602),(1750,15680218908044502048804),(1751,140203236565190),(1752,1148522370530853014),(1753,9408641212894684561472),(1754,119688268305299409180672066),(1755,792370484953813609180878397446),(1756,17614096576439003086086871210206224390),(1757,1148543811141468212),(1758,140204511649982),(1759,940944446718610369150523506732),(1760,140204511576257),(1761,99135754523020228232028167),(1762,1139548710005153988),(1763,129757876101316),(1764,1035947774888738918),(1766,114859316620739711664037924),(1767,14905446628856040955950),(1768,1008905282778824789),(1769,9408979019701920637090),(1770,98966516727893),(1771,1026904284635766837),(1772,1026919681288339541),(1773,102266461036706),(1774,2150158270771006118245676999983148),(1775,17114833069),(1777,1148557008703955113),(1778,586815014419263926450411569160),(1780,900803494196871191),(1781,1648378493358686271),(1782,123709957988512),(1783,262463238002884740209226858500),(1785,139103590449321),(1786,1482915),(1787,1335348),(1788,136349912072277),(1789,9408979025753060130978),(1790,4686035992509906690073),(1791,428359293447726618612752400430),(1792,1824030971037630470),(1793,1384500),(1794,9076843046387410395302),(1795,436899747228958742),(1796,436899747228983318),(1797,123709554950289),(1798,1139536614974103715),(1799,552152693393010720400176873480),(1800,2150175607069896720337864199553028),(1801,9334903780586948034588),(1802,123709957578897),(1803,77078356178970719471517858),(1804,77078208478879397412872244),(1805,1873567272363810881),(1806,76775939693587300212023321),(1807,9150598490336890831049),(1808,16644382805),(1809,1117012568047149199),(1810,4686035992510108016665),(1811,228704928890967),(1812,5756068766866458976280),(1813,1139541010336301218),(1814,9335160514364218769570),(1815,262472608211103519599787155462),(1816,1148557009844944998),(1817,1143997876692230197),(1818,609136625549358421578226122914),(1819,1044961022799544357),(1821,123708951290016),(1823,16710631448),(1825,136902083084340),(1828,9187523510829667180641),(1829,1121531562515243209),(1830,16710983744),(1831,16980336828),(1832,1148557009106755746),(1833,139104932896936),(1834,76473819477676912409370721),(1835,8560320698774204096645),(1836,16644579368),(1837,136351522136089),(1838,9335119974269313155112),(1839,16980402364),(1840,76473745641158272823558241),(1841,15638257736),(1842,631421359682140711660104966317),(1843,1071984268623077521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46a576c16704cd 0x133c22a4b1b899a 0x33c415580c18182 0xb45b344cf84b6) (w 0x2d9e24a8d2896ab 0x28ba5bbc52119dd 0x58c7064a2f8b32 0x2ff632d8bfc978f)) (q (w 0x110a626c5a518f5 0x11146974443864a 0x1ae632b86b898f3 0x395263dc59d1b15) (w 0xc8c1b54cd18b46 0x33561b38db886d7 0x21b2555c5cb1555 0x159c0dd486d8b4e))) (q (q (w 0x159e2cb8c4e8377 0x381a490c3371241 0xc8c66a4c4f81da 0x33be141820c99ab) (w 0x19dc7154d29851a 0x2904697c6950d32 0x108430486229a93 0x365e6d687329b17)) (q (w 0x34a66948e210419 0x367631a864104f5 0x36b6214841f0015 0x36e64da8dd31851) (w 0x1a9a36cc6d910fa 0x19455d4b2b9656 0x372e3eb87109577 0x8320d6cbfb0359)))) (q (q (q (w 0x1e40854dd38502 0x19dc0f88bde80f3 0x27dc58e86991766 0x37e24fbc20d05be) (w 0x27de67789f71ba6 0x37e406c8cc51175 0x27dc6778bb3905e 0x34a413f820d0502)) (q (w 0x9fe36c8966841b 0x282c2f48a850d25 0x27de3398d170bfe 0x2a161cc83d706ad) (w 0x10725efc2f70d4d 0x11ba662c54d19ee 0x2cae17b85131656 0x33be68b8de31415))) (q (q (w 0x2176677816310b9 0x17cc13d82ed0d4d 0x3942c78a090c8a 0x268c51d847106be) (w 0x33be27f865b130a 0x2f1e5e385e110fd 0x2cd25b2c2cf16c9 0x57c0b188850bfe)) (q (w 0x33de27f8d5e966b 0x5620d5c1ab062d 0x16744594d298572 0x33cc4834d5f910e) (w 0x378648889031ba7 0x24626f1cb930625 0x24e26f3c9230b56 0x37c64a4891b19e6))))) (q (q (q (q (w 0x227c4488cf31129 0x388601a81929c1b 0x379a715c22313d5 0xa244524e399472) (w 0x19342d48e389c7b 0x390614488ca9c73 0x7ae18e823703d5 0x2ef211bc16d1b29)) (q (w 0xff40594bbd8942 0x84610881d89c8b 0x1f8a668ccd10d29 0x391e31f867513b2) (w 0xab472acd0d12cd 0x21f432d8e2d10ba 0x199c57a896690bb 0x2b32734c695136a))) (q (q (w 0xbb42f98a090c76 0x33bc31489770d3e 0x268c4c2865b09fe 0x2ae09580aa959b) (w 0x4ae15882bd0e45 0x27662f38cb513b1 0x1a52677ce39120d 0x376c2da4e39855a)) (q (w 0x18041c18b69001e 0x19d42c6858f08ca 0x18d431e863f0cee 0x1cdc6b645b58b4e) (w 0x2f8431e86410cce 0x1cde33389851346 0x18fc2da84a108c1 0x17cc1af81ce8b6b)))) (q (q (q (w 0x26144d18d2d08ea 0x343446a41cf81da 0xb8416881cf0e7e 0x169c2da8695055a) (w 0x66c4238bc708d2 0x73e289893f01a2 0xca2168c22f0369 0xd3c1e28011002a)) (q (w 0xcb423245b586aa 0x440058b69002a 0x67c6a44b69878a 0x248c0e78294978f) (w 0x66c56641cf841a 0x1cfc42e88d497c3 0x73e0e785a717c2 0xa5242ec15f178d))) (q (q (w 0xc9423741cf839e 0xfc45f34bc78646 0x2f8623a89d710b6 0x2f9e02c836712f5) (w 0x34ac47e82f51a89 0x13fc2078c5b088a 0x34b635f8da89a57 0x354c4bf82ff03d5)) (q (w 0x12ea0f5c2d9026a 0x1f8c0f5814b189a 0x19d423284611756 0x320472f86950c7e) (w 0x248c423865b05b2 0x344106846910fa 0xf241c941cf839e 0x1aa607786a883d7)))))) (q (q (q (q (q (w 0x25da4bfc0ef17cd 0x2f844eb84710416 0x73e0e788ba92ef 0xfec1ac80050d9d) (w 0x179c2f086231a66 0x73a367c2351c0a 0x243c0da4bab851a 0xd7c1988de4921f)) (q (w 0x28242a48d330d22 0x180c5fe859d1b1e 0x35246f8885d0392 0x2104435888300d6) (w 0x168c2518cef1c1a 0x73c326820d192a 0x14ca420cbab01a2 0x2a444e6895f1a56))) (q (q (w 0x378a5f0c4ff0b96 0x1c5c6ca826502ce 0x13fc2e58be10e8e 0x31c35f87070d8e) (w 0xc9451d426581aa 0xf1419543258646 0xd2c1a1844d0896 0xeb4230837306f6)) (q (w 0x33be2d484a70756 0x163c579815f0659 0xa41ce8643089a 0x129c677846108ce) (w 0x9921cec64d0b52 0x1ac4bb859d01de 0x20e441a883b1086 0x84c0af819f178a)))) (q (q (q (w 0x26144d18acd064a 0x13fc06a80d10ae6 0x7ec3f98b908427 0x35243c487c90cde) (w 0x20d423a86bf1762 0x103c445889b109a 0x1a04035838d17ce 0x13fc06380d501a2)) (q (w 0x35243018e6684cb 0x217c41d8b111087 0x4242068265111e 0x15cc29785331a6a) (w 0x3652132c4ff01a2 0x992579c16f0b3a 0x84c375879b01da 0x32542d184a71106))) (q (q (w 0xa245d581cf1082 0x21743ba4213839e 0x379c6f0806b1a92 0x996106883d10c6) (w 0x26144d18a4719ed 0xab4512477589fe 0x10346a48e2d0c06 0x1dd439f879b0a66)) (q (w 0x1c4c2d1826509fe 0x84c431883d1122 0x3440e7864d041a 0x268c4bb42139756) (w 0x65c3674265930a 0x168c326887f10da 0x35243018c95094e 0xb646688c80832f))))) (q (q (q (q (w 0x21062518c948d9f 0x11341cc8da10659 0x11841ce834b0c86 0xe662d4864d08ce) (w 0x34cc1af8331149d 0x2ff445987551412 0x220c3ba819f0c06 0x65c6a488a5110e)) (q (w 0x210445888510d9e 0x73c64a89a90b46 0x65e1068213115a 0xe7613286eb0211) (w 0x16a618982f117f5 0x62c3a3871715f6 0x26144d18acd17c2 0x16a418b46cf80d6))) (q (q (w 0x1b3e367873f0b53 0x27ea3bac7490629 0xac42978b9317f6 0x298c3678125057a) (w 0x1ac6af839d01de 0xa3445288871106 0x13fc45388b70512 0x32544d485730b46)) (q (w 0x65c41b80cf018a 0x83445688411162 0x2f120cbc213039e 0x19cc0e7cddf0aba) (w 0xac62aa8a028427 0x211a2aec34308c9 0x65c43e89670426 0x129c1cc421381a2)))) (q (q (q (w 0x1d2438c890e8733 0x1ac14688a28d9f 0x14cc3d386f50212 0x21b6076846919f2) (w 0x106440685a31085 0xe6448a886d081a 0x221410988411286 0xe6606881971092)) (q (w 0xe642d18b3513ed 0x73a109c213032e 0x34441e867310c6 0x84c1068197124e) (w 0x27da109c8bb039f 0x22fc10983998b46 0x65e0cb81cf10a2 0xd6401680290159))) (q (q (w 0x73e65a8464815b 0x382109c44508e1 0x203640d86bb0dc6 0x210e36080f310b5) (w 0x2eb2436c197105d 0x21fe69a853316b2 0x2ca2487c63104cd 0x2b342a48d330f52)) (q (w 0x25de6a4885d17fa 0x5bc4bb8d29101d 0x220c40c88270b3a 0x205c1468289102a) (w 0x20cc42088251026 0x208464a89af0b46 0x25de436820d032e 0x25dc43688130731))))))) (q (q (q (q (q (q (w 0x102c0284197832e 0x117a028c37f0b26 0x541e2832d0652 0x264421780110016) (w 0x12942a3815706ff 0x227c32f89488733 0x2b0c333828b1856 0x1d044d18a0115ea)) (q (w 0x144c15c83130e7e 0x259c46a884705ee 0x65c1cc8145029e 0x5bc57b865e8817) (w 0x239647287d690db 0x24fa4bbcae90fad 0x3252205c8bb0816 0x102e0cb840b0956))) (q (q (w 0x197a4fdc20d1246 0x12c464a49d393a6 0x834205891913f6 0x365c32f440b832e) (w 0x267c4a485d502de 0x94419f49fb99b2 0x291e225845e944b 0x2b0e43e86731a09)) (q (w 0x10041c14307860e 0x58c59a85930b4a 0x20ba200c00f02be 0x2b36143859381a2) (w 0x211a57bc99b0d29 0x3312566c2d9159a 0x2b3457b4b118b3e 0x362c1d18464959b)))) (q (q (q (w 0x8e431f86750fc6 0xb644088d490d2a 0xa1c2c984bb108e 0x2ca643e852908d2) (w 0x315a5c8c0d1108d 0x377c2a782e3053e 0x270a14fc44b19b2 0x33644fd89490c62)) (q (w 0x35545618ad50be6 0x227c2cd86570aaa 0x19cc71c887d04c2 0x1b424e1c9530a02) (w 0x1b6445d49fb8dea 0x202c03389109587 0xf1422586489757 0x14925d6c16102c6))) (q (q (w 0x341414fcd17053e 0x14a423485551aaa 0x19cc3258c07175a 0x2f860038c0e8a4b) (w 0x149633985250d29 0x2f9e2f481e90c41 0x10f4319878108e1 0x19243d280ed02de)) (q (w 0x204c426840110de 0x584004800f02c6 0x175414685550026 0x2f9c1718cd9133e) (w 0x19cc34d8469053a 0x13d432588f5051e 0x149430286d707fa 0x1a545e2829e8803))))) (q (q (q (q (w 0xa7e3398ad50c0e 0x28ea292c3fd17cd 0x261432f86d78c62 0x1e063d987a90da6) (w 0x8ca437c5b91471 0x342448a423383fa 0x1ed43bb4bc59066 0x198423047b59686)) (q (w 0x2adc1ca46618c72 0x180461685b4956f 0x30b62f08c5918a2 0x32d60b1847910e5) (w 0x1f52662c14f0731 0x18fc2ea84650662 0x18bc687869099a3 0x25e4472865f0c7e))) (q (q (w 0x334434a48e582de 0x25e447282ad0d32 0x26442178b6899a3 0xc6c0ad854702ae) (w 0x37b420386208637 0x282c14f4cef8846 0x11a46ef886b0cae 0x30a42928a5090d7)) (q (w 0x2cca292c6050cae 0x28046684c298a32 0x33de6bd891099a3 0x195c1e78bad1b71) (w 0x2eb660386731946 0x1562682c09d015d 0x16740b8c1710676 0xb2e1658d2e8677)))) (q (q (q (w 0x26444ce85e716d1 0x107e20f853c96d3 0x21aa687c593108d 0xc6c57b486b8506) (w 0x19c05787fa8637 0x2c54014802d0812 0x18641988c0f0a7a 0x267423384230baa)) (q (w 0x223c1b2888f16d2 0x201c4784d2b8a96 0x93c128822f0ffe 0x99c4a381b50362) (w 0x1ecc05786d3037a 0xa401682ad0812 0x1a5429e86330032 0x108c2ea8619181e))) (q (q (w 0x2da44ce84670c7e 0x128c33086651922 0x1ffe668871102de 0x41433086651a56) (w 0x1bb442b48078946 0x22640358cd11a57 0x128c64a88071216 0xcc4707853c900f)) (q (w 0x2da4233843d0846 0x2ba648c4a31922 0x14f40a880290812 0x55c30c8c0f16aa) (w 0x2da44ce84670846 0x18d467940299946 0xcb230cc5ad1856 0x328c5b2499d878a)))))) (q (q (q (q (q (w 0x2d962898d7496ab 0x179c67385191c2d 0x19cc32583cf0d22 0x2a345054b6990c6) (w 0x105420783b4981f 0x35163b08bfa9a5f 0x14d26a9c40f0ec1 0xc526c5c41509ce)) (q (w 0x1a41684d978446 0x18ca6d4c16505a3 0xd2c2324db98baa 0x376e17a8d968697) (w 0x378e05881f30049 0x18f416b82d31ae1 0x37962f08c2b13d2 0xbb4072818b1b39))) (q (q (w 0x37c611d81d89bcf 0x210a67dccfb1c25 0x13ca421c85b01e2 0x28943eb472d8e5a) (w 0x6bc299485b8cbe 0x197a0d7c9a3130a 0x1e1451d4a258c62 0x2f265e483e70fe2)) (q (w 0x381615e8229062d 0x1d3234fcdeb0d3d 0x6342fe46bb8d76 0x18b40c884748e9b) (w 0x1d320c8c96b06ca 0x1b242bb857b0f9e 0x2ec2235c44708d6 0x1a9a3a6c4d909ce)))) (q (q (q (w 0x20243b242f985f2 0x64431484450e12 0x172c50a898512d6 0x377c50541919346) (w 0x171c2b3894e9763 0x1cac1038c169bd7 0x159e6f585671686 0x2d0e06a80c70d91)) (q (w 0x305e2db8349074d 0x15a22dbc5b71465 0x2ac26f5c3d907ae 0x18a44b54ab186ca) (w 0x268c4c28af50a26 0x276625089d895eb 0x11d2706ca630255 0x334a707c0ef06da))) (q (q (w 0x2fbc6b44cd3888e 0x52429f4d6986ca 0x2c0e5818c488a7f 0x2d5217dc2fb15a1) (w 0x23520e9c1d703a6 0x31261478ad1850e 0xc2c4e1c9c31369 0x38e46f384749c27)) (q (w 0x1e044c285d11afe 0x14041b285990f52 0xcc42ea81ce8f03 0x15662ac81cf8c66) (w 0x152c70989670f02 0x227c4a9859902de 0x35fe57a87a88f03 0x24444a487811175))))) (q (q (q (q (w 0x1e06624828f127e 0x254c624c289119d 0x2aa6554889e9bcf 0x24fa709cd091031) (w 0x34244174e179c82 0x38b41448e129c5b 0x379c70b8aa90f02 0x2aa454d89109553)) (q (w 0x22ac68488869537 0x2aa645a88171162 0x100414f8e5113b5 0x35a214fc64b08d2) (w 0x1843cd8985142a 0xd94526853300b2 0x270c20089b493b7 0x24fa200ca9b0616))) (q (q (w 0x2a6c185840110d6 0x8c436287268803 0x5cc17882f50463 0xab42ab8313062e) (w 0x1c9e34886950baa 0x188c31286091cb9 0x213452981d90476 0x21343318460909b)) (q (w 0x1c9c31f86770cea 0x6443fd873f0f52 0x276c20684150832 0x2b64451854b0b2e) (w 0x226c44b888b102a 0x646234889f1132 0x152c0b78d7f0ab1 0x34242cd88271066)))) (q (q (q (w 0x1c4450088e48ab3 0x1b1c3858dcf15e6 0xe746a480ef03f6 0x34406380d5108a) (w 0x20a42ce84ff00d6 0x253c439894512ae 0x6460c8855911de 0xd942acc06b16c9)) (q (w 0x22544a188250e17 0x2a6c20081911276 0x373c0ac41918f02 0x243406380d50d8e) (w 0x20ec6a481fb11b6 0x245440f885f01a2 0xdb44bd4401920e 0x100402bc0ef00ae))) (q (q (w 0xc2c14f891509fe 0x241c40f885f1222 0x6443c0888f1216 0x136453741919536) (w 0x33c58c83b5088a 0x1e040c88aa8853f 0x1006147889e8323 0x323a393ce3f11a9)) (q (w 0x5bc668822f00d2 0xa3c3c0c9491016 0x534200859b0e4e 0x38fa393ccc50732) (w 0x2054413859b0ffe 0x1c9e0c88727105e 0x165c403831b1111 0x1fee44f88970946)))))))) (q (q (q (q (q (q (q (w 0x1ffe035859b1921 0x252466886ed19ed 0x6443fd859b0ffe 0x201c68147278e4e) (w 0x128c2ce831b119e 0x1c9c4a989451132 0x201c40f47278322 0x166418d88c5051e)) (q (w 0x242c484888f0946 0xc6e0c887271222 0x15d40358b65117d 0x21643308cf31456) (w 0x22ec42888ab110e 0x20ba0c8c1910636 0xa0c18dc1910502 0xa7c4bd47278322))) (q (q (w 0x1404526840f082a 0x227c423859900d6 0x24fc47b89591292 0x1c9c0c881bb06ca) (w 0x254a14fc1910506 0xa7e14f81910506 0x2442393c2f113d5 0xa7e14f81910506)) (q (w 0x1ac36c8b6512cd 0xd9444f81910636 0x33ca18dc91112a6 0xa4c14886610052) (w 0x6440dd831b0946 0x2ca45664029853e 0xc1c68b41919176 0x1e7436988e48523)))) (q (q (q (w 0x1cdc71c42938f4e 0x1192149c79b0526 0x38e404f863f015a 0x18842f381590fc6) (w 0x202c25f823b0286 0x103420784190f26 0xa4c2998d350a5e 0x211c42e8d490c06)) (q (w 0x23dc10686811a52 0x22ec27f887d12b2 0x24444a4859d032e 0x64446a829112ce) (w 0xe72056c89f0052 0x20bc03580ed019e 0x1b644b384ff0502 0x211c44f88f70ae6))) (q (q (w 0x244401480ad0376 0xadc5c440ad927e 0x29ac18b82f11c42 0x1c640b78315036a) (w 0xb1a0c8c7491bb6 0x2a1a148caab0cde 0x8a45fd8b93049e 0x268c6ed82908527)) (q (w 0x1e6c19a83610e92 0x14cc5248a4d0f4e 0x65a148c4ff0b3a 0x19342d182eb0506) (w 0xa2056c029015a 0x22ea14fc0ad1082 0x23540a682810f02 0x25242ce8cc50732))))) (q (q (q (q (w 0x343413f42eb913e 0x268c3a38e69055a 0x235467b86eb0de6 0xbac0cb882f113e) (w 0x2b414f80291222 0xa4175819704fa 0x2b614f8911015a 0x76213fc0fd0b7d)) (q (w 0x19ec5fe858b1512 0x71c6b5863d0cf2 0x2a2a175c3010bfe 0x2e7c48f43078576) (w 0xa3c415431b81b2 0x24bc14188b70636 0xe762d18c08866b 0x25622dfc4971811))) (q (q (w 0x126c6454335866a 0xc6e18d88b68db3 0x2d2a39bc989183d 0xbdc18347818c02) (w 0x1fee5fc8328860f 0x220a18dc31b12b1 0x137440647ff851a 0x206c36087651b6a)) (q (w 0xa84094811889bb 0x34c4114807817a 0x1a4430b8c9d107e 0x264448b48418cea) (w 0x1a444208617193a 0x75c08c48418cea 0x120c0068384909b 0x1a5415088070232)))) (q (q (q (w 0x196407e8ccc90bf 0x1a52435ca1b10be 0x19d42a08a1b0252 0x185413b858c90e7) (w 0x201c72f86990c2e 0x286c42f8659199a 0x52c29e8675077e 0x150421d81510a82)) (q (w 0x1992403c8730a7a 0x4a426986170c72 0x1a44420853d0a82 0x19d440389330d2a) (w 0x14f421a820d0a7a 0x201e147893289a7 0x134c0a289bb10d6 0x150433a83bf041a))) (q (q (w 0x14f430b866489a7 0x264449186510d22 0x1b22269c4d30cea 0x185e1da80e701d6) (w 0x21060b081630c91 0x9ea426c0131099 0xa8434a485f809e 0x762150c6750232)) (q (w 0x30e2435c2ff17aa 0xe1443582d785ae 0x2f408b80bf0916 0x213405fc2a1001a) (w 0x197450d83bf0296 0x145c2698495089e 0x19741df80be822f 0x134c24a8a1b089e)))))) (q (q (q (q (q (w 0xbfc18e40bf8a2e 0x320408a8bf50bd2 0x2fe50d80bf05b2 0xb6409a8e150121) (w 0x2fc0e58009109a 0x45c28b8a1b0776 0x22b410688ae8123 0x45e28c8dc0817f)) (q (w 0x24604882891265 0x27c41448d0f1175 0x3962150c1050cea 0x3314491484d8512) (w 0x8341508289105e 0x24633a8c830122 0xa2150ce3d1175 0xa24491415b82b6))) (q (q (w 0x9f40cb815b10d7 0x16d20adcc2b050a 0x1a3c232831919de 0x21ac4f4863f0122) (w 0x55c723409182b6 0x21ac01482890942 0x56c048827d032e 0x3441504029850a)) (q (w 0x20bc185814b108e 0xa613e82890052 0x1ac3bb81fd0369 0x146c20f409182de) (w 0xa24632893282af 0x2ea2014c02910d6 0x7bc6b8415b866e 0x9f472d42a18ad6)))) (q (q (q (w 0xa2441782890052 0x125428d8c248053 0xa614380288633 0x107e1fd80110709) (w 0x3482347c42f03c5 0x4400a83c50652 0xf162188d3119ce 0x2402435c51709a5)) (q (w 0x1ac4b748738c6a 0x121c2658526919f 0xdf467548e58906 0x3fc194460b8c16) (w 0x6c08449018202 0x8a415f89308037 0x15342d0858a9263 0x13c6b149918c9a))) (q (q (w 0x16d422f49c39b5e 0x27c61618aec93b7 0x2e5250dc4d70769 0x3fc0614227844e) (w 0x3432529c45104ba 0x31c42404a9b8e82 0x15b2554c4970cca 0x39246004acd8b42)) (q (w 0x14042748a8295b3 0x1a45c581b495db 0x10645264af3845e 0x197c0b88d829653) (w 0x1c3c39787a9128e 0x11d20b8c5970a96 0x27e64c28b0113f2 0x11aa5a5c28d1121))))) (q (q (q (q (w 0x11d467683f501aa 0x5c44c28a151602 0x224403587b5031e 0x247c46f82bb051a) (w 0x152c34d828f1042 0x2da449283650b2e 0x159a0b8c7131236 0x28546068ced098e)) (q (w 0x1bac1f48979130a 0x25ec0848ab70dda 0xd942cb854b0ae6 0x11ae14188ac87eb) (w 0xa3c41080ed02e2 0x271431e847882e3 0x90c31144c78ca2 0x200c2d185ff0876))) (q (q (w 0x282c46382bb15e6 0x167443182ed0602 0x65c49284c702de 0x2244235828f04c2) (w 0x246c0b8891d051a 0xe242d1839e82e3 0x2d2a1cfc91d08d2 0x24641cf83651542)) (q (w 0x5c6147882102e2 0x249c146870b1121 0xe7e147882102e2 0x1d843fa82930321) (w 0x24c4148840f1556 0x237c035859d02de 0x297426b898f123e 0x208427f86690576)))) (q (q (q (w 0xa3c1308197124a 0xa34448846b123a 0x246c1cf8713124e 0x3374387419182e2) (w 0x1b4c3d6886c8523 0x175460f87e90fca 0x8bc401843b0c4a 0x5bc14881b50442)) (q (w 0x24942d182bb0cd2 0x231c14188ad032e 0x1ac0b889270512 0x64448c828f1042) (w 0x2d920c8c91b0b3a 0x1ac0c8891d06ca 0x5c4493828f1042 0x357c4ad41719696))) (q (q (w 0x22b454788ab110e 0x57c0b1858e8323 0x148c29081e28523 0xe9402587fa873f) (w 0xddc32c84c3093a 0x11ae2d68c7e8097 0x21f22d9c5b31811 0x1072387c813051e)) (q (w 0x3c68f441d8bc2 0x1e423fdc16302be 0xd8c1c7479187aa 0x19cc5964813982a) (w 0x58c0ae8b3c90db 0x27160668bf692b7 0x2aae0b1815d1a7d 0x18fc30283850915))))))) (q (q (q (q (q (q (w 0x2cf632a86b30d6a 0x14b25a5c3fb0709 0x5742c2452d8a0a 0x9b4428416382c6) (w 0x5740b082ad0576 0x2d9671d83828b0b 0x120632784970901 0x2da606480d70d8d)) (q (w 0x1202231c49108c5 0x129c22f4b898a3a 0x2ea628b8c9a9717 0x2cea5eac0c70d7d) (w 0x28e2102c54b040a 0x26243464b3b8ca2 0x16e459d4bf78e82 0x30964c48dcc9677))) (q (q (w 0x197a61cc4030c3d 0x29ce500898914e6 0x2e92612ca011849 0x259a638c54b0b32) (w 0x2b240da4c7f851a 0x10542728534991f 0x326e1be87809923 0x7240f381f107fd)) (q (w 0xffe3d5896683cf 0x1eae32885ad19e5 0x331601785650311 0x19446798cd188ce) (w 0x119a66ec4a304c2 0xd246674ce7805e 0x339c0c4846119a2 0x16b451f81e699a3)))) (q (q (q (w 0x98467381890306 0x2f144ab4a3f92ce 0x124449b8c5119cf 0x314a675c1f1094e) (w 0x44c3ca897d06be 0x2f144ab884f16e2 0x20cc48a806b1286 0x4cc41980d11092)) (q (w 0x33ac6628563069e 0x9840c181ed03de 0x124449b8cdd1286 0x20cc25380d11092) (w 0x21dc67341139146 0x34cc22585690bc6 0x250c2d6835508ca 0x124449b8cdd0226))) (q (q (w 0x46a089c8a3094e 0xbc23281330896 0x6240e681ed000e 0x212408986b7030a) (w 0x44e419826101a2 0x28fa08dc5ad14e9 0x2b8a089c9670226 0x44a0c2c4190daa)) (q (w 0x2a8a089c967051e 0x118a0e6c4fd081e 0x31fc08941ed8892 0x120a089c92707fe) (w 0x4221ffc403080e 0x1dda2b1c0590076 0x3e235bc06b1592 0xfa420d46d58a9a))))) (q (q (q (q (w 0x2fea20dc5350a5e 0x33e4297484994c6 0x4bc570813490ef 0x2b261e48340947f) (w 0x2b32570c5171999 0x31c3634acd8a9a 0x126c2dc8c9c96e3 0x9d455486b4978b)) (q (w 0x194431f8cab1342 0x14f24d0c51d092e 0x2b840f18aa9885e 0x1acc357827507fe) (w 0x147424b86511342 0x1c7c2e98d9687ff 0x26245e98c6d14aa 0x1e9c3ce87490dea))) (q (q (w 0x22dc45384f51782 0x2fec5eb49a189c2 0x103c3b089eb17af 0x31b429a8b5d082a) (w 0x26243a387a71742 0x138437686f30dea 0x19ac6cd868498ff 0x10542078765113a)) (q (w 0x26244e487c309c2 0x22762e983148d0b 0x14d43d3874918da 0x26245d08bfb0d0a) (w 0x2d74697468589c2 0x1b24342879d0a6a 0x35c2f780eb0d8e 0x138463f8a550192)))) (q (q (q (w 0x31fe0768e088d0b 0x22ac24d8cc5915e 0x138445b88a70d0a 0x14a422b8105096e) (w 0x2b4e27f8ad2896f 0xdc65f683710015 0x119a467c8cf0a65 0x10940f14bed869e)) (q (w 0xbdc4764cdd8862 0x2d42675c2c119cf 0x16b45404b51845e 0x1a6c30989a699df) (w 0x22f43258c0915aa 0x129c146829e8c27 0x2e7c45788bd0c26 0x22f44288bb0853f))) (q (q (w 0xa7e6dd829f0c27 0x22b24d3c28d110d 0xe7c6898a411baa 0x2fc309885118c2) (w 0x181c57388bd053e 0x22f4325861315aa 0x115c5e280be853f 0x22aa309c8ab117a)) (q (w 0x184e30988ad1676 0x2fc630ce530159 0x184c1c488bd08d2 0x16ec64e4cf9851a) (w 0x347e5cf88ac9a27 0x28ac67c88af14ee 0x21443018d4894ef 0x168c42e8a089a5f)))))) (q (q (q (q (q (w 0x1d245e186929a63 0x335c3af85d505da 0x11f40db8a4f162a 0x357c5478d3106be) (w 0x124445683891166 0x205c146888700d6 0x191431e8c95093e 0x168c697884f0a92)) (q (w 0x184c67c88af14ee 0x29dc6978c59117a 0x34bc73041b7917a 0x29dc08e8cfb0b46) (w 0x22f20dbc8bd036e 0x258c5c7447d8ffe 0x251c5ab815b18e2 0x27244bc8a150f42))) (q (q (w 0x1d5c3aa875b0e32 0x56e2a5859b0ebe 0x2d5a322cd5b0769 0xda43228b5b1396) (w 0x644527840f082a 0x229c22b8a8f02b6 0x1ac4598389116e 0xa7c45f8d1f110e)) (q (w 0x6dc45a8613051a 0x28ac67c88af08fa 0x2c940f1415b9c7a 0x1a3a0c8c86b1646) (w 0x18445f341b78846 0x21ca171cd5505c6 0x1d0c1c286ef0e62 0x8bc1ad830f000a)))) (q (q (q (w 0x52409687fd07c6 0x1a6433b82ad05c6 0x146c0f185e70d22 0xa2445282f70a7a) (w 0x125c4358191036e 0xa7c45f8457017e 0x15442b988bd0712 0x2b9c40b861300d6)) (q (w 0x22ba096c15b1162 0x22b405684a313e6 0x184c1c481a5025a 0x154445e815b1162) (w 0x22c424b8d12825b 0x646096888702b6 0x198414fc5bb19e5 0x4b44438191017e))) (q (q (w 0x4b60ad88b1117a 0x22c445e8619017d 0x64609688b302b6 0xb8e32784971931) (w 0x22c409688b30322 0x5242a3412d82b6 0x22bc24b8c948323 0x2b9c09688b5032e)) (q (w 0x4b645e815b1162 0x15042a3851719b9 0x2d2c240415b8292 0x193c2278ba90a7a) (w 0x11f40db853c88fb 0x1cfc4d1897109ea 0xe2409682f7062a 0x8bc4d3447d992a))))) (q (q (q (q (w 0x22fc0ad87fd08fa 0x347a23ec8a507fe 0x339c41b812d09da 0xffc45f847d10f2) (w 0x11f6144812d114a 0x18fc65585831711 0x184e27a8a5c8b07 0x1a3e3258b2f109d)) (q (w 0xa9a349cb130639 0xa2445d40c18182 0x138466288168e63 0x1e864d489e10936) (w 0x26442c6804f16c9 0x193472585a10a9a 0x1924268867e8fff 0xd7c5bb467f854e))) (q (q (w 0x21ce2158c30906f 0x326a12fc25f0185 0x178c6e349638cb2 0x2cda4e5c5b51323) (w 0xe124f0c3810342 0x1b02527cc1b196e 0x16da02cc06100b2 0x270c1c1417982f2)) (q (w 0x192c64c45b79b5e 0x17400e80a49387 0x2962f28dc6803b 0x2f7a1cfc39f1665) (w 0xdc42414a778a0e 0x2c5603e8c3c951f 0x2942597c3b719b5 0x9246a54a518caa)))) (q (q (q (w 0x18142918a50966f 0x1a0409688ba94a3 0x2b161998ac496af 0x1a8a4b1c59f12c5) (w 0xdc1b7469f8d3e 0x116a01bc38f072e 0x47a5adc0d70886 0xdd460b4b778caa)) (q (w 0x138463f407780ee 0x25ac4fe876486eb 0x27aa4fec4ff0bea 0x124445d4b8989f6) (w 0xd545df4b8f93e6 0xc5c1798d889787 0x37ea5efcbd3062a 0x27b435c4c178ce6))) (q (q (w 0xb41ef835693db 0x2f5606a8bd49863 0x8420d7c4ff035d 0x208a108c29d03d2) (w 0x15cc2b3429d88ee 0xd4404483e28acf 0x39c0758dee8113 0x31fe0738d56987b)) (q (w 0x326e17982ef0d89 0x36825dec1491779 0x28d265bc65b06f6 0x9dc12c4a3588a6) (w 0x70410d827a84b3 0xe0a10dc65b033e 0x100c13bc0150fb2 0x1144006854d01f2))))))))) (q (q (q (q (q (q (q (q (w 0x313400a47d988a6 0x15b42b583dd06ae 0x153432d84cf04d6 0x1144226863f000e) (w 0x1f642c6426b88a6 0x153432d826b04e6 0x100c07f827684d7 0x3407c858d04f6)) (q (w 0x9ac32482a50cfa 0x96432d854d04aa 0x153432d826b054e 0x67c62281d8801b) (w 0x96600680130a9a 0x5f42b581f504d9 0x259c538893284d7 0x24a213bc923127e))) (q (q (w 0x9ac71a4403969a 0x196c009800d04b2 0x2cfa006c2550a9a 0xefc13681d908aa) (w 0x395c2b583830bca 0x259212cc0050302 0x363c34a427784ee 0x3e4026821b059e)) (q (w 0x2afc12a865b0342 0x8343cc44538a9a 0x114e00684530ee2 0x40c10d82cf04d9) (w 0xa0412a84530302 0x40c0ae841c8207 0x114e0768da48207 0x20ca13bc10304ed)))) (q (q (q (w 0x3b4410882519fa 0xa04499845308da 0x232a229c2770206 0x2d1428988c719fa) (w 0x192421e896512ce 0x9b449981d90546 0x114c47c818104d6 0x163c148819f0342)) (q (w 0x153432d827706be 0x9f4081800d04aa 0x68412c832a8207 0x16342c581c102be) (w 0x3412a854d0cb6 0x9aa12cc5ff0383 0x14f2135c2550a9a 0xeec1ab85690c2a))) (q (q (w 0xa9432484550996 0xa0413d84b90206 0x68407c804d0506 0x9542a6865b196e) (w 0x9de0e085f3001a 0x9dc229c28311f1 0x9ac12c81d9001a 0x2c265853c84ef)) (q (w 0xa8c30086150c92 0xd4c13681030972 0x395c2b6856b0506 0x96413b82810302) (w 0x9542a6865b03b2 0x40e13581c10be6 0x1341958e570705 0x67c307821b01f2))))) (q (q (q (q (w 0x3412a854d0206 0x1fea07ccdf50382 0x29d400841039556 0xa94324844b0b6a) (w 0x16241c1804d04f6 0x2ff462281d904aa 0x196c07c81030a9a 0x60447c41c18c02)) (q (w 0xf04194421b8342 0xa0c10d42598ada 0x7042c781a104b2 0x3e4081854d001a) (w 0x60412c41c18cb6 0x16342c581a10656 0x3e4081800d0a9a 0x395c22940f98cb6))) (q (q (w 0x153407c81c1196e 0x60422940f9801a 0x153400682590383 0xe046d0421b9bea) (w 0x180400542598cb6 0x15b213bc32906a6 0x7643ae82770382 0x162c148819f04d6)) (q (w 0x3412a865b0b1e 0x7062a680f904b2 0xd4c005875d16dd 0x9ac19581810ada) (w 0x96400682550cb6 0x3e40e0837d0a9a 0x5740b18ca0801b 0x7041bb800d0012)))) (q (q (q (w 0x153407c82590436 0x3e651881d4801b 0x9b2006c59f0019 0x228a0aec17d05ba) (w 0x2d3448a41c1969a 0x208a10dc913120a 0x224a135c821041a 0x15a213bc891041a)) (q (w 0x83449942918b6a 0x136c26442a39246 0x8bc57842a58882 0x2961a480a485bb) (w 0x1a340ff83cd13d5 0x31b45d083170626 0xf0635486c08707 0x135c69b43cd819e))) (q (q (w 0x110669a852f0a66 0x114e4b8820b1801 0x2ae2236c51909a5 0x19e408b44c98286) (w 0x55e24a8156822f 0x2ea2265c59f0f01 0x16bc439444f889e 0xbae32b82ea8b13)) (q (w 0x33421e2c4250789 0x166c5584425894e 0x1e062e38bf28c1f 0x363a3ecc5f518b9) (w 0x57c02546358c6a 0x7361b081cc8097 0x210a439c22f1575 0xf2c3c94843978e)))))) (q (q (q (q (q (w 0x1e4e1608aec8797 0x170a0e2c1c5044d 0x280442d42279912 0x7160e2822c8b87) (w 0x2e9a116cb810705 0x1af44184383886a 0x30942ea8cc68d7b 0x262419884591746)) (q (w 0x45417d485b8576 0x264208ac67d1626 0x19e461442fb868a 0x28c612e8ce29323) (w 0x3062538ca0b169d 0x195c5384a75857e 0x287650e8a9294e3 0x18f454b820f0b19))) (q (q (w 0x142434f420f8ca6 0x1a7e6d587cf076a 0x1a223e7c1c91671 0x246a260c66b0982) (w 0x3432549c92b041a 0x2c7a558cb4d141a 0x17ac1f14abb882a 0xa0c4554abf811e)) (q (w 0x151c59383c495db 0x52470543c58292 0x21bc14f80ac95e3 0x128c23086190c72) (w 0x24b4106891d12a6 0x120258fcb9f053f 0x146c0ab853d083e 0x2f443841579b92)))) (q (q (q (w 0x125c29c8993025e 0x32ac1c28480817b 0x10a4348863f017a 0x125c43583d907b6) (w 0x219414d40bd876e 0x2c7c48e82df116a 0xf6628d888c8537 0x21ac14d80bd1b92)) (q (w 0x55a05ec29f092e 0x1a6431f85e7092e 0x125c43580bd0d2a 0xbdc5a440bd853e) (w 0x2f605e895282af 0xa6e1ca8ac90725 0x228214fc28f1061 0x16746b243db851a))) (q (q (w 0x10a6141812c883f 0x128c492848181b2 0x20c229cc28f1062 0x183a240c28f0902) (w 0x24d41988a79156a 0x22f42a58b9f08ce 0xf6c64a828312aa 0x14e4489828f1062)) (q (w 0xf6e24089251296 0xf6a35dc6bb0535 0x12cc32885391932 0x1bd43d381ae87b7) (w 0x399450544b38dd6 0x8bc2c045398bfe 0x10a6214896490e3 0x1af255ac5ff0d1d))))) (q (q (q (q (w 0x12044b246bd84c2 0x2b261af897c8903 0x96c33e844b18dd 0x2ff462681d9155e) (w 0x2942a688810cb6 0x13ac4a840a585f6 0xa0c499488189b6 0x22b2557c0d9115e)) (q (w 0x27247134b1f971e 0x22ec2d988be9673 0x1e7455684b70cd2 0xf244558dd916fa) (w 0x2ce422d8ac5067a 0x2fc240843f020a 0x1c8a19ec8ad115e 0x31b43548b6917ae))) (q (q (w 0x229c45b87490dea 0x2fc45684811742 0x338470c44b7915e 0x13dc45d88bf076a) (w 0x2f0427a84ff09fa 0x22dc25b878b0f4e 0x35c064833d114e 0x22bc21f80bf0902)) (q (w 0x38445e044b7915a 0x1f9c37a89cd0d52 0x32406b84b70fd2 0x2fc24088a7116e) (w 0x2fe19e88ad115e 0x22ac45d89a91915 0x12de6c288ba867b 0xafc2ec8bf7062d)))) (q (q (q (w 0x16e425b45b38452 0x115c05f88bb0936 0x22f42708731114a 0x17c225bc8ab16ae) (w 0x114a0fbc1f707c2 0x7ac1ca43e189fe 0x1f243e5872b00b2 0x138405f41eb8bfa)) (q (w 0x295444e40bf88ae 0x1cae52a85d28bfb 0x12b44d480bf1161 0x1cc445288ab0936) (w 0x22f62708b1e913b 0x18f40db8c0f1ad5 0x214423c85ff1322 0x26a607683f4836f))) (q (q (w 0x11d223ec49708f9 0xd845e64aad81da 0x2cfe198860e9673 0x22b25a2c2431be1) (w 0x6dc67988bf1c4a 0x1cc4452812d0b46 0x6de3288ae7102e 0x10fc0768acb10ad)) (q (w 0x205c0358cf3115a 0x1944146888715ce 0x2b2e0db838910b2 0x205a5a7c4f51ae9) (w 0xa344438ae70ab2 0x26a41c481b710b2 0x22d456585ad1166 0x1ac09688a7036e))))))) (q (q (q (q (q (q (w 0xa344438ae7102e 0x205c44e8d84836f 0x2b9c1468887025a 0x6de0db88ab0b72) (w 0x6dc457847d1155 0x1ff40ad887888fb 0x125c0968c930626 0x1cc445281b7115e)) (q (w 0x19a427a82f717c6 0x14f439888a5025a 0xa3444383ff117e 0x56e0db88af092e) (w 0x56e0ad843508f9 0x2992061c10d0185 0x1e8c3a341b78a0e 0x88412383150ffa))) (q (q (w 0x1cc4452815b1162 0x22c445e812c87ff 0xbdc0db447d82b6 0x1e8e52a871e836f) (w 0x1cc445289a10259 0x22b243cc15b1162 0x221c40b887913e6 0x35e243cc28f051a)) (q (w 0xd1c00b489d8102 0x114458a837906e2 0x21442428483199a 0x21e432785b901fa) (w 0x56c25b88b0868f 0xa341c48887163e 0x22b21a3c347102e 0x229c45b8b8f0d0a)))) (q (q (q (w 0x221c39888a5025a 0x22c41a388ab051a 0x22b21a3ca2b02b6 0x1cc445280bf15d2) (w 0x56c458812d068e 0x10b452381e286f3 0xeb41d487fd07f6 0x2fc456805300ca)) (q (w 0x4b41a38731114a 0x78e2dc815b1162 0xea65c584251a29 0x2e721bcc379134d) (w 0x1e741f887810e3a 0x29bc15982f501d2 0x2b4c5328c350a5e 0x13fc33489bf0b66))) (q (q (w 0x364c6c882c6875b 0x26244c289a31bb6 0x1e9c3ce879b0e92 0x2b043fa43f18cd2) (w 0x14ca212c2c713d6 0x364a216c4ff1792 0x12de15f8229136e 0x25c438eca0d1bb5)) (q (w 0x10b43b08b93084a 0x22dc1d684d707e2 0x12dc27f898f114e 0x22940ad88b10cd2) (w 0xf821d6c12d0e62 0x6ba1f8cddb141a 0x10b639f8747139a 0x22bc1d6843d08c1))))) (q (q (q (q (w 0xa3444380bf115a 0x22c41a38731114a 0x26a23fec12d02b6 0xe7419e88b500d6) (w 0x22bc45387fd117e 0x22941468887017e 0x22c409683470e62 0x5a4498433d82b6)) (q (w 0x10544f589fd02d3 0x13fc707859b149a 0xea23feca3b088a 0x1ff445583a98692) (w 0x26141f888a7116e 0x22d4404897105e2 0x13fc60085f318b2 0x22fc4d18669115e))) (q (q (w 0xcf445985ad1812 0xa3444380bf115a 0x4b41a38731114a 0x21623fec15b1162) (w 0x17cc62c87fd0752 0x22fc27f89a31802 0xcf445985ad1812 0xa3444380bf115a)) (q (w 0x22c40968731114a 0xea61a388af02b6 0x183c45a860118b1 0x5c22588ab0022) (w 0x32c42308349069e 0x2f6c5e784670032 0x1d543cd86a90212 0xde445383a90dd6)))) (q (q (q (w 0x16b460488bf09fe 0x2fc456833d1166 0x1cc4452828d110e 0x22bc0ad88b1025a) (w 0xd240f14017868e 0x22cc00b806b1156 0x221c05f88ad067a 0x1cc4452812d051a)) (q (w 0x5e1a3815b1162 0x5e00b828f102d 0x2fe2808d0b1991 0x29bc3ce862914b1) (w 0x103454641e39992 0x7c0c981ac867b 0x438683f11796 0x1d9462d8059134e))) (q (q (w 0x14cc20783b50ec2 0x1c643c289cd19a6 0x1fcc26b84e50e92 0x34644df87f50fe2) (w 0x13fc2d1884f0be6 0x22bc23c88bf0cd2 0x22ac09688a7116e 0x22940ad88b1102e)) (q (w 0x2b6200fc5730e62 0x2f043cd85a31346 0x4b4456815b1162 0x22c400b84910a0e) (w 0x11e400f88bf02b6 0x103c1b08a4c803f 0x11140d6c4250327 0xeb41f884b7131e)))))) (q (q (q (q (q (w 0x229c45b866909fe 0x22940ad88b1025a 0x233a1a3c06b0e62 0x13d40768a0b067a) (w 0x22fc5ba85ff156a 0xa344438d5f068e 0x56c458881710a2 0xcf645785a31166)) (q (w 0xbb457c83ff110d 0x17fc55a839f1342 0x1cc4452812d16ea 0x11f42d1815b1162) (w 0xd1e00b8491115a 0x11f40ad8a651161 0x22c4283812d0cd2 0x18f41a388bf02b6))) (q (q (w 0x22fc39888a505ee 0x153419e863d068e 0x2b9c40b88ab003e 0xcf627081b6803f) (w 0xd1e1468685110d 0xde627b844514dd 0x269a1cfc7bb0acd 0x205c0ad88b11a12)) (q (w 0x7c45a8ae71156 0x229c45b8346803f 0x22c457388171156 0x22b439888a502b6) (w 0x5c00f88af0922 0xe243d0401f825a 0x56c4588017003e 0xcf200bc8bb025a)))) (q (q (q (w 0x18c186401f8cd2 0x56e2cf82ea825b 0xc360ec8a9719e1 0x14ca1a3c2230e3d) (w 0xd7c05f43a9881e 0xffe46e8b94875b 0x1732212c4d71371 0x147c5904405880a)) (q (w 0x173628f8dec88fb 0x2ffa169c2d3002d 0x245a386c5190a3e 0x12345934731955e) (w 0x1e8628088ce8eab 0x2d7a3fec2070f01 0x120449248178a46 0x2166141801690a3))) (q (q (w 0x23c243cc4a718c5 0xf46a14887818e 0x299416182b50416 0x33f461a80cd01be) (w 0x13fc536866915a6 0x299201ec4e1087e 0x229627f8c350c52 0x19e42908a1f13dd)) (q (w 0x19542908ccc914f 0x9f613e80169157 0x319a456c51d14e1 0xcac1d248af8b5e) (w 0xcae08080ff1202 0x278a1d2c51718e9 0x2f8437448b18942 0x18fc26882a908ca))))) (q (q (q (q (w 0x27410f42a98266 0x34d4396419d833a 0x1ba60178d9e843f 0x99a2e7c0d50b9d) (w 0x1fc436987850dae 0x16a236bcd190fea 0x1a7a2d4cddb1b9e 0x10b44d189cd1a6a)) (q (w 0x1b242d4873f0e8e 0x25fc06a80c70d8e 0x2494248893509fe 0x1a7e4ae88fb01b2) (w 0x1a7c48980a510a1 0x325c450828f1062 0x3400b8573051a 0x153423c89690b42))) (q (q (w 0x15ac6178112814b 0x3400b84791167 0x5245ac5a10a9a 0x1d7425a48b7946a) (w 0xca41aa834d0016 0x17942f181d9116e 0x2ff4294864d116a 0x16842a6884f0c02)) (q (w 0x3400b80d9020a 0x4cc36b883e916b 0x2c4415081650226 0x2a2c53e85d50ad6) (w 0x16d4637866709a2 0x12d41af82ed08ba 0x964629804d04f6 0x193445a81a1196e)))) (q (q (q (w 0x180423c85f30a52 0x1534427828d0576 0x5c06c81050b42 0x346448b42a1801a) (w 0x19243ef844b1346 0x19a43ae867d183e 0x1794089800b03b2 0x2b34235811b0baa)) (q (w 0x17cc32682a118a2 0xa343008bfd08f2 0x3642d0854d109e 0x22ca089c00d002e) (w 0x44c12d81d90bca 0x16842a68bfd08f2 0x44e006801701b2 0x44c43184910205))) (q (q (w 0x5c2d0864d01b2 0x30bc4194103801a 0x28b400b84ab0227 0x20cc61b8d188237) (w 0x168442785f3051e 0x5c15d854d08f2 0x5a150c4e1001a 0x40c00684790226)) (q (w 0x24da089c0a50a9a 0xa84089849f185e 0x153423c81030236 0x325c0068017014a) (w 0x14bc612879c814b 0x2941468e528207 0xa3c06c8818814b 0xa24463800d002e)))))))) (q (q (q (q (q (q (w 0x1fd437a8d7a8227 0x17cc24888c91a32 0x235c2d0884f1112 0x153423c88d9185a) (w 0x44c1478819192e 0xa24052828d118a 0x231c22588788227 0xbec40c8b6d01b2)) (q (w 0xa243008113051e 0x1534427800d002e 0x21aa052c0a50b42 0xd4c0054113892e) (w 0xa861ed89408237 0x250c17dc2bb1561 0x128c24888cb1252 0x11e4144800d002e))) (q (q (w 0xd4e72982a10a9a 0x268c6e8849f0805 0x24643348c1f0fbe 0x100e00b88cb1286) (w 0x268c5958a951065 0x18c460f87df130a 0x127e15d82670c56 0x86c5a68d7b1065)) (q (w 0x1cbc39a89a30de6 0x86c4d181c08437 0xc1a0e0c49f0e5e 0x5c0e089370cd2) (w 0x86e06c88c68383 0x5c0e083079032 0x127e33e84ce8383 0x12b425884970381)))) (q (q (q (w 0x2b342ea81650806 0xa24006864d18a2 0xa842a685a108f2 0x94a0e0c3531ca6) (w 0x1ffa129c56b0dd2 0x100e24b853b0c2a 0x163c0058273093d 0x1ffc5b282e7080e)) (q (w 0x15343268a3f0a86 0x127e002800d0b42 0x133e48b8ab1124d 0x208c4198b510fed) (w 0xc1c26780d9102a 0x5c15682e70292 0x231c069883885cf 0x188c1108a991032))) (q (q (w 0x199c33e811b0c02 0x34e00680170b42 0x9cc1df88c3160d 0x34c43082ab08aa) (w 0x11e424f82e70266 0x175461884b11ca6 0xd5c002800704b6 0x76406084030bc6)) (q (w 0x2ff400682530bca 0x125c2d084ad0ff6 0x2092060c64d0a9a 0x2464069c0d9051e) (w 0xa241a980c10267 0x5c72982a10382 0xa340528c95001a 0x3060b88902814b))))) (q (q (q (q (w 0x151a0b8ccd30799 0xafc39241c18862 0xaae06c891684a7 0x135c0d642e784d6) (w 0x19a456983f1131e 0x7f466a41ad89fe 0x2f04539879c86a7 0xfc628082bb09c2)) (q (w 0xc5c11482230881 0x1cd2201c50117a6 0x13844e34455940e 0x1cd43be87330f5e) (w 0x12c6278868e893f 0x2440ea862f1039 0x8ac32f84d71672 0x25e4539875914b6))) (q (q (w 0x5bc3a087431402 0x7343b241d580d6 0x41e063810700b2 0x133e28389d11489) (w 0x244a010c021002d 0x3b43d044d18bde 0x14ee4bb8a9a89e3 0x2a0448c458f8b3a)) (q (w 0x4ca2d0c5a301a6 0x4ce326890710de 0x18560358d2b1251 0x34cc23c8ab11285) (w 0x167430a87d70662 0xa8415d828f104a 0x24e40698919015a 0xe2405285a11252)))) (q (q (q (w 0x4ce72081a50266 0x2164099828d1129 0x30606089168267 0x38ca2d0c0d91045) (w 0xa3c13a80c1098e 0xa0c00b8c9f0b56 0x19342d18cf3014a 0xc1c17d85a0898f)) (q (w 0xa3c1418017098e 0x327c2d580c10512 0x29432685a319e6 0x16860cb82e6898f) (w 0x131c1ed4615802e 0x33cc1478c9f0c2a 0x4cc2d182830c9a 0x29406c80c0898f))) (q (q (w 0xa0c00b864d19e6 0x4cc2d585a30266 0x16ae2d18133193e 0x5c15d87d7153d) (w 0x209c2ce8a2d066e 0xbdc1468815014a 0xa0c3268cf3051e 0x185671f85a30266)) (q (w 0xf6a135cc9f04d5 0x33cc147826b0c2a 0x9ae2d181330c9a 0x1abc3588537181d) (w 0xe7423c85ff0c7a 0x32521cec5a30c9a 0xe74419826b1366 0x4ce099828f0b56)))))) (q (q (q (q (q (w 0x7440eb8cb51b0d 0xa24099816102be 0x4ce263864d0ae6 0x57e3f287ad14f1) (w 0xed45c9842d19c9 0x35406386c90d8e 0x13fc4bf8669131e 0x58615d8ad309ae)) (q (w 0x6bc297898f0849 0x19a427f8d1907c2 0x1f9c4e687df1346 0x2dfa0b0c1611b26) (w 0x24920d7c44112be 0xe7614f826b81b2 0x10960ac82ad1cbd 0x109400b447997fa))) (q (q (w 0x2ff46a48dd4884b 0x1c3c4fb8e33084a 0x1244183813301b2 0x5c1478289192a) (w 0x3522212c5a30506 0x20f4431847988f2 0x28b44fb892701a2 0x4cc1ce842510c6)) (q (w 0xa2464a8491060e 0x168c1418017051e 0x244c0cb8904873b 0x34423c883e884b) (w 0x27dc49b86c31046 0xa0c00b8133032e 0x1a7a23cc28f0b46 0xa3445080170ae6)))) (q (q (q (w 0x109423c88d7053e 0x168c32687fb0506 0xa241ce8c95051e 0x2b2425844c78266) (w 0x1ac26389690bfe 0x11e4450829f126a 0x19341ce87fb084a 0xa342d182830266)) (q (w 0x1684428429f851e 0x193414f886f0936 0xa3c64a8283002e 0x27ac2828440853f) (w 0x8ac27284d70122 0x280453987150f4e 0xaec37686f10dea 0xe762ce806b1262))) (q (q (w 0x16743bb85631a59 0x30f4672442580d6 0x17bc21287150e8a 0x24c406380d5073a) (w 0x2414212c59d00d6 0x1b0c06c891710de 0x224c49588e31096 0x4cc052864d0ae6)) (q (w 0xa0c00b829f051a 0x5bc2124479866a 0x246c46f88911206 0x124424d830701b2) (w 0x4cc052857308f2 0xa241478c95051a 0xcd41418017053e 0x18bc0af8688884b))))) (q (q (q (q (w 0xcdc24f865f0c56 0x126c15d881f0b3a 0x208c71f816f09c2 0x109440a88271a76) (w 0x32541468133014a 0xa0c00b829f051e 0x1d043ce840282bf 0xaec0b7881b184a)) (q (w 0x17cc3ac83f8884b 0x213c2078b390132 0x34cc39086c51ab2 0x16c1b386e30dca) (w 0x203407083310bb2 0x206c19d8a790aae 0x18bc0b7822b0b3a 0x139415d865f04a2))) (q (q (w 0x115c21284d709d2 0x11a42948389096a 0x294413882b1c7e 0x57c146828f102a) (w 0x168c1418017192a 0x335204cc133053e 0x368c5c6812d0446 0x1c64548860d101a)) (q (w 0x2643d987b112f2 0x109427284e909ae 0x20ac32f863104a2 0x5c71f82bb02de) (w 0x209c2ce829f0506 0x115c1468815014a 0x4cc2948389096a 0x3254147815f08d2)))) (q (q (q (w 0x27343a084028133 0x57c04c87351402 0x20ac14688151036 0x38fc15d8133051e) (w 0x26614f8283002e 0x38fc04c83f1135d 0x4cc0528815104e 0x32541468283002e)) (q (w 0x2660af829f051e 0x22244378161111d 0x226c44588971122 0xa34052864d0ae6) (w 0x57c04c80d90cd2 0xa0c00b8289053e 0x280411540e18266 0xd7c2068aa2825b))) (q (q (w 0x2ad450584b1151a 0x3b428085a30bfe 0x586099809902be 0x21bc48a839d0bdd) (w 0x249c47f896102de 0x3640b088a3129a 0xa0c00b80a50c9a 0x57c076829f051a)) (w 0x168c59a81330132 0x2c3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,15504023733),(8,119860593524871),(10,119860593524883),(11,1474612),(13,153933305790469),(14,10035389077813222031365),(15,572025878663045185),(16,8412152194057900466201),(18,515044718053547161499015979150),(20,16980385985),(27,6653437518339196800118881595760708),(28,1288081174635429895),(30,314474552821496187610827604021),(37,574474001627545014367587459225),(40,609136323133350497794323972231),(43,3800452665380647936007),(44,14647043593583743614985),(54,178283314408939000453610389508),(59,69218862422775455957721223),(60,7969714099905612619909),(66,24483625863555102978187268),(68,8707822583874506072197),(72,732891939054826197901163962393),(76,16711999512),(82,16711999717),(85,467994533489602041545992814728),(86,9335079439123485098071),(94,1139537164662710374),(95,436899747228860438),(96,9187505487084370067540),(97,945853788350210075),(105,1121519458960711733),(112,136904700846120),(113,9150584978438899777668),(122,136349710737540),(124,97020134275630486685777945),(129,37782510954696407897251876),(131,17614238560737193540185532362572111881),(137,1139547610023682263),(138,8080543201828881580189),(139,140202833830081),(141,1031444175261311109),(143,9408947485158948569250),(145,31435023117832309941911560),(149,14905446628856040898589),(150,1878069768050090020),(153,16711999584),(170,1842018981268332550),(171,572024229194113084),(172,572010483352567861),(173,1148544913941995682),(174,1139536611954278573),(175,16711999574),(176,136904700837953),(177,127558718431395),(180,37782769078483210838540293),(184,8052963448264860111174443603304473),(186,10773389486384832880644),(188,8449626716386238996613),(193,810742502202318980),(194,29319845655362830996938769),(195,1026915284316102788),(196,1026919682362613892),(200,1013428677374091409),(201,31435650401716857226207240),(203,1139537711398584407),(206,8781505959783715446919),(209,1035923583082487942),(212,9408947493957323702462),(213,11806389120873141706761),(214,95044101629427348802558061692242289887059723082342408),(215,303089136210452405755672227007810303390773115806384136),(219,572024229395660865),(221,139102516584605),(222,900803498021822473),(224,1013428677172789393),(226,17614096561584327188257083269163991089),(227,1148544911525945506),(230,436896997912944662),(231,881489780388058282715332812836),(233,16980074677),(234,3579439762829638192208754087988385202726838297),(236,102266259734690),(239,114861087508177387602190381),(240,114859759342597481028878381),(241,37782510954696409709330492),(242,74357719596934553157623974),(243,1144041864137384101),(245,29962188663334002545867735297581394841262658625554),(246,136903627808964),(251,138554371768461),(258,108210667240147478123126831),(262,16979255381),(263,631425288912419899384035377314),(264,105016045478050),(265,1540282755714834454),(266,9335174023512558469308),(268,139104060399804),(269,954868678414213145),(271,479138177808791629520348145696749822427164),(274,14610298719827592028177),(275,4990042280206309504225031604084886),(277,1387177408666705956),(278,63144820480369490933441471402446692412),(280,32038674262801896899411984),(281,32038895664264827327799312),(283,6004321182859828933574743132520453),(297,123617277219031559224901678),(300,1044962122311327879),(303,945858736420995219),(305,1121488671896674344),(306,8376949633909195151592244694401028),(309,1135023662651842585),(311,12101951365465422479368),(315,1139528367697362984),(316,972895731106521223),(318,1581108),(319,1040449725517078681),(328,71335183677961896652873934),(329,8194407948684185904626887257563172),(332,532378596029967665388034007048),(333,6653432566578965862610439078215684),(334,963856092365504565),(335,16711999612),(336,138555176222816),(337,139104865665236),(338,15385147559110341468186),(339,1108009767241474203),(340,621517536988747739073927684236),(341,963886874261626905),(344,1148557006959034525),(355,519972560299795235629690440237428496515116),(357,139101174349986),(359,1139514621721690274),(360,89464347903048400192700433),(361,139101174472756),(363,16980123821),(366,11806479192864413949969),(369,136904567431383),(370,1135012671898681519),(371,9335016388175724199989),(373,1148545463832027298),(380,1720444884026638383),(381,572025877991792693),(382,1148524020670759074),(383,106115691282594),(387,954868684319883317),(390,77077544414123639885365410),(396,1013428127551529120),(397,118209580458009),(399,80273342496835),(402,1540300898059345987),(404,887298196832829572),(405,574469468155712448458019496068),(406,950348591616016516),(407,124804368744580),(410,876630),(412,262470492295739760873408970758),(413,13134536697924534214661),(414,4686036011752366972993),(415,3099395317541934088198),(416,11953940565911115702276),(419,119687567144357779625836585),(421,117112082866309),(425,262470492369517729969126907943),(427,954875284611965060),(428,1026932878649892996),(429,1026937276696404100),(430,1026937276964839556),(437,262474421489161483201370275844),(439,12027736550504854511622),(440,8043748802220925706402),(442,563003285574426649),(444,436899747497435206),(447,1013428677710061774),(449,9408884439714115428528),(450,1035941177416278150),(451,1035945575865442438),(456,1121531562716569801),(460,123709353623705),(461,959382182841344197),(462,3133424859191332728320037192133794054908706841),(463,70617793114729892649027562768291143746),(464,89464348038143194538647559),(466,123709756727497),(468,1585320401457242185),(470,896269658335404054),(472,1513259508011958288),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,983009019209995691254668738564),(481,986377388634980484),(482,8302007728896847519828),(485,2515281262251981731508037960089628),(486,983009019209995691254937231378),(487,1148557009711014095),(492,123709555400911),(493,138555177050236),(496,14093884498192760496175),(503,106397573658627413702680644),(505,9335115446478148223133),(506,20937876489859058136833828505528745992),(507,1860056472475123774),(511,517285692445210994337682371364177278681104),(512,11275542568),(513,479170744280076426255796091080669873537065),(514,126457260597391),(517,9372085527155850346583),(525,106397868775004646683508752),(526,139103724937380),(527,89464237222577361335427080),(532,16912449588),(534,1445725305884565583),(544,58488567378209363114513462012817031212),(545,32039670540121858879045636),(551,9076811514592278274183),(553,1720444885033271343),(554,11400542751698107121737),(561,1121514519011147972),(565,75264081897717705106325636),(566,1148557008301678808),(569,1540278906820042759),(571,963856087936049177),(574,1148541614534811808),(575,122608969900183),(576,16912449621),(577,999917878962077846),(580,1013428127551529110),(591,765084727047605651275338293284),(600,77078208550965587410993249),(601,1265581320789745743),(603,4612235513111626752041),(608,1711436584253612092),(609,1040449724912705683),(612,846763051877277829),(613,1108012517295775942),(615,572010484359241776),(616,84634105432825289790136342),(617,1139534415682822360),(622,2535563671855190644014079054757892),(632,3579060207452598640665),(658,1148557007093473442),(661,1040453574143418569),(662,1585320401323032655),(668,77077581330133635544113314),(669,4381527875232728534000821707644969),(671,8302034751047320445073),(679,15436906723),(682,1148557005885292701),(684,4685864848026679713817),(686,117112082899145),(691,59485508650031222213458178638443257922),(698,140204712992930),(700,435579043897361968613270922097335309008913),(702,108202919607636519171989542),(704,31434469665959508711882760),(705,42374233867021091497122782124558704840),(706,89618586804285),(707,22065294554938933353062422),(708,125907840344240),(711,4381527875232617727435589883961385),(712,1148545463832068262),(713,136349642825757),(724,122113314269300151913193513),(729,4612140932571649646633),(730,1031444175731146949),(731,9408879935014238273736),(735,1148554809748234455),(736,9150634525732254580777),(737,69288118900976797830923147639467089926),(741,210015244607582),(742,140202833731744),(743,262470492037476332792856125446),(744,124825428261900238379884582),(745,1783483730917580844),(750,1639370194458083372),(751,1639378441399271468),(759,1261048030589820950),(760,1135037413527748780),(765,1648378493358686254),(766,53174799168554637821301394886822797337),(773,9408884439714182652111),(775,99135717629532080812924953),(776,1144045712428351662),(777,8227810873904600940604),(779,262470492037476332790977060868),(780,1139547610292166869),(787,13208422760010325221414),(793,13134568225872583925796),(794,9335183032362355490978),(797,1071984270166614182),(802,262470492295739762522475143174),(815,11363649245956354228265),(816,16712130773),(822,1711436584052031547),(831,76776087812551869449257115),(834,2535563673064374704558034179661849),(841,58337681351883070110957725),(850,4685968442362645954608),(852,1261055727171215367),(858,140203706269886),(859,30528070408617471045214230),(860,9408965508355497230498),(861,446467747392665424327541270107945043017732),(862,1134990677303271477),(863,1769950938648330244),(864,1787965337157812228),(865,136903559659584),(867,1823994134176776196),(868,1842008532686258180),(869,15385147564608570695757),(870,15385147558010427047996),(871,130870057188814055807459336),(872,1261030437330010129),(873,3547445),(874,1044962122512515238),(876,140204444410057),(878,572017632325673008),(879,3481873),(880,3547409),(883,25389877416327517323706372),(887,3449113),(889,3514649),(890,3547417),(893,3350811),(894,3547421),(895,3383583),(897,3547423),(898,3252517),(900,3252519),(901,4685936913317500362777),(902,9408852910117939150934),(903,1335320),(905,136903425425472),(906,3481897),(908,3547433),(909,1769972931565568044),(910,1724948480633724969),(911,1783483730447679532),(913,1819512527466643500),(914,1842030525603495980),(915,21103644591356310488466182758950354988),(916,12130544221903226470881691335905116169),(917,5679337158002905149120721946222617),(918,2515281262251981731506388558430236),(920,117661971955737),(923,15385147574504644943925),(924,1531274456948449348),(925,136354073288905),(926,80273342496875),(932,3547457),(933,3318085),(934,20605184110272661131733090320416555012),(935,3318097),(938,1013430327111753888),(940,3449161),(941,3481929),(944,14942340130748496445506),(945,62870636594536924620898437),(946,14610298737421724516418),(947,3318109),(948,981897982156013608),(949,1026900988382969956),(950,900800198816596040),(952,954843394345042004),(954,238048629997616),(955,89464237222577360865640456),(956,309521885785499995704404811836),(958,3514709),(960,4095636594410358423596),(962,3449175),(964,3514711),(966,864771401797632064),(967,1134987379439861884),(968,2211045119104011747347490360803356),(969,4612122915424361234461),(970,1143994578694602878),(972,963850593599782998),(977,5679337158002905117586178705793049),(978,1035908187637710950),(981,136904567431381),(983,3481957),(986,255046176679795866753950859272),(988,3449191),(989,3481959),(990,4685896368825488080947),(992,32947139744644019507281964),(998,684627416702812184),(999,1135012671898640540),(1000,1008886589873487968),(1001,123708548292761),(1002,107598382910851808959569961),(1003,126034354072493372836585513),(1004,38387232159456451411697686),(1005,1040455222470844551),(1006,1013427027636928646),(1008,1139538264443338916),(1009,136354073264332),(1013,1121524414547656776),(1014,1071984270032773325),(1020,1013431976445812881),(1022,4095636594410358407207),(1027,14362550358),(1028,14093884496543895789647),(1032,139101979811997),(1033,886464203882927368394676707396),(1035,1148554259388358860),(1037,548888),(1046,34714633589413080599290772618992969846256446783492),(1051,1148538315932352583),(1056,137455463973027),(1057,14648255077280830267396),(1060,2150098845719447346883893393563654),(1061,8412679160296561352741),(1062,1581096),(1064,16913170556),(1065,136904768757973),(1067,153937466564616),(1068,2039860),(1069,1032512118910716580204273737781),(1070,139103724429469),(1071,9076694405056497369223),(1074,1121520016233308313),(1076,16846069956),(1077,1139534415481471191),(1078,140204712960188),(1079,136905708183753),(1080,31434469665955660219686920),(1081,2398355975300804952081),(1082,99135643833552435346219033),(1083,1585406721173233756),(1085,4685909891720206098454),(1087,8032705751221024315005589015511069),(1088,2535563672762438451610998977085456),(1089,1139547610291798184),(1091,17614360195764928003636771264737255428),(1094,123709958062287),(1102,7969898749689559433361),(1106,4685909894469454905366),(1107,631415616657173125778357067908),(1108,140202833805519),(1109,1148538315999994006),(1110,1148541614467416226),(1111,1062975421241958576),(1112,123709353992393),(1116,12618144960200965808201),(1127,29319919473868719998050326),(1129,2150098845719447346883892655210500),(1134,14021056788617746849869),(1136,2398346974700297912356),(1138,628947897159993720095716720790),(1140,9076798001594171441302),(1142,4686035995257544884284),(1144,2150190453584585897409895756611588),(1145,1035941177416278183),(1146,1148557009710866622),(1148,136349240836228),(1150,1720444883154198590),(1159,1387154318989631524),(1168,31133566511758590756855849),(1176,37782769078483210838769672),(1182,122113314174702019414540329),(1187,89464348029149190027550728),(1192,262472305868950137102397882384),(1197,139103590449315),(1199,106397573658627413568462856),(1201,127008962699471),(1205,12618036868861838114889),(1206,139105000063037),(1207,194065480204296),(1208,1720444885033271358),(1209,851250155071479861),(1210,114860497212369227316109380),(1211,1032507282617047744532183425065),(1212,3416421),(1213,3468379737509561810952),(1214,436896997308571656),(1215,423386198627786759),(1216,1540284404713701401),(1217,9408812373322977894601),(1218,3383639),(1219,2810185),(1220,3416445),(1221,4612172460519632535612),(1222,4612235516962065334364),(1223,4612235513113774637133),(1224,140203236532443),(1225,981872690234278028),(1226,1265563178176782358),(1227,28412966863747914364272657),(1228,1540282755446104086),(1229,16846094549),(1230,65894242622850078675615876),(1231,17114833132),(1233,3383679),(1234,172884213733421723996520405304915589038133),(1236,2555893126203498307718973206241288),(1237,977386677893398592),(1238,119307279958088),(1239,119302649348120),(1240,9372062935482716618805),(1241,119303454654488),(1242,17114833084),(1244,274854729019115366590001463342),(1245,123709958062281),(1246,2892119),(1247,4686022494356415168604),(1248,210562987049040),(1249,140204444524760),(1250,1787975785739886598),(1252,3416405),(1253,8523427206229543993549),(1254,3514721),(1255,2892097),(1257,250083535267882063511752671273),(1258,8523368657784919367830),(1259,115465033918161135642271766),(1260,1139534415078727881),(1261,8449590689239293116622),(1262,62870636653085369849487502),(1263,14056914437307206746182),(1264,127008962699399),(1265,118761551667401),(1266,6653125571957956327228293180325929),(1267,136905774579798),(1268,16980418748),(1269,262470492037476332793191841836),(1270,9408965499556988289186),(1271,7933005284632488460420),(1272,11363757328498919055401),(1274,193520556802139),(1276,8377266591295115421459993787416598),(1277,1950081180317696017),(1279,105015844151461),(1280,3416373),(1281,16980222140),(1282,119307279974472),(1284,1071984270166769830),(1285,140200551743650),(1286,3137857),(1287,210560839303216),(1288,123314344747336099095494722),(1289,16980082797),(1290,3383655),(1291,4686035998008270356542),(1292,1139541563179573456),(1293,1010196854899879905402200621122),(1294,9298230997419579539653),(1296,15237582613719651172374),(1297,1607853794636169276),(1298,11363649258601207734313),(1299,1071984268623085677),(1300,12544240884268099321929),(1302,136903425425432),(1303,13134545706772720951337),(1304,120407060562067),(1305,8560320698775009566884),(1307,8560262140434176311432),(1308,1121531562716471497),(1309,12618144956902162448454),(1310,8043627195132965789829),(1311,76169410996188444139692172),(1312,1139514621251829917),(1313,3137879),(1314,175930383802416),(1316,31435650401713008532815880),(1317,31435650392705809278091272),(1318,31435650401713008532832264),(1319,5172623584951930333818784113606856),(1320,140204712845519),(1321,14429667475),(1322,14647975849154721423385),(1323,572010485097603134),(1325,3449129),(1326,4612235510914550038588),(1327,4612235510914415722556),(1328,13134635782615975370788),(1329,1823994134915129350),(1330,4686022487209388245054),(1331,572024229395562561),(1332,1126035161941164219),(1333,89464348029142593159110694),(1335,3579091739247999860806),(1336,140202632118434),(1337,126035128835757662777286697),(1338,1441220604597739537),(1339,1720444884026662977),(1340,107598124629397786098835497),(1341,193522570109020),(1343,1711437685778513980),(1344,136904768676053),(1345,3579091739246523301948),(1346,954878033323925636),(1347,2398355985748044693540),(1348,8781695134059420057773),(1349,4612235516959917588540),(1350,130857454665901),(1351,549711271869839665271319838870),(1352,3514697),(1353,1139536064413335652),(1354,1144030862040801305),(1355,1148555905367113890),(1356,4612235516959917514800),(1358,1071984268556165296),(1360,3579060203604106616857),(1361,3579091736498750930966),(1362,2695465),(1363,1148554259522642124),(1364,123709958062285),(1365,125908377215139),(1366,1540282755446259737),(1368,572025877991792700),(1369,851279847053607069),(1370,9408961001457939103841),(1371,31435023117833409453539336),(1372,846764701413154949),(1373,1585320400853246025),(1374,756683907134595081),(1375,936861435589664925),(1377,140204713115700),(1378,12544222866021097775177),(1379,572025878662783005),(1383,2629913),(1384,16644251712),(1385,4686035998008136097852),(1386,1148557009711120574),(1387,89464237222577360865640473),(1389,1126035161941188755),(1390,9076811516241478590614),(1391,3800466178931396591689),(1392,9076811514592278274198),(1393,1441187618913329169),(1394,945888953394594157173219557438),(1397,309517654545131344502293340220),(1398,136902620020788),(1399,118761685950660),(1400,123709554925713),(1401,257513593465923049908695498769),(1402,15237582618667453587521),(1403,139102718173372),(1404,130857454641328),(1405,89464347903039054343880729),(1406,38387232159450403762200638),(1407,12618144960200697258009),(1408,124825649627337670324174870),(1409,115758705980227952252215369),(1410,139650863194285),(1412,631419243840446821342454792354),(1413,9076811514592278274246),(1414,118761685827731),(1415,136353871487108),(1417,869298643609600157),(1419,314470321470415540720478142508),(1420,15089828501747556081668),(1421,122608030015634),(1422,139102919237789),(1425,1013428677844263072),(1426,123709555318944),(1427,1013430327178879136),(1428,31435650401709160040374280),(1430,139105000005820),(1431,139653010940109),(1432,9408911461310067622054),(1433,140204511650014),(1434,127558852305022),(1435,869299194304897169),(1437,16711852233),(1438,631418941461494533986939224198),(1439,99139185689483229163495449),(1440,8301827554674377588872),(1441,1842008535035224070),(1442,102266460979345),(1443,572025878663102524),(1444,4686022485558174400572),(1445,1035942826683719814),(1446,1720444885033214017),(1447,1004350550357254152),(1448,4686035992508765642769),(1449,1130533264211607716),(1450,139100369043618),(1452,1585336894333083677),(1453,6896281736338326593711902633959430),(1454,193520556793941),(1456,9335115478367810846884),(1457,38387896201692564689477661),(1459,1040455223679312073),(1460,1824004582758621190),(1461,136902083084312),(1464,14942159966418879168516),(1465,62871559003799854209179781),(1467,9408839394919600980130),(1468,3137817),(1469,1724930338490368022),(1470,1585335794821406800),(1471,122408425186410819356295234),(1473,118211795894473),(1474,14430150857),(1475,1720444884831576111),(1476,2150175607069564678944540112306220),(1480,136349911261209),(1481,14905541226988472623148),(1482,262470492148165809933201719312),(1483,139100368961693),(1484,9076798001594171465878),(1485,1589840494832894014),(1487,16711868629),(1488,1711436584052072507),(1489,14020088505352482988085),(1490,108211847831768195333365839),(1493,1117002668414541833),(1494,1148557008301629621),(1495,3579091739246523285552),(1496,140204712648866),(1497,1139547060535754837),(1498,31433842382079911780335624),(1499,126034354081518715711144013),(1500,140203236507838),(1501,5801467373239612149856074912153618),(1502,1013427027636887697),(1503,14430150852),(1504,1585335794821480533),(1505,125908511531141),(1506,16711868617),(1509,1441221708136063035),(1512,108312969494662),(1513,175930249584699),(1514,1769950940997296134),(1516,1585335794821341201),(1517,1585335794821480477),(1518,14094897809208564785231),(1519,6490680590218210865775342848057392),(1522,1585320401322893335),(1523,1139541561568633005),(1524,32040297616812779986280454),(1525,68725651284027),(1526,125908578640077),(1527,12618036865012607426579),(1528,269902968788186869195566759980),(1530,106115355779234),(1532,8560262142083443769477),(1533,14905446628855839596585),(1534,127558852821167),(1536,1720444885033402462),(1537,923341288442667153),(1538,1148555360443285679),(1539,17114833101),(1540,140204444549336),(1541,175926222905361),(1542,107599010100150317097787465),(1544,193520556695625),(1545,7424248318089640411994315257593902),(1546,13208337187768711651407),(1547,1148557009710989474),(1548,1441187618913361937),(1549,1148538315999994054),(1550,9408947490108965724358),(1551,14020088513050138124341),(1552,1585320401457192977),(1553,12986944728738600427537),(1554,15385147558008749203492),(1555,1035950524204638342),(1557,16980590821),(1559,572025878662881333),(1561,11363464594523139940357),(1564,8707908152267560771760),(1565,4612122919274464043068),(1566,262463238002884740209696759812),(1567,10367534088020646502422),(1568,37782510954696409709248534),(1569,14698586308),(1571,6493974569610265034833),(1572,136904633532480),(1573,193520556761168),(1574,1108012517094449353),(1575,436899747228958745),(1578,130857722839121),(1579,1148557008368713906),(1581,465523892125557326400555437718122614956036),(1583,12654934865557425012774),(1584,9335174014715659878487),(1586,15101255893),(1588,3579091739248268337174),(1589,563003285842878486),(1590,14020966716625669070893),(1591,9224480049372071608498),(1592,108211847827263496127111209),(1593,140202632265903),(1594,123709958054089),(1595,118761551634565),(1596,188022595969049),(1597,107598198429891477224464425),(1598,140202833731774),(1599,1787965337627713540),(1600,139104060186781),(1601,139104999710877),(1602,70126220946839223790018693),(1603,13134550210372281212969),(1604,9076770979996205965462),(1605,140204444418249),(1606,38386863116470442543939631),(1607,31433842382078812268707848),(1608,1585335794821341257),(1609,1441187619047546897),(1610,16711999704),(1613,1751958533525987372),(1614,136904768684247),(1615,136904768757975),(1617,16980025517),(1618,123709555343455),(1619,14430150809),(1620,16980271292),(1622,125908578640073),(1623,1148541614534877392),(1624,14497259667),(1625,1148541614736162970),(1628,2695489),(1629,123709958037705),(1630,693271812246254257468029861894),(1631,4685968444013859700798),(1632,62871706577752443885592712),(1633,7563957791726800871560),(1636,193520556802135),(1637,125908377215129),(1639,70126147096801536703266948),(1641,1540282755445891091),(1643,968378385436033174),(1644,17114833125),(1647,1441256895997812796),(1650,1441220604597878837),(1651,572025878327337020),(1652,1013427027637182621),(1653,572025878327336989),(1654,12618036865013211799574),(1655,136904567349461),(1657,1121531562716569813),(1658,887308094182588581),(1659,10331293683941938372633),(1663,129757941997617),(1664,15385147560759206117436),(1665,136904633532440),(1666,62870636662084321626095751),(1667,4612235510914549817373),(1668,3800466176181677662233),(1671,136349912072245),(1672,123709957972128),(1675,140204712976574),(1677,1585320401322975249),(1678,9076798001593970114583),(1680,123709488275652),(1681,125908377288905),(1682,14020088513049064382509),(1683,140204444393673),(1684,572010483352510493),(1686,49183545467200383874201322732220628996),(1689,15235457220),(1690,193520556818509),(1692,119311306506264),(1694,1010265461440143036158426333250),(1696,1071984268623061157),(1698,2150158270771006118245676664365097),(1699,38387453479834795660140561),(1700,139099899183261),(1702,122060287959187),(1703,954848888547090457),(1704,116558701961241),(1705,1002763471934451529142858489922),(1706,864795044384989340),(1709,1842018981268103174),(1710,117111478493317),(1712,107598124516805045628854313),(1715,63473212974271282552515532387802103852),(1718,6937173413731375992848760355668055),(1719,886468435344661454830715985993),(1721,257513593465923043311625748505),(1723,3468379739161849307161),(1725,1261055729318830105),(1726,15089914069593136472110),(1728,97020982960991158001016894),(1729,2150190453584401461496005454520324),(1730,16712007896),(1733,1585320400316342301),(1734,314474552969101674194794111049),(1738,732949363142068955020605325318),(1740,119687567144357779625852969),(1742,138001461330070),(1747,1148544912062988454),(1748,89466598545441380863647761),(1750,1013429776953188485),(1751,140203236565190),(1752,1148522370530853014),(1753,9408641212894684561472),(1754,119688268305299409180672066),(1755,792370484953813609180878397446),(1756,13135149190224514719780),(1758,140204511649982),(1759,940944446718610369150523506732),(1760,140204511576257),(1761,99135754523020228232028167),(1762,1139548710005153988),(1763,129757876101316),(1765,89766579484054497595400233),(1767,14905446628856040955950),(1768,1008905282778824789),(1769,75264709114047156185727048),(1770,98966516727893),(1771,1026904284635766837),(1773,1441221704109383721),(1774,2150158270771006118245676999983148),(1775,17114833069),(1776,9076843029336255266888),(1777,515044718533180521813973803150),(1778,1139538264443068584),(1780,900803494196871191),(1781,1044961022799651021),(1783,262463238002884740209226858500),(1785,139103590449321),(1787,1335348),(1788,136349912072277),(1790,4686035992509906690073),(1791,428359293447726618612752400430),(1792,1824030971037630470),(1793,1384500),(1794,1441187617906696221),(1795,436899747228958742),(1798,262463238002875734110222098438),(1799,12618036868861837647879),(1802,123709957578897),(1805,1873567272363810881),(1806,76775939693587300212023321),(1807,9150598490336890831049),(1809,1117012568047149199),(1810,4686035992510108016665),(1811,228704928890967),(1812,5756068766866458976280),(1813,17614096554156082120668583234478899241),(1815,262472608211103519599787155462),(1816,1148557009844944998),(1817,1143997876692230197),(1819,1044961022799544357),(1820,16980590653),(1823,16710631448),(1825,136902083084340),(1826,67405252188283597323616392),(1829,1121531562515243209),(1830,16710983744),(1831,16980336828),(1833,139104932896936),(1834,1441291535378817084),(1839,16980402364),(1841,15638257736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e41af8aa11189 0x22242ff8ab50962 0x168c59a816111b2 0xa2464a828d0266) (w 0x323a0b0c09902be 0x167435b897d06a6 0x26ac0b7898f00d6 0x38463588cd11a2)) (q (w 0x5843348c2f01b2 0x57c04c850101da 0x5c64a8289053e 0x26609980a50506) (w 0x296300837d1411 0x3866728a0d12e1 0x2752099cc2f1061 0xa3c419415f8656))) (q (q (w 0x9460fa85f082c3 0x42c03c806f0659 0x1e627b821280df 0x1bcc4c4874703c1) (w 0x307a0f0c2bf0dda 0x9a434b421394c2 0x9a633a844b18de 0x2672141cdad17f1)) (q (w 0x5240e0429f8016 0xa7e008829e8383 0xcae27b84d918d1 0xd4e25384911209) (w 0xd4c481849b122d 0xdf65cd852e86a7 0x84a1f8c5f9197d 0x1ccc36987af0fd2)))) (q (q (q (w 0x162109c2bb04ce 0x4221fcc109018e 0x160c35a405980b2 0x147424b864b0d66) (w 0x11e63348a98884b 0x2c2a248cc091145 0x36442c449b8c9e 0x9da25ac8150963)) (q (w 0x1fcc5a683db18c2 0x22642348aff0f12 0x330213bc88f0132 0x12ea1edc1470492) (w 0x1502263c4610aba 0x17cc51345378a32 0x1576260822c8a73 0x371a1c1c5a50705))) (q (q (w 0x20522b1c5e10b6a 0x98c4484583851e 0x349c447426390b2 0x168e26b83788b43) (w 0x293a2d5c4fd0751 0x98a2f8c3bf0a42 0x41c4bd4263973e 0x19ac26b8a5c820f)) (q (w 0x40c0ee85d28bf3 0x271415d8a83175e 0x138421f8e0701e6 0xdac08385a083bb) (w 0x226444d888b09ca 0x35406385f90132 0x41e14488890576 0x3b40838c3b189d))))) (q (q (q (q (w 0x14040ee88910576 0x30bc451888b1136 0x21642c182891112 0x41e45082631126) (w 0x262a0eec9c91589 0x5a20bc5d7082e 0x5ec00b42db85b6 0x9b6136801682f7)) (q (w 0x5a140c281002d 0x95c00b425584aa 0xb36166801684af 0x5a0bec17d002d) (w 0x98414a41818302 0x60e1308182852b 0x5a0c4c2610311 0x2acc00b42df85be))) (q (q (w 0xb3e16780168b43 0xb92300c2611105 0x98466742e584c2 0x185665180168c1b) (w 0x5a326cb1d002d 0x98467a41bb8376 0x1a3e1308d548cfb 0x374234fcb97002d)) (q (w 0x9846ea46c584c2 0x1b8e5d680168daf 0x5a205c2610815 0x2d5400b41d383a6) (w 0x11ae130846a8dcb 0x65a18dc2610635 0x98451f419784c2 0x36006801684c3)))) (q (q (q (w 0x5a0aec15d002d 0x26448e401784d2 0xd141f142699246 0x371459646e9811a) (w 0x198433247218b5a 0x95c166826c8cc3 0x2c9c70f854684af 0x276a166c319092a)) (q (w 0x23a218cc48d0892 0xacc12947358caa 0x1d7628c8e1484a7 0x1d0c4c286ef02e1) (w 0x38145c941718e7e 0x1d843b281710626 0x1e8627384d909fe 0x38145c986a914c5))) (q (q (w 0x1e8421684b30626 0x2d6469a82c68f43 0x1bd425989a30f4e 0x1eb66ed8e050dd6) (w 0x2e541768c711c61 0xab41c48ae30626 0x33644da8949015a 0xa8c0d288f712b2)) (q (w 0x14cc69a84d908d2 0x259c5ed89650a5e 0x1bd43d68a150f4e 0x25640b883cd0dd6) (w 0x341a0b8c0c511ee 0x19a46b347ad8c52 0x19e429086ae8fbf 0x135c5f846af8caa)))))) (q (q (q (q (q (w 0x1a24343880909ca 0x34d43b247fb8cd2 0x12023ffc0d50d82 0x1c64696420d841a) (w 0xfbc5ae8e2a8903 0x1d043ab879d062a 0x178c2d7856887df 0x56449b480d868a)) (q (w 0xe84552829a903b 0x166c3a586c706d2 0xa4c07c474b80d6 0x354063874b0b52) (w 0x26243fd40f98b36 0xa4e39f87411346 0x1a2460f83d50bb9 0x27340d743d58576))) (q (q (w 0xf543f287e70eb2 0x16a45e587250f8e 0x3e40b382931bb6 0x166c15d866900d6) (w 0x6be4b9821481f3 0xa4e15d885b1a01 0xc4c6ed8e050e4d 0xcb4210807687ab)) (q (w 0x2aac226829f0c1a 0xa7a03bc5af0692 0x9ea344c44d0896 0x10e1d380450086) (w 0x15c2022c04d10bd 0x6a2026c5e502fa 0x112c03b41a98c6e 0x26fc29c898c80ef)))) (q (q (q (w 0x11402145398cd2 0x49609287a08087 0x28cc31bc3491a65 0x9f446a47278b5e) (w 0x10843448d228e97 0x282c70e442b8856 0x10f422688f90086 0xe244d78d230c72)) (q (w 0x24cc215825508ae 0x1c9c0c084a7091e 0xd242d78cad009a 0x32b4253874b1556) (w 0x13628089328087 0x25942f086370ad1 0x129c2d783490086 0x31c7004043995a))) (q (q (w 0x1c8c0c189851c1e 0x9143cd820b0f02 0x29944df82b50586 0x23dc56985390a5e) (w 0x1cec27f866912b2 0x1a22105c7e307ca 0xd246918d33101a 0x1dc0bc82948857)) (q (w 0xd246918d33101a 0x32b402184a71996 0x5e66f98de480ef 0x348a142c28500ed) (w 0x10c1a485af0c1a 0x31c1e04539850a 0x13943c587650dea 0x259c1058a3b09ae))))) (q (q (q (q (w 0xe9c1af8c27023e 0x20341f28421189a 0x10ac31c843d0896 0x5fc0138d231a66) (w 0x227c29c80050032 0x1dc0bc8965050a 0x26bc2d783491556 0x256447b84570712)) (q (w 0x129c49984a1127e 0x660218cad091e 0x16bc00c8d331465 0x1aa45a140198692) (w 0x1bc438a83a08087 0x275a03bc0430d92 0x47e4d1898509fe 0x5e616d817b04d9))) (q (q (w 0x4220bdc17d04d9 0x98c44f417f98fe 0x2adc2ca84908417 0x10ec1b28abd04ee) (w 0x32ec29e888f081a 0x222404c889901da 0x128c10588930512 0x98e44f8583113e)) (q (w 0x2b213bc64b182d 0x82c4498e5310de 0x227c1318895020e 0x227a131c89f0ca2) (w 0x2cec05642859ca6 0x82c44982850693 0x70455e4285913e 0x223c06883f5106a)))) (q (q (q (w 0x26444c888b0b72 0x128c42c88971142 0x1da434d865119e6 0x2254076851f0a32) (w 0x98c44f8285020e 0x100440a820b1126 0x98c55888a284c7 0xa2444488590576)) (q (w 0xa14450820b1126 0x1eac44a420b913e 0x82c44f8285020e 0x82e3288e4a820f) (w 0x224444f84010969 0x113c1c24107820e 0x98e32784970936 0xa161998415071d))) (q (q (w 0x7f65c381fd0c4d 0x98a1e0c1c517bd 0x1572131c099077e 0x3092200c3e90576) (w 0xaec5d18d010aa6 0x1a62210c98909c2 0xe64151442b85be 0x124628b87e2889f)) (q (w 0x126e6a886d71041 0xedc012809f03b1 0x27e26c8378804b 0x1fe03f80810159) (w 0xde606a86c70b51 0x41a25ac4950a7d 0x30445c444d99c06 0x1a443844418882))))))) (q (q (q (q (q (q (w 0x27244c489748a33 0x14e62ce89768a3f 0x14fe21f82bb1349 0x154e2f085ad16c1) (w 0x201c42c8cf305cd 0x64414e42e78ca2 0x107c11788050876 0x2bdc15689770e22)) (q (w 0x1cc403584a310b2 0x16b42dc892b120a 0x41c46482e70b2a 0x201c411828d0052) (w 0x219c2aa881c8323 0x16b401080d1107e 0x64449488071046 0xb9c4da881c85cf))) (q (q (w 0x16b40c889290042 0x1dda173c8071046 0x1ecc38c80d5110e 0xadc34c85d50aae) (w 0x1ac17382ad055e 0x84482854b1096 0x16542d685b91256 0x26449688e3125e)) (q (w 0x208c0d281911252 0x79c33e4191900e 0x26443685530e42 0x16a41d08b7085cf) (w 0x155c3d987490e32 0x26d434c89370baa 0x212c2a5859901aa 0x238c49782e71256)))) (q (q (q (w 0x6444118099125a 0xde2173c807034a 0x15763a487190742 0x15743d981cf145d) (w 0x24ac4258555126e 0x245c1a9859b0c02 0x24bc06c80c7053a 0x264496886711c6)) (q (w 0x6940c88d851046 0x64642c82e7100e 0x6440e7c28d020d 0xa2c08341918d86) (w 0xfe01f83928517 0x2dec351429d80b6 0x916122810685cf 0x3de07b80fb11f1))) (q (q (w 0x248a07dc5011231 0x16ec0834353945a 0x16dc0e38a9c8b07 0x16ee2cf8daf0bfe) (w 0x148c305863d1665 0xbc411487248c03 0x376c6be8313062e 0x183612081f88c17)) (q (w 0x1d92215c5e90855 0x2f1443e46278a1a 0xb8c47c46378652 0x18e4632835a8c73) (w 0xa3443e46378c6e 0x1d5a33ec0ad0c73 0x165c307858512ee 0x1e9442a8859020e))))) (q (q (q (q (w 0xa24251828d0e1e 0x1dac198887d0132 0xd3c3b6867d0f1e 0xca431b87990686) (w 0x161614488f88687 0x128443e85b91b09 0x1eac194834306b2 0x33ca1a1c32910fa)) (q (w 0xd5a33ec5ad0c96 0x21f42d681630416 0xeaa0b1c3290686 0xe1c2a3824b0152) (w 0xf74144828d0c4a 0x10d425685b9076e 0x2640b1835b06ba 0x72c31b834310fa))) (q (q (w 0x1c3a054c32903a2 0x23e43b883290962 0x72e26085f882c7 0x1e6443e8b9f02c5) (w 0x16640e741d18652 0xd7638783288687 0x28bc063855d0f65 0x1e943ca885902de)) (q (w 0x21f404c84a71916 0xc7c39e858510aa 0x58c3b583290662 0x28bc42c416386ba) (w 0x1e94307875712f2 0x7443b583310132 0x58c3b688f906ba 0x58e194887d039e)))) (q (q (q (w 0x1dac04c83430f49 0x1dc20b1c8f902c6 0x1cdc3ab41d18962 0x1e64420860f0cce) (w 0x22146048a8108ba 0xa24328885501f2 0x1f44198831f0e7a 0x1e9438785510152)) (q (w 0x17543f0878f0132 0x2f4419785ad0ad6 0xca4555876d08ae 0x2164146810702c6) (w 0x23e4194870f03a2 0x2a40f688f88153 0x2b459d887c81f3 0x3e4054895b0f32))) (q (q (w 0x1c3c06c8df6815b 0x18e43c780ad0ee2 0x3e614788f8815b 0xf0c1de828f0fc5) (w 0x1f8a0b1c0ad0772 0xef41e183b910b2 0x11ac1a441d1815a 0xcbc3f181d1051a)) (q (w 0xee41e183bd0152 0x23e20e8c78f015a 0xcb40e8879908c6 0x41a056c0a9015a) (w 0x3643b841d18b7a 0x58c3e680ad051b 0x5414f40ad90b2 0xa7e28e870c82c7)))))) (q (q (q (q (q (w 0x272a08ac1d70229 0x19542f841d7876e 0xd0e21983da8653 0x832181c3031809) (w 0x167404843499782 0xd761ba820c8123 0x26e21bac5c50f81 0x17145f843878b8e)) (q (w 0xee624e889c8757 0x7f20c9c4fd0325 0x138444041fd8406 0xf601e820c877b) (w 0x41a037c14300dd 0x8fc083423d847a 0xf0e2d88106847f 0x41a1edc5a7020d))) (q (q (w 0x8d40834247848e 0x1c60388106846b 0x41a0dcc1b9020d 0x66c0834195832a) (w 0x5de0bb81068337 0x68a083c199020d 0x6940c34199834a 0x60e0d28182830f)) (q (w 0x92a0c4c1a50311 0x69404141a3834a 0x6960d282948107 0x6b20f5c5c703d5) (w 0x2b447c41ad8b3a 0x92e26b89f4815b 0x7c40c142958eca 0x307222ec5690ada)))) (q (q (q (w 0x16c46944638ca6 0x12c62c2878c88d7 0x130607c80d90f99 0x7b222ec5ad08b9) (w 0x7b626087710152 0x107c115803b1059 0x1ac0b78ad70122 0x13064e68c108077)) (q (w 0x6d40d881df0465 0x7b60f688f883bf 0x23e2119c0a908cd 0x84a119c2330946) (w 0x64c1da8d830bae 0x1ac2d189310f6a 0x1664063807706ca 0xde203bc16f01aa))) (q (q (w 0x1e543a086ed0d52 0x1db42538c8b12ee 0x1dac2cc8077018e 0x2643d281cf08ba) (w 0xcbc054873d063e 0x3e43e681ed0f32 0x8cc3e884b10576 0x1f3414688f9015a)) (q (w 0x216447c407781f2 0x5245a0407780ee 0x192c51c88508153 0x1bd426881ce815b) (w 0x244c1b289810f16 0x2b615080ed015a 0x4f447e81210795 0x1e2c3c487030fe6))))) (q (q (q (q (w 0x257447d8aff039a 0x2644aa8501041a 0x3b417b88a510f6 0x1fd447e40f98542) (w 0x1f6406383cb0aba 0x252c2a5816f0b32 0x21640e78d290032 0x21ec45280f91226)) (q (w 0x235c056896905ee 0x3b4106895d11f6 0x2644aa82a110a2 0x2b648982890b72) (w 0x256207cc64102f1 0x19d464141219c9a 0x7b604c8d0282f3 0x84e11f823503b1))) (q (q (w 0x1f541568a1312c9 0x24fc4bc87d70842 0x3772119c59d066e 0x167419b83ef1822) (w 0x29aa11ac9590f3a 0xa362ce877708d6 0xabc15b84d50469 0xabc15b8234863f)) (q (w 0x1ebc2ef87d4846b 0xc7c11a87390ef6 0xadc15d859d066e 0xda11ac9c50f86) (w 0x1d4c11a83af082a 0x1d5c2ce833702aa 0xadc388828d11e2 0x37c4ac80cd055e)))) (q (q (q (w 0x2564157828d053a 0x37c066859d066e 0x6c211ac7570e22 0x1d5c388805b007e) (w 0x284422a8266807f 0x10541f3824f0886 0x107c1cb839317f6 0x5542ce816f066e)) (q (w 0xa7606680df0d8e 0x1f541b783af0bbd 0x1ccc24f87af18f6 0xcdc0e1824f04ce) (w 0x36da0e1c59d02de 0x1afc383874106c6 0x70c14686c717f6 0x27143e181550ea6))) (q (q (w 0xcdc0b7859d007e 0x33406f8711046a 0x70e082881b12b2 0x1dec399890f1451) (w 0x284401b8a2f0f5e 0x5543a9838d0386 0x5bc2ce803f053a 0x1c443ab8235066e)) (q (w 0xde082881b12b2 0x1b4c3d78d6104cd 0x284422d877f0ef6 0xe3c142840f0886) (w 0x8d401f8155006e 0x2564082881b0eae 0x37c2ce816f066e 0x248c50280378466)))))))) (q (q (q (q (q (q (q (w 0x126449f81051a72 0x28145474155900e 0xedc234887d1222 0x13845d141c3877e) (w 0x24cc1b28aac8467 0x146c24842359222 0xa7606c8922851b 0xd44232431f970a)) (q (w 0xd46491832f8892 0x54008800b00ed 0x4624b85408017 0x75a00ac49707b1) (w 0x34cc148436f8776 0xedc2ca85e30523 0x18921c6c34f0776 0x1ad2122c2450786))) (q (q (w 0x259c27a85f305fa 0x3b457f8aad1602 0xbf64c2836510fa 0x91621785e30489) (w 0xe5e015818304f9 0xe5e1cb8d330add 0x23c42380d104f9 0x91421783e3072e)) (q (w 0x128c1a784a5105e 0x1bd467b42458bc6 0x1b243a8829b0ebe 0xcb401880cf018a) (w 0x154422b8465089a 0xd9447b887d071a 0x2444252882f00d6 0x348449989530942)))) (q (q (q (w 0x23442384a3069e 0x128c1a7808907c6 0x8c35d40898862 0x2fbc57d81b5031e) (w 0x1ac1b2878514b6 0x222011c7590c1e 0x3b464740898bc6 0xaec12a826d02ca)) (q (w 0x2b8c1568a0312ca 0x8bc0118743045e 0x115c03580891016 0x20bc47b838d0aa2) (w 0x34844998953094a 0x23542508911069e 0xa42044c4a3048a 0xeec1db85e30786))) (q (q (w 0x2c2044c089069e 0x222122c0b50082 0xac0c1408986de 0x178c2b783e303de) (w 0x44403b402b885e 0x6860cf81a103b2 0x210c0008063046d 0x229c60d40018e12)) (q (w 0x44412f406398ee 0x7be1aa8aee8223 0x8de1a285af146d 0x11ca12fca0f0d41) (w 0xd942cd818f18be 0xa6e147893e8523 0x288c2ec81730aad 0x383a0b9c2c30bb2))))) (q (q (q (q (w 0x12f4241434589fe 0x1ada1b7c3850e6a 0xb415443858316 0x2f9c0d18620805b) (w 0x170410942a98c22 0x60a109c61b0c42 0x8fc312438d805e 0x2fb21cbc3c30bca)) (q (w 0x167c3f643bf894a 0x83e546820e87c7 0x2a1f7c14b0d25 0x17ac31044318846) (w 0xd3c0154443885e 0x2be42e0802b8c7a 0x1176592800a88ab 0x1172235cb230015))) (q (q (w 0x11762468b230eaa 0x5dc045823d03f1 0x17b40bb856a83f3 0x120e207852c847b) (w 0x2a152c4fb0549 0x179c00544919552 0x240078076893f 0x147460b40098026)) (q (w 0xa4418400f8caa 0x129e60587228027 0x1a6429085e914e1 0xac42aa8a510016) (w 0x31d2258c8310563 0x17b40fc44bd8a3a 0xa6e14d882483f3 0x2a268c42f0015)))) (q (q (q (w 0x13ee2ff86af0c02 0x294460386af0015 0x14b62398dee89fb 0x5ea2abc1431805) (w 0x3244220417b85b6 0x2aec60887608883 0x27142e9456b96ba 0xdd61e983748adb)) (q (w 0x13844c48dbf1a01 0x63e0c7856c87a7 0x36f41c185a5041d 0xce2107c4350bfe) (w 0x134c248438380b6 0x124628e8655079e 0x31f435986790015 0xdd2269c51d0caa))) (q (q (w 0x13841198d011742 0x19b2119c2bb1312 0x181c1674375856a 0x22ba27ec86d09fa) (w 0x70414f456d8bca 0x2a14fc1490a8a 0xf8e2ff899107c6 0x1ca22b7c3e513d5)) (q (w 0x195460b458580ce 0x16c61f2800a8b4f 0x181412d88f319ad 0x16f600486b913da) (w 0x16f46ce8195152d 0x16d45df41958012 0x17160a18cc28b7b 0x43a2ecc19b0b21)))))) (q (q (q (q (q (w 0x2ee0a0813f0176 0xed209fc2d9166d 0x177e27c84150c16 0xe0e1c783830729) (w 0xbe658b82f913d5 0x17b60e7828b105d 0xadc50185b113d5 0xab41578e4f055a)) (q (w 0x5640048d4903f6 0x80438180ba8b63 0x17dc17c86a50fea 0x1bec28380bb837e) (w 0x103c2fa8cbe8403 0x7e41f945f18a06 0x7e600489490bc2 0x2e92300c0d90bd9))) (q (q (w 0x1e9c3df87f517ba 0xfcc31e823c8c37 0x29044a485e10d2e 0x301c40b423d8012) (w 0x18960048655182e 0xadc6be8b9307e1 0x103c3cb876702b2 0x256439684f30a06)) (q (w 0xabc11843f191ee 0xc4c18a8c21056e 0x1fd43f98749139a 0xa6231bc4f911fa) (w 0x24444058bab0832 0x1ee410281f88533 0x1fd43f881fb0e92 0x7e64ac88fd0c6e)))) (q (q (q (w 0x19dc30183091b39 0xd444b6861f161e 0x2943f185e70866 0x7e44a983db0336) (w 0x91c17b8159055a 0x259c25f84f90532 0x20bc488830b0c4a 0x8c20fcc923194e)) (q (w 0xadc15780a30bee 0x5642678299197e 0x20bc17b89590a0e 0x248c3128967194e) (w 0x81610187808147 0x133c65f82b7055e 0x8c628382f702b2 0xfc41d784150146))) (q (q (w 0x474340891103f2 0x28e300862512ce 0x564533866712d9 0x259c2cb89490bc2) (w 0xebc20a82310c4a 0x2e14051891112ce 0x7e630089230c4a 0x8f40fd82f70c6d)) (q (w 0x24444b389590b2e 0x8c62ca8625170a 0x25b431a8b051b39 0x244b3830b02b2) (w 0x1f8c2f38351161e 0x8c44a9819b014a 0x16540fc83f1097e 0x259c5c289110146))))) (q (q (q (q (w 0x248c08e86810c4a 0x259a051c1cf0c02 0x28c42386251a52 0x9dc290849e8147) (w 0x2960048a51133e 0x3272051c1cf0145 0x1ab410941f98b06 0x2872109c009060a)) (q (w 0x2b6c66b86ab0372 0x33920dcc65504ba 0x174c6088231939e 0x76c06386c10eca) (w 0x27412d81d901aa 0x1c408380af1b62 0x84c0dc80770062 0x153c2cb8299048e))) (q (q (w 0xf741eb83df1292 0x23dc4ac8bbf0b7a 0x13d4488895312ca 0x242918521102e) (w 0x1c640b847b065e 0x1d941fc80d518fd 0x1d1c37789cd1822 0x37fa04ecce50e86)) (q (w 0x1cd41b7819507ca 0x19541388648815f 0x5cc2b787e2820f 0x2bc08386670cf2) (w 0x25242a7854b0b2e 0x25640028bc3065e 0x24444a9844911ee 0x13c6ce86b2820f)))) (q (q (q (w 0x41c5878735015e 0x27417682f305de 0x23dc4ac852900e2 0x195449184d709ca) (w 0x13842f68911020a 0x112423080a312ca 0x259427089671246 0x278c3f1404f8146)) (q (w 0x1124247898300c6 0x11fc66b40638012 0x16442c6863b0352 0x256404e82ed0336) (w 0xf6c488865511ee 0x17b4031804f0bfe 0x248c26b84e512ce 0x2594274884709c2))) (q (q (w 0x28c4b28c2f0146 0x8044f5404f839e 0xadc15785f11422 0x137c26a815905ee) (w 0x233c06a8c3c80e3 0xbcc4f5840f0a0a 0x692051c09d05de 0x1f8a057c30b020a)) (q (w 0x24c2083c96303ae 0x34e4230417382ce 0x248c2248469015e 0x1ac0b980a2815f) (w 0x247c46f89030b36 0x135c0578b9f04d2 0x65602784e109ca 0x2e7c61786d9124d))))))) (q (q (q (q (q (q (w 0x1384057819509c2 0x2e7c1a94195809e 0x13c27080af032a 0x1d9c5fd84ce815f) (w 0x65639684f3081e 0x105465f8205099d 0x35ca0d2c2f7075e 0x6a617b86dd0ffa)) (q (w 0x1c6438180391b29 0x29dc01cc7070fea 0x6a411182050e36 0x25644a4859d02de) (w 0xadc17b891100d6 0x41c4b38159055e 0x12fc262862512a6 0xabc0d281950766))) (q (q (w 0x23dc4ac8159056e 0x13d4312896708ae 0x13c48880af12ca 0x167408389488373) (w 0x6e65c281b883af 0x19640578c1712c9 0x80600489530372 0x1c6c53b816f0071)) (q (w 0x41c11182051292 0x12fc26281d70352 0xabc0d281950766 0x141c0ac82f7056e) (w 0x2564057820112ce 0x2444035845711ee 0x13c4a981b90a56 0xf2c1e88a488073)))) (q (q (q (w 0x1d241bc4195832a 0x1fd407580e7034b 0x19bc26288fd05ce 0xbdc15785f1032a) (w 0x39e2cd806b02b2 0x256427a862512ce 0x2bc4b2845711ee 0x65601c804f1222)) (q (w 0x2405785a712c9 0x39e28380e68353 0x24440ca81a912ce 0x2bc47b8959009e) (w 0x3445c2803908ae 0x65600482b08073 0x248a01cc0390539 0x6a601c882f194e))) (q (q (w 0xde2948469006d 0x8bc36e41b99222 0x37ac6a0880b0be6 0xd5c0c182ad0aae) (w 0x371c4b3802f02b2 0x10742cf8cd90bc2 0x25940dc89490a9a 0x32a413f41b988ae)) (q (w 0x6544b38159055a 0x2bc4b2804f0372 0x138c4238039105e 0x259a0dcc9530352) (w 0x23dc4ac80710562 0x138c42380af12ca 0x1c600481b90352 0x202c26480f70771))))) (q (q (q (q (w 0xabc58b86dd045e 0x23dc0ac82ad056e 0x1c4488819512ce 0x20bc0578965009e) (w 0x211c26f84d50072 0xe60dc81a909c6 0x135427185b11089 0x255c4a784df11de)) (q (w 0x2e7c1348099014a 0xe404c80af12aa 0x2494052892680e3 0x39c41040f7973e) (w 0x240c46f891f023a 0x39c0828a2c81cf 0x39e5cf8bc501ee 0x18f43f0838d0ad1))) (q (q (w 0x2e7c41040f79856 0x2bc07380388353 0x3272073c071009e 0x353c41041b98b5a) (w 0x39c14781d7973e 0x178407b40e78072 0x7246eb80f78b5a 0x72635e80091a92)) (q (w 0x2a4401f88131c5d 0x1ea43d88979142a 0x116440d881f145e 0x16640b7833501b2) (w 0x7242348bc50a96 0xa3c36b403f851e 0xe403880e7007e 0x24ea01cc04f015e)))) (q (q (q (w 0xe94131403f817a 0x1c543a28a44809f 0x32bc03281b5124e 0x10bc0e08803045e) (w 0x5bc2cc804f0016 0xb8c24b80151236 0x2e7c13489191042 0x2be02784d080e3)) (q (w 0x246405ec01510ca 0x1c40e740e7973e 0x20ca038c03901ce 0x1fdc0b78af305ee) (w 0x219406c881f104e 0x280c21781c1055a 0x19940fc800b0b2a 0xb8c24b80150226))) (q (q (w 0x193c5e280a501a6 0x1c2069c0710072 0x39e14780390d8a 0x13d415d866902ad) (w 0x10bc657853d1c66 0x125c00a804f0016 0x1c401c80d30542 0x13e07380bd01ce)) (q (w 0x7643088b450885 0x1a4434782a90cee 0x2c2f3842f1406 0x44c0528099002a) (w 0x223405740158012 0x1c624b851d0a7a 0xa3c02786d703ad 0x2be6328922809f)))))) (q (q (q (q (q (w 0x2f60278039127e 0x2f4069c0d9105d 0x10bc14640bd809e 0x12640a285470a82) (w 0xe449f80bd01cf 0xf6400540bd809e 0x2ba089caa910d6 0x24fc05e884701ba)) (q (w 0xca201cc039009e 0x10d4217800b1322 0x231a027ccaf1152 0xe414480bd973e) (w 0x115c1448306836b 0x72601c81b5836a 0xea0ebc0d91231 0x1c6436989791312))) (q (q (w 0x1e9c3ce80d5018e 0xee20c8c21119e 0x7e61b183690b9d 0x80646a82d913d1) (w 0xff41fd8d1d0bdd 0x17043d986230dea 0x792102c5730c66 0x1824102895310ba)) (q (w 0xb2c4088bf50fc6 0x397c0bc865d0892 0x19dc64085d505b2 0x25245c289111906) (w 0x8044a4816f0012 0x20bc5c8803911aa 0x213446a41798392 0x2132100c03903cb)))) (q (q (q (w 0xe40e488d502f2 0x34e069892282f3 0x20220bcc1c902f2 0x2ca2102c40f1382) (w 0x84e488880b1756 0x2d2c10981470ec5 0x8f6002835f080a 0x9a6488848f18ed)) (q (w 0x311a01dc59d0075 0x84c52681470492 0xe0402389530b36 0xd7c488806b0092) (w 0x15845a58c38808f 0x2fd408385bd0abe 0x4445188bbf0cfe 0x11c03b825d14a6))) (q (q (w 0x645e18b0f0916 0x126004865d0892 0x8f4526860318a9 0xe2432e848b06be) (w 0x77a083c0091626 0x25e44c487150456 0x17bc37686f11402 0xeec128810701ca)) (q (w 0x92455c80871326 0x167401d880b028e 0x256401c88d500d6 0x25240b7844911ee) (w 0x211c2708923000e 0x248c134896509d2 0x2ca083c96509c2 0x103451883431c46))))) (q (q (q (q (w 0x1dc04181470492 0x1ac2ce8213149a 0x122c488835f008e 0x25240838b0f1732) (w 0x211c01c88d50092 0x1384491844909d2 0x197410085070d36 0x5e44b2893f105e)) (q (w 0x8142e740478392 0x27844a940498cd2 0x23dc4ac80310092 0x101c1fe861e820f) (w 0x2fd42de855f0ac2 0x4445188bbf0cfe 0x41c03b825d14a6 0x645e18911161e))) (q (q (w 0x259432e869b0892 0x2c6c09741078012 0x51c55c80870592 0xec1344007800e) (w 0x23dc4ac80071016 0xed42608716810f 0x3540638b431a5a 0x23dc4ac80310092)) (q (w 0x1262ce806b02de 0x28c429384091c89 0x92402480770106 0xe2401d880b028e) (w 0x2c3c34d88f712b2 0xdc201dc93f105e 0x123c24389ef1462 0x21c587803b1222)))) (q (q (q (w 0x11c59781071292 0x139401c88d50cba 0x1124274884709ae 0x141c34d84e11246) (w 0x20bc0bc89650402 0xee00481c9127e 0x2cf2023c1c90401 0x56c39a8641008a)) (q (w 0x2f0c1808b0f1b82 0x12600480630caa 0x17ac19781890c19 0x19e430287e3011e) (w 0x1241808dc10d6a 0x1260048b7705aa 0x21e27085bd1245 0x1e9c07581f90901))) (q (q (w 0x1ac29988cf149a 0x25240b780c701aa 0x139447b8959010e 0x248c031891109ae) (w 0x21e274884709c2 0x23405880410105 0x51c12480070686 0x21c20684191016)) (q (w 0x13d440b85210a46 0x244401c88d50092 0x211c417804700c6 0x248c01d896709d2) (w 0x24fc0bc896509c2 0x71c57c40078392 0x166c4a985ff09f6 0x18c48880070b2a))))))))) (q (q (q (q (q (q (q (q (w 0x211c01d8967008e 0x259427084e91246 0x72449f88d502f2 0xc62003c0090072) (w 0xa7201dc5170a36 0x20bc687814b08ba 0x1e003803911aa 0x1a020ce291041)) (q (w 0xa1c003c039036a 0x1f8a01cc03911aa 0x11e6448485099a 0x1e003828f0071) (w 0xe615a82c30e3d 0x11245978c7701c5 0x14bc20085348093 0x1bd44c487470f4e))) (q (q (w 0x1c7a043c6ed0de6 0x2914101858502fe 0xdf43d387490dea 0x141c53d82b7055e) (w 0x354063815905ee 0x235447b8959000e 0x162047c911127e 0x92c04e87650272)) (q (w 0x21c2978c910906 0x161461e810880b3 0x339418b8c6d05e6 0x1e9c3ce87491312) (w 0x21c06a80c700b2 0x259c15889650576 0x23dc4ac8007011e 0x24488893f11aa)))) (q (q (q (w 0xc7c417884d1a1e 0x294c03b408f905e 0x12432e804718ee 0x11e224848f04f2) (w 0x18c0238c77161d 0xb41ac4047891e 0x27a46408bbf1906 0xe2016c81105b2)) (q (w 0x268c2f78c7f08a6 0x2d1c3d3879b0dea 0x12606a850714f6 0xe439181671849) (w 0x1b1c11280a7012a 0x17bc1ba80eb18fe 0x1e7437a86e11312 0x35420c85350f4e))) (q (q (w 0x184a01cc06b018e 0x2c4c1818c730cce 0xe44058b37055a 0x1244b386550602) (w 0x1c488802d12ca 0x2446a88f712b2 0xe64b78a7a805b 0xb649f80470059)) (q (w 0x1fa420787490bbd 0x19a453f8a5f14ba 0x3ac0d240478576 0xe653d80390f4e) (w 0x1b1c024cbd31279 0x17bc3d380eb0e92 0x259404382bb00b2 0x1ac01c89670c4a))))) (q (q (q (q (w 0x23dc4ac80071222 0x354063802d1706 0x24fc41784491a1e 0xb6417829d011e) (w 0x12542448ae10015 0x25600481d8811f 0x2c4a04ec0090b41 0x2450540a78012)) (q (w 0x38e00482ce8163 0xcb2083c0090fb9 0x245fa41118012 0x56e00481c6825f) (w 0x2c220bcc00907e5 0x2417f417f8012 0x6d600486348313 0x15520e3c0091a91))) (q (q (w 0x2429241c98012 0x77e004857483b3 0xbaa0fcc0090dc9 0x2460b42018012) (w 0x84600482108407 0xc32109c00914e1 0x245a242258012 0x1be004806e847b)) (q (w 0x22b20afc00902bd 0x245d842518012 0x9c600485ba84d3 0x3a012c0090049) (w 0x241f7400f8012 0x9e600484b084ef 0x83a0d0c0090341 0x2427e420f8012)))) (q (q (q (w 0xaa601d8adc8013 0x44a158c14b0599 0xa7201dc48d0076 0xb6016882f18ca) (w 0x70a089c2bb19cd 0x37449141c38a46 0x2354143802c856b 0xb26653802c8587)) (q (w 0xad2165c28b0059 0x3132167c8470592 0x3f413f88e50c86 0x9fe1bb8659093a) (w 0x306c321873b0095 0x1ba025c4631b4e 0x27aa037c22708a2 0x18a43ce85f703ba))) (q (q (w 0xdf415b82af0be2 0xbdc0db8a570a5e 0x1e9a0eec50702b2 0x1a41178d1b0d9e) (w 0x77449142278b36 0x256447b80070592 0xb0c4a989671222 0xb9e0ca896485b3)) (q (w 0xbae612816707a5 0x1f1417587410091 0x72c6a940498576 0x26243ac82851496) (w 0x1e743cf836900b6 0x37c024856b0d8e 0x55417382bb019a 0x124c49182cb0b36)))))) (q (q (q (q (q (w 0x256447b800708d2 0x24444a982cf005a 0x1ba02dc2d90586 0x89c40580fd0286) (w 0xb6432a805b0596 0xb400389110586 0x16e49f8953059e 0x1be4a485e10431)) (q (w 0x273447e8c2305f1 0x1cfc3a385f51346 0x141c1178c930dba 0xee4405415585ee) (w 0x56415b82af02aa 0x23dc003896701fa 0xb449f82cf12b2 0xb0c4a9805b0596))) (q (q (w 0x202c11085c482ab 0x29cc3a08ae3062e 0x72e15d82371292 0x2e8c0b384130755) (w 0x30944e68531054a 0x13d4086898914e6 0x353452987410e8e 0x1d440588f915c6)) (q (w 0xf1c0e5808100fa 0x127416788f7000e 0x1f8a03ac2bb005a 0x1d407e81c31156) (w 0x65403189651246 0x127416182cb02aa 0xb449f805b0712 0xb416780e7059e)))) (q (q (q (w 0xb2c01b802c80b7 0x350201bc93f1222 0x371c0bc811b150a 0x1784037858b17fa) (w 0x259415685f3083a 0xbdc617815906fa 0x25242a6859f0a0e 0xa4c3ce856a80c7)) (q (w 0x33644b280498092 0x256447b806312ce 0x25242cf89231222 0x248c01b894912c6) (w 0x196416780070592 0xb0c165893f00b6 0xde167802d01ce 0xb401b827f00b5))) (q (q (w 0xddc24e804a80c7 0xa0c47c404b8b4a 0x12c0318b670fb6 0x127426183770b4a) (w 0xb6016805b006e 0xde0c681fd0365 0x2f4025c2890059 0x206410d802d08ae)) (q (w 0x364481404b8096 0x18e0ee882080b7 0x277a01cc0c70071 0xc8c1938a5d0d3a) (w 0x11c33488ed14fe 0xa82023c2bb0b36 0x36448e406f8226 0x33bc0d78a9480eb))))) (q (q (q (q (w 0x1d4023826a80fb 0x11a419a807d152a 0x16c67781cf0132 0xb8c67781d719de) (w 0x20946778062808f 0x20ac414881f1066 0x26417180471036 0x18e5cf802c808f)) (q (w 0x237a01cc06b0071 0x73c18d803901b2 0xb40258063000e 0x18c54a806300b6) (w 0xfc06888448073 0x1f606c891a807f 0xbdc50182ad15e5 0xf141ec88030016))) (q (q (w 0x47400a40bd907a 0x1f40b780d9017a 0x125c1318c9f0b2a 0x73c023830b03ae) (w 0x18c54a806f00b6 0x12c003802d0072 0xb422b81a9002b 0x20ac40d81dc8073)) (q (w 0x18e40f88211052 0x126c0e0814908d5 0x18c412849704c6 0x1ecc38c82d10fee) (w 0x5bc01c882118f6 0x207c41988270b36 0x11c0e780151052 0x12c0168099000e)))) (q (q (q (w 0x2e7c0ca849a802b 0x1b3c5e98bfa8073 0x3ac3d386c70e92 0x35406385ef00b2) (w 0x1ac46f8925010e 0x16c03a859b01b2 0x26423483350072 0x12c00a81cf173e)) (q (w 0x75a01cc007005a 0x545cf803900e2 0x1244184039805a 0x206c2a885ad014a) (w 0x2e7c410881f1056 0xaec5124047839e 0x1b4c3be82791452 0x31ec36b87b30f62))) (q (q (w 0x20a40e78047104e 0x2e7c410881f0132 0x203c0a487f6808f 0x5bc15d80dd15e6) (w 0x16542c1883105da 0x12442128011104e 0x125c28e82e30b7e 0x2e7c4108047104a)) (q (w 0x12c00a8039103e 0xb45e2802d000e 0x1f8a003c02d051e 0x2fb2008c9db0112) (w 0x7342e740158112 0x45404a402d92fe 0x254c68481e48073 0x1c4888933105e))))))) (q (q (q (q (q (q (w 0x2cc41c28948808f 0x259c13885ff0602 0x1bac1af80d504ca 0x79403585ef12fa) (w 0x23dc48880470ae6 0x140441780ed11aa 0x202a023c0071266 0x18cc09f87b313f6)) (q (w 0x320416b85d50312 0x383c2eb833e8093 0x25e44c28a2f0c66 0x12e0b786ed0dd6) (w 0x2cdc310821d014d 0x22c0fb81890492 0x9240a380b50166 0x1b44029880b0872))) (q (q (w 0x1244b2804b0212 0x5bc06380d1108e 0x36449180191292 0x20bc07688d512a6) (w 0xe2400389330a02 0xe1a024c1e5008e 0x12cc4d1811f07c2 0x180c01c404b8dd6)) (q (w 0x1f8c04581f70c3e 0x51c1a183e5016a 0x202c1da84390492 0x424368804300a6) (w 0x644a4898f0096 0x2b1c6358923108e 0x8044b38669007a 0x15cc0cb8e6312ca)))) (q (q (q (w 0x11c1c481e50092 0x23544ac88f70a02 0x20bc003893301da 0x1ac289897a8073) (w 0x3b40f2891106ca 0x11e41780071266 0x1f8c30384550605 0x195c08b85cd04ee)) (q (w 0x248c02389670602 0x164c423814b01b2 0x235441781e512a6 0x1b42023c039127e) (w 0x90440582fd0dd6 0x254c2cd80470492 0x1c49980ed11aa 0x11e0f28911105e))) (q (q (w 0x1b545fe827304ed 0x3032024c59f0a9a 0x18b402489490b3a 0x31e423880d518b6) (w 0xd7c1b08979130a 0x4244bd86ed0dd6 0x2594076895911ee 0x235401c893f0052)) (q (w 0x20bc48881e500d6 0x144c2c98847008e 0x126003893312ce 0x2441b389f117d1) (w 0x8ac23a89990eee 0x1bc450089850e2a 0x5bc03586ed0dd6 0x36cc23f817e8097))))) (q (q (q (q (w 0x190433d82d5033e 0x2ee418e82770c7a 0x1242ff83010d62 0x211c0a580470cb6) (w 0xe449f88d50b26 0x10f426580108093 0x265c1af89231292 0x144c4bd80d90096)) (q (w 0x202c4b381150da2 0x924097815b0472 0x196c2c988470092 0x79403580470ae6) (w 0x24cc07689591222 0xa44b2882f000e 0x4646a8039127e 0x164c4238ce90539))) (q (q (w 0x235401c893f105e 0x82404d40118022 0x1cb4262813b027a 0x23dc0e680bf1a6a) (w 0xb201cc50112b2 0x1b6c01c8c6b1a6a 0x19c5ea87030f36 0x25fc06c878b130a)) (q (w 0x1404068898112fa 0x23dc4a9836501da 0x1c488893312b2 0x164201cc82f127e) (w 0xb40cd84e5075a 0x140455885f912ce 0xf6c4b282bb01da 0x256447b8039032e)))) (q (q (q (w 0x24fc00389111266 0x173a016c82f0022 0x6943c54039882a 0x293407480391172) (w 0xd9427f897f12f6 0x11e035859b0326 0x254a024c1c91369 0x24cc4b281971a12)) (q (w 0x24fc41780071222 0x8a4051405b805a 0x13c42c385f9082a 0x16c15d80ed0a02) (w 0x256447b893f005a 0x1c48880111266 0x124423402d905e 0x20bc28980d112ce))) (q (q (w 0x16e003893312ca 0x7ec5538dcf1ca9 0x5241238cc30d8e 0x31c0e387491c2a) (w 0x1e2c0298bab00c2 0x8d44bf897b108e 0x256447b80ed01a2 0xd94016882f0022)) (q (w 0x24cc4b2819712a6 0x35dc02d8911000e 0x65c4a9836500b6 0x1c488893312ca) (w 0x1034137405b905e 0xe5c2f281770ae2 0xd941fa89490786 0x2a242c8406191ee)))))) (q (q (q (q (q (w 0xf6c0cd85ff1322 0x84c11f806112a6 0x244442b86f10eb6 0x20bc558896701da) (w 0x1c49980110576 0x2eaa030c02d00b6 0x20bc68780611c2a 0x1a1a030c4f5005a)) (q (w 0x18e3348a7f0f22 0x1f8a033cb3f16a5 0x31f4359802b0cf2 0xc3c20f82ed1292) (w 0x248c70a880b045e 0x195c2c9884701b2 0x1bc437987150e8e 0x1ac5588d7b12ce))) (q (q (w 0x244449984f500c2 0xaec016882f000e 0x1762015c01100b6 0xd7c1b2895307b6) (w 0x3b4558897b12ce 0x20bc00389111266 0xac008805b0576 0x183c1d985fa80c3)) (q (w 0xd0461284ef1802 0x59c2ed89a30eb2 0x1cfc3a08743096e 0x2fec2d48b9308f2) (w 0x1b1c3e487510f2e 0x3540638bd51686 0x2d2417a82f101b2 0x1be33482bb12fe)))) (q (q (q (w 0xaec0038ab11265 0x2522038c01100b6 0xd944a9804b1b5e 0x3b46bd897b06be) (w 0x2564030807112ce 0x20bc00389111266 0x150a015c02b00b6 0x343c0a48cc3154e)) (q (w 0x10ec123807112ce 0xac0298bab00d6 0xae4178911005a 0x2d0c1da84e5082d) (w 0x1c026402d80aa 0x13670a880a8097 0x12c49f8cbb01a5 0x351a025c02b09ea))) (q (q (w 0x1b1c38f8b930bee 0x1ba202dc05d0d82 0x1e469e405d8bc6 0xdb44c287a71686) (w 0x25ec37586f50966 0x30645c940618212 0x15402d40718626 0x34d419f8a2e80ab)) (q (w 0x1e2c3d387b3068a 0x3640b785990aba 0x1c0c0a0405b818e 0x1b470780330f16) (w 0x18415b82af00aa 0x16c07682f702b2 0x256447b819712a6 0x31c06a804b0712))))) (q (q (q (q (w 0x36449180191292 0x1c49989670056 0xb2019c011105e 0x2592016caa30826) (w 0x259c019805585f6 0xce00389330022 0x1bfc33786711775 0x3b417b873f1692)) (q (w 0x202c15686f700e2 0x2ef434a86c10d8e 0x256447b81070062 0x12844cd811d1266) (w 0xcc49f80551246 0x44003893312ce 0x354687804b0056 0xce41780d9018e))) (q (q (w 0x15601980491a1d 0x1865718acf0da1 0x1634321839b1a65 0x195c2ff819b1b4e) (w 0xb44bd407183a2 0x1394620402d8bf2 0xd7c2ec895306d6 0x15fa03ec5f912b2)) (q (w 0x1eec03889530a96 0x13945ca83eb006a 0x2a8c016806d0f0e 0x1f44bd8475017e) (w 0xe244ac88f703a2 0x17e401980c701aa 0x248c00c89490096 0x20bc076802b01b2)))) (q (q (q (w 0x4402a89650576 0x197a016c0071266 0x1bac50089851332 0x6ac2e140358dda) (w 0x1e9c3ce806d8e92 0x1e2c036878280e3 0x1b41f3898080db 0x10c1da80710a66)) (q (w 0x139401a88570d52 0x3b4016816f0206 0x24cc4ac88f70bf2 0x25240258389000e) (w 0x20bc06c89230032 0x1544b282bb0056 0x2a9c65d40118022 0xcc008893f1162))) (q (q (w 0x20bc01580d91246 0x2354015c2870023 0xd942cd8a4c805b 0xd62cd85d08067) (w 0xc4a021c781137d 0xb2025c4ff1b02 0x4202ac9671a52 0x1064019406d8516)) (q (w 0x16ac1da403380d2 0x1e6c3058d8b16b2 0x273c57140718e7e 0x26c4016407d9842) (w 0x106411784ce8113 0x1a2402881108123 0xd642328d33089a 0x60c0d0841d00fe)))))))) (q (q (q (q (q (q (w 0x4c409a80f50116 0x202c0a18c030992 0x24444b3865b0122 0xa8c49982ad00da) (w 0xb404482bb12ca 0x4402a8847000e 0x22e452188fc80a3 0x1e6c43b8c4b0796)) (q (w 0x254c17b8af50be2 0x22415d820d00a2 0x256447b891100aa 0x1c4998967005a) (w 0x248c4d68af680a3 0x56401e8965055a 0x24cc4ac88f7185e 0x259c0168011000e))) (q (q (w 0x14b2028c0510712 0x3c4114816d130a 0x31045d781030f36 0x13a43d68bdb0f26) (w 0x25202ac5010572 0x33646ef854f14d2 0x23d456a86890c0e 0x301c33986571a2e)) (q (w 0x1544b2807f84d2 0x23dc03680dd1246 0x2444016805112b2 0x210a02ac0071266) (w 0x99c4f885d302da 0x1d2436989850626 0x22615d87a70f36 0x26145008c331085)))) (q (q (q (w 0x16ac39f87410eca 0x17e404484031922 0x2044c2bb0a02 0x296c237896b0716) (w 0x1cfc3a18765130a 0x17e42018c4b0b56 0x27aa000c2bb0a02 0x11bc111822906c2)) (q (w 0x1e6c3a48985062e 0x297427280010f4e 0x2243158631049e 0xaec03685010bf2) (w 0x256447b804912ca 0x24cc488802d00a2 0x15602a8847000e 0x7fc114816f0465))) (q (q (w 0x2a0c5d781030f3a 0x83415d84e10692 0x248c03685010137 0x1fa437e8126814b) (w 0x4ec04b822d010a 0x21407a80c2810b 0x357403b844d04ba 0x36c360803101e6)) (q (w 0x14c43b783b10196 0xc4c28085d31936 0x1d04380879d05ba 0xae427485b3184a) (w 0x24cc4ac88f7108e 0xb40088389000e 0x644a4806d02de 0x14403f896500aa))))) (q (q (q (q (w 0x1f8c5188076810b 0x118204bc37306f6 0x3d404b84630c86 0x25dc2cc8d5d12a6) (w 0xaec03680191292 0xb4028807f12ca 0x44254808513c6 0x3d4085409780aa)) (q (w 0x20421c80a796e6 0xc5c40582210286 0xaec04b874115c6 0x1b403f8965010a) (w 0xb402880110952 0x24cc01680a500aa 0x2b6c08c402d800e 0x112c33c8cb3054e))) (q (q (w 0x14fc46a40518cae 0x444ac88f7050e 0x24cc4b3820d1222 0x9140504055800e) (w 0xb940f4808b13ba 0x1cfa042c13504c2 0xbdc117830f15ea 0x53446a880b0572)) (q (w 0x440038933029e 0x22e016893f00da 0x22c06e83991245 0x2444423896712a6) (w 0x22e008802d127e 0x235202ac0551245 0x25e16282871562 0x259c045840b12ca)))) (q (q (q (w 0xb400880071266 0x1a24230408b908e 0x25dc4548949002a 0xc5c4918741094a) (w 0xb449f801101ba 0x8bc488859b0572 0x22c01588d500da 0x25dc3884015908e)) (q (w 0xefc55340a1883e 0x2941bf853c814b 0xae400880a11292 0x8bc4888069108e) (w 0x22a401588d500da 0xae016893f0116 0x1fe200ac01512a5 0x5342528b25154e))) (q (q (w 0x54052c80b056a 0x211c016893f0022 0xf8c4a440158116 0x1b401588a90b3a) (w 0x129400a808b1222 0x248c008802d127e 0x22c052884701ba 0xb449f8011108e)) (q (w 0x540a28398802b 0x154008802d127e 0x107c19b8dca8057 0x32e418740558b3a) (w 0xd942cd82ed072a 0x264433c89530d66 0x150c688840d0fc6 0x59c0c7408b8b9a)))))) (q (q (w 0x1c6418782d10366 0x166c4b5878b0e92 0x1544a485b712a6 0x151c2528923087e) (w 0x22c27a8aa7085e 0x256447b8069045e 0xaec488806d1266 0x2354003844f12ca)) (q (w 0xac2e68657050e 0xb449f8015028a 0x23404240558022 0x202c21d875d0fc6) (w 0x113c14385cd00aa 0xac0038011028a 0x56016893f002a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3925101313739088695450060250488559936672800809),(1,1805979735667294212),(3,1761333),(4,1148557008570081332),(5,14631420108),(6,15504023604),(7,140204712927447),(8,16644243509),(9,1013416029232005144),(10,16644636725),(11,5132058767558347808823805551616052),(12,15369674953),(13,153933305790469),(14,10035389077813222031365),(15,572025878663045185),(16,8412152194057900466201),(17,573052787948141379859885676550055677730841),(18,515045625116864774940935815313),(20,16980385985),(22,16643792949),(25,31133418946813199529615377),(26,124825391327875845083963430),(27,7748766923128263027132948168384520),(28,17614238560735380225243086713648259078),(29,1139536614907371733),(30,38387305919405101037404213),(31,9335088385292864233497),(32,7822122132365992763416),(33,21103969139626272919885149391475294252),(34,1107994922492248199),(35,172881056756109265415283791985043514400793),(36,17114833053),(37,314467903397401870129397481532),(38,1117016417545461776),(39,140202833805527),(40,9408857414817413767324),(43,3800452665380647936007),(44,479138343962291102029631371005531292639250),(45,11601851326022682678768171840950583310379550842905),(46,8449545647194899718289),(48,2398346968101550211089),(49,517250301749823222766139517874676651491356),(51,54503439296368982955200902276212662297),(54,16643432488),(55,11602063187184626294377348216447363193607930740761),(56,560806444330315277978652228222634265223197),(58,1035944469373296665),(59,9798992004),(60,1540284404982276118),(62,29319919442339125835145233),(63,17114833109),(65,7379382251952721133609),(67,84931650950845872730546229),(68,20771337609743962042649223315182731305),(71,9076811512392449597590),(72,4685909884022617874449),(74,12483674284),(75,74959046091819441946271773),(76,2040039),(77,29319919505400516070252585),(78,103915527053364),(79,436899197473046557),(80,35893476296960362616002337837288857608),(81,1393940870750453478199875775019639134916780057),(83,41210449384850592179957997157106196616),(84,8301827553025110147208),(85,467994533489602041545992814728),(86,9298280477632389251097),(87,136354543099988),(88,17114325164),(93,211029054255711108461383086262315783107970575255330844),(95,436899747228860438),(96,9187505487084370067540),(112,4686035996357056512053),(113,139100905914420),(123,9335174023509872910377),(124,1130498624762978356),(125,1008922871139590228),(131,123709353959558),(144,876608),(145,31435023117832309941911560),(146,21103644608692004916113431087076843545),(149,14905446628856040898589),(150,1878069768050090020),(153,76167935017930529062690840),(171,572024229194113084),(172,572010483352567861),(174,1139536611752910900),(175,574474001664461021613125083268),(176,139654687866904),(177,119860929085644),(180,37782769078483210838540293),(184,8052730660229118212312928069328921),(185,37782769078487609153757192),(186,10773389486384832880644),(188,1139540459775164573),(189,1031422182813835316),(190,125905692565556),(192,125905155432500),(193,774709854475821097),(194,29319845655362830996938769),(195,1026915284114505769),(200,139104932773974),(201,3837359664329499680776),(204,1035923583015108649),(206,8781505959783715446919),(209,7084346957107567919145),(214,11602063187185457122721942599822939348710851944456),(218,1139548710005170348),(219,572024229395660865),(220,136904567357655),(221,139102516387892),(222,900803498021822473),(224,1013428677172764817),(226,17614096561584327188257083269163991089),(230,436896997912944662),(231,2039848),(233,16980074548),(234,3579439762829638192208754087988385202726838297),(236,140204712779965),(239,17114833129),(240,1265580220942393389),(241,37782510954696409709330492),(243,1144041864137384101),(245,3657493733317098383164714666171748146913419282),(246,16710942744),(247,1031443076353794181),(252,16979968052),(257,140204713099486),(258,38387896242242555669504073),(261,136904567431369),(262,8322211925),(263,1148544913673625790),(264,12819341489),(265,17114579116),(266,9335174023512558469308),(268,139104060399804),(269,954868678414213145),(271,479138177808791629520348145696749822427164),(274,9408879933364702134444),(280,1589839392301105205),(286,12483698833),(290,7674638256168252833927),(293,193522435891291),(296,140202833797292),(297,15089999660526313381934),(298,1466420),(299,102815344336948),(300,1044962122311327879),(303,4686022494354267422768),(310,103366039732276),(318,1581108),(320,1253428),(326,1117016417613045964),(328,31133455808773400778055687),(329,1032512118910716586802417246261),(330,980554901198310718406918766658),(332,5030569960305186219341139772424217),(333,15033171992),(335,77077323008157658444341334),(336,138555176222816),(337,139104865665236),(340,9076829532289255514262),(341,963886874261626905),(344,9150598488687086411933),(346,136353669357597),(355,519972560299795235629690440237428496515116),(358,1117016417076060320),(360,89464347903048400192700433),(361,139101174472756),(365,103915459944500),(367,139100905775156),(381,572025877991792693),(402,1540300898059345987),(405,436899197472710678),(410,876630),(412,262470492295739760873408970758),(413,13134536697924534214661),(414,4686036011752366972993),(419,119687567144357779625836585),(421,117112082866309),(429,1026937276696404100),(430,53332153114649),(437,262474421489161483201370275844),(439,347129224992735438205502181885393776066694),(444,53171695959879536681135826276282679302),(449,446468079780808867878734050117595882135570),(456,1121531562716569801),(462,3133424859191332728320037192133794054908706841),(463,70617793114729892649027562768291143746),(464,89464348038143194538647559),(468,1585320401457242185),(469,32946918338680239438708780),(474,15053020595190753755202),(478,309517049787042104611669819408),(480,435582200996393644221407934470768676053050),(486,983009019209995691254937231378),(487,1148557009711014095),(490,435582533303392589543607963695422059651101),(507,1860056472475123774),(511,517285692445210994337682371364177278681104),(514,126457260597391),(525,106397868775004646683508752),(526,139103724937380),(528,126035128835760413234176053),(532,16912449588),(533,139099832033332),(534,1445725305884565583),(536,123709689569484),(544,7139717697535322551235190590914604),(545,1071980420131061933),(551,9335169517714041733273),(553,1720444885033271343),(566,1148557008301678808),(569,1540278906820042759),(571,963856087936049177),(574,1148541614534811808),(595,122113314174702019280207889),(602,8302034750497564631185),(603,4612235513111626752041),(606,140202833797321),(611,74961665921339463051092120),(617,1148541614467678398),(620,426024),(622,2535563671855190644014079054757892),(632,3579060207452598640665),(652,31434764827383183528214545),(655,15385147566806989971524),(667,1148541614736212128),(668,1032507282617034218340138524713),(669,4381527875232728534000821707644969),(671,2576175536713327825012629216698421),(679,15436906723),(681,1139547610291863716),(684,4685864848026679713817),(689,9335092958719668560078),(691,59485508650031222213458178638443257922),(694,1031448023216292013),(700,435579043897361968613270922097335309008913),(702,108202919607636519171989542),(704,31434469665959508711882760),(705,16712015912),(707,22065294554938933353062422),(708,125907840344240),(711,4381527875232617727435589883961385),(721,563003285842878534),(724,122113314269300151913193513),(730,1031444175731146949),(741,210015244607582),(750,1639370194458083372),(759,1261048030589820950),(760,4685936918815461417022),(764,563003286044237884),(766,53174799168554637821301394886822797337),(775,99135717629532080812924953),(778,16979959860),(779,262470492037476332790977060868),(780,1139547610292166869),(781,15938558894019246301263),(787,119688342092276803060727874),(802,262470492295739762522475143174),(806,139102919041076),(815,11363649245956354228265),(816,136904768684245),(830,1148554809546907861),(834,2535563673064374704558034179661849),(836,117112150016204),(847,139099228053556),(850,4685968442362645954608),(852,1261055727171215367),(858,140203706269886),(864,1787965337157812228),(865,136903559659584),(867,1823994134176776196),(868,1842008532686258180),(869,15385147564608570695757),(870,15385147558010427047996),(872,1261030437330010129),(875,85772108210229),(879,3481873),(881,1148557008301629492),(883,25389877416327517323706372),(887,3449113),(889,3514649),(890,3547417),(893,3350811),(897,3547423),(898,3252517),(901,4685936913317500362777),(905,136903425425472),(906,3481897),(910,1724948480633724969),(911,1783483730447679532),(912,1139547610291929276),(917,5679337158002905149120721946222617),(922,9408839394920943370390),(925,136354073288905),(932,3547457),(933,16643522612),(934,20605184110272661131733090320416555012),(935,3318097),(940,3449161),(941,3481929),(942,1148541614735728785),(944,14942340130748496445506),(946,14610298737421724516418),(954,238048629997616),(956,309521885785499995704404811836),(962,3449175),(964,3514711),(976,172881056634404904272801227475779668123673),(977,5679337158002905117586178705793049),(983,3481957),(989,3481959),(990,4685896368825488080947),(999,1135012671898640540),(1001,123708548292761),(1007,7748194943147648823083879971110956),(1009,136354073264332),(1013,1121524414547656776),(1014,1071984270032773325),(1023,479135186863251998177054035993412029792262),(1027,14362550358),(1028,14093884496543895789647),(1033,886464203882927368394676707396),(1037,548888),(1051,1148538315932352583),(1060,2150098845719447346883893393563654),(1064,16913170556),(1065,136904768757973),(1067,153937466564616),(1068,2039860),(1076,16846069956),(1079,136905708183753),(1081,2398355975300804952081),(1082,99135643833552435346219033),(1087,8032705751221024315005589015511069),(1108,140202833805519),(1112,123709353992393),(1127,29319919473868719998050326),(1134,14021056788617746849869),(1136,2398346974700297912356),(1142,4686035995257544884284),(1144,2150190453584585897409895756611588),(1148,136349240836228),(1150,1720444883154198590),(1168,31133566511758590756855849),(1176,37782769078483210838769672),(1187,89464348029149190027550728),(1192,262472305868950137102397882384),(1199,106397573658627413568462856),(1201,127008962699471),(1205,12618036868861838114889),(1208,1720444885033271358),(1211,1032507282617047744532183425065),(1212,3416421),(1213,3468379737509561810952),(1215,423386198627786759),(1216,1540284404713701401),(1218,3383639),(1219,2810185),(1220,3416445),(1223,4612235513113774637133),(1224,140203236532443),(1226,1265563178176782358),(1228,1540282755446104086),(1229,16846094549),(1233,3383679),(1236,2555893126203498307718973206241288),(1241,119303454654488),(1242,17114833084),(1245,123709958062281),(1246,2892119),(1249,140204444524760),(1250,1787975785739886598),(1252,3416405),(1254,3514721),(1257,250083535267882063511752671273),(1260,1139534415078727881),(1266,6653125571957956327228293180325929),(1267,136905774579798),(1268,16980418748),(1269,262470492037476332793191841836),(1276,8377266591295115421459993787416598),(1279,105015844151461),(1280,3416373),(1290,3383655),(1291,4686035998008270356542),(1292,1139541563179573456),(1293,1010196854899879905402200621122),(1296,15237582613719651172374),(1302,136903425425432),(1310,8043627195132965789829),(1317,31435650392705809278091272),(1321,14429667475),(1322,14647975849154721423385),(1329,1823994134915129350),(1330,4686022487209388245054),(1331,572024229395562561),(1335,3579091739247999860806),(1338,1441220604597739537),(1340,107598124629397786098835497),(1345,3579091739246523301948),(1347,2398355985748044693540),(1349,4612235516959917588540),(1350,130857454665901),(1352,3514697),(1353,1139536064413335652),(1361,3579091736498750930966),(1363,1148554259522642124),(1368,572025877991792700),(1371,31435023117833409453539336),(1375,936861435589664925),(1377,140204713115700),(1384,16644251712),(1385,4686035998008136097852),(1391,3800466178931396591689),(1393,1441187618913329169),(1394,945888953394594157173219557438),(1397,309517654545131344502293340220),(1398,136902620020788),(1400,123709554925713),(1402,15237582618667453587521),(1403,139102718173372),(1406,38387232159450403762200638),(1408,124825649627337670324174870),(1409,115758705980227952252215369),(1414,118761685827731),(1415,136353871487108),(1420,15089828501747556081668),(1426,123709555318944),(1437,16711852233),(1441,1842008535035224070),(1444,4686022485558174400572),(1445,1035942826683719814),(1446,1720444885033214017),(1447,1004350550357254152),(1448,4686035992508765642769),(1449,1130533264211607716),(1452,1585336894333083677),(1453,6896281736338326593711902633959430),(1457,38387896201692564689477661),(1460,1824004582758621190),(1461,136902083084312),(1468,3137817),(1470,1585335794821406800),(1471,122408425186410819356295234),(1481,14905541226988472623148),(1482,262470492148165809933201719312),(1488,1711436584052072507),(1495,3579091739246523285552),(1497,1139547060535754837),(1498,31433842382079911780335624),(1499,126034354081518715711144013),(1503,14430150852),(1505,125908511531141),(1509,1441221708136063035),(1513,175930249584699),(1516,1585335794821341201),(1519,6490680590218210865775342848057392),(1522,1585320401322893335),(1525,68725651284027),(1533,14905446628855839596585),(1539,17114833101),(1540,140204444549336),(1544,193520556695625),(1545,7424248318089640411994315257593902),(1546,13208337187768711651407),(1557,16980590821),(1559,572025878662881333),(1566,262463238002884740209696759812),(1567,10367534088020646502422),(1568,37782510954696409709248534),(1569,14698586308),(1572,136904633532480),(1573,193520556761168),(1574,1108012517094449353),(1575,436899747228958745),(1579,1148557008368713906),(1586,15101255893),(1589,563003285842878486),(1595,118761551634565),(1598,140202833731774),(1599,1787965337627713540),(1602,70126220946839223790018693),(1603,13134550210372281212969),(1606,38386863116470442543939631),(1607,31433842382078812268707848),(1609,1441187619047546897),(1615,136904768757975),(1618,123709555343455),(1624,14497259667),(1630,693271812246254257468029861894),(1636,193520556802135),(1641,1540282755445891091),(1643,968378385436033174),(1644,17114833125),(1647,1441256895997812796),(1653,572025878327336989),(1654,12618036865013211799574),(1655,136904567349461),(1657,1121531562716569813),(1659,10331293683941938372633),(1663,129757941997617),(1666,62870636662084321626095751),(1668,3800466176181677662233),(1682,14020088513049064382509),(1683,140204444393673),(1686,49183545467200383874201322732220628996),(1689,15235457220),(1690,193520556818509),(1692,119311306506264),(1698,2150158270771006118245676664365097),(1709,1842018981268103174),(1718,6937173413731375992848760355668055),(1719,886468435344661454830715985993),(1725,1261055729318830105),(1730,16712007896),(1733,1585320400316342301),(1734,314474552969101674194794111049),(1740,119687567144357779625852969),(1748,89466598545441380863647761),(1752,1148522370530853014),(1754,119688268305299409180672066),(1756,13135149190224514719780),(1758,140204511649982),(1761,99135754523020228232028167),(1769,75264709114047156185727048),(1773,1441221704109383721),(1776,9076843029336255266888),(1777,515044718533180521813973803150),(1780,900803494196871191),(1788,136349912072277),(1790,4686035992509906690073),(1794,1441187617906696221),(1798,262463238002875734110222098438),(1802,123709957578897),(1805,1873567272363810881),(1810,4686035992510108016665),(1811,228704928890967),(1819,1044961022799544357),(1820,16980590653),(1823,16710631448),(1825,136902083084340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8bc17b87bd13a5 0x6446a89490572 0x24fc03682a30052 0x259c2898015005a) (w 0x202c42380071266 0x25945a88ad08053 0x259c008806d0052 0x1f4c40580071266)) (q (w 0x54016893f0022 0x24cc04b88468053 0xa40a6844f12ca 0x1c008802d127e) (w 0x884053402b92ce 0xbdc3fa87490622 0xa1c46a82bb169a 0x53422789650056))) (q (q (w 0x259c01484370102 0x5425780071266 0xa6016893f0022 0x4400a84af1375) (w 0xad2015c02d127e 0xa40158aa71162 0x211c016893f002a 0xb449f80150fa6)) (q (w 0xa3c00940118022 0x5640388228027 0x1e2014c1911269 0x87c297402b930a) (w 0x139420a8a4a805b 0x1a604c8c4880ab 0x1d0a031c98900c5 0x1c36140238046)))) (q (q (q (w 0x140c102406d8022 0xa4617806c80f3 0x42040c0070022 0x135c0514085839e) (w 0x5cc471892f09ca 0x21bc482859b00d6 0x24b404089e7122e 0xa4042806d0132)) (q (w 0x8c2045c0070022 0x21c2f78059187a 0x35406381730116 0x21bc482859b00d6) (w 0x24bc471808113ce 0x21448b8099125a 0x1c008802900da 0x16b42c7892a80b3))) (q (q (w 0xaec251865119e6 0x24a4042806d0052 0x1c008891700b2 0x201421d829e8103) (w 0xa415d80a1045e 0x264496859b0946 0x24dc23b80070022 0x16b4495806b0102)) (q (w 0x24a4036865119e6 0x1c008891700b2 0x21bc4824059810a 0x4448b865100b2) (w 0x115c1554059800e 0x4202cc00700b2 0x192c101406d8512 0x21e17d80588103))))) (q (q (q (q (w 0x1fcc18b88090389 0x11d43c587890e92 0x354063836b1546 0x2b4c27285f90cd2) (w 0x13fc07082f10576 0x25e03480108117 0x233c375802b0071 0x3b44bf81cd0bde)) (q (w 0x214477894f09fe 0xae008809900b2 0xed4363842d0b51 0xfc17d89548073) (w 0x16404c80970056 0x21bc485402b8022 0x194404c802b0143 0xb8407b402b8022))) (q (q (w 0x178400886990147 0x1646848084814b 0x2143858058814f 0x261c30740b38056) (w 0x172a05ac321064a 0x11c2e385c91606 0x11e2cd84ff016a 0x183c2d483c90ec1)) (q (w 0x1bc4379875b0e8e 0x166c0358ab70212 0x2d6287850906ca 0xde406880630e81) (w 0x143c05a80e901de 0x18e15d80470a12 0x11c03180d100dd 0x25e453c88ea80c7)))) (q (q (q (w 0x183c67987570b5a 0x164190832711ce 0x1be0088651010a 0xa24328886f1189) (w 0x20ea05ac0110166 0x2144378909014a 0xe205ec0110ca2 0x3a407784e51632)) (q (w 0x22c56985f901aa 0x2f201cc4ff0576 0x13fc059802b00b6 0x16404280b501a2) (w 0x2140088039015a 0x2d402c80b30056 0x25e42cc8c868117 0xc9400c878311d6))) (q (q (w 0x21bc48640ad91b6 0x194404280ad0116 0x44059802b00b2 0x2bdc156853a8057) (w 0x16542d686631212 0x1944042886f1bc2 0x2d405984570022 0x16b46e9408b8056)) (q (w 0x21bc48440ad8032 0x21c05a40ad815a 0x44015808b0542 0x21e05380968057) (w 0x264043804700e9 0xac04280590022 0x230401e88c6808f 0xa2402c802b0242)))))) (q (q (q (q (q (w 0x76c07b403d8022 0x237c01c89251726 0x26448e8047123e 0x13fc04d802b0022) (w 0x1d601e8059010a 0x2d244e6866f0ffd 0x16a403a8747085a 0x237c48f80d50d8e)) (q (w 0x26c48e8057018e 0xf401580110132 0x1d602c808509fe 0x154c1a681e70305) (w 0x1a6c03a82ad0e42 0xe449287eb1206 0x2474023891f11be 0x13fc04d802b0132))) (q (q (w 0x4402c803d010a 0x1d402d8a9280eb 0x247c46f8039124a 0x11c01e809b123a) (w 0x4404c800709fe 0xe60158059010a 0xac00882890435 0x44051883c807b)) (q (w 0x304042821501a2 0xac0088389000e 0x11c0318850808f 0x26448e891f11be) (w 0x16401e802b0022 0x38941064047810a 0xf402c804700b7 0x1fac1c88918808f)))) (q (q (q (w 0xac00886511206 0x16402d80470072 0xa24460402b807a 0x19f446640398022) (w 0xf614488d91196 0x33cc0ef89a90541 0xf403688d91196 0x1c4c01c808700d2)) (q (w 0x1944042805900d6 0x231a01cc02b0022 0xe414488c510de 0xe606c80110ca2) (w 0x2944cc808912a9 0x3443758845130a 0x251407685011af6 0x23bc01c808500b2))) (q (q (w 0xf60088099129e 0x1b1c388812d17f5 0x7543548d2d062e 0x255415d839d01aa) (w 0x34406388450092 0x255c01e816f0b3a 0x4404c88ef129e 0x214035802b00b2)) (q (w 0x21402c8d090072 0x25dc3768d7a807b 0x25142ca82a10576 0x19f467984a3007e) (w 0x2644ab891d1276 0xac008865100b2 0xfe01e80850072 0x7ac31682070af5))))) (q (q (q (q (w 0x2854580875b19da 0x144428580c7130a 0x35ec4bd86eb0de2 0x2142cd806b01da) (w 0xac02c803f06ca 0x11c03788de808f 0xf606c803d007e 0x247201fca8d0161)) (q (w 0x2452023c0990142 0xf4493806390de 0x1a600886510056 0x43a036c4f70bf1) (w 0x1d24381813b17a6 0x2604551878b07da 0xc1b583b50df2 0x1b45a1800389ca))) (q (q (w 0x244c15d8c4101aa 0x15c063883b0092 0x236c6f4850101a2 0x214082886f121a) (w 0x164328803d008e 0x1be00880690072 0x1a406880491079 0x1b24001406980de)) (q (w 0x3b402b80c71882 0x1b406a80d101f6 0x237c03488510576 0x214294806f123e) (w 0x194401e80470072 0x2002001c0590022 0x25dc37686d115e2 0xaec6f480d11076)))) (q (q (q (w 0x128c67981df0542 0x1664031886f120e 0x21402c8105015a 0xac01e80470072) (w 0xe600180110ca2 0x240c48c84ad1811 0xc01c89270fd6 0x36401e802b0022)) (q (w 0xae19d88f08007 0xe60018e3f0021 0x9ec30e825b0479 0x35bc0c580e50be6) (w 0x261450a803508ea 0xae4025807105da 0x16b405285e1101e 0xd942cd882b1036))) (q (q (w 0x194427f80330fee 0x1c00a80991052 0x2bda019c0110006 0x30bc0ac8955055a) (w 0x4404c88290956 0x5bc6dc403d8006 0xab43d488270d32 0x4cc0ac8af50066)) (q (w 0xf40038003002a 0xf614780108067 0x2140088a2d0066 0x582019c0030072) (w 0xcc023c0110006 0x4400181ec8067 0x25ac4de80008097 0x2240f1863109ca))))))) (q (q (q (q (q (q (w 0x641882bb0a02 0x541b2881b19b2 0x15e001882b000e 0x7343c384e7073d) (w 0xd9423a80bf0656 0xd43d7802a80b3 0x1cbc39982ef0452 0x206c32f8a8711c2)) (q (w 0x5bc0038003002a 0x7644da402b8a96 0xac1268c570d12 0x38e427a805901e2) (w 0x19cc6038081101e 0x5434d881b0092 0x2642a7882b000e 0xc02b88270022))) (q (q (w 0xd9440d882b0002 0xa3c0038003002a 0x21401c80110066 0xc0088a2d0096) (w 0xae59d881e8003 0x414780110006 0xc0088a2d0022 0xa6c2c188528003)) (q (w 0x209a019c0110006 0x2bdc15680030a76 0x128c30c86610b2a 0x2dac023828f0022) (w 0xa6c00882a10026 0x14e470d40138006 0x194433285ad104e 0x128c00380151066)))) (q (q (q (w 0xc1448b6b0576 0x44009828f0022 0xc000829b0066 0xf3c236800a8027) (w 0x16544bb4035980e 0x128c4e188271812 0x204a023c0030022 0x111422f85670662)) (q (w 0x2c4b583c7087a 0x22a429e805109ea 0x10ec0a4854b0d36 0x1e0c3db82d10fee) (w 0x206c02387110eae 0x16542a78007002a 0x270c413816f1812 0x4404c88290946))) (q (q (w 0x2a023c0030576 0x11c592847d0a6e 0xc1448b6b0946 0xd4150828f0022) (w 0x128c01980130c96 0x4400180010536 0x4147802a8003 0x4451680110006)) (q (w 0x2b7c02540018006 0x421f820d09c2 0x4e0038003002a 0x83401c881b0a7d) (w 0x1c00a882b0002 0xce44f2402b8006 0x13d428880f11c2a 0x1e0c4b58ced08e6))))) (q (q (q (q (w 0xd941c4843f0eae 0x261c6e140338b36 0x99a01ac59b08e6 0xfac317857d034e) (w 0x1eec1c783931026 0x14444b587870eb6 0x37c22c803509ba 0x1040198a01019a)) (q (w 0x10fc22b84eb09b6 0xe415d80130536 0xd944158001041a 0x20a42cd8007002a) (w 0x21400180110132 0x1eec2a48c128067 0x17743c38569037e 0x142c345896b0baa))) (q (q (w 0xce43e187cb0cd6 0xe415d881b138a 0x166c1b2882b041a 0x16b404280991052) (w 0x26240668011104e 0x272422d83330662 0xcc0038015087e 0xd600080030056)) (q (w 0x18bc2a48e3704cd 0x6f43ae800a8083 0x30542f983950fda 0x1e1c3ad87bb0aee) (w 0xd41f2851112d6 0x116c19880410522 0xe2421f8a011392 0xd9410680390576)))) (q (q (q (w 0x264414859b002a 0x4441385ad010a 0x20cc00080330dae 0x1c009829b0056) (w 0x179467f40138006 0x4e41098383061e 0x33b427a85110a16 0x1d043ab878312d6)) (q (w 0xac41980cd0026 0xaec21f88270b5a 0x20ac000820d0072 0x166c003801506ca) (w 0xc00880991052 0xcc4904013810a 0x4404c88290026 0x1c00180150002))) (q (q (w 0x4e008828f010a 0xc40f820b0021 0x13841498e268057 0x16e4413802b0536) (w 0x4c1448819103e 0x54000820d0022 0x389a015c0070006 0xac10684e10842)) (q (w 0x400882891032 0x60038003002a 0x16e400089b31b09 0x440098003103e) (w 0x10bc2184001807a 0x2dfc1d487608007 0x1da003cd8b16b2 0x258c2b1401184b2)))))) (q (q (q (q (q (w 0x5628a83aa8027 0xf52015c4e51435 0xa02003c0070256 0xb7c34b40338002) (w 0x426c40358002 0x1184323826c8073 0x107201ec00105be 0x178432c8013002e)) (q (w 0x413e40138002 0x1064cd8034802f 0x24fa023c0010851 0x34e40dc403b8076) (w 0x1262348033105e 0xa64206823d0c3d 0x5e4304850714ce 0x159433386770fc6))) (q (q (w 0x8640bd826d069e 0x235416f8bbf006a 0x244b385e10092 0x11c00989530b36) (w 0x95401c80191222 0x1034012404b8002 0xd3c53387e3047a 0x2efc33386750cee)) (q (w 0x244b385e10d2e 0x54c048880b0002 0x235429480390066 0x244b380191222) (w 0x11c12a815d0096 0x362c00340258002 0x1e9c30d803716b2 0x28544d187150e8e)))) (q (q (q (w 0x1bac37886f30dea 0x17c43a640078b36 0x141c17b80eb1506 0x33c2f78025055a) (w 0x254c0258847000e 0x11c004801312ce 0xe403588f712b2 0x64488804911aa)) (q (w 0x33bc023803b0002 0x27c3b24007802e 0x13fc47b895902e2 0x2e4c3388b488013) (w 0x376c531871f1c1a 0x21fc3d387491c0a 0x256427f897f02e2 0x1fc4b3401391ee))) (q (q (w 0x178402088470026 0x14a425d80191222 0x24cc019882f0032 0xe446a8965000e) (w 0x254c01183168027 0x18842ca859f0442 0x16d421186091432 0xab431f867508ca)) (q (w 0x17844f48c2b03f2 0x244447b84570aa2 0x24cc019882f0032 0x24fc01c88d5000e) (w 0x1e00089650026 0x1c00082d313d1 0x442c400792ca 0x1da003c0070027))))) (q (q (q (q (w 0xaa40f780ff0202 0x20ba011c65d091a 0x55a012c0010502 0x2ec12940378a0e) (w 0x135c01582b30df6 0xbdc0db803709ca 0x23dc4ac86690a0e 0x344a9866900f2)) (q (w 0x8c49f80071222 0xda01dc0010032 0x24fc334803b0582 0xde00389330046) (w 0x4dc36f801d0d91 0x141401580b701d6 0x1f40c280610e8a 0x2aa00ec41915c6))) (q (q (w 0x36c452982170252 0x2f0c58788f90106 0x74405823d033a 0x9b404a82ad0c0e) (w 0x23dc4ac800704ae 0x24fc01c81051222 0x2c400c80250046 0x76000825502f6)) (q (w 0x30445e98d4517bd 0x27343a2895f0496 0x6c438b87151522 0x6045878db10316) (w 0x23dc4ac801d02ca 0x244401c859b00d6 0x64012800d12a6 0x2c40038023127e)))) (q (q (q (w 0x76000825502f6 0x1cd427a8849175d 0x2c41748045052e 0xc4185865d04aa) (w 0x1f8a018c0010202 0x109c2198a4b106e 0x90c0f98245081a 0x23dc4ac81010062)) (q (w 0x614405884700d6 0x88c3d384408063 0x17bc2c386f503c2 0xba46d8829701ca) (w 0xc2c12a86810162 0xedc6f1403b8002 0x122c1b784051696 0x335c1768a8309ea))) (q (q (w 0x116000865d04aa 0xd5423d8b530d65 0x114587827503de 0x66401d85e50486) (w 0x256434087cf0062 0x344a9859b11ee 0x614405865d0892 0x1c42382c109d2)) (q (w 0x6449f80391222 0x414011801d02a6 0x9b4000830b004a 0xeaa018c00104aa) (w 0x1a344af824b1822 0x1c5c4c48a91139a 0x36c40c581b10e22 0x60449880b1161e)))))))) (q (q (q (q (q (q (q (w 0x1544018816502fa 0x166c035825511ee 0x344a989110072 0x13a41608019004a) (w 0x24fc003801d108e 0xdc4b380010046 0x1e000874b1266 0xd9401285590071)) (q (w 0x254c00c8911000e 0x19a00ec001001a 0x1bac37889f90eb6 0xd942cd80ed1af6) (w 0x2d3c109817d0bca 0x1ac00e89670cae 0x1c1b280250072 0x344a980191222))) (q (q (w 0x5a45c940078002 0xed458c82531692 0x1544bd85f70ec2 0x13fc6c680790b46) (w 0x19a42cd836500d6 0x442c80068033 0x761068028800f 0x8e039807b00ed)) (q (w 0x9b2014c00105b5 0x412a40318002 0xee00082de806f 0x38a022c0010139) (w 0x437340478002 0x8600080208093 0x1932025c0010c29 0x40dd40518002)))) (q (q (q (w 0x15e0008e4280ab 0x5d202cc0010d3d 0x456140618002 0x19e00086e280c7) (w 0x7e2034c00103a5 0x4006406d8002 0x1be0008aec801b 0x3e2038c0010855)) (q (w 0x40bd40738002 0x1be03789108003 0xa8a03ac2a112c9 0x37e200ec851003a) (w 0x1c4914077820a 0xcc5d940798026 0xc5203dc96500f2 0x1cac52a8bd3068e))) (q (q (w 0x1e400f807a80fb 0x174146401f927e 0x13b403fc847096a 0xb0403f4081886a) (w 0x1e403d808111da 0x2de452a407f886a 0x2d22040c71f0fbe 0x2041598a8b002a)) (q (w 0x23dc23483350aa2 0x20bc00689530cd2 0xe411482230066 0x1e403d84db09d6) (w 0x2da403083a0802b 0x1bc428f871501ae 0x20452a83330dda 0x1c7c38280390aa2))))) (q (q (q (q (w 0x5447682b317f6 0x8bc405807f1222 0x11a419a82230452 0x344a988f700f2) (w 0xe4019882f00f6 0x29546da4015803e 0x34945d087a280c3 0x17d44c486ef00c2)) (q (w 0x97c3a087430bee 0x11a419a8015062a 0x1ec33488f700f2 0xcc417800d12a6) (w 0x1fa00ac2f70072 0x542cd891105ee 0x7c01c800d12a6 0x25c452a862680c3))) (q (q (w 0x23c4d186ef078e 0x39439f87430bea 0x1974439831504be 0x23dc03c8469066a) (w 0xcc417807b0cd2 0x254c00a859b1222 0x202c117801f001a 0x5617b803900c2)) (q (w 0x1e9c5be88dd0835 0x1bb437a89c91312 0x1c7c3a78a55003f 0x8a411184e117f6) (w 0x13845f58685045e 0x11a419a803900c3 0x1fe47b807b00f2 0xfa446e8a550529)))) (q (q (q (w 0x1bbc4e68b7d0a5e 0x1d0c3a389c91312 0x20bc03f83150e82 0x11a419a80390066) (w 0x1ec49f84e111ee 0xcd4030407f80f2 0x1ec49f88f708d2 0x1e4019882f0072)) (q (w 0x92c5ec85788103 0x1f437a87a716fa 0x2f94368407d94ea 0x1d0c3a386ef139a) (w 0x1f617784e100fa 0x94c2fe8773003d 0x1a142708317057e 0x92c1f483fe803f))) (q (q (w 0x26244e68b7d0a5e 0x7c3a087471392 0x138434282f300fa 0xcc4178081003f) (w 0xcd401c893f00fe 0x23dc03c807b08d2 0xdc0008df880f7 0x1ec01982510003)) (q (w 0x4c00a896700f2 0x1c1518850802b 0x4c0124079802a 0x389400a893280f7) (w 0x1ec00380791246 0x1624553821280f3 0x181c0d1407d8ada 0x84c55387ed00ba)))))) (q (q (q (q (q (w 0x1f42d784350072 0x244461f8cf680bb 0x402e407d81da 0xd7449f807700fa) (w 0x24cc21f896712a6 0x3400380791246 0x1ec08280150616 0x2352000c0130072)) (q (w 0x4c0008007802e 0x20bc01080388003 0x36000893f0066 0x3200ac02f030d) (w 0x136c322405d8026 0x17a40c3407989d6 0x463b8041007a 0x119c2f4801480fb))) (q (q (w 0x560008041007a 0x83401683cd0ec9 0xbc46cc402d9a6a 0x1e840fd8a83175e) (w 0xf627f82ad008e 0x1a5c333812514c9 0x13fc0b8803d0bd2 0x29ba020c8f712b2)) (q (w 0xe9c1af800909ce 0x310c21e873b15fa 0x61c01780270696 0x25242cc84ff0082) (w 0xe8c4cd40098002 0x2eba013c69510d2 0x13fc11482bd0f42 0xf401380088083)))) (q (q (q (w 0x23dc4ac84ff02e2 0xbd4178871e8013 0xc40208009004f 0x1544238171007a) (w 0xdc4ac88f709fe 0x179c62681628013 0xd2c01a8d331886 0x196c0c381b5005e)) (q (w 0xdc01d80310b4a 0x131c005402f8002 0xd431e863f189a 0xec01785e90432) (w 0x19c45b1402f8cb6 0x273447e802c806b 0x1d1c21689a30dde 0x1c7c6ed873f0e86))) (q (q (w 0x10427f80c5006a 0x13fc0b88041004e 0x254a013c95911ee 0x4142348009005e) (w 0x2602e8027108e 0x211c00484bb0029 0x4142348965004e 0xe401288d500ba)) (q (w 0x2602e820d1246 0x17c3168cbd0ab5 0xf9c0b286c108de 0x1c7c3548cd30a66) (w 0x1e144e689eb0062 0xacc34186f512f2 0x1fc43f984d7055a 0x285c5a487f50fde))))) (q (q (q (q (w 0x13fc4c7845712e2 0x23dc17b8669096e 0xe244a4803712b2 0x1c7422940158002) (w 0x94c0158042804f 0x640d681930566 0x54488806b0b3a 0x25644a484b7004e)) (q (w 0x17433484ff11ee 0xe401288d50002 0xcf449140158012 0x2400a88d50cd2) (w 0x24fa004c0170026 0x2600480158026 0x6602c8a3d030d 0x9e00080131291))) (q (q (w 0x57c58686430021 0x12542d28c8506ee 0x15c46a4011886a 0x14403480188057) (w 0x66000803b00e2 0x4c016c0771245 0x14a403a801918ca 0x6603d80090072)) (q (w 0x1d400c81911265 0x2d6a00cc0090a52 0x25c2017c9c90d96 0x324c39f89a3194a) (w 0x125416681491016 0x235201ac2f70012 0x2421a80350562 0xee2088874806b)))) (q (q (q (w 0x3ac6ad8759076a 0x202c64988730e86 0x23dc26d84eb1c2a 0x1d6401d802e807b) (w 0x21cc3a0874301d6 0xb1a020c3371926 0x81c4d187590076 0x324c352873f0e86)) (q (w 0xbdc013822f0a32 0x35c28a86168077 0xbdc03d88730076 0x1a9c1f588748077) (w 0x1cfc3a189a30eb2 0x31fc03c871f1796 0xbdc33484b701d6 0xef41f583f68087))) (q (q (w 0xcdc08481230dd6 0x88c6464047804e 0x11c63f80431b6a 0x10e17b806b004e) (w 0x14541de86170245 0x13ac01d80d70086 0x1ec03588f709b6 0x19a425b8911066e)) (q (w 0x81c352403b804e 0x1b1c38f8bfb0b02 0x10e17b80eb18fe 0x1bac4e489a315c9) (w 0xbdc02181090dda 0x376a021c0c901ae 0x31fc017871f0e82 0xacc33484b701d6))))))) (q (q (q (q (q (q (w 0x2542017c2f711da 0x42409186ed0d96 0x10c28a850d005e 0x23b402082b301ae) (w 0x14a425b82f70076 0x1ac47b86690012 0x9c488833700f6 0x5c46a8039006a)) (q (w 0x640048c651246 0x13b4057402f866a 0x211c003800919d6 0x660098019005e) (w 0x1664488801112a5 0x9c00c80390b3a 0x642ca8c9f0012 0x4c49940118012))) (q (q (w 0x8c68240118022 0x140a8823b0126 0x151c036804b1962 0x1621a89d9020e) (w 0x144b282c11561 0x10f46fe4005908e 0x128403e846112ca 0x144c51040198012)) (q (w 0x64002402385ee 0x8c3758cf70942 0x235407681050012 0x1402d8922800b) (w 0x9401c801711aa 0x265408440058022 0x1600980048013 0x118445888a90d11)))) (q (q (q (w 0x140462040118942 0x1400989668033 0x9e693893e8047 0xbe693806312c9) (w 0x4ec62583ed1729 0x261427287030f36 0x31ac2388c4f0f16 0xe4010850101da)) (q (w 0x12422380b90002 0xbc35486d10036 0x8c69388f712b2 0xe403d802101da) (w 0xf9c1e0401b8002 0x2f4c625824b1a6a 0x26143a387a71302 0x6c37586f30dea))) (q (q (w 0xbc03d80210a02 0x8c69388f712b2 0x6e08e80010072 0x13a416080ed0031) (w 0x84693801b108e 0xe4011802f00f6 0x349c00340198002 0x1c00c8026800f)) (q (w 0x8a003c06f0046 0x1e03780070022 0x1c008c0131245 0x11041118bde800f) (w 0x1e9c4a38bd30496 0x1bd420a87150e8e 0x13c40c986f10de6 0x23dc4b2859d10ae))))) (q (q (q (q (w 0x8403589591292 0x6600980010072 0x5200dc01300c5 0x1c03d801b0032) (w 0x5c01540158046 0x110a00ac0150033 0x1234027401b8442 0x1ac4d489528043)) (q (w 0x23dc294806700ea 0x401c80131292 0x6c1124027800a 0x35b40c5819f176a) (w 0x2c27a863d0c7e 0xdc63e86b51b7a 0x2e01c89910bfe 0x38540188da91015))) (q (q (w 0xe44a4859d0052 0x7d4018401b8002 0xc3c110862103e2 0xdc00d88470582) (w 0x14a403380750026 0x6e4c880030bfe 0x110c4ff82110061 0xc14058801b154e)) (q (w 0x1c543a3800b05da 0x1bac37886f3130a 0x9c2ff80ed10ae 0x25242ce80211266) (w 0x1c03d806b0026 0xe401b80150046 0x1e00c80110002 0x144b3400b88ae)))) (q (q (q (w 0x1e9c00f8774800b 0x8342708cc900c2 0xcc4178039000e 0x3446a88f712b2) (w 0x12f4002400d927e 0x1512008c911001a 0x560a481c1154e 0x142c0b58bb713d5)) (q (w 0x1bb417782f30a22 0x1b444398009191e 0x3b421f8065045e 0x6601c80070b32) (w 0x2a409a823b0089 0x2a9c004808d00a6 0x202c0a48e1509ea 0x23dc4a489590032))) (q (q (w 0x1f4c417893301da 0xfa004c001000e 0x10d410785ff0b4a 0x9403b80068033) (w 0x4400c89530012 0x1446a800d1222 0x3e00789648013 0x16744ac803d0081)) (q (w 0x401c80071292 0x1cc1ad8abe8023 0x195426986b3085e 0x66000800b0a3a) (w 0x6417680110099 0xcc128882f005a 0x241c488d5001e 0x2c002800d0a3a)))))) (q (q (q (w 0x202c5b484a6801f 0x544a38dc317a6 0x103438a875b0e8e 0x33dc09186f10de6) (w 0x20bc25c806b01da 0xe2447b89590066 0x744a4859d066e 0xe400580071266)) (q (w 0x1400688d50002 0x1ac2008c009001e 0x17fc001862119be 0x254c3a086531322) (w 0x248436686670baa 0xb04276877915d6 0x7421f8011108e 0x2419b800f1266))) (w 0x34002894911aa 0x40058039000e 0x170026 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u74 := (R u10 Z459 10)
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
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3906,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u120 Z2838 120)⟩,⟨⟨Z185,Z4014,Z185,Z185⟩,(R u92 (R u91 Z1423 91) 92),Z2217,Z3158⟩,⟨⟨(R u91 Z558 91),Z4102,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1586 91),(R u15 Z2389 15),Z3462⟩,⟨Z929,Z1811,Z2624,Z3716⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3929,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1182,(R u120 Z2043 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4032,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1481 85),Z2260,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u10 Z678 10),Z4119,(R u10 Z678 10),(R u10 Z678 10)⟩,(R u37 (R u1 Z1666 1) 37),Z2420,Z3522⟩,⟨(R u91 Z982 91),Z1855,Z2675,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1223 120),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1516,(R u37 Z2278 37),Z3321⟩,⟨⟨(R (R u15 Z749 15) u16 16),Z4139,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,Z1737,(R (R Z2484 u110 110) u128 128),Z3615⟩,⟨(R u21 Z1045 21),(R u101 Z1896 101),Z2697,Z3810⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,Z1288,(R (R (R Z2166 u74 74) u110 110) u122 122),(R u92 Z3088 92)⟩,⟨⟨(R u10 Z481 10),Z4082,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1546,Z2341,Z3399⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4160,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1770,Z2573,Z3661⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),(R u120 Z2790 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R u120 Z2842 120)⟩,⟨⟨Z286,Z4019,Z286,Z286⟩,(R u92 (R u91 Z1427 91) 92),Z2221,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4106,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R Z1603 u79 79),Z2394,Z3501⟩,⟨Z933,Z1818,Z2639,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1193,Z2048,(R u57 Z2924 57)⟩,⟨⟨Z396,Z4037,Z396,Z396⟩,(R u85 Z1493 85),Z2264,(R Z3237 u59 59)⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3546⟩,⟨Z1001,Z1868,Z2681,Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u10 Z463 10),Z4069,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1529,Z2299,Z3327⟩,⟨⟨Z818,(R Z4145 u60 60),Z818,Z818⟩,Z1752,Z2488,Z3619⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),Z3820⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,Z1319,Z2170,(R u57 Z3106 57)⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,Z1550,Z2345,Z3418⟩,⟨⟨Z895,Z4167,Z895,Z895⟩,Z1775,(R Z2588 u122 122),Z3668⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),(R u120 Z2794 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),Z2018,Z2858⟩,⟨⟨(R Z296 u69 69),Z4023,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1433 92),Z2252,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z650,(R Z4111 u60 60),Z650,Z650⟩,(R (R Z1628 u28 28) u64 64),(R u15 Z2400 15),Z3509⟩,⟨(R Z957 u27 27),(R Z1840 u44 44),Z2645,Z3742⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R Z1205 u56 56),Z2052,(R u57 Z2928 57)⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,Z1503,Z2268,(R Z3259 u128 128)⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4128,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1712,(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨(R Z1013 u28 28),(R u37 Z1875 37),(R u120 Z2686 120),Z3782⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z471 10),Z4073,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1536,(R u101 Z2322 101),Z3337⟩,⟨⟨(R Z824 u79 79),Z4149,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1756,Z2541,Z3641⟩,⟨(R u85 Z1065 85),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z3830⟩⟩,⟨⟨⟨Z173,Z4003,Z173,Z173⟩,(R u92 (R u91 Z1370 91) 92),(R (R Z2193 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z525 15),Z4090,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1557,Z2353,Z3436⟩,⟨Z899,Z1796,(R Z2593 u122 122),Z3694⟩,⟨(R u85 Z1109 85),(R u37 Z1970 37),Z2804,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R u85 Z1168 85),Z2029,(R u120 Z2898 120)⟩,⟨⟨Z319,Z4027,Z319,Z319⟩,(R u21 Z1455 21),Z2256,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4115,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u92 Z1643 92),Z2411,Z3515⟩,⟨(R u91 Z970 91),Z1845,Z2651,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u120 Z1217 120),(R u120 Z2056 120),(R u121 Z2937 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4045,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1512,Z2273,Z3263⟩,⟨⟨(R u15 Z743 15),Z4133,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1727,Z2470,Z3598⟩,⟨(R u92 Z1024 92),(R u101 Z1890 101),(R u120 Z2690 120),Z3787⟩⟩,⟨⟨⟨Z150,Z3991,Z150,Z150⟩,(R u121 Z1271 121),(R u10 Z2135 10),(R u121 Z3039 121)⟩,⟨⟨(R u10 Z475 10),Z4078,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1542,Z2333,Z3380⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1761,(R Z2565 u58 58),Z3654⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2771,Z3861⟩⟩,⟨⟨⟨Z178,Z4008,Z178,Z178⟩,(R u91 Z1384 91),Z2201,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z546 91),(R Z4098 u60 60),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u15 Z1573 15),Z2385,Z3446⟩,⟨Z925,Z1800,(R Z2616 u59 59),Z3710⟩,⟨Z1128,Z1983,Z2826,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u120 Z2839 120)⟩,⟨⟨Z191,Z4015,Z191,Z191⟩,(R u92 (R u91 Z1424 91) 92),Z2218,Z3178⟩,⟨⟨(R Z560 u79 79),Z4103,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1588,Z2390,Z3467⟩,⟨Z930,Z1813,Z2626,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,(R u120 Z2045 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,(R u85 Z1482 85),Z2261,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z681,(R Z4121 u60 60),Z681,Z681⟩,(R u37 (R u1 Z1672 1) 37),Z2425,Z3524⟩,⟨Z985,Z1858,(R u120 Z2678 120),Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1224 120),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨(R Z455 u74 74),Z4066,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1518,(R u37 Z2281 37),Z3322⟩,⟨⟨Z814,Z4140,Z814,Z814⟩,Z1749,(R (R Z2485 u110 110) u128 128),Z3616⟩,⟨(R u21 Z1046 21),(R u101 Z1898 101),Z2700,Z3813⟩⟩,⟨⟨⟨Z157,Z3996,Z157,Z157⟩,(R u10 Z1296 10),(R (R Z2167 u74 74) u122 122),(R u92 Z3098 92)⟩,⟨⟨(R u10 Z484 10),Z4083,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1547,Z2342,Z3412⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4161,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1771,Z2577,Z3663⟩,⟨(R u21 Z1083 21),(R Z1957 u110 110),(R u120 Z2791 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3915 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z2849⟩,⟨⟨Z287,Z4020,Z287,Z287⟩,(R u92 (R u91 Z1428 91) 92),Z2222,(R Z3183 u58 58)⟩,⟨⟨(R Z613 u74 74),Z4107,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1606,(R u15 Z2395 15),Z3505⟩,⟨Z936,Z1824,Z2641,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3934,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,(R u120 Z2049 120),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4038,Z400,Z400⟩,Z1496,Z2265,Z3251⟩,⟨⟨Z705,Z4125,Z705,Z705⟩,(R u101 (R u65 Z1698 65) 101),Z2437,Z3557⟩,⟨Z1008,Z1869,Z2682,Z3776⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1229,(R u121 Z2096 121),(R u121 Z3026 121)⟩,⟨⟨(R u10 Z465 10),Z4070,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1530,(R u101 Z2313 101),Z3328⟩,⟨⟨Z819,Z4146,Z819,Z819⟩,Z1753,(R u57 Z2490 57),Z3620⟩,⟨(R u85 Z1061 85),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),Z3821⟩⟩,⟨⟨⟨Z161,Z4000,Z161,Z161⟩,(R u92 Z1325 92),Z2181,(R u57 Z3111 57)⟩,⟨⟨(R u15 Z517 15),Z4087,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1552,Z2346,Z3432⟩,⟨Z896,Z1782,(R Z2589 u122 122),Z3670⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),(R u120 Z2795 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),Z2020,(R u120 Z2886 120)⟩,⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1436 92),Z2253,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u15 Z2401 15),Z3510⟩,⟨(R Z962 u27 27),(R Z1842 u44 44),Z2646,Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3939,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,Z1504,Z2269,(R Z3260 u128 128)⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4130 u60 60),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1723,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3568⟩,⟨(R Z1014 u28 28),(R u37 Z1879 37),Z2687,Z3783⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R Z1256 u27 27),(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨(R u10 Z472 10),Z4074,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1539,(R Z2325 u110 110),Z3339⟩,⟨⟨(R Z826 u79 79),(R Z4151 u60 60),(R Z826 u79 79),(R Z826 u79 79)⟩,Z1757,Z2560,Z3651⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),Z3833⟩⟩,⟨⟨⟨Z174,Z4004,Z174,Z174⟩,(R u92 (R u91 Z1372 91) 92),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u15 Z530 15),Z4092,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u15 Z1561 15),Z2354,Z3437⟩,⟨Z901,Z1797,Z2594,Z3696⟩,⟨(R u85 Z1110 85),(R u37 Z1971 37),Z2806,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3926,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1170 85),(R Z2034 u56 56),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4028,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1458 21),Z2257,Z3211⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4116,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u92 Z1644 92),Z2413,Z3517⟩,⟨(R u91 Z971 91),Z1846,Z2657,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z417 1),(R Z4047 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1513,Z2274,Z3317⟩,⟨⟨(R (R u15 Z746 15) u16 16),Z4134,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,Z1728,Z2479,Z3602⟩,⟨(R u92 Z1026 92),(R u101 Z1891 101),(R u120 Z2691 120),Z3789⟩⟩,⟨⟨⟨Z151,Z3992,Z151,Z151⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2138 u44 44) u58 58),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z476 10),Z4079,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1543,Z2335,Z3384⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1762,(R Z2566 u58 58),Z3656⟩,⟨Z1076,(R u101 Z1935 101),Z2773,Z3866⟩⟩,⟨⟨⟨Z180,(R Z4011 u60 60),Z180,Z180⟩,(R u91 Z1393 91),Z2203,(R u121 Z3144 121)⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,(R u91 Z1580 91),(R u15 Z2386 15),Z3449⟩,⟨Z926,Z1801,(R Z2618 u59 59),Z3712⟩,⟨Z1129,(R u101 Z1985 101),(R Z2829 u56 56),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u120 Z2840 120)⟩,⟨⟨(R Z270 u5 5),Z4016,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u91 Z1425 91) 92),Z2219,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,(R u91 Z1592 91),(R u15 Z2391 15),Z3491⟩,⟨Z931,Z1814,Z2630,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1188,Z2046,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4035,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1488 85),Z2262,(R Z3235 u64 64)⟩,⟨⟨(R u10 Z690 10),Z4122,(R u10 Z690 10),(R u10 Z690 10)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2430 u79 79),Z3525⟩,⟨Z989,Z1865,(R u120 Z2679 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1226 120),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u10 Z460 10),Z4067,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1519,(R u37 Z2285 37),Z3323⟩,⟨⟨Z816,Z4141,Z816,Z816⟩,Z1750,(R Z2486 u128 128),Z3617⟩,⟨(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,(R u10 Z1305 10),(R (R (R Z2168 u74 74) u110 110) u122 122),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1548,Z2343,Z3415⟩,⟨⟨Z883,(R Z4165 u60 60),Z883,Z883⟩,Z1773,Z2583,Z3665⟩,⟨(R u21 Z1085 21),Z1958,(R u120 Z2792 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1145 21),Z2011,Z2850⟩,⟨⟨Z288,Z4021,Z288,Z288⟩,(R u92 (R u91 Z1429 91) 92),Z2250,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1608,(R u15 Z2398 15),Z3506⟩,⟨Z943,Z1825,Z2642,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1196,Z2050,(R u57 Z2926 57)⟩,⟨⟨Z401,Z4039,Z401,Z401⟩,Z1500,Z2266,Z3257⟩,⟨⟨Z711,Z4126,Z711,Z711⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2456 u44 44) u64 64),Z3559⟩,⟨(R Z1010 u28 28),Z1870,(R u120 Z2684 120),Z3778⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,(R u121 Z2100 121),(R u121 Z3027 121)⟩,⟨⟨(R u10 Z469 10),Z4071,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1532,(R u101 Z2317 101),Z3331⟩,⟨⟨Z821,Z4147,Z821,Z821⟩,Z1754,(R u121 Z2516 121),Z3632⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨Z164,Z4001,Z164,Z164⟩,(R (R Z1339 u74 74) u122 122),Z2188,(R u57 Z3112 57)⟩,⟨⟨(R u15 Z519 15),Z4088,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1553,Z2348,Z3433⟩,⟨Z897,Z1785,(R Z2591 u122 122),Z3683⟩,⟨(R u85 Z1107 85),(R u37 Z1962 37),Z2797,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),Z2022,(R u120 Z2888 120)⟩,⟨⟨(R u15 Z308 15),Z4025,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u92 Z1446 92),Z2254,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z654,Z4113,Z654,Z654⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u15 Z2402 15),Z3512⟩,⟨(R u91 Z967 91),(R Z1843 u44 44),Z2647,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1215 120),(R u120 Z2054 120),(R u121 Z2935 121)⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,Z1507,Z2271,(R Z3261 u128 128)⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4131,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1724,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3569⟩,⟨(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),Z2688,Z3784⟩⟩,⟨⟨⟨Z146,Z3988,Z146,Z146⟩,(R u121 (R u91 Z1265 91) 121),Z2112,(R u121 Z3037 121)⟩,⟨⟨(R u10 Z473 10),(R Z4076 u60 60),(R u10 Z473 10),(R u10 Z473 10)⟩,Z1540,Z2330,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1758,(R Z2562 u58 58),Z3652⟩,⟨(R u85 Z1068 85),(R u37 Z1913 37),Z2753,Z3835⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,(R u92 (R u91 Z1373 91) 92),(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z541 91),Z4093,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1562,Z2382,Z3439⟩,⟨Z908,Z1798,Z2613,Z3707⟩,⟨(R u85 Z1111 85),(R u37 Z1972 37),Z2823,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3927,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1171 85),(R Z2035 u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z332,Z4029,Z332,Z332⟩,(R u85 Z1475 85),Z2258,Z3231⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,(R Z1656 u128 128),Z2414,Z3519⟩,⟨(R u91 Z979 91),Z1848,Z2663,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,Z2064,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1514,Z2275,Z3318⟩,⟨⟨(R (R u15 Z747 15) u16 16),Z4136,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,Z1729,(R (R Z2482 u110 110) u128 128),Z3613⟩,⟨(R u92 Z1030 92),(R u101 Z1894 101),(R u120 Z2692 120),Z3791⟩⟩,⟨⟨⟨Z152,Z3993,Z152,Z152⟩,(R u121 (R u91 Z1277 91) 121),Z2145,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z478 10),Z4080,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1544,Z2339,Z3385⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1763,(R Z2567 u58 58),Z3658⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),(R Z2776 u56 56),Z3868⟩⟩,⟨⟨⟨Z182,(R Z4012 u60 60),Z182,Z182⟩,(R u92 (R u91 Z1421 91) 92),Z2205,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z548 91),Z4100,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1583,Z2387,Z3458⟩,⟨Z927,Z1808,(R Z2619 u59 59),Z3713⟩,⟨(R u21 Z1130 21),(R u101 Z1986 101),(R Z2830 u56 56),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u120 Z2841 120)⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,(R u92 (R u91 Z1426 91) 92),Z2220,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u10 Z567 10),Z4105,(R u10 Z567 10),(R u10 Z567 10)⟩,(R u91 Z1597 91),(R u15 Z2392 15),Z3500⟩,⟨Z932,Z1817,Z2636,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1190,(R u120 Z2047 120),(R u57 Z2923 57)⟩,⟨⟨(R Z378 u16 16),Z4036,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1490 85),Z2263,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z695 u16 16),Z4123,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2432 u79 79),Z3545⟩,⟨Z992,Z1867,(R u120 Z2680 120),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3958 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1227 120),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R u10 Z462 10),Z4068,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1525,(R u37 Z2287 37),Z3325⟩,⟨⟨Z817,Z4143,Z817,Z817⟩,Z1751,(R (R Z2487 u110 110) u128 128),Z3618⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3105⟩,⟨⟨(R u15 Z513 15),Z4085,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1549,Z2344,Z3417⟩,⟨⟨Z894,(R Z4166 u60 60),Z894,Z894⟩,Z1774,Z2586,Z3666⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),(R u120 Z2793 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2016,Z2851⟩,⟨⟨Z293,Z4022,Z293,Z293⟩,(R u92 (R u91 Z1430 91) 92),Z2251,Z3193⟩,⟨⟨(R Z643 u5 5),Z4109,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1627 u16 16) u28 28),Z2399,Z3508⟩,⟨Z946,(R Z1839 u44 44),Z2644,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3937 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1199,(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,Z1501,Z2267,(R Z3258 u128 128)⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4127,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3563⟩,⟨(R Z1011 u28 28),(R u37 Z1873 37),(R u120 Z2685 120),Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R u121 Z3028 121)⟩,⟨⟨(R u10 Z470 10),Z4072,(R u10 Z470 10),(R u10 Z470 10)⟩,Z1533,(R u101 Z2320 101),Z3333⟩,⟨⟨Z822,Z4148,Z822,Z822⟩,Z1755,Z2537,Z3639⟩,⟨(R u85 Z1064 85),(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,(R u92 (R u91 Z1369 91) 92),(R (R Z2191 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨Z521,Z4089,Z521,Z521⟩,(R u15 Z1556 15),Z2351,Z3434⟩,⟨Z898,Z1791,(R Z2592 u122 122),Z3689⟩,⟨(R u85 Z1108 85),(R u37 Z1969 37),Z2799,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),Z2026,(R u120 Z2897 120)⟩,⟨⟨(R u15 Z318 15),Z4026,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1447,Z2255,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z663,Z4114,Z663,Z663⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2409,Z3514⟩,⟨Z969,(R Z1844 u44 44),Z2650,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,Z2055,(R u121 Z2936 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4044,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1511,Z2272,(R Z3262 u128 128)⟩,⟨⟨(R u15 Z742 15),Z4132,(R u15 Z742 15),(R u15 Z742 15)⟩,Z1726,Z2466,Z3570⟩,⟨(R u92 Z1020 92),(R u101 Z1889 101),Z2689,Z3786⟩⟩,⟨⟨⟨Z149,Z3989,Z149,Z149⟩,(R u121 Z1268 121),Z2117,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z474 10),Z4077,(R u10 Z474 10),(R u10 Z474 10)⟩,Z1541,Z2332,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1760,(R Z2563 u58 58),Z3653⟩,⟨(R u85 Z1069 85),(R u101 Z1932 101),Z2770,Z3854⟩⟩,⟨⟨⟨Z177,Z4007,Z177,Z177⟩,(R u92 (R u91 Z1375 91) 92),Z2198,(R u121 Z3138 121)⟩,⟨⟨Z542,(R Z4097 u60 60),Z542,Z542⟩,(R u15 Z1563 15),Z2383,Z3445⟩,⟨Z922,Z1799,(R Z2615 u59 59),Z3708⟩,⟨(R u85 Z1112 85),(R u37 Z1974 37),Z2824,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3928,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1180,Z2042,(R u120 Z2908 120)⟩,⟨⟨Z336,(R Z4031 u60 60),Z336,Z336⟩,(R u85 Z1478 85),Z2259,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u10 Z677 10),Z4118,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1659,Z2416,Z3521⟩,⟨(R u91 Z980 91),Z1849,(R u120 Z2674 120),Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4049,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1515,Z2276,Z3319⟩,⟨⟨(R (R u15 Z748 15) u16 16),(R Z4138 u60 60),(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,Z1734,(R Z2483 u110 110),Z3614⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),Z2693,Z3792⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,(R u121 Z1280 121),(R (R Z2164 u110 110) u122 122),(R u92 Z3087 92)⟩,⟨⟨(R u10 Z479 10),Z4081,(R u10 Z479 10),(R u10 Z479 10)⟩,Z1545,Z2340,Z3395⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1765,Z2570,Z3660⟩,⟨(R u21 Z1078 21),(R u101 Z1938 101),(R Z2777 u56 56),Z3873⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R u92 (R u91 Z1422 91) 92),Z2214,Z3155⟩,⟨⟨(R u91 Z554 91),Z4101,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1584 91),Z2388,Z3460⟩,⟨Z928,Z1810,(R Z2620 u59 59),Z3715⟩,⟨(R u21 Z1131 21),(R u101 Z1987 101),(R u120 Z2837 120),Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
