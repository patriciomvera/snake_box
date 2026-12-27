import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2752872 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 139653278580836) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 1712209) (lf 17114783975)) (node (lf 110510650499207) (lf 3288703017) (lf 1108007568553853078) (lf 3227943)) (node (lf 86321931657363) (lf 581699) (lf 140202699612375) (lf 10469228572)) (node (lf 119859250946194) (lf 128106595147973) (lf 136904835899561) (lf 13087703092))) (node (node (lf 2483101701) (lf 101716705222823) (lf 123709085524113) (lf 8523833403)) (node (lf 86321394720901) (lf 12550840499) (lf 6510321755) (lf 3244363)) (node (lf 6641530511650192507012) (lf 97926681079912863791333380) (lf 141302345474209) (lf 286750)) (node (lf 17044175241230) (lf 647235) (lf 7315693613) (lf 14362894422))) (node (node (lf 1105927) (lf 1433763) (lf 8043744303020015894674) (lf 141304358953199)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 123709890928797) (lf 9663922192)) (node (lf 118207768879251) (lf 47834058006599) (lf 59380406452260) (lf 11275624488)) (node (lf 1466531) (lf 7315497029) (lf 140203773452463) (lf 123158724870216))) (node (node (lf 13356032135) (lf 15906218125) (lf 990909030104334484) (lf 3227907)) (node (lf 29138736029715) (lf 136351858458792) (lf 53332689936415) (lf 10200793112)) (node (lf 101715631349909) (lf 127008023109831) (lf 128108608413863) (lf 17046683683)) (node (lf 125905424130181) (lf 7449747535) (lf 679987) (lf 125358687682646)))) (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 53331750395977) (lf 136905775456441)) (node (lf 84122371432581) (lf 3288670225) (lf 6241869851) (lf 3260715)) (node (lf 117108525670547) (lf 1630403) (lf 1144036915530088654) (lf 10469531676)) (node (lf 121506840682651) (lf 128106595147913) (lf 1049465172316979368) (lf 123157382692916))) (node (node (lf 4630683653) (lf 128105521225897) (lf 1728595) (lf 1144052309766652090)) (node (lf 918828892453707908) (lf 1482805) (lf 6510321749) (lf 3211615)) (node (lf 47830433718291) (lf 112713432342661) (lf 1153045214564941984) (lf 548894)) (node (lf 123705863938201) (lf 1695949) (lf 7315693613) (lf 15302418532))) (node (node (lf 2617434119) (lf 1925307) (lf 50583239802948) (lf 9445881521099734106334)) (node (lf 1543675923) (lf 846776247694688404) (lf 1008927827197329564) (lf 9664225296)) (node (lf 117657945956486) (lf 56629748359175) (lf 1044961022799544484) (lf 1597603)) (node (lf 55528357437477) (lf 15906513101) (lf 1076488969238724782) (lf 15772221512))) (node (node (lf 40133852209159) (lf 11879702695) (lf 51682885648454) (lf 3326211)) (node (lf 46732801122323) (lf 16845873339) (lf 69825364451359) (lf 10201096216)) (node (lf 828746454143238280) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 13087604776)) (node (lf 6641602578041397330052) (lf 7449731087) (lf 2023635) (lf 16644751446)))) (node (node (node (node (lf 1335431) (lf 17047576702) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 6510223433) (lf 140754200477880)) (node (lf 110512261111941) (lf 97318457409704) (lf 14832853147) (lf 3178821)) (node (lf 117108525703317) (lf 46734412161093) (lf 6510329948) (lf 117658213859356)) (node (lf 121506840682637) (lf 128107132035209) (lf 876643) (lf 15772057652))) (node (node (lf 11074084997) (lf 8560118005452542083208) (lf 6107619411) (lf 884828)) (node (lf 113811198713999) (lf 29140413874196) (lf 6241820749) (lf 3309923)) (node (lf 1677910023) (lf 125908377247941) (lf 106993846205060452603936802) (lf 14362001438)) (node (lf 123156108116120) (lf 1695939) (lf 1957999) (lf 1925187))) (node (node (lf 10134560903) (lf 7315234829) (lf 50583239688212) (lf 9445881518900173848766)) (node (lf 12013707411) (lf 409622) (lf 1826911) (lf 117657408552976)) (node (lf 13745371906056) (lf 98531217785703672605851654) (lf 61029808136231) (lf 14362632278)) (node (lf 55528894341157) (lf 13758931085) (lf 60480387940400) (lf 123159530176596))) (node (node (lf 40133852209157) (lf 12819226791) (lf 423386199232135190) (lf 3178773)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 69825364353055) (lf 117657945423896)) (node (lf 50029859676187) (lf 44535120453641) (lf 9076870067985174806694) (lf 123156577386536)) (node (lf 3154452519) (lf 14027448463) (lf 2056371) (lf 15033262176)))) (node (node (node (lf 873787397950718084) (lf 22542538801160) (lf 123709085573265) (lf 1040507)) (node (lf 110512261243017) (lf 3959857203) (lf 16846119067) (lf 3227975)) (node (lf 99516339626117) (lf 55530236715013) (lf 141302345490653) (lf 10469859356)) (node (lf 8117414157133615939732) (lf 1044945627757707400) (lf 1925347) (lf 13423370312))) (node (node (lf 11074183301) (lf 1433773) (lf 14295916691) (lf 8523825246)) (node (lf 114910844559503) (lf 101716973740181) (lf 123709890978005) (lf 3252619)) (node (lf 5838659603) (lf 7822338331541218279556) (lf 59930162274341) (lf 876574)) (node (lf 417827) (lf 1053962173398220994) (lf 8523735119) (lf 17046683715))) (node (node (lf 11208351879) (lf 12684992677) (lf 121510330671253) (lf 17249059040)) (node (lf 14161240211) (lf 136901614280873) (lf 53332690001999) (lf 15771762704)) (node (lf 1677885448) (lf 113812943986823) (lf 60480052314150) (lf 15436374118)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 1007699) (lf 15772319828))) (node (node (lf 40134926016521) (lf 16040452239) (lf 1108007568553951430) (lf 3178789)) (node (lf 46732801187861) (lf 103916332482716) (lf 140202833862875) (lf 10201423896)) (node (lf 120409073885339) (lf 40136872591368) (lf 136904835915977) (lf 15771959336)) (node (lf 56627600613383) (lf 16040845519) (lf 1126035161941164210) (lf 126459138850916))))) (node (node (node (node (node (lf 548883) (lf 15435915366) (lf 548883) (lf 548883)) (lf 96218610196615) (lf 53331750412361) (lf 17114783959)) (node (lf 92919001325703) (lf 401453) (lf 9076798001593970114710) (lf 3309863)) (node (lf 99516071190675) (lf 680003) (lf 140202699579599) (lf 10940022812)) (node (lf 1286173) (lf 110514274869385) (lf 128108474212521) (lf 109963242962996))) (node (node (lf 4630585349) (lf 101716168335497) (lf 1008921229322191048) (lf 17114816731)) (node (lf 95118293082253) (lf 12148170899) (lf 6241869909) (lf 3293515)) (node (lf 1237015) (lf 97926681115943859833552900) (lf 141302345375905) (lf 1335326)) (node (lf 51679127093270) (lf 745551) (lf 893005) (lf 15033172035))) (node (node (lf 1543577607) (lf 1532079) (lf 1744981) (lf 141304358887647)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 123709890863261) (lf 10939924496)) (node (lf 118207768879239) (lf 56630151028807) (lf 128108474179749) (lf 12080930868)) (node (lf 1859747) (lf 7315628109) (lf 131407143362735) (lf 125357748158536))) (node (node (lf 7305658333200028598407) (lf 1433647) (lf 120960574849172) (lf 3252619)) (node (lf 46730922074131) (lf 136351858360472) (lf 69825498701855) (lf 10939990040)) (node (lf 6789122479188201341064) (lf 118211393151111) (lf 127008828350631) (lf 17046986878)) (node (lf 125906229502117) (lf 6375989319) (lf 67076786634802) (lf 126458199326806)))) (node (node (node (node (lf 1335429) (lf 2031723) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 5436448841) (lf 141303956185273)) (node (lf 110510650499205) (lf 401425) (lf 14967087323) (lf 3309867)) (node (lf 117110136283283) (lf 1728707) (lf 1843297) (lf 13087506460)) (node (lf 121508719730843) (lf 128107132035269) (lf 1925227) (lf 125356405981236))) (node (node (lf 4630814725) (lf 6789194545579406164104) (lf 5839167571) (lf 8188166236)) (node (lf 25840603750407) (lf 29140480991253) (lf 53332555767837) (lf 3244383)) (node (lf 17044108140551) (lf 125908377215173) (lf 1153045214564843680) (lf 1597470)) (node (lf 123705863938193) (lf 1679555) (lf 7315497005) (lf 15435874371))) (node (node (lf 4764917767) (lf 1053944579064430754) (lf 50583239802900) (lf 9445881521099734106302)) (node (lf 1812111379) (lf 846777897163456660) (lf 1008927827197264028) (lf 13087408144)) (node (lf 117657878806662) (lf 56630687948871) (lf 1062975421309026468) (lf 13422362659)) (node (lf 29139809902597) (lf 14027432077) (lf 1144045712696787118) (lf 16644636744))) (node (node (lf 40134925950983) (lf 12819243183) (lf 51682885648406) (lf 3350935)) (node (lf 15944596496389) (lf 12819325107) (lf 69825364418639) (lf 13087473688)) (node (lf 828750302635278472) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 109962437656616)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 2023603) (lf 139652339056726)))) (node (node (node (node (lf 1597575) (lf 17047683198) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 5436416017) (lf 136905708339384)) (node (lf 92919001391241) (lf 97318457409680) (lf 16846151899) (lf 3227973)) (node (lf 99516071190661) (lf 55530505183301) (lf 53332622934096) (lf 123155772080156)) (node (lf 121508719763613) (lf 1044949476249747652) (lf 1007723) (lf 16644472884))) (node (node (lf 13221568645) (lf 8560118009301034123400) (lf 5839151123) (lf 2089087)) (node (lf 113261375774854) (lf 3557064724) (lf 6241820701) (lf 3342691)) (node (lf 47830433718279) (lf 117111747289221) (lf 15504023779) (lf 15033171998)) (node (lf 123156108116112) (lf 1794255) (lf 8523735143) (lf 1597547))) (node (node (lf 11208302727) (lf 11879686309) (lf 121510330785989) (lf 9408965512754617893054)) (node (lf 14161191059) (lf 3355754518) (lf 53332690034775) (lf 123154966773776)) (node (lf 1677901844) (lf 98531217821735768159698950) (lf 60480052543558) (lf 15033720928)) (node (lf 55528894275589) (lf 15906611405) (lf 7382630448) (lf 125358553464916))) (node (node (lf 40134925950981) (lf 11745419407) (lf 118211661586583) (lf 3277077)) (node (lf 46730922074117) (lf 103916399665309) (lf 105785658228184424664121374) (lf 123155503644696)) (node (lf 10404369013426366930962) (lf 43985364631620) (lf 136904835916005) (lf 125355600674856)) (node (lf 56628003282983) (lf 14966972615) (lf 1859795) (lf 15772418144)))) (node (node (node (lf 1089541) (lf 26391030841352) (lf 123709085556937) (lf 1007707)) (node (lf 6198790635083801870468) (lf 3557187603) (lf 9224371956933029675162) (lf 3342663)) (node (lf 117108525670533) (lf 55531042086981) (lf 141302345490641) (lf 15771861020)) (node (lf 8117414155484147122316) (lf 1044949476249747592) (lf 2056427) (lf 14227767363))) (node (node (lf 13221666949) (lf 1417379) (lf 14698602707) (lf 8523726942)) (node (lf 114910844690577) (lf 103915996995749) (lf 123709890977949) (lf 3187075)) (node (lf 2080563207) (lf 8412634141899923931268) (lf 59380406698052) (lf 1925150)) (node (lf 811043) (lf 1679437) (lf 8523735087) (lf 17047249022))) (node (node (lf 13355835527) (lf 11611185293) (lf 120960574963908) (lf 17249009888)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 69825498701911) (lf 16644177936)) (node (lf 101715094462613) (lf 127008023060679) (lf 495452590436827174) (lf 1335403)) (node (lf 125905692598437) (lf 1695823) (lf 1007667) (lf 16644735060))) (node (node (lf 40134926082057) (lf 1450033) (lf 999917328870719638) (lf 3227941)) (node (lf 46732801122309) (lf 12819316910) (lf 123710025162959) (lf 15771828248)) (node (lf 102265051635858) (lf 43985364631560) (lf 136904835915945) (lf 16644374568)) (node (lf 3154436103) (lf 14966972559) (lf 17114800375) (lf 15301697636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772467302) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 5436465225) (lf 16577781975)) (node (lf 110511187370119) (lf 3288670225) (lf 1794139) (lf 3195179)) (node (lf 117108257235091) (lf 811075) (lf 1008928926708973774) (lf 92369446043676)) (node (lf 51129237069845) (lf 128107132035271) (lf 136904835670185) (lf 116560312827956))) (node (node (lf 4630618117) (lf 101716168319113) (lf 941365585509941392) (lf 17114816699)) (node (lf 112710479126669) (lf 12550824083) (lf 6241869853) (lf 3342667)) (node (lf 17044108140563) (lf 117111747322053) (lf 1153045214564942032) (lf 11274616862)) (node (lf 51679127060494) (lf 745539) (lf 892973) (lf 15033983072))) (node (node (lf 2617319431) (lf 1925295) (lf 51132995624981) (lf 141304358887615)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 121510330736797) (lf 92368640737296)) (node (lf 83573018345606) (lf 56630687899719) (lf 1062977070778040516) (lf 548899)) (node (lf 1351717) (lf 14027432133) (lf 140203773255855) (lf 126457259802696))) (node (node (lf 1122313) (lf 3288719399) (lf 1761367) (lf 3260675)) (node (lf 29139004465171) (lf 67074169126938) (lf 69825364451415) (lf 92369177608216)) (node (lf 720660063086346376) (lf 127007486173319) (lf 131407143297191) (lf 98967321215016)) (node (lf 125905692565637) (lf 7449731143) (lf 2056439) (lf 14362173526)))) (node (node (node (node (lf 1597573) (lf 2031851) (lf 1597573) (lf 1597573)) (lf 1035923583082487970) (lf 6510223437) (lf 140754200477928)) (node (lf 92919001325701) (lf 97318524493969) (lf 14832853203) (lf 3326251)) (node (lf 86321931657349) (lf 1859779) (lf 53332690051153) (lf 109961632350236)) (node (lf 121506840682645) (lf 114912455598217) (lf 893035) (lf 126455917625396))) (node (node (lf 9463472261) (lf 8560118009301034123428) (lf 6107603027) (lf 999532)) (node (lf 9961593105863934074886) (lf 3557179428) (lf 6510321741) (lf 3318163)) (node (lf 2080579607) (lf 117111478853765) (lf 1153045214430625952) (lf 13422362654)) (node (lf 123705863905425) (lf 1794253) (lf 130307497500845) (lf 15436636262))) (node (node (lf 4765048839) (lf 3288703013) (lf 46734747664404) (lf 9445881521099733975230)) (node (lf 10134659219) (lf 3422871575) (lf 995415378645057692) (lf 109960827043856)) (node (lf 1253401) (lf 56630687883271) (lf 1062977070777794724) (lf 13423108168)) (node (lf 55528894308389) (lf 14832738501) (lf 7382859856) (lf 139651399532616))) (node (node (lf 13745036271621) (lf 11879702671) (lf 47834259308566) (lf 3326217)) (node (lf 29139004497941) (lf 12819325083) (lf 52232641437727) (lf 109961363914776)) (node (lf 828750302635262088) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 116559507521576)) (node (lf 8412526040113556504708) (lf 14966989007) (lf 2056419) (lf 125359358771296)))) (node (node (node (lf 1335443) (lf 216195324652584968) (lf 6510223377) (lf 140754200363192)) (node (lf 110511187435657) (lf 1466419) (lf 14967070875) (lf 3342661)) (node (lf 117108257235077) (lf 55531042054213) (lf 6510329936) (lf 125354795368476)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 1941739) (lf 139650057355316))) (node (node (lf 11074117765) (lf 8560118009301034107016) (lf 14430150867) (lf 69827176546398)) (node (lf 360314359609671692) (lf 103916265447603) (lf 6241755165) (lf 3285391)) (node (lf 5838675991) (lf 125907840311429) (lf 8634112179769926238370) (lf 15301640222)) (node (lf 303139) (lf 1925327) (lf 7449927759) (lf 2031683))) (node (node (lf 13355786375) (lf 12685025453) (lf 121510330785941) (lf 141304358969569)) (node (lf 10403111059) (lf 311318) (lf 69825498701915) (lf 125353990062096)) (node (lf 13745371906056) (lf 118211393167559) (lf 60480052543526) (lf 15301640227)) (node (lf 88255274378863047984037892) (lf 14832738445) (lf 7248412720) (lf 126458065109076))) (node (node (lf 22541666230281) (lf 16040452263) (lf 122609976533143) (lf 3277083)) (node (lf 46732801155093) (lf 103915996946589) (lf 105785658223678075989245982) (lf 125354526933016)) (node (lf 102814874558611) (lf 360328107062231048) (lf 128108608659657) (lf 126455112319016)) (node (lf 2751782919) (lf 16040714439) (lf 1859763) (lf 16644833376)))) (node (node (node (lf 872488965) (lf 26391030824968) (lf 114912724066449) (lf 1007675)) (node (lf 7379454313395251101828) (lf 483379) (lf 1810525) (lf 3162443)) (node (lf 117110136348821) (lf 55531042021381) (lf 141302345490593) (lf 16644276252)) (node (lf 8117414157133615890572) (lf 1044949476249731208) (lf 1941613) (lf 14228676692))) (node (node (lf 13221798021) (lf 1532077) (lf 14430134419) (lf 141304358985967)) (node (lf 6493974569610265067656) (lf 103916265447589) (lf 121510733455517) (lf 3219847)) (node (lf 5838725143) (lf 8412670172895966150788) (lf 59380406698020) (lf 2031646)) (node (lf 1351843) (lf 5436448837) (lf 110621361574202983892762670) (lf 116561655005256))) (node (node (lf 11208417415) (lf 15906218149) (lf 120960574963860) (lf 3162371)) (node (lf 1220629) (lf 136901614182553) (lf 53332690001951) (lf 139647641436176)) (node (lf 101715631349911) (lf 118210990497927) (lf 128108608643271) (lf 1925283)) (node (lf 99517145063557) (lf 5436465223) (lf 811091) (lf 139652204838996))) (node (node (lf 79790579942186610048679940) (lf 401455) (lf 1108007568553951382) (lf 3309861)) (node (lf 83418980732527781374738436) (lf 1597507) (lf 140202833862871) (lf 16644243480)) (node (lf 119857237680274) (lf 43985364615176) (lf 128108608430249) (lf 139649252048936)) (node (lf 6912598055) (lf 16040714383) (lf 16712130791) (lf 15772450916))))) (node (node (node (node (node (lf 1106053) (lf 16644882534) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 6510223439) (lf 141303956299961)) (node (lf 110512261111943) (lf 401449) (lf 6376104027) (lf 3244331)) (node (lf 99516339626131) (lf 1614019) (lf 1144037465621479630) (lf 98966515908636)) (node (lf 50579481198604) (lf 114912455614601) (lf 1117020816129425576) (lf 117659824472116))) (node (node (lf 2483200005) (lf 128104447385737) (lf 1008921229322190992) (lf 16846119099)) (node (lf 112710479093893) (lf 837768498751226002) (lf 53332555767885) (lf 3178845)) (node (lf 1677910035) (lf 125907840344261) (lf 1013431976714698912) (lf 12080021534)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 7315693645) (lf 15301640259))) (node (node (lf 4764803079) (lf 1532067) (lf 51132995510293) (lf 140204578824415)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 1008927827197329612) (lf 98965710602256)) (node (lf 117657945956498) (lf 47833655336967) (lf 1062977070778040484) (lf 1335363)) (node (lf 29140078370853) (lf 14832771277) (lf 1144045712696983758) (lf 13422649416))) (node (node (lf 22541666164743) (lf 7449468967) (lf 52232641372183) (lf 3293443)) (node (lf 46731190509587) (lf 12685107355) (lf 52232909938719) (lf 98966247473176)) (node (lf 828750302635278484) (lf 127008023044231) (lf 9076870068535266394310) (lf 11274838056)) (node (lf 125906229436549) (lf 7449862223) (lf 2023651) (lf 15772336214)))) (node (node (node (node (lf 1204359) (lf 17046683755) (lf 1204359) (lf 1204359)) (lf 1035923583015338118) (lf 53331750395921) (lf 1153058410315186360)) (node (lf 110511187370117) (lf 97318390276241) (lf 16846135515) (lf 3350935)) (node (lf 99516339658901) (lf 1613893) (lf 53332622934096) (lf 116558702215196)) (node (lf 103914654638221) (lf 128106595131529) (lf 909419) (lf 12080472116))) (node (node (lf 10000343173) (lf 8560081976655523119240) (lf 5704933395) (lf 999516)) (node (lf 113809185431687) (lf 3557179412) (lf 6510321693) (lf 3228003)) (node (lf 47830836387863) (lf 125907571875973) (lf 6913040483) (lf 14227767326)) (node (lf 88521156264080) (lf 1925325) (lf 130307833036972) (lf 876611))) (node (node (lf 9597689991) (lf 7315234853) (lf 414377900465750036) (lf 9445881521099197104318)) (node (lf 10403094675) (lf 409638) (lf 1008927826794610844) (lf 116557896908816)) (node (lf 13745439023113) (lf 98530627489893313900199942) (lf 1892455) (lf 14228414548)) (node (lf 55528088969221) (lf 15906480325) (lf 7382859824) (lf 117661971955796))) (node (node (lf 22541666164741) (lf 16040468655) (lf 51682885550102) (lf 3211535)) (node (lf 46731190542357) (lf 16845889723) (lf 69825364418591) (lf 116558433779736)) (node (lf 32437673631771) (lf 1646665) (lf 9076870068535266164902) (lf 117659019165736)) (node (lf 1368103) (lf 16040730831) (lf 2056403) (lf 126458870415456)))) (node (node (node (lf 1597587) (lf 26391030841380) (lf 123709085573321) (lf 2056315)) (node (lf 110512261177481) (lf 434227) (lf 14698569883) (lf 3211591)) (node (lf 117110136316053) (lf 46734143692805) (lf 6510313552) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 8560226109437932765320) (lf 1958123) (lf 13422362691))) (node (node (lf 13221601413) (lf 10994736881380318609442) (lf 14698586323) (lf 8523825262)) (node (lf 360314359609671688) (lf 101716973740197) (lf 105180088500219139439820828) (lf 3342703)) (node (lf 2080563219) (lf 125908377182341) (lf 1876069) (lf 15435874334)) (node (lf 319523) (lf 1794243) (lf 7449927727) (lf 2031811))) (node (node (lf 10134610055) (lf 15906250925) (lf 117112149942421) (lf 17249059064)) (node (lf 12013723795) (lf 101716973658265) (lf 53332690034719) (lf 126453501706256)) (node (lf 1677901832) (lf 127007486189767) (lf 56631426072614) (lf 15302156388)) (node (lf 88255274414894044026257412) (lf 15906480269) (lf 1007715) (lf 14227955796))) (node (node (lf 40133852274697) (lf 16040583343) (lf 135804653068439) (lf 3326235)) (node (lf 29139004465157) (lf 103916332548268) (lf 123710025195735) (lf 126454038577176)) (node (lf 120407060603027) (lf 360328107062231048) (lf 128108608659625) (lf 11275165736)) (node (lf 6912548903) (lf 13893165199) (lf 1728691) (lf 139653010145376)))) (node (node (node (lf 1409359877) (lf 101716168335525) (lf 123709085556881) (lf 8523833435)) (node (lf 7379454317793297612932) (lf 417811) (lf 53332555817045) (lf 3195211)) (node (lf 117110136283269) (lf 97926090784102505085681668) (lf 141302345474257) (lf 139648446742556)) (node (lf 52228882882575) (lf 647245) (lf 893029) (lf 14362001475))) (node (node (lf 7231862348606289805445) (lf 1925293) (lf 14698569875) (lf 141304358985951)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 123709890928845) (lf 83572547584016)) (node (lf 5838659591) (lf 1630279) (lf 55531914428452) (lf 17046683678)) (node (lf 1368227) (lf 6241787981) (lf 140203773452495) (lf 117661166649416))) (node (node (lf 13355901063) (lf 15906349229) (lf 117112082825364) (lf 3187075)) (node (lf 15944596496403) (lf 101716906541208) (lf 69825498701903) (lf 85772107743256)) (node (lf 101715094462601) (lf 127007083520135) (lf 131407277777095) (lf 2031779)) (node (lf 125906229469349) (lf 6376005711) (lf 811059) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 3288703017) (lf 1108003719927611542) (lf 3211559)) (node (lf 83418980840616371454885892) (lf 565315) (lf 140202833862863) (lf 139648178307096)) (node (lf 119859250954395) (lf 114912455614661) (lf 136904835899593) (lf 12080144436)) (node (lf 6912532487) (lf 8781650092566125265038) (lf 16712130775) (lf 16644866148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18e240ac34508d1 0x10ac23548178c32 0x96412d81949033 0x167c18a85409037) (w 0x2140478018903b 0x208626e846e903f 0xa5c411c0f5055d 0x180c2818478904b)) (q (w 0x20a607a8152904f 0x12415c4e3102d 0x54a416c06700de 0x16cc31b482f826a) (w 0x17a42f786489063 0x67417381809067 0x176c1684835832e 0x11aa41cc639106f))) (q (q (w 0x42400c483b8bc2 0x20f622d845d0076 0x4f441fc29705a1 0x210e215844a9083) (w 0xdaa422c60308f9 0x211e23d847d0c0a 0x11b2424c6190c5d 0x2136215884b827a)) (q (w 0x4f4427c4ef08d5 0x17a424048518856 0x13ec1aa847b88f6 0x214e196845e8903) (w 0x3b41574855823e 0x2086097882090af 0x154a42cc2d90c25 0x45c22e485b8a5e)))) (q (q (q (w 0x217e2c2861490bb 0x1af434f486185ba 0xb5c16d877a90c7 0x1bd42bf86fc90cb) (w 0x160c2a248678dda 0x21ae1ad856c90d3 0x18d2436c35b08fd 0xc9422d486f8bb2)) (q (w 0x1d9416e879290e3 0xd7423d486590ca 0x21d616c885e90e7 0x1c1243bc4fd10e5) (w 0x1c3a43cc71d05ba 0xb1243dc707022e 0xc94231487d8bd6 0x17ec2ff87ea90ff))) (q (q (w 0x1db408b87649103 0x1e5408b87dc9107 0x1a2c35686a2910b 0x1842443c237074e) (w 0x1f2c3df88898bfe 0x223608580189117 0x62447c5850c25 0x19ac346489186ba)) (q (w 0x17fc309468d846e 0x225621a845c9127 0x1e1244bc0610461 0x21ee43d810f0222) (w 0x226625e84c50771 0x226e1cc83c50735 0x1ede3af87b70031 0xc94262810908c5))))) (q (q (q (q (w 0x227e2cf86f4913b 0x2242450c2d90c1d 0x6fc11848918612 0x13dc43948a3837a) (w 0x229e30f8638914b 0x1842345c68b046d 0x127429648a98bf6 0x1dc416e87f49157)) (q (w 0x122c1e683b8915b 0x10fc0bb849a915f 0x50c0a080189163 0x1c8c39580189167) (w 0x61e25781868e47 0x123c2fc829505a5 0x117422f83cd0772 0x1cae09187c903de))) (q (q (w 0x1e0c45ac297055d 0x33400c811f116f 0x6fc423872b01ba 0x12bc317472b886a) (w 0x20f644c883c908f 0x1e0c446c11f1119 0xf3422f80dd116a 0x1f2421a848b0772)) (q (w 0x42c45b4899837e 0x116c06e803b0032 0x10d4395889908ba 0x17f418483690f7a) (w 0x1cae2b18061037e 0x22d244cc59f0c61 0xc416448b781da 0x118c1e382f9073a)))) (q (q (q (w 0x10e41dc8019064a 0x17e245cc5f7086e 0xee415188bb891e 0x117419683250032) (w 0x22e644688b908be 0x1314192811b08c5 0x10dc21c83b90032 0x131443f48bd907a)) (q (w 0x230621b83b9117f 0xc941ce83c708c5 0x10dc21c83b9103e 0x230e3298658903f) (w 0xc941dc848b091e 0xc2440f845f08ba 0x4540828018903f 0x207e184881f118b))) (q (q (w 0x132a463c0650739 0x117441e8333091e 0x22bc22e48c988be 0x231646288af88be) (w 0x90c249863f0c51 0x231423e48cb848a 0xb6c3c248cd886a 0x232445948cf8dde)) (q (w 0x1bd2459c43502b6 0x23262ce859f0a8e 0x5b2468c297059d 0xf3c2d748d3821a) (w 0x6fc1ab881e91ab 0x207e2b2856100c2 0x17e246bc32b0a91 0x47446046278c4e)))))) (q (q (q (q (q (w 0x8e412188b9107a 0x84416f48b98416 0x23660f788d09183 0xb6445c48db8dce) (w 0x236c45cc613037e 0x1842fe830906ae 0x237637d85630ac2 0x237e2fc8295059d)) (q (w 0x1b82464c1c51191 0x33400c48e189ba 0x116c22e847d0076 0x238e21a848f0926) (w 0xa1c10b88c90ba9 0x71410b48c98822 0xda421a883c91cb 0x239e03081bf0612))) (q (q (w 0xdca474c2df0c25 0x7bc46448eb861e 0x184c16c86e50dda 0x23b62ed86389193) (w 0x236a477c4db059e 0x158c2b085fd1192 0x4f437048c991ba 0x237603c86be91b7)) (q (w 0x1a1c478c6b90cc1 0x9742d748f3800a 0x8d247ac5450a92 0x23de2d7825704ba) (w 0xe9c00288f10d41 0x23e6256850e91e3 0xab247dc33711e9 0x1ae435048fd852e)))) (q (q (q (w 0x24062eb853c91ff 0x1122481c30f0891 0x73429f4905862a 0x24262718514920f) (w 0x36a334c66b0cd1 0x95c46a466b8546 0x77c2a382350a92 0x177429d48d585b2)) (q (w 0x145a486c4491217 0x2446254890f8822 0x11a2489c8c90dde 0x238419f89158856) (w 0x244c376835b0de2 0x85a464c8c90dde 0x13442344913839a 0x24662fe860c922f))) (q (q (w 0x167c3f0491b8ac2 0x9a4110820a923b 0x247e312824a8443 0xdea490c2870435) (w 0x249603d89238822 0x18b2493c13508dd 0x4bc0ab49298b4a 0x24b62cf862c9257)) (q (w 0x1452497c07b06f5 0x3bc3834931882a 0x18bc2ec844a9267 0x198c3308004926b) (w 0x24e62cf862a926f 0x177449dc59f0a75 0x167c3e1493d8892 0x250603a8156927f))))) (q (q (q (q (w 0xde24a1c03d03d1 0xc543c5494580f6 0xf0431549478f06 0x2526102824a8783) (w 0x1f0a4a5c50b0cb1 0x8da4a6c31d062e 0xf3c19c48f391e6 0x23542a385490066)) (q (w 0x90c105494f83be 0xa8c1d685f90c52 0xf400c8339087a 0x6fc18485450a8e) (w 0x1d410a495180c2 0x85649286cd050e 0x8544a9c90f0ed5 0x92c13982690182))) (q (q (w 0xf442fc89510c4a 0x10f415183af078a 0x78c00c8339013e 0x151c01e81c503be) (w 0x6fc19f83090a8a 0x18aa1d7c06103de 0x10f415185f90c2e 0x6fc18481e70032)) (q (w 0x16ba4a8c59d00c2 0x15241e7820b0472 0xebc2ca894f12a2 0xebe03081bf0612) (w 0x3d44a7c5db055d 0x243c3c149518c5e 0xebc254882512ab 0x23242b185610bfa)))) (q (q (q (w 0xebe254835b0886 0x23224abc41106e5 0x8da4acc4a912a2 0x176c31546878d0e) (w 0x112c2ec862a92b7 0x24443e1859f0952 0x175c29d495d86b6 0x258635083a692bf)) (q (w 0x92a4aec3af12b9 0x21624b1c2f505e6 0x18ba4b2c5610bfa 0x25a622489678bb2) (w 0xe9c4b5c61b0c55 0x198c3508407081a 0x134432946618cc2 0x1984416821a8cc7))) (q (q (w 0x1dac49f82870a2e 0x243c3cb87c70e96 0xd6c4b284a903de 0x25644ae895501c6) (w 0xd6c46484a9075e 0x198618a8372875f 0x244a350c23d05f5 0xc404f482d850e)) (q (w 0x244e12c82c4813f 0x24ca4aac12d1051 0x1054366493381ea 0x2840ce495d8822) (w 0x25be09682d492db 0x124b8c0ef08a1 0x11b232ec65f0cba 0x10ac19f865f826a))))))) (q (q (q (q (q (q (w 0x25d626e872692e7 0x194a4bbc42b0cbd 0x166c48f4917922e 0x144430b8662923f) (w 0x25943c346638c5e 0x23241d7897312b2 0x12a4331894a875f 0x17f41d7820b04e2)) (q (w 0x246c2b28061037e 0x256606e8152875f 0x178416949738246 0x25ee4b7873092f3) (w 0x25f609a812d0e61 0x1ef2110c1bf0441 0x24943df497f924a 0x10443df49818ede))) (q (q (w 0xc241ab88b89307 0x158c2b080610bfa 0x26160df820a9173 0x25e4236498780c2) (w 0xcfc3b78979826a 0xee424788de9313 0x10d422e845f079a 0x158c0f7830906c2)) (q (w 0x7bc2fe89890ef2 0x6fc030888d1192 0x152246fc9650612 0x17c44614989866e) (w 0x262e2f0846c9187 0x7bc19f89791301 0x91445c89651192 0x10d441e82f89303)))) (q (q (q (w 0x6fc184898106c2 0x914121823900c2 0x26061518144907b 0xf341dc848f0bf2) (w 0x22bc22e845f08fa 0x158c2fe8361086a 0xc240df8061111a 0xf400c48af848a)) (q (w 0x118c2fb84390592 0x6fc030888d08ba 0x3024c6c83d0612 0x27c10a80c50322) (w 0x183446182c9038a 0x17f419f898d0996 0x23242b2856103de 0x142c4b281bf111a))) (q (q (w 0x9a4138827311be 0xfac1d983a9107a 0xc24457836907e6 0x27e03082451172) (w 0x82a0c8c07b02ad 0x1840df8965013e 0x856410872e813f 0x8543e7835b12fd)) (q (w 0xebc04f88c9067e 0x85442c876c842b 0xebc04f85610bfa 0x856096872e813f) (w 0x1e1241ec0f102b1 0x27c1d781ef11a2 0xc2445e8368911b 0x18ba457c061037e))))) (q (q (q (q (w 0x230e15788bd8bb6 0x22be457835b11cd 0x118a46fc12f0e59 0x1ec39248e7866e) (w 0x136c3be497f8e5a 0x25d4237498d8ede 0xcfc46c8787026a 0xd84464c09f1192)) (q (w 0x2646257890e931f 0x23643c888af0e0e 0x263c1d7809f0e56 0xd6c464409f911a) (w 0x22405f409f813e 0x1cae03c8922875f 0x1852446c2dd0c25 0x3e415748c985ba))) (q (q (w 0x264e21a847c931f 0x233618483611199 0x1aa24cac13d0e7d 0x13d627a83a710c6) (w 0xbda431c0a1075d 0x2640b6499785ce 0x1b024cdc2dd1333 0x22cc329499d882a)) (q (w 0x91413888cd118a 0x184c21a82dd0416 0x18418485fd037e 0x27c28585650ac2) (w 0xb6c30948b386c2 0x82c1388662918b 0x12a40df861305ba 0x1c9a331c0611296)))) (q (q (q (w 0x22cc466c7951056 0x17f446286630f0a 0x236404f85650ac2 0x2a401b845e8cc7) (w 0x3140608161034e 0x194c36380650bde 0xfcc1f5872b1246 0x207c1b487830752)) (q (w 0x15940308309067e 0x24520b0c7910a16 0x1e540b0878512ea 0x8e4139827111de) (w 0x219411087870416 0x6fc0f782db05ba 0x27c030833f0bfa 0x1584309866311b2))) (q (q (w 0x136c40b409f8bfa 0x158404f860c82c3 0x1ec10d409f8bfa 0x10a432f87ea8cc7) (w 0x1304457845d06c2 0x37407687dd0e3e 0x204419f82af104a 0x207e14b809f0fee)) (q (w 0x1524459c3cf0a8d 0xa5c15681c511df 0x23d44a1854692eb 0x20b440089750b5e) (w 0xb74105877d0472 0x1840df81ef0c26 0x207c37f82a91022 0x158e2b185610bfa)))))) (q (q (q (q (q (w 0x1f341ad89770fd5 0x1f3240fc33f0cc6 0x20440f788b90cc6 0x1df414388c50dfe) (w 0x15842fe861305b2 0x18b245cc5630f2a 0x207c3ee49438bb6 0x231437f81ef1172)) (q (w 0x184c16c877d050e 0x158c3ca85610bfa 0x207e260871e8ac7 0x13041f983eb0a4d) (w 0x25d614386629173 0x1e224cfc59d0b9d 0x17f446281ef11a2 0x158c32a809f0ac2))) (q (q (w 0x22bc3e849a19236 0x1fcc07680f50e26 0x22be14b82af013e 0x1bcc19f89790fbd) (w 0x158c32a81ef1342 0x117a4d1c09f1236 0x198c3e049a5886a 0x1bcc14389a306b6)) (q (w 0x158c32a81ef1342 0x184a4d0c09f1236 0x1dc2456c6f3115a 0x158c32a89a112ca) (w 0x1e224b2c09f1236 0x268c1b08965115e 0x27c48d85630caa 0x27c2b085fd115a)))) (q (q (q (w 0x268448d85630caa 0x3e425988428ac3 0x22b62ee85528ac7 0x16cc31a48af88da) (w 0x2596259844a9237 0x5be0b78171110d 0x15b20b8c5870731 0x26862fe85730a66)) (q (w 0x11e24d1c5c10495 0x13dc23c49a789f6 0x10f423f49a98876 0x1ec03a86cc9357) (w 0x26be2978554935b 0x18ba4d8c57f0c25 0x26d630c89b38966 0x8f415081eb0585))) (q (q (w 0x13362668524936f 0x6724dcc3f50b95 0x15e430949bb84b6 0x26fe029816a937b) (w 0xb1a4d7c5b3135d 0x2706089816d0062 0x14a24e1c4ef102d 0x22aa4e2c4f70976)) (q (w 0x23c46948ab8802 0x272619f8570938f 0x184a2a0c59f0a81 0xdf24e5c5fd0ae6) (w 0x82a4e6c0790826 0x1f8a105c27100ba 0x11b24e7c7d50856 0x259438e49d1868a))))) (q (q (q (q (w 0x15b24e9c0dd021e 0x45c22f49d580aa 0x27662fa82c293af 0xb1a4edc30f06f9) (w 0x10d44eb49dd8bea 0x19a6334800493bf 0x18aa4f0c4f708f5 0x13f423d49e38c32)) (q (w 0x279e12b854a93cb 0xbe24f4c4b30e3d 0x16cc2e949eb8486 0xd7c1cd49ed8826) (w 0x244e48982c693df 0x52a4f8c4fd1089 0x173a4f9c009000e 0x14840b649f58b66))) (q (q (w 0x27e620985d493ef 0x27ee2d983450ab1 0x27f602980590179 0x51e0a4800f028d) (w 0x25920a4c4130d7d 0xcc22f49ff81f2 0x280e30c86369403 0xc841d388ff0d25)) (q (w 0x28162cf85a311ff 0x193e32785e50ca1 0x82a328c2a30295 0x6fc106420b837e) (w 0xa9e0e082a6841b 0x171a314c59b0c51 0xc241b645c78b2e 0x17262cb85c886db)))) (q (q (q (w 0x14d21b5c30906d5 0xc241b44535861a 0x1106185844086d3 0xce219ec3070679) (w 0xc1c19d4339860e 0x83e0df820e8677 0x16ba2e5c5970b95 0x6f40f545af8b2a)) (q (w 0x7a60de81e883d7 0x18320f6c1bd03d9 0x165c4dc4a078bfe 0x8060db82009373) (w 0xc82191c2ff0645 0xc041a7432185fe 0xd4e1808352869f 0xc7a1a8c30106a1))) (q (q (w 0x163c2de431f85fe 0x14c62c885308b7b 0x75a0eac1b503a9 0x69c43141b5836a) (w 0x218e2fe89bc83af 0x23da4dec13d05a9 0x91c4db48f78b2a 0x238e1db88e2936f)) (q (w 0x2812504c4af0a21 0x199c0024a058b1a 0x1633280048ccf 0x8da332c685046d) (w 0x1a741d342378d12 0x1a2634f83a68d0b 0xe9a34ec6a3074d 0x1abc29843a78d4a)))))))) (q (q (q (q (q (q (q (w 0x1a8e35985308d3f 0x1a12298c6b10a61 0x1af433246858d76 0x1a2635e86888ccb) (w 0x1a0233dc6b90cf5 0x1ae434946818d72 0x1a6635c86988d27 0x1234fc6b90d3d)) (q (w 0x1ad411b40058d6a 0x199e3568666846f 0x19da34ec6ad0d39 0x1a3c33646778d1e) (w 0xec61d880188cdb 0x62185c30b0031 0x1ecc00c4307860e 0xbf617e80188d1f))) (q (q (w 0x62184c3090031 0xeac00c430d861a 0xede1db80188757 0x62352c7690031) (w 0x1e6400c46ad8f52 0x1ac63ce80188d5f 0x62359c7bb0031 0x1eb400c46b58f42)) (q (w 0x1aee37580188d73 0x6235ec7a50031 0x1b2c00c46eb8f02 0x6638580188d97) (w 0xee200bc0170771 0x341dc470b8e92 0x4e00983b8801b 0x14d21dcc75d0e15)))) (q (q (q (w 0x1d6c34745358386 0xbf63a382fc8d1f 0x1a8a186c1c30619 0x6ec29846a38376) (w 0x6ee0dd869e8a63 0x1ab234fc7410d49 0x1d3435746a58eae 0x1abe3a786b08d5b)) (q (w 0x1ad2358c7630d65 0x1d6435c46b38ea2 0x1ae637186ba8d6b 0x1baa35dc7530d79) (w 0x1b0c36546bd8e86 0x6638180188d87 0x2812365c5e511c5 0x160446a46eb85fe))) (q (q (w 0x18c42ce854a8e07 0x117c24e85f30e17 0xa64479474988c6 0xc40f5475d8536) (w 0x1eda3b4c2c71226 0x20340068013002e 0x167c480892c8f03 0x230a3cec1cd0f33)) (q (w 0xb423d0c0f90966 0x13fc00947a5827a 0xbe416247a989f2 0x1eb62f886251226) (w 0x77c3d9c2a3058d 0x41408a869e8f77 0xa2c2cf89f891ab 0x1e0c1a2878c91c7))))) (q (q (q (q (w 0x13b4273869c9203 0x282e2d9878c940b 0x283640083150f99 0xc1a507c1dd058d) (w 0x7341564a118872 0x284e096873c839b 0xb0a310c6210c71 0x26de4db82a10072)) (q (w 0x73c50ac691063d 0x101c29e853b0d0a 0x186c25484ad0822 0x24b431885d50bae) (w 0x18aa50bc2870b3e 0x23c250cc53d0bae 0xdf2217c42f085a 0x103428b48f18822))) (q (q (w 0x7cc0fc88f29437 0xa844db82c491e7 0x28760938936936f 0x14bc2d981f70aa9) (w 0x135626a88a6943f 0x229e203840d074d 0x1922510c4d70a21 0x173a511c5b109a2)) (q (w 0x19a2512c58d0b1e 0x55c07980e30262 0x38c0a94a2782b2 0x19c3344a29824e) (w 0x289e5148a2700de 0x145425384df074d 0x137e51388a70a2e 0x49c514c29f05a1)))) (q (q (q (w 0x288624f8a209457 0x28b6071812502a5 0x54a517c5010f01 0xa541684a31825a) (w 0x714032821c9467 0x137e26a84de946b 0x286a51bc4e30e79 0x143394a1b894e)) (q (w 0x19ce08e845c800b 0xbf251cc1f70aad 0xe5251dc10b023e 0x48c41c4a3d86b2) (w 0x209a520c4d1147f 0x47c22e4a4386aa 0x291e2d98552948b 0x14e42ea4a498a5e))) (q (q (w 0x10441be8a4b843a 0xc541be4a4d80f6 0x7d41694a4f80f6 0x3400986b094a3) (w 0x4ac0ab4a539022 0x163c2e64a5580ce 0x4c450e4a578b1a 0x296609682d0943b)) (q (w 0xbfc182893b0f4d 0x2976254851694b7 0x297e2c685930c59 0x2862530c6191259) (w 0x1452531c59f0952 0x229c1d385d307ce 0x164c3154a65944a 0x29a630e862e94cf)))))) (q (q (q (q (q (w 0x19ca535c8990ffd 0x1f6c38e8a6d886a 0x29ac24e84a9095e 0xbfc2244a6f8fd2) (w 0x163c31b4a718606 0xd6c23c45938b26 0x16345334a738c0a 0x169c18d890c94cf)) (q (w 0x29d64af862a921b 0x562002c00501fd 0x10ba07fc06f01e6 0x29c422584510636) (w 0x29e6297853a94ef 0x18b253dc35b0acd 0xf41834a7d92be 0x2a06013821894ff))) (q (q (w 0x3400b80130d49 0x2a1632d864c9507 0x2a1e0e7806f0439 0x1182544c43510d9) (w 0x29fa545c435023a 0x164429d4a7f837a 0x264c3cd45918b1a 0x117c1e684ca951b)) (q (w 0x2a4600b8308951f 0x1aca549c4a90a21 0x1f9c00b800d0026 0x2a5e2168448952b) (w 0x26da539c43514e5 0xf3419d42e985d2 0x42c4dbc45d08be 0x17c0a28a998012)))) (q (q (q (w 0x17fc21a847d08f2 0x11e402f81449537 0x3fc49b4a9d88fa 0xde2516ca55145a) (w 0x3419d4a55861e 0x117422f83cd153f 0x2a6e0a68a9a9543 0x294e408801714a5)) (q (w 0x1452551c52f1471 0x8444bf4aa58822 0x614065800492ff 0x4b40d181530a22) (w 0x1ef454d84d112fe 0x1d2c033806f0552 0x298a065c07b0f2e 0x29dc0a782d50426))) (q (q (w 0x289c53283a3093e 0x1f1c3a5806700de 0xa1c50d807b0f2e 0x32e03d87c30196) (w 0x1cb41d1c12d02ad 0x167c2ea474b8196 0xa1c52687d292ff 0xdf4223890e949b)) (q (w 0x2a6c526841102b2 0x29bc3a580cb14de 0x29362688aa48197 0x32e537874b0196) (w 0x28c23a5c3eb0845 0x103c28b4a7781de 0x7040de82c2881f 0x24f6254893c9537))))) (q (q (q (q (w 0x2a9e08e811f0031 0x2a461aa835d1521 0x1cd439c8729142d 0x2aae30c88469553) (w 0x127453ac59f14e9 0x47422f8895061e 0x1c2450b4aad886a 0x2a0a556caad0e32)) (q (w 0x117c44a8325097a 0x2ab43fe8715023a 0x142c32c84351486 0x296c5128a16955f) (w 0x28845324ab1850e 0x29961438a1b144e 0x289c559c8a70a2d 0x1f4c2548a9309ae))) (q (q (w 0x2ac43fd87550f4e 0x1ee43b08a648eab 0x138c41c47618fba 0x1d523b0c761025a) (w 0x289e0658aa9155e 0x29960968837108d 0xd6c53986430add 0x200c50b87f8956b)) (q (w 0x7bc0fb8ab50f56 0x2ade09685ff05aa 0x2ada55cc10b0611 0x142c55486590c16) (w 0x2ac453b87d2956f 0x32c5548a27156e 0x10d442a4a2794de 0x1074194839c956f)))) (q (q (q (w 0x2af62d286309577 0x1fe455fc1f705a9 0x11e4091835b1583 0x12bc3184ac388fa) (w 0xe6a563c59f158b 0x2b2e1ae8ac98102 0x2b3644d833d0731 0x2612553c10b154d)) (q (w 0x2b3e2b6856704ea 0x109a55dc08b1575 0x14d2568c39b1136 0xcc1c94ad38b32) (w 0xcf41c94ad58736 0x1cfc26f872e95af 0x1d8439487390e42 0xbf43478a1689bf))) (q (q (w 0x48c5638ac08e43 0x17fc309857908fe 0x1c843524761886a 0xd741c0845f0216) (w 0x17fc3098aaf0ec2 0x2022390cab7086a 0x2abe41c8761957e 0x86a56cc10b08bd)) (q (w 0x289c3904adb83ee 0x2aa2390c0cb14de 0x2ab2390c7210eaa 0x4b455f4755958e) (w 0x1d5439a87f9144f 0x2b6418447558af2 0x2adc21a835d0702 0x17fc3aa860c9553))))))) (q (q (q (q (q (q (w 0x2ab613b85c88eab 0x2b765588a930fa5 0x2b742688ab11585 0x1d540658a6f0bfe) (w 0x2b0e53780cb0e42 0x11ec0918ab11581 0x193413b85c906aa 0x17bc56e84d11066)) (q (w 0x17fc30685791586 0x29bc06587210eaa 0x2aa400a814484ef 0x10d44c9847900be) (w 0x1d5630c88308b93 0x2aa639f812d155d 0x18ec09685b30e6d 0x17242688aa91072))) (q (q (w 0x15e413b84df029a 0x17fc06587210c1a 0x10f418540cb94de 0x137e30c863484ef) (w 0x18ea2e4c0a50339 0x2ac43f0463589c6 0xa8c1644a6f8196 0x2abe1f785ca9553)) (q (w 0x1452558c69b06a5 0x2b06201837307c6 0x14ea561c0ef12c9 0x11e256ec3130b4e) (w 0x25bc39e4adf867e 0x2b8e026834e95c3 0x692572ca650e79 0x7f416741a5825a)))) (q (q (q (w 0x28740ff82d295cf 0x287634586870cce 0x11e2574c4e10a29 0x15842b44aeb8a02) (w 0x17ec31985670ac3 0x157c1fa836a95db 0xfcc23a836895df 0xeb4264447580be)) (q (w 0xcac0f544c9899e 0x2bc608782c4899f 0x1732579c4170a55 0x16cc26f4af58b66) (w 0x2be632a88a895ef 0x5b257dc59f0b9d 0x5b257ec08f0226 0x2bbc32447698ed2))) (q (q (w 0x2c06044842495ff 0x5b24eac05313a9 0x10542ea4b038112 0x2c1e042830a960b) (w 0x145a584c4dd0a21 0xfcc1b54b0b882a 0x10f423f8b0d88fa 0xd0c2a94b0f8bfe)) (q (w 0x50c0b543438b6a 0xf42a181ea9623 0x59c028816c9627 0x133e19684ce962b) (w 0x2c5e32e86910641 0xb1c58cc91303d5 0x2c762fe860e9637 0x1a7a58fc59f13c5))))) (q (q (q (q (w 0x15a2590c101021a 0x145204fc567013e 0x14cc2a34b2389ba 0x15cc2998544964b) (w 0x11fa594c59d164f 0x133c2314b2b886a 0x47c085869e965b 0x25c618a8970965f)) (q (w 0x17f42b98533013d 0x17f42b9860e9663 0x2cd6297893a9667 0x116a59bc35b0725) (w 0x244c5894b39886a 0x2cf6195845a9677 0x14f2596cb2d058d 0x134c2884b3f8a5e))) (q (q (w 0x168c3184b418942 0xb3a5a2c4ad1687 0x17e20dbc1b70372 0x48c16841b98a66) (w 0x125c2ff847d168f 0x11f25a4c297092a 0x17fc24b8495028a 0x125c06a847c9697)) (q (w 0x11725a6c5ff092a 0xbe25a7c45b0076 0x2d345a54b5184be 0x2d265a4877f05b6) (w 0x11f406a814d0289 0x2d2e24b85ff092a 0x19545a6c8490f71 0x2d4c3268b4c96a7)))) (q (q (q (w 0x60c259817b05da 0x149a176c4950932 0x6a40b689c71602 0xecc1768709021a) (w 0x2d3c3cd8495075a 0x29c2176c4970922 0x29c63d184998952 0x1e6c5a586e905da)) (q (w 0x11f406a82fd169e 0x17fc2488495092e 0x23446942ed9692 0x2c0606a814491a7) (w 0x2d262c2857b06d5 0xb2c16282a314fd 0x2d3607681529697 0x1e7c18183010cbd))) (q (q (w 0x2d56277847096a7 0x1ca25abc0cf05f9 0xc0c180846d027a 0xbb45adc79f16b3) (w 0xc0c14b85e285db 0x1c225aec619060a 0x2d860d48b5f936a 0x2d5224cc4990f35)) (q (w 0x1ca41818301027a 0x2d5a5b1c7b916ab 0xcb42314b57822a 0xc044254b658236) (w 0xbb43da484b8606 0x16fc1ab856685db 0x77c1654b678c02 0x29c41a4b6985ae)))))) (q (q (q (q (q (w 0x13ec20b852696d7 0x5c00682fc96db 0x2dc6302847e96df 0x21b25b9c25d03d1) (w 0xc0451c486d8c0a 0xcac22f4b75860a 0x2de61ad839896ef 0xbf256bcad515ad)) (q (w 0x223a5bdc0cf0236 0x10642954b7d85ba 0x11f41f9847e96ff 0x2e0e2ff847c9703) (w 0x1d9a5c2c2db0efd 0xa5c52c4b8785b2 0x2e2e2bc89189713 0x22525c6c3cd08bd))) (q (q (w 0x11725c7c435151e 0x2a3c22e4b8d971a 0x28ec5c78b52951f 0x2d4e38488b70efe) (w 0x2d5c54780d902f9 0x2d6a0becb530dd2 0x241c3bf4b53886a 0x5b416e82db0ece)) (q (w 0x62419b80330f4e 0xbfc5a9845d08be 0xbf45bd87b5060a 0x117424e890e8313) (w 0x2dec22f832d0f2e 0x1e8c17e82ed02fa 0x1eac5ba876696a7 0x10d432f879e96af)))) (q (q (q (w 0x1ba4181830116a6 0x626176817d0312 0x2e0a5a9c361104d 0x1ee43cf8b8f8a06) (w 0x2e3400b882b1096 0x62406c80d50e52 0xbb43d8817d16f6 0x1e6a0bec7a30f6a)) (q (w 0x23420bec17d14e2 0x1d9c3bf818983ee 0x226a176c2dd05b6 0x1dfa425c35b0af2) (w 0x1e7a538c2db16ba 0x2dee27e87291082 0x13445bd88170f71 0x2dd65ba87aa96f7))) (q (q (w 0x1e9c3068b918ae6 0x1ee42fd86550f3a 0xb6c3b3877f14e2 0x5f457c8a7185ba) (w 0x272c52d4b938f6a 0x2e5630c88310f56 0x5f45388b930f72 0x15cc48c4a718f6a)) (q (w 0x2e5e2b98a5a9727 0x1e7a5ccc5fd0c1a 0x198c09a879706b6 0x16c42b481ef05aa) (w 0x296c2998acf0c6e 0x1d9c1438b990c16 0x1dfc3d582d90bfa 0x1ba45ca8b5d1062))))) (q (q (q (q (w 0x29c63da861914e2 0x205a5ccc13508e1 0xc045cc4b9b89a2 0x12fc2314b998606) (w 0x2e7e2fd860c973b 0x14dc52d4ba18caa 0x16042b98b569747 0x1ee45d187a71742)) (q (w 0x5f63da817d14e2 0x11f2538cb9114b5 0x296a5abc47900be 0x29c43b38b918b02) (w 0x2e961b1847a9747 0x2e9e2ff843516ad 0xbfc18180f50899 0x17fc17686129753))) (q (q (w 0x2eb64b787289757 0x7dc5d68bab0dd1 0xa5c52c87289757 0x2eb442c877e975b) (w 0xb744494baf8bfe 0x2eac3b38baf0dd2 0xfe42e54bab9746 0x2ebe2b685670412)) (q (w 0x11ec1f6843b0025 0x17fc1cd889b08fe 0x141a5d8c05300ba 0x12542b7864307f2) (w 0x183423f8b5700ba 0x12562f983670bfe 0x2d5c32a8b9b0f71 0x17fc2f984950c1a)))) (q (q (q (w 0x27945d7847a892b 0x17fc1b3856d00ba 0x2ebc321860c9767 0x15b42b3805d08f6) (w 0x2eac3d58367092a 0x5f62ff817d1746 0x1dfa24ac05d08fd 0xb7446287670f3a)) (q (w 0x2eae2d681e89747 0x5f45ad4baf8a92 0x2ed6557839a82fb 0x26844ea85670412) (w 0x15e41af8a5b0a66 0x15e43064bb78bfa 0xbfc18083729773 0x2ef63aa87b89777))) (q (q (w 0x2ab43264bbf8caa 0x2f062fd8aad8c92 0xc1418085b30ab5 0x15fc52d4bc383ee) (w 0x8361068062978b 0x1ed25e3c86d0f55 0x124422e417d82fa 0xd7c1cc4bc9892e)) (q (w 0x17942f78b569797 0x2f3e260845c979b 0xe525e8c41b0a4d 0x118a5e9c41b064e) (w 0x2f5e08b8bd58656 0x40c151843d01b5 0x229400940db8282 0x10e422e48a58902))))))))) (q (q (q (q (q (q (q (q (w 0x1ec40098b6e97b3 0x2e960a18ba496df 0x50c1ae8bd31149 0x9842d748a5810a) (w 0x2f6e21c8b7697a7 0x2dba5eec5330a91 0x126a5efc4f709f6 0xe6a5f0c4f90c46)) (q (w 0x23c1ca4be38132 0x1dfc16d8b9497cb 0x149432a87b916ba 0x2be44da87b8972b) (w 0x1e843bf4be785b6 0x130c3cd870917ce 0x2e6c5cacb95097e 0x2f9e16d8af90f72))) (q (q (w 0x2d7632a8b5d0f71 0x2e545f38b7b0efd 0x2e565d686e896f7 0x1344394812d1071) (w 0x13f45cc879e975b 0x1ba42688bad0f72 0x6140a94b9996f6 0x2b40d081731092)) (q (w 0x199411b866f0cea 0x43d787450742 0x802001c3a50006 0x1a1c00186811282) (w 0x18dc14e82671252 0x4b452c896f1062 0x186400087af0e8a 0x1ca43da86550f72)))) (q (q (q (w 0x63da8b7b0dd2 0x1e6c38480ef089d 0x149424e84bf0986 0x2dec3748b990002) (w 0x63da82ff0606 0x1dfa001ca710f69 0x1d9c16e82d9172a 0xe3da86110006)) (q (w 0x17f43dc8a470f55 0xc1418080030bf6 0x4d441f40038f6a 0xb64374877f015b) (w 0x156c0fb876705ba 0x1ee43cf87ab0b66 0xc042fd85ff0bfa 0xc30a860d060a))) (q (q (w 0x174a11bc7b50007 0x1e7a1d0c28b0826 0x16ba1d2cbdf16aa 0x19545b1455b84be) (w 0x512337c7b5046e 0x1b2c19c86758012 0xd6c3d888f50e8e 0xd845b7843b08fa)) (q (w 0x296c2998bb3159e 0x2e5c462861305b2 0x1dfc3aa87ab0bfa 0xe94337879f16ba) (w 0x1ed411b86550f72 0x2d7c3cd46818002 0x1a0424d84b90976 0x2b3c1b08b6f0876))))) (q (q (q (q (w 0x14cc337879f1766 0x2e5c30982d914b6 0xe943aa87ab0bfa 0x19545ae87b90efe) (w 0x1ed40be8001046e 0xbfc18083748003 0x8de000840100f6 0x2d6c1bac43b16ad)) (q (w 0x117408282fc874b 0x19be25c8437169e 0x1c2430887a11709 0x2312340c4bb0a3e) (w 0x2efc3bf87ab172e 0x1ee45b0852916ba 0x1d163da817d17c2 0x1a043a2843b16b5))) (q (q (w 0x1ba41d2866f0f36 0x43da8797046e 0x2edc1bf8ace874b 0x2f0c52d87ab11ea) (w 0x2f1430686550f72 0x43da87b1074a 0x1e41bb43a58422 0x105c20c87970d92)) (q (w 0xc041d2866f96de 0xe96000840105fe 0x100417f83010cdd 0x8dc5e287968cdf) (w 0x1e6c30686810dd2 0x17cc24d84b90a3e 0x19bc0be83a50bda 0x2dd20bec7b50002)))) (q (q (q (w 0x5f60be87b50bfa 0x1e7c5b784f916c5 0x40be8bdf07da 0x1ed45c8860c82fb) (w 0x184a11bc17d0ece 0xb643d583a58af6 0x2d743dc877f0eaa 0x1d9c3da82370caa)) (q (w 0x17ec5de417d82fa 0x1ed40be85fd0f56 0x1e5c2008bba82fb 0x6000817d0836) (w 0x1e5a0bec2870ba5 0xbf211bc303102a 0x2d5c44a8b4f019a 0x243c268849d08fa))) (q (q (w 0x1e6c21a85ff0a2a 0x2d643cf87971222 0x1e7a337c0010f46 0x2f1a340cb591126) (w 0x10d45bb815b05da 0x1d16254896885db 0xbfc16f82ed0f36 0x45ac879f0f46)) (q (w 0x145a176c66f0552 0xcac3d7c45b093a 0x1ba45d4879b086a 0x43d182ed16fa) (w 0x19bc5ac879f0bfe 0xf4c2808b6e85db 0xafc51d854d16ae 0xcac5218b7708b6)))))) (q (q (q (q (q (w 0x12662ff8499086a 0x1e8c24c82ed0efd 0x2d643cf86810cb2 0xbb600180010cde) (w 0x2dbc17e850106e9 0x2d3c38483250212 0x1274257889508b6 0x1e6c21a8a430c62)) (q (w 0x1ba42cf86591752 0xc17687a71746 0x1a0400087a30bfe 0x12663378b590f3e) (w 0x12643bf8721170d 0xbb43d38ba30dd2 0xc00087a30d02 0x2f145ac879f0bfe))) (q (q (w 0x28e43b342ed8cde 0xc1418082d90933 0x10443cb8bc50d02 0x19be00087a305da) (w 0x14042fc80d71519 0x2dbc29a82fd0d96 0xc94195832d06ba 0x10d41ce839b1486)) (q (w 0x2ea416f879b012e 0x17fc3d88747029a 0x196420a86c90802 0x2d643cf8bc50d02) (w 0x1e8c17684110f2e 0x19bc3bf80030002 0x2df424c40038f56 0xc043d580030dd2)))) (q (q (q (w 0x2d643cf85ff060a 0x1e8c17684110f2e 0x14cc06540038002 0x1d9c37482df159e) (w 0xe6c04b80950102 0x2f14340800306b6 0x105420886c90f2e 0x43d182ed0802)) (q (w 0x65ac879f0bfe 0x15b2001c43d10d9 0xd6c2ff8acf1762 0xb6444940cb8af2) (w 0x126629980ca85db 0x2252176c58505d9 0x7bc11645358222 0x1a0619583928cdf))) (q (q (w 0xe6a364c1c50a99 0xdac23c46cb86ae 0x1c2610382308dd3 0x2252000c0010f69) (w 0xcac59c4721822e 0x28ee21d847c8f4f 0x17cc2a48b730a89 0x296e0828bda948f)) (q (w 0x59a538c08502d5 0xa1410e4a8d8352 0x2d6608b82c696ab 0xb1a5adc3ad0a0d) (w 0x5aa5aec1df0206 0x6a40b14b5f8132 0x2d8612d81e882c7 0xb4a5b1c08b0729))))) (q (q (q (q (w 0x44c3574b6f9076 0xd9c13b4b738206 0x9de302847b08fa 0x159a5bac26f0b95) (w 0x18141b44b7b8c02 0xe9a5c2c5690ad6 0x2a225c3c3c3090e 0xf40f44a898c0a)) (q (w 0x3a407d86689723 0x4c00b86b8972b 0x19aa5cbc6fb001a 0x4a5ccc4390216) (w 0xb425d1c4170836 0xa9a5d4c1351076 0x2e1a5d6c0d10572 0xabc31680270cd2))) (q (q (w 0xaba5d8c2ad0c5e 0x10ec575475d8eba 0x12fc4384aeb8c06 0x7525dbc5f310e3) (w 0x199c33d813f14a2 0x18c233dc68b0d0e 0xbda528c2ad049e 0x27425ddc2390486)) (q (w 0x47c5074bbd8856 0x21be437846a941f 0x2dda5dfc5f7058d 0x14cc53d4bc3886a) (w 0x2f1616d888894f7 0xce25e3c59d1649 0x19543074bdf879e 0xb6c3084be78bf6)))) (q (q (q (w 0x184c2f58b5897d3 0x2fb6254884297d7 0x15a45f7c3f506d1 0x2fce1e4839c97e3) (w 0xf242a24bf58a8a 0x2fe61f6852c97ef 0x14a25fdc4a91185 0x5040014bfd89fa)) (q (w 0x14c618285308007 0x1a8a0ddc3050375 0xf5c5e94305860a 0x2e0e21a8b828d47) (w 0x27a5b9c11716e5 0x10d45c7409f8bfa 0x2f4e2fe81b8971f 0x2d725c3c58d170d))) (q (q (w 0xb6c5f54b5d85ae 0x2ffe258890c97d7 0x2ad2587c00f161d 0x18045424ab58c0a) (w 0x2cb64898b2c950b 0x15ae2b585e70add 0x2a622b7c2a316b9 0xec5664a998872)) (q (w 0x25c36d4b5d8732 0x3344d54c018ef6 0x127c25383a69357 0x241e2978906894f) (w 0x23764d688dd0dd9 0x6dc2c785a10d0d 0x301621589049807 0x2d6258bc1b7162d))))))) (q (q (q (q (q (q (w 0x17a42f589d71676 0x2cee16d81170c22 0xd14219812908d9 0xf42a1833a980f) (w 0x302e1a285529813 0x4d40aa4c0d8a5e 0x2a0e3fe8a82981f 0x11aa16bc2d715e1)) (q (w 0x5043584af18252 0x1aa42794c118286 0x23ac23146a98d12 0x2ae608f8ab891d7) (w 0xa7c1694c1388ba 0xf042244c158272 0x9340da43c18962 0x305e0898b02849b))) (q (q (w 0x30660a0810302cd 0x2c6608b8b1916b1 0x17e260dc5c10ad5 0x268a320c6410c7a) (w 0x268e30085710b2e 0x4c00680170d85 0x2fe429446d98db2 0x99413385d297f3)) (q (w 0x99e32c861084cb 0x1eee08587bb1531 0x307602e806108f5 0x307e028805508f5) (w 0x3086302835b1351 0x11aa5b1c32d16c5 0xd42611c12f09ce 0xa644114c258d36)))) (q (q (q (w 0x11862f98460984f 0x23ca0b7c1b702dd 0x6dc32e48f3836e 0x10be0db842e8cbb) (w 0x24da334c1b70cd1 0x6dc3334937836e 0x1a2e0db868a8ccf 0x1a1a346c1b70d19)) (q (w 0x6dc3324687836e 0x221e0db88868ccb 0x12516c1b71459 0x6dc50e4005836e) (w 0x1d760db875c943b 0x2e525d8c1b71761 0x6dc33d4b95836e 0x15ec2c087f8836f))) (q (q (w 0x40408687b68cf7 0x199c34182009853 0x30ae24585068d07 0x1a2a53dc57514f5) (w 0xd242ab4c2d8cce 0x161404c8234985f 0x30ce049822a9863 0x7560ea86670cf9)) (q (w 0x202261ac4110ba5 0x1aea61bc5fb0bfa 0x1fcc00b800d0026 0x30ee26d8a929873) (w 0xe5261ec669074d 0x2d3c0178c3f878e 0x221a620c325171a 0x52437645a78b4e))))) (q (q (q (q (w 0x98412f819c8293 0x25260df89489887 0x31160a18c1f02c9 0x12de34286a7096d) (w 0xdac23d44898912 0x9c0ea46a784ee 0x15b20eac2ad055e 0x311e302820706ce)) (q (w 0x312626c84d312c1 0x118a625c3111879 0x2722626c32d022a 0x4bc23549c983de) (w 0x17dc4eb4c4f89de 0x45c58a82c51696 0x15a4030856698a3 0x31562cc859718a7))) (q (q (w 0x315e4b0869906a1 0x31660b580cd02d9 0x151a62dc5b315f5 0x198c0e287c90afe) (w 0x31762cc8595042e 0x1ba262fc5ff1361 0x31862ff8ba7086a 0x1852631c5a5110d)) (q (w 0x12a43ec4c658afe 0x276e03d89da98cf 0x3092634ca6f0f21 0x7142a34c258cd2) (w 0xb4c2f0865e98d7 0x151c5c8854498db 0x16642ca823f1723 0x31be02e8984847f)))) (q (q (q (w 0x1cea4dfc05d137d 0x33c184473b89ba 0x40418440cf8076 0x31c60d38165021a) (w 0xbe2639c05f06d9 0x31d616182c7021e 0xf941a786690d35 0x31de1088290869f)) (q (w 0x31e62c0859f0ff9 0x18aa63dc11d08c5 0xb0a63ec61b0946 0x1ec10e4c7f8bd6) (w 0x125603084949903 0x221a35bc68d0d6d 0x16542a34c838b6e 0x31544c245958b32))) (q (q (w 0x1f9a62ac5fd0ad2 0x165c62a4c85940e 0x321262ac599048a 0x1e4416e86fb015a) (w 0x1e743fe4c8585b2 0x321e3bc8791047e 0xb5462e813514dd 0x22043064c5d850e)) (q (w 0x1bec16a8755026a 0x20140fb8c8705b6 0x1854642877918aa 0x322608b82c4990b) (w 0x18ea645c4db1549 0x3172646c5b309b6 0xb643bc8c5d83ee 0x32462fd8612991f)))))) (q (q (q (q (q (w 0x324e648894b1909 0x324c16e82db190d 0x324e3aa8804990f 0x1fcc32a88110bfa) (w 0x204264acc85190e 0x1fcc32a8c9794c2 0x8fa643cc85190e 0x231464387fd111a)) (q (w 0x20c44024c87992a 0x204430c86130bfa 0x1fcc6478c959922 0x201464386fb0caa) (w 0x32142cc859715da 0x3845738a1c991f 0xabc30e81d303a2 0x1e4414b862d055a))) (q (q (w 0x1ec42c5859f191e 0x16642cb8aed100a 0x1e4250ecc870df6 0x16540e28c8f11fa) (w 0x325c50eca1d0ffa 0xb6462a8c92990f 0x315650e8811192a 0x8fc10f85691925)) (q (w 0x321c3fe859518aa 0x32543038a1d1022 0x87e2cc8597190a 0x1c6a11fc33b08b5) (w 0x12a425787d90a6a 0x136c2874595893a 0x10ac22445998822 0x315644487e6943b)))) (q (q (q (w 0x3152642caf90fe5 0x22a440885b3181a 0x16043fe85850f92 0x22a610f857b100a) (w 0x30363e4811d11d5 0x1c6c60680ad0f21 0xd14318849d095e 0x18c463387c90822)) (q (w 0x104439d850e981b 0x118c088871a98ab 0x1f6462a849d095e 0x1bec29d830f062a) (w 0x1ff43e4852f181a 0x315630d8886981b 0x3184643c4d10a29 0xed63e48411076a))) (q (q (w 0x1f241da89110fb1 0x31e43f98c0d0fce 0x16042bd88050caa 0x87c3bc88a90b0a) (w 0x1fce3aa8810876b 0x1de42bd8805076a 0x31743c843b5843e 0x15e440283b50f3a)) (q (w 0x1de610f857f0ffa 0x444231830f0a75 0x1274257871b18ce 0x1cec2cf852f0a22) (w 0x15fc3fe87790df6 0x87c2bc88050fce 0x1ff43ce8c688e77 0x1bec2ca88988ef3))))) (q (q (q (q (w 0x15fc3fe83b50ef2 0x1cee39d8465043e 0x198c49785511869 0x25fc3fe8573100a) (w 0xed42088287043e 0x285a3bcc73b0f92 0xed61da87b10b16 0x1c6c1a2811111d5)) (q (w 0x12a425787e70fb2 0x104428b849d0b2a 0x1de437d873b0f92 0xed43fe8573100a) (w 0x16842d343b5843e 0xed61da8c848b17 0x1fca2cac7fd192e 0x16542b98805076a))) (q (q (w 0x91417d43b5843e 0x1824408864b0492 0x166c10f83b50c16 0x24b43fe42458b2e) (w 0x91430c821f0ae6 0x113210fc2451926 0x7142a54245862a 0xed626d89268493)) (q (w 0xab22cac12702a5 0x1a5419145978532 0x128c54b459b8cd2 0x9fc10e45a1862a) (w 0x38c0aa427f8392 0x73c18e853e82ab 0x13942758960863b 0x182621085268b4f)))) (q (q (q (w 0x1bee34381f5126d 0x18aa38dc2870ba9 0x229a39dc61b090e 0x1de628885150942) (w 0x1e4609481330cd1 0xda23d8c61d0c59 0x9f444347c980be 0x11c0228c6c8fb3)) (q (w 0x13433447e7826a 0x804332867e8fe7 0x87e10f880c8403 0xf02332c65b0c91) (w 0xcc0b643c18856 0x1ff608d88e68cff 0x1e92402c1ef05a9 0x203626e813d1076))) (q (q (w 0x24da207c4ad081d 0x7b41174811827e 0x20ee07d893683db 0x22a634e81c90d15) (w 0xd44023804d0435 0xf9c1ef85d286a3 0x46408386a48ba7 0x4cc033815691d7)) (q (w 0x2a5e03a821c924f 0x86610c824d0435 0x1c9a126c0f50e4d 0xd0461e4c0d825e) (w 0x7c5404c5d862e 0x319e0e382b29503 0xd041a2869d0a61 0x12c425189608a63)))))))) (q (q (q (q (q (q (q (w 0x31b60fb82ce98d3 0x3176188834718b9 0x152c01ac03516c1 0xa64479855496c3) (w 0x28a263cc5df0536 0x177c6364a298272 0x87c1254c6d8aae 0x23ee10f88fa8497)) (q (w 0x258a381c21f0e05 0x87c47a4963843e 0x3610f800c91eb 0x5a009c21f0025) (w 0x87c3d44017843e 0x2a8610f8aa08f53 0x2a4254fc21f153d 0x87c4524a91843e))) (q (q (w 0x32e10f80ca914b 0x2e8a24cc21f0931 0x87c4a44ba3843e 0x252614e85e2843f) (w 0x25220dac24f0369 0x3435e424f8c3a 0x32162d9817c9293 0x323e20d841714a5)) (q (w 0x3400b80130d69 0xf8c1ef83729927 0x5c009894887bf 0x7040de82c6992b) (w 0x326652881d4992f 0x18c2385c9dd0e15 0x1a7a64dc54d0b3a 0x1b8264ec00d002e)))) (q (q (q (w 0x28401f424d849a 0x32862ed82ac993f 0x26f451487f308d9 0x1fce35483a7027a) (w 0x2662514c57717b9 0x328431749998352 0x328e1a3846c9943 0x1fce27684e70fe5)) (q (w 0x24cc36f80f90dcd 0x328e09f8ca29267 0x329638081a70d81 0x28a2653c09302d9) (w 0x4f43934a2983be 0x32ae09781529953 0x1922126c2a90499 0x4c00c4cad87ea))) (q (q (w 0xab2657c00d002e 0x4c64e4cb183a2 0x32ce06686bc993b 0x32d610180830455) (w 0x1c92625c3171895 0x3cc3344cb789de 0x16ec31b4cb981c6 0x2f760ef8bdc9977)) (q (w 0x3a407d893718d1 0x266265ec44d0892 0x2fc42b64999821e 0x15a265fc57b17e3) (w 0x1cb2660c56d1372 0x3bc37e4cc3903a 0x16045f34cc58e3a 0x1b840778700998f))))) (q (q (q (q (w 0x106c19483949993 0x333632a885e9997 0x1cf258ec57b1639 0x136c40c4ccf90a2) (w 0x334e25d878099a3 0x335616580dd0899 0x335e20c841f0f01 0x3366496831512bd)) (q (w 0x33763e58cdb8b3e 0x2ea266fc42b0899 0xf8c32f4ce18fe6 0x2ffc3f946a98d52) (w 0x10ac0a980f31752 0x4d440c47f3826a 0x1bf43f9873c99c7 0x142c66e899919cb))) (q (q (w 0x1cf2673cccf0002 0x33ae2548ce99612 0x339e6738ced8fea 0x1c742158cc512c9) (w 0x33be2598898998b 0x339e6738cf18e3a 0x178a0b7c3e902dd 0x10ac30c846d0a62)) (q (w 0x268a1f4c4a30962 0x274419f8807040a 0x1cf43af842b109a 0xa541f485319026) (w 0x27744b182f305ea 0x43c3e582cb058e 0x1ffc0ef875f1332 0x204a679c4b30e3a)))) (q (q (q (w 0x3cc6704cf5999e 0x33d4319873d02a6 0x338637e80010856 0x338267bca590e79) (w 0x1fd400084b119e6 0x2774424853099c3 0x258c17982f50f96 0x77c3af8999021e)) (q (w 0xc3c4b445318ffe 0xa8417c825f0a96 0x274c0ef82c713ba 0x14c63ff842b0a62) (w 0x10ac29889d316d1 0xc3c38545318ffe 0x77c0a980dd12d2 0x1ffc67085310dfa))) (q (q (w 0x4f439e45318fea 0x339c67585310e17 0x194658a86508a63 0x1ab41db88e30db1) (w 0xa8c04983b10756 0x325c163816d162a 0x1b660d4810f11a6 0x274e42889b50e01)) (q (w 0x1c7c670c4b31209 0x339e57c842b13a6 0x339c3e688510e59 0x330a36cc6d915f2) (w 0x238c36e4cc390a2 0x330c679c7cd19cf 0x6a4087816d0126 0x1f32661c1c515f2)))))) (q (q (q (q (q (w 0x71466189d3103a 0x1b662988af90db2 0x274e42881610e65 0x17045764cc38db2) (w 0x29e43f74cf98af6 0xc543fb859f19f2 0x258c4ee83150e8a 0x33ee0878c970596)) (q (w 0x12a467ec93f0c61 0x33ec680c7c119ff 0x1cb267dc5310a6e 0x298c3e04d0389ba) (w 0x330c67d81c5103a 0x33843894cc38db2 0x33ee04186b099c3 0x3384682c4a91809))) (q (q (w 0x12ac3184ce18856 0x1c343e08537127e 0x1b6636c8cc319c2 0xb2c4ee8cf912c5) (w 0x92c15082d69987 0xfa442442d792c6 0x15bc35682c7052a 0x43c428873503be)) (q (w 0x15bc35843e98246 0x2c5446983e91002 0x43c57c81a9151a 0x234e1e785ae87d3) (w 0x1604670c5490a8e 0x245a684c7ed1a0f 0x5b2135c26f04d6 0x1a94046803f031e)))) (q (q (q (w 0x1d14187826b196a 0x200466187f9068a 0x17ac15185f10856 0x325c1658963058e) (w 0xbd46848d07021e 0x63e08782cb13ba 0x8cc48bc0651245 0x306c2f6833f04d6)) (q (w 0x19ec3fc8cf9040a 0x137439a426b8bf6 0x1fb4135834508d2 0x7640ef82d71002) (w 0x43c64b842b031e 0x277417a8ce0831f 0x1f0c2c081df16d2 0x43c1f489d3031e))) (q (q (w 0x63e36c85310002 0xb1c2a382a116a1 0x77c2c08b6913ba 0x2be4424880084d7) (w 0xfa648787ec85af 0x1f0c38a84b305ae 0x26d4400426b84d6 0x2f7c2a342d78e2a)) (q (w 0x160446285e70a92 0x274e2218af905ae 0x2d4621589650e25 0x2d445b4c4a90895) (w 0x9ac06e811313a6 0x14c436c818f0856 0x2004428873484d7 0x12cc1f48af913a7))))) (q (q (q (q (w 0x9ac0ef87c30e2a 0x63e36c8531031e 0x1962135c33d0739 0x18410743e99332) (w 0x8c4163826916ba 0x17ac04c85851862 0x9aa36ccb7d0bfa 0x9ae56683a907d6)) (q (w 0x30dc4ccc8510e6d 0xe74187853f0a5e 0x17ec32c85fd0a46 0x17c0b585fb05ae) (w 0x774566826b06da 0x1c0c1f486d9038a 0x179c2fd85fd0c2a 0x63c2c28b7d0132))) (q (q (w 0x63e29884650886 0xb5e33d87090ff1 0x1cd21f4c5b10ad1 0x9143e2453f9612) (w 0x10ac12246d98856 0x1b663aa86d88e13 0x1bd45a8c3450cbd 0x298460dc7c30ff2)) (q (w 0x8b2618c18f0856 0xb1a64bc205051a 0x15aa65ac1351466 0x8b402a896304de) (w 0xa540f782d70586 0x1c5416882d511d6 0x1bd409a8cb5136a 0x153c2bd8a610eae)))) (q (q (q (w 0xb0e0c785311862 0x142c37b87f30e6d 0x1cb216bc315166a 0x1aa2475c50b0fe6) (w 0x447546a98e76 0xb5e00082d70dda 0x258c39dc9e90c61 0x1b7464b8cd50ec6)) (q (w 0x1f34506859f11c6 0x10ac16b857b17ce 0x23ae4e8867a85af 0x1bd45f389e9826a) (w 0xb0c16b87c31002 0xb0e0c785310856 0x241216bcb350ded 0x27443f78c318952))) (q (q (w 0xc5421582d7026a 0x325e254863085af 0x1bd216bc2d71a01 0x15ec16b87c313d2) (w 0x14c421582c30c26 0x1b643e642c3831e 0x3742fe85fb0e12 0x14c416185eb058e)) (q (w 0xb5c2158c1a85af 0x63c29882c30bfa 0xb5e65c83a68587 0x1b6616181c51039) (w 0x20bc2a084471431 0x63c36c86ed127e 0x1a0a36cc2c3038a 0xb144b182631946))))))) (q (q (q (q (q (q (w 0x10ac16a82d1052a 0x317432f4683826a 0x1c544e88682903b 0x37407780e301e6) (w 0x1a0e09a82110856 0x1394515881d0899 0x1a0e341842b102e 0x19ec40ec42b16a1)) (q (w 0x1bd4341880117ce 0x14c400086d90f86 0xb0e16181bd031e 0x20042fd88eb0c25) (w 0x1fb437a8161026a 0x10ac16186d90f86 0x337a161c18f0a62 0x17f41d2468381de))) (q (q (w 0x1b6612f88d2874b 0x15242a3803b17bd 0x179c2f582c711a7 0x16040ef861311d7) (w 0xb0e29884430586 0x155413d81c50cdd 0x14bc2cf8afb167e 0x1bd437f86f70b66)) (q (w 0x26664cc88088cdf 0x2cfa4f4c34d08d9 0xb1c0e28a198b3e 0xb525efc0dd16a3) (w 0x2f7c4174c1b83fa 0x20025efc88f0bd6 0x26645ef8c5d8eaa 0x63c66688630cde)))) (q (q (q (w 0x19be29882c30b0a 0x1bcc4ccc59f192d 0x63e0c786f50cde 0x4d466888510e65) (w 0x1cca5efc18f0cde 0x32d600087ed0fe6 0x32d23f3c7e702ad 0x19bc0c78bdf1332)) (q (w 0x32d42548b090e6a 0x63e0c7866f17be 0x19be2a383270ab5 0x223c2f38c7f0a92) (w 0x15525efc1df0b0a 0x318a65ac5b703fa 0x2f7c1614c638b46 0x1e320c7c18f0a62))) (q (q (w 0xb0e4a3878b14f2 0x1e54298c8510e4d 0x15ec30a86551987 0x1e4c3c4859f0586) (w 0x1e0c2158c310f16 0x5a161c18f0f16 0x330a668c4bb0986 0x12a450e4cd595f2)) (q (w 0x24dc624891499f3 0x24045de8139027e 0x173248ac7830f1a 0x2cc459385b10b3a) (w 0xc3c1888317122a 0x33543c4841119f2 0x1e4c16187830002 0x333466142c3831e))))) (q (q (q (q (w 0x330e26d8510922b 0x30ec3ca85fb16f9 0x63c3c989150f12 0x24543c94c3b8586) (w 0x1e2248ac18f0586 0x33360c789151332 0x13642248a1b11fd 0x2da45a0851101e6)) (q (w 0x24543c484a9199a 0xb0c1b78c3b0dce 0x63e0c780010856 0xb0e0c782d9199d) (w 0x24e248ac0dd105d 0x1fcc3544837906e 0x3392354c59f0856 0xb64108800110ca))) (q (q (w 0xf842e747f3831e 0xb0c3f94c3b8baa 0xb0e0c782d90ffe 0xb0c0c782d919d5) (w 0xc6e18d84488587 0xf7c6348ca3126d 0xbd455443df8856 0xc9c19785af0f6e)) (q (w 0x201c2998bdd0a8e 0x31a449b804113d2 0x1f2c2c1873d09da 0x38c079844707be) (w 0x77c09a842b01ba 0xf7e16c86fd198a 0x20ba3f9c82f0df9 0xb6437e800107be)))) (q (q (q (w 0xf7e16c86fd19c6 0x201a554c07702ad 0x1124187881d1452 0xb6437e82d90856) (w 0xc3c64d4a2987be 0x10ac2c181df0892 0xb641ef8a290f96 0x8440c788650586)) (q (w 0x1c9c42886a88587 0x219437384b107bf 0xb0c1088001031e 0x219437381351032) (w 0x1e2c161818f0422 0xc6c1ef46a98586 0x63c43286e70856 0x338c16182110002))) (q (q (w 0x63c10888650dce 0xb0c3c586a90586 0xc6e19c88f4831f 0x1e521efc2c30a61) (w 0xf7c3c985811742 0x63e0c782c30f12 0x2c2439343df8952 0xb0c0c783df0a63)) (q (w 0xb0e2618cd2831f 0xf7e27c84ff0f01 0x205a354c2a10495 0x210439e481989d6) (w 0x24b42eb893a9453 0x18c422382ae97bb 0x331614b859f17ba 0x253c3164ccd831e)))))) (q (q (q (q (q (w 0x333e66687fe929f 0xe641ce83eb06d9 0x33562d8856a99a7 0x333c666865513a5) (w 0x266c0d4871e93a7 0x195a667c0dd01f2 0x16fc1b44ce38c66 0x784197854c99cb)) (q (w 0x106c3c04d078b06 0x21242518c4a9a13 0x4fc09c8819197a 0x63a40cc42b107e) (w 0x3741574cbd9452 0x48c41f818e9a17 0x343e16e89ca9a1b 0x1bfa688c8410e7d))) (q (q (w 0x1d543e24d13904a 0x2e5418285e29a2b 0xa5c3aa813f1a2f 0x346630c80010856) (w 0x63c29b883f116a 0x40467d816a9a37 0xb7454681a9021a 0xa5c4c7871f1a26)) (q (w 0x274c0c78d0d1a36 0x15224e9ccbd0caa 0x14e43184cfb8bce 0xa5c2548745055a) (w 0x346e4e9865a9a1b 0x1cd268eccc50fd9 0x34742548b091332 0x1cca68fc18f13a6)))) (q (q (q (w 0x274e4e9818f1082 0x8c4134c269041d 0x58439f4d21846a 0x3262691c4a91612) (w 0x1cb439b8bbd027e 0x3a458482970422 0x34960c784a91186 0xa5c29b8ca31931)) (q (w 0x2c2446180e90e5a 0x10ac69185fb16fa 0x12a4000818f0422 0x326458486e09933) (w 0x63c4e984a9104a 0x221a4e9cd1f1a36 0x184a64cc4b10946 0xc3c5944d1b8b02))) (q (q (w 0x1de03b81589653 0x333440087550cf5 0x274c16e86150b02 0x298468c467b997a) (w 0x22d40c786ff107e 0x2be233dc18f0cf6 0x346665e8ccd85ba 0x331437a85810c19)) (q (w 0x63c65e85fb13a6 0x348e42086e09a3f 0x19ee33d8d191a3d 0x63c33d81351051) (w 0x218468686f28cf7 0x343466d87c09a33 0x32f44e98d19031e 0x20643fb4d19831e))))) (q (q (q (q (w 0x218430787c10bf6 0x1fb4379858105ba 0x4692460f8002 0x1bfc2c08b9e9033) (w 0x20643074b9f8dea 0x63c4e98cbd1a32 0x206443086e09033 0x274c30784a91612)) (q (w 0x206668c818f197a 0x5845cf82dd1639 0x32f468c860f1032 0x63c412818f13a6) (w 0x6fc116460f8cf6 0x17f465f467b837a 0xd341a58c3c9033 0x2c7619f8cd493a7))) (q (q (w 0x1cf2582c28b1609 0x15ec3064b9f909a 0x32fe26e8736997b 0x2b3a4f4c13f13d1) (w 0xbfc6254bef97de 0x33562bf860c9897 0x1eda68cc13f08d5 0x79c2a44d1f810a)) (q (w 0x1742b64d25865e 0x228e04c88a29a4f 0x1ab2694c5c10ad1 0x34ae00b800d0026) (w 0x1804125821f1a51 0x347e0478d1e843f 0x34a65c882530a8d 0x1cca58ec1ef1639)))) (q (q (q (w 0x32ac3924d2d909a 0xd1442687249957 0x9b4148484d8eea 0x1522136c0c7017e) (w 0x562697c0330062 0x6ac0624d3180f6 0x320e2da8c829a67 0xab22a8c55102f9)) (q (w 0x4344b64d35838e 0x23b647682ae92db 0x110269bc5bf1065 0x1eda06cc0d9092e) (w 0x181453d444180fe 0x29ee16e8b5e892f 0x308a181c303085d 0xbfc58b442f8862))) (q (q (w 0x2d7e1808c24962f 0x23fa611c4b31179 0xc0462b48ff85fe 0x315e2c68c62984b) (w 0x274a2c5c58d0b15 0x163c64143018602 0x2f7e16c8bde93a7 0x303a631c2db15f1)) (q (w 0x2c2439f4c8380f6 0x34ee58487249a73 0x34f620580731879 0x183a69fc9550e65) (w 0x21443704d41901e 0x1bfc4338ba09a87 0x1f342bf880090cf 0x1f261fa87c89a8b)))))))))) (q (q (q (q (q (w 0x326a3c0850735 0xde26a4c41b082e 0x16f269ec3731a7a 0x13fc57945bd8d6e) (w 0xd7c10489a08d6f 0x35361438ada9a97 0x59246dc13511b5 0x16fc5764d4f8112)) (q (w 0x1c126a8c5330ae6 0x25226a9c6e501de 0x252627c87a9002e 0x9ae1358c731599) (w 0x31ce37b80ef0e2d 0x9f6141827d0d19 0x4c00b800d0619 0x295619f8a549aab))) (q (q (w 0x118a6abcb230dc1 0xcdc4c48d598072 0x35761f18b5e9ab7 0x357e299857511ad) (w 0x7b65ba823903d9 0x358629981e11311 0x21ba6b1c3c50675 0x4d41da8b6f163a)) (q (w 0x2ee43b5486f89b6 0x1e943704b1d8bfa 0x4c00b830696df 0x359619b83310772) (w 0x2d7a6b3c06902ad 0x4cc6b34b5f808e 0x10dc1dc83089ad3 0xd7c19683250872)))) (q (q (q (w 0xe6c1ce845d06ae 0x6fc1854d6b8af2 0x17cc21c856d13aa 0x117423180330706) (w 0x35ae2fe85791ad6 0x2d7a6b6c8b1002d 0x2d7e235846d09b2 0x64449284670a29)) (q (w 0xeb428244678822 0x19c407e45058752 0x1b126b7c0010cba 0x149a6b8c2870516) (w 0xfbc0094d73884a 0xb741d24d75878a 0x2cee59d86149aef 0x2d326bcc43708b5))) (q (q (w 0x10dc2fc4d7b826a 0x1a8611c86a09afb 0x2cea6bfc2dd0c21 0x1d40a84b3b85b6) (w 0x360e14e8c2c9b03 0x25e26c2c57d17c5 0xd144bc4d8783ee 0x10c461e4d8983ee)) (q (w 0x362e4e88c070686 0x4826c6c4170a49 0x237410e4d8f819a 0xee41854d91850e) (w 0x365609a81569b27 0x2d526cbc4ff0a55 0x47436f4b5580f2 0xa4612a82909b33))))) (q (q (q (q (w 0x366e48d85d91029 0x1e4254dca9b0e85 0xd2c42d479180de 0x15d41ce4d9d8b6a) (w 0x368608884629b3f 0xcac04c85830739 0x6fc61986c29b47 0x540058011037a)) (q (w 0x204609c88109867 0xdec1b980230645 0x3c407086688647 0x295e2088a569b4b) (w 0x15126d3c58311ad 0x36a621183c9078a 0x25126d5c00d0615 0xac2cd4dad868a))) (q (q (w 0x198c10e840b03f2 0x45452341f9925e 0x24be44286fe8b37 0x36be099834d08dd) (w 0x1822578c43315e1 0x102c50246098356 0x2cf42f98da6940b 0x2a5e1448a969b63)) (q (w 0x152a6d9c0c91add 0x20026dac1e7066e 0x36243e04db78f3a 0xa1c52588f09b73) (w 0x32940b64a4b8822 0x24f26ddc065194b 0x13f423c493d862a 0xd6c2be856c9b7b)))) (q (q (q (w 0x370614385ce9b7f 0x16426e1c43508f1 0x15e42b34591862a 0xa7462b862c9b8b) (w 0x15a40f782cf1b8f 0x1e342d8878b0a66 0x32ec49684f109d2 0x186440b88310c6e)) (q (w 0x144a6e4c6550f2a 0x315c4538dcb89c2 0x186c16781f10d1a 0x18c45348abd0bb6) (w 0x1e246e6c4af108e 0x1d94393878f1b92 0xb7430380010e0e 0x1bea303c2db0c16))) (q (w 0xb9416786fb83e2 0x71c000862f030a 0xabc07282ad0396 0x1bec4684dc9852e) (w 0x3946e48dcf8c3a 0x72c0e382af0002 0x6e4c297055a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1040449724912705683),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(26,98967322140813),(59,40133852299281),(79,9187550532977523703905),(86,5838905369),(101,9187519004480523280552),(103,7342691439533838475398),(108,117661972979867),(109,968373436022988947),(127,46731995848709),(163,14362542231),(164,900803498022150168),(170,382819713698390024),(176,8523620439),(177,68008866462291280396451976),(183,18445188565120529758305334745335291919),(184,614087781132797087528974090376),(190,7382630441),(195,53328260268044),(196,6912647209),(199,761166616981053492),(200,40134926082070),(210,51679127085070),(218,10773389486384832880644),(219,144296340689158281091032394228289358675972),(220,9224480049372071608498),(221,218259904036963),(230,55528894382121),(234,247607957088679772347728805894),(235,7674552683927042113669),(244,810742502202318980),(245,1026915284316102788),(246,345766600184131144211914600390511276654724),(252,1148624504629470212149619983843289499711979528),(256,262474118076930293647676858374),(261,105014636109975),(262,569512266319569475458969960583),(263,126455515504774),(266,116553869893655),(268,88255274414892394825711620),(271,631419546256495266526410383522),(272,101716705206406),(283,900776556631875651),(287,68916889244808478203641988),(290,454910297112125460),(292,1062975421309026341),(293,102266259734690),(294,684593876161511445),(295,6577340475),(306,5369094183),(307,1144051211060379832),(308,126455716831366),(309,4706088549381926692653258597531780),(310,62870489056614781230874760),(315,8523395679379461947524),(318,224857241894961),(319,55528357437448),(328,103915728519336),(339,102266662445202),(353,1117016417478754461),(363,2150158272886700134584116373004294),(372,9261292448533922095272),(374,1121514518205604009),(382,80273342496835),(384,262474421489161483201370275844),(385,32039670540121858879045636),(386,224307217989731),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(397,70126147164364328817721476),(398,454917444138770437),(399,11953868503918762827780),(400,11953940561512800755716),(401,97926681115946059326627910),(412,954875284611965060),(413,1026932878649892996),(414,1026937276964839556),(417,56631426146377),(423,274848683283127074027672223748),(424,98531217785703672605704233),(425,12027736550504854511622),(436,963883583378350214),(437,1035941177416278150),(438,1035945575865442438),(442,1108007568822427783),(464,7382573073),(465,2080579592),(466,136904701313193),(467,15053020595190753755202),(469,923326993851793540),(471,62870046267194771252543621),(472,932334193106534532),(474,572010484829044761),(475,986377388634980484),(476,119860593524899),(480,67076048461901),(495,1148554259522642124),(500,9076843046387410321519),(519,6510190609),(535,50033617788953),(544,9150274191577006022788),(560,1022438075987951764),(563,436896997510029337),(570,122608969900183),(573,122060220711062),(576,1013428127551529110),(580,2150173130585244568318257590927387),(586,1108003719927357575),(587,1071983720276877513),(588,9187519006129790722216),(595,123314344747336099095494722),(603,2150173130585465956269840052797468),(612,123160135106716),(614,633893310382804293647429370012),(615,7859218307238809895077),(618,8523620443),(623,8523726942),(634,2555846082063747991168796903096350),(642,123160269340877),(664,810701265415364660),(666,990910129816969369),(671,1026875697132175447),(672,6778552356),(680,463914746849337383),(685,15906472125),(688,616568497283720817802066059390),(689,47834460495901),(693,1071984270166769830),(695,1031423831812808851),(709,32946955232168386186657838),(712,58830650777673),(713,1040491),(714,1677885459),(715,3959857188),(716,572010485164728393),(717,4706086068968265545804269367795861),(720,55531444805705),(723,119688342092276803664707650),(727,15906472108),(734,311994441502579288907440308268),(739,139654017630414),(740,66498484090639526938181777),(741,139654017433774),(745,6375989296),(771,9482747951909220589620),(772,8302034753246343700625),(775,92915846799445),(784,8523595835),(787,9076816018191502762162),(788,139654822838458),(794,69826371133471),(800,9482775003198496850098),(807,1153061708313116862),(808,529893954080372617586217771156),(814,1751936540138848260),(815,47834259308569),(816,454910296977907782),(817,328789163828887577),(818,77078245489497428155171038),(819,1823994134176776196),(820,1842008532686258180),(821,7748447747163028619411),(822,3350793),(823,70126147164358281033916580),(825,990909030104211613),(826,83573018247301),(827,3350811),(829,1044936280432255139),(831,7268845915344198598789),(832,8560320691627848442054),(833,391859901389053977),(834,14352044320389790793794),(835,1783483730447679532),(836,14499618272979467206722),(837,1819512527466643500),(838,1842030525603495980),(839,80273342496875),(841,3252549),(844,3252551),(846,14942340130748496445506),(847,756685010740740136),(848,1564845),(849,1941645),(850,1026900988382969956),(851,549710364806472495737670254724),(852,815249950523097250),(854,900800198816596040),(855,954843394345042004),(856,1143994578694602878),(857,963850593599782998),(858,1035908187637710950),(859,9445881507353221210272),(860,684627416702812184),(861,1008886589873487968),(862,810728206269186100),(865,657604719426961424),(868,1062977070777794597),(869,8560329696078257004680),(876,15906414781),(884,609136020754357694537387278470),(885,4021795574920931483652),(893,262463237744544753136515039236),(897,9187509997278986576008),(900,454911396825079828),(901,16643710999),(909,7248412713),(912,990910129817165977),(913,80273342496798),(917,436889300727308305),(925,1144000075715674197),(930,6510256196),(932,1031441425810882708),(933,1008921229187940551),(938,1040487),(942,262463237560086321246666539012),(944,1144040757645352982),(948,564556275180358766082282168468),(956,1837526928593764418),(960,136354073264332),(968,123615875086324775648419849),(972,827428),(974,6778429481),(976,5704687645),(978,5838880799),(979,1031445275377049801),(980,1148541615004549255),(982,9408969982265559056532),(983,959382182504964176),(984,884795),(985,828761848245551251),(987,136349240836228),(989,7859213796492960931987),(996,1076477972109123735),(1004,262470492037476332793191866412),(1011,47830433710087),(1017,136349643104276),(1022,1031445275242373253),(1026,1368086),(1030,6510272543),(1032,1787976885251268612),(1034,463922444504809545),(1035,1040478),(1036,616563963369094323334083297414),(1037,6383316631413488566420),(1038,463918596079820825),(1039,9371959420870940672028),(1040,436896997308620825),(1041,46732801359897),(1042,5704687641),(1043,1148536116574019782),(1044,46732801155094),(1045,8523620383),(1046,55528894308390),(1047,5838675988),(1048,8523825255),(1049,1153061708313116883),(1050,66498963579883003948712076),(1051,6778748950),(1052,8523595798),(1053,119989023840511190087385094),(1054,29138735923205),(1055,434198),(1056,5838905375),(1057,50583374045204),(1058,1148539965200285846),(1059,8188076061),(1060,1040476),(1061,9187518998432538239112),(1062,8486258926478252646440),(1063,572004986935042070),(1064,69824827531295),(1065,959382182840926341),(1066,959382182841196677),(1067,29140413816857),(1068,1121531562716209321),(1069,60480052568134),(1070,990909030104211609),(1071,1153058407294894249),(1072,1153058407294771353),(1073,136904701452472),(1074,101715093651496),(1075,75263933990460254728028184),(1076,8707894651363880632489),(1077,74357498236005668642955430),(1078,1040449725517078678),(1079,8560329651540653170713),(1080,1013427028241260745),(1081,999917328266346631),(1082,1153058407294869673),(1083,9408852905719019782279),(1084,833251703238492188),(1085,689132662241525788),(1086,1112492474403037332),(1087,990909029768831124),(1088,136905774579798),(1089,6198795141428650868776),(1090,9371635122109512581172),(1091,262470492037476332793191841836),(1092,140754200223928),(1093,1153031468118360136),(1094,1121531562716111001),(1095,1121531560635859113),(1096,7933005284632488460420),(1097,136904768676024),(1098,120960709206164),(1099,70125040170545079710187655),(1100,827484),(1101,1044947826982305928),(1102,959379434061930643),(1103,125354527006744),(1104,9445854497302006636713),(1105,8560194574892745908377),(1106,8449622213886123122823),(1107,15053020599039849799746),(1108,17614319690372888063741565640026431525),(1109,1153045210403151953),(1110,60480052420678),(1111,495452589698629654),(1112,9224371956933029240979),(1113,8560320698774472663204),(1114,434196),(1115,3557007385),(1116,8301994213702737592477),(1117,9076816019291618558130),(1118,753715),(1119,959379434061930644),(1120,101716906410025),(1121,6174449684),(1122,1121531562716209305),(1123,1044949476249731081),(1124,1153058409375146137),(1125,141304090321071),(1126,139650057117748),(1127,9187433413538822389784),(1128,434214),(1129,70126147164364328548991125),(1130,7859069664260307075112),(1131,8560320698775009566884),(1132,1368117),(1133,10201260055),(1134,900803498021822473),(1135,900767759061950487),(1136,684600476050317336),(1137,6778593297),(1138,90712930852902),(1139,1031445275242299525),(1140,9187586561771119640728),(1141,611612505554079163135789801636),(1142,69825297031188),(1143,1044961022799618212),(1144,53331213451272),(1145,2150190453584585897409895756611588),(1146,1044961022799610052),(1147,8744801638214412869768),(1148,53332622835789),(1149,8560320698775009591429),(1150,434212),(1151,262473514794756239832910438404),(1152,8486403092793753395252),(1153,108308070047826),(1154,454914145604223049),(1155,463926291520200745),(1156,69825498578975),(1157,59380406575172),(1158,55531511914573),(1159,6510313545),(1160,6510256201),(1161,828761849185280148),(1162,9999933465),(1163,75323056660550),(1164,140754200363239),(1165,69827176489054),(1166,125358687756374),(1167,1148555905367113890),(1168,2751774728),(1169,53331213467656),(1170,436889300727308313),(1171,47831507476487),(1172,999469),(1173,47830836387848),(1174,999525),(1175,9371617095063800545304),(1176,6510329873),(1177,810733705034899477),(1178,6174711828),(1179,1787965337157812228),(1180,8188108892),(1181,6778798148),(1182,55531847458889),(1183,125357748232264),(1184,22541666271249),(1185,884787),(1186,328801260268757017),(1187,8412616116498780954676),(1188,77077323039681759478710324),(1189,17249058913),(1190,1026930671908069381),(1191,7248191508),(1192,50583239565337),(1193,900812290961145896),(1194,46732801204249),(1195,53331213467716),(1196,9999425558),(1197,7248511027),(1198,109960827248721),(1199,67627213692996),(1200,14610298737421724516418),(1201,851279847053607069),(1202,46734747344916),(1203,753747),(1204,6174711876),(1205,7248511067),(1206,66497856775238581711151237),(1207,2550390809),(1208,3726656680789190877209),(1209,10134659097),(1210,40134926188569),(1211,47834460635161),(1212,47833453740057),(1213,117653515845657),(1214,14361501719),(1215,6778650672),(1216,815249949046530182),(1217,963880277930328145),(1218,95668787273862),(1219,109413085282471),(1220,8560320698775009263749),(1221,47833453846550),(1222,9371909852130196578344),(1223,46732801359901),(1224,6510157853),(1225,1108007568553975958),(1226,139646433157143),(1227,103915929829531),(1228,6778789973),(1229,9187383865151929393300),(1230,79171347423262),(1231,15905701936),(1232,1121523316177813670),(1233,631419243840446821342454792354),(1234,118211795779732),(1235,9076811512392852299974),(1236,1108009218089869510),(1237,1108003719121903763),(1238,900799093062967305),(1239,69825901404198),(1240,1121531562515046584),(1241,8187977757),(1242,8523522077),(1243,8412674679794329354372),(1244,139654017376430),(1245,66497856833789775383339156),(1246,5838782495),(1247,828754151395762311),(1248,6789217068524942598277),(1249,8523538463),(1250,9445746396066401747101),(1251,7416419867934143488133),(1252,9076870067985173766183),(1253,136904701681848),(1254,40136738152465),(1255,1035945576267300947),(1256,463918595878494230),(1257,33551491928950896100589612),(1258,9076843046387410083975),(1259,959382182505652377),(1260,1022420481855627428),(1261,887253111956381721),(1262,1022418282630906004),(1263,968391031027835033),(1264,1013430327111630998),(1265,8523710556),(1266,1148541614467629206),(1267,8449626707038779580580),(1268,56630687973383),(1269,103915594285212),(1270,572013782424223761),(1271,8560329696077853819015),(1272,1148541614467727510),(1273,14362534021),(1274,69826236964912),(1275,77681785940469776760602760),(1276,59378527240209),(1277,572013783363952678),(1278,6494006103054195196039),(1279,46734747541533),(1280,959382179284066437),(1281,1040494),(1282,1002763471860651042048936787999),(1283,140754200363223),(1284,6510329885),(1285,1035926878865449012),(1286,9371972920119111884869),(1287,7859141737249454235781),(1288,7859263343234412232836),(1289,16643203095),(1290,14315051745353585434628),(1291,477437092348575785),(1292,6913040420),(1293,6510256205),(1294,50583374045252),(1295,69825901404201),(1296,53332421550111),(1297,9445881521099733065823),(1298,876592),(1299,56627600547865),(1300,16643711029),(1301,204819),(1302,14647097636780345909273),(1303,9408956492909435797708),(1304,2080579604),(1305,1466390),(1306,90718903599145),(1307,136347965464671),(1308,56631426072617),(1309,1108007568822427798),(1310,7674777890300112208007),(1311,10134478942),(1312,14966513791),(1313,1148536116574019785),(1314,990909030104211589),(1315,70126147096801536703266948),(1316,69825901404230),(1317,454916893577650184),(1318,14966071369),(1319,3726625152843020312601),(1320,50581092057133),(1321,1144034165945630846),(1322,109414628007944),(1323,7181443145),(1324,3355697177),(1325,1031441426146336915),(1326,6510256208),(1327,107),(1328,1040485),(1329,55531847458852),(1330,53328394559513),(1331,876636),(1332,753723),(1333,16644866140),(1334,990910129817165981),(1335,8412530502476195242009),(1336,7416419867933875028103),(1337,1040453574143418569),(1338,6778748996),(1339,46731324792857),(1340,59380540940356),(1341,9187383865151929393302),(1342,7248584772),(1343,108312969494662),(1344,22542538678277),(1345,1026940575633997924),(1346,77078245489489180878422206),(1347,454889953395154949),(1348,1040449725718405270),(1349,8117535783463230546077),(1350,8301863581822666064020),(1351,8265123246852728389780),(1352,65894390187793823386845316),(1353,6510329941),(1354,981902380337037398),(1355,22542404493329),(1356,1026937826452086931),(1357,103366442377268),(1358,9076798001593969737874),(1359,8412697195593711812805),(1360,68916815457832183499653268),(1361,56631627399209),(1362,6510329929),(1363,959366236432547868),(1364,40133852315665),(1365,8523620381),(1366,77380661420849021262217422),(1367,139654017458350),(1368,15053002578593220976646),(1369,15053020599039984091202),(1370,636378257774015593834987724966),(1371,968391031363379333),(1372,7859209291242790887558),(1373,1044947826981871749),(1374,753709),(1375,6912548886),(1376,53331616145476),(1377,46734747344921),(1378,7248551965),(1379,6778789917),(1380,8560226109437932347527),(1381,8560257638483815964807),(1382,70126110207819738898301060),(1383,74357498236005667501834374),(1384,70125962606845551457730696),(1385,15436906723),(1386,1044949476249747589),(1387,70126110207823587592184006),(1388,959382182505652371),(1389,56628070391816),(1390,55531914502217),(1391,1108007568553951303),(1392,16643309593),(1393,12027664488512367419431),(1394,136345951641625),(1395,6912622639),(1396,53331683303455),(1397,140202431144134),(1398,9408961004756541432034),(1399,1076488417469587590),(1400,51682885181459),(1401,9445746397715132653728),(1402,69826236964944),(1403,8523669598),(1404,140204444491960),(1405,7382802480),(1406,7416419879479216906373),(1407,5192928283521803745930055792517254),(1408,85222352937094),(1409,6789122479188067098757),(1410,7248551953),(1411,63778253305456582278062212),(1412,53332488675359),(1413,6510313489),(1414,609136020496080754009288392838),(1415,9187514494832574906515),(1416,7932928701997742358663),(1417,1049447026616762533),(1418,828750302635262087),(1419,30225949719762040749342724),(1420,564565040003244952883033219204),(1421,68915560935102388437680260),(1422,9445854489051373568040),(1423,8523653212),(1424,6198813158030546354216),(1425,53332153073695),(1426,1062977070912282788),(1427,1121526065091354820),(1428,1121523316177084485),(1429,1108003720128938134),(1430,544758000001881679439592751252),(1431,7859128219301800099880),(1432,1121527164602982497),(1433,1153058409308528824),(1434,6913040452),(1435,8560329699926614810820),(1436,120960709206212),(1437,9445854479156642119833),(1438,1031445275242807497),(1439,59380540940324),(1440,6510305367),(1441,753741),(1442,794701),(1443,1237042),(1444,9187528000683587739782),(1445,7268863942938726662278),(1446,29139004497942),(1447,120960574963845),(1448,6789217068524136882277),(1449,1148544913002610895),(1450,40134926172177),(1451,1108007568553951367),(1452,7859141737249454194841),(1453,1144037465621381325),(1454,70126110207819738898407560),(1455,2069045966237253913933491984211972),(1456,71335072983970160288530573),(1457,7859249834636969386117),(1458,990909029500035205),(1459,9408884439714182586569),(1460,53332018872340),(1461,544759511306622050728527675525),(1462,8302025743298712903840),(1463,83568722591768),(1464,1040449725517054102),(1465,815235655193903188),(1466,139654017433777),(1467,1031441426750709908),(1468,8560329699926145007752),(1469,9408911461862038323398),(1470,1121531560635736217),(1471,9445746397715132317841),(1472,1108003719927685270),(1473,1121518367436087446),(1474,589329584920792348176835461254),(1475,15053034108739421585474),(1476,3557023769),(1477,140754200355017),(1478,117112082899092),(1479,9408960992110882447510),(1480,71335183677961894102401192),(1481,140754200355045),(1482,15089819494550180372486),(1483,981897982155882520),(1484,959366236768223379),(1485,1826943),(1486,1013427027905642644),(1487,136345281011782),(1488,140204444549345),(1489,1013429776953188487),(1490,999917328669024391),(1491,1121518367436087431),(1492,6308945945),(1493,71637304344289428509073540),(1494,102266997989525),(1495,4807505549463016331527576549130372),(1496,2474716443648698497529500680732678),(1497,75264192600716641195188359),(1498,76775608134141813517041800),(1499,1022440824767094985),(1500,1153058410315178185),(1501,12685050031),(1502,463918596079820822),(1503,950360688592978068),(1504,77380661420850670529659086),(1505,1031442526463664276),(1506,1153058408234393753),(1507,1044962122512236653),(1508,120410818699412),(1509,8560329692229227577479),(1510,138003609215111),(1511,1013427028240867476),(1512,8302034753246612496544),(1513,9224493560170953719986),(1514,1031445275242733716),(1515,8449599694788474871961),(1516,120960574455955),(1517,1031441426146295955),(1518,827460),(1519,1121522214786998441),(1520,9408852908469007302810),(1521,8560226109437932544153),(1522,7674750867053080682629),(1523,1148554809748234424),(1524,1153058410314768537),(1525,9187523500931043066009),(1526,53332153114644),(1527,4990064567963310287404148496597126),(1528,609136625549358436973267959942),(1529,8744801638765309755528),(1530,70126147164360480325664904),(1531,8560320698774741164228),(1532,1153045214430617760),(1533,53332018634772),(1534,9445881507354093740192),(1535,6778691661),(1536,1117003217700716560),(1537,14610321265866765189166),(1538,454914145738465353),(1539,463918595274121235),(1540,1049450876786745509),(1541,495452590436966473),(1542,810695765172363287),(1543,47830433693704),(1544,9371914347487110922366),(1545,66498779337645340180627590),(1546,5838782483),(1547,6789217058628868120709),(1548,7932928713543084351635),(1549,6912598038),(1550,122060220457095),(1551,122060220211335),(1552,1040455223679312073),(1553,5704671261),(1554,262474119257666047147497807878),(1555,46733204037657),(1556,1116979029519540358),(1557,1144037465621504206),(1558,262463237744553761983627837444),(1559,463924642588180487),(1560,454916894383292489),(1561,6789194545579204747280),(1562,60479649685552),(1563,136905774579814),(1564,1008926177124515936),(1565,7248404528),(1566,262470492037476332790507159556),(1567,8154384229017440518280),(1568,7859258844035449143429),(1569,8744747577974843482260),(1570,8191322730618124664967),(1571,8560329705974398263431),(1572,119687567288493311217205314),(1573,262470492295739760873408970758),(1574,990909029500002437),(1575,572004986935042073),(1576,7859159753297432412313),(1577,9076870068535266394247),(1578,304565289076457720656460890156),(1579,4021795574920528740398),(1580,828750302635253896),(1581,69825901404208),(1582,139653278392420),(1583,1121522215726686392),(1584,75264118773201901591314632),(1585,1148554809278111897),(1586,1153058409174081720),(1587,29140078370836),(1588,14610298739071461736514),(1589,1062977070778040357),(1590,56629546786854),(1591,95668787273879),(1592,492749102924242514252317917318),(1593,8486204919017993052181),(1594,56221839829148782371831961),(1595,97318457409577),(1596,2231327530822287311265727915565060),(1597,990909029164687517),(1598,7248502869),(1599,1112492474403037348),(1600,328789163828871193),(1601,391853302507315220),(1602,69825901232169),(1603,14966071376),(1604,7859159753297432559769),(1605,69825498636361),(1606,69825901371479),(1607,9371959419221405409406),(1608,140204444549304),(1609,1035947774888738918),(1610,981897982156111924),(1611,7248552021),(1612,262471398990104467996261335084),(1613,1044961020786016348),(1614,981897982156013608),(1615,59243416400319521383055493),(1616,6174449700),(1617,47834259333127),(1618,55616233072567010814296080),(1619,6789163015433339699345),(1620,98961885397015),(1621,756652568838610964),(1622,77380661420849020725223623),(1623,981897982155915292),(1624,55528894382125),(1625,6641507992001781465140),(1626,6913015855),(1627,756674562762661928),(1628,15089819494548301324294),(1629,8523825199),(1630,1153058410315178153),(1631,1035883995898568791),(1632,76775866388575340004229286),(1633,69825498677335),(1634,6778691637),(1635,9408960999808268959913),(1636,702645110458007573),(1637,8301958181607116439685),(1638,1148554809278013593),(1639,42208039743296160667176812781859414037),(1640,1013431426018943123),(1641,70126184003803232857030790),(1642,1153058410315161801),(1643,1117016417277452433),(1644,59380406591561),(1645,6778691657),(1646,136352864444501),(1647,47834460618772),(1648,1044961022799347876),(1649,17249009791),(1650,77077839584549018143350918),(1651,1143993478645850185),(1652,136345952157783),(1653,136345952116821),(1654,136354474942549),(1655,6778691613),(1656,136349911654485),(1657,1144024266179592293),(1658,139654620438613),(1659,16643407897),(1660,53332153114692),(1661,1112516666678870180),(1662,125357748093000),(1663,1026930672713506888),(1664,1026943873765253192),(1665,900773258164101192),(1666,454916894517534793),(1667,1062975419631083653),(1668,9150598490336890831049),(1669,9999654962),(1670,55531847458869),(1671,1121523316177576089),(1672,139646433157173),(1673,1143997876692230197),(1674,126457260007496),(1675,20272795989113240088472460942880448518),(1676,51682885648391),(1677,1121531562514907305),(1678,1026943866785931317),(1679,1117003218775326857),(1680,70126183868677649702387846),(1681,83568722616344),(1682,8560320698774204096645),(1683,74357498236005667501695111),(1684,71335183677961894102442152),(1685,981897982156275784),(1686,1008859098928291910),(1687,1044961022799061125),(1688,40134926082068),(1689,68009751991577410062631048),(1690,29140413947945),(1691,9445881510652762808527),(1692,1143983581094969431),(1693,756658069886918696),(1694,17614096554155175573891340048665821190),(1695,1008859098793811993),(1696,1144007222541082709),(1697,684616968187846680),(1698,9372067513853228646472),(1699,8560226109437932413063),(1700,1013429776953188485),(1701,9187519006128850985095),(1702,6912548872),(1703,5903647236803349586053),(1704,1148554809681158351),(1705,6198808653876867432469),(1706,124809201172684),(1707,684600475513389080),(1708,990909029164556421),(1709,8560320698775479427205),(1710,30831113605845255811284996),(1711,1040457422299799716),(1712,8560329707623531487365),(1713,1026935627428962436),(1714,1031444175731146949),(1715,40133852315655),(1716,47833654960135),(1717,75264155657681749908463764),(1718,75566055071188231870718099),(1719,25388475337673277540712452),(1720,11275468849),(1721,557140121178904981742852243600),(1722,1076480171736342663),(1723,136904701190297),(1724,120960977641668),(1725,47832312815641),(1726,9224480046622621474994),(1727,1153058410314670233),(1728,184661330094096401),(1729,262463237486299344951694114820),(1730,8523332621290513440921),(1731,463918595072925721),(1732,463918595274252313),(1733,144296839372815204997317922345670596935684),(1734,9445746397716005118153),(1735,6641530511650326749316),(1736,900803498021822500),(1737,65894242622850078675615876),(1738,5838675976),(1739,9445881507353288368288),(1740,7859128210505706209304),(1741,572013783833829449),(1742,56631627538511),(1743,8523427200731180466312),(1744,990909029164490905),(1745,8449568166842304110745),(1746,15089733919008555704326),(1747,8449626716386238996644),(1748,70126147164370926223081672),(1749,65894242622850079749456006),(1750,3800421132488487018521),(1751,463922444504342535),(1752,8449599694788474773668),(1753,25388475337674377253666820),(1754,8707894651364685815941),(1755,1144039658133823529),(1756,67707225059972261620293657),(1757,55616233072508736563707913),(1758,9408947486809692717254),(1759,74357461319993474833260710),(1760,7382859817),(1761,1108007568553976006),(1762,75264709141078651300290758),(1763,4501410920836977025070),(1764,58277673377821),(1765,436899746759172127),(1766,3911146629076915314717),(1767,304565288633632268000233144324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752872,get4 s2752872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18646e8c59d0c59 0x1954299871f0a8e 0x372438987150e2e 0x182c1568a5f038a) (w 0x181c0c48297039a 0x31a42528d6e9b93 0x374e000893712c2 0x1dcc156853318d5)) (q (w 0x1864316892d0b3a 0x19543be87550eea 0x182c16e8dc90ee2 0x116a635c607052e) (w 0x373a2cdc4630b36 0x1e943b74dc981ca 0xecc6308dc90e4a 0xcac22e8a8f0916))) (q (q (w 0x151c2a685f30a66 0x71401380dd0b3a 0xabc52f86310c5e 0xa5c2858abd055a) (w 0x18c45e387169b93 0x21e415681c50312 0xa5c16e80011b92 0x22543d28710978f)) (q (w 0x12bc38082af01ba 0x2f1c6e4c297093a 0x2f1e635860b0c0e 0x297c3ce8dcd0e69) (w 0x375e44c87729bab 0x375c3ce8dd50e29 0x416e8bc71b92 0x1cba5e3cc6b0c0e)))) (q (q (q (w 0x372652f87a11b9a 0x37266e487a10ed9 0x3a407d8dcf0c5d 0x12a41578dcd957a) (w 0x372438c88790e1e 0x181c00082dd052e 0x159a38ccbc718d6 0x11324c3c569130e)) (q (w 0x179c47a4317862e 0xeb41d98424978f 0x373e123817a9b93 0x149421081af0a51) (w 0x7040e185f89bab 0x373e00a8dce9baf 0x29e26ecc35508f1 0x96c5c84ddb862a))) (q (q (w 0x13ec6ec425b8a8e 0x2bce27d8af29bb3 0x11e46eec5f30ae1 0x4c1b54ddf8c0a) (w 0x13ec5bf4de187d6 0x36f63018dbc96ff 0x108a6f1c0070289 0x379e3298de587de)) (q (w 0x2dee2df836116f5 0x7562d2859f03a9 0x7e0ab801f02a5 0xd360ff834d12f1) (w 0x25e6515801f0cd1 0x55c20780451879 0x28ac16a84d9003e 0x11609a8b411752))))) (q (q (q (q (w 0x7842a48033045d 0x14cc2b98566881f 0x2543c14c3d8bfa 0x12fc22d4de98d8e) (w 0x8c1814deb9aca 0x564228844b0086 0xc2c23c404382a6 0x127431844518612)) (q (w 0x10046f7c5251bdb 0x13f432a8df18baa 0x37ce2cf8a610d62 0x12bc3578a8b0031) (w 0x1522545c49d0952 0x2be43ee4df58ae6 0x37e61a2846e9bef 0x288e4578a2308dd))) (q (q (w 0x1dba6fdc3451249 0x70c2b64dfd94de 0x140464a4dff837e 0x32a43c34e018a06) (w 0x22ac44c4ca9886a 0x16ba455c59f0baa 0x15242a38e03864e 0x6f411d879d0eae)) (q (w 0x20b43524e058386 0x1ad40fb8e050afe 0xb6c34f80cb0d7a 0x2c00a81c305ba) (w 0x8ec63a482d8022 0x31d612381bd0382 0x161404c8dbf1a41 0x31d435e879d0e82)))) (q (q (q (w 0x6f44168c5f0d4a 0x2c00a81c3037e 0xa4a416c5ff0022 0x8ec1168d210126) (w 0x9040df81bd0022 0x30cc13d85ce9c0b 0x1d5a1d0c59f0742 0xe862ff83a11a36)) (q (w 0xa1c57c8c350ea5 0x4400583a10d3e 0x2d1c0b443a1802a 0xabc06e821b00ca) (w 0x1d5c4e586b503ee 0x2c00a879d050e 0x1752703c2970022 0x37cc3a98e098822))) (q (q (w 0x167c008800b002a 0x9ec1458c329be7 0x38142c087569867 0x1d04619854f1be6) (w 0x1ab463a86bd1c0e 0x440058015105a 0x1d642bd85689be7 0x16c470387411be6)) (q (w 0x6fc63a86bd0742 0x20b435685ff0386 0xe8600a80110016 0x1e743ab857319c1) (w 0x20b60e181bd0476 0x1af416e869f0eb2 0x2c00883a105b6 0x234435e4ce1802a)))))) (q (q (q (q (q (w 0x54008800b05b6 0xb7434f8ce103ee 0x4400580150742 0x1d5466087588743) (w 0x1d8c12081c3037e 0x1a7a670c5ff0742 0x1d642bd882d905a 0x4400580150eaa)) (q (w 0x31d616d8c749be7 0x1d8c6708df30e86 0x62435e43a18742 0x2c00a875f18ea) (w 0x3152670c6e30022 0x2b9c658862d0f62 0x167c2ea840b080a 0x1a9414b875b0e8e))) (q (q (w 0x38142c285810d5a 0x33843a082dd1866 0x1b8c2a78c750d7a 0x1d7c0058011002a) (w 0x3156143869e9867 0x206416e857b1145 0x20b40e181bf0022 0x31d435e8c330eb2)) (q (w 0x54371875f0742 0x2fc21d0c0110016 0x1b8e0e181bf0022 0x16ba40ccded08c5) (w 0x14e440c482d8662 0x2e3419d4539861e 0x228e2618bd09033 0x2b7a41dc0e91075)))) (q (q (q (w 0x6f44774adf89a2 0x23be2a385af0386 0x1a7a5e8cc551869 0x15c42bd833f124a) (w 0x4400580150ad2 0x24961d081c3037e 0x2c00a857b17a1 0x2a9c1634bd18022)) (q (w 0x2fc60de80110382 0x2252619c0ad0741 0x30cc3598b8312e6 0x1454268849d0ebe) (w 0x243c25486af0822 0x4400a800b0742 0x1d446c4869e92e7 0x2a9c5f8889505b2))) (q (q (w 0x12bc24e89730e86 0xe8448784a90d5e 0x1d7c00880150016 0x10d432089b892e7) (w 0x2f443718dff140e 0x1d642fe89250b62 0x243c25486af12e6 0x2c0e080150ebe)) (q (w 0xdbc12081c30022 0x6f411d88ee8dc7 0x2b8c2a947598386 0x1a5418f45538aaa) (w 0x25aa18fc4ad0d1a 0x2c3db48ef8942 0x1d62492c011002a 0x25c149496b8afe))))) (q (q (q (q (w 0x1a92149c2310cf6 0x2c00a896b0b3e 0x2494371874d0022 0x6f411d82928cf7) (w 0x1d42149c241037e 0x17ec6eb8435015a 0x18b430b86190ec6 0xb6435e88250d5e)) (q (w 0x285c3a085850526 0x1a9433d875b0e8e 0x1b8c3a6892512d6 0xe8400a80110016) (w 0x19ee26084628527 0x26e2371c4fd1325 0x26842b487479742 0x15b23a6c5fd0ae6))) (q (q (w 0x70c0df85690e8e 0xa4c3a985fd0482 0x13f417d864e8e8f 0xbee12382410caa) (w 0xbec3adca610ec5 0x15e457782930ea6 0x1d4c3a686a50e8e 0x6fc0e182410526)) (q (w 0xbee008800b002a 0x15c414385b115f5 0x1d1c2bd869f05f6 0x70c0df874d0d4a) (w 0x5414987530482 0xbee2fe80110016 0xa4c3a986550eb5 0x24961438afa8e8f)))) (q (q (q (w 0x1d3435285b10d3e 0x70c12082930ea6 0x440058015037e 0x1a943a385fd197a) (w 0x90414987530e9a 0x2c00a81bf0386 0xc541bc42418022 0xb1c08e82f88e8f)) (q (w 0x6f40e0823b1536 0x37ba0dec743048e 0x1d1c35781bd0c16 0xfcc03d859f0f3a) (w 0xfac35286ad0d3e 0x15e42bd833f06d2 0x9042b485710ae6 0x70c0df85fd05f6))) (q (q (w 0x2c00a82930ea6 0x1c8a0dec3a10022 0x44005801512de 0x1a7c35a81f70742) (w 0xb6400a80110016 0x2be43a941bf837a 0x6fe14981bf0eb6 0x540de87550d69)) (q (w 0x288a0e0c0110016 0x10d43a88345026a 0x18342c286ad1bae 0x6f435a88250d5e) (w 0x1d8c32a85fb0742 0x1d0414987530382 0x54008800b0f3a 0x70430b892c8383))))))) (q (q (q (q (q (q (w 0x2c00a81bf0d7a 0x7dc33141bf8022 0xa1c0de86b50383 0x16041d0869f0d5a) (w 0x6fc3ab896b0eb2 0x6f6008800b002a 0x29b20dfc6051b7d 0x6f43db423b8982)) (q (w 0x2e00880150016 0x18ba0dec5ff08f1 0x13f422842418946 0x116a123c6030016) (w 0xa4e005830b060e 0x20fa17dc4a91add 0x134428846ad8246 0x30e4545860308f2))) (q (q (w 0x91c1858309060e 0x2c1d583b70762 0x180c356847e848f 0xc2c18482470d7a) (w 0x288455942478016 0xb440348d828e8f 0x1d5e0ab801f1456 0xc2c1848a3f08fd)) (q (w 0x134400582470d62 0x91c2ff87b6848f 0x11442ff8780848f 0xedc1d883ab048e) (w 0xd0c44342478016 0x38c07986668687 0x159c13a85ca8eb3 0x12a4287475b8ada)))) (q (q (q (w 0x6f627e81bc92d7 0x23d24b9c579159d 0x10843614a238afe 0x288c3ce86a48d87) (w 0x2c1d58307061a 0xec41db8d2b0f6e 0x109a51fc00b0756 0x2a2e1c98399012e)) (q (w 0x2a2c54dc5850f6d 0xedc6958309060e 0x1a7c00583ab0762 0x2a6c1cc4aa7947e) (w 0x2a9c26081210132 0xc2c184830708be 0x28fc34f82a91a56 0xedc1d583b10526))) (q (q (w 0x3d40ac42938016 0xe6403280990d72 0xa4c35787810b0a 0xc241838a3f0d3e) (w 0xeac1d883b71a56 0x183c35742938016 0xe4c545851f08b6 0xc24183868f10ea)) (q (w 0x16141238a950616 0xeac1d883b71a56 0x1edc14986bd0016 0x1d43618394947f) (w 0x15e42b646c380ca 0xc340f781f70d6a 0x17ec34f82cf1517 0xec41db8d2b147e))))) (q (q (q (q (w 0x2a6e00583090756 0xec41db87810bb6 0x1a9449c800b0756 0xc1c69587811446) (w 0xedc1d583b1061a 0x17f44b94aa78016 0x2a9c58f86b09567 0x34ac3c08a230d4a)) (q (w 0xc1c1d583b1076e 0x18a2553c30d0016 0x1c8a174c2e915f2 0xb6c35c86c31256) (w 0x91c54a830905d2 0xc3451182930d7a 0x34ac51f869f060e 0x2c1d583b1076e))) (q (q (w 0x26bc54d86b08527 0xedc6958a230d4a 0x2c18383ab0762 0x2a2c14a86b5061a) (w 0xc2418685f912e6 0x30e41498a3f0d3e 0x34ac22d86af0952 0xeac1d883070616)) (q (w 0x2a9c24e800b076e 0x1ad450f86b08527 0x1a7c14985fd0bf6 0xc3451186a5147e) (w 0xeac1d883b71a56 0xa4e3db800b060e 0x2162174c2d90749 0xd346c546c38bf6)))) (q (q (q (w 0x14ec18c8313026a 0x1604352859f0a5e 0x1ad414982fd0d86 0x1abc4eb86b905d2) (w 0xec41238a95031e 0xaa434783b70756 0xd3600583070616 0x22ba361c58111e9)) (q (w 0xd141a686b10b66 0x4d414982e90d6a 0x63c35789d70d72 0xc1c18582a90d1e) (w 0xeac1d88247152a 0x320a1a6c00b076e 0xd3434f845f01ba 0xc1c18589d70d72))) (q (q (w 0xec41238a950526 0x1ae600583b70756 0x16742cf8b271505 0xd04202866090b3) (w 0x22be0918a328cc3 0x2e5c16d8a8d1636 0x10ac17e8ca31972 0x113433083a701ba)) (q (w 0x12c42518c39195e 0x1a3c31584a90966 0x1a9418a842b05fa 0xc342fe8acf0ae6) (w 0xc1c42c834d0612 0x91c54a86b90d5e 0x2c1db83ab0762 0x1a9418a895f0526)))))) (q (q (q (q (q (w 0x17f442c8acf0ae6 0xd341848307061a 0xec41d583b70526 0x198635c86af0016) (w 0x30e457c89fb0d61 0x4e46258d3c8d4b 0x136426989d1027e 0x10ac17e868f102a)) (q (w 0x1ad41a6869f068a 0x2a5435c86af0cc2 0xec41d58293048e 0xb6c352800b076e) (w 0xd140fb8d87172e 0xd3434f86610d6a 0xeac1d88247152a 0xa4e149800b076e))) (q (q (w 0x152c17ec2591375 0x94c4f3434d9886 0x1a3e24e862a8cc3 0x1c8a352c1351bf1) (w 0x1af41238a951082 0xedc1d582930762 0x16cc60543ab8016 0x1ad61d587b6876f)) (q (w 0x2d5a35cc4fb16ad 0x1764236472389ee 0x257e3118d7c90b3 0xe4c4b9cbf711e9) (w 0x7a40188396935f 0x23d42a2825d0792 0x26ee08a845e872f 0x1aca0b1c10f02c5)))) (q (q (q (w 0x1e524f3c083011a 0xeaa4fdc7dd18f6 0x106c5d18017001a 0x14a45fc852d09f2) (w 0x28d42a643ab8caa 0x167c400832b073a 0x1df414386310b3a 0x28cc44c8d449467)) (q (w 0x12741b784b9191e 0x15e41ab8ad69467 0x2e34604845e946b 0x1962545c2cb147f) (w 0x17dc42e8a9b8a42 0x2cec16d8c511912 0x2c6c54d89c0954f 0x2a9c15d8b3b05b6))) (q (q (w 0x7dc14382169383 0x27044e5880915c7 0x27063be82db038a 0x118c2f48b130c25) (w 0x2a9c12c89c108ba 0x20644eb49c185b6 0x2a9e50c88089033 0x77c5e8c3a51002)) (q (w 0x71444282db1382 0x2f42442c7950fba 0x1e540ef81c505b2 0x2c4c22f49c19026) (w 0x2f4630886150bd2 0x1ec3e68a331659 0x1bfc0e28287043a 0xb0415d86590efa))))) (q (q (q (q (w 0xb045e88813057a 0xaee4098259057a 0x1024160c4ad0a2d 0x2cb626e8ba88813) (w 0x117c58986590c19 0x2204537843503c6 0x1bfc3ee8b2d0fd6 0xafc285877d110a)) (q (w 0x1f32596c73f0f2a 0x2b8c40488630322 0x2f463be8813026a 0x35145f8c0dd1a61) (w 0x10d429b8c5f1516 0x2f443f58a6f1126 0x2cb43be86ff038a 0x1e5444289c10576))) (q (q (w 0x2a9a15dc7dd1026 0x32043e68d4510c6 0x3202596c77d050e 0x2fde0e28bd1850e) (w 0x1f346a28b8b154d 0x714596860b17ee 0x10dc6474aa78efa 0x20246f6845d1ad6)) (q (w 0x2f52596c59f167e 0xafc59688011466 0x2b8c61b4a33838a 0x1df40e28a330c26) (w 0x1f32519c6ff154e 0xaec3fb8a3317a2 0x221437f89c10efa 0x1f7440981c50f2a)))) (q (q (q (w 0xf601e8d588577 0x2f2442c32b148d 0x2dda1f8c0c707e2 0x71447e4885910a) (w 0x28ce1438c349383 0xf2523c1f705a5 0x2a9e08a803113ee 0x11ba596c4dd1bf1)) (q (w 0x270415d4bd189b2 0x12e425f8de08577 0x35925fbc5290a56 0x9dc23f848b07e6) (w 0x11e2604c605086a 0x302e302856707f2 0x32619cd27159d 0x269a628c4c5097a))) (q (q (w 0x6524d3c60506c2 0x60262ac0cd01aa 0x10e456c4c758922 0x30961f18c2495b3) (w 0x11ac23685d306a1 0x31ee2608bd486a3 0x265e0cb89970339 0x28ea45ec8bd05a1)) (q (w 0x14cc6fa4ca389ee 0x26ee19689ba9963 0x1522670c4bd08b9 0xcac2bf8b770be6) (w 0x19ee088867a9a4f 0x34f621c810b08b9 0x14cc61b85611879 0x23c6cf836c8ac3)))))))) (q (q (q (q (q (q (q (w 0xf9c31b4c37800e 0x3940248dd3102e 0xabc16884b5004e 0xa5c1678849055a) (w 0x7a2024c8b70c32 0x148433f481b9036 0x284233fcb4f08be 0x2c540b6845d0066)) (q (w 0x28460d484c10cf6 0xe3c06b8a3f16b1 0x59c58a816d060e 0x351622e89d70a42) (w 0x2c54589852108c5 0x10e4185891316b2 0x19fa489cd450bee 0x19fe4898aa7177e))) (q (q (w 0x244e1d483b30995 0x1b1a340c57f0d01 0xfb42134aa7812e 0x2a441aa800c9a8b) (w 0x2a9e553839c9523 0x1d6c1d483ef1469 0xf1c64a4a359b8a 0x11726acc48b07da)) (q (w 0x110c24e84af10f6 0x250e4a182d09afb 0x32a63c5859f1952 0x2e726c1c9c30e4d) (w 0x106464a4b9d8662 0x16044644d8b883e 0x2bbc1b18aac9b3f 0x11f423d85ef1066)))) (q (q (q (w 0xb543c3812309fa 0x367c3b281f7137a 0x17ec2bf8b930f1a 0x1d543ca43638e4e) (w 0x2e4c3c683631b3f 0x1c9c2778af686c7 0x2e842ff87950f0e 0x2e4c3c683630c1a)) (q (w 0x21c41958a2286c7 0x367a6dfc5e90bce 0x9da6e2c3630caa 0xd344cb4dd79736) (w 0x434053c0a7066a 0x328c64a84c31bae 0xd360d485330e86 0x2dae1d684c316d5))) (q (q (w 0xdc2a3855b0339 0x325447a84bb14fe 0x5040ad824716d6 0x2ecc5678361069a) (w 0x35dc2fe86550f2a 0x181c0d485730a66 0xd8c6e2878d1396 0x16bc11c8986869b)) (q (w 0x29fc1b4854707ea 0x30cc02f88f5065e 0x29a53fc0090a66 0x29e2998a7f0986) (w 0xf3c351855b18a9 0x35440d8cb10a8e 0x56c02f80a70d7a 0x14cc6bb85fd1866))))) (q (q (q (q (w 0x272c30381a90ae6 0xd341b18dc50f1a 0xda445c8338814f 0x56e4ea8acf0706) (w 0x261c1cd83ef0eb5 0xce435e8d4b06be 0x56c0b281110202 0x35dc2fe865511ea)) (q (w 0x181c0d485730a66 0xd8c6e2878d1396 0x1d320adc0a7069a 0xda45c880610472) (w 0x14cc2b98327079e 0x2ebc593481b8752 0x56c1d4875b1036 0x35dc2fe83630caa))) (q (q (w 0x37143c685330ae6 0x34bc0b2415b869a 0x6a4053815b021a 0x15cc29989cb0c0e) (w 0x29e1b18dc50f1a 0x1e2c5d08a610f29 0x6b40b6415b814e 0xd8e0868164869b)) (q (w 0x1e2a40dc2790165 0x29c24e88b99132 0x2ebe05388b894ff 0x278e4f18af90f29) (w 0x18c2697c8e30d8d 0x6a43838d4b8966 0x1c1c30589c69b8b 0x24e426884b30a52)))) (q (q (q (w 0xeac3ca861915ee 0x1e343c2859f1b8a 0x1e2c0ad8579189a 0x1e2a0adca7f014e) (w 0x37be0538dd794c2 0x14a45fc8b6b1291 0x4346f787950caa 0x252653f80090352)) (q (w 0x2d3a69bc6551a6d 0x32a60538a7f1952 0x12cc0538b1f0f15 0x25243838ca90f0a) (w 0x13f460287869bdf 0x37bc3ca86550a52 0x32a43c28dc50966 0x1e0c53f89490e0e))) (q (q (w 0x29c3c5859f02b6 0x25262cf894282b7 0x1e1c053878b027a 0x2e6c3ca84fd0e4e) (w 0x6a4677870694ff 0x29fc053878b0a52 0x12744f14c058f0a 0x29c3c5859f180a)) (q (w 0x371414388aa93c7 0x1e142cf89e310ca 0x1752455c0a70f16 0x301629289e38802) (w 0x2194143859f1be1 0x32a653f80a70f16 0x116c1e2838b0675 0x17a45d7849d0a4a)))))) (q (q (q (q (q (w 0x22ac65486150c22 0xe2e53f815b014e 0x22ae0a181410d79 0x9dc19f8a490f19) (w 0x2ebe3a188ab08f6 0x2ebc654cd830f0d 0x29fc1c586550f2a 0x29e053878b02b6)) (q (w 0x10e4619805f0d79 0x12f4303415b8be6 0xe6c20085128717 0x12741c58c9506ae) (w 0x56c5c689b708ba 0x17f4306861302be 0x22ac3c384dd1aee 0x29fe05387890e4e))) (q (q (w 0x15e44db842908d5 0x1e1c26e812314fe 0x29c3c487271156 0x30cc5bb87c894ff) (w 0x2cc42b9853302b6 0x29c3c488ab14fe 0x1b1a0adcd770bfa 0xfdc1f583af0e56)) (q (w 0x16fc2b543af867e 0x1e5426888388e57 0xebc0a5882708f2 0xdc1968c950f06) (w 0x2d3c22f8b8d0716 0x1d9409180a70f12 0x56c00380091aee 0x17f4309815d0c1a)))) (q (q (q (w 0x31341e3839c8297 0xfd464a83690666 0x10d421b8c33013e 0x184c0af814b0be6) (w 0x35dc2fe80a70f12 0x1b1a0a5c15b000e 0x244c1c5c1d71616 0x1c1b483f707d6)) (q (w 0x29c3c48579093a 0x194c1fd838a875f 0x29c3c485710416 0x35646f3438b8bfa) (w 0x16fc2b8838b0416 0x17f405383a91226 0x1414329438b893a 0x17f405385710416))) (q (q (w 0xfec2d885cc87f7 0x16643ca838b192a 0x17cc21b859f075e 0x269422f87870bde) (w 0x15cc3c5815b1aee 0x52c2bc87830822 0xe2e24e80a70f12 0x1e521d7c9f302b5)) (q (w 0xbac32983fb9056 0x2a8424785f9054e 0x15741b0855f08ea 0x11d6268851285d7) (w 0xebc39382eb08f2 0x17f424e838b08a6 0x10442b9815b0012 0x1e240a585790f06))))) (q (q (q (q (w 0x2c8c393415b814e 0x10440ad88950f0e 0x1e240a585790f06 0x160416f414b814e) (w 0xbae52c872682b7 0x18321c5c0070241 0x176c175415b82b6 0x29c373859f0c5a)) (q (w 0x17fc053815b0f16 0x21c46ec8c9482b7 0x11e2175c5ff086a 0x28d42f9886d1482) (w 0x15e42ff87950a6e 0x1e0c61082eb06b6 0x8141118bb485d7 0x1e2c62f89a1092e))) (q (q (w 0x1e0c1ad857905d6 0xbac16f886285d7 0x1e32175c783014e 0x2bbc0de43af8eaa) (w 0x1bea282c5ef179a 0xa042ea455d853a 0x157e49c878a8503 0x17e22cccdeb1929)) (q (w 0x334068847d0926 0x35e06b85f88927 0x117422f848f1812 0x14cc30284350926) (w 0x11745a78cb28b9b 0x166425c8ca30e46 0x16663028435134e 0xdaa3e4ce011089)))) (q (q (q (w 0x206a49ccaeb06ea 0x1a449b43fd87fa 0x20cc413481b80e2 0x1e345c9855e904f) (w 0x1b1c3c1828b13da 0x127464a8d8b082e 0x1e4c30c851f078e 0x1e1449988428abf)) (q (w 0x157c4f6c4b90976 0x157e3c980a7093a 0x1864520c49d0c5d 0x17fc0ad861094ff) (w 0x157c5d7c78702b7 0x18ba2afc51f0f26 0x335445c4c0990b2 0x157c3ca85fb093a))) (q (q (w 0x27b245cc7930a3e 0x1e4c3c480a7093a 0x1e0c6068aa893db 0x32546c584170d8e) (w 0x29c37383c713da 0x209a4f6c7930f12 0x2e82606c3ef07d6 0x1e0a659c36f15de)) (q (w 0x2bac3248cb31172 0x303464a848f06ea 0x1e542fd89ed0f0e 0x35643c4851f0abe) (w 0x2f022afc793078e 0x356424787930766 0x22e45dc84229173 0xecc2af850b078e))))))) (q (q (q (q (q (q (w 0x1c9a45cc7930bf6 0x242439349ed901a 0x22e43ca855f0802 0x24264f6855e9173) (w 0x1e1c4f6c5ff1b85 0x142c2638d591212 0x32541f587930abe 0x1e5245cc3c71172)) (q (w 0x1c6a0b0c5fb02c2 0x285c3c54bb98b3e 0x288a659c7650afe 0x288e5bb832b0be6) (w 0xecc263c9ed098d 0x1d2e1e384230e96 0xf1c1d983eb098d 0x24243a58786898f))) (q (q (w 0x157c28587931ab2 0x167c2a6878a8e97 0x363c01c86310b3a 0x12f444989a50c0e) (w 0xe141bf8a5d0f0a 0x12343a584791476 0x1e1c2ff84c7192a 0x157c28588b91212)) (q (w 0x12746ac83c70f26 0x1054289448d8802 0x157e01488fe898f 0x15b2303ca9108f5) (w 0xd6c299857504ea 0x171e2e385cb0c0a 0x2c1a3a5c0850729 0xea45ad48b9811e)))) (q (q (q (w 0xdf402383529213 0x15dc623404786e6 0xd9c5b843738a66 0x2c1e2ff879286fb) (w 0x2d6e21a835d08fe 0x10d45838b9b16ad 0xe54246845a96e3 0x2dc43ca8e01064a)) (q (w 0x2d6c0288b0716ae 0x2c1e21a878306ba 0x34ba500c1151401 0xdac48983f703ae) (w 0x2d3c246814b0286 0xcdc3c580a7086a 0x1e4c4d2832d0f06 0xfea1fbc8ab022a))) (q (q (w 0x1e241fb84791c02 0x1e4c2ff80a7171a 0x1c9c4558115086a 0xfee208851287ef) (w 0x4540828309160e 0x1d0c3ca87c9171a 0x2e0c26885ff08fe 0x1e2421a8d7d07ee)) (q (w 0x2e0a3e4c793014e 0x1e4c3e483f71736 0x282c42d878a87ef 0x2e2c2bf87c98f1a) (w 0x16042bd87c890b7 0x216c3c181910eca 0xcfc1fb86e7140e 0x1f265c1812313da))))) (q (q (q (q (w 0x1e342bc8aa50f05 0x1e243e484d115ee 0x18b20adca0702b6 0x16646eb47c98c32) (w 0xebc319815b0cb2 0x2e0c066830882b7 0x1e4a2ccc9ed174e 0x3c1c5415b82b6)) (q (w 0x116c067849a8717 0x216e3118aac819f 0x4b424e89591129 0x256639383f70dce) (w 0x10d45a785991129 0x100e2018ae89417 0x32ca583c81b12c1 0x2d263c7877f1692))) (q (q (w 0xcac6c7802f0739 0x2d2444c878b1786 0x1e5421a8a4312b2 0x2daa0adc3f702b6) (w 0x2d260d48009021a 0x2d6e01b83d10671 0x1e0c386810f0dd9 0x167c485824496e3)) (q (w 0x3540cb4245862a 0x35621e89ab08fe 0x8942b683831961 0x17f4299857f0446) (w 0x173c0f783e8832f 0x2d841ec43e98436 0x494095893687b3 0x22ee21f88ba9217)))) (q (q (q (w 0xb22313c43f0c4d 0x97e0f1854704be 0x26262a48989060d 0x26264c481e70d69) (w 0x9b25b0c55b0a95 0x370437240a98152 0x13be277863a988f 0x257e2df895f0025)) (q (w 0x41e08381190d69 0x151208cc8dd1241 0x3040d949219aca 0xf441e583d8992b) (w 0x32c21e5c3d507ae 0x14cc6b289211756 0xf4459343d58ae6 0x90c31443d787ae))) (q (q (w 0x4541d84bab9372 0x12fc64e4cb3820a 0x30dc0f44d2f8972 0x15862b985609ab3) (w 0x79c16282a30d69 0x180c37142c58596 0x32e4216844c8dc7 0x10b634b869b0d12)) (q (w 0x113625c84bf0f01 0x23126b0c5771ac1 0x153c2b04d838bfe 0x362e154818e8ac3) (w 0x1c8a4b6c1a712d9 0x13fc69b47238876 0x30362818c0c9a6f 0x302a5b5c00916d5)))))) (q (q (q (q (q (w 0x140c4134c0b86c2 0x1d36299874c904f 0x2f4240cc1171031 0x219c37e4bd18682) (w 0xc5e07d831690cf 0x28d26b3c1311acd 0x32ec3454a358bfa 0x1674364469d8d3a)) (q (w 0xc3c22386311942 0x265c12c819c888f 0x310c4cb4035806a 0x299c2af42598d46) (w 0xf061e084490896 0x27aa2afc00d0d69 0x121c31749eb8472 0x2abc1c944878c36))) (q (q (w 0x15e404f83570b86 0x55c0988cb89887 0x32e42ca4dc182b2 0x370403880690cd2) (w 0x16564e1873680e3 0x1bdc5be85ff0fc6 0xcbc2a44dc18f8a 0x15d44354dc58aea)) (q (w 0x1fba435c6050a66 0x32c469387df1b72 0x79c19b811f134a 0x375e1e988f49b73) (w 0x18b26f3c53308c6 0x186416d89cb127e 0xb6c57c87cd1a2a 0x13f45ab4def8f06)))) (q (q (q (w 0x4245ec4b578c06 0x197c612846a97b3 0x28b44b04c25826a 0x106427d8526945b) (w 0x11e420d836a9be3 0x17941d48525179a 0x30342954bcd8bde 0x37d635082f89be7)) (q (w 0x37e629483c70a55 0x602653c1ad194d 0x23c1b14181847a 0x2a1c13f86fa86c7) (w 0xb4414e8a87850e 0xf3456b4dff9456 0x1d410d4e058726 0xd4e21683529c0f))) (q (q (w 0x2d92216c3690eb5 0x228c5484e0b8982 0x10dc25c8b3c9147 0x17a42b98ace9c1b) (w 0x1c18d4e0f8be6 0x14cc3ad8acf0752 0x384e142821a9c23 0x265a70ac1cb0cd1)) (q (w 0x2c9c2a38b5b03b6 0x19624cbc53304b2 0x223c42f8e178bf6 0x283c2fb885490bf) (w 0x357c1958396911f 0x17dc58c43978a66 0x283e43189cb1032 0x2c6621b84b910b9))))) (q (q (q (q (w 0x27c2538c14314e1 0xb5270cc141087a 0xc741814e1b8246 0x241218ec5dd15ba) (w 0x12c18e893718d2 0x3cc527894507ba 0xc543f2879f01c6 0xd2456e82d6863b)) (q (w 0x32e455843498a5e 0xc742ef82d28bbb 0x16841a485dd009a 0x1e7c52783dd0fca) (w 0x24ec18a8245128a 0x1e440ac404d862a 0x229c160431d82a6 0x1de426c84d3074e))) (q (q (w 0xd263428a148583 0x1e543c289591951 0x17cc4af809e87bb 0x21ec6be88bf0bee) (w 0xb7c2bc84af0bfa 0x2d944318bd90d7a 0x1c1c24e87850422 0x38243c146bd895e)) (q (w 0x1af6143859f0d7a 0x1ec3bcc92b0e4d 0x19543738b8b0f06 0xf7435e8789014e) (w 0x1e4c3c689590f0e 0xd7c56443dd8f0a 0x167c1ee86308d7b 0x14dc4a38bdc87bb)))) (q (q (q (w 0x251e2bc8b368f23 0x1943c387790dcd 0x2f741878947073a 0xf7420087910af2) (w 0x1e223bcc78d0f26 0x167c3bc80a7192e 0xa1c2ea879307ba 0xcfc55183dd8b3e)) (q (w 0x2c146f4830f072a 0x1c6c20887830802 0x1e4c05387890b3e 0x316402f86b48ef3) (w 0x29e23c8c16b138e 0x1de62cf83dd0ef2 0x7ce2db81f30aa9 0xf761438c5b07b9))) (q (q (w 0x229e2cf88ef114d 0x1c6a460c7791181 0x2be43c94a158822 0xf761ee87951182) (w 0x230625489590f09 0x1e3c1ee8a170f11 0x25663c583dd8efe 0xa741684a798afe)) (q (w 0x2ac64bc82c09547 0x7ee09a82d503f6 0x1e3c3f381351561 0x1f9a558c1350efe) (w 0x262c16847e7826a 0xf8c24383a69317 0x18b45d4898b0b46 0x1f9c16885db12f2))))))))) (q (q (q (q (q (q (q (q (w 0x2b2609a877f0f1e 0xb5465d87550401 0xccc23142018c32 0x142432a852c960b) (w 0x14261d483ad083e 0x2b260538ac90dcd 0x7144d08a551961 0x1ec10d8c8103de)) (q (w 0x2c06580849a94ab 0xeba59bcd9f0f19 0x2eba175c79505d6 0x195459b43af9592) (w 0x1d941438a55075e 0x2cde05386e70f06 0x2a8c03489290401 0x80630c812d02ae))) (q (q (w 0x8443c1878f0e4e 0x1e5459b80a70dce 0x1a2a053c3af0caa 0x326431547598eb2) (w 0x29c496878a8c57 0xebc32a87950c32 0x29c1b782ea814f 0x2b243c383af0caa)) (q (w 0x17fc5be8b00814f 0x56c26442eb8876 0x12341ae80a70f12 0xcbc048839c82b7) (w 0x103460d8886875f 0x2af452e8aa3080e 0x12740ad84bd0f0a 0x28ec311812305d6)))) (q (q (q (w 0xd6c548878d090a 0x1dfc3c7874306ba 0x183432c8e010f12 0x56e05385ff0b0a) (w 0x17cc25489030d85 0x27b423c87850852 0x183432c8e0102b6 0x29c3c485ff0b0a)) (q (w 0x11e42f989ae82b7 0x2c2c2008aa685d7 0x26943c284a914ba 0x16141ae8247019a) (w 0x1532264c0a70f12 0x226c1c982250792 0x19d4264477f864e 0xd7419385ff16fa))) (q (q (w 0x161462f815b0efe 0x341c1e483ae8993 0x19d649886c6875f 0x1e3e0538789083a) (w 0x1e3c1ce80970ce9 0x10f4264847d09a2 0x1dfc1ae83af048e 0x1e2462f815b064e)) (q (w 0x56e2c285ff014e 0x56c3c5812d1291 0xebe2ff8b7c82b7 0xebc373815b0e4d) (w 0xebe271851082b7 0x1e22264c60b15fd 0x56c3c180a7121e 0x29c460878882b7))))) (q (q (q (q (w 0x26da0adc15b09c7 0x243a33ac4350b32 0x29c3c4878309c6 0x1e2427185108e4f) (w 0x31c2271c4d1014e 0x22aa04ac35d012a 0xbae23d82eb065e 0xe743c7c40114b9)) (q (w 0x1e24455815f065e 0x317c1fb8785014e 0xcbc5fa415f8afe 0x10f445c830b1522) (w 0x57c4228a3b0be6 0x17fc3a182eb06ba 0x1e24466857f09c6 0x56c3b28959014e))) (q (q (w 0x1e2c16f8c5e82bf 0x57c0ad876507ba 0x57e0918abe82b7 0x15120adc15b0e4d) (w 0x2ac43c342eb9bae 0xf76053878902b6 0x166c22d85e916f9 0x15fc195839d091a)) (q (w 0xfde4ac83dd0dce 0xfdc3b2886510bd 0x1941ee86e7014e 0x1e1c254853087ef) (w 0x1236053878902b6 0xfde1fb84e38f0a 0x21ec231849d0a61 0x14bc29d830f1322)))) (q (q (q (w 0x22342c0878b0b3e 0x1e3464587950bf6 0xf7437387651aee 0x12343c2815b0f0e) (w 0xfdc3c180a70f12 0x1c9e25785168a63 0x1d0e52385df1471 0x48c0a5878d1202)) (q (w 0x1c1c43d81a702ca 0x14c403c86c70e4e 0x1e0c24687850822 0x29c3c4806507ee) (w 0xf74373815b0f0e 0x1e2448089228297 0x52c0ad8787014e 0x16c461a43f786de))) (q (q (w 0x29c3c483f71662 0x21943bc878b050e 0x138a1fbc3dd0dce 0x21943bc878b0656) (w 0x3562246c3dd0dce 0x23d44d7825d0792 0x1234271ccb1164e 0x14cc59886590b7e)) (q (w 0x56c05387891726 0x29e43bc878b05ba 0x12361ee86e710ca 0x1e0c2468adb0f19) (w 0x21940a5828707ee 0x184a1fbc3dd0dce 0x29e4053878902c2 0x56c3c383f70f06)))))) (q (q (q (q (q (w 0x58442f876482c3 0x5861fb80a70f06 0xdea133c5fd04cd 0x10443b28d771202) (w 0x52c1ee86e70ef2 0x56c3c3816106de 0xf763c580a70f12 0x29c3c4814b1245)) (q (w 0xfdc1ee89cb1202 0x5841b7815b0f0e 0x2cc42d8817c814f 0x10c4234414b8822) (w 0x14341bd415b89a6 0x120c2b2865282c3 0xfde0868d4e87bb 0x4bc578801f0601))) (q (q (w 0xa02241c4dd1042 0x15d41cb42818b4a 0x1236029820e872f 0x30b2298c3b310b5) (w 0x29c3c940e781ce 0x15961dc8a90814f 0x1f3a363c0610731 0x1ae4009404d809a)) (q (w 0x14fc53746b98e46 0x4dc09d8d6e8dcf 0xab415782d1004e 0xf9c34e4707852e) (w 0x28ba1f3c8170c6e 0x12fc582469d8a06 0x1de60a1837c8ecb 0x15723c1c7ad014d)))) (q (q (q (w 0x1374504455d853e 0x1ad23c2c72f0e1e 0x14c23c3cb1b0206 0x42435a47898a02) (w 0x46c429478b8236 0x140445888908f1b 0x1d2c35a47938c46 0x28ea3a5c00306b6)) (q (w 0x21fa3cac6030a02 0x29c435a47ad897e 0x214e57e8c191043 0x216e25484af0e1d) (w 0x151a42fc0f50fa9 0x15cc2998cb1105a 0x151a43dc1e9105b 0x13040888259006a))) (q (q (w 0x351c708487f8352 0x1d344dc8aaf130a 0x15cc29985fd130e 0x2c5a455cb930caa) (w 0x249c07f8a1b01c6 0x12a42158bed0892 0xafc6f38b2681ff 0x272c2b98d5f0656)) (q (w 0xd9c619837c9183 0x189e3138016919b 0x240620882870ba1 0x23ec19b83d3164d) (w 0x23ee2b985331ab6 0x240e311843f17a5 0x10b24acc5af1721 0x9740f483a9000e))))) (q (q (q (q (w 0x17f45938cb111ea 0x32216c5730a66 0x8e44dc4335866a 0x1f3c6a587109373) (w 0x2e441e78958945f 0x292e03d8a4a94f3 0x2d94553cbd90d69 0xe6419686b49563)) (q (w 0x16fc1b088269593 0x2bc620f852c904f 0x269c23d85f31865 0xb7a57ec36109f6) (w 0xaa416f4aff94de 0x2c163ce80a69603 0x5ac0a1810d048d 0x45c33f410d82da))) (q (q (w 0x48c42787348cff 0x6a40878768962f 0x25c625989708ed3 0x24fc3de8d4b0e19) (w 0x2e463ce8714966f 0xb025d7c41f1939 0x26443824bf58cd2 0x145456f837a9837)) (q (w 0x1f3228ac41100f6 0x29bc0534adf927a 0x31c626e8aa498b7 0x32063e189910e29) (w 0x167c5628a4b0e19 0x341e4c886de9953 0x32066408ca90dda 0x21b20cacc750329)))) (q (q (q (w 0x31445a74c758be6 0x1bd44128c5a9a8f 0x12a469c4d4f8ee6 0x35043f54d398fd6) (w 0x10141a382d69a83 0x403d8a4f06f2 0x10ac48284a30962 0x1da43288a8c85af)) (q (w 0x1c2406e82d70dfe 0x1b743fb871f0356 0x24144e68c310966 0x20042bc87cd141a) (w 0x203c2fe89cb0c26 0x35043be87eb0856 0x200416b8c828ca3 0x15e42b987cd141a))) (q (q (w 0x35043be87eb101e 0x1ec495873e8e13 0x194416d86ff0f9a 0x24163f58d410efa) (w 0x2eac0cd80d917a5 0x352c1d683d30e3e 0xafc47a89af0d46 0x32c42ce82b7057a)) (q (w 0x1bfc3848443164e 0x14cc482865105b6 0x14c5da49cd8ac2 0x14cc4d08ab304ea) (w 0x5dc0a3866a84eb 0xd5c35a8a53087e 0x337c06e827506be 0xc3c19386830e3e))))))) (q (q (q (q (q (q (w 0x14cc2b08d25139a 0x1bfc38487eb1a82 0x5de482865105b6 0x2ffc63e87e71849) (w 0x153c2cf842b101e 0x5dc400836f0fd6 0x194416d86ff120a 0x5dc68980a682ef)) (q (w 0x1a0e45a80a68ca3 0x22ac11c8a790859 0x380a216c5730a66 0x22ac65885470472) (w 0xab440081c50a66 0x15e414b877d039a 0x10b46db4709814e 0x194469c87f70e12))) (q (q (w 0x35043be8177014e 0x26e42d741778886 0x32c42a383cf1c22 0x110c2fe82ad038a) (w 0x15cc2998211052e 0x10b63ce88010ac2 0x344a328c0f50489 0x10b6216877d1aee)) (q (w 0x1ec40e486fb0cc5 0x91407980e30a82 0x44008a0d0b3e 0x29543e68287101e) (w 0x29c174877d050e 0x2aa22a0c7cd085a 0x27e436e4709825a 0x6a45468c11182e)))) (q (q (q (w 0x1c7a455c2db021e 0x20042cf88ab19de 0x150437f82db1396 0x5dc174877d050e) (w 0x150621680a70f9a 0xb6c4e58adf1001 0x15043fb842d014e 0x1f340a587f69157)) (q (w 0x119445586ff14de 0x1fdc21680a702ee 0x196445048ab8a82 0x15ec2fe842d014e) (w 0x10b62a088ab0efa 0x1506216894b1715 0x30846478d851a25 0xba405385410fee))) (q (q (w 0x15060bb842d06b6 0x1ac46a580d50e3d 0xe6c2cf83d100a2 0x146c529894715aa) (w 0x308457e85190a3a 0x21b45c588010af2 0x150406585f308f2 0x5dc216835b0bfa)) (q (w 0x1df40a68afe81ab 0x1bfc16d8b049143 0x218c06a87f71142 0x119440085410efa) (w 0x2ed206ac177085a 0x12644358197040a 0xd6c06a85611362 0x17f40bb842d0af2))))) (q (q (q (q (w 0x8bc5ba856a81ab 0x22544d586b5040e 0xcb41f68a530916 0x15e45bc884b0736) (w 0x1f7453982bb0bfa 0x294a0bbc35b01aa 0xfe422e8b8d0916 0x88c358856b1356)) (q (w 0xd6c0bb80870122 0x15e43098a73086a 0x5de06a87dd0bfa 0x1fac216c0ad0dfd) (w 0xba4053888d02ee 0xb7a0bbc5fd0af2 0x10e469e845d020a 0x228644c88008a83))) (q (q (w 0x3543ee82bb1abe 0x184c0bb8541093a 0x3543ee85fd0af2 0xa8c08582c88a83) (w 0x22c04086b09157 0x118c08f82de920b 0x1c9c3fb494b989a 0x314438f851f0802)) (q (w 0xd7c1ab86b51296 0x2ee24dcc39d0732 0x1ad41af839b0802 0x15e430989b9065a) (w 0x357c4008b8b0bfa 0x1df406a87dd0576 0x323a4dcc54102ee 0xc2a28fc51f1af2)))) (q (q (q (w 0x116c4a585f313aa 0x27362fe85790c26 0x117c029802f0d61 0x310c1f785f30ad6) (w 0x1fdc4e683c7084e 0x1d8c1c3838d0a3e 0x3543ee85791716 0x5dc2a089b9120a)) (q (w 0xe3609a8940870f 0xd7c358808f0dfe 0x15e44a383930fd6 0x241436e81770efa) (w 0xe1e1c385411372 0x1b740bb89410ef9 0x2a243f58135120a 0x1ac404286ff00a2))) (q (q (w 0x3543ee8387065a 0x24ba0bbc9b90a82 0x1f3406a82a91a62 0x24021c3c0dd02ee) (w 0x15842a385b10b3a 0x1e7440085330ae6 0x35415d8387014e 0xe1e3fb81770f9a)) (q (w 0xe1c3be82e90d05 0x196448c438781ba 0x365228fc77d0af6 0x240637f854180f6) (w 0x7bc19f89a11001 0xa5c169846d039a 0x117421480a7132a 0xe1c44a87eb0a3e)))))) (q (q (q (q (q (w 0x11720e6c0d50fba 0x2404482c2db177e 0x22543f5851f039a 0x35415d87dd070e) (w 0x1faa0e6c1770f9a 0xaec44a89051202 0xba43be81770f9a 0x1f321c3c0d50fba)) (q (w 0x147e3be81771906 0x1fac1be812302a1 0x24bc358807b0a3e 0xe1c06e84570076) (w 0xaa41748d3d0efa 0x3543ee81770f9a 0xb7c43f8c6a870f 0x115e2b989cb1726))) (q (q (w 0x29c28fc2971a15 0x2234216487f870e 0x22543f585fd0af6 0x1f7443f8387014e) (w 0x115c6db442d81aa 0x11742f9842d0efa 0x142c1c380a710fe 0x73606a87dd039a)) (q (w 0x22621c3c9a71541 0x29d4400442d893a 0x115e0e6849d061e 0x15cc2a3859d1bd9) (w 0x35415d84570a66 0xc3c53a41cd839a 0x21fe05680a688af 0x37b43ee8bf108c5)))) (q (q (q (w 0x29c59d859f0dfe 0x1f343ee82111b6e 0x32f43be49059002 0x32c40bb85fd120a) (w 0x241606a82bb039a 0x454608837d0d61 0x1fda1bec435020a 0x250626885190a22)) (q (w 0x32c40bb87630cea 0x2ce424e89050576 0x1d8e06a87dd039a 0x250624e89411705) (w 0x1c7c4a081231699 0x1d8c08f80a70236 0x2ce44d2837d0dfe 0x3543ee8905039a))) (q (q (w 0xdf66f6845a8237 0x32c440087dd0b3e 0x1d8e06a82bb039a 0x1df45ac8db7014d) (w 0x32c46bb867b18d6 0x241428582bb039a 0x1d8c2fb80d50fba 0xba46bd80a68ec7)) (q (w 0x5dc3e681910efa 0x1bfc08d87eb026a 0x2b44fd49058ec6 0x1bfc482871f0982) (w 0x3540e687dd0ec6 0x21fa3b1c11b0fd6 0x46c3f5890585d2 0x2504480877c9283))))) (q (q (q (q (w 0x5dc3e6811b0fd6 0x1e743be411b829a 0x35dc13382db014e 0xaec65888010ec6) (w 0x46c37f80d5039a 0x46e6a389b681ab 0x1a320bbcb870c5d 0x73600082c103f6)) (q (w 0x11ba0fdc80d0dc1 0x1f62133c13f068e 0xa0c3188a690b46 0x1bb42088d568507) (w 0x143e250850e868f 0x18c42ec850d08d1 0xcfc37a859f125a 0x25c1ce839b0656))) (q (q (w 0x104420a86ed0d7e 0xe6a3b1c6ef0802 0x24062b587d99aea 0x21c10389418732) (w 0x355a4cacab106be 0x1b823b1c57b0ec6 0x48c3ca49b98e0e 0xabc06e82d1151e)) (q (w 0x60c21a850b052e 0x1bc450386591372 0x15ec16e850b0dde 0xb743b182d9014e) (w 0x6ec2d185a68ec7 0x178c530862d102e 0xa5c000854f0852 0x29fc22e41bb8c32)))) (q (q (q (w 0x29c45a80dd0376 0x2e3425c8b968377 0x1bc421a89a7112a 0x35445a80dd0376) (w 0x1d8c379860d0caa 0xb6437c86ef014e 0xe942bd85fd05ba 0x1f7c3f8860f0377)) (q (w 0x19544648b6e8b4f 0x164c30747638af6 0xa5c0dd876301aa 0x298406a4593814e) (w 0x1bc446486550ec7 0x164e2d385930af6 0x26e636f8d0f0e29 0xb7454689cb162d))) (q (q (w 0x3546a1842b01ba 0x6ec05380f91372 0x1bc468787e081f3 0x29c07c88b49373) (w 0x348c05340f99372 0x3e432a857b1192 0x3e62d385931372 0x231437c860f0de1)) (q (w 0x6ec2bd85fd01f2 0x3e66bb86f103f6 0x16c423c84d10c75 0x169e25481ba8b27) (w 0x1a9a307c8d9014d 0x265c207851d168e 0x21ac2b4826f0b86 0x17f429983730e9a)))))))) (q (q (q (q (q (q (w 0x15ec48c80a7052e 0x9bc49686f484df 0x110c45a80dd0c1e 0x3e424e83a10376) (w 0x263c36f8619014e 0xa5c0dd85a70de6 0x35207cc2e9014e 0x169c37980f91742)) (q (w 0x2c9c44f40f98af6 0x16742ec8449061e 0x6ec07c86310c5e 0x167c59286f481f3) (w 0x164c2b541bb8b3a 0x378a137c5fd06b6 0x35dc07c440f8012 0x15ee2f9826e81f3))) (q (q (w 0x29f22c9c1430d69 0x170e2cf85a7861e 0x167c31685db16dd 0x1bd42e18b390de2) (w 0x170e37a859f1bda 0x8e40f788e51059 0x18dc2d889870ad2 0x18642b985330bfa)) (q (w 0x170c2b98ba101aa 0x170e07c86e5050e 0x1754307c1c50375 0x6ac35f814916aa) (w 0x3e437286ed050e 0x364430783e88293 0x15cc29985fd11ba 0xfa607c86e5050e)))) (q (q (q (w 0xf1410e806504d9 0x79c0f18b5b0672 0x16740dd8b27038a 0x3e437282870ae6) (w 0x16c42b041bb87d2 0x6ec3168c470c32 0x15cc0a485c301f2 0x6ee16f89ca8293)) (q (w 0x18c20a4c0f90292 0x1b7c25989691652 0x5262e186ef0292 0x1bc443389c30dc1) (w 0x3e40a4836f0932 0x1bb20a4c5370de6 0x35432a8b8b19b2 0x52437a859f14c2))) (q (q (w 0x52637985c30dde 0x4168855d05a9 0x8e42e5898687d3 0x1aec15187868b87) (w 0x43c67787128c1f 0x283c30787d1162a 0x1f0447186d3182e 0x1fb43ce80a710c6)) (q (w 0x14e2307c7711396 0x1e6425987d1022e 0x69c389889914fa 0x1f0430788e30da6) (w 0x1e742cf80a710c6 0x183e3b889cb0fda 0x29c3b8879d0fd9 0x151a3c3c60f05b6))))) (q (q (q (q (w 0x16c415681c5133e 0x1e1c29985730ac2 0x183c16d80a7052e 0x5243198771050e) (w 0x2fa4053456181f2 0x29845c987ec8c1f 0x15862b080d50cb2 0x2a322c9c59304ed)) (q (w 0x1c540878769115e 0x1f4a3b4c9b514c2 0x2fa433f876914c2 0x3e41d085fd118a) (w 0x19fe0a485611396 0x23442dc81f51761 0x3243b4c8170c6e 0x29843fd8773107e))) (q (q (w 0x19fc0538297116a 0x3e430c80011396 0x3242c687688cff 0x1864000883f0c5a) (w 0xd23b4c8b5052e 0x2e4c2a38c6b0352 0x12743b985330ae6 0x18b43178a610b3a)) (q (w 0x3743b482db0c32 0x19fc16d80a7116a 0xd607c81490ac2 0x14b45fc84f9175d) (w 0x2c7233fc1ad0a52 0x127433f86c511c6 0x2e4c3b9859f0c62 0x32437d467f8caa)))) (q (q (q (w 0x430e88d105a2 0x111407e4769852e 0xb94338824f030a 0x19a437d865d060a) (w 0x234416881f50192 0xab40e587690002 0x18bc14b8d35055e 0xab415781cb0ed2)) (q (w 0x19fc3ce87fb1a6a 0x2e4c5f480a7052e 0x153c01a80d50caa 0x5242b080f90bfa) (w 0x4143bc8306806b 0x10d444a8b39169e 0x15e446284e281fb 0xa9a0a4c5330bfa))) (q (q (w 0x32540b64185847a 0x1c01b80b30846 0x46c50089eb0522 0x2a2c50783cd16a6) (w 0x3e407e8435022e 0x272c1d080350a16 0x50413b40379b06 0x16b4694411b8b26)) (q (w 0x1cba136c26d018e 0x1172148c72d127a 0x10d424e84af1b32 0xd1c37842a78de2) (w 0x1bc40fd8034868f 0xf3621b8ce083f7 0x1e62211c6f9142d 0x138e2cf8a7d0a72)))))) (q (q (q (q (q (w 0x96a29cc2571a51 0x14cc2fe88c50d46 0x6144af425b8ae6 0x2fac306865910f6) (w 0x3e42fe8cb10672 0x2cc42b985330a16 0x29a0c2c00f006a 0x15860e281e311fa)) (q (w 0x6142b088c503d1 0x6162b980f90bfa 0x15862e086a90c81 0x27ba2c9c8b31961) (w 0x69c4fe467193aa 0x27541af89a115a2 0x19fe2b985330bfa 0x151c354c1c50559))) (q (q (w 0x1274318859d0ef3 0x14e433f86b51ada 0x524193832f12b2 0x3544321863d052e) (w 0x231432c8719014e 0x17f45c5886304b6 0x14cc0fd850b01f2 0x52601a8b310ae6)) (q (w 0x17442ce89c10a8d 0x1c0212dcd7112ba 0x1e1421589ff101a 0xf5412d826d034e) (w 0x2cc42d880f9014e 0xea46d483d7075a 0x14cc2b980350a16 0x1c4ea8185118a)))) (q (q (q (w 0x3e42fe814917de 0x2cc42b9853303f6 0x31c43e14149806a 0x20fc05382db10c6) (w 0xd40a48735027a 0x17f4462414983f6 0x5243f0857303f6 0x151c3b48dd0830b)) (q (w 0xabc0e281cb038e 0x6140538297055a 0x1f943f085330ae6 0x52607c81490ede) (w 0xb6c43189830ba9 0xa1c3ce859f014e 0x3e43b7814903f6 0x1e943924185806a))) (q (q (w 0x1daa12dc2970f3a 0x31c4136c7c7142e 0x61416d88630002 0x3e401a81fb0292) (w 0x1ce450b872483f7 0x96c053800103f6 0x52407c8035030a 0x616254872e8293)) (q (w 0x43c60b8b15048d 0x1dca0fdc2db1832 0x30d4396425b8b3e 0x1cd459884990b62) (w 0xa1c0a480350f3a 0x277a1eac0f90e4a 0x1cd41488037806e 0x2f1443189cb0cb2))))) (q (q (q (w 0x142c1ea80a705b6 0xa463708149006a 0x11fc2b581231009 0x18bc3b481d487ab) (w 0x9c0008abd0c62 0x297c14b82af055a 0x75425782fa83ab 0xab401380c90276)) (q (w 0x32641f8297055e 0x75601a8291014e 0x3f417dc9cb0fa5 0xa9c37743d785b6) (w 0x28543de42a78952 0x218c3b6859f0a73 0xa9c16d80fd07ae 0x3e41d0849d0952))) (w 0x3f601a814908ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1040449724912705683),(2,207993875794555023565875363844),(5,163),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1677901829),(26,136904700592152),(27,42374193257628788486608182726502850584),(30,120960574595205),(33,32039928803546090067664916),(34,3911146640623465078801),(35,98531217821736868141146180),(36,69826102337565),(38,64685353223780759960363033),(56,1842018981738201113),(59,40133852299281),(74,532374972757682964120619630737),(79,9187550532977523703905),(83,1474612),(84,4219246329085584953432720050028676),(86,5838905369),(100,53329870970904),(101,9187519004480523280552),(103,41542878107970445532528149560772698246),(106,139654688727166),(107,9224480046622016987283),(108,117661972979867),(109,968373436022988947),(115,17613995112392062015314716584002502660),(124,136904701190168),(126,1121523312955727896),(127,30226724550575930678255641),(131,99516339626118),(134,64986551926767705566363784),(140,900803498021822502),(141,8523395679379461972100),(163,14362542231),(164,136904701558808),(165,9187519006121870827561),(170,382819713698390024),(173,53332421566534),(175,10134282281),(176,3579096243396443422728),(177,68008866570379870677942408),(183,18445188565120529758305334745335291919),(184,614087781132797087528974090376),(187,15053092663231293014082),(190,7382630441),(192,119858378530962),(194,116554742865950),(195,53328260268044),(196,6912647209),(199,761166616981053492),(200,40134926082070),(202,547226323740569426758552666252),(203,75264155698207547941265545),(210,51679127085070),(218,10773389486384832880644),(219,144296340689158281091032394228289358675972),(220,9224480049372071608498),(221,9187519006127441641624),(222,9408960997608574828742),(223,8523413693780588830886),(224,463910897015136281),(230,3911146640622928363545),(234,136904701280280),(235,7674552683927042113669),(244,810742502202318980),(245,1026915284316102788),(246,345766600184131144211914600390511276654724),(249,56631425884201),(252,1148624504629470212149619983843289499711979528),(253,75263565186201865254281361),(256,4685950416417586405401),(261,105014636109975),(262,569512266319569475458969960583),(263,126455515504774),(266,116553869893655),(268,88255274414892394825711620),(271,631419546256495266526410383522),(272,101716705206406),(283,900776556631875651),(285,1013428127954018461),(287,68916889244808478203641988),(288,8188026965),(290,55531042054164),(291,118207298977924),(292,1062975421309026341),(293,102266259734690),(294,684593876161511445),(295,6577340475),(300,8744747581823134179476),(301,125355600748584),(303,70126147164347284642439316),(306,5369094183),(307,51682885574663),(308,126455716831366),(309,4706088549381926692653258597531780),(310,7379454289753066242114),(311,616564265785021176827805483135),(314,5152348605708966458741217505624232),(315,8523395679379461947524),(318,224857241894961),(319,55528357437448),(320,5369077801),(321,3911124124275401310257),(328,136904700051480),(329,1121495822816559236),(349,139649050722388),(352,1837526928593707074),(353,1117016417478754461),(354,8449455563656137965702),(363,2150185508172285563664812378103829),(372,136904701288617),(373,1044961022799749316),(374,1121514518205604009),(381,9187518996781860683860),(382,8117346605888185802900),(384,262474421489161483201370275844),(385,32039670540121858879045636),(386,224307217989731),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(395,382851053202612229),(397,70126147164364328817721476),(398,15089828501748629839892),(399,17614238568163926933941131653383815172),(400,11953940561512800755716),(401,97926681115946059326627910),(410,1031444175261311109),(412,954875284611965060),(413,1026932878649892996),(414,1026937276964839556),(417,17614360275002762773138871416682561580),(419,963880281621405720),(420,2150158272584468679683760567369732),(422,8301863579623307223176),(423,274848683283127074027672223748),(424,807167736432570915858730524694),(425,144296672975921865483430235574718884421638),(433,7416311779893550694533),(436,963883583378350214),(437,1035941177416278150),(438,1035945575865442438),(441,1040457422433755271),(442,1108007568822427783),(446,117112082825324),(451,4685801187111571103467229456957588),(453,810733705035423879),(454,47831507476497),(459,69823915650907828651458728),(464,1335320),(465,2080579592),(466,136904701313193),(467,15053020595190753755202),(469,9408960997608910299296),(471,69825498677279),(472,932334193106534532),(474,572010484829044761),(475,572013784102264905),(476,119860593524899),(480,2474701587461975524706185548251208),(485,8449626711986783191181),(486,120410818715796),(490,74357719601440901564088518),(492,4787215711312213236697871265726632),(494,42374213577181429352227435052864430230),(495,1148554259522642124),(499,314473646127099945392965894188),(500,477405752508727300),(504,7637744768020833730696),(507,5903665252851260727429),(509,53332622934089),(510,16040190086),(513,53331616145439),(516,6510190665),(519,10201784453),(529,5608265115300811579416),(534,1810533),(535,50033617788953),(544,9150274191577006022788),(547,8560320621249774919701),(550,1117016417478811854),(552,74357129229031411410845828),(555,13221273692),(560,1022438075987951764),(563,436896997510029337),(570,122602056810576),(573,122060220711062),(576,1013428127551529110),(577,262474421747429417079835713561),(579,778331),(580,2150173130585244568318257590927387),(582,126455515504777),(585,74357276821027540949966995),(586,1108003719927357575),(587,1071983720276877513),(588,9187519006129790722216),(595,123314344747336099095494722),(603,2150173130585465956269840052797468),(611,53332622934033),(612,42374213584613603465623160883712041094),(614,633893310382804293647429370012),(615,7859218307238809895077),(618,8523620443),(623,8523726942),(625,14295400549),(631,69826371051551),(634,2555846082063747991168796903096350),(642,5172635970095348083144870864806088),(644,616562149869711466244825415825),(647,53332622925904),(650,74356870952060642312658969),(655,1220661),(664,9445881518899636977883),(666,990910129816969369),(668,7822320266558462132265),(671,1026875697132175447),(672,47833655091225),(680,463914746849337383),(681,98531513046213137300832328),(685,15906472125),(686,32038969419713175794016260),(687,981897982155833478),(688,5213210689800355978559765790163106),(689,47834460495901),(690,8043748803320638677191),(693,1071984270166769830),(695,1031423831812808851),(701,616564265785075222772112998527),(709,32946955232168386186657838),(712,58830650777673),(713,75264192600718290529656996),(714,126452360855639),(715,3959857188),(716,75263823593770421912248452),(717,574473397349116151990498689177),(720,55531444805705),(723,13221331045),(727,15906472108),(734,311994441502579288907440308268),(737,628947897455209185316793852072),(739,9372022475663905243337),(740,66498484090639526938181777),(741,139654017433774),(742,571997517233660919837176782980),(745,6375989296),(750,2069018730951779147328130038013958),(771,67103426737414140121596054),(772,8302034753246343700625),(775,1153058410314539060),(784,8523595835),(787,74357276762474696936931475),(788,139654822838458),(789,2474721398733659951458205332521004),(794,69826371133471),(800,9482775003198496850098),(807,1153061708313116862),(808,454910296507981849),(814,1751936540138848260),(815,47834259308569),(816,1031448572636569773),(817,328789163828887577),(818,77078245489497428155171038),(819,1823994134176776196),(820,1842008532686258180),(821,7748447747163028619411),(822,3350793),(823,70126147164358281033916580),(824,74357498236005668173193351),(825,990909030104211613),(826,616563056527160170521059147908),(827,3350811),(829,1013427027301343385),(832,9187509990133973196998),(833,1474580),(834,14352044320389790793794),(835,1783483730447679532),(836,14499618272979467206722),(837,1819512527466643500),(838,1842030525603495980),(839,14832058476),(841,3252549),(844,3252551),(846,1148554259388358860),(847,756685010740740136),(848,1564845),(849,1941645),(850,463922444504735769),(851,549710364806472495737670254724),(852,11073396786),(854,1237045),(855,954843394345042004),(856,1143994578694602878),(857,963850593599782998),(858,9798992004),(859,9445881507353221210272),(860,9076811512392852275335),(861,1008886589873487968),(862,8560329696077853892743),(865,9187509997280530301097),(867,8560194581489681236103),(868,1062977070777794597),(869,8560329696078257004680),(876,15906414781),(881,1148541614467752086),(883,68915449889801841041285145),(884,609136020754357694537387278470),(885,4021795574920931483652),(893,262463237744544753136515039236),(897,9187509997278986576008),(899,378331507837861912),(900,40134254993425),(901,16643710999),(908,1157562005848293529),(909,7248412713),(912,990910129817165977),(913,1108009218089869447),(915,6510215197),(917,9408884439712907444390),(925,1144000075715674197),(929,56629546786838),(930,6510256196),(931,123314344747335549339582495),(932,1031441425810882708),(933,69823399119555766512722052),(934,9187519006130461589670),(938,1040487),(939,32039227741685301851136022),(940,2150145887743171632728846970822662),(941,76775866388575340004491462),(942,262463237560086321246666539012),(944,1144040757645352982),(945,139654688727141),(946,1013427027905249413),(956,8707908163813706735666),(959,70126147069782688926212265),(960,136354073264332),(961,9408969982263881269300),(964,9445881518899636953303),(965,117108525670534),(966,959382182841000069),(967,14026547285),(968,60755865068526755334267016),(969,5172559208745083154613084496306308),(970,140202431144086),(972,827428),(974,6778429481),(976,5704687645),(978,5838880799),(979,1031445275377049801),(980,1148541615004549255),(982,1013427027905683604),(983,959382182504964176),(984,884795),(985,828761848245551251),(987,136349240836228),(989,7859213796492960931987),(996,1040492),(1004,591805464519635168421253021831),(1011,5838675975),(1017,136349643104276),(1022,1031445275242373253),(1026,1368086),(1030,6510272543),(1032,1787976885251268612),(1034,463922444504809545),(1035,1040478),(1036,68916630976875148285780100),(1037,14647043593583743614985),(1038,463918596079820825),(1039,9371959420870940672028),(1040,64987179224154252015452292),(1041,46732801359897),(1042,5704687641),(1043,1153061707843297487),(1044,46732801155094),(1045,8523620383),(1046,9187519006129656266916),(1047,5838675988),(1048,8523825255),(1049,1153061708313116883),(1050,66498963579883003948712076),(1051,6778748950),(1052,8523595798),(1053,14647097636781151133702),(1054,29138735923205),(1055,434198),(1056,5838905375),(1057,50583374045204),(1058,1148539965200285846),(1059,8188076061),(1060,1040476),(1061,9187518998432538239112),(1062,8486258926478252646440),(1063,572004986935042070),(1064,69824827531295),(1065,7933005276387426435225),(1066,959382182841196677),(1067,29140413816857),(1068,67625804152854),(1069,116558702321757),(1070,990909030104211609),(1071,8486457093106046279701),(1072,1153058407294771353),(1073,136904701452472),(1074,101715093651496),(1075,8301719449588602568728),(1076,8707894651363880632489),(1077,1040457422434017446),(1078,1040449725517078678),(1079,8560329651540653170713),(1080,1013427028241260745),(1081,999917328266346631),(1082,1153058407294869673),(1083,9408852905719019782279),(1084,833251703238492188),(1086,1112492474403037332),(1087,12080308249),(1088,136905774579798),(1089,6198795141428650868776),(1090,574473397090807682966138028164),(1091,262470492037476332793191841836),(1092,140754200223928),(1093,1153031468118360136),(1094,1121531562716111001),(1095,7859218300092588302469),(1096,7933005284632488460420),(1097,136904768676024),(1098,120960709206164),(1099,70125040170545079710187655),(1100,827484),(1101,1044947826982305928),(1102,959379434061930643),(1104,139653278580828),(1105,4564091872093458728512109260570781),(1106,8449622213886123122823),(1107,15053020601239342817346),(1108,17614319690372888063741565640026431525),(1109,959370086870974611),(1110,60480052420678),(1112,9224371956933029240979),(1114,434196),(1115,3557007385),(1116,7785431311701242953865),(1117,9076816019291618295955),(1118,753686),(1119,959379434061930644),(1120,9187519006129656504501),(1121,6174449684),(1122,1121531562716209305),(1123,1044949476249731081),(1125,141304090321071),(1126,609136625549358437523694878855),(1127,9187433413538822389784),(1128,434214),(1129,70126147164364328548991125),(1130,7859069664260307075112),(1131,8560320698775009566884),(1133,10201260055),(1134,900803498021822473),(1135,900767759061950487),(1136,684600476050317336),(1137,6778593297),(1139,1031445275242299525),(1140,9187586561771119640728),(1141,611612505554079163135789801636),(1142,69825297031188),(1143,7248552027),(1144,53331213451272),(1145,2150190453584585897409895756611588),(1146,1044961022799610052),(1147,8744801638214412869768),(1148,53332622835789),(1149,1121523316177936517),(1150,434212),(1151,262473514794756239832910438404),(1152,4706091022239211035978726210863239),(1153,77078208519438739946487955),(1154,1121523312150372377),(1155,463926291520200745),(1156,139653010940109),(1157,14647012049144898576388),(1158,55531511914573),(1159,6510313545),(1160,6510256201),(1161,123160135065756),(1162,9999933465),(1163,75323056660550),(1164,140754200363239),(1165,69827176489054),(1166,125358687756374),(1167,1148555905367113890),(1168,71335183677961896652873934),(1169,53331213467656),(1170,7382802473),(1171,47831507476487),(1172,999469),(1173,47830836387848),(1174,999525),(1175,9371617095063800545304),(1176,6510329873),(1177,810733705034899477),(1178,6174711828),(1179,1787965337157812228),(1180,631423777459952433327421112520),(1181,6778798148),(1182,55531847458889),(1183,125357748232264),(1184,574474001738184940913291231367),(1185,884758),(1186,328801260268757017),(1187,9187518998432739565764),(1188,827414),(1189,66498779297111294535336069),(1190,1026930671908069381),(1191,7248191508),(1192,50583239565337),(1193,900812290961145896),(1194,46732801204249),(1195,53331213467716),(1197,7248511027),(1199,5172623587672345500868573914349703),(1200,14610298737421724516418),(1201,851279847053607069),(1202,46734747344916),(1203,753747),(1205,53332622876752),(1206,8117414155484079988869),(1207,2550390809),(1208,454910296507785241),(1209,1044961022799651012),(1210,40134926188569),(1211,47834460635161),(1212,1842008533156151302),(1213,117653515845657),(1214,14361501719),(1215,6778650672),(1216,815249949046530182),(1218,95668787273862),(1219,74357719601440902301991080),(1220,574473397570477072627467960454),(1221,5839044630),(1222,9371909852130196578344),(1224,6510157853),(1225,1108007568553975958),(1226,574474001812048486650481025181),(1228,6778789973),(1229,9187383865151929393300),(1230,79171347423262),(1233,631419243840446821342454792354),(1234,118211795779732),(1235,1040455223410835663),(1236,1108009218089869510),(1237,1108003719121903763),(1238,900799093062967305),(1239,8560320698774204235972),(1240,1121531562515046584),(1241,8187977757),(1242,8523522077),(1243,8412674679794329354372),(1245,959382182840967301),(1246,5838782495),(1247,828754151395762311),(1249,8523538463),(1250,9445746396066401747101),(1251,7416419867934143488133),(1252,9076870067985173766183),(1253,136904701681848),(1255,1035945576267300947),(1256,463918595878494230),(1257,33551491928950896100589612),(1258,9076843046387410083975),(1259,959382182505652377),(1260,1022420481855627428),(1261,887253111956381721),(1262,1022418282630906004),(1263,968391031027835033),(1264,1013430327111630998),(1265,14026637360),(1266,1148541614467629206),(1267,7895967656007152246870),(1268,56630687973383),(1269,12685009052),(1270,1121518367436087494),(1272,1148541614467727510),(1273,14362534021),(1274,69826236964912),(1275,77681785940469776760602760),(1281,1040494),(1282,1002763471860651042048936787999),(1283,140754200363223),(1284,6510329885),(1285,9187478468785342161058),(1288,68009936495049693761577108),(1289,16643203095),(1291,477437092348575785),(1292,6913040420),(1293,6510256205),(1294,50583374045252),(1295,69825901404201),(1296,53332421550111),(1297,9187509990133704761492),(1298,876592),(1299,56627600547865),(1300,16643711029),(1301,204819),(1302,2150158272886700134584117446828057),(1303,963886878959698006),(1304,2080579604),(1305,60479649685545),(1306,5152348603593309367415021619454150),(1307,136347965464671),(1308,56631426072617),(1309,1108007568822427798),(1310,7674777890300112208007),(1311,8597142120531425009812),(1312,1810554),(1313,1148536116574019785),(1314,990909030104211589),(1315,56628204609558),(1316,69825901404230),(1317,454916893577650201),(1318,14966071369),(1319,3726625152843020312601),(1320,50581092057133),(1322,75264155698137170002124825),(1323,7181443145),(1324,3355697177),(1325,1031441426146336915),(1326,6510256208),(1327,107),(1328,1040485),(1329,55531847458852),(1330,53328394559513),(1331,876636),(1332,753723),(1333,16644866140),(1334,990910129817165981),(1335,8412530502476195242009),(1336,7933005276386017091719),(1337,1040453574143418569),(1338,6778748996),(1339,46731324792857),(1341,9187383865151929393302),(1342,7248584772),(1343,1810559),(1344,22542538678277),(1345,1026940575633997924),(1346,77078245489489180878422206),(1347,2150185501824428742376896826851336),(1351,8265123246852728389780),(1352,8043748802220925706402),(1353,6510329941),(1354,981902380337037398),(1355,22542404493329),(1356,1026937826452086931),(1357,141304291631265),(1358,9076798001593969737874),(1359,8412697195593711812805),(1360,68916815457832183499653268),(1361,483350),(1362,6510329929),(1363,990909026547056772),(1365,8523620381),(1366,77380661420849021262217422),(1367,139654017458350),(1368,990909029500035206),(1369,75264155684696749931561094),(1370,636378257774015593834987724966),(1371,968391031363379333),(1372,7859209291242790887558),(1373,1044947826981871749),(1374,753709),(1375,6912548886),(1376,53331616145476),(1377,46734747344921),(1378,7248551965),(1379,6778789917),(1380,70125556755956278953574534),(1381,8560257638483815964807),(1382,70126110207819738898301060),(1383,74357498236005667501834374),(1384,70125962606845551457730696),(1385,15436906723),(1386,1044949476249747589),(1387,70126110207823587592184006),(1388,117111143178387),(1389,56628070391816),(1390,55531914502217),(1392,16643309593),(1393,6912548900),(1394,136345951641625),(1395,6912622639),(1396,53331683303455),(1397,140202431144134),(1398,9408961004756541432034),(1399,1076488417469587590),(1400,9445746396615486472337),(1401,9445746393866841956512),(1402,69826236964944),(1403,8523669598),(1404,140204444491960),(1405,7382802480),(1406,74357498236005118887190696),(1408,101716101103669),(1409,6789122479188067098757),(1411,2150158270771006149771421596925961),(1412,53332488675359),(1413,6510313489),(1414,609136020496080754009288392838),(1415,9187514494832574906515),(1416,7932928701997742358663),(1417,1049447026616762533),(1418,828750302635262087),(1420,1013430326977274009),(1421,68915560935102388437680260),(1423,8523653212),(1424,6198813158030546354216),(1425,53332153073695),(1427,1121526065091354820),(1429,1108003720128938134),(1430,3800466176181677580310),(1431,7859128219301800099880),(1432,1121527164602982497),(1433,1153058409308528824),(1434,6913040452),(1435,1026937276696068168),(1436,120960709206212),(1438,1031445275242807497),(1439,59380540940324),(1440,6510305367),(1441,753741),(1442,794701),(1443,1237042),(1444,1013422626637553797),(1445,7268863942938726662278),(1447,120960574963845),(1448,6789217068524136882277),(1449,1148544913002610895),(1450,40134926172177),(1451,1148541614467727495),(1453,116561655931021),(1454,70126110207819738898407560),(1455,2069045966237253913933491984211972),(1456,8449626711438101291172),(1457,7859249834636969386117),(1458,990909029500035205),(1459,9408884439714182586569),(1460,53332018872340),(1461,8301958159064376705157),(1462,8302025743298712903840),(1464,7379368705414207340568),(1465,815235655193903188),(1466,139654017433777),(1467,1031441426750709908),(1468,8560329699926145007752),(1469,9408884439714182652111),(1470,1121531560635736217),(1471,9445746393866841620625),(1472,1108003719927685270),(1473,1121518367436087446),(1474,589329584920792348176835461254),(1476,3557023769),(1477,140754200355017),(1478,117112082899092),(1479,9408960992110882447510),(1480,1026906480504545308),(1481,140754200355045),(1482,15089819494550180372486),(1484,959366236768223379),(1485,1826943),(1486,1031448024021835924),(1487,136345281011782),(1488,140204444549345),(1489,1013429776953188487),(1490,999917328669024391),(1491,1121518367436087431),(1492,6308945945),(1493,1144052310102196423),(1494,102266997989525),(1497,75264192600716641195188359),(1499,1022440824767094985),(1500,6778650665),(1501,12685050031),(1502,463918596079820822),(1503,950360688592978068),(1504,77380661420850670529659086),(1505,1031442526463664276),(1506,1153058408234393753),(1507,1112516666678935748),(1508,120410818699412),(1509,8560329692229227577479),(1510,633901168695811224612172914893),(1511,1013427028240867476),(1512,436896997912944662),(1513,9224493560170953719986),(1514,1031445275242733716),(1515,8449599694788474871961),(1516,120960574529683),(1517,1031441426146295955),(1518,827460),(1519,1121522214786998441),(1520,9408852908469007302810),(1521,8560226109437932544153),(1522,7674750867053080682629),(1523,1148554809748234424),(1524,1153058410314768537),(1525,9187523500931043066009),(1526,53332153114644),(1527,4990064567963310287404148496597126),(1529,8744801638765309755528),(1530,32040113279987425455685636),(1531,633894821650777291323883446432),(1532,1153045214430617760),(1533,53332018634772),(1534,9445881507354093740192),(1536,1117003217700716560),(1537,14610321265866765189166),(1538,9445746397716004306992),(1539,463918595274121235),(1540,50583373922326),(1541,8560329705974398599375),(1542,1153061706769506511),(1543,47830433693704),(1544,9371914347487110922366),(1545,66498779337645340180627590),(1546,5838782483),(1547,6789217058628868120709),(1548,7932928713543084351635),(1549,756690505815367720),(1550,122060220457095),(1551,122060220211335),(1552,1040455223679312073),(1553,5704671261),(1554,2150187984959132326649425668808710),(1555,46733204037657),(1556,1116979029519540358),(1557,1144037465621504206),(1558,262463237744553761983627837444),(1559,463924642588180487),(1561,74357498236005667501834391),(1562,60479649685552),(1563,4645201700444790253693602452676741),(1564,1008926177124515936),(1565,7248404528),(1566,1121527164602982598),(1567,8154384229017440518280),(1568,7859258844035449143429),(1570,8191322730618124664967),(1572,119687567288493311217205314),(1573,262470492295739760873408970758),(1574,990909029500002437),(1575,572004986935042073),(1576,995412629462950021),(1577,9076870068535266394247),(1578,6936696433976968110220),(1579,4021795574920528740398),(1580,828750302635253896),(1581,8412152194057900466201),(1582,139653278392420),(1583,1121522215726686392),(1584,75264118773201901591314632),(1585,1148554809278111897),(1586,1153058409174081720),(1587,29140078370836),(1588,14610298739071461736514),(1589,9482747951909220589664),(1590,56629546786854),(1591,95668787273879),(1592,53332153016351),(1593,8486204919017993052181),(1594,1040456322922389654),(1595,97318457409577),(1596,2231327530822287311265727915565060),(1597,8449622212786611527828),(1598,7248502869),(1599,1112492474403037348),(1600,8412616103309137944617),(1601,391853302507315220),(1602,69825901232169),(1603,14966071376),(1604,7859159753297432559769),(1605,69825498636361),(1606,69825901371479),(1607,9371959419221405409406),(1608,140204444549304),(1609,1035947774888738918),(1610,554660008236449403129098764424),(1611,7248552021),(1612,262471398990104467996261335084),(1613,1044961020786016348),(1614,981897982156013608),(1615,59243416400319521383055493),(1616,6174449700),(1617,1108009218089869462),(1618,55616233072567010814296080),(1619,8301863588419735814289),(1620,7379400246557537542169),(1621,756652568838610964),(1622,77380661420849020725223623),(1623,981897982155915292),(1624,1121523316177797284),(1625,7859245309593845407878),(1626,6913015855),(1627,756674562762661928),(1628,15089819494548301324294),(1629,8523825199),(1631,1035883995898568791),(1632,76775866388575340004229286),(1633,69825498677335),(1634,6778691637),(1635,9408960999808268959913),(1636,702645110458007573),(1637,8301958181607116439685),(1638,1148554809278013593),(1639,42208039743296160667176812781859414037),(1640,1013431426018943123),(1641,70126184003803232857030790),(1642,1153058410315161801),(1643,1117016417277452433),(1645,6778691657),(1646,136352864444501),(1649,17249009791),(1650,77077839584549018143350918),(1651,1143993478645850185),(1652,136345952157783),(1653,136345952116821),(1654,136354474942549),(1655,6778691613),(1656,136349911654485),(1657,1144024266179592293),(1658,139654620438613),(1659,16643407897),(1660,53332153114692),(1661,1112516666678870180),(1662,125357748093000),(1663,1026930672713506888),(1664,1026943873765253192),(1665,900773258164101192),(1666,454916894517534793),(1667,702645111263666200),(1668,9150598490336890831049),(1669,9999654962),(1670,55531847458869),(1672,139646433157173),(1673,1143997876692230197),(1674,126457260007496),(1675,20272795989113240088472460942880448518),(1676,51682885648391),(1677,1121531562514907305),(1678,1026943866785931317),(1679,1117003218775326857),(1680,70126183868677649702387846),(1681,83568722616344),(1682,8560320698774204096645),(1683,9187509990133503131796),(1685,981897982156275784),(1686,1008859098928291910),(1687,8302030245798761267240),(1688,40134926082068),(1689,68009751991577410062631048),(1691,9408961000907780808911),(1693,756658069886918696),(1694,120960574726291),(1695,1008859098793811993),(1698,1008928926104912016),(1699,959382183176544389),(1700,1013429776953188485),(1701,7248453661),(1702,6912548872),(1703,68914970508644754819563605),(1704,1148554809681158351),(1705,6198808653876867432469),(1706,124809201172684),(1710,30831113605845255811284996),(1711,1040457422299799716),(1712,1040457422299537541),(1713,1026935627428962436),(1714,1031444175731146949),(1715,4899151879),(1716,47833654960135),(1717,75264155657681749908463764),(1720,11275468849),(1721,557140121178904981742852243600),(1722,1076480171736342663),(1724,120960977641668),(1725,47832312815641),(1726,7859258815441166639156),(1727,1153058410314670233),(1728,184661330094096401),(1729,1121523864993964185),(1731,463918595072925721),(1732,463918595274252313),(1733,815244448400859221),(1734,9445746397716005118153),(1735,6641530511650326749316),(1737,65894242622850078675615876),(1738,5838675976),(1739,9445881507353288368288),(1741,572013783833829449),(1742,56631627538511),(1744,990909029164490905),(1745,8449568166842304110745),(1746,15089733919008555704326),(1747,8449626716386238996644),(1749,65894242622850079749456006),(1750,3800421132488487018521),(1751,463922444504342535),(1752,8449599694788474773668),(1753,25388475337674377253666820),(1754,8707894651364685815941),(1756,5050887035554963666348059941740569),(1757,55616233072508736563707913),(1758,1148541614467727558),(1759,9187591063724499837129),(1760,75264118534462735378874392),(1761,1108007568553976006),(1762,8523427210626784854149),(1763,4501410920836977025070),(1764,120410550632592),(1765,436899746759172127),(1766,32039928803539491454525461),(1767,10940022939),(1768,1941626),(1769,2150165698411241641351949769031684),(1770,77379554490089513524887704),(1772,9076811512392852299977),(1773,486445391383535689),(1774,9076870067984168173734),(1775,8781690632659889864870),(1776,8486484173537817460935),(1777,83573018345605),(1778,1076483470271283400),(1781,69219305189672520399831245),(1783,9187491968584946090036),(1784,8302025743298712567953),(1785,77380661308245835431665824),(1786,105016045551772),(1787,9187491975184096673876),(1788,1153045214564819104),(1789,3800466176181677662233),(1790,68916667739741308687400985),(1791,262473816140600774421813313544),(1794,70126110248358183530209478),(1795,216195324652494865),(1797,1013427027636887685),(1798,1031448024424554697),(1799,75264155698213046371811462),(1800,5152341175953073659629274465353896),(1801,22542538645512),(1802,123615100264526885496700934),(1803,141303956300000),(1804,1148541614467260563),(1805,1237030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752872 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43b687d7142d 0xb6c4318036854f 0x142c0a48bc50cb2 0xa9c3e94037806a) (w 0x3e416d89cb006e 0x1c6a153c1d5006a 0x91a1ebc59f114e 0x23ec46686410546)) (q (w 0x14cc2b98b311726 0x35434683d70dea 0x7c44158a69157a 0x1b94377843505aa) (w 0x42fe82a70df2 0x3f401a814901f2 0x1bb2123c29103aa 0x2cc424c85b11466))) (q (q (w 0x119407c86e51a9e 0x1f0a148c0350292 0xb6c43189cb121e 0x3f607e80350522) (w 0xb6c49e886304d9 0x3f401a80f90002 0xa4621186e484db 0x412380fd04da)) (q (w 0x91e0ea803501f2 0x1db2153cc750195 0xa4401b826d0a72 0x75401a80010b3e) (w 0x5241238123054e 0xdc17d426d81f2 0x75413680fd05b6 0x1bd40a586ec806f)))) (q (q (q (w 0xa9c13680370dca 0x52407c82470246 0xdd42644035806a 0x268a01bcaeb0a02) (w 0x7ec05340f98412 0x103445440fd834e 0x162c2eb85d50a7a 0x16e426a86390c42)) (q (w 0x431d858f0b76 0x5145c04149850e 0x38c5af815683ab 0x12a4215844b01e6) (w 0xd409a836f0a9e 0x10cc2568c2483f7 0xb042d286690c62 0x2d045518001039a))) (q (q (w 0x55c033806f026a 0x4d40fd876d0fae 0xdbc17480350a9e 0xaf41784067814e) (w 0x97c193824b1962 0x240c06c80d3152a 0x19042e0863d0c8a 0xa8c29987510af2)) (q (w 0x1acc55983f50cb2 0x3662bc85331a4a 0x2cc406c878f0ce1 0x1f3c3b78a6f0a66) (w 0xba401a850b00ce 0x17f42bc86131716 0x9d461e4067814e 0x7bc4bd40d98af2))))) (q (q (q (q (w 0x14cc31b85b10ad2 0x35430c8a610fc2 0x15e401a87df1742 0x25dc39741cd8bfa) (w 0x2b520fdc33f1386 0x298439a42479a92 0xd40fd80d91386 0x35403381cd05d2)) (q (w 0x32ec6e341fb814e 0x9b630c800105a2 0x2b5a13ac8510e49 0xd42148c57901b2) (w 0x43f389790d36 0xaf62158287026a 0x7ec32a87d10ee2 0xd42a78067039a))) (q (q (w 0x29c5c5836f05d2 0x190c402856a80cf 0xa9c09185790cb2 0xd6c06585f308f2) (w 0x9e406141cd8bfa 0x30a0fdcb750b96 0x15ac637822104e6 0xf44028809b03f6)) (q (w 0x91c4a3839b0522 0x308457e851b0a3a 0x17cc23c81cd1742 0x19c065835b054e) (w 0x2e2c1748035029a 0x29c2fe85790c26 0x1ae400b814480cf 0xa9c6108afd176e)))) (q (q (q (w 0x5342fe80cb086a 0x137a065c579006a 0xe6c029856b0b62 0x146c69e86b506be) (w 0x73642a84d10a32 0x7bc0fdc97d05a9 0x5ec12185cb0ad6 0x126c08e835f001e)) (q (w 0x1d6c25c85ed08ba 0x734438835f0026 0x2e8406a82e90196 0x15e45c585fd00ce) (w 0x5a065c035014e 0x32c35a8d3d0972 0x29c033885510e2 0xffc05889848197))) (q (q (w 0x16c4501417b8ad6 0x34f428c817b039b 0xd40a686b50136 0x2e8406a8b8b05d2) (w 0xd5c2bc84170736 0x14c0e6856a82f7 0x105c1ab839b02f6 0x2e8406a88550196)) (q (w 0x14e05380670af2 0x19c46b5811f0615 0x10e42f985790bfa 0x105c5d18daa8197) (w 0xd5c006417b8836 0x32c1858ab3097e 0x10dc21c817b0ce2 0x17f400580530be6)))))) (q (q (q (q (q (w 0x19c2bc80a705d2 0x2bec37387ec80a7 0x16c46b8863104b6 0x3455d865915da) (w 0xc2c559898906ae 0x15e45c582e9006a 0x10e421b85f3093a 0x27541cc40cb8016)) (q (w 0x346c9422186be 0x114c11080ca84b7 0x32e2fe85790be6 0x9ce22f800b1571) (w 0x51a13cc00b0611 0x2e64148c035029a 0xc9413c80170922 0xd5c1ad835f04e6))) (q (q (w 0x1fb2139c0cb10aa 0x2b6419582f19132 0xa9c3ef42fb893a 0xf521a8c123026a) (w 0x29cc245801707f2 0xba401a8a6f0ede 0xcac19285fd0af2 0x119414843d595b2)) (q (w 0x22ac11c84ce8523 0x2a3c2b5818b130a 0x5c43780d50b7e 0xf54148866b1792) (w 0x2b64085832505f6 0x15e41748035001e 0x26720c5c2730196 0x203428b84010d7a)))) (q (q (q (w 0x109a148c579093a 0xe4c1cc83c70102 0x215414886b485f7 0x19c029818b0196) (w 0x125455a4291814e 0x1ad44608a6f0ede 0x15e45c582e9006a 0x2de21eac8550bfa)) (q (w 0x144245856b0fb2 0x1a7c1538a73092a 0xf5406c8a6f0ede 0x17f442a82e9006a) (w 0x9cc06582910af2 0x29c03380530316 0x35427787328197 0x23043f640d98b7e))) (q (q (w 0x19c05380cb085a 0x2f743f640cb80a6 0x62e6bc830f0656 0x2402139c3510069) (w 0xa9c24a8b3900a2 0xa462bc85fd086a 0xd46028805d1281 0x116c19280d90025)) (q (w 0x15b42b585f30b62 0xba414887df0bfa 0x9cc40285790316 0x17cc42a40d985d2) (w 0xba406c8ab30d76 0xcb44a540d99a7a 0x1aec1af80d88317 0x15e4309818b1a7a))))) (q (q (q (q (w 0xd206cc2e90bfa 0x35d42b34273922a 0x117423185f3086e 0xd41398a6e8523) (w 0xf5e417803484e7 0x48c268883901a9 0x10d41538a7307aa 0x357c13983d70ede)) (q (w 0xba414880dd057e 0x15e42fe8d3d0c26 0xf561eb876e84e7 0xd41ea8c0f14dd) (w 0x14406e82a705d2 0x1a041cd8d6b00ca 0x3642bc82e904e6 0x3641868ab281b3))) (q (q (w 0x15e4309818b1a7a 0x9e206cc2e90bfa 0x34f40c580d906be 0x184c03380530196) (w 0x29c17485fd0af2 0x1dc44a287c080a7 0x3541da8dfc80cf 0xfd4033809f0992)) (q (w 0xda4187833707e6 0x17cc21a8463177e 0x291408f803d0bde 0xd42fe833f0d6a) (w 0x1c92065cd3d05d2 0x3663b5876f18e2 0x192c2b882711309 0x136c235418b8b7e)))) (q (q (q (w 0x364139ca6f026a 0xa9e53087ec81b3 0x340c580d501b2 0x2efc56783330c16) (w 0x10dc21a8e0f08c6 0xf42f784290be6 0xd42fe8a45023e 0x34f435a80cb05d2)) (q (w 0x3662a087de8197 0xa9a0c5c7710f82 0x4d423542a78ae6 0xa9c139876f131a) (w 0xba401a8429086a 0x7ea139c0d50ae6 0x172c2b881ef092a 0xea41d686290486))) (q (q (w 0x116c15c833b0bf2 0x1c01a8273136e 0x17f430885730196 0x9ce0a68c8083f7) (w 0x9cc186cc1b0ed5 0x1254323857084e7 0x62a199c5fd13da 0x4742fc833304e6)) (q (w 0xba401a89b70572 0x18442b980cb000e 0xd2199c1fb0bfa 0x10d41b4c2e90316) (w 0xbcc07c43b58666 0x3e6008896305ea 0x66c16481811625 0x118c19d83d101f2))))))) (q (q (q (q (q (q (w 0x9cc0038d3d023a 0xccc2fb8437076a 0x32c174803503f6 0x190c48440f98ae6) (w 0x15c40cdc33b0303 0x10d44f684951672 0xd20fdc0070bfa 0x15cc139c2e904e6)) (q (w 0x26dc2fb8b1a8667 0xd4199818a876b 0xed408e818b85d2 0xba407c860b03f6) (w 0x3e62b980cb000e 0x1f043f688e30da5 0x7ec537830c83f7 0x14402b81b1017e))) (q (q (w 0x17f40c5846508fe 0x4741748035029a 0xcec1e883c5136e 0x1c07c85f308b6) (w 0x1f0202bc5730196 0x270c39940bf8322 0x2fe09a80be81f3 0x43bb80450d89)) (q (w 0x1144d68156808b 0xb240f582530182 0x2754104805912c6 0x17cc19d83d10ada) (w 0x26dc23182910bee 0x37f409a8273023a 0x44174803506d2 0x15c2fe80cb000e)))) (q (q (q (w 0x2ce40cd856a8023 0x4421a89ed092a 0x246406580070bfa 0x190432c401180ae) (w 0x184c48c845d0572 0x32c2022c5330bfa 0x19620c5c463057e 0x17dc0c5833112be)) (q (w 0x442998c3d008a 0x17f402b86131232 0x35940c540118196 0x197c6fe40579396) (w 0x10dc02b830f00ce 0xcfc065836706ca 0xd417484290022 0x1f0464187de80cf))) (q (q (w 0x4740cdc2730ee2 0x15c033846301ba 0xd941748035086e 0x15e065801106ce) (w 0xd9c174819b0069 0x47406e80cb0022 0x15a2033c05708ba 0x19c2998573008a)) (q (w 0x32c008806100ae 0xafc41640118bfa 0x1d3421b823908ba 0x26241b280611aca) (w 0x62c0058d3d0a66 0x30f2022c5731396 0x2e8406a8045039a 0x1b42022c0110ae6))))) (q (q (q (q (w 0x2e6c06a405791c6 0x1f0c2a087e080cf 0x32e30c892d0ee6 0x11400580670cea) (w 0x1c06a82e9006a 0xd2033c0a700a6 0x107c0d740cb8196 0x35417480ca8317)) (q (w 0x19c35a8a45086a 0x29c02980451a7a 0x34dc5a7823e80cf 0x32e02280110752) (w 0x1c420cdc4fd0ce9 0x68c13f892502de 0x7c428481ab034a 0x1ec471821b0da2))) (q (q (w 0x1efc3f2897d0e62 0x13443d484fd0776 0x1f8414380350002 0x2474602416f89fa) (w 0x2c143816f0cea 0x34f435a8655008a 0x66c174876f0022 0x5be008800b008a)) (q (w 0x118c009811d0315 0x14942948d631af2 0x19540228035029a 0x4469e86b50196) (w 0xd45d4816e8317 0x2a7a0b7c18b09a2 0x47c21b84630eca 0x19c065816f148a)))) (q (q (q (w 0x29c02980450022 0x47c01e8bbe8023 0x13ac1364045948a 0x19e09a881709ca) (w 0x32e32a8a7f01a9 0x16c42df8a0301a9 0xffc05781ae82df 0x185c317418b8a56)) (q (w 0x5be0b785fd0c92 0x5be0b7884901a9 0x134427f881701a9 0x5be065849d02de) (w 0x5bc0d1c0130abd 0x12e40658b931532 0x37f43ef40cb897e 0x69648782f082df))) (q (q (w 0x44065849d1396 0x1dc20d8c0a700a6 0x32a43b541cd861a 0x6c40fdc7c10f86) (w 0x32c17480351396 0x6c605380530022 0x127401a81a503f5 0x2bb20fdc2e90196)) (q (w 0x1aec32c82a30c82 0xba42fe8435119a 0x32c3e08db901b2 0x2e4c2b98533006a) (w 0xf4c49040d983f6 0xadc2b0895f086e 0x1c32104c53303c6 0x151c2ce814b158a)))))) (q (q (q (q (q (w 0x2c2fe8bef0412 0x82659885730a66 0x10d435a82a30371 0x190c31e8209174e) (w 0xba42fe80d91662 0x23ec06586591226 0x32c0e681fb1726 0x14c00881b105d2)) (q (w 0x35446b240d9814e 0x15cc5c988f50cb2 0x292c39a41b18a66 0x20340dcc7250e5a) (w 0x2fe05f8770839b 0x7ee5a9816f039a 0x19642df8aed0be6 0x82617480351232))) (q (q (w 0x68c01a845303f5 0x196417481b11532 0x7ee06584bd098a 0x5bc05f8b090371) (w 0xba401a81fb134a 0x47425e84c50362 0x5ba0dcc49d0196 0x68c0dc8827039a)) (q (w 0x12f426281b11532 0x73601a82e90196 0x20cc2f88a3f0591 0x73405f41fb8c92) (w 0xba401a882702de 0x13140d88a990346 0x2fe0dc80cb097a 0xd40b78cc3054d)))) (q (q (q (w 0x2e046f189b68373 0x2fc06a81b9086a 0x6c454c81a30412 0x36408e84bd098a) (w 0x17f4008849d0196 0x29c1748035029a 0x24f43b9401180a6 0x1194537876b0eda)) (q (w 0x1fb45378772817f 0x86c0fa83528197 0x293c4a2840b080a 0x1ec18a80010a9e) (w 0x32c53787f1050e 0xd4174857308ca 0x119453787d10f82 0x1dc2065c0350ae6))) (q (q (w 0x4402980cb017e 0x15cc05382e9006a 0x1db468287728197 0x285a06cc7710ed6) (w 0x42a087c30f8e 0x320c18a82d68363 0x1f443f887c10fda 0x32c0b780d90362)) (q (w 0x14c05382e9006a 0xb5a065c5730022 0x36618a8c830b22 0x1ec06c892b0e69) (w 0x1cba06cc573006a 0x36401a807b1256 0xaf43de40d98022 0x44029854f01b2))))) (q (q (q (q (w 0xa1c4f140d9806a 0x130c25d8d2a8373 0x209c27e81b90a4a 0x2cdc49f87630caa) (w 0x17720dcc7bf0f86 0xdec0ac817d07ca 0x1ec000821b03ea 0x2ee43e941cd850e)) (q (w 0x8262928401039a 0x127411fc8990fa5 0x9b618a8a7484a7 0x130c38a80ef1a61) (w 0x1274129826d1506 0x94c247803684a7 0xd42fe854f0412 0x19544138af90ae6))) (q (q (w 0x12ec0d1403789fa 0x1f82104c4c319a2 0x5c0d1404d809a 0x94e0d58af08347) (w 0x94c4e28b7f0345 0x17740ac42738356 0x86c20281f506f2 0xa1c03d8001039a)) (q (w 0xc1430f85e28523 0x55c0388c4b059a 0x7d44a683031456 0x86c148840b080a) (w 0x1d8c3fd8287039a 0x6e403d80010a9e 0x37fa038c0d5006a 0x1ec000821b042a)))) (q (q (q (w 0xa1c3e987d7006a 0x13401b807180e2 0x3642b980350372 0xde065801100a6) (w 0x6ac36287090e49 0x1db466d876a8197 0x15cc3b980530022 0xde01b80a705d2)) (q (w 0x1dbc5d0827501a9 0x24443b840d98eda 0x3663b5876d01b2 0xdc06c85410069) (w 0x29c17480530022 0x5bc0a587de839b 0xdc06c8035039a 0x29c17480530022))) (q (q (w 0x6c429b80fe8297 0x52c3e087bf0f7a 0x4401b80d9006a 0x3fe05382e900a6) (w 0x52e1438a550069 0x2e8406a80670069 0x1320b7c03701fe 0x36401a816f0296)) (q (w 0x29c17480530022 0x19c3df404d806e 0x3fc5d080d5009a 0x13601b803500a6) (w 0xd453781b90f81 0x11ea033c2e90ed6 0x260432040d99866 0xd40a680ff88e6)))))))) (q (q (q (q (q (q (q (w 0x52e1b3853315da 0x5be0f383351961 0x52c0d8c79504ee 0x3544576864301b2) (w 0x246400585fd0cb2 0x1cb20a5c53305d2 0x2e140f781b992de 0x35430c86370b62)) (q (w 0x52c5d08afd1766 0x119403385330bfa 0x6c2033c2e9006a 0xd9c07f414b9aa2) (w 0x2bb432180d90296 0xd4005814d0bfa 0x366299891905d2 0x2f4c4658bab130d))) (q (q (w 0x1ad435382a3087a 0x24640058ca302de 0x2ecc2fe82e915fa 0x90c4c340ff8a66) (w 0xeb45e98bab0c52 0x14cc35a831b0546 0x16ba0a5c5fd1c22 0x5bc2a383ad0b86)) (q (w 0x3fc239814b03ce 0x19647088afd1766 0xba42fe853301b2 0x7d433140d99232) (w 0x102c20283a71972 0x9141438a4f0b42 0x1fb43e887f10ee2 0x119403840ff8002)))) (q (q (q (w 0x1ddc100872480e3 0x354174803500e2 0x19c06c89190cb2 0x1c432a80fe80e3) (w 0x14c03380d9017e 0x246417480350022 0x4602680a7006e 0xde2b985330b25)) (q (w 0x5da026c96f0e65 0x262c5d4862d0682 0x1f9c16889790bb6 0x143a029c1350002) (w 0x4c12d406789a6 0x2fe555871080e3 0x4206cc5b918ad 0x68a07fc035116e))) (q (q (w 0xe6c1f78aaf15d6 0x21ac3bf8197040a 0x15e41ad8499092e 0x2b43e7414b9396) (w 0xcac0b7c97d1052 0xb7c299814b0d86 0x5344e580110552 0x2fcc5934177806a)) (q (w 0xb7c0cb8177064e 0x441548035029a 0x189a0bbc9cb0af2 0x20bc05f4197854a) (w 0x6c605687de817f 0x7bc575897d05a5 0x4414b856d0eb6 0x7362bc85fd006a))))) (q (q (q (q (w 0x80648288570e21 0x2bb432080d1079a 0xaa40a682df0cb2 0x184c01a8011052e) (w 0xf32102c43f0bfa 0xd6c10242158212 0x15e40bb833d039a 0x73600b80091716)) (q (w 0x116c22f8bad1175 0x10fc2bc85fd0c26 0x90e41287d0840b 0xd2122c8250f9d) (w 0x2de20b7c01102de 0x5bc2bc81bf0446 0xaa401a814d05be 0x734102825b8022))) (q (q (w 0x17f43098017032e 0xd6c57541978af2 0xcf4006865902de 0x184c5c5817704b6) (w 0x8020e6c5790bfa 0x81601a8011052e 0x9e400684370f1a 0xb7c0cb835b06be)) (q (w 0x17f430980110552 0x73401a814d0af2 0x81c1118ac8801b 0xb7c0e6800d0ada) (w 0xaa401a814d032e 0x15e42fe86130022 0x345b38658801b 0x1cca006c5791716)))) (q (q (q (w 0x65e00880351712 0xd40e6cb890e5d 0x65c4b5825b8022 0x11e456b84d10802) (w 0x15e42fe816f06b6 0x65e00685f302ee 0x15ac1cd822305bd 0xaa40a683f907da)) (q (w 0x15e430980350022 0x9d62fe835b08f2 0x334183849504dd 0x35444a8b39169e) (w 0x9d46aa8aeb0916 0x17f41ad886d08f2 0x9be2f981c30af2 0x4414b84bd0401))) (q (q (w 0x3741584201806a 0x8bc0e2820108ba 0xe6c0318ad10172 0xa5c16f8207010e) (w 0x15e42fe86130be6 0xd40a6835f04de 0x441548d55032e 0xd40a68147001a)) (q (w 0x18e006819704de 0x2d3c18382150409 0x53416f820108b6 0x184c00882a9006a) (w 0x15e46aa80630bfa 0x65c13785f30386 0x22643f04063801a 0x12740088035015a)))))) (q (q (q (q (q (w 0x65c0bb826f1562 0x81c39540b9801a 0x53405c82df0cb2 0x2e2c00882a9006a) (w 0xd5c2bc85fd0c26 0x81416f406380c6 0x9bc2bc85fd0c26 0x340318035029a)) (q (w 0x3600882a9032e 0xc9459c83c7128d 0x6fc111884a80c7 0x2fc32080d48173) (w 0x2e3406e810901a2 0x2442b682790872 0x27c5c580350446 0x2e40b783250442))) (q (q (w 0x17f42bc800d074a 0xa2c2cf85d0817f 0x100420e80ad0da2 0x5bc19280bf073a) (w 0x4404f85b10172 0xe940068579006a 0x116c2628204813f 0x341928063017f)) (q (w 0x15ac321850681a3 0xd6c42584790446 0x17f42f980d102de 0x341d683a90af2) (w 0x1f82068cb8b074a 0x34405c809f015a 0x5dc0088035074a 0x20fc008409f801a)))) (q (q (q (w 0xd404f87df026a 0x27c05c83a4813f 0x6042b5409f801a 0xd6c42584790446) (w 0x184c5c585f3001a 0x2e604f85790bfa 0x2e40b78325017d 0x36006809f0be6)) (q (w 0x3400882a911d1 0x15e42fe8035029a 0x15ac0f685ca801b 0x81c04383b31c1a) (w 0x382c558899506be 0x2b4388409f8982 0x2e8445b82a9013e 0xd4008800d0af2))) (q (q (w 0x5340b7886305be 0x27e00882a9006a 0x18c21a82750345 0x15ea031c00d1842) (w 0xb7c51a80d50446 0x5342fe86131742 0x2b3400882a9006a 0x3084123814b00c6)) (q (w 0x15e404f835b001a 0x18e20d81a2801b 0x351a04fcd5d08d5 0x17f4004800703aa) (w 0x2e621a8035029a 0x2fe00888250069 0x17345ec84c5002d 0xf4c59c40d18d6a))))) (q (q (q (q (w 0x17346b28caf1242 0x302c00580d10032 0x15cc29984351ac2 0xa9410f401986e6) (w 0xc6c32c85ad0c82 0x1abc21e87790a66 0xdcc0068011052e 0x52e29985730e9e)) (q (w 0x30636783fd0181 0x10442e882570516 0x16c42858de50b5e 0x2d6c019859d0f7a) (w 0x78465880370a8e 0x3459885730a66 0xa2c11280c082df 0x174401b83c904f6))) (q (q (w 0x167418d86a30822 0x2cc42d885730a66 0x1de41b9800d0f7a 0x640b7814b1666) (w 0x2fc285829706e6 0x2cc42b985330022 0x44154814d0376 0x206a060c0ff006a)) (q (w 0x1c520a5c15701c2 0x2e40b7c6310b3e 0x37444a89b7093a 0x30412d8435055e) (w 0x3fc0068297017e 0x2e2438040bf8022 0x1f4a060c011006a 0xd430c8825125a)))) (q (q (q (w 0x238c36741778022 0x208c3de87d30303 0x1954413820904e6 0x4414b817701aa) (w 0x5de060800d006a 0x13040cbc51f1129 0x4406081770377 0x1f04328803482ef)) (q (w 0x6fe00887ed001a 0x10d405c8d0b136d 0x5dc38981bf0fa2 0x5de008800d052e) (w 0x2e400c88cd01a1 0x15cc29985fd086a 0x5dc01a8d510486 0x6600887130ea6))) (q (q (w 0x2f6416f8373060d 0x1f4405c88931672 0x354424849d104a 0x5343a987130032) (w 0x15cc00880350552 0x3584553401982ee 0x212424e8bb30182 0x15cc5d080d50a66)) (q (w 0xc6c35480368173 0x14cc0068011052e 0x37442a3400d8ae6 0x14cc05c800d03c2) (w 0x15cc5d080d50c32 0x5dc00c89cb05be 0xaa401a814d017e 0x20fa006c0ff0022))))))) (q (q (q (q (q (q (w 0x3401a801112fa 0x2fe427c81a2801b 0x2ab2008c2530a52 0x1adc1044019995a) (w 0x21fa01ac6550756 0x35fc30886ed05b2 0x2e842c286550bf6 0x1934282864e806f)) (q (w 0x2e627e86550bf6 0x2fe05382d91115 0x1cb46668b890dd9 0x161432a8037017e) (w 0xfbc26640379742 0x14c455686490752 0x1f340068d14817f 0x34616c80a68183))) (q (q (w 0x343e28af70f99 0x3fe268803701ab 0xa4c04388970735 0x1f7415d888f1a7a) (w 0x146c28c87eb1b16 0x161416c887505da 0x215c37f4177901e 0x169c1ce41bf8132)) (q (w 0x183468888808387 0xa5c0df81c30a36 0x16142cf8177014e 0x7563d087dc8387) (w 0x7520f6cc8f1c1a 0x6fc0f6839d0656 0x20045ef80a7052e 0xdc5cd871f0386)))) (q (q (q (w 0x2f8a07fc0ff0b0a 0x5da0dfc0990f22 0x20220bbc4d115ee 0x340538177102e) (w 0x1bfa0bbc4d1006e 0x70e41282af199e 0x1b7402c84211a65 0x21c13d828b045e)) (q (w 0x17541df89d280b3 0x186c02c81d58b9e 0x2ac431686310f62 0x74466287dd0982) (w 0x205c4048a19038a 0x1614000800d0b3e 0x70e14b81c280b3 0x21840d4851b037d))) (q (q (w 0x1f720dfc58505ba 0xdc6df81ed904a 0x70e01b81c28403 0x70c3ee82bb1b61) (w 0x219c1008cd50a32 0x13440bb80591002 0x70e07f81bf006e 0x37407a8c7b0fa9)) (q (w 0x1d5445a87f90dee 0x5dc02c81bf0386 0x3fc2688037001a 0x166268803701aa) (w 0xf8c2a9869918d1 0x30601b80c081ab 0x3fe00687551b81 0x29c4690803908a1))))) (q (q (q (q (w 0x266c2c2800d0bfe 0xe616e809918b2 0x26fc030852317c5 0x110c15d82311a42) (w 0x26416e8585001a 0x21043f5417790c2 0x20045ef8c5f014e 0x1c7c39f84b31132)) (q (w 0x5dc3ee82dd0352 0xee01d8cd2837f 0x17c5ae8bdf0d05 0x29ec0bb85850d62) (w 0x37416e809918b2 0xea0bbc1bf1336 0x266c01c8177000e 0x3fc37f8099037e))) (q (q (w 0x16401b800d0742 0x35e201cc0c10b0a 0x20940c7403b8972 0x3fe01b8039101e) (w 0x1fac1768825014d 0x5de3ee80ff81fe 0x16141ce8c8f0076 0xee01b80c10072)) (q (w 0xdc06081770071 0x63e59a880882ef 0x5dc1958801001a 0xdc060803b061e) (w 0x30407f80388077 0x42c3d940ff806e 0x13045ec417785b2 0x4d45c187ea837f)))) (q (q (q (w 0x1c7c07681510246 0xaec0bb80a7037e 0x21c35880ff0fba 0x16401d80650122) (w 0xde01b80c10072 0x1cda01dc8250071 0x1662158c4f0eaa 0x2c7c2d980d51491)) (q (w 0x1f943f18af70a5e 0xbb400080590fc2 0x3401d80a717be 0xee01b80390182) (w 0x3402cc7550fa9 0x3401d805881ab 0x212401b403b806e 0x147c22e4059893a))) (q (q (w 0x1ad469e8439014e 0x5ea07fc091010e 0x383459e839d0872 0x24b43fc41778656) (w 0x5dc00686190eaa 0x164005858501fe 0xde060803b006e 0xee3b88ba10ef9)) (q (w 0x231466980071109 0x3422f85e91172 0x16652d832b0afe 0x2132060c5ff1351) (w 0x48c23640ff801a 0x186465b891a82ef 0x106c27b8c9c837f 0x70e579852d0a52)))))) (q (q (q (q (q (w 0x8060068bf713d9 0x8162ff84351bb1 0x342fd84f90a61 0x87e6b28b38842b) (w 0x88e0fe81ff0eb1 0x166a112c48709e5 0x26ac34f42538656 0x96e21a8b8d1882)) (q (w 0x96c22d8051187d 0x180c64e8b2b064a 0x96e57584351486 0xea137c9b50e09) (w 0x1a7c42483370b12 0x34bc35c8b810282 0x117422f8b8d093a 0x10d4285877b0bfe))) (q (q (w 0x1c14024877c84eb 0x220c46a811116ae 0x10d4221877704ea 0x9de3aa877484eb) (w 0x1b9213cc77b001a 0x9bc087827b9462 0xa4606e88b5014e 0x220a149c0dd1461)) (q (w 0xa4e14986e5116a 0x8ec05342a581ba 0xa4614882a48477 0x374152c10f0d05) (w 0x9440128c2c854f 0x2b9c0c3844f0c62 0x176430e82d1026e 0x1dc402088470bb6)))) (q (q (q (w 0x40c0898af90d3e 0x1ddc3b380a710ca 0x343ba877d01ba 0x1c1425982910ef6) (w 0x37415280dd116a 0x29a012c0dd04f6 0x941494187823a 0x2e0464e402581ba)) (q (w 0x2e3416881230f2a 0x1e943b784350c06 0x20343b74251804a 0x176c317849d0e42) (w 0x29c415877d04a2 0x12a449a42518dca 0x9ee45a82510eda 0x1dec148c65517d1))) (q (q (w 0x22d405386030527 0x16cc0068774854b 0x1344294877d0cae 0x18dc40b849d0352) (w 0x1df430c884904de 0x318c3be42a5854a 0xa943b789c30ef6 0xa4a152c8b5014e)) (q (w 0x18bc24e885d0bd2 0x270c3d2877d0bb6 0x1df452182748527 0x12746978849134e) (w 0xa4c3b784350e42 0x22d405382a50eda 0x9d6372827b0ee2 0x25ba13dc3af0e49))))) (q (q (q (q (w 0x1db2149ca310446 0x259c56142a594ba 0x10a158c4a90e0a 0x4ac0d040438952) (w 0x1a3465c81730156 0x38c3a38a210cee 0x12a455e8a690086 0x101c15881830e4a)) (q (w 0xeec3bb8767054a 0x12a413d40438eda 0x274c61a86ea8157 0x29a431882830052) (w 0x144427084d70e8a 0x1dd43bb876704ea 0x1db42548abd001a 0x10c1dd87250053))) (q (q (w 0x4ae5a880a68087 0x343b58a4d18c1 0x68624e88c282e7 0xea40b983251672) (w 0x5ce21a8b8d01ba 0x1df43b5835d04b5 0x13442578af7121e 0x47459785990e0a)) (q (w 0x2e340b980a7023e 0x1dd43a08043086a 0x32ac3b74043801a 0x110c06e88830dca) (w 0x5ce1288724823b 0x12bc06f83011811 0x2d041dd87770e0a 0x10c3b7800d0eea)))) (q (q (q (w 0x2f446038b0681bf 0x7c06f88bf0ed6 0x4d45a0815302ae 0x1ddc3b3811d02e6) (w 0x1dd4021876f0776 0x206c0b040df801a 0x11bc42c89610c5e 0xeec3bb876717a2)) (q (w 0x1dac09a8c07068a 0x4760068775117e 0x4720b0c81b1079 0x22fc3b5834502b6) (w 0x230a08ec00d0eea 0x946257817381da 0x1c1408e80dd1955 0x12bc461411d84a2))) (q (q (w 0xcc459a877284eb 0xa0e2628463061e 0x1dd413a87050222 0x47608e86e5001a) (w 0x1c12152c4af1a75 0x1dd406e82a50506 0x37c3b7811d001a 0x12a469d40df8086)) (q (w 0x1dbc06f876d023b 0x27a441d40438086 0x43e08780a681bf 0x11ec54889110ed5) (w 0x1d043ca8c9d0a06 0xa9601287248507 0x1c943b68a1b0051 0x2ae055876c8053))))))))) (q (q (q (q (q (q (q (q (w 0x48c55e8aa30525 0x343ba87770ece 0x1df401482830e4a 0x10c3b684a90156) (w 0x1e5406b869e8053 0x2b4c64e835d0c46 0x2f0c521832d04b6 0x140449c40ab886a)) (q (w 0x12744a940d78766 0xa44d280ab112a 0x3402182a50bfe 0x225424e827a8087) (w 0x10c3be82a50052 0x10e15180a68053 0x2efc30985431635 0x17dc2f48463008a))) (q (q (w 0x1284288404588ba 0x1dbc40687248157 0xafc119425b8052 0x3344f8427b845e) (w 0xbd4053428381a6 0x7660ec80a68527 0x29a151c2db014d 0x45c05342a5858e)) (q (w 0xac616480a6822f 0x48215bc2cb014d 0x40c05341218552 0x42e08580a68207) (w 0x29a089c113014d 0xafc053411f823e 0x7760ee80a68573 0x29a15ac2b5014d)))) (q (q (q (w 0xbcc05342a18542 0x77e0ef80a6857b 0x29a0f1c1e3014d 0xaa417041e783ce) (w 0x7a615481e8857f 0x29a163c2a905ed 0x258c05342c98e06 0xb3646280a68597)) (q (w 0x29a16bc9d7014d 0x276405342d993be 0xb7e4ee80a685b7 0x29a170ca99014d) (w 0x29b405342e990aa 0xbc65eb80a685db 0x29a179cb4b014d 0x2f1405340db81b6))) (q (q (w 0xbde5b980a685eb 0x29a182c2a91775 0x2adc053430d9732 0xcd639080a68667) (w 0x29a19dc56f014d 0x2fac053433d9826 0xd4e60c80a68683 0x29a1abcc17014d)) (q (w 0x2ae405343658f76 0xda663f80a686cf 0x29a1b9c2a91265 0x23ac053437990fa) (w 0xeae69280a6874b 0x363a1d6cdb5014d 0x58c05343b58552 0xefe6c180a682c7))))) (q (q (q (q (w 0x29a1e2cc89014d 0x34f405343d19032 0xf5e56c80a687ab 0xf2a1f1c989014d) (w 0x97c05343cb8552 0xf6615483d884bf 0xe2a083c107014d 0xb14053438b8552)) (q (w 0x9661548258858b 0xe5a1f2cb19014d 0x2efc05343978552 0xfe642980a687e7) (w 0x29a1fec8ab014d 0x19cc05341fb83f6 0x94e154825287ff 0x29a148c291014d))) (q (q (w 0x9ec0534045808a 0x1f6c00687d4814f 0xaa62998dc484f7 0x101610d89c906f5) (w 0x102e25e84c50345 0xb54370813d0de1 0x18b220dc64909fa 0x15542d8841b0c2e)) (q (w 0xdc372859f03ee 0x3437b852f06de 0x17ec32a8cd50dea 0x2d8c3db441b8dfa) (w 0xe540d784238102 0x68c295864907ea 0x2f6c0bd85ef0bd2 0x13041ef8e0d0016)))) (q (q (q (w 0x288c1958b7717aa 0x2a436d44278f5a 0x2a5c0f183ad00ca 0x152c0e28ca1043a) (w 0x148431882870b3a 0x23d42c1877b084e 0x127426085f302f6 0x2f545bb8bdb1446)) (q (w 0x106c0058e0d0656 0x138c3ff40a98f5a 0x17e2216c0a9084f 0x832219c6250542) (w 0x1ad40c580af0b8a 0xe3c219817f061a 0x6bc19684530702 0x105c2958d8d0982))) (q (q (w 0x20435a418b89fe 0x20cc1fa8b63072a 0x6bc0c5845f07ae 0xdc00681471602) (w 0x17ec306861106de 0x130420b852b040a 0x8540d184ff1b1a 0x3456986550f5a)) (q (w 0x18a040c0a9085a 0x354c4174063882e 0x2afa054c76f0eda 0x62e38b814792fa) (w 0x1cbc3e7812f157d 0x28ba106c27b035f 0x54a186c7e10b3e 0x2a40c5820d01de)))))) (q (q (q (q (q (w 0xdc006830d026a 0x2a620d808106de 0x18c27e8a410a49 0x2fc30b8655042a) (w 0x17ec00680a909fa 0x381a054c0810caa 0x1b3c143818b83ee 0x1b02106c76d04f6)) (q (w 0x2a1a0c5c18b144e 0x4b416a87b102aa 0x1b5c39b859f00ea 0x340c588030ff2) (w 0x326203ac2870002 0x176c4ad85b51252 0xb540fe8a590b9e 0x35c42cf812d1546))) (q (q (w 0x1ddc3ba87730e4a 0x6ac000820d00ea 0x3401b80a9006a 0xde040841b06de) (w 0x249438d83e10b79 0x7c42cf87b104fe 0x1ffc3bd880b03ee 0x1d4109879880eb)) (q (w 0x1ffc3bd863315c2 0x221a03ac41b006e 0x167c63e8c99121a 0xa8415e82b08153) (w 0x5fe248817e82ab 0xb0c4e28d090a59 0xd7c1f1418b95e6 0xf5c29985750726)))) (q (q (q (w 0xf8c2f98b76841b 0xe4c1ce805506ce 0x2f943a5405587ae 0x82c329421386b6) (w 0x2d9c2df857d1bbe 0x11e42f985ef08f6 0x2862105c35b0c0a 0x131c60041d183a2)) (q (w 0x15f457b880684ff 0x316c3bd827f0736 0xfb45c4849d0f96 0x1cf44848c2b1522) (w 0x18cc24584d10ebe 0x1fa43e58bc30a16 0x108c26386da84ff 0xccc3db835d072a))) (q (q (w 0x1f2c1e388b70216 0x116424e84d10fd2 0x1940968150857b 0x2a4439e83ed072a) (w 0x37422c82bd0f02 0x122c3f487cb0ebe 0x204c5c6869c857b 0x1fa421a82bd04fe)) (q (w 0x10d4521427f8e3a 0xcb608a88e6861b 0x204a1c0c43510e1 0xe4e403838f8eaa) (w 0x11ec00a80cf002d 0x2d3c1da81210902 0x561c084350bca 0x514651856508fd))))) (q (q (q (q (w 0x126a067cdd90d72 0x12046e783b909ee 0x33c2f28145060e 0x12044f080128773) (w 0x195c6ea401386ba 0x116c1dc801308ee 0x33c2ff8603169e 0x28ea1dcc381086a)) (q (w 0x120400b84f7002a 0xe0400783d5019a 0x50c009400f8772 0x4141d0845b060e) (w 0xe0421a814d189a 0x1bf45c4873c8027 0x4c007823b0bfe 0x4c0078109019e))) (q (q (w 0x10d422e8381086a 0x201c59a87fe801f 0x3345e1845f061e 0x5c1028481134e) (w 0x3c25f84b9086a 0x108c659809a8027 0xe542c18c1f005e 0x1ffc1958b77135e)) (q (w 0x2c21a8813163e 0x13ec6ec85e7061a 0x68c0318a91040a 0x12e424e84350016) (w 0x3e009800f097e 0xa92009c5c7092d 0x13f46f940158bd6 0x33e2dc8dd28137)))) (q (q (q (w 0xb4a0cac1950339 0x230a0cec1f50276 0xf4c511420581ba 0x2ddc23185f30a8a) (w 0x1f3c195857f060f 0x220453f845a8703 0xcac2bf86130bd2 0x16741be43a18f9e)) (q (w 0xae446b854d0be6 0xcac2bf83810742 0x77c2a6437d8f9e 0x329c02b43818b06) (w 0xe860e2874880af 0xee63f0879d0edd 0x1fac44086551afd 0xee400687e30eaa))) (q (q (w 0x167c6ed43b98fd2 0x1f8400687e307ab 0x15a1f0c14d0072 0xe41f087cf022e) (w 0x15e15187e1029a 0x1f8c02b8a1f0edd 0x2be43f587e1001a 0x15e3f483b90546)) (q (w 0x2be41dcc7550fd5 0x1f8a1f0c00d0fc6 0xf84151800d0312 0xee21f0c7e90ede) (w 0x15c1f082dd198e 0x15e3f4800d0fc6 0x1fa400687550fc5 0xf8606e89348773))))))) (q (q (q (q (q (q (w 0x77c4f382c905be 0x12a413687e10676 0x1f7c16e8b7d0f7e 0xf42136c7e900ae) (w 0x17dc09542c993e6 0x279c3f081690592 0x45c44683650b02 0x1f8c5be826d0f9e)) (q (w 0x9b63f482dd001a 0x16043f08d0b09c5 0xa5c3f487cf111a 0x243c3df426d84da) (w 0x220413684a916fa 0xee402b87df0fd2 0xb2606e801484db 0x343f185b30c69))) (q (q (w 0xcee02b87df0fd2 0x1c6c0da829d1805 0x19f40c482cf15c6 0x4dc2db89370cce) (w 0xb5461a807300d6 0x104414381f70436 0x1f844d881b58f7e 0x17ec3cf879d06cb)) (q (w 0x343f180570fbe 0xee63f4826d0ede 0x1f8c3cf837d0369 0x15c3ef87e9001a) (w 0x6d6221826d0ede 0x4ac2fb845708bd 0x11424e81b50fc2 0x9b400687e3022e)))) (q (q (q (w 0x26643e740458fd2 0x15c3ef83b9008a 0x343f1879f06ca 0x9b43b780570fbe) (w 0xa8a022c7e90bf6 0x1fa40a680450192 0x1faa022c0570fbe 0x11639880450676)) (q (w 0x12a446184470e89 0x326087816c80af 0x5a20dac11116ed 0xfa136c9f3057e) (w 0x7960f2854b04c2 0xd64659826d0611 0xcac1ca839d0afe 0x10d452d88b91b46))) (q (q (w 0x16bc1d642618016 0x32cc18481e504c2 0xe542f983a906b2 0xcac52d800b1172) (w 0x201c571877a83cb 0xbc41e9854b038a 0x1c42bf8da30be6 0xe742ba81e5086e)) (q (w 0x296c00588b90656 0x7a43308c9484c3 0x12fc1e981650a96 0x17c61b8455098a) (w 0x15d421a836d00b6 0x22e41958395073a 0x1c413083cb0016 0x17cc52d843703ca))))) (q (q (q (q (w 0x3744a7405b9b46 0x2f5402fc3d90b3a 0x794038826100b6 0x10dc2f9832b1b46) (w 0xf1c265405b94b6 0x1fd413a871c83cb 0x94c136c57f04c3 0x5ec0f28bd501ba)) (q (w 0x2c52d843700b6 0x76c1e485ae84a7 0x17cc1958da710d2 0x199440941db80b6) (w 0x7142a5859d15ea 0xfb41cb88071942 0x127403883ef07d6 0x4446d088bf00b2))) (q (q (w 0x17bc2f4832b04a6 0x16c0bd84010be6 0x10d452d84370016 0x7cc3ae417b83b6) (w 0xabc0e381cb0bbe 0x7dc4de42538566 0x11419dc73d0613 0xe642ba877b100e)) (q (w 0xf1c02c807107d6 0x76c0bd82f1022e 0x10dc21a88b900b6 0x16652d832b0016) (w 0x12fc5d18a3d0345 0x21459e832b1c1a 0x1644dd8a5b0d6a 0x5ee2ba8bca80b7)))) (q (q (q (w 0x1c740edcaab1025 0xbc666a85310fea 0x374178871904c1 0x26c432d82f084c3) (w 0x68c5e3848b04c2 0x2ddc16b838507d6 0x1ad402d808502f6 0xcac0da89bb14b6)) (q (w 0x98602c8b3d078e 0xb5c130826d0731 0x16c0428b7701ba 0x6d44dd8a5b0d6a) (w 0xe72130c32b00b2 0x21402d826104da 0xcac16b8a5b0d6a 0x2ddc06e89bb036a))) (q (q (w 0x10dc038405980b2 0x4245ed405b8872 0x116c06e81a08213 0x68619585f316ee) (w 0x18c42ce82491941 0x6860d0832b093a 0x1fa40dac0dd181d 0xcac0d087a708c6)) (q (w 0x68602c86fd00ca 0xe242118b0b0db5 0x17cc3fa88f50722 0x2ddc45f849d0982) (w 0x6840c3810908c6 0x365437e41a18656 0x76a124c06500b2 0x10d41b782bd108a)))))) (q (q (q (q (q (w 0x16437e80cd0fd2 0x2f0c3d381a10e3a 0x307a066c2490fd2 0xbc06686b504fe) (w 0x9243f48bc30f4e 0x68402c86fd06de 0x1640da86fc805f 0x1fd400787e900ca)) (q (w 0x16744fa40cd805e 0x71454b41b58a96 0x108c36d8289036a 0x160c1c488070ef6) (w 0x204c2f988f50aea 0x3345ce808116ee 0x18c02c86fd0656 0xbe01787f51c1a))) (q (q (w 0x127402c81730df9 0x68438e843908b6 0xbe195802f07ae 0x2f0c199810b0d69) (w 0x14cc2ba82ea819b 0x4d455f41a1900e 0x160c403877b036b 0x18c3f48055041a)) (q (w 0xcac0058e0d001e 0x118a0edc0590dfa 0x1e9c3f4832b122a 0xc02106c0590dfa) (w 0x134c60a8517081a 0x86c03781f70a22 0x6841438d8703ee 0x83424e880b0656)))) (q (q (q (w 0x16437e81db0fea 0x7dc70d847a8343 0x5ec38e8807057a 0x2f0c066818706ba) (w 0xcac1b781a10fd2 0x1fd401780590dfa 0x23da0bdc20d03b6 0x1dec2c1838107a6)) (q (w 0xbc195820d02f6 0x47c36387b682f7 0x95c15883fd014e 0x17d41e985af0ab6) (w 0x160c0ef83811b4e 0xb8a053c02f0656 0x29c0bdc17b00b2 0x16406e87f2814f))) (q (q (w 0x68605387a70fd2 0x11840bd81df1b4d 0x29e053832b0342 0xf42a5859d129d) (w 0x17c02d83590d6a 0x2f542f9843901ba 0x160c1ca80a7167a 0x1fd47068063073a)) (q (w 0x1c7201ec32b005e 0xf424e84c102e6 0x29c02c86fd0fea 0x16412886fc807b) (w 0xf202fc03d014e 0x102c18687e919d2 0x17e24e805f0e3a 0x5ce18e89271b49))))) (q (q (q (q (w 0xe620bdc42f0905 0xcac66187e906aa 0x204c24e803d005e 0xe4a017c40b00be) (w 0xbe02f802f0aea 0x204c0178aab0e39 0xb02017c03d00be 0x22b4234403d82e6)) (q (w 0x17e26c85b50696 0x1dea017c02f0419 0x76e3b881a184b6 0x83627484f1096d) (w 0x92621a8111179d 0x7ea0f1c1e30561 0x1a8458082f9004a 0x13040ae82ef0e4a))) (q (q (w 0x282c1008aef0992 0x2be432a86e30172 0xec5ab84fd037a 0x17fc21a87410efa) (w 0x1dec0148771001e 0x282c24e88490053 0xa45cd877b0e82 0x1dbc029876a8053)) (q (w 0x18c29240538052 0x1dbc42082908173 0x6f63bd85fb0052 0x1b9402980250101) (w 0x1dbc4e1877d037a 0x1dc2012c7250052 0x1dec012802984b6 0x2ab45e68c9c804b)))) (q (q (q (w 0x180c3c48525181a 0x6f62a7805389fa 0x6f4128c6550ef5 0x6843b88af70efa) (w 0x98607a8076837b 0x943b680ff0ef5 0x335440a876a84db 0x10ac3bd85fb0caa)) (q (w 0x6843b881bd0ede 0x943b68af70efa 0x9fe006877a837b 0x1dd2158c41112d5) (w 0x2b3a0dec1bd04fe 0x14cc61080630ce2 0xaf61ad86050aea 0xdaa023c697008d))) (q (q (w 0xb062ff80c10e46 0x11e42928bcd1bc1 0x195402942eb8bde 0x1dc413c877d04fe) (w 0x1daa029c77b0342 0x195466a827f84da 0x96c3b8876f0bf6 0x1df212dc0530ef6)) (q (w 0x14c3b7825b196e 0x9bc3b64053837a 0x26c3b741bd804a 0x37e4298826d193a) (w 0x6f43be85fb0caa 0x32720dec00d0ed6 0x19543c48df90136 0xb0212dc5ff001a)))))))) (q (q (q (q (q (q (w 0x1dba137c00d0766 0x943b680ff81fe 0x13f4424877c8583 0xb06029849d0582) (w 0xbbe0128a770ed9 0xbbc37287a105e9 0x1c1439280250eda 0x943b680ff0a42)) (q (w 0x14c16081bd0ed6 0x26a07fc77b0ed6 0x130c25d8c9d04a2 0x9e43be81a900a6) (w 0x1dac07f826d0ede 0x1df46278724837b 0x1dd440e876e84db 0x6f4372877b001a))) (q (q (w 0x9e6012876d0ed6 0x96a160c7550ef9 0x343ba82c10196 0x1b943bd827909f6) (w 0x12ec64e876b037a 0x76c02980ff0986 0xef407988fe8197 0xefa07fc4490896)) (q (w 0x246c3ba41bd8afe 0x15fc01d8619001a 0x96e0d0877b0196 0x127429b842b0781) (w 0x139430c836f00a6 0x15fc01d825b09d6 0x943b6877b0196 0xaf413b425b8342)))) (q (q (q (w 0x6843b8825b0ede 0x15fc5d042798196 0x9e43be82e3057b 0x9e606581a10ee2) (w 0x14c26184bb1939 0x1dea160c1a10ee2 0x96c3b7827918be 0x31ac66a42798196)) (q (w 0x96c3b785ff18be 0x1dec13c81a10196 0x1a7c1978be485c7 0x2a4420b84810282) (w 0xb8c26184bb0582 0x96c3b78279114a 0x14c06581a10ee2 0x182c3bd40538e82))) (q (q (w 0x50434f89c70197 0x13ec5d28af31c0a 0x327454884170902 0x943a084c30976) (w 0x1dea12dc1a900a6 0x13dc293837f0182 0x3084060817084f3 0x1dec3aa803a8183)) (q (w 0x1dd413c80c1070a 0x327427b8c210a4e 0x50434f808f16d6 0x96c5b6850b00a6) (w 0x1df201dcb210352 0x1a7c0018e1904ee 0xee0d4803b06c6 0x21453880cb1599))))) (q (q (q (q (w 0x70c01d800706ba 0x14c01281a904b6 0x63403a403b83b6 0x82c7028587006a) (w 0x130c25d82091522 0xec02980250e82 0x944292403b89fa 0x25fa01dc4fd0076)) (q (w 0xec20084211ae2 0x1dec01480530ee6 0x1dcc24e8b1e8053 0x7543ba403b80a6) (w 0x35c43bd8767001a 0x31f43d88b9b0c12 0x943b68b1f1252 0x1dcc2cf81a10ee2))) (q (q (w 0xa43be861900a6 0xa6014877d0076 0x1db201dc689008d 0x1dac3b9802507aa) (w 0xa4029800d0eea 0x9fc3b740298ef6 0x85405c40478052 0xdc01a8655031a)) (q (w 0x10ac268826d00eb 0x1dbc02980470ef6 0x534012876d0052 0x1df448a8036810b) (w 0x14c0a6808515ee 0x1dbc3bd800d0eea 0x1df2042c0470052 0x1b940d48035037e)))) (q (q (q (w 0x343ba8047010a 0x11e014876f0ef6 0x1dbc023811d0ee1 0xa6012876d0052) (w 0x12cc21580ef0895 0x14c6778772808f 0xa438280250eda 0x1e040068c92804b)) (q (w 0x50c43987ca8053 0x21630d824080a7 0x30ba05cc0791c25 0xa6c0e5825311e6) (w 0xabc15985df0532 0x49c098865c8183 0x15a4672856c8197 0x4761ad8dbc81df))) (q (q (w 0x92093c2350049 0x10c152413183be 0x50c3db41038206 0x29a407341718282) (w 0x346c01240e7957a 0x5b401886b4831b 0x20c0124031962a 0x340a08b0e8107)) (q (w 0x30606e80c08343 0xe601c879d0049 0x28420dfcdeb0051 0x8c401241c38222) (w 0x77e00186b483b7 0x1f8a013c0271b65 0x31540ca4231801a 0x28e11e82930146)))))) (q (q (q (w 0x68a0c7c18f1001 0x2aa0cac5010a06 0x5c0384235890e 0x1c632a8214802f) (w 0xfda10ac00d18c1 0x180c06b4241834e 0x82e281820a81af 0x802128c00d1781)) (q (w 0x2c08d4201801e 0x94e2c785bc8237 0x124a12dc00d1509 0x2c1f140d381a6) (w 0x9de17f834884db 0x362008c1ab0021 0x180407740d98b76 0x9e630083dc81df))) (w 0xbaa0cdc00f0335 0xb74012427f8bca 0x92159c6150537 0x28f851e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1040449724912705683),(2,207993875794555023565875363844),(5,163),(6,2040039),(7,123709488275657),(8,9445881507354093265041),(9,9371986446866886279369),(10,1112490274037334068),(11,119860929085644),(12,77380661420849021262217415),(15,1677901829),(18,1376296),(19,25388807397082652425232390),(20,119860593524838),(23,136354811519177),(24,6789145001034830217362),(26,9408960997607634895005),(27,77078208505925740832948372),(28,9187491914153684541464),(29,17614339972784909714679224528248799298),(30,32040113279987427804782617),(33,12013690932),(34,14362550358),(35,47834460299289),(36,69826102337565),(38,123151745073177),(41,9150584977884982599752),(42,574473397090839219710280876084),(43,1044961014141591605),(44,125908377215129),(45,117112150016204),(47,56631359103055),(49,123709689569481),(51,53332421566544),(56,140204444491995),(58,631424684080543680451673563288),(59,40133852299281),(64,9408852904619508170900),(65,84121834545192),(66,745557),(74,532374972757682964120619630737),(77,9445881507353758130336),(79,2069021205924941992424633714917380),(81,52291945363584463420923956),(83,1117018615965098036),(84,262473816841743697254610747436),(85,6510329947),(86,5838905369),(92,40134926188561),(95,5192928283521803732420907654348956),(96,368938172041621187837475258409),(100,6789122481387425824820),(101,1751936540608749572),(102,8449577176790337634356),(103,21103746043022943475584850774758309892),(104,136901614182452),(105,9076816018191837995155),(106,136903425777748),(107,1148544363515273416),(108,4685972954210288287802),(109,968358592548855860),(111,982955524242563334849348149269),(115,2150163224646414419119116885475332),(119,631419546256495281921452195974),(124,123153825923159),(126,9187446908949172985908),(127,17614299412918671678784970247237074969),(129,828752501658509364),(131,86321663098932),(132,1031441426146369683),(133,117107988783156),(134,64986551926767705566363784),(135,86321931657268),(137,84122639835188),(139,117108257234996),(140,900803498021822502),(141,1040453574142926980),(142,9408879932815282159817),(143,117107988668468),(144,5756068780064155664437),(147,8560118009300698333224),(149,6789203541229560438836),(152,125905154768936),(163,117654656720921),(164,572012684523585577),(165,119988581118653421326614549),(170,842263300809064500),(173,53332421566534),(175,10134282281),(176,119988581118653421326581765),(177,68008866462291280396353588),(183,125354795302940),(184,1117010915356762244),(185,15089828501749435277337),(187,83018967040070),(189,32040334685963855008620569),(190,7382630441),(191,121508518396059),(192,954842292618428489),(194,116554742865950),(195,117108525670452),(196,6912647209),(197,77380403053824954267336861),(198,1121531562514907176),(199,1144040764491153476),(200,40134926082070),(202,140202699579596),(203,120960709206069),(205,631424684080543676604188213380),(206,27490542411783),(208,1121514518138265747),(209,14631420108),(210,125359358705737),(215,7896161283299176947737),(216,1008923970718048281),(218,56630687637529),(219,144296340689158281091032394228289358675972),(220,109955994927129),(221,1013428127953821749),(222,9187509991233014669364),(223,69219305189672520399831142),(224,463910897015136281),(225,8301994201055870820505),(230,116553870123033),(232,56631627259949),(234,267426181756996974043675885612),(235,7674552683927042113669),(236,95119098552372),(237,8560118003803140194344),(238,92919806599220),(239,8523364146484884848772),(241,8449455560357066211380),(242,1008927827197304988),(243,125905155432500),(244,774711505958502453),(245,1026915284316102788),(246,1144030862040801305),(249,56631425884201),(252,1148624504629470212149619983843289499711979528),(253,348491517859468723165075478459613761929268),(256,77380439947316950917095584),(258,9999974453),(260,123709890871453),(261,1148544913002586313),(262,21103644606216729521894477578664927260),(263,126455515504774),(265,8523364150336397279385),(266,9187478466036428816584),(268,88255274414892394825711620),(271,8449599697538193727694),(272,74357498236005667703390343),(273,2150190459327278751536607739977749),(274,12913288357932668928030),(280,136903559790678),(282,794715),(283,900776556631875651),(285,1013428127953821748),(287,125358553399380),(288,707149264204210309),(289,1008922871206420505),(290,963886874261626905),(291,8560302679977648242821),(292,1013428127953821849),(293,102266259734690),(294,684593876161511445),(295,6577340475),(296,9445881521099935301838),(297,38085258954455229361668140),(300,8744747570827816501301),(301,9408965504507341160638),(303,70126147164345635039248436),(304,382846104057880593),(306,5369094183),(307,51682885574663),(308,126455716831366),(309,4706088549381926692653258597531780),(310,70126147164364874680680500),(311,1121520016971981000),(313,9445746396616157536401),(314,53329870954516),(315,262470492258846274375459053572),(316,5172633488774476053746941877870742),(317,14227914836),(318,224857241894961),(319,5192918373956085552022920720212168),(320,5369077801),(321,1148541614467227795),(327,97318390079528),(328,9408961009154117541940),(329,103915459944500),(333,136901614051368),(336,12550823988),(337,136901614051380),(338,828760198978109492),(339,10537345173),(340,1040457421494190213),(344,53332622876745),(345,1153058409375014952),(346,103916265431092),(347,846777896022474804),(348,101715899752500),(349,139649050722388),(350,1148554809546907849),(351,136351858360373),(353,1117016417478754461),(354,8449455563653923258420),(355,103916332482613),(356,1112490274036547605),(357,851275997957562420),(358,1121531562715979828),(363,959382182505422900),(364,968391031027605556),(365,1022420481855488052),(367,1022418281489924148),(368,1026937826451808308),(372,959382182840803380),(374,990910129816969268),(377,7268863942936511954996),(378,1153058408234164276),(379,689132665597231156),(381,574471886228703599404045074567),(382,8117346605888185802900),(384,262474421489161483201370275844),(385,32039670540121858879045636),(386,12685008949),(387,75264192591702293504098452),(388,56630687637535),(389,950348591616016516),(390,1148536116775346377),(395,382851053202612229),(397,70126147164364328817721476),(399,17614238568163926933941131653383815172),(400,11953940561512800755716),(401,97926681115946059326627910),(406,1031445275242340485),(409,968391031362986036),(410,990910129816936500),(412,954875284611965060),(413,136346354769961),(414,66498779337645338905329716),(416,9187523500929902125108),(417,17614360275002762773138871416682561580),(419,963880281621405720),(422,8301863579623307223176),(423,274848683283127074027672223748),(424,70126220915305778919956615),(425,7932928701997742448692),(427,6789122479187865673780),(435,7859209280796557885492),(436,1112492474402897972),(441,702645110458195989),(442,1108007568822427783),(444,1112492474402766900),(451,4685801187111571103467229456957588),(453,702645114753835061),(454,47831507476497),(455,17047683175),(464,1031441425810751525),(465,2080579592),(466,611612505554079163135789662260),(467,15053020595190753755202),(469,8560320698774203703348),(471,69825498677279),(472,932334193106534532),(474,5756068781163868618805),(475,572013784102264905),(479,1121523864993734708),(482,7859159753297231028276),(486,120410818715796),(488,68916630976875146406559796),(490,56631627522121),(491,117111142899764),(495,1148554259522642124),(496,9999974485),(498,1013430326977044532),(499,314473646127099945392965894188),(500,477405752508727300),(504,7637744768020833730696),(505,950360687451996212),(508,7933005276386017091636),(509,53332622934089),(510,959370085729984564),(511,990909030104014900),(513,53331616145439),(514,4990062091780815136696132941717512),(516,6510190665),(517,121510330744989),(519,10201784453),(531,136354744410260),(544,9150274191577006022788),(547,8560320621249774919701),(550,1117016417478811854),(563,436896997510029337),(570,122602056810576),(573,122060220711062),(580,2150173130585244568318257590927387),(582,126455515504777),(587,1071983720276877513),(595,123314344747336099095494722),(625,14295400549),(634,2555846082063747991168796903096350),(647,53332622925904),(650,74356870952060642312658969),(655,1220661),(666,990910129816969369),(671,1026875697132175447),(672,47833655091225),(680,463914746849337383),(685,15906472125),(686,32038969419713175794016260),(689,47834460495901),(714,126452360855639),(715,3959857188),(716,75263823593770421912248452),(727,15906472108),(739,9372022475663905243337),(740,66498484090639526938181777),(745,6375989296),(771,67103426737414140121596054),(772,8302034753246343700625),(775,1153058410314539060),(789,2474721398733659951458205332521004),(807,1153061708313116862),(808,454910296507981849),(815,47834259308569),(817,328789163828887577),(819,1823994134176776196),(820,1842008532686258180),(822,3350793),(823,70126147164358281033916580),(824,74357498236005668173193351),(829,1013427027301343385),(834,14352044320389790793794),(835,1783483730447679532),(837,1819512527466643500),(839,14832058476),(841,3252549),(846,1148554259388358860),(848,1564845),(849,1941645),(850,463922444504735769),(854,1237045),(858,9798992004),(860,9076811512392852275335),(861,1008886589873487968),(868,1062977070777794597),(869,8560329696078257004680),(876,15906414781),(881,1148541614467752086),(884,609136020754357694537387278470),(893,262463237744544753136515039236),(899,378331507837861912),(901,16643710999),(913,1108009218089869447),(915,6510215197),(925,1144000075715674197),(929,56629546786838),(930,6510256196),(938,1040487),(939,32039227741685301851136022),(944,1144040757645352982),(960,136354073264332),(961,9408969982263881269300),(965,117108525670534),(969,5172559208745083154613084496306308),(970,140202431144086),(972,827428),(974,6778429481),(976,5704687645),(978,5838880799),(979,1031445275377049801),(980,1148541615004549255),(982,1013427027905683604),(983,959382182504964176),(984,884795),(996,1040492),(1011,5838675975),(1022,1031445275242373253),(1026,1368086),(1030,6510272543),(1032,1787976885251268612),(1034,463922444504809545),(1035,1040478),(1037,14647043593583743614985),(1039,9371959420870940672028),(1040,64987179224154252015452292),(1042,5704687641),(1044,46732801155094),(1045,8523620383),(1047,5838675988),(1048,8523825255),(1050,66498963579883003948712076),(1051,6778748950),(1052,8523595798),(1055,434198),(1056,5838905375),(1057,50583374045204),(1058,1148539965200285846),(1059,8188076061),(1060,1040476),(1063,572004986935042070),(1069,116558702321757),(1071,8486457093106046279701),(1074,101715093651496),(1075,8301719449588602568728),(1077,1040457422434017446),(1083,9408852905719019782279),(1084,833251703238492188),(1092,140754200223928),(1096,7933005284632488460420),(1097,136904768676024),(1098,120960709206164),(1100,827484),(1101,1044947826982305928),(1102,959379434061930643),(1104,139653278580828),(1105,4564091872093458728512109260570781),(1106,8449622213886123122823),(1112,9224371956933029240979),(1114,434196),(1115,3557007385),(1117,9076816019291618295955),(1118,753686),(1121,6174449684),(1123,1044949476249731081),(1127,9187433413538822389784),(1128,434214),(1129,70126147164364328548991125),(1133,10201260055),(1134,900803498021822473),(1135,900767759061950487),(1136,684600476050317336),(1137,6778593297),(1142,69825297031188),(1143,7248552027),(1144,53331213451272),(1145,2150190453584585897409895756611588),(1148,53332622835789),(1150,434212),(1151,262473514794756239832910438404),(1155,463926291520200745),(1157,14647012049144898576388),(1159,6510313545),(1160,6510256201),(1161,123160135065756),(1162,9999933465),(1163,75323056660550),(1167,1148555905367113890),(1169,53331213467656),(1170,7382802473),(1172,999469),(1173,47830836387848),(1174,999525),(1175,9371617095063800545304),(1176,6510329873),(1178,6174711828),(1179,1787965337157812228),(1181,6778798148),(1182,55531847458889),(1183,125357748232264),(1185,884758),(1188,827414),(1192,50583239565337),(1194,46732801204249),(1195,53331213467716),(1200,14610298737421724516418),(1202,46734747344916),(1206,8117414155484079988869),(1207,2550390809),(1208,454910296507785241),(1209,1044961022799651012),(1210,40134926188569),(1215,6778650672),(1218,95668787273862),(1221,5839044630),(1224,6510157853),(1225,1108007568553975958),(1228,6778789973),(1233,631419243840446821342454792354),(1234,118211795779732),(1235,1040455223410835663),(1236,1108009218089869510),(1238,900799093062967305),(1240,1121531562515046584),(1241,8187977757),(1242,8523522077),(1243,8412674679794329354372),(1246,5838782495),(1249,8523538463),(1251,7416419867934143488133),(1255,1035945576267300947),(1256,463918595878494230),(1257,33551491928950896100589612),(1261,887253111956381721),(1266,1148541614467629206),(1268,56630687973383),(1269,12685009052),(1270,1121518367436087494),(1272,1148541614467727510),(1273,14362534021),(1275,77681785940469776760602760),(1281,1040494),(1282,1002763471860651042048936787999),(1283,140754200363223),(1284,6510329885),(1285,9187478468785342161058),(1289,16643203095),(1292,6913040420),(1293,6510256205),(1294,50583374045252),(1296,53332421550111),(1297,9187509990133704761492),(1298,876592),(1299,56627600547865),(1300,16643711029),(1301,204819),(1302,2150158272886700134584117446828057),(1304,2080579604),(1305,60479649685545),(1307,136347965464671),(1308,56631426072617),(1313,1148536116574019785),(1315,56628204609558),(1317,454916893577650201),(1320,50581092057133),(1323,7181443145),(1324,3355697177),(1326,6510256208),(1327,107),(1328,1040485),(1329,55531847458852),(1330,53328394559513),(1331,876636),(1332,753723),(1333,16644866140),(1342,7248584772),(1343,1810559),(1344,22542538678277),(1351,8265123246852728389780),(1352,8043748802220925706402),(1353,6510329941),(1357,141304291631265),(1358,9076798001593969737874),(1360,68916815457832183499653268),(1361,483350),(1362,6510329929),(1365,8523620381),(1374,753709),(1375,6912548886),(1376,53331616145476),(1379,6778789917),(1381,8560257638483815964807),(1385,15436906723),(1386,1044949476249747589),(1389,56628070391816),(1390,55531914502217),(1392,16643309593),(1393,6912548900),(1394,136345951641625),(1395,6912622639),(1396,53331683303455),(1397,140202431144134),(1403,8523669598),(1404,140204444491960),(1408,101716101103669),(1409,6789122479188067098757),(1412,53332488675359),(1413,6510313489),(1414,609136020496080754009288392838),(1416,7932928701997742358663),(1418,828750302635262087),(1425,53332153073695),(1429,1108003720128938134),(1430,3800466176181677580310),(1434,6913040452),(1436,120960709206212),(1439,59380540940324),(1440,6510305367),(1441,753741),(1442,794701),(1443,1237042),(1444,1013422626637553797),(1447,120960574963845),(1450,40134926172177),(1451,1148541614467727495),(1456,8449626711438101291172),(1458,990909029500035205),(1459,9408884439714182586569),(1460,53332018872340),(1461,8301958159064376705157),(1464,7379368705414207340568),(1467,1031441426750709908),(1469,9408884439714182652111),(1471,9445746393866841620625),(1472,1108003719927685270),(1476,3557023769),(1478,117112082899092),(1479,9408960992110882447510),(1480,1026906480504545308),(1482,15089819494550180372486),(1486,1031448024021835924),(1487,136345281011782),(1488,140204444549345),(1491,1121518367436087431),(1492,6308945945),(1502,463918596079820822),(1505,1031442526463664276),(1512,436896997912944662),(1516,120960574529683),(1520,9408852908469007302810),(1523,1148554809748234424),(1526,53332153114644),(1530,32040113279987425455685636),(1532,1153045214430617760),(1533,53332018634772),(1534,9445881507354093740192),(1539,463918595274121235),(1542,1153061706769506511),(1544,9371914347487110922366),(1550,122060220457095),(1552,1040455223679312073),(1553,5704671261),(1555,46733204037657),(1556,1116979029519540358),(1562,60479649685552),(1564,1008926177124515936),(1565,7248404528),(1570,8191322730618124664967),(1572,119687567288493311217205314),(1573,262470492295739760873408970758),(1576,995412629462950021),(1577,9076870068535266394247),(1579,4021795574920528740398),(1580,828750302635253896),(1581,8412152194057900466201),(1582,139653278392420),(1583,1121522215726686392),(1586,1153058409174081720),(1587,29140078370836),(1588,14610298739071461736514),(1589,9482747951909220589664),(1590,56629546786854),(1592,53332153016351),(1593,8486204919017993052181),(1595,97318457409577),(1596,2231327530822287311265727915565060),(1598,7248502869),(1602,69825901232169),(1603,14966071376),(1605,69825498636361),(1606,69825901371479),(1608,140204444549304),(1611,7248552021),(1612,262471398990104467996261335084),(1613,1044961020786016348),(1615,59243416400319521383055493),(1616,6174449700),(1617,1108009218089869462),(1618,55616233072567010814296080),(1625,7859245309593845407878),(1626,6913015855),(1631,1035883995898568791),(1632,76775866388575340004229286),(1636,702645110458007573),(1637,8301958181607116439685),(1641,70126184003803232857030790),(1642,1153058410315161801),(1643,1117016417277452433),(1645,6778691657),(1646,136352864444501),(1649,17249009791),(1651,1143993478645850185),(1653,136345952116821),(1654,136354474942549),(1655,6778691613),(1656,136349911654485),(1657,1144024266179592293),(1658,139654620438613),(1659,16643407897),(1660,53332153114692),(1661,1112516666678870180),(1662,125357748093000),(1663,1026930672713506888),(1664,1026943873765253192),(1665,900773258164101192),(1667,702645111263666200),(1670,55531847458869),(1672,139646433157173),(1673,1143997876692230197),(1675,20272795989113240088472460942880448518),(1676,51682885648391),(1678,1026943866785931317),(1679,1117003218775326857),(1681,83568722616344),(1683,9187509990133503131796),(1686,1008859098928291910),(1695,1008859098793811993),(1698,1008928926104912016),(1701,7248453661),(1702,6912548872),(1714,1031444175731146949),(1715,4899151879),(1716,47833654960135),(1721,557140121178904981742852243600),(1725,47832312815641),(1726,7859258815441166639156),(1728,184661330094096401),(1731,463918595072925721),(1732,463918595274252313),(1734,9445746397716005118153),(1739,9445881507353288368288),(1741,572013783833829449),(1742,56631627538511),(1746,15089733919008555704326),(1750,3800421132488487018521),(1751,463922444504342535),(1757,55616233072508736563707913),(1758,1148541614467727558),(1761,1108007568553976006),(1764,120410550632592),(1765,436899746759172127),(1766,32039928803539491454525461),(1772,9076811512392852299977),(1774,9076870067984168173734),(1775,8781690632659889864870),(1783,9187491968584946090036),(1784,8302025743298712567953),(1786,105016045551772),(1787,9187491975184096673876),(1789,3800466176181677662233),(1795,216195324652494865),(1798,1031448024424554697),(1802,123615100264526885496700934),(1803,141303956300000),(1804,1148541614467260563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752872 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x920ecc1d90049 0x161401242c18b02 0xb8e2bb802485bb 0x92175c5830049) (w 0xa3401242ef8afa 0x8a61148024851b 0x92049c0930049 0x2640124097812e)) (q (w 0x23604680248133 0x92043c0870049 0x80c01241dd83ba 0x81e10380248407) (w 0x920f0c1e10049 0x89c01240918122 0x3460688024844f 0x92116c22d0049))) (q (q (w 0x8cc012422b8456 0x9611780248467 0x7aa117c2111309 0x8440f441eb8422) (w 0xbc6108858883d3 0x2c0204ec2110139 0x84415f42ff8422 0xafe2c683e68423)) (q (w 0x7a218ec1310a91 0x9762a2854904ba 0x17fc1a4c29b0c25 0xd5604c83988697) (w 0x18c2138c271045d 0xc021b1c4ad0b56 0x33e432f8a5d077a 0x10ac5b480e301e6)))) (q (q (q (w 0x3440140e39682 0x181c3e543659016 0xdae1d983a90ebe 0x7e21b6c4071b95) (w 0x36b403d8345180e 0x31c02780c283f3 0x1fa467a87da809f 0xdf646f86ec8187)) (q (w 0x1ad21bfc4b90345 0x171c1f7867115aa 0x181424b85750a66 0x2bac61c438186b6) (w 0xccc1eb86ba870b 0xe466288b648713 0xe4457584bd0f25 0xb041a54393861a))) (q (q (w 0x24404386b48697 0x11fc44d843d010f 0x3459a87ee8123 0x116c1878d650fda) (w 0x35c5c78c39098a 0x1ab41cbc435001a 0x14dc20789b68753 0x10d41d48187072e)) (q (w 0xeb603d8d4c872f 0xeb406882c11125 0x1bcc3f783970fda 0x1fd400683a90f82) (w 0x2584408883e872f 0x18c430d85a30753 0xc3c1d043b38c5e 0xdde03c837716aa))))) (q (q (q (q (w 0xe86262833108c5 0x17ec3068c6b0c25 0x1fe03f86b48773 0xef600681890fdd) (w 0xd221e0c1f718d9 0xee21e3c2c10bf6 0x45a1e4c7f505ba 0x2a3c1e5c0dd116a)) (q (w 0xf4e006843501ae 0x1f7c420811709c5 0xee416087ed07a6 0x2caa1dcc3c90fea) (w 0x7941ca43c9961a 0x2bac61c832508b6 0x22ea0f2c30d086a 0x10c547835b15a6))) (q (q (w 0xcf44488367019a 0x1d4c17481e506ba 0xe120f2c4350c06 0xe0e18683250706) (w 0x1461ae80511655 0x180c0f283830712 0x186c0e481d483cb 0x24b43cc86310f62)) (q (w 0x184a0eac2870b3e 0x25ca1c1c2dd01a2 0x15fc4d880550bce 0xcdc4d243858656) (w 0xe00183808713 0xada1cac33705b1 0x184a1e9c11303ba 0x17cc12e43d985ba)))) (q (q (q (w 0xf2621a83c884bb 0xb8402181310549 0xedc3fb42e190ca 0x4441dc8732876f) (w 0x14bc3e083b709c6 0xede3f6800d0fde 0xf1c07cc0f90fed 0x2340b643b7876e)) (q (w 0xedc69687d08773 0x343f787c1068a 0x49c13481da876f 0x184c2fd80f884d3) (w 0x3e61db82dd0536 0x1fbc07c83090e65 0xede3fa80f9801a 0x168c2cb8e15074d))) (q (q (w 0x40c35a43dd98ae 0x89e041808d044e 0x8721f1c12f1051 0x116a1f3c06f0396) (w 0x9762bf832b04ba 0x180c27e8b570dd1 0x10d46e1864f07ea 0x2e341bf43eb89fa)) (q (w 0x1ad21bfc36708ba 0x1f7a1f6c083011a 0x9f41d343ef876e 0x312c01088f084fb) (w 0xfde24f84a70cd2 0x68a20bc28f0455 0x13c06280a5015e 0x107c20c81a2809f)))))) (q (q (q (q (q (w 0x1b02027c04f015f 0x316441040c58356 0x101c574441b938e 0x108e1978c9e883f) (w 0x6ac1cd84bb1145 0x2c21080970c12 0x2145a189608843 0x6a4064442d98d2)) (q (w 0x10be04c88650193 0x1860ed806104d1 0x5aa219c3ef0de5 0xcbc0ef443787da) (w 0x81c1ad82ef06aa 0x78415441df90d6 0x82c44d81a283c3 0xd6c177809915d6))) (q (q (w 0x10f41a8830a8553 0xd6c08e89e5048e 0xada123c2ef1842 0x152446983cf0ab6) (w 0x14cc17181310a8e 0xd5610386b486a3 0x11ec1e0c33f0781 0x69c2e444398246)) (q (w 0x107c5108a2c887f 0x2c463b441f9436 0x188c4d381a28163 0xa4c0f144518bde) (w 0xa4e16d88d283c7 0x108a162c1070589 0x68a045c1e70116 0x84c08d8aeb0652)))) (q (q (q (w 0x8ba109c35b0416 0x15d429982210b82 0x180c193849710d6 0x53c33c82188443) (w 0x892065ca810196 0xa3c05e414f8ba6 0x370c4d3837e817b 0x2c21a860316ae)) (q (w 0x224444e8a908433 0x2c18683910726 0xee560803a844b 0x8be21a81171719) (w 0xaba147c4111909 0x3439b42db8532 0xd2616e83488653 0x34e0d18ad301a5))) (q (q (w 0x242a0a5c14b02a5 0x25840a5812502c2 0xb8c2a341258806 0xc940ca86588297) (w 0x5862ff82dd0c1a 0x1c1a1bfc49d032d 0x216c25481831712 0xdfc0c2439186fe)) (q (w 0x3841ee41858722 0x17542e9804b04ca 0x2a94491866302b2 0x1ec143841102ae) (w 0x996383872e8097 0x23b21bfc2ff1111 0xe5c3fb439189a2 0x241c3f683910f4e))))) (q (q (q (q (w 0x20021c9c30f0fde 0x35944768809120e 0xe4c27d84f709fa 0xc3c50584d1001a) (w 0x2c44a80dd1672 0xe5c1c887f68727 0xe440c743dd82c2 0x13ec27b84fd1aca)) (q (w 0xc3c06e839307ba 0x345058b39112a 0x9fc128418f8016 0x1494031827f981a) (w 0xe4632a807109fa 0x9ec3e887550fba 0x2ff20c7c00d031e 0x1d543ee83938caa))) (q (q (w 0x14d413d87d10352 0x63e0c2849d031e 0x6140c78d3f0de5 0xef41a58d1c87bb) (w 0xef60c7818507ba 0x1f2416d85a5057d 0xafe3d586f701ea 0xb6e30c800d0312)) (q (w 0x31e21eec79d0ff1 0x309c63382af13a6 0x1ee4407828707ce 0x9fc29242af81ea) (w 0x195403884fd057a 0xabc37f427f801a 0x1f0c13086f4855f 0x4403a879d0daa)))) (q (q (q (w 0xabc32a84fd04fe 0x202413f83dc84c3 0x3424e82db04c2 0xef40c784b10946) (w 0x7d42228d1684c3 0x1e7414b88d1116a 0x7d600086190312 0x7d41c981891011)) (q (w 0x3424e82610352 0xafa0fac3bd031e 0x98600686190eaa 0x344c13fc00d0721) (w 0x26420d426184c2 0x6841f6810c855f 0x9840d4829b055e 0x128c25883bd03ea))) (q (q (w 0x34a086c49d031e 0xf245c087a7064a 0x2d3c1c583b50242 0x3421a8b39112a) (w 0x1d543ee40d38bfe 0x9ec3e8827f0243 0xdcc45a40d381a6 0x1c5c3aa871e831f)) (q (w 0x34a0fac27f0966 0x4340c2849d031e 0x63e0cb87d081a7 0x13ec27b8d650ff1) (w 0x1f545058b390f3a 0x2c0c7800d0312 0x14741f68b10832f 0x2d3c30881050d6a))))))) (q (q (q (q (q (q (w 0x17fc21a8a0b112a 0x9ea082c00b0536 0x9fc0cb81050242 0x12cc3894121831e) (w 0x434069812103ea 0x34e0c2849d001a 0x1f2431c83c30419 0x18643da880b0e7a)) (q (w 0x2d5c3c5845c821b 0x60c08641219026 0x10d409080d3030a 0x6143fa849d0fb6) (w 0x255439e410d81a6 0x34c37e810d0243 0x13c05086b4821b 0x204a027c1ab07e2))) (q (q (w 0x1fd426884fd102e 0x14a20c7c0d3030a 0x4340d4818f19c6 0x12740c280d30fea) (w 0x30a41088b02832f 0x335c06b87230236 0x180c0d485270c12 0xb46e4883483eb)) (q (w 0x201c0b6811b011e 0x84445a818901ba 0x65c4098e1903ea 0x4340d4818f0a4e) (w 0x12740c280d30fea 0xb1c05980bc805b 0x46c4b680a1060a 0x2f8406b872302f2)))) (q (q (q (w 0x18246f88cd70876 0xfb40d486030a4e 0x1ab40b2408f9c32 0x38641f688b501ba) (w 0xb40cb80a19026 0x34c3fa810d0352 0x202c024402d830a 0x1c7445b86fc8167)) (q (w 0x436069802d017b 0x34c01680b30e39 0x45419684268167 0x12cc3ed86e302e2) (w 0x1c7408680b31026 0x61406987f5005a 0x17fc66a402d893a 0x34e25487d48167))) (q (q (w 0x1f72086c4a90ddd 0x13ec10f41158952 0x2340b8417989ee 0x63e48787ca830b) (w 0x29aa0cbc02d0fea 0x1cf2017c02d005e 0x4843ed41f59462 0x1bf40cb802f0243)) (q (w 0x87e005824a841b 0xb2a125c00b123d 0x2c18542618016 0xafe00583b084ff) (w 0xd9a163c00b1345 0x2c19e42cb8016 0xc16005859885b7 0x282a185c00b1965))))) (q (q (q (q (w 0x2c04a43258016 0x66e005819a812b 0x70a02ac00b00a9 0x2c44841c38016) (w 0xcf60058384865b 0x832005c00b048d 0x1bf405e81210376 0x10440168516817b)) (q (w 0x6ee3d087da8243 0x140c1b5402f805e 0x65c017871c841b 0x6ec5a386e2805f) (w 0x91e01688488377 0xa5c12381bb1025 0xfb2017c71d005e 0x4060b581670202))) (q (q (w 0x2d41d3801d0cd1 0x4dc0cf84d7016e 0xb441b6851303fe 0xa5c145841511a2) (w 0x24411480c6803b 0x25420e80a5055e 0xeec00e86db034e 0xb410687950f02)) (q (w 0x180c1b7880b0f6a 0x1ab405e802f0132 0x135c62b401d8e7a 0xe3c0c4801c8123) (w 0x760cb87f5100e 0x25609d8137126d 0x284052c755100d 0xbc05e801d0352)))) (q (q (q (w 0x740c48806803b 0x6a432b818a803b 0x2d62d884048143 0x65c01782490fb5) (w 0x23c6b940c7817a 0x2dec08d82c31692 0xb8c424881309fa 0x7401687ff0a66)) (q (w 0x65c05e802f0352 0x1bea047c02d1132 0x48c52882d514d2 0x3a414b821102ce) (w 0x23c46180dd01f6 0x202c3da802d018e 0x2f401781970352 0x194c1388dde811f))) (q (q (w 0x13f430285bf06c2 0x1fd46108062818f 0xe6c409873d1056 0x2f417780990552) (w 0x5ae00e808f06b6 0xc51b81490ffd 0x7404780bd1026 0x32820a4c7f502d6)) (q (w 0x16742ba83270d92 0x1e043ce86310ffe 0xb40a4820b15d6 0x5ac00e808f06b6) (w 0x524050802e8293 0x84a017c08f017a 0x3084031802f09fa 0x23c00e80bd0292)))))) (q (q (q (q (q (w 0xbe4a887d0803b 0x1cb2047c2c10c19 0x28609086ed1712 0x374076881f1129) (w 0x196405ec849116a 0x2282090c5ff011e 0x1bfa090c1211092 0x48609081499092)) (q (w 0x5ae1cb88b70e25 0x2e84160840f0335 0x48400e816b0dc6 0x62e00e802d0142) (w 0x62c37986ad0dc5 0x7401680a10242 0x62e4a887d48243 0x1d540cbc9510fb9))) (q (q (w 0x1bfa0c5c00d0316 0xb40c586f70eaa 0x62e090801d001a 0x3d645a80f50399) (w 0x23c0cdc8990de9 0x17fc07a86f30caa 0x7401681210316 0x21243fb41218142)) (q (w 0x5e425f81a28317 0xb405e417989f6 0x6ee4248808817b 0x28401680bd0315) (w 0x65a05ec02d0292 0x2f605e802d1092 0x48405e81890ded 0x1f1205ec01d001a)))) (q (q (q (w 0x1bca0a4c00d0312 0xbc05080bd02d6 0xbe050802d0de6 0x2f4017865506fd) (w 0x692017c01d0242 0xbc00e834b005a 0x854185816c8143 0x41428c8521174e)) (q (w 0xfb414d85ff0c22 0x336c3fc40bd8342 0x2282090c7d5020b 0xd2c00681210eaa) (w 0xb40508af9017a 0x33f4017801d0536 0xbc00e802d0696 0xafc0a18b808143))) (q (q (w 0x62400681ba817b 0x486016801d0142 0x340c4890f0fdd 0x1b8c0ae820082d7) (w 0x26a0aec65509fa 0x185c05f82510352 0x1954444815d0c5e 0x17fc006816b09fa)) (q (w 0x74017802d0242 0x7405081490142 0xb7432c8a06805f 0x1bda04dc01d005e) (w 0x2863aa88b510be 0x3c05081ed0dfd 0xbc00e800d0136 0x27b40b0845a8137))))) (q (q (q (q (w 0x2f0a050c2250816 0x2e8405041218a3e 0x28621a830d05ba 0x48445a80ed02dd) (w 0x2f0c0cd40a18142 0x28605088b501ba 0xdb421640ed81ea 0x93441f80950002)) (q (w 0x1be400088b501f6 0x1bbc16e8ba10de6 0x26c01680ed0142 0xf7204dc01d005e) (w 0x317c050c00d0312 0x10f413f40ed85fe 0xbc076801c81eb 0x17fc1a4409b8136))) (q (q (w 0x1f546e688b481db 0x3b402c81891006 0xbc04d800d0002 0x3b2016c02d003a) (w 0xbc04d802d0142 0x1234093401d803a 0x103c5c7402d845a 0x35c21a89b71542)) (q (w 0x20943de402f801a 0x28641287d48137 0x9da076c9c30e79 0x36940a941218056) (w 0x35a45e883a70293 0x52e299814a82bb 0xdec1d380690291 0x5261a2815b17a2)))) (q (q (q (w 0xe9c40d8da502b1 0xd140ad84d91892 0x58603d892a82b7 0x1cf20b5c297148d) (w 0x224220416f98e2 0x5be0b787ca8113 0xb4445a802711f9 0x1f6a0c5c29704ce)) (q (w 0x28a43f4419799d6 0x35ec389419b803a 0x1c020d2c4330fbe 0x744c8871118e2) (w 0x1c346818a088377 0x6ee00e81bb0f7e 0x6ee0dd801d0349 0x7402288b70de1))) (q (q (w 0x1bdc02c87f8839b 0x1bfc37c804883db 0x80616e82b28093 0x7143ee8d271001) (w 0x1e7406e8ca11556 0x8043d084af1186 0x1266bd86590092 0xcac13a80dd060d)) (q (w 0x2b1c37a420d85ba 0x8361ec829b041a 0x83437783c7047d 0x158c0cd85fb095e) (w 0xc0451c420d9af6 0x168c2c6800d03da 0x1f540f981b68423 0xaac2eb861b0422)))))))) (q (q (q (q (q (q (q (w 0x1634650862f14d2 0x2af43d080e501ee 0x446186310f3a 0x1246bd820d001a) (w 0x66c0e684af0376 0x1c7c2fd83488093 0x39600687170eaa 0x1c3c21584470891)) (q (w 0x15fc02c88b510b6 0x7438880e51722 0x6ec056819b0dbe 0x694024801d0e22) (w 0x1143784049803a 0x3de420873681cb 0x6de3aa81a5801a 0x1b8414d8af90e7d))) (q (q (w 0x3020dbc1b71082 0x30620983770502 0x66c0db81890349 0x7445b80e50092) (w 0x6ee0c481ec836f 0x1c7c36f887915f1 0x743888755015a 0x1240cd800d0e2e)) (q (w 0x62438b4049836e 0x66c0db8049001a 0x116c2f989728093 0x9720dbc32b073a) (w 0xd6420541cd96ca 0x21c0db839919a6 0xb74006832b0212 0x6de00e87308213)))) (q (q (q (w 0x1e7c0db84d70249 0x743df8b450fca 0x2ac0928730836f 0x1f943df8b45036e) (w 0x3692092c01d0f3e 0x66a0dbc82f0fce 0x7ce09284dd0652 0x524094813302b5)) (q (w 0x10445a28a5f0e52 0x7cc26e872d09ba 0x4bc39b4129824a 0x1eac40187c502ba) (w 0x2d14092819b001a 0x2fd2099c1290156 0x20bc07880e11b5e 0x8dc35287c70293))) (q (q (w 0x49609281290266 0x74c59a8cb5063d 0x28640e887b10c62 0x1f8c3f0852f0b3e) (w 0x66c006801d0fca 0x40db83a68253 0x52426c84d3168a 0x4a407b8a5f0267)) (q (w 0x4941b781090002 0x1240cd800d003a 0x3de00e81b10886 0x24dc0ad83630d0d) (w 0x2b9c55180f101c2 0xa5c09a882f1ace 0x1efc11a804a81e3 0x12e00e87e50f3e))))) (q (q (q (q (w 0x127426282051445 0x12c3ce87e1039a 0x12e024819b003a 0x66c00684670f89) (w 0x4960b983a68213 0x4a626984d9168a 0x56e6fd87970f8e 0x17c5a280ab0249)) (q (w 0x37ec3e3879702b6 0x2ae07b804b0212 0x3440187ab0251 0x1fe424e81cc8213) (w 0x34084879d0a22 0xf40bd87288213 0x2ac0848b4514be 0x3dc024819b0096))) (q (q (w 0xa1c3ce81f8807b 0x343f787a30886 0x2454511404b8f82 0x1e743f681cd098a) (w 0xf400e87df0096 0xf60cd804901ee 0x1f0a025c3450645 0x2ae37687cd078e)) (q (w 0x2d1462486930095 0x4055804b8822 0x10a42f140f789b6 0x9f422d861d0532) (w 0x243c2ea830f093a 0x167c29784111276 0x422180f7168a 0x1cb452f84d909a6)))) (q (q (q (w 0x10cc26e819b0652 0x3de01e801d01ca 0x1f2084cb230651 0xdec34a80230cda) (w 0x1ad402089570646 0x104422186f50ffa 0xfb4652402397b2 0x24c401181110536)) (q (w 0x2052011cbd90306 0x24ec187845b0852 0x127425680230a5e 0x42438383fb068a) (w 0x8e22181830822 0x66c01187070e59 0x39422180490306 0x3dc00e803d0866))) (q (q (w 0x184c2fd873e8047 0x136c47080418536 0x39416e843309ba 0x66c00e8023007a) (w 0xb7402086e080fb 0x8c0d2807d15ee 0x66c01e801d01ca 0x110c02481830e0e)) (q (w 0x1e740254023807a 0x1f60068cbe8083 0x60c00687c50316 0x741a340f78886) (w 0x40208aa48213 0x66c0728a5f01ee 0xf400e84330046 0x11aa020c0490886)))))) (q (q (q (q (q (w 0x23e2013cd19004e 0x9c21883a9081a 0x340c45a88fd0396 0x1f0c1d081a307b6) (w 0x1e7400081830082 0x297c0848111079a 0xf400e843301ca 0x9e02480230886)) (q (w 0x6ea020c0590e69 0x3401380230f3a 0x1cc2011c03d0336 0x2b400e80279712) (w 0x348c14d81c2807b 0x66c00e803d01ca 0x198a07bc0230092 0x1b4420980c10aa2))) (q (q (w 0x1d543f586550022 0x1f943f187bf0fc2 0x124260801d0f3e 0xa1c0cd800d0046) (w 0x118a060c0f70f3a 0x104c03b80dd13b6 0x1f140b0873680ef 0x3dc0cd800d0213)) (q (w 0x10040be41258182 0x16cc6cd84d10a4e 0x58403b80c50e7e 0x4436040c58982) (w 0x58403b80c50caa 0x168c24440778982 0x29a43d882e507b6 0x118c4798d650c3a)))) (q (q (q (w 0x72c15580dd01c2 0x46410e8d81038e 0x441be86cd11ba 0x1d543e6865500e2) (w 0x1dc3e387970f86 0xa1c3ce80c1024a 0x142c2218183029a 0x3dc01180490982)) (q (w 0xbf40f440778336 0x35945fc860b0a8e 0x11742f983cd0ffa 0x6243fc40c18982) (w 0x19ec0e182590182 0x130469181110352 0x1dc072800d0f3a 0x8c0cd801d01ee))) (q (q (w 0xd462e40778092 0x3dc0e686f50352 0xdbc01e803903da 0x13040cd800d00ee) (w 0x210a011c0490046 0x1a9203bc42b01be 0x209452f879b0096 0x30600680a10486)) (q (w 0x1e6c3e880f10291 0x28406086510fae 0x91404d819b001a 0xac204dc01d0046) (w 0x343ea87c500fa 0x39421980230336 0x12a03ec01d0136 0x17c342404b8002))))) (q (q (q (q (w 0x143c25683230d22 0xd14000804b07f6 0x1dc624404b8822 0x12a450e88150622) (w 0x452f804b0856 0x1ef46818a928097 0x39421980230096 0x12e03e801d0136)) (q (w 0x19c18c83130751 0x167c2088d9d0a76 0x1ef202fca5f0a5e 0x12c2cf805f192e) (w 0x10cc000802300fa 0x12e00e809b01ca 0x17e069890f0f89 0x2843eb879b0265))) (q (q (w 0x8c00e8245001a 0x1cca033c19b104a 0x91403387d107c6 0x992033c023003a) (w 0x1de01180490306 0x19641e388990ff1 0x1f6254800d0402 0x1e743fc857f00ad)) (q (w 0x15e00686f700fa 0x742198bfb00ed 0x2d14190407d80ce 0x2e5434a8cf91a1a) (w 0x3ec215836f13d2 0x1dc0cd805700fa 0x400e843301ca 0x1bc2025c04b00ce)))) (q (q (q (w 0x9e00e8045004e 0x1bbc14d87551bed 0x8c0cd800d0faa 0x1cda02bc03d0096) (w 0x19e091842b109e 0x19c40483c70209 0x1f140d4829b0202 0x1d54033c00d0dee)) (q (w 0x12c013803d00ae 0x40203bc19b0092 0x348c0d4829b02ee 0x15c03383450856) (w 0x1240258027007a 0xe405540578336 0x66c01e807700ae 0x147c0b640578096))) (q (q (w 0x1bdc0d4829b0132 0x3442033c755001a 0x19c43381a9006a 0x15c1b780ad0072) (w 0x12c024819b004e 0xe60068594804f 0x7401e80e50336 0x6940cd40578eaa)) (q (w 0x19e00e803d01ca 0x205203bc3090e5d 0xc5c40886ab029e 0xc24215828702d6) (w 0x428583090e5a 0x39402b806700ee 0x12c013803d003a 0x365c10440578046))))))) (q (q (q (q (q (q (w 0x460d58011015e 0x19e3e982bd0fb9 0x3ec501813f019d 0x22d441f84b101d2) (w 0x1d5400688031092 0x16d42ac407781aa 0xeca03ec3010752 0x21403e839f0962)) (q (w 0xab445a81cb01d2 0x2024407829703ee 0x19c43381a9006a 0xf400080e500ee) (w 0x9c3ce805706de 0x1240cd800d003a 0x68a00ec04b0046 0x1ae435a402389ee))) (q (q (w 0xe0421e8dd8804f 0x1cb2009c6050026 0x5405e40358082 0x45c098886505c2) (w 0x741ca843500b2 0x74068818c807b 0x15fc02883988083 0x17fc19580cd06ba)) (q (w 0x17fc0204049803a 0x14608f83888097 0x10202bc0b51465 0xa2470340678bf6) (w 0x1ad4245837480ef 0xe5400a81030346 0x45c432803d066a 0x74117801d0262)))) (q (q (q (w 0x8ac02e8168807b 0xcdc12a86b50106 0x40c16b82a105f2 0xadc1f982a50386) (w 0x74098811710ca 0x3834031805480bb 0x7453f833480fb 0x20e37e80ed008a)) (q (w 0xb8c0a586d90a91 0xfba04dc01d0262 0xf402e804502de 0x5c4422403d80b2) (w 0x10d411783950d3a 0xfba02ec01d01ca 0x5f2050c465101a 0x94c3458471140a))) (q (q (w 0x16fc2b88929067e 0x7c440385330c02 0x178414e81ef03ee 0x43d289bd0bb6) (w 0x1e041ed8813027a 0x1f2c0508b9d07ca 0x7408b80591016 0x1e41428ada80b3)) (q (w 0x17402c873c8143 0x1bf4041803d1026 0x16609e8b2c807b 0xf2028c01d00a1) (w 0xa7c67b405d9426 0x54c00f8069000a 0x1f2c000844302ae 0x7401e805d014e))))) (q (q (q (q (w 0x14257818e800b 0x1600e87f5014e 0x314c2b3844d05b5 0x14cc1718605134e) (w 0x18dc2d885b3100e 0x7e00e84350c32 0x48c16d849d1179 0x13f43718b571b86)) (q (w 0x10d400f88130c06 0x1600e87e9000a 0x7e1a281351315 0x29c3e58005007a) (w 0x55a02ec01d100e 0x9b4103802500ca 0xf3c2d783fd04ae 0xb8c0a5809b063a))) (q (q (w 0x4d4098805d0a66 0x1600e8005007a 0x1764c98ca302f1 0x7dc16a80cb02b1) (w 0x19600e807b0002 0x14034c1f715c1 0x1ec02b4083807a 0x14cc30282870822)) (q (w 0x1401e83ad100e 0x743f480a70f96 0x1c8c16589a880af 0x269c22681bf08ba) (w 0x1fd404188070c0a 0x743f4843500ae 0x1ec495873c80af 0x1f2c002803d00ae)))) (q (q (q (w 0x1962002c01d014e 0x14376860f1bde 0x2e9c35a403d803a 0x15e0d0822f032a) (w 0x17fc02886ed007a 0xf600e80050092 0x7437f86590c1d 0x15e00e80568107)) (q (w 0xffc205815f171d 0x74002804b086a 0xc1425784748137 0x29e21a8a8f0dbe) (w 0x1962055c8310ded 0x183c0d0822f004e 0x3431986190156 0x1242ff843500a2))) (q (q (w 0x29a013c01d000a 0x1bdc37984110136 0x3404180d700ae 0xf402485ff00a2) (w 0x1bda013c005004e 0x2e9c35a81a1157e 0x9bc02e81790246 0x17fc024804b004e)) (q (w 0x1400680e500a2 0xf60fb81b8804f 0xebc39b40578f8a 0x7421a83ff093a) (w 0x26c42387168137 0x132032c61900ca 0x194026c7ef03ee 0x124006853700ae)))))) (q (q (q (q (q (w 0xc9202bc0050096 0x15c137817914fe 0xf202bc0050092 0x1fba032c1f712ea) (w 0x10d403287c50a2a 0x92a04dc00d0bfe 0x6435081fb13d6 0x17fc32a83eb0c1a)) (q (w 0x27b41fa800d0476 0xc143b0801d042a 0x9bc02e81790246 0x12c02880570136) (w 0x1400685ff0092 0x151c198855a8033 0x1041b485e719f6 0x1409880d10582))) (q (q (w 0x127464d4049803a 0x17cc5bb845b0572 0x15fc19e805512e6 0x14600e80050656) (w 0xa1c02886630f7d 0x643f1804903ee 0x66002800d004e 0x14195857f00f9)) (q (w 0x1d542ca4027803a 0x15e00c8005001a 0xd202ec1910f89 0x248a01ac6ed0612) (w 0xd141518c711b76 0x1d0a03ec01d0142 0x1f446d409b868a 0xd404d8183030e)))) (q (q (q (w 0x1402480510a6e 0x5a203ec01d0032 0xd1408b82a3122e 0x48c03e8d07003a) (w 0x14dc02880350136 0xd602480050032 0xa8c57c83090e7d 0x1b82028c01d000a)) (q (w 0xd421980510612 0x15c024801908ca 0x1466388736806b 0x1f141518af901f2) (w 0xd40f686f71012 0x64002800d0a6e 0x26a01ac01d00ae 0x17cc3d7405791b6))) (q (q (w 0x15fc02a840112e6 0x1f600e80050656 0xbea050c50d0ba9 0x61c35a8913067e) (w 0x2ddc174845b1b0e 0x9c1eb89730be6 0x14195857f00aa 0xd46c4803d003a)) (q (w 0x17201ec0490032 0x6401a813500fa 0x14006803d0092 0x1fbc013810880ab) (w 0x12400c803500aa 0x16002800d007a 0x6635a808d04d1 0x9e00e88650df9))))) (q (q (q (q (w 0xe6c44d80bb1a89 0x49c0ed8061183a 0xbac04c83f90032 0x74098810303be) (w 0xf648887ca806b 0xd4024c0050fb6 0x1bf428580e5004e 0xcb40a1847e806b)) (q (w 0x2bac01440558d6a 0x201c105822106b6 0x18cc00180a480bb 0x155c1a785548007) (w 0xb3c57185df0042 0x2afc10d813b026e 0x1cf4010c1f7050e 0xdbc001881300ba))) (q (q (w 0x1fa437e80350002 0x7841aa40038092 0x1ac09c8c4a806b 0x26c50e84d909a6) (w 0x12a4215881515b6 0xc00281968093 0x1425487da8007 0x135c47f874480c3)) (q (w 0x1cf42888b4509c2 0x1f6c1b7880b0a6e 0x1840fa80f3000a 0xe00180050fb6) (w 0x17e2030c5f708f9 0x1ae00e83ab01ea 0xf203ec4ab1269 0xe00287db0006)))) (q (q (q (w 0x69c58a83570d69 0xada01ec01d021e 0xa3c1a5408d8526 0x1413d8c8b0f9e) (w 0x2ae02c872e814f 0x29c32c8c650f79 0x29e28580050c66 0x9ec1a580ab01c9)) (q (w 0x233c2fd89b10f7a 0x7400280030dde 0x2e407e86ce815b 0x9ec0fb8c710f9e) (w 0x1c9c387872f003a 0x26c43de8411015a 0x1bbc05387dd0bf6 0x740018005119e))) (q (q (w 0x74002808c814f 0x4dc1fb8516811b 0x85c55f85b50276 0x7dc2088287186a) (w 0x2be01086e0815b 0x6f462f86f701a2 0x741b7800d08ca 0x2c2415186e0816b)) (q (w 0x7425480b501ca 0x319470b89b0816b 0x29c2858001016a 0xe9402040b58006) (w 0x1409880d10582 0x12205dc01d0006 0x2c2439687370e72 0x1f14010872c8093))))))))) (q (q (q (q (q (q (q (q (w 0x244425482870092 0x405a80bb001a 0x232024c0a70006 0x7409880d10582) (w 0x29e010872e811b 0x11941b7800504f6 0x2d600e8c5f01a2 0x22a05dc0210e7d)) (q (w 0x231c10d408b803a 0x10f452181a3064e 0x2b2c083808b0d6a 0x100420384f5090a) (w 0x1b0452e8a931436 0x2c2c14384650e72 0x1c02045c01d0952 0x22c0a68cc900fa))) (q (q (w 0x7dc01087550cb2 0x11942bf836f0a16 0x2d462f80d10166 0x107c39b407d803a) (w 0x34405a807d06ca 0x1f600e800d18be 0x1f74045c5fb1361 0x1f400287cf191a)) (q (w 0xc06880010092 0x12a442440b3803a 0x23c1648b68816b 0x142c3f586590856) (w 0x22c00e80d10262 0x1f406880b3016a 0x7400080030092 0x1f400281ae8117)))) (q (q (q (w 0x12a453380e2811f 0x2cc01087308167 0x1f41b7808b011e 0x22e00080030092) (w 0x144426c80ff14b9 0x1f8c4e780d31682 0x1f404583650faa 0x4002853706de)) (q (w 0x1f60248003001a 0x4b44a185a50ead 0x984131872f0117 0x143de87d7011a) (w 0x1c9c387408f803a 0x43de8411011e 0xc03e80050092 0x2a8c2708090811f))) (q (q (w 0x1cb409689430a22 0x98c25489110002 0x1f4046804904c2 0x24600e808f0006) (w 0xbe415083e10549 0x216c4f5802d04aa 0xb04046808f0122 0xc006813101a2)) (q (w 0x19400e800500fa 0x1f402f804900fa 0xe001800d000a 0xada016c01d0549) (w 0x740c34049803a 0x19600e810a80bf 0x47a03ec01d0225 0x74021408d803a))))) (q (q (q (q (w 0x23e00e82b48087 0x79a048c01d0541 0x7413040b3803a 0x2f600e82cc816b) (w 0xb7a060c01d05b1 0x743c140c5803a 0x33600e8c5a8197 0xbca067c01d05d9)) (q (w 0x7406d40d3803a 0x36e00e82f481ab 0xcd206fc01d0665 0x741a040e1803a) (w 0x3a600e835281c7 0xde2076c01d06d1 0x741d240f1803a 0x3de00e83aa81eb))) (q (q (w 0x8ea07dc01d125d 0x740b140ff803a 0x41600e83be8203 0xf42083c01d0789) (w 0x746be4109803a 0x43e00e8b708217 0x37ba088c01d04bd 0x740954113803a)) (q (w 0x46600e83f2822f 0xff208fc01d07f1 0x741f24125803a 0x4ae00e82f68253) (w 0x183a07ec01d01f9 0x741484133803a 0x4e600e82a2826f 0x6f209fc01d02a9)))) (q (q (q (w 0x7400a4149803a 0x52e00e831c802b 0x4c2068c01d01a1 0x744324131803a) (w 0x28e00e80a2829f 0x7620aac01d03b9 0x740814157803a 0x56600e82268207)) (q (w 0x10ba0adc01d07a5 0x74064415d803a 0x57e00e83828193 0xd420b0c01d03c9) (w 0x741624163803a 0x5be00e821882d7 0x8ba0b9c01d03c5 0x229400c401d803a))) (q (q (w 0x4c40a7810305d6 0x40e2fd81368033 0x1fa0bbc1490fe9 0x1fe15381650482) (w 0x33ea04dc70b0135 0x3d4076c0ed0cde 0x1416080bd0bce 0x46a07ac14f0262)) (q (w 0xa9c4b6843f0046 0x2541f440239be2 0x140a78162812b 0x30e31980c282c7) (w 0x112a0b2c13505a1 0x5e60fe82231932 0x262c07985ab0601 0x13b40bc81530c5a)))))) (q (q (q (q (q (w 0xa7c215813509ce 0x2a8c5d481650bb6 0x20c43f740f3826a 0xc30c87f5001a) (w 0x29602580a482a7 0x330414a81ef059d 0xf3c2d782390222 0xb8c46985470296)) (q (w 0x29429986050026 0x54c31980050262 0x1bb408987ca814b 0x24a406c862a8223) (w 0x7c441c85b909d2 0x4b416a8aa30c6e 0x1bdc39b814b8c32 0x440387c50292))) (q (q (w 0x20c4002827b06ca 0x1f2a0b2c0a50c32 0x18cc0b2800d0026 0x2d245b0401382a6) (w 0x274019816b018a 0x3f40b68b150062 0xa9c09c81a10352 0xd94000814b0dee)) (q (w 0x26d438b801306de 0x20c4403800504f6 0x1cdc0a98619014a 0x1a3a018c6191062) (w 0x1344274852901b2 0x27630c8a03102e 0x6a45bf82c304e5 0x2dc0cf8aa2818b)))) (q (q (q (w 0x1e42098817013a 0x1bf40d480c50db6 0x186441883650296 0x26d438e86330cae) (w 0xc4006873d050e 0x14418827b0026 0x18640a980a50002 0x1042f380ec8027)) (q (w 0xc6175813101a2 0x10600280130185 0x10203cc2310fd1 0x186441880790072) (w 0x2c00c40138026 0x3943e588130dfa 0x54200cc0030fea 0x1a2c111866700da))) (q (q (w 0xb4451585db1252 0x2a8c16a81fd03fe 0x421086db1426 0x13f4175880b0fb6) (w 0x204c0058005100e 0x17cc03540398026 0x21dc4f880610bde 0x10627e860305d6)) (q (w 0x1c74030cc2305a1 0x48c00287db0072 0x1f2c00988130082 0x4c00c80030fea) (w 0x20140ed40198fd2 0x1cf40a78099027a 0x3cc4b740398dfa 0xe4000873d1016))))) (q (q (q (q (w 0x1f6c09887cb05d6 0x92020c019000a 0x22c412b8087006a 0xf7c0d185af0c46) (w 0x15242a382c3064e 0x204c098853316ce 0x88c417403585d6 0xd4020880680d7)) (q (w 0xbac01c80470e3a 0xc00c87f50f96 0x1400987db0262 0x3240c281668033) (w 0xd60a782a70352 0x175c2d18ae70685 0x18c453480850bb6 0xe62598abd1366))) (q (q (w 0x10638e880b100e 0x437e803502c6 0x641b780050fb6 0x1b63f480030fea) (w 0x2164b781fd0115 0x202c043c8070e7a 0x51413c80248117 0x10ec31182570d42)) (q (w 0x16bc00480070066 0x2dec1e7831b0346 0x14cc17185470a92 0xdbc09880010116) (w 0x1b40a687e909fa 0x1fd440980050032 0x2e7a004c0030026 0xdbc0b18807068a)))) (q (q (q (w 0x143ed80090032 0x202c0008086804b 0x7bc16940338dfa 0x1c0b980ef052a) (w 0x15241e783390b5e 0x14cc171854711a6 0x4c4023871d0066 0x119400c836f1026)) (q (w 0x1f6c01286fd026a 0x2600480050026 0x10cc5f380f50dfd 0x34416080030096) (w 0x9604287328033 0x2400180670fed 0x27443e640338026 0x202409a842b0062))) (q (q (w 0x12c5f387eb0fba 0xb0406880190066 0x4c0028009001a 0x17cc1e08dbc8013) (w 0xcbc01f86a30a96 0x347c35a807d0166 0x1f2c02e8e19114a 0x6600480131026)) (q (w 0x2c2011c1ad0045 0x1fc0eb804f0146 0x68c36d84190112 0x6a41538b6b0172) (w 0xa9c0d48c450d6a 0x35c0fb8e1909fa 0x153c020836f0a9e 0x1fd400287db0002))))))) (q (q (q (q (q (q (w 0x4c40980090006 0xf404780228063 0x10ec29385f9084a 0x114406380290412) (w 0x46c0038e190c06 0x14cc5a481a909fa 0x39a003c4fd0236 0x674167844f03e2)) (q (w 0x152c2ed85d9061e 0x4318859d1366 0x1c7439e84b30012 0x46c00d80b3000e) (w 0x13f401888070a66 0x641b7880b1026 0x4c3fa80050fb6 0x1bf43f480090006))) (q (q (w 0x87c0ba8198800f 0x17040b986b5016a 0x15b42b4829506be 0x4f416a81ef05a2) (w 0x15d407b86010e7a 0x8240d482a70a66 0x66299857516ce 0x1c7439e813d00c1)) (q (w 0xcec40380190037 0x1c3ed88130f96 0xc00987f50dfa 0xa0200cc009000a) (w 0x1cc4c583e906e2 0x8e09e8287043a 0x7bc14a8173058d 0x262c4de82d1067e)))) (q (q (q (w 0x4f401181c5027e 0x201c39e85330012 0x1bf400482a70136 0x1c00c88131016) (w 0x1f6c003801b0026 0x1a402e4007800a 0x2400388130f96 0x1ec1d140198026)) (q (w 0x1cf400480190047 0x289c4034019800e 0x27a014c0070012 0x28ac4c5807b00de) (w 0x10ac09a83a30fce 0x1cf4014854f0e7a 0x1c00480190fd2 0x1b4a003c0050fb6))) (q (q (w 0xe405c871301fa 0x1f4400081770f82 0x1fbc0fb87f1000a 0x24003800d0006) (w 0x3451387ee8033 0x643798009000e 0x6600187330006 0x7dc07e80b90db9)) (q (w 0x1c7a014c00d1012 0x52408980290072 0x1f7440786ff1012 0x340098001000a) (w 0xa600380190012 0x1bdc018c439157d 0x4dc00484fd001a 0x1c00c85ff0052))))) (q (q (q (q (w 0x3451388088053 0x2400380290e7e 0xe8c39b40338026 0x3400889ad0062) (w 0xe627e80710caa 0xf63de81c104f5 0x13f400680310f89 0x1c00c8033057a)) (q (w 0x28c439b403f8012 0xfc4ba81f718e6 0xa1c0a6800d007a 0xa401982bd0072) (w 0x1400480070032 0x341848808800b 0x1c07280130e7e 0x44200cc009000a))) (q (q (w 0x4dc66a86f700ae 0x39400c86550bf6 0x3400480030866 0x13200cc005000e) (w 0x64003800d0006 0x25bc39f40038012 0xce40481f70053 0x64003800d0026)) (q (w 0x362439640138012 0xe60fb896f0e62 0xe43e280230e6d 0x17ec66a8019000a) (w 0x2400180130caa 0x26ca001c007001a 0x492002c9650bb2 0x5fc11e82e703d6)))) (q (q (q (w 0x1e00180e101aa 0x26032808d0d69 0x4e04681550059 0x59c5c0819301e1) (w 0x1ad40c983b88033 0x640a1814101a6 0x3841e584350816 0x1cd200cc14f0182)) (q (w 0x17fc0af40238006 0xc9448982148073 0x12bc08586de807b 0x1062fb89b6807f) (w 0xe1a025c28d0465 0x10d400783cb0252 0x5c40b4404f8006 0xf2c4fb80e080af))) (q (q (w 0xc53087fe80bb 0xc3aa87f880c3 0x186030800d14c2 0x10dc0b8807d0771) (w 0x344013406581d2 0x19e00187fe804f 0x53c083815b0081 0x12ac48740418006)) (q (w 0x1b6406873c80d3 0x15e1e580df00ad 0x15c3ed899900cd 0x1fa437e80270132) (w 0x38406b84ca80af 0x1f6a039c01d0032 0x15c3e58073127a 0x204c033854f0a16)))))) (q (q (q (q (q (w 0x15e03087e90dfa 0x1c740078cef0fb5 0x238c3e5407f806a 0x1940d686db00fe) (w 0x1bf43f480570fea 0x33a02bc067004e 0x48c4a140658816 0x16a44a1407f8b3e)) (q (w 0x2260968942810f 0x15c033859f0e7a 0xf2c03f816880af 0x1bf404c802700ce) (w 0x1fc67687da80ff 0x57400d408b80ae 0x15c03f87db0116 0x4f44c5401b8dfa))) (q (q (w 0x6c3e583450e7a 0x2524033401b80ae 0x6e02b801b026a 0x2a8c043806b1379) (w 0x18c3654057826a 0x2446fa40638346 0x1a74065801304b6 0x741e58041136e)) (q (w 0x1fa44098019086a 0x18400186fd004e 0x9ec49e87fe8027 0x6c40382a90f96) (w 0x18437e88130fd2 0xaa428580130006 0x204c3f4801b100e 0x9ea009c0610dfa)))) (q (q (q (w 0x1fd4027803519e2 0x201c3ff86fd0026 0x4e00187e90036 0x1c7200cc30d00c9) (w 0x100c13e401d95ca 0x1ec4477897f0812 0x1f2c39e859f0822 0x407f80190fea)) (q (w 0x1fa440987ff1016 0x20da01ac0610006 0x1ffc39e84a9025a 0x4c01a801b04f6) (w 0x2c66e40418006 0xd413d80410fea 0x6c40388130ffe 0xd603080030fd2))) (q (q (w 0x5bc3e5897104f5 0x743fa84fd0016 0x1fa400980350e3a 0x6c40388130ffe) (w 0x1b4005c00300c2 0x2643d680628027 0x7609483cb05de 0x1b6a01ac0930699)) (q (w 0x743e5803511c6 0x1ffc01386fd0796 0x4c3fa801b100e 0x25243ff401d8006) (w 0xc005801d026a 0x1ffc0ae8cf0803b 0x7413d80130fea 0x337400186fd0036))))) (q (q (q (q (w 0x6c00e827b0ffe 0x4d44a440138006 0xc00587ff0026 0x110c15d80e28017) (w 0xf5407d401380c2 0x2004006880902d2 0x1bfc068810502b2 0x18400580390f9a)) (q (w 0x17432c401b8006 0x9e0648658803b 0x1a43fb803519cd 0x743ee80270e3e) (w 0x1f3400d8c1100fa 0x41406d803902b2 0x200400580d101ca 0x6e00180610dfe))) (q (q (w 0x18437f80fb02d1 0x1cfc08a8b08803b 0x18422181010fee 0x34400e859f0e76) (w 0x6c400800b0dfe 0x2d3a00ec00300c2 0x4cc16e81091536 0x4c0b68119002a)) (q (w 0x3443ee82bb01f6 0x18400186ff0016 0xb744f9826a804f 0x9c2218bbd0f9a) (w 0x34404801d0246 0xc00d84650016 0x264679401b80c2 0x200437f801b0126)))) (q (q (q (w 0x226200dc00300c2 0xa9c3e887d310b6 0x39401c816900e6 0x6c0688af9001a) (w 0x5a200ec0030016 0x2ac3de40278796 0x324416e80270faa 0x2be4006801d01f2)) (q (w 0x76005801b01a2 0x2be4006807301c9 0x9e06885fb07b2 0xc3e180590e69) (w 0x1061e584e2806b 0xd657c80f9006a 0x3e401a80510f89 0x17ec00683d9004e))) (q (q (w 0x2c00d80d115f2 0x1f4c07e8180804f 0x83c20b40358006 0xd44f581b305f2) (w 0x5540b6802d0122 0x1ef435a812b02b6 0x39401c81a10286 0x740138af9001a)) (q (w 0xb600580d10036 0x1600180050e29 0x57c087893f1a95 0xc005801b0bf6) (w 0x374153800507aa 0x1fbc49e87c4806b 0x3741538005006a 0x34457c800d02d2)))))))) (q (q (q (q (q (q (w 0x2c00d85fb02be 0x12a429f4005803a 0x1ef4596872e803b 0x3401687d50fa2) (w 0x17ec0af80d115f2 0x48c013800b0036 0xc6804005800a 0xc48887ec804f)) (q (w 0x34457c802719b6 0x2c00d85fb02be 0x5643094005800a 0x34400d85fb000a) (w 0xbc07240058016 0x1b82013c0030dde 0x3437b802700b2 0x17ec1ec86ed0de6))) (q (q (w 0x2c068801b000a 0x9c02f8d06804f 0x17ec1ec86ed0de6 0x2c068801b0dde) (w 0x2c0688af9000a 0x80c02540278036 0x55c0aa821f0d6a 0x87a016c0910086)) (q (w 0x76c093820304aa 0x244016804904d2 0xb6068800d022e 0x25c01680dd17d9) (w 0x3940868b0b0d7e 0x2be401c82dd0de6 0x9c221800d0dee 0x1bd400580d10036)))) (q (q (q (w 0x1bca016c003000a 0xb4376893d15f2 0x6c00286f5004e 0x16001800b01a2) (w 0x1cfa00dc27d0141 0x184400859f0112 0x1cb2013c0050006 0xc017402d901a)) (q (w 0x1c34532872c805f 0xd60a6802f00be 0x1401a802d0f7d 0x34401385fb07b2) (w 0x2be43e0402d8016 0x3441ec802d006b 0xb600580270bf6 0x1f443e7880d0e5d))) (q (q (w 0xb43de8af90072 0xb600580d1004e 0xbc0468c870609 0x9c208836f029a) (w 0xbe016800b000a 0x1f842cf80890e61 0xbe001802f000a 0x167c551801b121d)) (q (w 0x14bc3528add14ae 0x4d45a08bd10002 0x8c39b8005005a 0xbc406800b001a) (w 0x17e414a8a588037 0xe5c01e863f0e66 0x53456984351112 0xc0068af90bf6))))) (q (q (q (q (w 0xbc00f87de805f 0x3400d8af90fde 0x2c0688027000a 0x1cba00dc02d06de) (w 0x1f4c002859f0112 0x33fa00dc0030036 0xc005801b0072 0x6c00e87e0803f)) (q (w 0x6c00f89990006 0x1fb200ec01b1222 0x184001880117ce 0x1fac02b873e803f) (w 0x4006880f1012 0x7c01c80050036 0x2c068801d05ba 0x15c399402780c2))) (q (q (w 0x2f9c3f787f10fbe 0xe416e801f004e 0x6c00080d1001a 0x6e002800b003a) (w 0x34400d80350f99 0x6e030800b003a 0x203c40480850e7d 0x9200fc061001a)) (q (w 0x7c57c87ef0fe2 0x74068800d0002 0x1600d80050016 0x2cd46ce8121167d) (w 0x363402d400b8b3e 0xc3c1dd845b0f52 0x152005cb350016 0x10d400c80df000e)))) (q (q (q (w 0xc240024007800a 0x7603b80048037 0x157403780eb02a1 0x144b78a59010e) (w 0x1403680cc803f 0x150406640258006 0x332013c003000a 0xb600180051b12)) (q (w 0x1bba017c00d05e1 0x183201ac7db0206 0x342fd865505e2 0x20a01cc0050006) (w 0x1bfc07d8139002a 0x7dc01480610576 0x14409800d1012 0xfc44c401580c2))) (q (q (w 0x6400381610dea 0x1e0018603086a 0x1f2c09c802f0c25 0x1c00280030dda) (w 0x6c39e40078c06 0x30ec1294019900e 0x21c16a81f1124a 0x167c143813d1546)) (q (w 0x1cf4017c00500c2 0x3943ff80190a9e 0x138c39a40198006 0x1fe201ec0030036) (w 0xc01e8737005e 0x3941e58019001a 0x1bdc00d86e08033 0x39400c86fd001a)))))) (q (q (q (q (q (w 0x332003c015000e 0x560028003036a 0x2034012800d0e6e 0xc0028007019a) (w 0x9ec00080a68033 0x1cba012c005000e 0x1c13d80250036 0x200407d84e2800f)) (q (w 0xcea012c00300c2 0x2a017c0050206 0x1b7c318849d094a 0x167c02f80090caa) (w 0x1bd437c80810dfa 0x3c0728025005e 0x2600180070222 0xc1e58103084d))) (q (q (w 0x1bf400686f68017 0x1c01280090016 0x2401a87dc8013 0x132003c061000e) (w 0x1c00c87f5001a 0x30ec13b4009800a 0x12d453e87990056 0x17c38e8631094a)) (q (w 0x202c3ff80810b3e 0x1c0a682871026 0x18400180050012 0x1e40ea87e08017) (w 0x3e0018005001e 0x6600280610065 0x3438b801b0e01 0x6c00f87f8804b)))) (q (q (q (w 0x8a00dc003025e 0x289409a801b1292 0x6401b805f004a 0x4005800d001e) (w 0x24003814d050e 0x1f2a005c003000a 0x2400587cd0072 0x25bc397400980c2)) (q (w 0x1c004827b03ee 0x1844094007800a 0x18400986fe8013 0x1452580068017) (w 0xa1c4bf8066801f 0x1c00287f50822 0xa1c4bf86f48027 0x1bcc00180050822))) (q (q (w 0xbc400585fb017a 0x1c1b78013001a 0x1ffa005c003000a 0x2c00187f5001e) (w 0x1fb40ea87ee801f 0x140068001004e 0x1c005800f0006 0xb405e86ee8017)) (q (w 0x1f4413d87dd0bf6 0x2c3ed800d05e2 0xc002800706de 0x10437e400b80c2) (w 0x1cf2007c7db00ce 0x1c007807b0746 0x754404400f800a 0x18400680391002))))) (w 0xe43dc8003000a 0x3c005800706de 0x2e221800780c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,229),(2,40),(3,84),(4,2081016),(5,213),(6,2040039),(8,9445881507353959047313),(10,6913007641),(11,119860929085644),(14,2550341649),(16,3800416628338969616415),(20,139646432755737),(24,122060219932713),(27,77078208505925740832948372),(29,17614339990117279411864099089780604994),(34,14362550358),(35,47834460299289),(38,1035951066040311833),(41,9150584977884982599752),(48,127),(56,140204444491995),(58,631424684080543680451673563288),(60,14362132566),(67,6778363926),(74,119989798603757339428511748),(84,262473816841743697254610747436),(86,262474421747406891384446459935),(87,45942981561984247608451096),(93,76771438588953572852383785),(95,5192928283521803732420907654348956),(102,1026874047126118425),(114,14362001432),(129,140204444491929),(130,136904768675993),(142,9408879932815282159817),(143,968384433152589977),(156,16711622809),(163,117654656720921),(202,140202699579596),(209,14631420108),(261,1148544913002586313),(295,6577340475),(321,1148541614467227795),(376,1049465172316979241),(385,32039670540121858879045636),(438,53332488609823),(454,47831507476497),(470,56629748113433),(475,123155570753623),(858,9798992004),(925,1144000075715674197),(984,884795),(1030,6510272543),(1170,7382802473),(1200,14610298737421724516418),(1207,2550390809),(1228,6778789973),(1293,6510256205),(1329,55531847458852),(1358,9076798001593969737874),(1361,483350),(1374,753709),(1375,6912548886),(1397,140202431144134),(1412,53332488675359),(1439,59380540940324),(1488,140204444549345),(1552,1040455223679312073),(1565,7248404528),(1598,7248502869),(1637,8301958181607116439685),(1645,6778691657),(1653,136345952116821),(1679,1117003218775326857),(1774,9076870067984168173734),(1804,1148541614467260563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752872 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x31f40e7809512c1 0x167c5318abd06da 0xeec00380050952 0xd6c1058aeb0346) (w 0x1ffc4058021100e 0x143f487cb0f6a 0x1fd4004873d0006 0x3e00387f519d6)) (q (w 0x286c28b849f0075 0x1c2088315015a 0x202c39e8013800a 0x1fd400187ff0f6a) (w 0x1c3fa8ceb001e 0x82c6658016801f 0x5e08e835b1842 0x201c00284fd0061))) (q (q (w 0x14c68f86b5002e 0x5e3e584fd1c32 0x4741ad85b11bb9 0x7bc0fb8807124a) (w 0x1430187ff12de 0x5c37e873d0006 0x2600487cb001e 0xb540f88c3b0151)) (q (w 0x167c1438aa3010e 0x202c09e8005000e 0xc3f487b50ffe 0x2cfc0e480a8801f) (w 0x7dc2aa85b70b6a 0x1c002859f0a5e 0x1cf200bc59f0f62 0xe34002400f801e)))) (q (q (q (w 0x26004800e8033 0xc3ff8cdb000d 0x1ee405d40098012 0x414178836f1012) (w 0x1fdc06686ff001a 0xc030800508ca 0x6a439d400f8012 0x414178859f023e)) (q (w 0x14400800d0272 0x6e0018061000e 0x7dc00d80290dfd 0x184002800d1012) (w 0x1fe2007c009001e 0x1400087350042 0x2664003401b8006 0x7c01887ee803f))) (q (q (w 0x6c0028009001a 0x414178836f08ca 0xc0028009001a 0xc0c12780a88043) (w 0x73c0e485b50b6e 0x2afc59f85550276 0x1ccc2cf852f03ee 0x3400f87f10fde)) (q (w 0xeec00280070012 0xdbc01081950036 0x24006810505e2 0x14000800f08ca) (w 0x2bc37b401b8006 0x14232800d019a 0x134379401f8006 0x24002800d003e))))) (q (q (q (q (w 0x1b8200fc01b0002 0x33437a86f90026 0x1400184650002 0x1bcc1d687ee8027) (w 0x7c0068013000a 0x2a72009c0090036 0xdc05f82830bde 0x17fc00682f100ea)) (q (w 0x2e8427e86550206 0x14004800f0026 0x1cda005c0030016 0x3e3f78079101a) (w 0x1fb43f0880d0e69 0x5a009c0030016 0x12a458480010e72 0x4c0058045076e))) (q (q (w 0x1be400b401b800e 0x5a00ac001002a 0x400d80150fe2 0x2c006800f0026) (w 0x51c03c400f8012 0x2e002800b01ca 0x1c4008801d0da9 0x7dc37a80470e2a)) (q (w 0x20043fc81030caa 0x2c0078009001a 0x18400280070006 0x5c2c785548007) (w 0xc29781f70002 0x6436b4001800a 0x11c38b80710022 0x202408186550dee)))) (w 0x3c004800d0002 0x3080070016 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h30 h31 h32 h44 h52 h56 h58 h59 h62 h64 h79 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u160 := (R (R u32 (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2752872 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,Z959,Z2011,(R u121 Z3036 121)⟩,⟨Z174,(R u56 Z1195 56),(R Z2221 u108 108),Z3501⟩,⟨Z486,(R u37 (R u1 Z1672 1) 37),Z2420,(R Z3940 u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),Z1847,Z2688,Z4037⟩⟩,⟨⟨(R u1 Z38 1),Z1020,Z2055,(R u57 Z3118 57)⟩,⟨Z284,(R u121 Z1268 121),(R u62 Z2332 62),Z3665⟩,⟨Z506,Z1735,Z2477,(R Z3961 u79 79)⟩,⟨(R (R (R Z745 u16 16) u31 31) u143 143),(R u37 Z1878 37),(R u56 Z2766 56),Z4084⟩⟩,⟨⟨Z88,(R u85 Z1065 85),Z2112,Z3242⟩,⟨Z402,Z1331,Z2368,(R Z3897 u79 79)⟩,⟨Z542,Z1770,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z2850,Z4105⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),(R Z2168 u122 122),Z3321⟩,⟨Z462,(R (R Z1442 u91 91) u96 96),Z2391,(R Z3919 u79 79)⟩,⟨Z603,Z1808,Z2630,Z4015⟩,⟨Z925,(R u37 Z1961 37),(R u57 Z2928 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z2022,Z3087⟩,⟨Z178,(R u56 Z1201 56),(R u37 Z2285 37),Z3522⟩,⟨Z492,(R u101 (R u65 Z1698 65) 101),(R Z2434 u79 79),Z3947⟩,⟨Z701,Z1854,(R Z2696 u120 120),Z4041⟩⟩,⟨⟨(R u1 Z44 1),Z1033,Z2064,(R Z3155 u126 126)⟩,⟨(R Z298 u69 69),Z1288,(R u62 Z2341 62),Z3752⟩,⟨Z516,Z1751,(R Z2484 u108 108),(R Z3967 u79 79)⟩,⟨Z816,(R u101 Z1889 101),(R u62 Z2771 62),Z4088⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1073 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3258⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),(R Z2378 u126 126),Z3904⟩,⟨(R (R Z563 u79 79) u91 91),Z1775,(R Z2591 u122 122),Z3992⟩,⟨Z896,(R u101 Z1934 101),(R Z2855 u120 120),Z4109⟩⟩,⟨⟨Z150,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z469,(R u85 Z1482 85),Z2398,Z3926⟩,⟨(R Z615 u108 108),Z1813,Z2642,Z4021⟩,⟨Z930,(R u37 Z1974 37),(R u121 Z2937 121),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u56 Z2028 56),(R (R Z3101 u108 108) u122 122)⟩,⟨Z183,(R (R Z1230 u96 96) u120 120),(R u101 Z2311 101),Z3632⟩,⟨Z498,Z1723,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3951⟩,⟨Z712,Z1863,(R u37 (R u21 Z2719 21) 37),Z4045⟩⟩,⟨⟨(R u65 Z64 65),Z1039,(R u57 Z2076 57),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z336,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3773⟩,⟨(R u27 Z520 27),Z1755,Z2511,(R Z3971 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1894 101),Z2806,Z4092⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1086 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3262⟩,⟨(R u65 Z440 65),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2382,Z3908⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z1788,Z2613,Z3998⟩,⟨Z901,(R u101 Z1938 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4115⟩⟩,⟨⟨Z156,(R u85 Z1166 85),(R (R Z2196 u59 59) u171 171),Z3412⟩,⟨Z473,Z1496,Z2402,Z3930⟩,⟨Z622,Z1825,Z2646,Z4025⟩,⟨(R u27 Z941 27),(R u101 Z1988 101),(R u121 Z2941 121),Z4135⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1013 u28 28) u52 52) u148 148),Z2046,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z187,(R u57 Z1242 57),(R u101 Z2322 101),Z3645⟩,⟨Z502,Z1728,Z2464,Z3955⟩,⟨Z720,(R Z1868 u108 108),(R u101 (R u85 Z2745 85) 101),Z4080⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1060 85),(R u121 Z2100 121),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z389,Z1317,Z2356,Z3854⟩,⟨(R u27 Z528 27),Z1760,Z2560,(R Z3975 u79 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u56 Z2814 56),Z4101⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),Z2161,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨(R u65 Z450 65),Z1435,Z2387,Z3913⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1798,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4004⟩,⟨Z920,Z1957,(R u57 Z2924 57),Z4119⟩⟩,⟨⟨Z160,(R u85 Z1171 85),(R Z2217 u108 108),Z3488⟩,⟨Z478,(R (R Z1550 u96 96) u126 126),Z2411,Z3934⟩,⟨Z654,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2681,Z4029⟩,⟨Z946,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,Z968,Z2016,(R u121 Z3037 121)⟩,⟨Z175,(R u56 (R u32 Z1197 32) 56),Z2222,Z3505⟩,⟨Z488,(R u37 (R u1 Z1677 1) 37),Z2425,Z3942⟩,⟨Z671,Z1848,Z2689,Z4038⟩⟩,⟨⟨(R u1 Z39 1),Z1023,(R Z2058 u120 120),(R u121 Z3143 121)⟩,⟨Z287,(R u121 Z1271 121),(R u62 Z2335 62),Z3668⟩,⟨Z512,Z1737,Z2481,(R Z3962 u79 79)⟩,⟨(R (R (R Z747 u16 16) u31 31) u143 143),(R u37 Z1879 37),(R u62 (R u56 Z2767 56) 62),Z4085⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1066 85),Z2117,Z3245⟩,⟨Z403,(R Z1336 u122 122),Z2370,Z3899⟩,⟨Z547,Z1771,Z2583,Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),Z2851,Z4106⟩⟩,⟨⟨Z139,Z1129,(R (R Z2169 u108 108) u122 122),Z3322⟩,⟨Z463,(R (R Z1445 u91 91) u96 96),Z2392,Z3921⟩,⟨Z612,Z1809,Z2636,Z4016⟩,⟨Z927,(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4156 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z983 u91 91),(R u56 Z2023 56),Z3096⟩,⟨Z180,(R u56 (R u32 Z1202 32) 56),(R u101 Z2304 101),Z3524⟩,⟨Z495,(R u101 (R u65 Z1703 65) 101),Z2435,Z3948⟩,⟨Z707,Z1856,Z2700,Z4042⟩⟩,⟨⟨(R u1 Z45 1),Z1036,(R u57 Z2067 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z317,Z1296,Z2342,Z3753⟩,⟨Z517,Z1752,(R Z2486 u108 108),(R Z3968 u79 79)⟩,⟨Z818,(R u101 Z1890 101),(R u62 Z2773 62),Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3259⟩,⟨(R u1 Z411 1),(R Z1340 u122 122),(R Z2379 u126 126),Z3905⟩,⟨(R (R Z564 u79 79) u91 91),Z1782,(R Z2592 u122 122),Z3993⟩,⟨Z897,(R u101 Z1935 101),(R Z2856 u120 120),(R Z4111 u60 60)⟩⟩,⟨⟨Z151,(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z470,(R u85 Z1484 85),Z2399,Z3927⟩,⟨(R Z616 u108 108),Z1814,Z2643,Z4022⟩,⟨Z932,(R u101 Z1985 101),(R u121 Z2938 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4166 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R u56 Z2030 56),(R (R Z3102 u108 108) u122 122)⟩,⟨Z184,(R (R Z1232 u96 96) u120 120),(R u101 Z2316 101),Z3635⟩,⟨Z499,Z1724,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3952⟩,⟨Z713,(R Z1865 u108 108),(R u37 (R u21 Z2720 21) 37),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1040,(R u57 Z2080 57),Z3211⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u62 Z2348 62),Z3774⟩,⟨Z521,Z1756,(R u121 Z2516 121),(R Z3972 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1895 101),(R u56 Z2811 56),Z4093⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1103 85),Z2148,Z3263⟩,⟨(R u65 Z441 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2383,Z3909⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1791,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4000⟩,⟨Z903,(R u101 Z1939 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4116⟩⟩,⟨⟨Z157,(R u85 Z1167 85),Z2211,Z3417⟩,⟨Z474,Z1532,Z2406,Z3931⟩,⟨(R Z643 u5 5),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2675,Z4026⟩,⟨Z943,(R u101 Z1995 101),(R u121 Z2942 121),Z4136⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1014 u28 28) u52 52) u148 148),Z2048,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z188,(R u57 Z1245 57),Z2325,Z3651⟩,⟨Z503,Z1729,Z2469,Z3956⟩,⟨Z722,(R Z1869 u108 108),(R u101 (R u85 Z2746 85) 101),Z4081⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1061 85),(R u121 Z2102 121),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z399,Z1319,Z2359,Z3866⟩,⟨(R u27 Z529 27),Z1761,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3976 u79 79)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u56 Z2815 56),Z4102⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1108 85),(R (R Z2164 u108 108) u122 122),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨Z455,Z1436,Z2388,(R Z3915 u60 60)⟩,⟨Z594,Z1799,(R (R Z2620 u59 59) u179 179),Z4007⟩,⟨Z922,Z1958,(R u57 Z2925 57),(R Z4121 u60 60)⟩⟩,⟨⟨Z161,Z1182,(R Z2218 u108 108),Z3491⟩,⟨Z479,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2413,Z3935⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2682,(R Z4031 u60 60)⟩,⟨(R u27 Z953 27),(R u101 Z1999 101),(R u121 Z3026 121),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u56 Z2017 56),(R u121 Z3039 121)⟩,⟨Z176,(R u32 Z1199 32),Z2276,Z3519⟩,⟨Z489,(R u37 (R u1 Z1678 1) 37),(R Z2430 u79 79),Z3943⟩,⟨Z678,Z1850,Z2693,Z4039⟩⟩,⟨⟨(R u1 Z42 1),Z1029,(R Z2060 u120 120),(R u121 Z3144 121)⟩,⟨Z288,(R u121 Z1280 121),(R u62 Z2339 62),Z3670⟩,⟨Z513,Z1749,(R Z2482 u108 108),(R Z3963 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u143 143),(R u37 Z1882 37),(R u62 (R u56 Z2768 56) 62),Z4086⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1068 85),Z2124,Z3246⟩,⟨Z404,(R Z1337 u122 122),Z2373,Z3900⟩,⟨(R (R Z559 u79 79) u91 91),Z1773,(R Z2588 u122 122),Z3989⟩,⟨Z883,(R u101 Z1932 101),Z2852,Z4107⟩⟩,⟨⟨Z141,(R u21 Z1130 21),Z2170,Z3323⟩,⟨Z465,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2394,Z3922⟩,⟨(R Z613 u108 108),Z1810,Z2639,Z4017⟩,⟨Z928,(R u37 Z1970 37),(R u121 Z2935 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4157 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z984 u91 91),(R u56 Z2025 56),(R (R Z3099 u108 108) u122 122)⟩,⟨Z181,Z1214,(R u101 Z2307 101),Z3525⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),Z2437,Z3949⟩,⟨Z710,Z1857,(R u37 (R u21 Z2710 21) 37),Z4043⟩⟩,⟨⟨(R u65 Z62 65),Z1037,(R u57 Z2070 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z323 u5 5),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u62 Z2343 62),Z3756⟩,⟨(R u27 Z518 27),Z1753,(R Z2487 u108 108),(R Z3969 u79 79)⟩,⟨Z821,(R u101 Z1891 101),Z2798,Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1077 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3260⟩,⟨(R u65 Z434 65),(R u27 Z1355 27),(R Z2380 u126 126),Z3906⟩,⟨Z565,Z1785,(R Z2593 u122 122),Z3994⟩,⟨Z898,(R u101 Z1936 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4113⟩⟩,⟨⟨Z152,(R u85 Z1158 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3359⟩,⟨Z471,(R u85 Z1487 85),Z2400,Z3928⟩,⟨(R Z617 u108 108),Z1817,Z2644,Z4023⟩,⟨Z934,(R u101 Z1986 101),(R u121 Z2939 121),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1010 u28 28) u148 148),(R u56 Z2031 56),(R (R Z3104 u108 108) u122 122)⟩,⟨Z185,Z1235,(R u101 Z2317 101),Z3641⟩,⟨Z500,Z1726,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3953⟩,⟨Z718,(R Z1866 u108 108),(R u101 (R u85 Z2736 85) 101),Z4049⟩⟩,⟨⟨(R u65 Z67 65),Z1041,(R u121 Z2093 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z377 u16 16) u136 136),Z1315,(R u62 Z2349 62),Z3823⟩,⟨(R u27 Z522 27),Z1757,Z2537,(R Z3973 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R u56 Z2812 56),(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1104 85),Z2150,Z3296⟩,⟨(R u65 Z443 65),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2385,Z3910⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1796,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4001⟩,⟨Z906,(R u101 Z1940 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4117⟩⟩,⟨⟨Z158,(R u85 Z1168 85),Z2214,Z3446⟩,⟨Z475,Z1543,Z2408,Z3932⟩,⟨Z650,(R (R Z1840 u44 44) u164 164),Z2676,Z4027⟩,⟨(R u27 Z944 27),(R u101 Z1996 101),(R u121 Z2943 121),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2050,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z190,(R u57 (R u27 Z1248 27) 57),Z2329,Z3661⟩,⟨Z504,Z1732,Z2471,(R Z3958 u60 60)⟩,⟨Z723,(R Z1870 u108 108),Z2753,Z4082⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1062 85),(R u121 Z2106 121),Z3239⟩,⟨Z400,Z1325,Z2362,Z3868⟩,⟨(R u27 Z531 27),Z1763,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3978 u60 60) u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),Z2832,Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1109 85),(R (R Z2166 u108 108) u122 122),Z3317⟩,⟨Z459,Z1440,Z2389,Z3917⟩,⟨Z597,Z1800,Z2623,Z4008⟩,⟨Z923,(R u37 Z1959 37),(R u57 Z2926 57),Z4123⟩⟩,⟨⟨Z162,(R u56 (R u32 Z1191 32) 56),(R Z2219 u108 108),Z3495⟩,⟨Z481,Z1659,Z2414,(R Z3937 u60 60)⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2683,Z4033⟩,⟨(R u27 Z954 27),(R u101 Z2000 101),(R u121 Z3027 121),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4151 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u56 Z2019 56),Z3085⟩,⟨Z177,(R u56 (R u32 Z1200 32) 56),(R u37 Z2278 37),Z3521⟩,⟨Z491,(R u101 (R u65 Z1692 65) 101),(R Z2432 u79 79),Z3944⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z1851,(R Z2695 u120 120),Z4040⟩⟩,⟨⟨(R u1 Z43 1),Z1031,(R Z2061 u120 120),(R u121 Z3150 121)⟩,⟨Z291,(R Z1282 u91 91),Z2340,Z3742⟩,⟨(R u27 Z515 27),Z1750,(R Z2483 u108 108),(R Z3964 u79 79)⟩,⟨Z814,(R u37 (R Z1888 u5 5) 37),(R u62 Z2770 62),Z4087⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1069 85),Z2135,Z3251⟩,⟨Z405,(R Z1338 u122 122),(R Z2376 u126 126),Z3901⟩,⟨(R (R Z561 u79 79) u91 91),Z1774,(R Z2589 u122 122),Z3991⟩,⟨Z894,(R u101 Z1933 101),(R Z2853 u120 120),Z4108⟩⟩,⟨⟨Z149,(R u21 Z1142 21),Z2188,Z3325⟩,⟨Z466,(R u85 Z1481 85),Z2395,Z3923⟩,⟨(R Z614 u108 108),Z1811,Z2641,Z4020⟩,⟨Z929,(R u37 Z1972 37),(R u121 Z2936 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z988 u91 91),Z2026,(R Z3100 u122 122)⟩,⟨Z182,Z1220,(R u101 Z2310 101),Z3613⟩,⟨Z497,Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3950⟩,⟨Z711,Z1860,(R u37 (R u21 Z2716 21) 37),Z4044⟩⟩,⟨⟨(R u65 Z63 65),Z1038,(R u57 Z2074 57),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z333,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u62 Z2345 62),Z3769⟩,⟨Z519,Z1754,(R u57 Z2490 57),(R Z3970 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1892 101),(R (R Z2803 u120 120) u126 126),Z4091⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1083 21),(R (R Z2142 u58 58) u170 170),Z3261⟩,⟨(R u65 Z437 65),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2381 u126 126),Z3907⟩,⟨Z567,Z1787,Z2594,Z3996⟩,⟨Z899,(R u101 Z1937 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨Z155,(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3384⟩,⟨Z472,(R u85 Z1488 85),Z2401,Z3929⟩,⟨Z621,Z1818,Z2645,Z4024⟩,⟨Z936,(R u101 Z1987 101),(R u121 Z2940 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1011 u28 28) u52 52) u148 148),Z2042,Z3105⟩,⟨Z186,(R u57 (R u27 Z1239 27) 57),(R u101 Z2320 101),Z3644⟩,⟨Z501,Z1727,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3954⟩,⟨Z719,Z1867,(R u101 (R u85 Z2742 85) 101),Z4079⟩⟩,⟨⟨(R u65 Z68 65),(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z378 u16 16) u136 136),Z1316,Z2351,Z3825⟩,⟨(R u27 Z524 27),Z1758,Z2541,(R Z3974 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u56 Z2813 56),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1106 85),Z2152,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨(R u65 Z446 65),Z1434,Z2386,Z3911⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1797,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4002⟩,⟨Z908,(R u101 Z1941 101),(R u57 Z2923 57),Z4118⟩⟩,⟨⟨Z159,(R u85 Z1170 85),Z2215,Z3449⟩,⟨Z476,(R (R Z1548 u96 96) u126 126),Z2409,Z3933⟩,⟨Z651,(R (R Z1841 u52 52) u164 164),Z2677,Z4028⟩,⟨(R u27 Z945 27),(R u101 Z1997 101),(R u121 Z2944 121),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1017,Z2052,(R u57 Z3117 57)⟩,⟨Z191,(R u57 (R u27 Z1251 27) 57),Z2330,Z3663⟩,⟨Z505,Z1734,Z2475,Z3960⟩,⟨Z742,(R u37 Z1873 37),(R u62 (R u56 Z2764 56) 62),Z4083⟩⟩,⟨⟨Z87,(R u85 Z1064 85),(R u121 Z2109 121),Z3240⟩,⟨Z401,Z1328,Z2366,Z3895⟩,⟨(R u27 Z532 27),Z1765,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3980 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),Z2849,Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1111 85),(R (R Z2167 u108 108) u122 122),Z3318⟩,⟨Z460,(R (R Z1441 u91 91) u96 96),Z2390,Z3918⟩,⟨Z599,Z1801,Z2626,(R Z4012 u60 60)⟩,⟨Z924,(R u37 Z1960 37),(R u57 Z2927 57),Z4124⟩⟩,⟨⟨Z172,(R u32 Z1193 32),(R Z2220 u108 108),Z3500⟩,⟨Z484,(R u37 (R u1 Z1666 1) 37),Z2416,Z3939⟩,⟨(R (R Z668 u69 69) u79 79),Z1845,Z2687,Z4036⟩,⟨(R u27 Z956 27),Z2009,(R u121 Z3028 121),(R Z4145 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
