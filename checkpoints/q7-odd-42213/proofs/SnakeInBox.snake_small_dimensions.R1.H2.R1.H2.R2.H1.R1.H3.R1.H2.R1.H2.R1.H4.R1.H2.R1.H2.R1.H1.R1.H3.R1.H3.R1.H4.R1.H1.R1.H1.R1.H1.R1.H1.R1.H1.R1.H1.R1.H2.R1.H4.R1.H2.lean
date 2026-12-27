import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (lf 2751782919) (lf 745539) (lf 136904835670185)) (node (node (lf 40134926016521) (lf 83572547584016) (lf 40134926016521) (lf 40134926016521)) (lf 7449468943) (lf 123709085556937) (lf 679987)) (node (node (lf 86321931657363) (lf 1925150) (lf 86321931657363) (lf 86321931657363)) (lf 4228341787) (lf 68725718491165) (lf 141304358887647)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 581699) (lf 1013431976714698912) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (lf 1333088032240467976) (lf 6241755205) (lf 16980484325)) (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (lf 3288702993) (lf 14698602707) (lf 17114783975)) (node (node (lf 1677910035) (lf 15033172003) (lf 1677910035) (lf 1677910035)) (lf 4094074909) (lf 16980353181) (lf 17249050849)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 125907571875973) (lf 1603340847750348836) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 1695823) (lf 17114718439)) (node (node (lf 113261375774854) (lf 16644243480) (lf 113261375774854) (lf 113261375774854)) (lf 12148170899) (lf 12617996332616565440534) (lf 16980598971)) (node (node (lf 83573018345606) (lf 11274838056) (lf 83573018345606) (lf 83573018345606)) (lf 851282596235411612) (lf 69825364418639) (lf 3514795)) (node (node (lf 1335331) (lf 16644833376) (lf 1335331) (lf 1335331)) (lf 127007486189767) (lf 1612349146650951718) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 16040845519) (lf 15906709713)) (node (node (lf 14161191059) (lf 15771861020) (lf 14161191059) (lf 14161191059)) (lf 1396149972701069334) (lf 14832853203) (lf 139104127525053)) (node (node (lf 10805780629) (lf 123157382692916) (lf 10805780629) (lf 10805780629)) (lf 4228243487) (lf 1843297) (lf 3522841)) (node (node (lf 55528894275589) (lf 16912449643) (lf 55528894275589) (lf 55528894275589)) (lf 12101424440460528091144) (lf 128108608659625) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 1794253) (lf 876643)) (node (node (lf 84122371432583) (lf 92368640737296) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 15101206729) (lf 2023635)) (node (node (lf 12147925139) (lf 11274616867) (lf 12147925139) (lf 12147925139)) (lf 12685107355) (lf 139103322218715) (lf 9445881521099733975230)) (node (node (lf 51131384569877) (lf 1597547) (lf 51131384569877) (lf 51131384569877)) (lf 1630403) (lf 1153045214430625952) (lf 3424553))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 11342766217) (lf 7315496973) (lf 16980484269)) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 11879702673) (lf 14161584277) (lf 16712130793)) (node (node (lf 47830836387863) (lf 15435874339) (lf 47830836387863) (lf 47830836387863)) (lf 8389107741) (lf 53332690034775) (lf 3187075)) (node (node (lf 34636696870935) (lf 123159664394326) (lf 34636696870935) (lf 34636696870935)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 5436465167) (lf 17114718383)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125460) (lf 1108007568553951382) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 1135011022027194524) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 811043) (lf 15301697636) (lf 811043) (lf 811043)) (lf 127007083520135) (lf 131407143526599) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 1712209) (lf 17248690353)) (node (node (lf 14161240211) (lf 286750) (lf 14161240211) (lf 14161240211)) (lf 170428463366166) (lf 16846151899) (lf 1139548160517701820)) (node (node (lf 17044376608787) (lf 15772057652) (lf 17044376608787) (lf 17044376608787)) (lf 12819316910) (lf 193520556818524) (lf 3326235)) (node (node (lf 125905692598437) (lf 16913465468) (lf 125905692598437) (lf 125905692598437)) (lf 128106595147973) (lf 136904835915977) (lf 3539273)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 1794243) (lf 1925347)) (node (node (lf 84122371432581) (lf 117657408552976) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 1728595) (lf 2056371)) (node (node (lf 10268876933) (lf 548899) (lf 10268876933) (lf 10268876933)) (lf 12550824091) (lf 15101305037) (lf 141304359002361)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 55530505183301) (lf 8634112179769926238370) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (lf 15637815465) (lf 15906513101) (lf 130307497500845)) (node (node (lf 25840603766799) (lf 13087473688) (lf 25840603766799) (lf 25840603766799)) (lf 797232803100295312) (lf 14094467220) (lf 8523849851)) (node (node (lf 2080563219) (lf 1925283) (lf 2080563219) (lf 2080563219)) (lf 95509714816837451367415836) (lf 69825498701911) (lf 3260675)) (node (node (lf 10551960982613777367054) (lf 15772336214) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 56630687899719) (lf 1044961022799544484) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 10469531676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170917) (lf 1794139) (lf 1711436586065690684)) (node (node (lf 153933305790484) (lf 15771959336) (lf 153933305790484) (lf 153933305790484)) (lf 8523341883) (lf 123710025162959) (lf 3293461)) (node (node (lf 1859747) (lf 139653278580836) (lf 1859747) (lf 1859747)) (lf 127008023044231) (lf 9076870068535266394278) (lf 3227973))) (node (node (node (lf 22541666164743) (lf 3539325) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 44535388905489) (lf 1153052362329948336)) (node (node (lf 29138736029715) (lf 548894) (lf 29138736029715) (lf 29138736029715)) (lf 16711590041) (lf 9224371956933029675162) (lf 1720444884832075870)) (node (node (lf 10404369013426366930962) (lf 13422362691) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 175926021685296) (lf 141302345490653) (lf 3522845)) (node (lf 125906229436549) (lf 1044949476249747652) (lf 15638241481) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 5436448837) (lf 68726792429613)) (node (node (lf 110511187435657) (lf 9664552976) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 12470404365078690807826) (lf 1126035161941164210)) (node (node (lf 12147925125) (lf 13422362659) (lf 12147925125) (lf 12147925125)) (lf 4094124085) (lf 123709890863261) (lf 141304358969569)) (node (node (lf 121508719730843) (lf 123158724870216) (lf 121508719730843) (lf 121508719730843)) (lf 13758963909) (lf 1603340847750594628) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 15906611405) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 125354526933016) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 5838659591) (lf 16912769148) (lf 5838659591) (lf 5838659591)) (lf 103915996946589) (lf 69825498701855) (lf 3416479)) (node (node (lf 123705863905425) (lf 125359358771296) (lf 123705863905425) (lf 123705863905425)) (lf 98530627489893313900199942) (lf 61029808136231) (lf 3506487))) (node (node (node (lf 4765048839) (lf 3506547) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 16040730831) (lf 17248936169)) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (lf 12148056213) (lf 6376087579) (lf 141304224768221)) (node (node (lf 88520954929301) (lf 12080144436) (lf 88520954929301) (lf 88520954929301)) (lf 4228243487) (lf 140202699579599) (lf 3408153)) (node (node (lf 29139809902597) (lf 138553901154406) (lf 29139809902597) (lf 29139809902597)) (lf 1646665) (lf 9076870067985174806694) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 123709085573321) (lf 1007699)) (node (node (lf 29138736029701) (lf 15033171998) (lf 29138736029701) (lf 29138736029701)) (lf 16644374680) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 119857237680274) (lf 15033172035) (lf 119857237680274) (lf 119857237680274)) (lf 21475344432) (lf 141302345474257) (lf 3178789)) (node (lf 8412526040113556504708) (lf 1044949476249747592) (lf 128108474212521) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (lf 6912548903) (lf 12175328519692063703106) (lf 9150634525732254580904)) (node (node (lf 40134926082057) (lf 85771570872336) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 14027432137) (lf 1666398938913718322)) (node (node (lf 99516071190675) (lf 2031646) (lf 99516071190675) (lf 99516071190675)) (lf 8254873627) (lf 12839366271999406604316) (lf 140203773386943)) (node (node (lf 33537051025429) (lf 15436636262) (lf 33537051025429) (lf 33537051025429)) (lf 680003) (lf 1153045214564941984) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 1333091880732508168) (lf 7315497029) (lf 15906676941)) (node (node (lf 42333143965709) (lf 85772107743256) (lf 42333143965709) (lf 42333143965709)) (lf 3288670225) (lf 14430134419) (lf 17114783959)) (node (node (lf 47830433718291) (lf 15033720928) (lf 47830433718291) (lf 47830433718291)) (lf 8389107765) (lf 139103053652125) (lf 17249018081)) (node (node (lf 8117288054694580748428) (lf 16644636744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 15369609413) (lf 130307766132963) (lf 3326257))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 5436465223) (lf 16040911055)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 837768498751226002) (lf 135804653068439) (lf 17114816731)) (node (node (lf 117657945956498) (lf 13087604776) (lf 117657945956498) (lf 117657945956498)) (lf 1135011022429913260) (lf 52232641437727) (lf 3547567)) (node (node (lf 303139) (lf 138553498501216) (lf 303139) (lf 303139)) (lf 113812943986823) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 14966972559) (lf 15906709681)) (node (node (lf 10403111059) (lf 16644276252) (lf 10403111059) (lf 10403111059)) (lf 170428463464486) (lf 16846135515) (lf 1153060609606910172)) (node (node (lf 10268876937) (lf 125356405981236) (lf 10268876937) (lf 10268876937)) (lf 8523341871) (lf 53332690051153) (lf 3244315)) (node (node (lf 88253503491431971867082756) (lf 16913358972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1477220814650114056) (lf 16712016103) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 1695939) (lf 1007723)) (node (node (lf 110510650499207) (lf 98965710602256) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 123709085524113) (lf 2023603)) (node (node (lf 86321931657349) (lf 11275624488) (lf 86321931657349) (lf 86321931657349)) (lf 12819325107) (lf 16980353243) (lf 9445881521099197104318)) (node (node (lf 10478164998020038606868) (lf 2031683) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1728707) (lf 1859683) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 11342749833) (lf 100344827939109294114897932) (lf 15906480301)) (node (node (lf 774704907479523460) (lf 92369177608216) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686313) (lf 14832672917) (lf 17249018089)) (node (node (lf 1677910023) (lf 15436374118) (lf 1677910023) (lf 1677910023)) (lf 33538661785629) (lf 69825498701915) (lf 3195139)) (node (node (lf 10551816850382935736334) (lf 125358687682646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1630279) (lf 130307497435301) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 6375989319) (lf 16040714415)) (node (node (lf 7674638247921714299016) (lf 10940022812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387137825643986964) (lf 1108003719927611542) (lf 2072701)) (node (node (lf 13745439023113) (lf 125355600674856) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 105785658223678075989245982) (lf 3293455)) (node (node (lf 1351843) (lf 15772450916) (lf 1351843) (lf 1351843)) (lf 127008023109831) (lf 127008828350631) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 53331750412361) (lf 1153052362330144976)) (node (node (lf 7748434236364146507923) (lf 1335326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149972701069334) (lf 14967070875) (lf 1153060608667254972)) (node (node (lf 32437673631771) (lf 16644472884) (lf 32437673631771) (lf 32437673631771)) (lf 17047216314) (lf 1585320401457348688) (lf 3391773)) (node (node (lf 125906229469349) (lf 17047683198) (lf 125906229469349) (lf 125906229469349)) (lf 110514274869385) (lf 136904835915945) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 1925339) (lf 2056427)) (node (node (lf 110510650499205) (lf 123154966773776) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 6107619411) (lf 1859795)) (node (node (lf 12147957909) (lf 1597475) (lf 12147957909) (lf 12147957909)) (lf 16845856923) (lf 16980386013) (lf 17249067261)) (node (node (lf 121506840682651) (lf 17046683715) (lf 121506840682651) (lf 121506840682651)) (lf 55530236715013) (lf 1876069) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 43432789811215) (lf 109961363914776) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 120960373522580) (lf 8389615707)) (node (node (lf 5838659603) (lf 2031651) (lf 5838659603) (lf 5838659603)) (lf 103916399665309) (lf 53332690001951) (lf 3293443)) (node (node (lf 88521223381137) (lf 16644751446) (lf 88521223381137) (lf 88521223381137)) (lf 47833655336967) (lf 1062975421309026468) (lf 3408183))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 7449731087) (lf 16040960233)) (node (node (lf 1204243) (lf 13087506460) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 6376104027) (lf 1711436586065559612)) (node (node (lf 1261021641035644936) (lf 16644374568) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 516143) (lf 140202833862871) (lf 3227927)) (node (node (lf 1351717) (lf 15435915366) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3293509))) (node (node (node (lf 40133852209159) (lf 3359103) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 53331750395921) (lf 1153052362061512880)) (node (node (lf 29139004465171) (lf 1597470) (lf 29139004465171) (lf 29139004465171)) (lf 16711491737) (lf 1810525) (lf 1720444884832075838)) (node (node (lf 10404369013426501148690) (lf 13423370312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 175926021685296) (lf 123710025212065) (lf 3359007)) (node (lf 6641602578041397330052) (lf 936859236700815496) (lf 15638241449) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 6241787981) (lf 68726792233005)) (node (node (lf 110512261177481) (lf 15771762704) (lf 110512261177481) (lf 110512261177481)) (lf 3288719401) (lf 1761491) (lf 17114800375)) (node (node (lf 6641530511650192507012) (lf 13423108168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124061) (lf 139103322218653) (lf 17249067233)) (node (node (lf 103914654638229) (lf 125357748158536) (lf 103914654638229) (lf 103914654638229)) (lf 125907840344261) (lf 1603340847750594596) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 14832738445) (lf 69826438094895)) (node (node (lf 113811198713999) (lf 126454038577176) (lf 113811198713999) (lf 113811198713999)) (lf 483379) (lf 1540282755446358038) (lf 8255135803)) (node (node (lf 84023517438318590189256710) (lf 17046683683) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139100905971885) (lf 69825364451415) (lf 3449251)) (node (node (lf 88521156264080) (lf 126458870415456) (lf 88521156264080) (lf 88521156264080)) (lf 98531217785703672605851654) (lf 1612349146651181126) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 14966972615) (lf 16040927441)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 8255135771) (lf 139105067180253)) (node (node (lf 10268893333) (lf 13087703092) (lf 10268893333) (lf 10268893333)) (lf 8523341871) (lf 1008928926708973774) (lf 3424537)) (node (node (lf 55528894308389) (lf 139653412798566) (lf 55528894308389) (lf 55528894308389)) (lf 40136939708425) (lf 15638257893) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 3473791) (lf 40134925950981) (lf 40134925950981)) (lf 3154436111) (lf 14027448521) (lf 1007667)) (node (node (lf 29139004465157) (lf 15301640222) (lf 29139004465157) (lf 29139004465157)) (lf 136351522816152) (lf 68725987057741) (lf 141304358985967)) (node (node (lf 119859250954395) (lf 15033983072) (lf 119859250954395) (lf 119859250954395)) (lf 21475328048) (lf 123709890896033) (lf 3227941)) (node (lf 1368103) (lf 1044949476249731208) (lf 16712016073) (lf 3211601))))) (node (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (lf 56627600613383) (lf 1695949) (lf 893035)) (node (node (lf 79791760605864921497911300) (lf 9663922192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 15101206733) (lf 2056439)) (node (node (lf 10268876947) (lf 16912449566) (lf 10268876947) (lf 10268876947)) (lf 94905178124558541550665754) (lf 12839492372788972978204) (lf 9445881521099734106334)) (node (node (lf 51129237069845) (lf 876611) (lf 51129237069845) (lf 51129237069845)) (lf 811075) (lf 9445746397716005126304) (lf 3375401))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 1333091880732491784) (lf 5167947789) (lf 15906676909)) (node (node (lf 9887797121270329483268) (lf 10200793112) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215841098488869093392) (lf 14698569875) (lf 16577781975)) (node (node (lf 17044108140551) (lf 15301640227) (lf 17044108140551) (lf 17044108140551)) (lf 4094009373) (lf 9298167940976811278492) (lf 1157564759124410592)) (node (node (lf 8117414155484147122316) (lf 138551887888456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13758931077) (lf 125909316706469) (lf 3375413))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 6376005711) (lf 16040911023)) (node (node (lf 44533509398537) (lf 139648178307096) (lf 44533509398537) (lf 44533509398537)) (lf 1482805) (lf 1108007568553951430) (lf 17114816699)) (node (node (lf 117657945956486) (lf 109962437656616) (lf 117657945956486) (lf 117657945956486)) (lf 1135011022429913244) (lf 69825364418591) (lf 3383707)) (node (node (lf 319523) (lf 139653010145376) (lf 319523) (lf 319523)) (lf 127008023060679) (lf 131407277777095) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 16040714383) (lf 17248919761)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (lf 170428463464470) (lf 14832853147) (lf 1153060609606910140)) (node (node (lf 720660063086346376) (lf 126455917625396) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341855) (lf 1585320401457348688) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 17046683755) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1477224663142154248) (lf 15638257865) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 1794255) (lf 1941739)) (node (node (lf 110511187370119) (lf 9664225296) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 14027399313) (lf 2056419)) (node (node (lf 10537345173) (lf 12080021539) (lf 10537345173) (lf 10537345173)) (lf 12819325083) (lf 14832853149) (lf 9445881518900173848766)) (node (node (lf 10478164998020038606860) (lf 2031811) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1859779) (lf 6913040483) (lf 3506473))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 15637749925) (lf 14027432133) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 14765670596) (lf 140754200477928)) (node (node (lf 47830433718279) (lf 1925155) (lf 47830433718279) (lf 47830433718279)) (lf 68723570810925) (lf 53332690034719) (lf 3227907)) (node (node (lf 10551960982613777399830) (lf 126458199326806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 47834058006599) (lf 1062977070778040516) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 7449731143) (lf 140203773452495)) (node (node (lf 7674638256168252850316) (lf 92369446043676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136010772) (lf 1108007568553853078) (lf 68726792364093)) (node (node (lf 1261021641035644936) (lf 126455112319016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 516155) (lf 123710025195735) (lf 3178773)) (node (node (lf 1368227) (lf 16644866148) (lf 1368227) (lf 1368227)) (lf 118211393151111) (lf 131407143297191) (lf 3522881))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 53331750412305) (lf 1153052362330144944)) (node (node (lf 1220629) (lf 11274616862) (lf 1220629) (lf 1220629)) (lf 12148088985) (lf 14698569883) (lf 2089087)) (node (node (lf 50029859676187) (lf 138550545711156) (lf 50029859676187) (lf 50029859676187)) (lf 17047216302) (lf 193520556818512) (lf 3440925)) (node (node (lf 125905424130181) (lf 139654889193596) (lf 125905424130181) (lf 125905424130181)) (lf 114912455614601) (lf 128108608430249) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (lf 1035923583082487970) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 110511187370117) (lf 125353990062096) (lf 110511187370117) (lf 110511187370117)) (lf 16040452239) (lf 5839151123) (lf 1859763)) (node (node (lf 10537312389) (lf 1335363) (lf 10537312389) (lf 10537312389)) (lf 9224227824150620029082) (lf 15101304989) (lf 141304359002337)) (node (node (lf 103914386186389) (lf 17047249022) (lf 103914386186389) (lf 103914386186389)) (lf 11953832472922519257092) (lf 55531981545509) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 15906480325) (lf 1957999)) (node (node (lf 9961593105863934074886) (lf 117657945423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 434227) (lf 14765555860) (lf 8389615675)) (node (node (lf 2080563207) (lf 2031779) (lf 2080563207) (lf 2080563207)) (lf 139100906021045) (lf 69825498701903) (lf 3326211)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 56630687948871) (lf 1062977070777794724) (lf 3424567))) (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 14027448519) (lf 17248936173)) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (lf 12685058213) (lf 6241869851) (lf 14020088513050138345532)) (node (node (lf 153933305790472) (lf 138549740404776) (lf 153933305790472) (lf 153933305790472)) (lf 516127) (lf 140202833862863) (lf 3277079)) (node (node (lf 29140078370853) (lf 15772467302) (lf 29140078370853) (lf 29140078370853)) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3342661))) (node (node (node (lf 40134925950983) (lf 3383707) (lf 40134925950983) (lf 40134925950983)) (lf 3288719375) (lf 53331750363153) (lf 1153051262549885104)) (node (node (lf 15944596496389) (lf 13422362654) (lf 15944596496389) (lf 15944596496389)) (lf 12080971928) (lf 68725987057755) (lf 1720444884831944766)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 21475344444) (lf 123710025113761) (lf 3490079)) (node (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 136904835899593) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 7315529805) (lf 13429720636300764741676)) (node (node (lf 110512261243017) (lf 16644177936) (lf 110512261243017) (lf 110512261243017)) (lf 3288719377) (lf 1794259) (lf 16712130791)) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (lf 8389107771) (lf 16980353229) (lf 17249050873)) (node (node (lf 121508719763613) (lf 126457259802696) (lf 121508719763613) (lf 121508719763613)) (lf 15369576645) (lf 1603336999258325028) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3506535) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 113811198697607) (lf 10201423896) (lf 113811198697607) (lf 113811198697607)) (lf 417811) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 118207768879251) (lf 17046986878) (lf 118207768879251) (lf 118207768879251)) (lf 139100905971869) (lf 52232909938719) (lf 3457285)) (node (node (lf 123156108116120) (lf 15033262176) (lf 123156108116120) (lf 123156108116120)) (lf 98531217821735768159698950) (lf 1612349146651181094) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 16040714439) (lf 17248936145)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 3422871575) (lf 104576584825608357357961242) (lf 141304224653533)) (node (node (lf 10805780631) (lf 109963242962996) (lf 10805780631) (lf 10805780631)) (lf 8523341855) (lf 1144037465621479630) (lf 3473689)) (node (node (lf 55528088969221) (lf 2031723) (lf 55528088969221) (lf 55528088969221)) (lf 44535120453641) (lf 136904835916005) (lf 3260743))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 15101206735) (lf 811091)) (node (node (lf 10182728842672787832836) (lf 15435874334) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1531963) (lf 53332555702301) (lf 141304358985951)) (node (node (lf 981886983818403986) (lf 15301640259) (lf 981886983818403986) (lf 981886983818403986)) (lf 1597507) (lf 141302345474209) (lf 3309861)) (node (lf 3154452519) (lf 745549) (lf 16712016041) (lf 3293521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 1679555) (lf 909419)) (node (node (lf 79791760605869319544422404) (lf 9663963152) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11879702671) (lf 14027432081) (lf 2023651)) (node (node (lf 10537312403) (lf 17046683678) (lf 10537312403) (lf 10537312403)) (lf 12819341499) (lf 15101305051) (lf 9445881521099734106302)) (node (node (lf 51131384569883) (lf 1925187) (lf 51131384569883) (lf 51131384569883)) (lf 1614019) (lf 1153045214564843680) (lf 3408169))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (lf 11879653543) (lf 7315628109) (lf 16980484301)) (node (node (lf 86321394720901) (lf 10200834072) (lf 86321394720901) (lf 86321394720901)) (lf 11879702697) (lf 14832787653) (lf 17249018103)) (node (node (lf 2080579607) (lf 15302156388) (lf 2080579607) (lf 2080579607)) (lf 8389107757) (lf 1826911) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15369543813) (lf 130307766132933) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (lf 1532067) (lf 7449747535) (lf 17114718415)) (node (node (lf 97317584773257) (lf 10469228572) (lf 97317584773257) (lf 97317584773257)) (lf 1387141674136125476) (lf 999917328870719638) (lf 16846119099)) (node (node (lf 117657878806662) (lf 117659019165736) (lf 117657878806662) (lf 117657878806662)) (lf 1135011022429847708) (lf 69825364353055) (lf 3178761)) (node (node (lf 417827) (lf 126459138850916) (lf 417827) (lf 417827)) (lf 118210990497927) (lf 128108608413863) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 8781650092566125265038) (lf 17248886961)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (lf 170427658059798) (lf 14967070931) (lf 1153060609606779068)) (node (node (lf 1269787) (lf 12080472116) (lf 1269787) (lf 1269787)) (lf 69823216607263) (lf 1585320401457348688) (lf 3293467)) (node (node (lf 88255274414894044026257412) (lf 17047576702) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1477224663142137864) (lf 15638257833) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1925327) (lf 1958123)) (node (node (lf 110512261111943) (lf 109960827043856) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 15101206673) (lf 2056403)) (node (node (lf 99516071190661) (lf 12080930868) (lf 99516071190661) (lf 99516071190661)) (lf 16845889723) (lf 139103053766813) (lf 9408965512754617893054)) (node (node (lf 10478164998020038557708) (lf 16912449603) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1613893) (lf 15504023779) (lf 3522857))) (node (node (node (lf 78582687194285503361908741) (lf 3457381) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879653513) (lf 14832771277) (lf 139104127590573)) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (lf 11879653521) (lf 14765670548) (lf 2056315)) (node (node (lf 5838675991) (lf 1335403) (lf 5838675991) (lf 5838675991)) (lf 68723570810909) (lf 53332690001999) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 14362173526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 56630151028807) (lf 1062977070778040484) (lf 3522869))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (lf 3288703013) (lf 5302181903) (lf 140203773452463)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 9076798001593970114710) (lf 1711436586065690716)) (node (node (lf 1261021641035644936) (lf 11275165736) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228341791) (lf 140202833862875) (lf 3277077)) (node (node (lf 1466531) (lf 138553766936676) (lf 1466531) (lf 1466531)) (lf 127007486173319) (lf 9076870068535266394310) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 53331750395977) (lf 1071986469257216176)) (node (node (lf 15944596496403) (lf 12080021534) (lf 15944596496403) (lf 15944596496403)) (lf 16711590057) (lf 16846119067) (lf 69826438225983)) (node (node (lf 10404368998033204142098) (lf 139650057355316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228358193) (lf 193520556802128) (lf 3490077)) (node (lf 125906229502117) (lf 114912455598217) (lf 16712016101) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 1679437) (lf 68726792429645)) (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 8781505959783715618958) (lf 6107586579) (lf 1728691)) (node (node (lf 12147990677) (lf 1597603) (lf 12147990677) (lf 12147990677)) (lf 1548349) (lf 139103322218701) (lf 17249067257)) (node (node (lf 121506572230797) (lf 117661166649416) (lf 121506572230797) (lf 121506572230797)) (lf 11953940561512599404548) (lf 59930162274341) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 13758931085) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 123155503644696) (lf 96216999387271) (lf 96216999387271)) (lf 3959857203) (lf 1761367) (lf 8523833435)) (node (node (lf 5838725143) (lf 16912449571) (lf 5838725143) (lf 5838725143)) (lf 139100906021021) (lf 53332689936415) (lf 3350935)) (node (node (lf 123705863938193) (lf 139652339056726) (lf 123705863938193) (lf 123705863938193)) (lf 56630687883271) (lf 1892455) (lf 3473719))) (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 14966989007) (lf 16040960209)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 12685058197) (lf 6376087635) (lf 1711436585126035516)) (node (node (lf 153933305774088) (lf 139649252048936) (lf 153933305774088) (lf 153933305774088)) (lf 1040447) (lf 140202699612375) (lf 3375385)) (node (node (lf 55528357437477) (lf 16644882534) (lf 55528357437477) (lf 55528357437477)) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3162439))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 12396576851988690042896) (lf 1007715)) (node (node (lf 29139004497941) (lf 14362001438) (lf 29139004497941) (lf 29139004497941)) (lf 16644473000) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 102265051635858) (lf 14362894422) (lf 102265051635858) (lf 102265051635858)) (lf 175926021685296) (lf 141302345490593) (lf 3522847)) (node (lf 8412526037914533249156) (lf 1044945627757707400) (lf 136904835899561) (lf 3391821)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (lf 1333091880732508196) (lf 5436448781) (lf 13429788191944845393964)) (node (node (lf 6198790635083801870468) (lf 138548129792016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703017) (lf 1728659) (lf 16712130775)) (node (node (lf 17044108140563) (lf 14362632278) (lf 17044108140563) (lf 17044108140563)) (lf 4094074925) (lf 14832738461) (lf 141304224751841)) (node (node (lf 121508719730829) (lf 13422649416) (lf 121508719730829) (lf 121508719730829)) (lf 13490495621) (lf 13134568224772871192612) (lf 3211569))) (node (node (node (lf 13221666949) (lf 3539303) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 8707854109071898083468) (lf 13503584176538449985582)) (node (node (lf 95667176464518) (lf 15771828248) (lf 95667176464518) (lf 95667176464518)) (lf 12550840499) (lf 1540282755446259734) (lf 16980599003)) (node (node (lf 118207768879239) (lf 98967321215016) (lf 118207768879239) (lf 118207768879239)) (lf 139100905906333) (lf 69825364451359) (lf 3482023)) (node (node (lf 123156108116112) (lf 15772418144) (lf 123156108116112) (lf 123156108116112)) (lf 118211393167559) (lf 1612345298024710182) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 13893165199) (lf 17248936113)) (node (node (lf 12013707411) (lf 10469859356) (lf 12013707411) (lf 12013707411)) (lf 4228177943) (lf 14967087323) (lf 141304224522429)) (node (node (lf 10268893321) (lf 117659824472116) (lf 10268893321) (lf 10268893321)) (lf 8523341883) (lf 1144036915530088654) (lf 3490073)) (node (node (lf 55528894341157) (lf 2031851) (lf 55528894341157) (lf 55528894341157)) (lf 1477224663142154308) (lf 128108608659657) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 14027448465) (lf 811059)) (node (node (lf 10182836931262867980292) (lf 876574) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228358203) (lf 68725987057693) (lf 141304358953199)) (node (node (lf 119859250946194) (lf 15302418532) (lf 119859250946194) (lf 119859250946194)) (lf 565315) (lf 1153045214564942032) (lf 3211559)) (node (lf 56628003282983) (lf 745551) (lf 15638012073) (lf 3277139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e24f7c35506e9 0x14bc25c49f18762 0x148447149f3876a 0x1d6c42f881e93eb) (w 0x1bd24fcc56913ef 0x27f61b289fb8d62 0x20aa4ffc6790de9 0x200425f482b90d2)) (q (w 0x554500c7570e8a 0x1312502c5331407 0x2002503c6a30ab2 0x282e3ef8a0990ea) (w 0x1ee42df867f05cd 0x202439f87411076 0xec410184bf100e 0x283643a87b08e7f))) (q (q (w 0x5441728a0f8eae 0x14e44fe4a11856a 0x285643488669427 0x28663678a17903a) (w 0x185c27d8a1b8ad2 0x1c403b8006943b 0xd8c0fe82e2943f 0x1de43ca81e5046e)) (q (w 0x1c9c39687290e5e 0x2e40654a21800e 0x1c12511c415015a 0xea2512c6890d1e) (w 0x12b42578621007e 0x289e24e86bf0dc6 0x28a60c880dd02ed 0x69c515c30902fd)))) (q (q (q (w 0x28243ab41a38346 0x1bd433d82e4834f 0x1d0443c87b9145b 0x28be40288090e76) (w 0x6a518c6810975 0x12b4257803f020e 0x28d634784ae9467 0xad41724a378dc6)) (q (w 0x1b8a51dc1371473 0x1a8c2644a3d8d7a 0x132435283d4947f 0x21d44394a41898e) (w 0x291609b84bc9487 0x131e26386890999 0x12c2266c551077e 0x292608c8a47873e))) (q (q (w 0xc84525c0f70591 0x1c4451e4a4d8d02 0x294634286e2949f 0x12ba3b5c8690ed5) (w 0x217c3b64a538226 0x21a43e24a558f52 0x296643187ec94af 0x206a52dc6bd0dcd)) (q (w 0x297e4398a5d90ea 0x214c3414a618ada 0xbc44a948538e8a 0x1ab2532c2ed14c7) (w 0x217c3d44a678e22 0x1ae1e3806a94d3 0x29ae41d8851100d 0x2002536ca0d0f49))))) (q (q (q (q (w 0x29be25c8a5d94ba 0x1f2c411c8251045 0x1e9a539c56d14e3 0x29de1b88a7594ae) (w 0x21f453cc8230ad5 0x136c181817294f7 0x1ce43d382ca82e7 0x136e1e284ca8607)) (q (w 0x12b253ec6790de1 0xbcc4b54a7f8732 0x1b92532ca65127e 0xd5c37a4a818d7a) (w 0x2a1643a87c29507 0xfe2543c71514b5 0x28343e14a898912 0x2a3608988ce9517))) (q (q (w 0xb8a547c3990969 0x12242c44a918f62 0x1a6c34f89b69527 0x2a5e089893e952b) (w 0x1baa54cc11312d5 0x2a2c1bc4a9b8c42 0x1dbe3a0876e953b 0x1fca54fc11312dd)) (q (w 0x8dc20187991032 0x2a8e06f801a9543 0x6a552c1090035 0x19243364aa7878e) (w 0xc5c3734aa98c42 0x8dc39b879a9557 0x2ab624d84ae8f37 0x1672557c9ff0971)))) (q (q (q (w 0xcf43734ab18cfe 0x1d4e42e87529567 0x12ba546c10d1519 0x147c20a4ab58a42) (w 0x10b41fc4ab78a1a 0x21a43d34ab987ee 0x24d44c6801a9577 0x148c31386ea931b)) (q (w 0x2af641287ac8a47 0xe6428f81070969 0x2a165428872957f 0xe245534ac186f2) (w 0x2b0e30a86ea954f 0x20a4562c8751069 0x2b2635b86f4958f 0x13c2565cac70b7d))) (q (q (w 0x145c2bf4acd8d7e 0x1e663cc8236959f 0x2b464a482f31381 0x19aa569c4e50b05) (w 0x10cc20a4ad5886a 0x5d42784ad789be 0x1a143734ad9894a 0x2b764ff84ba95b7)) (q (w 0x2b7e09f813d0035 0x23ce47588f30035 0x265a570c4ff031d 0xdd2571c3cb0782) (w 0x1ec41734ae59516 0x29a44354ae78e8a 0xcbc36982c915d3 0x28ca575c0f709fe)))))) (q (q (q (q (q (w 0x217c4354ab7956e 0x2bbe57486d295db 0x4645524af1859a 0x2bce27f86d2954b) (w 0xd1c1fd803505b5 0xe6425a851d085e 0x127424f84150036 0x138c34c4af58d2e)) (q (w 0x6c20a82c115ef 0x12c4257839f0732 0x12d257acaa515ea 0x147c1cc8af9822a) (w 0x127424f84150036 0x147c5474afb956e 0x2bfe24e841515fb 0x6a580c6330cdd))) (q (q (w 0x26da581c111020a 0x2c161ba83570e2e 0x2adc1d284e30a49 0x1322583c4b1095e) (w 0x2b5c2574b098936 0x2c0e5818ad78962 0x90c27486fd0d91 0xb4c34c46fd848a)) (q (w 0x1bf612286fd15ae 0xd544f78a8b05c1 0x2c2e506886485c3 0xca408e82e11149) (w 0x2adc37e88a31482 0x91417a88c30936 0x126c58184c885c3 0x1b4c58582e28dfb)))) (q (q (q (w 0x2b7a520c6b106ae 0x2b7e24d815b160e 0x1a62583c7171189 0x4f425782c30db2) (w 0x1b6624d86fd02b6 0xdd2585c35705c5 0x2b941714b0d8f86 0x2c1c588c357161f)) (q (w 0x228c4568321056a 0x22fc4558ab705de 0x2c4e24d81fb039a 0xdd452bca5710cd) (w 0x1e9c4348786962b 0x1e2442f87c6962f 0x13043a1880a9633 0xe742d84b1b8f76))) (q (q (w 0x6c21a8af8963b 0x127424f86e9082a 0x228c3608ab70a42 0xc5c19183211186) (w 0x1b1c34c4af9917e 0x2c8624183fa963f 0x45c57f4b238732 0x8e41218af5156e)) (q (w 0x2bbc1634af58426 0x2bfe19784ff15df 0x2c8a592c21705e9 0x2c8e59288ab0452) (w 0x2312593c3211621 0x2cae2988b298e1e 0x2bd60e682ef15e9 0x1ea425c86810591))))) (q (q (q (q (w 0x21ac3a2873b1002 0x3b429886d310ca 0x12bc462832f09fe 0x1afc27186c31186) (w 0x2c3a596c49d0d5e 0x2904462870f0696 0x13cc28588c3065e 0x22b445f8ad7095e)) (q (w 0x2cbe24e86990566 0x12b426f8b111651 0xb0c1cf830b15f2 0xacc59780df0036) (w 0x105424e8b2d0d32 0x228c57a88ad1646 0xf141e088b515f6 0x73434e83ab0712))) (q (q (w 0x17342e3806903f6 0x231257cc8bf0b96 0x2a8a591c7111622 0x149425684af007e) (w 0x158434c82b31646 0x2a8e0c081fb039a 0xb8c25c834b1655 0x2c1a594c7b11002)) (q (w 0x1d1443286d30d62 0x2c8c46184ff1652 0x2a8c24882b50d5a 0x1a40fd83ab0712) (w 0x1c743564aa38d5a 0x12e429988a4960f 0x20043d482c90d02 0x219443587450e76)))) (q (q (q (w 0x13fc25786d301da 0x1abc58388c30a4a 0x103422d8aa30d1e 0xeac1c484b707a6) (w 0xc840c080690ac2 0xfc06d801a8f53 0x13a425684af0992 0x2c4a551c49b09c6)) (q (w 0x22d41e58b13964a 0x173403483890f52 0x1a743568af90b96 0xf4a3d4c8ad0b8e) (w 0xe243d484051626 0x1a743568af900d2 0xd5445247a98b8e 0x21943a287b105c6))) (q (q (w 0x7ec15a83230da6 0x148445688c30d5e 0xe243478a3309e6 0x1ea44518069039a) (w 0x100c52c88469467 0x2c8e1ad8b138c7a 0xe241e9849b156d 0x2aba594c069039a)) (q (w 0x1cec3a088791012 0x14c417187b50f72 0xc8c587473b86ae 0x1c4438788c30696) (w 0x22d415a873b118a 0x28cc59483cb08b6 0xeac45687a91146 0x2be445f85cd03f6))))))) (q (q (q (q (q (q (w 0x1d062e3869d0d5a 0x1ab23d4c32906f5 0x217c4024a338e2e 0x12e4557c879100b) (w 0x1cec33d86811506 0x2a8c364473b8a62 0x1c7417082b30d32 0x1cec45a83cb0936)) (q (w 0x84c1218a33118a 0xe24356874105de 0x7ec0e6869d0756 0x22fc2e585c700d2) (w 0xd741bc42e195f2 0x1f8e42f87e28e83 0x2cae1f28af9903e 0x1af43824b2d8ada))) (q (q (w 0x2cc642f87b4965f 0x1bd41718b3390f2 0x2cde50988a4966b 0x1cb259cc0811101) (w 0x1c3ca8b3b90ba 0x2cfe19d824a967b 0x2cfa3c4c85f0f11 0x2cec3f74b3f866a)) (q (w 0x159259dc403000e 0x219c3694a199432 0x13fc1948b418e72 0x2d1650b86d29687) (w 0xad41634b478ade 0x2d2e33b859a9693 0x16b25a6c5310971 0xd5c1bc462d8c5a)))) (q (q (q (w 0x2d4615a82e2969f 0xcde19b833f0495 0x1bd219fc1db0b39 0x1cdc39a4b5394be) (w 0x1cde16080ea8e6b 0x29ee509853914f5 0x20225aac81d0ad1 0x2d663dc8b57904a)) (q (w 0x2d425adc1db043d 0xd5c59a4b5d86ae 0x2d8635f869896bf 0x2cd25b1c6b10da5) (w 0x2d96358853906ca 0x15ba5b3c1d30595 0x21943694b69942e 0x2db6538837496d7))) (q (q (w 0x29bc2b44b6f8ad2 0x2dc658a86d294df 0xb2453aca7506e9 0x2d165a2856896e7) (w 0x98633982610cd5 0x12fa5baca5d0ad1 0x1a743564b7796b2 0x18ca5bdc5c716f3)) (q (w 0x84a5bec66b04c2 0x92a5bfc283044e 0x295c3684b818d8a 0xad41918b109707) (w 0x2e1e09784be970b 0x12fc5c4cb5905cd 0x14c45c5c12f056a 0x28160948a04971b))))) (q (q (q (q (w 0x1d825c7c8250fcd 0x2e460ab87618e86 0x2e4e397872d000d 0x55a548c7451521) (w 0x128458f49f993f2 0x2e5604183e2963f 0x23525cbc6150cdd 0x222a5ccc8cd0106)) (q (w 0x1d0c3c74b9b88ea 0x1eee3a187ba8f1f 0x2be41f04b9d85c6 0x1d0c3d74b9f8ade) (w 0x1ebe59e82368e87 0x2e7a59ecaf90add 0x1e5411b4b9f88ea 0x2e8633f82e28f2b))) (q (q (w 0x92a3f7c7ef0805 0x1b5a19cc3390666 0x1c5c4f34ba394ae 0x1c5c38e89ec974b) (w 0x1e9c4348758974f 0x2eae41587869753 0x2eb61ab8a9d1615 0x1d743f2c8510fc9)) (q (w 0x2c2c33d8a82975f 0x2ec63a287b110e6 0xde25d9c56d1036 0x1fc4444bb58f8e) (w 0x27dc2b74bb78106 0x1cbc3968a1e9773 0x2ef631785ae9777 0x1bd25dfc12705d1)))) (q (q (q (w 0x2f0e5858bc18cf6 0x1a5e2ca0f02a9 0x2efa393c7290e4e 0x28243d2472986ca) (w 0x1e2e428878a978f 0x2e2425e4bc98eba 0x2f2e09782b51713 0x2d525c0c6131701)) (q (w 0x23da5aac7390a4e 0x4ac0aa4bcd96ca 0x1cb450f8007179f 0x217c3ad472d8e5e) (w 0x5443adc7c70e5f 0x4740768150943f 0x2f4e1aa82e897a3 0x2f562988b751699))) (q (q (w 0x2dfa5ebc6bd0e0d 0x2ea41654b7f839a 0x6242b44bd982ae 0x2f76036815497b7) (w 0x2f7e07684f3095d 0x1a741c483c115e9 0x2bd62e585c700d2 0x2dea5f0c5311765)) (q (w 0x206c2b44be38e3a 0x12f434082e697cb 0x1b2438b870c97cf 0x10345f185cd0d3a) (w 0x1a41c483d308b6 0x2fae1d385b097d3 0x127c5f6c01b1602 0xb3c16a8be90d32)))))) (q (q (q (q (q (w 0x172c2e685c70d3a 0x90c11c8be3039a 0x115420282830516 0x91457a838907a6) (w 0x1a0425e42cf80d2 0x1ec44008be697d3 0x126c55b83469003 0x7341c482cf0796)) (q (w 0x90c11c8be300d2 0xb040a042cf848a 0x10cc20a84e30d32 0x2b5c25784b10992) (w 0x172c34e83cb0936 0xe240e68069154a 0xb045f64ad7848a 0x7c45804be785a2))) (q (q (w 0x12c42d5866e9603 0x2c0400d81f5093e 0x17342e38be705b6 0xbbc0e68aa50b96) (w 0xb3c141823917c6 0x2b5c1e98455080a 0x1a41228af50712 0xdec3ad8154859f)) (q (w 0x2bd6041815495af 0x73417782cf0425 0xd5c5b842cf80d2 0x3e40ab4b018d62) (w 0x2fb60ed822097cf 0x13225f7cae516a1 0x2fc62b4811d0a4e 0x278c1908ab711c9)))) (q (q (q (w 0xe2415a8b851622 0x126c03481fb039a 0x26d255bcbe30796 0x2bec1e94bf3971a) (w 0x2bee03481cd0712 0x2fcc15a8b8d1799 0x7ec1708be3156e 0x19ec3694ab78756)) (q (w 0x219c5e6c2c9171b 0x2074433c7390f4e 0x2fd63e2837497e7 0x1e9c38787390696) (w 0xc8c57582c90d5e 0x2d543d34bf781ee 0x3dc19182c917ee 0xf145944b5589fe))) (q (q (w 0x2ca65d28afb95f6 0x2e5a5f7c32317dd 0xdec3688b978532 0x20043a287c310ca) (w 0x26dc5e5812f0cf2 0x2ca422a83cb0e2e 0x17342e381fb0756 0x200619182e1156e)) (q (w 0x200455b871711cd 0x126c5f882e69003 0x1ce44db87b1103a 0x1e943d38bcb0e8a) (w 0x2d5457582c90cf2 0xc8c40080f709fe 0x17340fd869d0756 0xb8617082b5156e))))) (q (q (q (q (w 0x1ce63af8abd0591 0xb8655b82e1174d 0x1d1625f8a5d0ad9 0x12d23d3cbaf02a9) (w 0x20c4764801874e 0x14c44ab4ab791ea 0xcfc4e84abd928e 0x2d5638b896e9653)) (q (w 0xb845d7c95f0e76 0xf2c16783ab03f6 0x2e444134bf196f6 0x2d525c8c56901da) (w 0x2fde27f83291602 0x25a457d88cf12da 0x1ab41678be305c2 0xb3e34e85c717e2))) (q (q (w 0xb8643787ad1799 0x1cec4af83cb0db1 0x84c388824312de 0xbc4179896d12d2) (w 0x1a740e681fb0d5a 0x171c03483890756 0x32236cc2cf0b96 0x21d43c24afb8122)) (q (w 0x2fc638e8672979b 0x241a5fcc49f1569 0x2e9c3564bfb86aa 0x15b4223863c97fb) (w 0x211c48285390dee 0xc6411b879310c6 0x24dc1bc8b11053e 0x1f0c1ab82b513c2)))) (q (q (q (w 0x21e43d888751036 0x7ec5ae87b510be 0x2ffe151889e8f6b 0x84c4aa826f0f69) (w 0x1ed603481cd05e6 0x2e9a600c1371209 0x1b6416785b70f6a 0x171c34e86ad17c6)) (q (w 0x1ed61aa8b508db3 0x1bf25f1ca75058d 0x2e1237ec3890796 0x1a62601c6d903f6) (w 0x2c3a188c3130622 0xc8c587c2b506aa 0x1b640fd8907180b 0x296440b4c039806))) (q (q (w 0x152e2a588178806 0xdea52cc0a715f5 0x2d6425e4c078546 0x1c5c6014c0985d6) (w 0x2c0c56f870e9807 0x84c122828b0dfa 0x1a740e6849b05e6 0x15842e680690712)) (q (w 0xf2c16786d90d96 0x1a641598b648b9b 0x1bf44b78adf11de 0xbc44b4849b0b9a) (w 0x1a740e681fb0796 0x15842e580690712 0x300c36c86cb059e 0x7ec1788bae8b97)))))))) (q (q (q (q (q (q (q (w 0x172c60182cf0756 0xd1411e8348859f 0x1a7416786ac868b 0x29b416442cf8b8e) (w 0xde454582e88693 0x172e1c784b48b8f 0x27122e6c51511cd 0x1b665bd82cf0e46)) (q (w 0x1b6237eca1f06f5 0x12c236ccb7b0e2e 0x27bc47c470f8936 0x2b7e43a8828943f) (w 0xd7437a47b18f62 0x19fc2cd4b038a8a 0x2f145df4b7b8596 0x300e1ab8baf824e))) (q (q (w 0x12fa5e4cbc902ad 0x16ea605c3b10a8a 0x53a606c4bd0cfa 0x5b45504c0f81da) (w 0x2b7c4394c1182d6 0x2b7e42f887890e7 0x1a742ee858f0ba9 0x3056327824a9827)) (q (w 0x1b44576caed1059 0x30662a884c4982f 0x132a60dc4a30995 0x4740a74c1d8936) (w 0x20c03e888e829f 0x18dc31c8aa0983f 0x308e33e85be9843 0xf8a552c3891549)))) (q (q (q (w 0x15144fe4c259416 0x30a634084c0984f 0xbae3db880705d6 0x19fc412883d0b7d) (w 0x202625e8c091012 0xd9409b854505d5 0x30ae240858885d7 0x2682416c85f1059)) (q (w 0x185437249a18bf6 0x2b7e56f8838985b 0x20ea617c8070971 0x11f42c3483b90a2) (w 0x11f42a885869863 0x20d65e688349867 0x1762058c0b11821 0x21444174bcd8756))) (q (q (w 0x30d601b84b0905f 0x1b9261bc5130dd5 0x17c2ea4c398c42 0x20943f383e49877) (w 0x30f608984b08fcf 0x1c1a61fc8770de5 0x126c61e4c418d1a 0x311621e80ac9887)) (q (w 0x275a39ac735000d 0x1a842e84c478406 0x312e2a684c69893 0x2022626c553098d) (w 0x2a1437b48098762 0x31462c685bc989f 0x51a629c553147d 0x130262ac00b0012))))) (q (q (q (q (w 0x1f3262bc87d16ae 0x21fc1bb87cd8f9e 0xec42c685be86ef 0x12242f283f898b3) (w 0x514008814298b7 0x51642f88388287 0x173a41cc513095d 0x1f3c3bb4c5d8b1e)) (q (w 0x317e35886f28eef 0x2e0262dc3c918b5 0x318638687090c92 0x318e4ec832911b9) (w 0x31964d2832911a9 0x1abc172834b0e11 0xd745604c678cf6 0x1a143864ac1984e))) (q (q (w 0x4dc47e470b8e16 0x31a62a289fa8e1b 0x72c01c826503e9 0x8560e6821498d7) (w 0x1b22161c1cf0585 0x183c32846c98c26 0xf5e1c483d68ca3 0x16421eac38907a9)) (q (w 0xe241e94591871a 0xea61c383a887a7 0x18ca109c1cd0425 0x72c0fa46338c1a) (w 0x7ce0e581f283eb 0x7e20fbc1cb03ed 0x1a7c35641f98396 0x187e302861e98db)))) (q (q (q (w 0x82a30ec6050c39 0xe0c24c420b838a 0xe5e1bf83968933 0xef21dcc3810771) (w 0xe041dd43bd8702 0x78e0e181e28777 0xe5231fc6070c7d 0x181c31e439586fe)) (q (w 0x7960e181e48c7b 0x29620f3c1c303cd 0x4a46054a598366 0x31be09b8bd29817) (w 0x2a8a513c411144d 0x181c6104aa38822 0x288e00a8a229843 0x1a510c1c31441))) (q (q (w 0x1cac00347338e66 0x1e39880068e57 0x8da017c73d005d 0x1e4c11b47318f22) (w 0x8de3cb82368e7b 0x100a182c7bd0609 0x1fb420147918fd6 0x1e5e3f884028f27)) (q (w 0x100a3dec7f30805 0x1fdc21544038fea 0x12663ff84988857 0x1a0a26ec80d09b9) (w 0x215c34147eb90aa 0x1fc642d86828fdb 0x1dca341c8590d05 0x21d4182477390ea)))))) (q (q (q (q (q (w 0x10ae434842a860b 0x1faa26ec86909b9 0x214401747eb90d2 0x1fb642f87ec805f) (w 0x1dd23afc8250ebd 0x1f3c3b84775904a 0x1f3e43087d68ee3 0x1e42398c8610e61)) (q (w 0x218c395479190c2 0x1cf6431873c8e57 0x1dea3c9c8630f25 0x21743c0477b90ba) (w 0x1f4642e87d08f03 0x1f723ebc85d0fb5 0x212c00347db9096 0x8de4258236800f))) (q (q (w 0x1d2a3cbc84b0f2d 0x20643a8474b9032 0x1d9e40c87668ea3 0x1ff23e9c8190fa5) (w 0x206440947dd9032 0x1cce40c87328fe7 0x1da23dec8190f79 0x1f043d147698f82)) (q (w 0x102e205801a8f47 0x6a1c5c38b0035 0x244c00d4387870e 0x1fd64c4801a8f83) (w 0x6a1bec37d0035 0xe3400d43898712 0x101e203801a871b 0x6a208c4110035)))) (q (q (q (w 0x25fc00d47f79286 0x1ffe4b9801a8ffb 0x6a406c9910035 0x25dc00d4813932a) (w 0x20964c1801a9033 0x6a425c8b10035 0x256c00d485192f6 0x6e469801a90ab)) (q (w 0x105200cc0190829 0x3c20a4857922e 0x5600a8414801f 0x164220ac93110ad) (w 0x7043e0459183a2 0x1f0649787f48383 0xe321bec91506f9 0x242c3fb438d83a2))) (q (q (w 0x1fde49387fc8feb 0x20323fec91b0ffd 0x24f440947ff9272 0x204e48f8818901b) (w 0x212a40cc92b1049 0x248c42848259152 0x214648788549097 0x289a00dc8cb0035)) (q (w 0x1a1455148558812 0x21660048a2290af 0xe2a42dc1db16f5 0x191c42ec015001e) (w 0xdc242fc49f144a 0x21861aa8a3b1516 0xb1a431c1db0b41 0x2172434c1db1562))))) (q (q (q (q (w 0x1834313885f0aaa 0x12bc51b849f093a 0xe7c1c5485d8a26 0x144c25784b5093e) (w 0xc8419188e490bf 0xae415b87ae90eb 0xb3416481d91163 0x17c41ce83fa91a7)) (q (w 0x20ac43449138912 0x644c648699576 0x245e4ef800f002a 0x24c61aa813705c9) (w 0x21fc4a1c7bb05c9 0x188c242866a92b7 0x153c2aa801492e7 0x25ee1b28a3a92ef))) (q (q (w 0x25fe08281110fe9 0x260e24485ff07f1 0x26264ae83b112c9 0x2cbc384829306d1) (w 0xecc5c949918d7a 0x265625d84bf092a 0xe4405184710855 0x24c2051c6170a02)) (q (w 0xca4467442b856a 0x11f42bf44718646 0x23d2513c5551447 0x2c40d84aa386aa) (w 0x2c60d880b3035a 0x28ea059c32110c1 0xd54430c2b50692 0x2dee09389029563)))) (q (q (q (w 0x12ca638c5210dcd 0x2c6410f4c73871e 0x2cf659e83e698eb 0x31de0ff82050f5d) (w 0x2e4a63cc6bd0e11 0x14ac5644c7b8242 0x31f61018c509593 0x88a63fc52d0ad1)) (q (w 0x2cea640c15505be 0xaec3d74b3b8242 0x320e11082e303ba 0x32160e281c3043d) (w 0x32063c787611901 0x321e03b80710e69 0xb92644ca5f0ad1 0x1e6c39a82bb0242))) (q (q (w 0x7740eb820103fa 0xb92645c2250446 0x323e0908c8d857a 0x321e6478c871915) (w 0x31e2645c52b0ad1 0x16543f54c918d46 0x554112822305ba 0x16562ab891685bb)) (q (w 0x1efa649c6c10dcd 0x1d3a11bc331046e 0x3fc0958331800e 0x5541128c8f0052) (w 0x1d843dd8c8102ae 0x13dc645474f8f1e 0x322e21b80ac8f7f 0x148464ac117095d))))))) (q (q (q (q (q (q (w 0x4840778150992f 0x32045dd87949933 0xc941bc834d06a6 0x1e3c64287cd06f6) (w 0x16fa5ddc7611932 0x326e2c68c818406 0x32761b285390ded 0x327e084811906f9)) (q (w 0x32863dd878f190d 0x281a651c4390dcd 0x142c48b4ca5877e 0x1af454086e70872) (w 0x32a628e8a7e994f 0x1cca655c119095d 0x8041734cad81de 0x3c00a880c995f))) (q (q (w 0x166c4924cb193ce 0x31ea659c1c30392 0xf1446e4c7b8256 0x2f442644cb591aa) (w 0x15b42798527095e 0xb925e8c49b0ade 0x14e44814cb7824e 0x32742298c109973)) (q (w 0x1dd443c81b1035a 0x14e41b287b91662 0x2cc6521875688a7 0x86c33d814d0dea) (w 0x3b4229872905ca 0x49c27984fd095e 0x6b2229c53906ca 0x32f643f8cbb8eee)))) (q (q (q (w 0x1eec516ca431459 0x278265fc8271036 0x3306302860b0da2 0x1b3a661c0ed095d) (w 0x126c64a4cc58c16 0x332635a86d2998f 0x55a665c0ed0961 0x1541104ccd81da)) (q (w 0x1e3c3b0807102aa 0x1e44420861e999f 0x1814129841d19a3 0x94c3028cd099a7) (w 0x3356398879c99a3 0x131266bc02b0b41 0x187a66cc6a5078a 0x1cd43ea461f84a6))) (q (q (w 0x1c4c5974cdb872a 0x55410d82e699bb 0x55a66fc7610f76 0xdfc5ca4ce18056) (w 0x1c4c6484ce38702 0x339633f85be9923 0x100a673c1271209 0x9c417447a38f46)) (q (w 0x18146624ce984e6 0x7140e18220998b 0x33b612886d699d7 0xc746644cef8c32) (w 0xcc619880fe9993 0x314202bc0570b7d 0x16ea678c27704e2 0x112e2258cf388a2))))) (q (q (q (q (w 0x1f540ab80830729 0x338267ac7350662 0x35439a4ce180ee 0x8740ee815702aa) (w 0x15e02a805699ef 0x19ca30fc41d0c3d 0x16342cc4cf98c82 0x33f60b881ae99f7)) (q (w 0x1fba66bc1dd19ad 0xff423b4cff88d6 0x109c2d043fd87fe 0x3bc2824d018842) (w 0x1fbc3cb8b931022 0x338459d8cde9a07 0x166c2d0867f0c12 0x333c6808cd11966))) (q (q (w 0x181c37846098ec2 0x1ae437a4b3b8c16 0x9d40d84cb386a2 0x163402b4ccf84e6) (w 0x337e24d84b299a3 0x1bc2670c08307c9 0x341629a856d088e 0x15b2683c35106e9)) (q (w 0x1041c34d098892 0x343666388c69a17 0xd3e18e834f06e9 0x6aa67ec27519f9) (w 0x2f3a13ac27304ea 0xa41104bcf80e2 0x6400a87f69a1f 0x94c6764d11801e)))) (q (q (q (w 0x77403b822499db 0x345624d84da9a27 0x54268bccc711cd 0x19dc6824d198ebe) (w 0x126c08b84b29a37 0x342e0e58d0a9a3b 0xde268fc5350de9 0x1ae4379435986b2)) (q (w 0x348e09382e69a43 0x349625884330a49 0x2a02693c647165d 0x296a694c33b0c52) (w 0x641c44d2b8e26 0x1ef4421861c9a5b 0x34c6427863c9a5f 0x1e62683c31d1a0d))) (q (q (w 0x34a2699c29b053e 0x544094d298e26 0x34d64d88019001e 0x2be62b68af907cd) (w 0x34de3e18a430de9 0x34e66648a571a0d 0x34ee1bc8b190445 0x5ba69ec1fd06a6)) (q (w 0x1cbc0aa81270242 0xdd43e187c7060a 0xc7435a834d0576 0x5bc6998ca082df) (w 0x100c1f387690fd2 0xd5c29a85630f7a 0x20c27a84fb09fe 0x1ef46838d329a7f)))))) (q (q (q (q (q (w 0x21fc23587cd0e9e 0xba6a0ca8315f2 0x107c0ee807719ae 0x2f3c2b78b930832) (w 0x1d844168823191e 0x21ac436886f0f76 0x2a8430b86cf10e2 0x107e14d829f0f2a)) (q (w 0x1b3c64386170805 0x1f1c5068a150f12 0x107c1bc87c30f8a 0xd5c35885350a56) (w 0x3224541441f9a72 0x238a643c41f10db 0xe641f94c898652 0x155c02d89170906))) (q (q (w 0x1a8c65284c50996 0xdd266bc3c70936 0x2cac2b74d398f9a 0xd6c19287989657) (w 0x350e1bc837b06a2 0xc6c69bcd3706e9 0x203c1a886b90a0a 0x337a6a2c7911542)) (q (w 0x209c1c78761199a 0x340a666c56d15f2 0x55c689822300aa 0x1f1c397878902aa) (w 0x1ef440785051a86 0x2a8266fc0830f22 0x1f1c1ba4d039966 0x323c3964d138e5e)))) (q (q (q (w 0xe443dd87610fde 0x15bc59e88270726 0x1d6c0ab472d8106 0x351e52186f69a87) (w 0xbe2627cc4f06f1 0x352e0a48d49842e 0x114e14d829f08a5 0x311a516ca0d1459)) (q (w 0x20d41114c478bb2 0x1d743f283e69a9b 0x35460aa84751a9f 0xf8a6a9c68f0959) (w 0x2eac1104d558726 0x2eae2c682030b3a 0xef26abc3e3077a 0x2b1463e87d7179e))) (q (q (w 0x206c37787ef0ec2 0x15bc3968391104e 0x14d40418b2b167a 0x147448b46ef8a56) (w 0x356610182208e5b 0x1be43a5884d0c79 0x80c0fe867b016a 0x6c439482e500a2)) (q (w 0x1d5c3b98a0d1486 0x1461b2812702aa 0x16fa5e2cbc505d1 0x80c2c68c7d089a) (w 0xaf41b087ae9ab7 0x49c69182e90576 0x87c129859a86c3 0x1e3c415836103ae))))) (q (q (q (q (w 0xd8641f88370f76 0x245a66cc49b19b1 0x284a691c47b0906 0x357e3948d5d9666) (w 0x157407684df095d 0x175c3b08643029a 0x357c50981fb10fe 0xea26b0c6ed0ac2)) (q (w 0x358e25784b10866 0x2d8a6b2c00b0212 0x35940a04b15962a 0x126c26484c500ce) (w 0x86c3944d678d3e 0x86e3e687bb06f2 0x359a6b4ca0f191d 0x11da6b3cd4b0292))) (q (q (w 0x2f442b487f90836 0xee43af88230f9e 0xba42df8d5b0f72 0x26742c6820306c2) (w 0x267c48c869f0bc6 0x21fa3e7c12712e2 0x1c5c4d38a130436 0x1dc04187cf18da)) (q (w 0x1caa3e7c07d00e2 0xee43af87d91932 0xba42df8d5b0f72 0x26742c6820306c2) (w 0x325c6368b990bc6 0x126c3e789a50e3a 0x24640388077042e 0x49c0418971133e)))) (q (q (q (w 0x20c10b8ab71546 0x266c6a58d670a4e 0x14e44f643618106 0x350c1bc47cf920a) (w 0x2cfc31486e48ff3 0x19c0a04ab78496 0x2d125ccc4c9098a 0x326629c8bd18d62)) (q (w 0x12b425884f31721 0x350e00783a89723 0x35ae25784b10866 0x1904382868d0ba1) (w 0x173a6b6c5e30e2e 0x190416787050d1a 0x35b638b85e31ada 0x2dc26b7c7bb107d))) (q (q (w 0xdd25b8c4ff0652 0x14ac3de4b839706 0x34fc20f4d718a6a 0x2f3c67b8220883f) (w 0x33de3b0878f1942 0xba269ec29b1a79 0x14ac3f74a0f941e 0x34cc16e4d3f8a6a)) (q (w 0x1a0415d87610f1e 0x2b2459a887f10ee 0x2ecc23587ef0d6e 0xe4463d87331a7e) (w 0x2f1409581210726 0xa7c64142dd86ae 0x1fa43a787bb0f1e 0x11bc37783e709fa))))))))) (q (q (q (q (q (q (q (q (w 0x2f1409581211a7a 0x355a6b9c2dd06ae 0x31ec67b81dd0fd2 0x35cc69f84030fae) (w 0x2f1409585350a56 0x320a67bc2dd06ae 0x1e3c415859d03ae 0x21fc43b867f0f76)) (q (w 0x2a82641c6f5166a 0x1adc5888bad04a2 0x11bc641867b0d72 0xb7467b8bb308d6) (w 0xd5c5e281210256 0x35a40aa4bb39a7a 0x33d2641cc7b1726 0xdd4647815717b6))) (q (q (w 0x1f343dd87611046 0x2cb25edc87f10fa 0x1bdc3f7844d08d6 0x320c69f8bdb1592) (w 0x11361ab83930722 0x32845218d211a65 0xef45ca87e90fbe 0x100c42687d70c7a)) (q (w 0x14d41ab8d711a7e 0x8643044bdb8a56 0x1fa43f0874f1056 0x11bc37783e709fa) (w 0x34f429a852b17b6 0x2ecc100844d0406 0x2a843df82368c13 0x92c43e82fd1046)))) (q (q (q (w 0x18a431a86450dee 0x94414c86750ce6 0x2cd217ec37506f2 0x175a377c6b90576) (w 0x6c23a7c64315c6 0x1cbc3b9881f1a12 0x2b8e09381550eae 0x14439782a31769)) (q (w 0x1460938ae302aa 0xdc2571ca910f09 0x646584bb59632 0x351c40d4bdb93ce) (w 0x2e4624d8b909907 0x1d6448286af1685 0x55c4638d2b0d32 0x3b408b84ab0b22))) (q (q (w 0x35ac16982d70bc6 0x155c2ac8c6d1202 0x2e4424d869f0e2e 0x32864838b438a4e) (w 0x2f0a658c35706aa 0x2ab25e1ca0d1486 0x33de0768cf589e6 0x206c0ab8d098ad2)) (q (w 0x49c6508bc30eae 0x352c2938cb1178a 0x1c5c2f18c6c9787 0x23726a3c9a7133a) (w 0x6b41ba8569030e 0x1dcc3e3881f022e 0x27543ab872f1ad6 0x31b409385e302aa))))) (q (q (q (q (w 0x1c5c2ab85591686 0x34ca5a1c49b0a4e 0xde41a780b50e96 0x1cbc3b987c70362) (w 0x328409381550eae 0x276c2f18c6d174e 0x11d42358b4313ca 0x2e441c78cb115f2)) (q (w 0x31b25a1cd470a4e 0x263c6a24ca18e2e 0x27ec59d8569053e 0x290c41083791592) (w 0x1fa43ef87e50f9a 0x351e43f86f69a8b 0x21240aa87610c7a 0xef426587d7023a))) (q (q (w 0x62411b43bd8756 0x2cec2b4829f0d72 0xde41ba81570dea 0x1d8452188210d96) (w 0x1f7c3f28d450f9a 0x11bc1de8b950fd2 0x23d41c78af908d6 0x1a7c162849b1722)) (q (w 0x2d0c02885271a96 0x32c40e281fd0402 0x149c6a58bc30406 0x8de52189fa80a3) (w 0x1466b3836100a1 0x16fa1b0c355175d 0xef62c682031a9a 0x15a23ebc7111501)))) (q (q (q (w 0x13fc2b447e989e6 0x55c4fb856c9043 0x45c08c801a9093 0x28663588a189687) (w 0x34b25c8c6b1190d 0x18ca5d7c3bf078e 0x31c33782db04ce 0x2e5c367419d833a)) (q (w 0x21dc3e68a1506f2 0x1574541846110fe 0x14345d784c50a4e 0x343425884f30866) (w 0x240424d8a49022e 0xd5c35888c711d6 0x1c5c2468905120e 0x2e5e34f85610e3a))) (q (q (w 0x2f0e358835716e1 0x1c7438b8905120e 0x2e5e3558885172e 0x68616d8c6b0341) (w 0xce40cf82a90199 0xb04071819d0342 0x118c045880d033b 0x131426583f908c2)) (q (w 0x10cc2868bdb175e 0x292408b8d170962 0x279c49e88e70936 0x1a7c10b88a1091a) (w 0x1c5c38e86ab00a2 0x1f743cc419f9a96 0x185c30c844908ee 0x3314367856b0576)))))) (q (q (q (q (q (w 0x285441182e50362 0x21dc43e87bb0eee 0x27f40e281fd10fe 0x49c29c86b11abe) (w 0x6743ff41a186ca 0x157423084630116 0x2ebc26284cb07f2 0x14340d0893913c6)) (q (w 0x12c4556839909e6 0x1a7c10b8561022e 0x123424d8a4907b2 0x86c6b08cd8833b) (w 0x80c43f88dd196a 0xf644728d5f13fa 0xd94093849b0a72 0x271c10d8d608893))) (q (q (w 0x2ebc101887f098a 0xe642868d5f13fa 0x2ab449389cb139e 0x112408b819d0962) (w 0x14e434f812706ca 0x6820cec49b1492 0x220c44f8cc709e6 0x67c1ec819d112a)) (q (w 0x2e5c355871d0e2e 0xe1a0cecd4b00a2 0xe642868019002a 0x278c08b84b1155a) (w 0x126c524893911ca 0x1f0c50682e4833f 0x321e1ba867b1107 0xd54093832916e2)))) (q (q (q (w 0x68265acba71963 0x60c0a641a189fe 0x49c3bb821b035a 0x10642cc421b86ca) (w 0x2a0c22386771a06 0x86c419887f193a 0x1f7442283fd0c3e 0x14e418d8d330f36)) (q (w 0x15ac14f829b0342 0x278449b898f08a6 0x27bc1bc881b0342 0xd9451687570f86) (w 0x273a0d0c539024e 0x1f0c4f781a10652 0xd940938539145a 0xf6424d871d196a))) (q (q (w 0x352c028819d172e 0x68624d8a48833b 0xdea10dcba306f5 0x22c1fc43fd94ae) (w 0x187e0848b4288a7 0x6c1c4850d0829 0x20345e187fe8fbb 0x28b61ab8a2c908b)) (q (w 0x17542e7828f0425 0x295e24683f8851f 0x11ec2ae4b438116 0x2e5e26283f909be) (w 0x23744ea850d0031 0x27446af88fa996b 0xa8c65a8203077a 0xf141df87dd033e))))) (q (q (q (q (w 0x2ab41cc8b970756 0x52430f809f0962 0x30c34f82170ac2 0x67e0d0849b00fa) (w 0x343468b81170891 0x132c02d8b97155a 0x1a7c2b0819f078e 0x164434c419f8936)) (q (w 0xf1420988570893 0x2ab41cc8b970a4a 0x5c16081090962 0x1a7c2b0809f108a) (w 0x1f760c081a10936 0xb4c20984e90891 0x1974556855d0bae 0x1941fc8b9708f6))) (q (q (w 0xf1c26284cb00b6 0x52438e819f0fba 0x30c34f82170ac2 0x67e35587170936) (w 0xfc2209c6110b21 0x142224c3f9006e 0x6760ce8d4b033e 0xd5c51687c306f1)) (q (w 0x1f7610185c6833f 0x34ea422c1090961 0x21141c448578406 0x68424d83c707d2) (w 0x32d665187d6972f 0x30b2686c11d05d1 0x17ec3564c2d862e 0x14434f819d1a2f)))) (q (q (q (w 0x138c36440519a96 0x34b6251838a833b 0x297e2b48a5f0de1 0x28f26a2c64716f9) (w 0x28ca51ec6270a3a 0x355e6a58d4d8d36 0x20c101836111ed 0x352c2f189ad132e)) (q (w 0x35026b0c0511aae 0xd5c5b88083083e 0x2e4427a84fb0d62 0xb74100844c883f) (w 0x25d448e82c5083e 0x26ac4cb8083135e 0xb760288d61136e 0x340c2b4829f19bd))) (q (q (w 0x1f2c52188231592 0x11ac23782fd0f86 0x26b42268af908d2 0x18245d982030402) (w 0x25d448e891f1362 0x20c69e89b5135e 0x26d438e83571356 0x265c6a582c505ba)) (q (w 0xb760288d61136e 0x178c4d682031765 0x24746a582c505ba 0x265c04189af12ea) (w 0x1446b089b71356 0x14e41ae8c4e85bb 0xe642208d3485fb 0x12bc25a8403093a))))))) (q (q (q (q (q (q (w 0x25d427984fb09ea 0xf0c69a441f935e 0x247c24f849d0716 0x12bc2798b90889b) (w 0xfe41cc839f089a 0x1f4448848d07f6 0x26bc4ba891d00da 0x1d3c1de89ac8c13)) (q (w 0x1f64699805d0772 0x11ec3c987bd07f2 0x34d422680450882 0xe641cf816f1026) (w 0x1da4344849f093a 0x13d420f84af096a 0x25d448e84f309f6 0x18245c883d9135e))) (q (q (w 0x26bc4ba891d022e 0x1ac45b888d705ba 0x26dc02883571356 0x17ec02889b51aae) (w 0x12ba0b7c2dd1a96 0x1a1434486e705ae 0x12ac16d43b98d5a 0x1b8422e81f507e2)) (q (w 0xee433a8bf10c52 0x1ab43448a490d16 0xfe220fc47b0e3a 0x20fc03685bf0756) (w 0x107c14c8bbb1a76 0x26b423d858d0406 0x1a7469a88d706ae 0x14742858521136e)))) (q (q (q (w 0x85c1dc8d4d0d5a 0x1c744d589af12ea 0x5bc16e80511a96 0x107e34d8a668773) (w 0x352c16e85fb0771 0xee609388f685bb 0x113624d8b970989 0x240a1acc29d06b1)) (q (w 0xebc679460986aa 0xe4430b85988e9f 0x49c1aa82e48ed3 0x299e21a83a88fb3) (w 0x210a225c44b0ad9 0xd540d84b918fa6 0x33541524b97824e 0xd4c10382e29767))) (q (q (w 0x335610482e69777 0x112c22384430b75 0x337e423863e8897 0x15b2679c2a106f5) (w 0x155c2624d3d8a6e 0x19042f285ce9a83 0x2f4e0938bd29aaf 0x173c36cc6d90ba1)) (q (w 0x1b426b0c69b0dda 0x11741ea4d678646 0x14cc47645c58b8a 0x35ce1ce81f49ad3) (w 0x2b26bac4750ad9 0xc606680cf0062 0x161a066c4730ad5 0x1fac43b4d7788f2))))) (q (q (q (q (w 0xdac121836c9af3 0xdb622d83d686d7 0x12d26bdc7210dc5 0x18843714d7d8a26) (w 0x36062e287049aff 0x222261dc05d1875 0xec45964d8388ea 0x285e50b856a9b0b)) (q (w 0x12ea6c3c4ff12a9 0x297425d4d898cf2 0x2d0443b4a5d8ad2 0xcbc4fd8d8b8d62) (w 0x10940c74d8d89fe 0x364633c8b449b1f 0xf526c9c08d0715 0x365626584c908b6))) (q (q (w 0x7d26cbc69f0946 0x35ca6ccc0410b52 0x2da436b4d73873e 0x366e61189f096d3) (w 0x367631281ef0b5d 0x367e2e782cf0ba1 0x16ba6d0c5330ad9 0x163c2d64da38b1e)) (q (w 0x35cc25a4da58bba 0x46408487f49b4f 0x36ae23486709b53 0x15a26d6c3b1097d) (w 0x163c6cf4b5396a6 0x16ea6d7c69d0bba 0x16fa6d8c4bf14d6 0xf141f84db394d6)))) (q (q (q (w 0x36de24d84ac9b6b 0x12b26dcc69b18f1 0x2b146064dbb873a 0x122433a4c0d9412) (w 0x36fe0c381ac9b7b 0x166a56fcadf0de5 0x124c52e4dc18b1a 0xdea6e1c4f50a52)) (q (w 0x37161938ced99da 0xb8a6e3c4890b0d 0x12f26e4c1c5038e 0x1d9c0b84dcb825e) (w 0x163c34c41718f32 0x12b401f84ae8ecf 0x1ddc1b281ac9b9b 0x373e509853910fe))) (q (q (w 0x374630085eb07a9 0x25026e9c0f702a1 0x375617781550106 0x13026ebcc9f095d) (w 0xdf26ecc545145e 0x37342578ddb81ba 0x28ba6eec4e509da 0x25026efc53106ae)) (q (w 0x178c2fe89811902 0x378641d83850702 0x315a6f1c6351b5d 0xe0409b8c270a8a) (w 0x4446ed4c578706 0x3796244857e9bb7 0x379e08a839f0969 0x2c326f4c48f0b09)))))) (q (q (q (q (q (w 0x1ac41ab8deb90a6 0xe0c2bf871b1326 0x37b619182b5070a 0x29161c183811489) (w 0x25f26f7c3c10b9d 0x37c60e981f10b3a 0x37ce35086410e09 0x14cc09b8cbb1015)) (q (w 0x214c5b54cbb948a 0xe141c182b50646 0x37d60da817896d7 0x4dc1c183811bb1) (w 0x37de2aa870a9bb3 0x3c1be4df98c8e 0x37f623e8dfb8032 0xcfa6ffc6a50995))) (q (q (w 0x7ca700c38506fe 0x1a9426d4e0384ce 0xe141c08c8089b7 0x37f62428dfc9c0b) (w 0x5fa703c39d0961 0xfda704c2db057e 0x14843744e0b878a 0x37408a837c9c1b)) (q (w 0x38463ec88f09c1f 0xb224a1c9431015 0x28ac3734e138e86 0x1af438885211457) (w 0x14c45174e1582f2 0xe0c1c0812f169a 0x373429081789c2f 0xdf470b89750936)))) (q (q (q (w 0x385670a899306ae 0x144c6e6868f1455 0x32ea515c37d0e3e 0x25d470cc8f106aa) (w 0x5e40888521155a 0x28ac4bc8e15115e 0x262c6ee837d02ce 0xe0403f8b9e9457)) (q (w 0x1d0c4194b9f86fe 0x132a70dc2cb1c2b 0x132270ec4c908b6 0x144c4bc4e1f8d3e) (w 0x388e65f85689c43 0x62712c355024e 0x38c07489871c3a 0x3745564e278d3e))) (q (q (w 0x264a713ce270a3a 0x10e44bc87d717aa 0xe0c1c084f30a2e 0x1ba421a84b29c53) (w 0x17ec6a64e299c52 0x168c32684129c57 0x1f5c34c86ad0e0a 0x149c4c9869b0e22)) (q (w 0xe0c1c08a6f17aa 0x39e27980e701d2 0x168e1648a550315 0x3a425780e71c41) (w 0x25d4714801901ba 0x3a406e89871c4e 0x214c3d282c881cf 0x37407488388faf))))) (q (q (q (q (w 0x132c22d855c94ab 0x23c46ec89750992 0xbbc4a04bd59326 0xd5c52a8bd49c43) (w 0x29564c980e301d2 0x645eac51d1559 0x32de15a8cb69c4f 0x28ea714c5211559)) (q (w 0x38b6260880b0f76 0x39c34286bd14a9 0x29563888db881cf 0x29126dcc5e916f1) (w 0xad449887b916ae 0x23c40bd833d12b2 0x1e1c1124a458612 0x132c22d8e269c5f))) (q (q (w 0x29144ba869f0992 0x38c07480dd130e 0x262c6ee8a2b01ce 0xcbc07b85a281cf) (w 0x10cc25845a3856a 0x126c6928aac9457 0x28ae51584ae948b 0x10a692cd25095d)) (q (w 0x3a41c5839f1be2 0x24546ea89711a4a 0x200c415838506fe 0x4bc3b0815500da) (w 0x202c3b8818d0142 0x25d41c083831b96 0x168c4ac8c9f148a 0x25e44c784ff02ce)))) (q (q (q (w 0x23444c7832911a2 0x349407481788143 0x28605088af1bb6 0x126c4ba81671c31) (w 0xcfc70a82c6831b 0x256415a832303b6 0x25f417982f11282 0xdfc0c684b1074e)) (q (w 0x262c073898f070a 0x264a0c6c37d1c1e 0x20bc2ce45a39a9a 0xdfc16387718f56) (w 0x342522c323070a 0x22342b78469055e 0xd4c5d94c9f973e 0x28541ba837b1992))) (q (q (w 0x327c413881d0f9a 0xbd410b8a4503be 0x244416282b50646 0x29164578b9f130a) (w 0x6645228e0912b1 0x342c01b8193032e 0x12bc27983a712fa 0xe7c4b8818d131e)) (q (w 0x39c0508e0f0962 0x25e41be898b1bba 0x74c14c8232832f 0x2f2c163837b03f6) (w 0x37544ac82b50646 0x201c6f080831282 0x55403687430f9a 0xe0c6e5880b0ec2)))))))) (q (q (q (q (q (q (q (w 0x2502522c12f0702 0xf0430089811c0a 0x3c23483f307f6 0x12d4279851f0ade) (w 0x1b45228971073e 0x1d8441d881b02aa 0x372c40588071412 0x65c24d8975025e)) (q (w 0x263c1c189870702 0x634457837d1c1e 0x37744c580e70142 0xf2c503418d92f2) (w 0x29162ac8e1e832f 0x2e7e65d899312ea 0x59c1aa8323162a 0x3a425784f301c6))) (q (q (w 0xd546e78b9e9767 0x256417888af024e 0x23c451580191766 0x383c0c680e901c6) (w 0x37740b389870142 0x25e4073898f1316 0x3a644183748143 0x2ae20c6c2a306f1)) (q (w 0x37f25cfc3c50bd2 0xc346304bb3930e 0x161c0da817b047a 0x1c225e5c9151766) (w 0x2a0a189c313061a 0x2ecc6f64c9f8d62 0xbc44ac8b6b09e6 0x1f941f14cbb8d62)))) (q (q (q (w 0xd5409b8e2c9b9f 0xe042a988f112ea 0x327a6edc5270706 0x264c6bcc6b11af2) (w 0xe141c185271bb6 0x1c645e54ded856a 0x37b465d89930d36 0x263c6ee82f112b2)) (q (w 0x2f2e4c580a101ce 0x32ee41d887b193d 0x25041778ded12b1 0x32ee2938cbb1c0a) (w 0x1ab26f8ce011281 0x382634e8dfd8bc6 0x32ee3918cbb1302 0x2344707c3291601))) (q (q (w 0x161c2bf819309e6 0x32ee5d98cbb0e46 0x130270cc5dd16f1 0x377465d4e27825e) (w 0x39c4c780a11316 0xe0c1c08e2681cf 0x389e1b28cb69977 0xad43f887bb11e2)) (q (w 0x38b635883850706 0xe141c182b50d05 0x144425a46838d62 0x38ce34d86ac9c63) (w 0x39c4c98e358e32 0x260271bc98b0142 0x1c1c31a85bb0c82 0x20ec17286af0696))))) (q (q (q (q (w 0x200c40387bb0fd6 0xe141c183811016 0xe040978dcb0d36 0x14545564e398706) (w 0x38ee07680f711a2 0xdf40be85151b99 0x38e24d8c5301c6 0x380670081db1c35)) (q (w 0x25f470085fd1281 0x38e44ba8e3b0bde 0x22bc4ac82b51c6e 0x39c4c987191796) (w 0x38a70dc98b0142 0x1c6434d85530626 0x20f45ab8dca81c7 0x388271bc3830702))) (q (q (w 0x38dc2f189811c0a 0x1a6c35680e312ea 0x17bc35640e38e32 0x264c0718e1a9c43) (w 0x2845e588af01ce 0x23c2050cddd1316 0x80c41f87bb17a6 0x126c26240e39c0a)) (q (w 0x131403384c881cf 0x1644188817e9797 0x13ac00885f50bd2 0x26026eec69f1796) (w 0x2b1470dce050bc6 0x20c71bc3e30fbe 0xe0424d8ddd12e2 0x3776050837f130e)))) (q (q (q (w 0x2f2c18884eb02fd 0x164434f80110936 0x37744a085f70bd6 0x5e2188c0a1130e) (w 0xf3400a8a2b021a 0x126c5e584cb09d6 0x261c18888af027e 0xc4634f80a10022)) (q (w 0xde22c8c3cd098d 0x126c5e54ddd86aa 0x1dd43dc4e3b8d3e 0x38fe1aa81ad1c7b) (w 0x384a720c12717a6 0x3814515883f01da 0xf3415a8323002a 0x4fc17884cb12b2))) (q (q (w 0x390e24d869f130e 0x390c4578e4111e1 0x1f62720c5270406 0x23c471fc1271c7e) (w 0x2562721c527056a 0x22ba721ce4305de 0x39044a08e4305e6 0x390671d84eb02ce)) (q (w 0x263c721c69f160d 0x390618880a11c82 0x131c22b84a10029 0x1a7c1fc8ab90996) (w 0x1ab2722c05d00ca 0x392634f8e478e46 0x175c38084610ab9 0x132c5e5806509d6)))))) (q (q (q (q (q (w 0x1a4c1e8869f0d5a 0x1a7c60e4e4b9c92 0x393e31085ae9c9b 0x392c2ea80651c99) (w 0xc44720898107a2 0x132a188c69f0142 0x193c1b44e4180ca 0x5fc27787050e12)) (q (w 0x1a7405080110626 0xd540d643138e32 0x4dc260880b0eee 0xe0c1c0852711e2) (w 0x25d418984ef82ce 0x18c40f943138622 0x193e34e8d6c8c63 0x30ba189c31312f2))) (q (q (w 0x35341c183811bc2 0xc444ba83130a4e 0x1a0e34189588627 0xbcc4be8df112b1) (w 0x18d44578daf05e2 0xd5c51786f7025e 0x200c5ab882b10fa 0xe0c1c08b4d0a62)) (q (w 0xf8c5058dca985f 0x25044578d6d8106 0xe0c1c082ef05e2 0x1c8c4bc4de186fe) (w 0xc4c6fe8993185e 0xc4e34e831112ea 0x1a2437382d71071 0x30be28986ad0d0a)))) (q (q (q (w 0x1ab216ac2d50b5d 0x28dc6be86890b4e 0x188431383a89be3 0x144c51b8d7d1bfb) (w 0x1a140ca86e69c97 0x17f417986ad0236 0x25644be8e011282 0xf6472580ed0a26)) (q (w 0xc240ca817c9c03 0x21547258e011536 0xf6400480110a26 0x256415a89790e46) (w 0x121400a417d9bc2 0x160c2c484eb08ae 0x378603f8154832b 0x5e2700c46907bd))) (q (q (w 0x25e400884e50a2a 0x264c34d8c609c97 0x5dc11e830d18ae 0x24546fa81b509d6) (w 0x38042bf430d91e2 0x372c40387e509de 0x392c0ca830d115e 0xe04391817d131e)) (q (w 0x441bf8383130e 0x37920bec97512f2 0x5f44b8897909de 0x315c4c9419592ea) (w 0x5423c858712ee 0x146c28c8193131e 0x261c0ca84e502f2 0x5f44b889790022))))) (q (q (q (q (w 0x263a0bcc97511e2 0x1c6438f899318ae 0x25e44ba88f102f2 0x20fc3dd8b0a82f3) (w 0xc440bc80a082fb 0x5e641d8e048143 0x25041018b5d0f6e 0x22bc17882f312b2)) (q (w 0x1a6c4c983571c2e 0xe046e541938d5a 0x5e440341958706 0xe041c185330982) (w 0x10ac4ac4179826e 0x1eec0bc894105de 0x4dc29984c11016 0x25d41c1838111e2))) (q (q (w 0x28418989810622 0x5e62988c9e8143 0x2d3455787171326 0x1c5c38e8993131e) (w 0xb22186c3830702 0x3b41644311856a 0x13be24d8ca88627 0x126c557c10d1569)) (q (w 0x37d623d83fa98af 0x12ba700c68f0dcd 0x2f2a276c4ed09ca 0xb9270bc6850d1e) (w 0x24c2725c1ad1c7a 0x23c4726c9ef1516 0x2b4e2758ad29ca3 0x2eca050c0a11315)))) (q (q (q (w 0xe7425a4bb3802a 0x3aa72ac1131ca7 0x4f408182c10946 0x395e2a9857e8207) (w 0x37ea72cc49f095d 0x261c5d94dfb802a 0x261c6fd4bb388fa 0x396e14286709bf7)) (q (w 0x381a2c8c13f0b21 0x15446fd4e5d893e 0x1b0c2784e5f8a9a 0x1ac45b54e618a9e) (w 0x4dc58d897a96d7 0x12b434786e292f7 0x2b3258dc42d0862 0x2b3658d8dfb093a))) (q (q (w 0x15fa731c2f112b1 0x399e2888e658e46 0x263c2af816117a9 0x1c8c2c48ded1bb6) (w 0x399c28882f112b2 0x1ab22afc409080a 0x1c8c34f8bd58bfa 0x32ec09789429bdb)) (q (w 0x37b417a4943856a 0xd5c4a189751ccf 0x22bc1628ddb1326 0x145c2bf85271316) (w 0x250e4c587230abe 0x264c2a98e3912e9 0x262c39182b51c5a 0x250c288857f131e))))))) (q (q (q (q (q (q (w 0x262c2af88af0e46 0xe646ea89709287 0x14440a880ed096a 0x32ec097880b0ec2) (w 0x327a6eac55f115e 0x20c4c7814d1662 0xe6421a89710dd6 0x126c07682d7095a)) (q (w 0x14441778941155a 0x154c4788993024e 0x157c4578dd512ea 0x9ec0b84b318a4e) (w 0x2e5c0d68329064e 0x49c4f7834f17a6 0x1f343dd877711e2 0x263c1ab8c9f10fe))) (q (q (w 0x2cc438c871f1326 0x144c289110a4e 0x5c62af88af0802 0x15fa13dc7231315) (w 0x25640b8827b0a22 0xb920b8c98b1286 0x4bc13dc2b506ae 0x22bc07189408803)) (q (w 0x23c2071c2f105de 0x153c2afc99312f6 0x250e29383830702 0x250c6fd85550abd) (w 0x25d429383830702 0xd5c2d1455f9cbe 0x1eec41d82e91c36 0x4bc65d880b100e)))) (q (q (q (w 0xbc44a088af0406 0x25d42af895905de 0x264a2afc5271cbe 0x35344c78b3196d6) (w 0x25644c584f30a26 0x3814563833e96d7 0x17bc2fe897d1282 0x15fc071895916d6)) (q (w 0x26041c2837f0abe 0x38e4c581711c12 0x38a0b8c50709e1 0x264a071c98b0e46) (w 0x12747308dd70d06 0xdfc1c083e1171e 0x11a404185070142 0x12845e5455f81c6))) (q (q (w 0x372c50583e08d07 0x20c2af868312ea 0x11a41bf83830702 0xc8c728455f81c6) (w 0x12745298959056a 0x282e34189750a0e 0x3734257810506f9 0x22bc5058507093a)) (q (w 0x38c24489710abe 0x5c22afc0e31766 0x157c05086850d12 0x2b322afc0e31766) (w 0x2842898bb3081a 0x157c4c7871f01c6 0xd946ec455f9316 0x37ec2a7899311e2))))) (q (q (q (q (w 0x157c72f845712ea 0x250c4ac455f81c6 0x1c8c5ea494385de 0x282e2af89411316) (w 0x38c05081711765 0x28650586890d0a 0x28422b89431bf5 0x2504505869f12ea)) (q (w 0x286071898b0abe 0x2820b8c42f1635 0x25d2050c0e3090a 0xc8c16340e398da) (w 0x250e56285be8abf 0x163c6098e45051d 0x261c177894100a2 0xf1434f80a112f2))) (q (q (w 0x351a028c5e912ea 0x128c26d49878f76 0xa3c72285d49417 0x2b1e2f483c50d3e) (w 0x384a566ca610ded 0x357c4784b1b99ee 0x25044c0898f0406 0xbbc028871d1326)) (q (w 0xbc43568d4d115e 0x12dc2fd80a112f2 0x1c5c59840518d3e 0x2cc458d87f09663) (w 0x264c4c786b10646 0xad46368d4d0e3a 0xe141c1805112b2 0x14c46bc40518bf6)))) (q (q (q (w 0x2844bc83850706 0x25d42fd85a3056a 0xbc445745a380a2 0x327c43c8805032a) (w 0x25646a689930a62 0x17ec05089790b46 0x26022d1c05112ea 0x25e435681930d3a)) (q (w 0x1444ba85fb0142 0x1462d1898f0e3a 0x20dc415833f1cc5 0x17f44a083851c36) (w 0x64e1bf85ef12fa 0x23442d1c10d1559 0x256459884f309fe 0x263c050897905e2))) (q (q (w 0xc344ba48d18e3a 0xc36050897911a2 0x1cea468c1930d5a 0x264c4c0873b8406) (w 0xe04468869b0d3a 0xbcc4a080a112f2 0x64e0c9830d01c6 0xbbc4ac82b51c21)) (q (w 0x22bc0ca880b0f76 0x338c4a0430d8326 0x65440387e5061a 0x1444b88193115e) (w 0xbd2071c0e3032b 0x1d4407f430d8326 0xde40ab83291a66 0x1f343b08d0706ea)))))) (q (q (q (q (q (w 0x1400189851222 0x1bcc6f189808007 0xd5c41f887f1c0a 0x264c38e898f0d62) (w 0x38c18682dd0e2e 0x6540508979042e 0xb140018193115e 0x263c4c98357061a)) (q (w 0x85c071871d0e2e 0x22bc02889710106 0xe040418e370326 0x25c40c988af06fe) (w 0xc8c6f5400380a2 0x25641ab86b1056a 0x1c5c177898f1326 0xe141c18c6d0e3a))) (q (q (w 0x25042fe819512ea 0x11ec33940038006 0x14615a8a4a800b 0xfc2001c0031315) (w 0x11ec2f880a1873a 0x192c33640e3877e 0x64e10b860281ff 0x13120cac5330ad1)) (q (w 0x44c556430d87aa 0xe161ce8db686ff 0x16b23a8c4a10991 0x380c2d648af8d26) (w 0x244634988d18b62 0x39724bec48907f5 0x1c4c3714981820a 0x12b24c2c6bd0c42)))) (q (q (q (w 0x10242ae4b1b8a26 0xe0429984b89663 0xa8c1b84b6b8706 0x2ece31a8bd6971f) (w 0x3aa65dc5551a4d 0xc8c1ba40eb82ea 0x338e04983f282eb 0x1c6c202847d1a89)) (q (w 0x349e51882e699ef 0x131c26483d11a59 0x17c1eb4d2d8d4a 0x35161f883fb08ba) (w 0x100a6a3c6a10b9d 0x34526bcc42709a6 0x1a842eb4d158d4a 0x1040f94dd58c82))) (q (q (w 0x16bc2d682631baf 0x2a6c371868d1bb3 0x297a6edc71d0c42 0x644124de38d62) (w 0x37ae45f800f002a 0x37ee24f81090e6d 0x380e23c84810029 0x28340978a3105c9)) (q (w 0xc1c1254e059412 0x384637386e304d2 0x3502458c8b10591 0x2bca6a0c6a30942) (w 0x29fa579c6b1065e 0x32bc0f24a7f8a22 0x1e54399877b0272 0x95c36b4caf8f32))))) (q (q (q (w 0x285455d832d058e 0x8e412183429c27 0xeee22183ba8687 0x386e1ab853115b9) (w 0x386c716c7171275 0x1ee43dd8b5710fe 0x248416e812f05ce 0x164c0e381c50e46)) (q (w 0xbbc48482f1114e 0x28345e988e89c6f 0x295c4434e398f0a 0x16fc151806d0756) (w 0x1e2c41d8c850442 0x24ec4948b0b0f6e 0x17ec356869b0d3a 0x70c0e381c51c6e))) (w 0x38de17789090392 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,9445804950007846609072),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,128450877253388956818538501),(24,515044718053547161499015979150),(40,1387141674135953433),(43,1612345298024325127),(53,64987179143083960426365063),(80,1044961021591625926),(81,126035128835749417312296977),(88,3189150858733424164177580376735060671508693009),(89,391842307860848669),(102,12986944728738600427537),(113,125908511482057),(115,135254830145734),(116,34088887402518),(117,66196437058138960729112723),(127,9445795942808591663279),(129,968373436022988947),(161,14362542231),(162,3449191),(167,1261090910469521416),(183,76170739166224114201731097),(184,140754468610253),(185,1270082716897075218),(186,175930249560117),(188,1720444885033295959),(190,197370860421158),(198,175926021529617),(201,9150634525732254580777),(202,1585320401323089951),(203,1148544913002610895),(206,1144052860663341242),(207,69825296990230),(208,118210990350469),(209,66498963579883003948712076),(211,2810137),(224,80273342496803),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(249,810742502202318980),(250,1026915284316102788),(251,1026919682362613892),(252,1026919682631049348),(261,10847144907794660253702),(265,95668787273862),(266,126455515512999),(269,563009333223718960),(283,1860056473481756734),(304,1153052362061512877),(314,10551758312384208519190),(317,170432825565206),(327,74357498236005667501834374),(353,102266662445202),(359,1121523314164293729),(362,8707908163813707849909),(366,8412530502476195242009),(368,15790975927630359339028),(373,15643410979491829563423),(382,572017632325533727),(385,1878030185027371028),(386,124826092160020613624643610),(390,609136020754357694537387278470),(392,169328817643540),(393,1387190602873348146),(408,163423802475829895813851561988),(411,9335106447525364908189),(412,8633927506343123763357),(415,13134536697924198768681),(417,138551150149807),(418,138551150149788),(420,1400652473018236948),(423,175930249535519),(428,175925014814737),(432,20892801507336),(437,2080959),(438,1035950524204638342),(443,210560637960240),(446,80273342496835),(447,120960708944025),(450,125908847091913),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,1459208065542299652),(459,1459221259950268420),(468,1026932878649892996),(476,117653515739159),(477,12027736547755672788998),(478,3800484181232660586504),(489,963883583378350214),(490,1035941177416278150),(491,1035945575865442438),(510,25568968752),(512,1396185709312122905),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(520,986377388634980484),(521,15436906723),(522,119860593524899),(527,140204713124072),(533,170430141210655),(548,1044949476249747589),(549,13209454080476299665487),(550,74357535088955371162083490),(553,8560226109437932347527),(568,98966516506685),(588,1801489334743490578),(611,122060220711062),(614,1013428127551529110),(621,1040449725517078678),(622,126035018123768025208995866),(630,14698111124),(631,139102650998985),(657,1153060606586618013),(677,2555846082063747991168796903096350),(687,1387177408264028196),(712,999917328669024391),(714,9408956492909435797708),(721,120960708747417),(738,1076488417469587590),(739,34088081997846),(741,14765162565),(742,1144038015242321948),(772,2031679),(782,1639370194458083372),(783,99515802632220),(790,9335097462319832735940),(792,71637304344289428509073540),(793,1135037413527748780),(798,1648378493358686254),(799,1648386740299874350),(807,1148554809681100897),(808,1144045712428351662),(833,1108007568822427783),(868,1144052860663316666),(876,616568497283720817802066059390),(887,572008833883791398),(894,270242367599198228),(901,1153061708313116862),(902,126450683011095),(903,14430011540),(915,14351864145614343290884),(916,1396185706023608345),(917,14499438098204019703812),(918,1139547059999424718),(919,3449113),(920,14352044302795457003554),(921,14942159955973048942596),(922,15089733908562725355524),(923,7748447747163028619411),(924,1265544484197122068),(925,4685936918815998263337),(926,14499618255385133416482),(927,3800452665382795550742),(928,175930383663135),(929,3547445),(930,3579091736498750930966),(933,3318031),(935,13208332681420103868489),(936,1108007568822427798),(937,3252503),(941,2629913),(943,3514649),(944,3547417),(947,9224480049372071608498),(948,13134644785966536564809),(949,3416349),(951,3514653),(952,1391667816771911716),(953,3383583),(954,3514655),(955,3547423),(957,3252517),(960,3252519),(964,3449129),(965,3481897),(967,3547433),(968,14352044320389790793794),(969,14499618272979467206722),(970,14610298719827390726178),(971,14794766178158820032578),(972,14905446625006743552034),(973,15089914065743839068194),(977,11252991316006586122306),(979,180871340670984),(980,175930249445405),(983,2150098843603384418178676142686212),(984,2924855),(986,170427859386399),(989,3547447),(990,14942340130748496445506),(991,1585336894333083677),(992,80273342496875),(998,3547457),(999,1144052852139499615),(1000,3252549),(1001,3318085),(1003,36875853429412795251048468),(1004,170427658002457),(1005,3285319),(1006,463904849701183510),(1009,3449161),(1010,3481929),(1011,1932088225506574344),(1012,193528878342238),(1013,1878068121400131634),(1014,1896082519909613618),(1015,14610298737421724516418),(1016,1945622115810689074),(1017,3318109),(1018,756685010740740136),(1019,1026900988382969956),(1020,279249566853922824),(1022,900800198816596040),(1023,1134987379439861884),(1024,125908846542981),(1026,3449175),(1028,31133049957880832490520598),(1030,1143994578694602878),(1033,963850593599782998),(1035,12950091770787864870978),(1036,1035908187637710950),(1040,1585335794821480477),(1041,3514721),(1042,684627416702812184),(1045,3416421),(1046,3449189),(1047,3481957),(1050,2941225),(1052,139103322128532),(1053,3481959),(1058,115461875736723),(1060,3579091732646768836616),(1061,1008886589873487968),(1064,810728206269186100),(1065,1860053722890649650),(1066,1153060607593504968),(1067,463904849701183496),(1068,38884340957047103400135936313234882695),(1069,107605761626495690282967060),(1070,9445881522747591639188),(1071,9335065921724982919302),(1072,3210012724991264808980),(1073,13134568224770857803817),(1075,15385147558008749203476),(1076,15385039458423552778281),(1078,572024229395677276),(1081,3137893),(1082,138548934582325),(1089,176475777417238),(1111,1062977070777917636),(1112,419245489656327939787882393938688118669316),(1128,70126147164355531113824388),(1129,419245489656327939787882393942537349005318),(1145,80273342496798),(1160,70126147096801536703266948),(1161,125909182521480),(1163,136354073264332),(1176,170430141186079),(1185,1860043277530087462),(1197,210560637878294),(1209,9445804950009323200717),(1211,9408893443614701092999),(1213,38386863152508585948651551),(1214,1044958822098567304),(1215,756688860038086696),(1216,125907571515539),(1217,1013420430365892744),(1218,140204712960220),(1219,1400689310483333182),(1220,8486403092793753395252),(1222,136349240836228),(1224,9445881522749001416890),(1226,8052963392049551181626759792738308),(1232,136904970149960),(1271,21475328031),(1272,12618036868861838114889),(1273,12618036870511105556559),(1274,139104865722396),(1275,2892057),(1276,3579091739243838603272),(1277,1720444885033271358),(1278,1720444885033271327),(1279,1720444882952806462),(1280,1265563178176659478),(1281,3468379737509561810952),(1282,3579060201952221798408),(1283,1148536116574019782),(1284,3383639),(1285,1040449724912681107),(1286,3383607),(1287,154485544763414),(1288,279252315633008660),(1289,1720444885033295903),(1290,3416445),(1291,1715924790651093072),(1292,38388006945224996063772752),(1293,4612235516962065334364),(1294,4612235513113774637133),(1295,175936893616188),(1296,3456788386828941772213592664506104151971774468),(1297,1153045214564942031),(1298,1153061708313116883),(1299,1153061707440685263),(1300,102265387180181),(1301,14094540948),(1302,227057674731542),(1303,1544804497485185046),(1304,1540282755446104086),(1305,140204444664040),(1306,16846127252),(1307,1153060608667254932),(1308,170428463489046),(1309,1396163717401845791),(1310,140754603188429),(1311,1148539965200285846),(1312,4686035995257209241638),(1313,3383679),(1314,9408960992110681120918),(1315,115462211010693),(1316,115462211281029),(1317,11363464594523139842073),(1318,1387154318519672857),(1319,1148557009912430812),(1320,1153060609405583580),(1321,120960373399705),(1322,1148557009912316094),(1323,1044945627757289608),(1324,7674552683927042113669),(1325,1153061709319733436),(1326,3579091739247999860758),(1327,4686022494356415168604),(1328,210562987049040),(1329,99517077856296),(1330,10268082216),(1331,1067478469435760772),(1332,3449141),(1333,2941271),(1334,2548021),(1335,3579091739247999860806),(1336,2892097),(1337,176478126587984),(1338,20737146940),(1339,169878707732528),(1340,1932097572764876880),(1341,4686035998008136040479),(1342,1720444884026638419),(1343,123709152665801),(1344,1153061709319864508),(1345,210015244730462),(1346,3137857),(1347,1148557008301686972),(1348,1044958822098583688),(1349,2629943),(1350,84122639171612),(1351,120960038019220),(1352,227053312294950),(1353,1153045214430568608),(1354,136905774579798),(1355,756688860037414952),(1356,136349710721076),(1357,1153060608197492924),(1358,20871364656),(1359,1143998427991883828),(1360,2150158270771006118241827568320546),(1361,13422362687),(1362,896315842521899142),(1363,7933005284632488460420),(1364,77380661434352123495448751),(1365,1153060609606778941),(1366,14765711508),(1367,139102315061401),(1368,391846156487090196),(1369,9445872513898734067869),(1370,139102315061396),(1371,633901773896631307477961785506),(1372,1044947826982305928),(1373,3416373),(1374,9371909852130196578344),(1375,112713432014995),(1376,572025877991653407),(1377,1153060607593250925),(1378,3383655),(1379,75264266387692935362191528),(1380,1720444883154198590),(1381,1607841698397339686),(1382,4685968444013859700798),(1383,9445872500154973159629),(1384,123155570753576),(1385,1153045214363123867),(1386,9445804950007913750725),(1387,270242367599198216),(1388,9224371956933029240979),(1389,1153060609405452476),(1390,115465033918152339079282710),(1391,1616862093402554430),(1392,85838345315539249942134796),(1393,163281637883942),(1394,20871364668),(1395,227052506890262),(1396,3121461),(1397,37783433305389451108917273),(1398,3121509),(1399,37783433282875301464260644),(1400,37783433282875301464145940),(1401,14020097521897922011165),(1402,1261048030589820950),(1403,9076816019291618558130),(1404,3579091732649990455304),(1405,62870046267194771252543621),(1406,112713432014996),(1407,37783433305389451108974621),(1408,69827377725500),(1409,1720444884831887391),(1410,11807073769181906911292),(1411,139104933036264),(1412,135254830145686),(1413,170432825540646),(1414,27649359932),(1415,32988905914399),(1416,69823015305254),(1417,274854729019115366590001463342),(1418,572025878327312444),(1419,2531625),(1420,2629929),(1421,139103322128580),(1422,1044961022799585444),(1423,9076816018191838306482),(1424,1044947826982289544),(1425,2576140874392781259207890914787391),(1426,12080840745),(1427,571986293089943581),(1428,881490083173019089726008107049),(1429,3579082725450735730696),(1430,3579091732649990471688),(1431,9445881522749001547998),(1432,1144037465621381325),(1433,3137847),(1434,4686022485557972975654),(1435,14093997089284835516440),(1436,5608458756888971116553),(1437,210015244607582),(1438,3579082725450735714312),(1439,9335106447525834768546),(1440,1878069772278267964),(1441,1044945627757289607),(1442,4612235510914550038588),(1443,4612235510914415722556),(1444,169328817643556),(1445,1603349094557589540),(1446,12618144956902162448454),(1447,21475876912),(1448,170428463489062),(1449,4686022487209388245054),(1450,1157562005512503348),(1451,3514711),(1452,2810167),(1453,10920927384338698674214),(1454,170432825565222),(1455,572024229193990182),(1456,9335160511064878760114),(1457,1711437685778513980),(1458,4686035998005317124127),(1459,1387199398496583700),(1460,4612172460519632535612),(1461,1540284404713676831),(1462,23689936956),(1463,436900847075967036),(1464,563017030140674077),(1465,279256165802983444),(1466,188572754493532),(1467,1400671166997774358),(1468,140754200363239),(1469,16643203095),(1470,633901471222454571343560704204),(1471,11879637126),(1472,1148555905367113890),(1473,563017030878871612),(1474,69827377405990),(1475,1540282755446259737),(1476,3210102802481169088534),(1477,3468379737511440990233),(1478,1711436584052031539),(1479,1441185969645887505),(1480,2990405),(1481,14647012050793696116740),(1482,12101392913613734617113),(1483,1288081172555046926),(1484,9076798001593969737874),(1485,6641476438213530296372),(1486,238048428572710),(1487,9187518998432538239112),(1488,170430946590758),(1489,1445724207111176252),(1490,141303956201598),(1491,141303955308668),(1492,2531609),(1493,3800484180132679155720),(1494,69822344200230),(1495,579421832775745762476176982148),(1496,227057674731558),(1497,9445881522749001154671),(1498,163281637965872),(1499,756683907134595081),(1500,154487894016080),(1501,170431214927919),(1502,9335097462319832473764),(1503,1396149971895705625),(1504,1720444882952634419),(1505,69827377766429),(1506,279244069295800328),(1507,2810165),(1508,163279154610184),(1509,1108007568553951367),(1510,9076870067985174544455),(1511,153934379556871),(1512,4686035998008270356540),(1513,170426852696089),(1514,140754200477865),(1515,9445881522749001547966),(1516,1955580071587468181512),(1517,1144034165945630846),(1518,153940822007830),(1519,14093623317),(1520,572010484829126694),(1521,279256165802983460),(1522,226505905651804),(1523,1261037034399662085),(1524,1540278906014556182),(1525,1044961022799282309),(1526,10920927384338228887560),(1527,68723637919782),(1528,9335174028461703037104),(1529,13023964316573926596628),(1530,27917795388),(1531,77682671199505290744987677),(1532,139098758217875),(1533,17046683711),(1534,1121531562715758716),(1535,1134986279256465449),(1536,138546787311639),(1537,571978045477560328),(1538,68723033817119),(1539,175925887311889),(1540,26297162157932335048474646),(1541,103367843513964111937658905),(1542,15237506057473788264470),(1543,1261089810957910024),(1544,17613853160286055090968586459025743899),(1545,1121523316177813670),(1546,77077839598069161934553250),(1547,1607853794636169276),(1548,9076811512392852299974),(1549,1108003719121911955),(1550,135254360244374),(1551,900799093062967305),(1552,2576140873485644109582156943425570),(1553,1612345297018077222),(1554,1544774809060671496),(1555,1720444885033213983),(1556,12617996332615759978518),(1557,9445746396615486808224),(1558,1153060609605869629),(1559,9445872513349783920821),(1560,1153045214564835488),(1561,1153045214095073440),(1562,115458654150789),(1563,1153060608667295932),(1564,1153060609606852796),(1565,9076843046387410083975),(1566,115461875736729),(1567,1873567272162672702),(1568,9445881518900173889726),(1569,118210654806169),(1570,1067447680156934276),(1571,614092617205123017508533903399),(1572,9408911461862038323366),(1573,1013430327111630998),(1574,1148541614467629206),(1575,572017632124321840),(1576,1612349146651205670),(1577,1148541614467727510),(1578,14362534021),(1579,139102650605721),(1580,13208332683068834390054),(1581,1040455222470705287),(1582,9076870068535266418886),(1583,1720444885033402430),(1584,77380661402821425928437922),(1585,1135033560404377661),(1586,1135017067729715261),(1587,93701196901652660139024406),(1588,14093884498192089202719),(1589,125355601207437),(1590,140754200363223),(1591,170430141087775),(1592,1153060609606516893),(1593,120960373129285),(1594,1445681871416770596),(1595,17614360195764927671581866039235985412),(1596,9445881522749001416894),(1597,14647012050794166018052),(1598,1612349146651205673),(1599,1585320401323122719),(1600,1612345298024710185),(1601,1589840494832894014),(1602,162730942472227),(1603,67624126349334),(1604,136349911851069),(1605,887303695062114436),(1606,170428463235091),(1607,170428463259667),(1608,1148557008100319422),(1609,1153060607593251003),(1610,120960373399709),(1611,139102315258013),(1612,4686035998008135876639),(1613,1612345298226036777),(1614,1720444884026662943),(1615,210015244755038),(1616,140204444549335),(1617,9445872513899875115196),(1618,1148536116574019785),(1619,9445881522749135503548),(1620,139102315454665),(1621,120960373399685),(1622,1002751380351690879196421210116),(1623,28317776298909169624835091371251501652261040439300),(1624,563003281815871513),(1625,210015244501051),(1626,77380661434362020442513596),(1627,1396149972902338585),(1628,136347965464671),(1629,9445881522749001441487),(1630,14130629332913430413334),(1631,1589840493758890006),(1632,208924121587772),(1633,14765670421),(1634,208915598762076),(1635,120960708944029),(1636,208915598639163),(1637,14094467093),(1638,544758600627463339923745218568),(1639,10551960975468025602070),(1640,1612345298225651719),(1641,37480722203630075017445425),(1642,1396172512689307655),(1643,1148554258851373191),(1644,127008492937417),(1645,188188649182078803550041849860),(1646,1148557009711120606),(1647,1765480330611507246),(1648,12101424440460527869977),(1649,7674750867053080617093),(1650,1612345296145506342),(1651,138546786803735),(1652,170427591024662),(1653,162730472661000),(1654,14020966716625669029933),(1655,14020088501504192159789),(1656,1612345298225864751),(1657,175925887344657),(1658,14429618269),(1659,77078319213415630957715663),(1660,9445881511203122577584),(1661,1603340847884836932),(1662,389329884951174371177439045442866040242194),(1663,980480551227314684194674253890),(1664,1603336998922854436),(1665,519972560299795235629690440237427221430306),(1666,14094897809210108289103),(1667,175930384293947),(1668,1585385272844730389),(1669,108312969494662),(1670,170434436251686),(1671,10920657160112907026437),(1672,8634103167071704154212),(1673,18858098748),(1674,127008023060630),(1675,140754200477897),(1676,235846922059796),(1677,14094897809208564785231),(1678,990910128676315293),(1679,14093884496543492988990),(1680,1720444884026376251),(1681,136354073288905),(1682,9298167939327006572692),(1683,12618969113984703447062),(1684,140204712566957),(1685,140204712886460),(1686,8523395679379461947524),(1687,269902968788186869195566759980),(1688,1837529677708247086),(1689,14905446625006944854050),(1690,981902380337037398),(1691,572024229194088508),(1692,29058646076),(1693,279249567927812104),(1694,1585320400517718047),(1695,119688342092277903713206338),(1696,140202431144134),(1697,70730573144651400432124101),(1698,72241878047169870420320452),(1699,9408911461862038323398),(1700,16644243497),(1701,16643334169),(1702,17114800360),(1703,1265555480655724552),(1704,29319144656548039114235912),(1705,16846127300),(1706,12101519016052702380037),(1707,9408947490108965724358),(1708,1333122117302255624),(1709,1612345298226110505),(1710,1400689311489990687),(1711,4686035998004511760409),(1712,9408961004756541432034),(1713,1026936177184374916),(1714,1026936177184645267),(1715,1711436586065690677),(1716,756658070088245288),(1717,70730573144653599589597332),(1718,26297162171447533185081369),(1719,2941239),(1720,122408425186410819356295234),(1721,905331838540906661),(1722,1585320401457192977),(1723,9445746397715132653728),(1724,123314455468334038047637570),(1725,1139548160517742812),(1726,139103322013844),(1727,1153060609606852828),(1728,5192928283521803745930055792517254),(1729,6198754580444501057576),(1730,31133418946813199999639560),(1731,9297915671219567656989),(1732,1540298698834763798),(1733,1724948484660625468),(1734,38388006895683748747452445),(1735,85837127740363342447091732),(1736,4612122919274464043068),(1737,63778253305456582278062212),(1738,74357424376962982666748038),(1739,75264118741668453634171014),(1740,1049447026616762533),(1741,886468435086361993005006110758),(1742,1044961022799421613),(1743,75264709141079201391853665),(1744,1585320400987488287),(1745,1062977070912282788),(1746,1121526065091354820),(1747,8117472710526579810452),(1748,815243901531111464),(1749,1153052362329686097),(1750,12618036868861838041110),(1751,1121527164602982497),(1752,33249260510085932839911446),(1753,1544791303614152742),(1754,8560329699926614810820),(1755,14765711556),(1756,140754200355017),(1757,125908847050953),(1758,9445795942809799827632),(1759,708130115659372115451963482134),(1760,1603340847884836900),(1761,563003285842878486),(1762,1711543788650594349),(1763,1153045214564786336),(1764,20804255779),(1765,1540278906820018201),(1766,14765670533),(1767,1914069978505052168),(1768,9187528000683587739782),(1769,1261037034668236822),(1770,1148545463832068262),(1771,887308094182588581),(1772,71335183677961894706446504),(1773,76473745614135025053630632),(1774,21475229727),(1775,1544804497686716438),(1776,1261048029516054545),(1777,4686036005155297280092),(1778,1153045214564942025),(1779,120959769223301),(1780,9445746397716004733073),(1781,981897982155882520),(1782,136904298913961),(1783,74357719601440902302261449),(1784,633901773859715322775500120212),(1785,1153061709118496990),(1786,1044948926493917320),(1787,9445881514501254799550),(1788,1153061707440578750),(1789,99516138307731),(1790,1139541011276013700),(1791,1040449725517054102),(1792,1153060607593439420),(1793,8634089656273023344775),(1794,1860038328989499417),(1795,125908175888532),(1796,17181909223),(1797,8560329699926145007752),(1798,1139548160517439645),(1799,69827377725469),(1800,633901773896631326170330546338),(1801,15385147558008279416877),(1802,2924853),(1803,138003609215111),(1804,140754200355045),(1805,14094852773212156780566),(1806,1108003719927685270),(1807,1121518367436062870),(1808,140754200477925),(1809,4685909895569302077462),(1810,4685909895569301823513),(1811,1396185707030241305),(1812,139102650605716),(1813,17114800329),(1814,141303955308579),(1815,1873523836016951304),(1816,123708817047700),(1817,140754603155688),(1818,140204444549345),(1819,1121506820281376803),(1820,163280027148313),(1821,136904097587335),(1822,2547999),(1823,423365854844108825),(1824,9076766473646993891463),(1825,139104932921559),(1827,136905708339425),(1828,136904768757975),(1829,3468267136524163956758),(1830,47832782749727),(1831,1139538264443338916),(1833,125908846977172),(1834,1031445274437263513),(1835,9445881507354093740240),(1836,14765162643),(1837,9445804952206936891567),(1840,9408852908469007302810),(1842,1121520017173348560),(1843,1121520016703258776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157e0e181c70abd 0x29d6486832314ea 0x23a40e381c516c9 0x391438e89369c8b) (w 0x1c8c4904e2d9c5a 0x29ac25f4e2d9c5a 0x2d12722c3b118b2 0x542728c4ff0652)) (q (w 0x250c3e14d139a26 0x1f415187f89287 0x397629c85688ff3 0x7240e283b10b7d) (w 0x398e30a859a9cbf 0x39a624781b9019d 0xdfa53eca7d0975 0x17ec48c4e6b8a26))) (q (q (w 0x39be09b88e89cdb 0x1e145068c6f11d1 0x640e04e71838a 0x10ec26f800f002a) (w 0x3442c3858908c6 0x221c0dc848f1cd2 0x321403682990546 0x1c844968e7119d6)) (q (w 0x39ac48e82ed1212 0x30bc38f89328383 0x17ec49942ed9266 0x38e411042ed85da) (w 0x71417689190106 0x7060e088a70386 0x24cc0e082ef1211 0x1ab43448e068383)))) (q (q (q (w 0x1ee43af815101da 0x71c0e2812f05ce 0x38dc49282f1114e 0xbb4636891c85db) (w 0x2a541a58bb285db 0x372472f85bd1276 0x1e145068ac51616 0xbb448c80830442)) (q (w 0x70c0e381c51252 0x242417888a70392 0x2492176cb7905de 0x246421dc5f51c6e) (w 0x1edc3c582210106 0x71c0e2812f05ce 0xbb417789090386 0x24a472f8918925b))) (q (q (w 0x229a5d9c5e30bf6 0xb9a496c92d05e2 0x17bc16e4c2f9cde 0xbb449682f1114e) (w 0x70449082ef1212 0xbb624d8e068383 0x2f5a496c6931639 0x24ca642c6410d42)) (q (w 0x1c7449941c18382 0x1e5c24c41c18382 0x38de2f18e489b93 0x47449d83ab1899) (w 0x2b141738b0b0b7e 0x7240e381c5141a 0x38e60418e6c989b 0x1ab462687850442))))) (q (q (q (q (w 0x71471b89290e46 0xbbc484869f0386 0x2462626c2f1114e 0x1b404183ab14ae) (w 0x20ec44382210b7e 0x2eb43db82a30f16 0x1ab438b893b1616 0x7240e181c7038a)) (q (w 0x7040b785ef0d3e 0x229c6268921096e 0x221e177890905e2 0xd5c52bcb330de5) (w 0x7143588b0b175b 0x38de0e08937038e 0x18d471b86411275 0x5bc44389291b5e))) (q (q (w 0x24244538c4d1242 0x12dc0e082ef05e2 0x221e3dd8c2e82df 0x1c6449d8c2711d1) (w 0x1eec43f81c1126e 0xbc4453812f05ce 0x71c0e2816f123a 0x1b4544891891d3)) (q (w 0x16fc6758e5f0756 0x724356869d1252 0x20ec3c582ef1212 0x229c09782e70f6e) (w 0x7140b7891d05e2 0x33aa474c8e9038e 0x1edc3c588e91c72 0x2424453812f05ce)))) (q (q (q (w 0x71c0e282ef05e2 0x30ba453c16f123a 0x5bc48e81c7038a 0x24a472f883f0f76) (w 0x24640b7891d0bc6 0x14c4378443b8876 0x14c45af48e98d62 0x7146a6893b0d62)) (q (w 0x10ec0b7891d038e 0x70449b88a71242 0x11d42b7416f9266 0x174422e83d28383) (w 0x243455d855e8877 0x191c00248a782de 0x24865d98d4c800b 0x24345ae893b1266))) (q (q (w 0x229c3d9883702de 0x19046b048a7838a 0x2d7e5ae893a9513 0x2b0a5d9c743058d) (w 0x146c3734ac3862e 0x1b9c29088c8989b 0x2aec16383170642 0x1a6c49d8b0b0f66)) (q (w 0x70c0e381c50d0a 0x229c49b816f121a 0x3b42e54ceb8d5a 0x33ae7168cea8b97) (w 0x33aa181c3030f0d 0x7144434ceb8bde 0x24845af4887838e 0xc5c16387a5141a)))))) (q (q (q (q (q (w 0x71c0e2868f0dca 0x20fc45389370e3a 0x221c419859b0c2a 0x5bc48681c30392) (w 0x1e945068c2e914f 0x229c25880ed0596 0x221c419859d071e 0x7240e181c7038a)) (q (w 0x2492443c16f121a 0x20e2443c88719d6 0x1622453c5131c02 0x1adc3f5492188ae) (w 0x30be20d850496bf 0x2a22443c8871265 0x5bc53a4a898bc6 0x16741ed85be94eb))) (q (q (w 0x2b143c5882f0442 0x70c0e287a50f56 0x2ad446441c58392 0xb2c49b832101da) (w 0x24a40e2855f058e 0x17ec2f189251232 0x71c7168c6d0bde 0x126c0b7890d0386)) (q (w 0x24da0b7c887123a 0x1c7449d835714ea 0x24242fe8c6d1a9a 0x5be443891d02de) (w 0x282a0e1c38f1995 0x116432841c5827a 0x161a0e3c66d0cea 0x20e20e4c1b9091e)))) (q (q (q (w 0x221e076855f8936 0x387a0b7c16f1265 0x1c4c64248c98936 0x243638d8a269213) (w 0x291248cc69d1b3d 0x1a743b3491d8936 0x24963028d788ecf 0x365a42ac50b10a9)) (q (w 0x1af465a49298022 0x103e2078cf69267 0x175a42ec71b10b9 0x35922e9c5d30d0e) (w 0x1c4449945d7893e 0x24de2f78dda9267 0x24ee4a9808f1319 0xcfa505c0db1835))) (q (q (w 0x3d46564a278b1a 0x28d45594a4582de 0x22ca53ac521022e 0x1eba559cc1f1672) (w 0x9cc17f80d500ae 0xb9c10f82cb058e 0x1eec3c7874316a2 0xbfe0b78203056a)) (q (w 0xbfc10f8251058d 0x80c15a878f0e86 0x9fc571821e85ff 0x1ebe63e820319e2) (w 0xac02b80d50e65 0x2834165859d05ce 0x1e1c3c28abb1056 0x76c2c68003056a))))) (q (q (q (q (w 0xb2a02bc16f0406 0xad43a182ff0042 0x108c1ca42ff8006 0x16742cd802507b6) (w 0x15c11082ff1066 0x80c2df87990fa6 0x76c15a87af0b1a 0x15e0b78c7d0c0e)) (q (w 0x125e35d84970fe1 0x108c3f787d10729 0x1aec24b8cda8d77 0xf6c211825300ae) (w 0xbfc419859d0b36 0x31f43038d5b0006 0x16fc110804d043e 0xbfe0b7858d0406))) (q (q (w 0x8821edc1e10595 0x2cba24bc20500e2 0x1c6c6f446bb8e2a 0x1f4e20986988f5f) (w 0x349a3f8c4350dd5 0x372a571ca0d1412 0x48c25e41a7834e 0x306e1d88b39892a)) (q (w 0x16f23b8c7710595 0x16a41d44ba19742 0xec42dd45a98082 0x54a642c58d0b77) (w 0x272c6884cad825e 0x18a419d86ea996b 0x336e2a981c89997 0x2032675c1230975)))) (q (q (q (w 0x12f267bc13f027a 0x35bc1734d118762 0xaf41734d2798b2 0x93c0f34d658266) (w 0x14e429989b683cf 0x23dc29889069af3 0x1bec34c4d799af2 0xd9456e46fb8dfe)) (q (w 0x183c60a46ff8a8a 0x160a60ac6a10bb2 0x1c4459749219242 0xad444183729b2f) (w 0x15409d488386ae 0x131a6cfc2e505c6 0xba26edc05b00be 0x338a6f4c365026e))) (q (q (w 0x14f425d4ce3873e 0x15045504e1f8252 0x12ca2a0c16f0a76 0x4a40aa4e2d8d26) (w 0x15b420d85689c6f 0x30460b78c109c73 0x234a610c16f1841 0x5bc63b48d382de)) (q (w 0x1c9e0b7872698ef 0x1caa003c16f000d 0x5bc39a472b82de 0x2e4e0b78b928e6b) (w 0x1e62399c16f0e65 0x5bc058479982de 0x1e6e0b7879a8163 0x1cc23cac16f0f29))))))) (q (q (q (q (q (q (w 0x5bc39e473182de 0x26560b789948e7b 0x2a82681c16f1a05 0x5bc6994aa182de) (w 0xcc60b783309a67 0x22c263dc16f18f5 0x5bc65748b182de 0x32be2358aa082df)) (q (w 0x1fd272fc35d06e9 0xe442cc4e69820e 0xe7c1fb4e6d9542 0x14e45e08b729cdf) (w 0x1e0c1054e7186ba 0x1e5c40847838e66 0x1cd2739cc2f0f2f 0x3cc0d681af009e))) (q (q (w 0x203c61780fb030a 0x38e422384030f22 0x1dcc30385690ada 0x13e3e588230f86) (w 0x1e620d7c4df0ab9 0x33d44ba47738e66 0x28244118b6b0ad2 0xdd43e187cb009e)) (q (w 0x27ec5648e7101da 0x13e29c835d0dee 0x251a5b5c0ed1559 0x21fa617c9ab03b6) (w 0xd740278cf59a72 0x5fe0bf81a4809f 0x696133825d0cdd 0x21604287270e8d)))) (q (q (q (w 0x7960f287330ef9 0x2e4c3cc876319f9 0x1a6c6cb47638e66 0x1a6c34e89da8efb) (w 0x3c00a884a99fb 0x100a738c9bf0032 0xd346994e758e6a 0x16f273bc37506f6)) (q (w 0x39e656282e70cfe 0x18e41b18a5716a1 0x10cc3f84a57840e 0x1fc60ed82ca8867) (w 0xcc73dc42f07e5 0x39f61cc8a2b1b9a 0x140e3c8880f0a05 0xb1c164802903c9))) (q (q (w 0x8e4121834083cb 0x8441e885d48f23 0x14a43f7480f8d4a 0x2a2c4f74e7f8a5e) (w 0x3a0e1aa82e51d03 0x3a161cf81110969 0xc5634686950629 0xb925e6c1fb1799)) (q (w 0x1b92743c2b5025e 0x1742744c60d0c26 0x76c1124e8b8bb6 0x174403485ce9d1b) (w 0x3a2674489e29d1f 0x39d2748c20316a1 0x2efa749c1330272 0x14fc6104bbf8406))))) (q (q (q (q (w 0xc3274ac6f313f6 0x3a5e34f8e3b0936 0x15a74cc67f0b75 0x3a44163835f04b2) (w 0x2b145068abb056a 0x1e1c415859b0f0a 0x87e10f858d03b6 0xb1a74dcb170449)) (q (w 0x76c15a8225162e 0x278c70688e09d3b 0xb9c3408dca91c3 0x3a8648c8e709d3f) (w 0x8fc2d78dd70b59 0x10a6ebc6110c1a 0x12ea021c0a7074e 0x19410940a78266))) (q (q (w 0x1c8c247866a9d47 0x18343078919137e 0x3741c44ea58c22 0x4bc0cf40dd807e) (w 0x377c25f419f8a62 0x3a944ef4ea78a62 0x3a96122823f0562 0x3a2618b83231d11)) (q (w 0x3a9675285e313bd 0x184c191832111c1 0x1742470c3170c1a 0x277c34e85eb044e) (w 0x89e75286110c1e 0x3732752c49b1635 0x166a754c5130936 0x277a12ac25504b2)))) (q (q (q (w 0xc7c3cd4eab9a9a 0x27fc4f84ead8632 0x2402757ca091486 0x25a44708883024e) (w 0x3aac4f382ef0532 0xbcc45f488393be 0x26c2441c9df1106 0x26fc0cf88e18936)) (q (w 0x3ac635686990e46 0x1c8c4df819f05b9 0xa6445f82f50d5a 0x76c10f4eb392a2) (w 0x2f844df421f8406 0x26c43358469091e 0x3acc4d8c69f0d4e 0x272c10f896905e2))) (q (q (w 0xac414c860d0c1e 0x27541018245047e 0x26c25f0c951044e 0x22fc758860d0c1e) (w 0x16bc6eb82d105e2 0x1834309820317c2 0x89c4ea82990c22 0x91411f82b112a2)) (q (w 0xadc15c8c76847f 0x8fe441823e9363 0x3612441c0831a75 0xc9c5504be18a62) (w 0x277a6ebc31d1b0b 0x9141b4423f847e 0xec46cd42458492 0x8fc75589e68493)))))) (q (q (q (q (q (w 0x9161228706847f 0x277c30786130d36 0x3aae08b84b49b37 0x199e11f86671b35) (w 0xb8a6cdc1370e7d 0x87c4b44ce599ca 0x89c4ea829905e2 0x272c4a8866713ce)) (q (w 0x2402758c23f0bde 0x88c3c28a0d177e 0x22fc041820306ae 0xa644a889a11d62) (w 0x279c11f822713aa 0x277c11f82310cce 0x8c60348e40844f 0x8fe5048ac50491))) (q (q (w 0xf52333c79b109d 0x18342d74e4180d2 0x2b947434eb18c22 0x183c113866c9d67) (w 0x3ade38e8eb58c1a 0x377c518895b0ded 0x3ae6298812f06ae 0x2e92480c04f1201)) (q (w 0x25444b48203170a 0x24644ea82f305e2 0x278c75a86110c1e 0x1c8c4df4ba59d6e) (w 0x2e9675a8ba51d77 0x3a9c51885b91669 0xd5c75c85311bbe 0x1c5c75a45b9825e)))) (q (q (q (w 0x25442dc82dc9d7b 0x1ac45d288bf05de 0x24644ea8eb713c6 0x3af44f386110c1e) (w 0x25a419189009d7f 0x279c4f185931d7e 0x238275fcebd1d6e 0x184c16886990b72)) (q (w 0x3ad43538ba5117e 0x275475b89e30d62 0x3af44f3860f1232 0x3afc4e58eb10c22) (w 0xd5c15a8be28c23 0x74c30889690646 0x278c75f89cb1d62 0x3aec75e89e71d6e))) (q (q (w 0x1f9c41e46119d6a 0x27c433e85ba8fcf 0x23a443c8805028a 0x43429245bb8a62) (w 0x38da470c4ad0962 0x256a3adc3790eb6 0x327c517895b9462 0xd5c5d2c12f13c7)) (q (w 0x3ad653682c69d63 0x279a75bc2b51d22 0x184435586a9048a 0xb1a122c60f0c26) (w 0x3a24480461383b6 0x11a45f082dd12d2 0x1834355860f0ce2 0x17bc45f8083044e))))) (q (q (q (q (w 0x17f44a885e313aa 0x240612286111342 0x89242bc35710ad 0x215a4f3c37b1632) (w 0x26fc247889b0546 0x25444ea80831202 0x26842fe85e30ce2 0x1aac113860d0c1e)) (q (w 0x89e45f82450c22 0x3ad2031c06307a9 0x27544e58e9103b6 0xbcc4a885e30bde) (w 0x1aac744824506ae 0xbc44b482b50c22 0x14c45c34227844e 0x183615d82e2848b))) (q (q (w 0x183e29a86370de1 0x892308c7311081 0x15ba44dc1d7053e 0x22fe23783e70842) (w 0x1e4039872b0f3d 0xd446904901854a 0x25a603b873292a3 0x26863ca82011725)) (q (w 0x1cd24dfc4951725 0xba24e5c123025a 0x19c1e949d58406 0x1340258e9e9633) (w 0xd443cc404d825e 0x89c4ef4b8786b6 0x200608a8800844f 0x16f24efc1fb05d1)))) (q (q (q (w 0x80c11f45bd8cee 0x4dc5188930847f 0x4e45c94be18a66 0x1c9c3a680fc9a43) (w 0x2d4410c82c681fb 0x1f343dd874306e6 0x367c00387548e9b 0xd642368aa08eab)) (q (w 0x3a26279856e9b3f 0x88a74fc6190da1 0xb320f3c22103ce 0xb3275ac1db0642) (w 0x3a7a75dc31f03be 0x846874e9f864e 0x3af62f28dd49a1f 0x288275fc6b70805))) (q (q (w 0x28860ed82b503aa 0x176c320858f1a8d 0x60e0c183709d83 0xb32761c98512d9) (w 0x3a2a195c1d50656 0x3a2e350858f0c82 0x1d61d9807507c5 0x16b2762c2030b81)) (q (w 0x176c2d64ec78d1a 0x32360998c8c9d93 0xdd2317c62f03e5 0x163c76441898312) (w 0x92e113824a9d93 0xcda42cc22710b1 0x89c19c4337844e 0x2df61138b7c8673)))))))) (q (q (q (q (q (q (q (w 0x3a59fc227167d 0x89c00a400f844e 0x661138018802b 0x2ada4bbc22712ed) (w 0x89c6b54ab7844e 0x350e1138d429ad7 0x38425d7c227175d 0x89c5634e11844e)) (q (w 0x89e1138e02958f 0x1e62701c00f10a1 0x643ff4ecb86a6 0x120423c8bda9d9b) (w 0x6400a88189d9f 0x1a343824ed1801e 0x3b562f683f09da7 0x380e00c80151c05))) (q (q (w 0x3b5e00780190fe9 0x3b6634582bf1321 0xb1a76dc3230dad 0x547664edd8cf6) (w 0x93c1b94ecd801e 0x3b8616381e51dbf 0x3b8e18c831f0f31 0x1b4a772c3291199)) (q (w 0x16342ce4edd9dba 0x231c0d988849dcf 0x3ba62ff8dbc910b 0x92a775c06f02a9) (w 0x8cc776c2a70556 0x4a46e94eef8bfe 0x2f5c230855a9ba7 0x5400d4ef198f2)))) (q (q (q (w 0x1372779c00f0032 0x77c16344dd8d66 0x5476b4ef5863e 0x9e613c820a9daf) (w 0x12e277bc257058d 0x3b1a612c3b1184a 0x3b1e6bf85f30c42 0x296a21dc43b0ba9)) (q (w 0x1c7c6264a5b8e22 0x7a60f48bbc989b 0x17422a0c2bb0a81 0x36cc6e54bbd8c8a) (w 0x372e09781509b67 0x35fa77cc48f0b11 0x17cc2d74efb8e42 0x149c6124efd8c42))) (q (q (w 0x31466b78c50984b 0x55277fc53314b9 0x1a8435d4d4f9a9e 0xe6c2da46bb8c9a) (w 0x155448b4f018c46 0x3a641724f038a9e 0x202c40387bb1076 0x365c1a586351a22)) (q (w 0xf5a6cbc69b14aa 0x3a661fb83fb08aa 0x16d2782c6350ba5 0x3c1e2fc81ed0742) (w 0x3b863e687431dc1 0xdea784c6870b61 0x542538c56f14e2 0x184430e4f0b9752))))) (q (q (q (q (w 0x3c3624285888c23 0x39d228cc5191bd5 0x3c121dac3b7076a 0x8c1f14f058756) (w 0x2d7e5af88768047 0x3c3e2848517122d 0x240a788c459122d 0xd347654f13826e)) (q (w 0x3c5609481509d97 0x3bf278bc3370dcd 0x2b1417f4efd8396 0x7660ec8a209e33) (w 0x173c0fd83ab1711 0x17bc4e34a218ba2 0x1e3c78c4f1b8bc6 0x76c2cd88331052))) (q (q (w 0x31e278cc2b50b1a 0x31e635e870708c2 0x234a185c30b0d31 0x2b0c42d432b8656) (w 0x17d4356485b859a 0x3c7632185d291a7 0x54a0ecc1d90595 0x190c3394f1f9752)) (q (w 0x16b431785b09e43 0xe840f885b08c5f 0x3c8e03285d48743 0x255a792c6af1669) (w 0x174a554c94b1552 0x543fe4f278782 0xb32794c019001e 0xf0478e4f2b9752)))) (q (q (q (w 0x18b61cd862c9e3b 0x2f6a790c47b1e41 0x92a796c6410c86 0x17944d14f2f8c52) (w 0x97c3364f318bc6 0x190c6f74f338c52 0x3cd6325866a9bdf 0x2f0279bce2b12b9)) (q (w 0x2c441ba8bc1950a 0x376461c4f3986ae 0x1c7431086850d0e 0x143c3744dd98bde) (w 0x7ec782450f8d7e 0x1bc41a88c209e0b 0xec439d4f3b8dea 0x368e2ed8da29e7b))) (q (q (w 0x212279fc07102a9 0xc1c1a048498106 0x2aae3578aaa8683 0xb1a7a0ce050ead) (w 0x2f045b94f4383aa 0x322e01d8c8a9783 0x3c72780c5f11e01 0x1c5465d4f1d8bca)) (q (w 0x336e38d8cda9977 0x371a77ec1d11df9 0x17946f74f458e46 0x387e2498e1e9bdf) (w 0xbfa1dac3810769 0x4a477f42ff83b6 0x32b60418cac9dff 0x3cba7a3cf3d1371)))))) (q (q (q (q (q (w 0xcdc37386eb0d82 0x3d2632586729e5f 0x3a427a5c07f02ad 0x1e2c17f4f4d94da) (w 0x117458c4f4f958a 0x3d4604683f89633 0x2a027a9cd6f0b7d 0x2b9c3ab4ca39946)) (q (w 0x3c84141821295cf 0xdd2790c5e51e3a 0x3c840074bc19782 0x19fc5c44f558012) (w 0x23ca6d9c12f1b66 0x191c0078019002a 0x14cc388869b165e 0x80c45d4f578a4e))) (q (q (w 0x3d6e04881649eb3 0x163c2ee864d1ac1 0x202610188089ebb 0x1dd43e181830359) (w 0x33920c1c7b9141a 0x202c40387bb1076 0x1cbc0268154900f 0x1f0c3e38a0d1412)) (q (w 0x18e44c38bba99cb 0x1c74704498786ae 0x2cfc649824a9ebf 0x24f43208c489927) (w 0xe32624c1cd03a2 0x3d8600a8019001e 0x24d25fecbfd13d5 0x2c8a583c5e5160e)))) (q (q (q (w 0x2cec4ff86f11a0a 0x19e4413887f1c72 0x76c5ec4b238706 0x20ac42d4b3b8106) (w 0xb2a42dc1db1576 0x2f6615c81231e16 0x22c2500ca0102a1 0x341675d82cd03c2)) (q (w 0x1ab275dc35d11dd 0xf46d34f0b8e3e 0x16b431782670dba 0x18be1ce8b1d0d5a) (w 0x369e285851d1dad 0x5425fcc10717f1 0xf425a4f6393ee 0x3d9e1d38beb1ecb))) (q (q (w 0x228a7b4c5211195 0x177c58e4c7198e2 0x4a447645df8b1e 0x1cb6285872c9ed7) (w 0x245a7b6c2850495 0x32a634786bf1952 0x2a1c3578b0313d5 0x2f027b7c5130dce)) (q (w 0xf4c2e94f7186ba 0x142c28e8ef29ee7 0x7b45f54f758a42 0xc943cc4f778b1e) (w 0x10b41d44f798636 0xa7614e83789ef7 0x29f2245c48b07f5 0x9161228ae31e0a))))) (q (q (q (q (w 0x240a53ec10710a1 0x1a747854f058bd6 0x3dfe083898c9efb 0x3c167828f7d1205) (w 0x283413d4f7d9e2a 0x3e060978dcb0eae 0x1d5c50689311e09 0xf82782c2b51efa)) (q (w 0x82c2b783b30842 0x1e54550878108de 0xdea1f0c5290a5e 0x3df618f82cd049e) (w 0x402683e11329 0xc3ca87810416 0x24244f24001825e 0xb9c2db8f7d0002))) (q (q (w 0xd341a582b5025e 0x24c447c8e8706a6 0x1f943e58827056a 0x1d8455d8a0d1412) (w 0x1d643ab875d0ebe 0x3e0478282171b96 0xad449889028003 0x1366e58757141a)) (q (w 0x4bc13d86cb17f9 0xeec3ed88108417 0x124c52680590a0a 0x12fc2b48e390ada) (w 0x82c52a85270976 0x13434e85eb11f2 0xb9c498834b1e0a 0x283450488271d0e)))) (q (q (q (w 0x1d643ab87611576 0x4bc2db86cb1b96 0x912000c001056a 0x14c40978a091486) (w 0x1eec43f86f4809b 0x9161aa8eb28417 0x1d5c026841f12dd 0x17ac785896102a2)) (q (w 0x4bc000896b0d3a 0x12540ec400185ea 0xc298835f0976 0x76615a82e70402) (w 0x22921ddc4171541 0x1e0615a83e19262 0x1af446285311505 0x446047db8d5e))) (q (q (w 0x3c2c2f582f49023 0x2f1c5a64bfd8d3a 0x174c3c183ab07b6 0x323409c81fb04fa) (w 0xc2db827b16ba 0x2f1e31a8357056a 0x31c618b832118e1 0x2f1c3d98abb0592)) (q (w 0x1bdc31a8daf1172 0x14c415a87db13fe 0x1f6e2f5821706ae 0x1f6c43f87bb0f01) (w 0x20445fe88b705ea 0x204438e8001115a 0x1f6e2908f168f03 0xb243d28a0d07c1))))))) (q (q (q (q (q (q (w 0x1af445682b518e2 0x20443c088c50e22 0xa8c11240018002 0x5400c838687c3) (w 0x1e061d383a3082a 0x350c00c838b0965 0x204620a8015001e 0xe061c083830971)) (q (w 0x12e603983b31405 0x3cfa5e3c4911569 0x4b425c4bfd825a 0x2d5c37f89029a87) (w 0x9ec3dd887f0f72 0x4bc70d46ff825e 0x80610083309e0b 0x5ba37fc6ff12d5))) (q (q (w 0x2f920b7c1db03aa 0x10541c44be58a62 0xe7c1cc849f093a 0xfec25783c10792) (w 0xe2a78bc5e907f2 0x127c2ea8c3b039a 0x12d401b83eb0d26 0x1a742f48f17095e)) (q (w 0x3cfe5998adc9e2f 0x14c41ab827b1bbe 0x1bfe7af86fe9f03 0xdec1ba83511a65) (w 0x3e1624e87809f07 0x5be00182b502dd 0x381418b87c313dd 0xd2c29386e71206)))) (q (q (q (w 0x1c4c4848df30a42 0x1bfc4f588e30d7a 0x67af800101ee 0x156a37fc24511f1) (w 0x380a7c3c4050812 0x44b54f898a3a 0x3e262858f889f17 0x3e2a7c6c31713dd)) (q (w 0x124c25d4f8b9ebe 0xc07e4f8f8a76 0x29e24a80a681fb 0x38e42b687bf19fd) (w 0x3e2e7c588c099ff 0x3e2a7c8c4fd1541 0x116400a4f8b9ebe 0xe1c58d4f93885a))) (q (q (w 0x3c00c84150716 0x248442a8485002a 0x1c842898a930b12 0x1f0c5068a3a9f2b) (w 0x31ca7cbc32106ea 0x31ce42d886901da 0x172e43485cb0599 0x1cca698c79b1a61)) (q (w 0xea458d4f9981f6 0x2c5e58b82cc9f37 0x184a53bca770c25 0x3d447904f9d856a) (w 0x142c3968d230782 0x273418b86129e43 0x85c79089850dce 0x3842790c2b50d7a))))) (q (q (q (q (w 0x8cc002820f0e5a 0xb1c1b881d30532 0xad4484834b0d7a 0x27d43734005926a) (w 0x144fac3170642 0x1f0c7908953013a 0xb943d98a0d1576 0xd2c4818137056a)) (q (w 0x1af44d189091e62 0x17c44578e06800b 0x12b2457c621073a 0x3cc62858f21893a) (w 0x542571c20315c5 0x4bc15a820315ce 0x1fc407d82fe9f3f 0x1edc55d878b1076))) (q (q (w 0x238a7d0c2b50f66 0x374c25d80ed178e 0x1ee43ab8b571e2a 0x14cc1aa87d91c0a) (w 0x254a5e3c2b5025e 0x273433981db0bce 0x245c76082c708ae 0xdc442a83ab0532)) (q (w 0x2d5c3e183d9097e 0x1ee450680051576 0x28ec09b88c10f66 0x19044fa82b5178e) (w 0x240c29389090696 0x1651e86bd1be6 0x27d60a88ba90621 0x13cc3708dab0acd)))) (q (q (q (w 0x12446618860978f 0x28ec3dc8b570976 0x1ce40a844bb826e 0x4bc6d5c0f710c3) (w 0x28c41644dd3856a 0x1d643ab8abb1412 0x4dc5714fa382a2 0x3e7e07b8f9e95c7)) (q (w 0xd9409b8b771475 0x4dc5bb89309f4b 0x1d2c6994b77856a 0x5ac2278053016a) (w 0xa8c0d681b1097e 0x1ee41b8877516ae 0x80c5718c6f0f86 0x2f82029c355026e))) (q (q (w 0x294a05aca0d1412 0x113e22d8c150d26 0x113c48b849d14a5 0x37cc6948a3d126a) (w 0x113e484828b0d7a 0xc4041848d1345 0x113c46081bd02aa 0xdc45e382a3113a)) (q (w 0x275c48482850522 0x2cfc137864900a6 0x27742b08317066a 0x29d44718533126a) (w 0xd5409b8d29147a 0x2d440d87570f86 0x199a018c90312a6 0xa04029863f064a)))))) (q (q (q (q (q (w 0x31f40d681b102d6 0x1edc3dc883b0eea 0xd5409b820318de 0x1764145836880a7) (w 0x37520dec695057e 0x2274065866316fe 0x3d5401a89a308ea 0xb6c63581f50012)) (q (w 0x372c460429188d2 0x6f414880ed1532 0x24246f9846308b6 0x159c02989d70d42) (w 0x110432384f3139a 0x2a046958c39081a 0x1d5c40d8031194e 0x14cc4ee8953016a))) (q (q (w 0x1bb453a88e31206 0x25ac6948a3d0d7a 0x227403f89a28063 0xa4624e8698837b) (w 0x113e0e781d1082a 0x544c8838b0615 0x113c2ad8019001e 0x23ea185cef10d7a)) (q (w 0x12ec47e88ed1e32 0x24fc09b88088977 0x12ec79b88ef12ca 0x124430a8a67003a) (w 0x4345578671096a 0xda43c882850a42 0x17ec2fe8317060e 0x3d7c34d86ad0bde)))) (q (q (q (w 0x12ee3be85270696 0x23b44a283b116ed 0x267c02988d48ab7 0x2d5c12488f51336) (w 0x3a443db87b91076 0x184a029c55b0406 0x3c6c05a83210f4a 0x14c47e88dd129a)) (q (w 0x17bc2fd85fd056a 0x25946cd893e80a7 0x14840298f3711de 0x149c22b84bb0dce) (w 0xc2c22086470efa 0x21542098ef10696 0x3d7c2fe85fb0bde 0x1bb42b084b70d5a))) (q (q (w 0x14e51e869b0d7a 0x926314825f0ce1 0xc2e15e80d71c7d 0x229225dc7a50fe1) (w 0xda22adc137025e 0xb0a2b3c239047a 0x199e34c84b301be 0x1b8c6e68a670959)) (q (w 0x1d0c68787f08e97 0x3c646e088330f1e 0x264610182b503b6 0x381254ccdd90d59) (w 0x2aec5068a0903b2 0x184a0ecc7590eae 0x2b8e15a8991185a 0x20d662c883517d9))))) (q (q (q (q (w 0x3dc5e3cf2b02ad 0x1a243a54be18642 0x1e9c1f24c158d0a 0xad41908daa8f4f) (w 0x3b1c35f8780985b 0x19f47a94c6b9afe 0x32b25c4cb8905ce 0x766097853103b2)) (q (w 0x365a653c07f1141 0x1cfc5c485270d02 0x22aa694c3b10406 0x3d7c45d4d9794ca) (w 0xb146cb81370e7e 0x22942998d171166 0xbc4462869b05e2 0xacc1488ed68e7f))) (q (q (w 0xd2c31f82e50882 0x29143dd8bd7109a 0x3914405863504fa 0x12e425f8db11402) (w 0xec4001812f0d7a 0x252c2c685b70826 0x31e41428aa88523 0x17bc61c8da7167e)) (q (w 0x35a41488593130a 0x1af4694890b119a 0x4bc53a8a3d0d36 0x5ac69942918e7e) (w 0x1dd45228183035a 0x1d5c3dc807102a2 0xd5405a8bd3178a 0x235410188f50a66)))) (q (q (q (w 0x345c1488945133e 0xc0978a750d36 0x3d7c4a6416b8e7e 0xa4648488fc8307) (w 0xacc327849d0fa5 0x381417285271eae 0x283405a82910696 0x60c04181550eae)) (q (w 0x4bc51e869b0d7a 0xa462f78d4c8307 0xace0e88a891255 0x345c0c18f5f1339) (w 0x1cfc0b581838d36 0x1a045c4416b8522 0xe3c43144b99b66 0x12ce34786150966))) (q (q (w 0x1a3c33f8e631af5 0x20ac2898c730c26 0x12cc37347d383b6 0x3b43e98317186e) (w 0x12ce415851310b6 0x37ca3e9ce150599 0x2aec25948638a9e 0x22741ae8b8e8967)) (q (w 0x24267ca81b91206 0x2aa64d180831c6d 0x311a5c7c20318b1 0x116c09b82e903f6) (w 0x11f43258a0d0afe 0xd7448489170f86 0x127418b862713d6 0x217448186890d26))))))))) (q (q (q (q (q (q (q (q (w 0x44c52988a7146e 0x332c49a8c9312a6 0xe4c2ce49098a26 0x4bc4fa4bd783ba) (w 0x142c28e8e7093eb 0x3bb407f824a988f 0x188434686c103d2 0x15147d240ff8be6)) (q (w 0x28dc313881083d3 0x28f44d3481190aa 0x3e6a639c8551e52 0x39d2694c5131b9a) (w 0x31aa0b4c16d02d2 0x4bc25c4d9b81fe 0x12e26d5c2030973 0x34426d8c2030762))) (q (q (w 0x36c08d4db38922 0x398e6d889a29c2b 0x38da1a4c3491d0d 0x26ea73ace050eae) (w 0x76c5f04ec78406 0x24dc34682d49ddb 0x17bc3108d7f1536 0xc4e18b831285ab)) (q (w 0x2c6a54dc68f1a51 0x1b9c5338ef18d1e 0x3cae16b8119186e 0x3c644ab897b11d9) (w 0x2e3c41d82ea92f7 0x24fc477896f0406 0x25724bdc3b112f6 0x25ec78cc9451322)))) (q (q (q (w 0x3cde15180b292f7 0x259447e889711ba 0x74293897b129a 0x32ec30a8a670afe) (w 0x28dc6be849108fa 0x6d40b088391022 0x305417a8f950372 0xb324bdcf5f0a26)) (q (w 0x20cc347874318e2 0x18543138dc11a52 0x20bc5134f5383b6 0x341425687ab071e) (w 0x30dc6bd83170d1e 0x223444c8c769a0b 0x88415b82b90546 0x2acc163889b044a))) (q (q (w 0x118c41980cb0e86 0x7401b803b062e 0x299c373857f1b82 0x1a3c23e86150cc6) (w 0x20e44088a371afa 0x76c2898c150d5a 0xbd215cc4b30f0e 0x30942bf488d8292)) (q (w 0x35f4248847d071e 0x226628988391022 0x32a559c5271f45 0x15fc0dd803708c6) (w 0x24843318a671916 0x204451b8d7d08fa 0x144c79548118a26 0x20466658810984b))))) (q (q (q (q (w 0x23ec44a8f3711b5 0x22567ca81b9036a 0x2c6c293849113e1 0xf8c234838f0afe) (w 0x1d7450487e519c2 0x226407681570eae 0x258c44a88b90106 0x30543568f1b0762)) (q (w 0x204244ac99b0a26 0x225453a82f1184a 0x252c2898c150d5a 0x22663428f0a912b) (w 0x338628985ef1afe 0x37062898df11071 0x30dc37385a71de1 0x10541c545a78a26))) (q (q (w 0x1b9c2d388989be3 0x3d0478a45a78a26 0x32c0dd489986aa 0x1d0c5714ef188c6) (w 0x155435d4f2b907e 0x3d066658c928d77 0x23727a6cf4d15c5 0xc5c19086e70a42)) (q (w 0x34aa7aac94d0c26 0x1ef46994f57862e 0x39dc1378f789f37 0x13dc3de8ccb1926) (w 0x15a471c846b09e6 0x3de473b4c938ada 0x11bc27e856e9f4b 0x3ea614d83789f4f)))) (q (q (q (w 0xf827d2cfa506a6 0x334c11243e18102 0x77403d85a107ce 0x1ef41c880750e66) (w 0x168608b88a287cf 0x4dc517895b15b9 0x206c0ca495b86ca 0x3ea2669c0b515bb)) (q (w 0x2045954fa986b6 0x3eb605a881a9f57 0x3f27d7c2a90495 0x354c37340a7814e) (w 0x3ec61a58c789aa7 0x23e47d9c54512b5 0x36ce08e8db29f6b 0x272a3cbc7970a09))) (q (q (w 0x1dc5f34fb780ee 0xc9414f837a9f73 0x3ef648884ac9f77 0x9fe378827f0c79) (w 0x100a31ec10d118d 0xd9c37b46f188de 0x3efe01480fc86cf 0x34827e0c0b5120d)) (q (w 0x32144e94d218266 0x9f466f4fc38c0e 0x3f0c6428c590f26 0xf7c012839699bf) (w 0x1f4473f43df87ca 0x3c439a43df87be 0xe741fa47d181f2 0x17e458e43f58bf2)))))) (q (q (q (q (q (w 0x3f16007838a9f87 0x3f1e0e581d11f85 0x24427e4cdb111f9 0x29147bc4fcb8222) (w 0xfec02f83f09ef3 0x2a7e54f88c49f9b 0x33527e7c32106e9 0x3b2c3ca87331a42)) (q (w 0x120c0074cd5869a 0x1e46aa4fd188f6 0x4b41db84be9aab 0x125624a8cea9fa7) (w 0x3bf42898d9b1df5 0x191c799834099d7 0x303416f85c09b37 0x1c8467542df958a))) (q (q (w 0x33ae11583fa8b83 0x27344eb899112d5 0x3cac5c74efb92a6 0xd5c1908b6e9e57) (w 0x252455e8957119a 0x276c4c889d09e67 0x3d1e4c88f469fab 0x76c7ebc32117c5)) (q (w 0xd5c7a389c711ba 0x12dc15a8f331faa 0x24fc79e896e9e8f 0x3d1c7eac96512c2) (w 0x267478c899a9e8f 0x305455784f31e8e 0x3bec20f86ad0d12 0x1d0c35e8ae29df7)))) (q (q (q (w 0x2e3c79e883f13d6 0x27344a989d712d6 0x274278cc9c11346 0x3d1e79589b91e7a) (w 0x271c1ab81db17c5 0xad47998f4719fa 0x3f567ea8685096e 0x25744d383571e99)) (q (w 0x3f664ce899b128a 0x2abc27983171faa 0x1a143448c150dca 0x185478c841f0d5a) (w 0x1c4c4f54efb9df6 0x268c4a989d71e7a 0x3bee77d871d1382 0x3c66190804f1205))) (q (q (w 0x3f5638e80531291 0x26e27edc71d00a5 0x1c747ed89bb1e56 0x14c4b04f2b8d7a) (w 0x14e38e8fd51e56 0x25746398fb11e99 0x14c4ce899b128a 0x1c7437686bd0d36)) (q (w 0x2b22029cefb0c06 0x3a4a5afc49316be 0x3b5c0f083910882 0x1854313859b19f6) (w 0x3cca1c8c58d129e 0x31ce25b84f30a42 0x31cc3758313146d 0x1e944148b5f0722))))) (q (q (q (q (w 0x16341ab8f811d5e 0x253455e894b12ae 0xc4e15a84b71292 0x1f341c8c7331f49) (w 0x2abc41f807b11ce 0x4e40998b8f106a 0x2e244e889e50d1e 0xec41018f3d1e8e)) (q (w 0x2a0a5afc2b50006 0x1eac521882f1696 0x1b6c6614c738f4a 0x31cc7aa87f10d1e) (w 0x1b6e0ed82b50c2a 0x1b94279831716dd 0xc845d94c738dc6 0x2abc54188dd10fe))) (q (q (w 0x1b6c639868f0d5e 0x276c0ed83570a62 0x1b6e15a8b5f138e 0x80c5c78d6f16b9) (w 0x1b6c4dd89b9138a 0x25ba189c0030626 0x258449f89890e76 0x1c7442a831312ca)) (q (w 0xc4e0298efb0c06 0xad41ab85311e49 0x25744d38fd90406 0xc4c4ce8999128a) (w 0x3bec301871d00a6 0xc4e6d8899880a7 0x3e02029c05305e9 0x1cc43ce4603825e)))) (q (q (q (w 0x252a3cec2a50db7 0x2d7e390895312f6 0x12cc15180811c5d 0x1c844e6889d03b6) (w 0x2ecc4bd88949767 0x1c847ca81b916be 0x8140ff8d04912b 0x20dc0768c591ea6)) (q (w 0x22e445e84b30572 0x1c8444a88c11156 0x1ab20ffc0030a26 0x7fc0294205982a) (w 0x1c7c4bd41ff911a 0x7fc4eb89c70573 0xae44cd41ff80a6 0x7fe02981ff1346))) (q (q (w 0x7fc4b582b912c5 0xbc4455405380a6 0xb1401841ff92a6 0xae639d89ea8063) (w 0x7fc1d889c10062 0x1cec39f44b380a6 0x7fc25982f1116e 0x254a0ffc0530762)) (q (w 0x12ce0ff83b11b56 0x3a9a39fc16b12ad 0x252439f8895825e 0x7fc2598dab0762) (w 0x254a0ffc3b100a6 0x1c7438989c10572 0x386a0ffc1ff0762 0x276c3ab8ddf1486))))))) (q (q (q (q (q (q (w 0x22ec097818302aa 0x20c4dd89d705e2 0x25344eb82f11176 0x275c38e81ff00a6) (w 0x1bb40b5418383fe 0x16e46ef8d8882d7 0x2a820ffc531025e 0x7fc4d342b986a2)) (q (w 0x268c17888b302d6 0x60c4ce80531332 0x5ae0c189a30e3a 0x5ac02989091181) (w 0x60e4eb89531cc6 0x309460a88111e15 0x14c53a818305e2 0x5ac390816b0a26))) (q (q (w 0x14c44ad890280a7 0x14c002816b93d6 0x2aac541400592d6 0x206c3e68a4306ea) (w 0x226a0c1c357104e 0x1e245a68d0307ba 0x2c8c2358a091486 0x38e43e187c70f9a)) (q (w 0x60c64987bf0ada 0x60e2988f4104de 0x4cc7d28ac907cd 0x1e3c4158a430fc6) (w 0x206c40f8cbf0f9a 0x15a42208827103a 0xd5c0c184f30e5a 0x24d44ee898b0d96)))) (q (q (q (w 0x27ac2988a7511c6 0x254c4e685b70062 0x27044d18053000a 0xc67d68da0800b) (w 0x2704002871302d5 0x5ae65f87e8800b 0x14e38e8e0900a5 0xd5c4ab4005800a)) (q (w 0x24245d9896a8307 0xd464a98f950372 0x290c3e58f8d1edd 0x240c55487570ebe) (w 0x268c1a888c112a6 0x27aa1a8c00500a6 0xd421eec9031f66 0x1752002c0050e42))) (q (q (w 0x2c221a8c3c50bda 0xc8c5c143e78aa6 0x16e62f18d4c8967 0x31722f6cd6712cd) (w 0xd74259473f8c86 0x204622483868967 0x2d12484c5e90b9d 0x14924adc4ff065e)) (q (w 0x1a4c24e85ad0c46 0x25ee1ce8e07096a 0x101424186510349 0x1d9c1eb4aa98472) (w 0x103426f84e31192 0x36c06f84ad0a4a 0x25c02f8389093e 0x199431183f107f6))))) (q (q (q (q (w 0x3f1c391897b073a 0xf5c26f84c89557 0xfec22a84830032 0x8ac00880db07ee) (w 0x7ac17984ad0236 0x16b42da86870d26 0xe745558f071b4a 0xb32555c72312f6)) (q (w 0x309c4af4b2390ea 0x2c8c4b7896d11de 0x209c40d87431486 0x2902591cd790ad6) (w 0x258410182b510ea 0x2b444dd89c3138a 0xfec1e384691646 0x4140b1838d07ee))) (q (q (w 0x12b416c84f305ea 0x16d434981d3007a 0xe7438b8da50b5a 0x2aac391897b01da) (w 0x241443a804e92f7 0x284c5aa4aab974e 0x1f0c521872312c2 0x2fda591c32913de)) (q (w 0x2c8c4774b4d85e2 0x2c8e17888cf12da 0x2d444d0c1fd1341 0x13e407e4b558d6a) (w 0x2d7e0018b930fde 0xba25d9c72311b1 0x21044d08727026a 0x109c0c2861d060a)))) (q (q (q (w 0x3ec5aa8d670da6 0x3f3c3e18a0d01e6 0xad45f181d503b6 0x285415a8b731982) (w 0x270a420cfcf0f8a 0x7544d04b558e46 0x1f0c5f18b11060a 0x3cc15a81850312)) (q (w 0x2dcc3588b0101f6 0x1c8c4de8717138a 0x21d40018bb316aa 0x25220c2cb23056a) (w 0x61617981850e46 0x1eec3a1816f058d 0x1f147dd416f856a 0xd5471a88f8860b))) (q (q (w 0x12b25d9c6ab030a 0x241a5fbc4b51f96 0x6141ab83551766 0x255c1aa8840830b) (w 0x210627f8b01120e 0x2104463804f11cd 0xbcc00187171556 0x6160c28b2310ea)) (q (w 0x2692052c4290149 0x10a64e189cf1226 0x1d6a211c4230c39 0x31ec173475b86aa) (w 0xad407880f91342 0x173c03482129083 0x91c0bb4aab8ba2 0x13c41848a2882ef)))))) (q (q (q (q (q (w 0x142435f849d1072 0x14242c186bf0dce 0x73c0e886988a13 0x2ece4f789069453) (w 0x14220bbc01702ed 0xefc2624c258a9a 0x3aa408d883898bb 0x11743384c738936)) (q (w 0x31762a88c5c9927 0x1762681c5511aed 0x341635284c50d26 0x35de22a801507a9) (w 0x16d26c4c0090281 0x374a2fcc39d0bf2 0xf2c6a34dab865e 0xcbc0284d478c9a))) (q (q (w 0x554010815080a3 0x8241db84b89ba7 0xa7c19389e69c37 0x2e5c71e8c6e93cf) (w 0xcc4023c0470096 0x1d5c1858dd302aa 0x4bc29980b51132 0x123415680d09c5f)) (q (w 0x163c2ee85ce81a3 0x2644ae4e3d8d3a 0x1a47454e639116 0xcb47a14e939d82) (w 0x3abe27a84029d4f 0x3bee34586970989 0x18d432086f31019 0x3c96190804e9e0f)))) (q (q (q (w 0x13a795c5dd0b61 0x13fc5b74f338646 0x2ed41124f438a66 0x337a112c2a30102) (w 0x2b143b48d1109ae 0x1d5c222882b1412 0x280c0aa87a70eb2 0x2ed61d8858d0b6e)) (q (w 0x34421a4c2b50691 0x1d5c55d8a09149a 0x293607b81510eb2 0x1752688c2dd128d) (w 0x380a7a3c1cd03a2 0x20427a9c5590aae 0x1a940e283f10462 0x1c8c7044811878a))) (q (q (w 0x23462f788d09eab 0x28a27b7c35511d5 0x249a7c6c6bd0936 0xd547a68fad8bde) (w 0x1af420f871111e6 0xbc442882f30fea 0xacc00b8013001a 0x2aec3098fac9f63)) (q (w 0xc8c15a87b50f66 0x214417987f511d6 0x5c009800d05e2 0x80c7d889391a9a) (w 0x5c17987f50566 0x248a7d6c013001a 0x24f4479804f1c92 0xbc442883231f5a))))) (q (q (q (q (w 0x23ce009800d002e 0x15406a80290f05 0x2d24164821904e2 0x1eec3a1837304f6) (w 0x2e14783887f0f9a 0x3400b8357056a 0xc8c35889150026 0xd5c75b49159256)) (q (w 0x1fd4783c1db1d6f 0x5c2f785fd0fee 0x3ec61918013001a 0x3ec67d885e31255) (w 0x23cc7d882f1121d 0x232a479cfad127a 0x3d347d0868f155e 0x17bc40c87f71d22))) (q (q (w 0x1fd438e8e431ebe 0x24e4178885105e6 0x3eb449e835711e6 0x232e009800d002e) (w 0x23ce7488d6f171d 0xa7c18c883b00ad 0x3a4410f8eb70f6e 0x5c17987f503b6)) (q (w 0x24f41ab8013001a 0x3400982f110a2 0xc8c0b7421f802e 0xd3441f813300f6) (w 0x349c41a893906a6 0x1ff402988f3171e 0x1fd415a82031a2e 0x87c34d871705e6)))) (q (q (q (w 0x164c465891f125e 0x3400982f110a2 0x245449c407b802e 0x1744159893d160e) (w 0x74449a869d0bc6 0x190c1e9892b039a 0x1a742f185d50ba2 0x7440e6807b1256)) (q (w 0x24d417888511196 0x1ee00b800d0026 0x190c32a8db907a5 0x4c34e8c130ba2) (w 0x72c2f785af039a 0x80c588416f83a2 0x35343fa893d056a 0x4c006801705e6))) (q (q (w 0x16bc31089390646 0x20640e881cb0bde 0x232c03d892702de 0x4c49a82f110a2) (w 0x22a403dc017001a 0x87e3108da282df 0x7440e680130875 0x10ee40b85488567)) (q (w 0x16ba227c6c3089d 0x3e322a4c1d10396 0x1c4c61c48178d46 0x18842d948a98d7a) (w 0x10ea465c1d10396 0xd545b949158c6e 0x72c2f88b1c924f 0x2ba4579492f83a2)))))))) (q (q (q (q (q (q (q (w 0x3ade22a83d4960f 0x3a5a615c5111855 0x3e36364840d09d2 0x3eb6487861f05b5) (w 0x113e2068409089d 0x3a5c514840d0d91 0x3ec624d82470d3e 0xad43d28f4f0f55)) (q (w 0xc8c1948fac9e9f 0x2a741724fad862e 0x3ec42a686c89f8f 0x1a7c24d8a29048e) (w 0x3f2e0a084c89f63 0x3f56219819b0b11 0xde27ecc55101cd 0x73c7d64f6f9ede))) (q (q (w 0x160a7d6c1cb0026 0xd427edc54d0a0e 0x145466343518d4a 0x154c3518fca9fbb) (w 0x3f7e34f84c49f97 0x3f8615a832301d1 0xa3a7f1c5531fbd 0x14542564fe58bd2)) (q (w 0x13d42978aa09fcf 0x1a747f24fe989f6 0x3fae6d888189fcb 0x2f2a7f6c2f31f15) (w 0x15345e54fef8aa2 0x3fce33c84bc9fe3 0x3fd60418dcf0eb9 0x12c238ac7150a11)))) (q (q (q (w 0x3c43954ff78222 0x323474383308e57 0x3aac4b74c8d8006 0x2a947038b7c9d57) (w 0x1c8c356868905ea 0x11742fd86cb127a 0x14447678bdb0786 0x16a42584ff98a0e)) (q (w 0x2e3430945a99456 0x3b725c6cabb142a 0x1b4a76ecabb142a 0xd347f44ffb8cee) (w 0xdd42b7856d04e6 0xbc44b74fe986f6 0x27ac177896e9ffb 0x14bc1d68a029fff))) (q (q (w 0x11bc27d856ea003 0x374c1c88330a007 0x1f0c3ab830b179e 0x27942998e051132) (w 0x1cfa1c8c1271326 0x1e044ed90058796 0x1a645e284e30406 0x269c6cc85a50106)) (q (w 0x126c0f782ed0962 0x26dc54a82dd155a 0x231409383550722 0xb6416889571ffa) (w 0x1b41fc41ef92de 0x276c6d889a68723 0x36667048d170b4b 0x8e412e8267038d))))) (q (q (q (q (w 0x7be0f78906838f 0x13cc27f8eab11cd 0x27ac7ff81ee84bb 0x126c6cc89b683df) (w 0x3aae1ec8d998b52 0x1aa475585fb134d 0x1aa64ab82d90d56 0x27445d58ecf0721)) (q (w 0x27b41c785071ff2 0x20e425884af1c0e 0x391c4ab868919fa 0x231435481d305b2) (w 0x2a546d88cfc8723 0xe444d38e471d57 0x255c0f789c50d52 0x25bc7fe88c51ffe))) (q (q (w 0x366435641ef93d6 0xe464ab8eab07b2 0x276c10183030441 0x3b401e81f70bba) (w 0x3aac39186ad0722 0x20c16281d3056a 0x1040fb430392ae 0x36ea1c8c4b51ca6)) (q (w 0x7dc2fa839d1222 0x7da1c8c391007a 0x3fe41f88449073a 0x27b42838ecf0bf6) (w 0xc0c4d383910a26 0x292181c2c5118a 0x25ec3a481f7003a 0x185414d83010e62)))) (q (q (q (w 0xdec7dd83750d96 0x1aac5d38edb180e 0x255c16289e51a2e 0x1d0c4388abb0f8a) (w 0x1eb43b7818f0316 0x3dc19081d3059a 0x33f2052c8c511ce 0x239c0528a951f3e)) (q (w 0x241a052c8c512ae 0x338c0fb46a9832a 0x1aa44db83bf01c6 0x207460388a1091a) (w 0x2f6c1918edd0f8a 0x1484286851f13da 0x255c16281d3014a 0x2962798303138a))) (q (q (w 0x132c464845b17b5 0x239c08e850d0a3e 0xc0e24d8be102aa 0x14844f683231db9) (w 0x1aa62798be111ce 0xc0c0aa812f136d 0x20c75586a90eb2 0x255c0e980a5134e)) (q (w 0x3d92052c9eb118a 0xe7448843038082 0x2f840bf88e68d53 0x231424f849d0952) (w 0x3b41918bc682ff 0x27b47de817f095e 0x269c04189370bde 0xe4411e826304ca)))))) (q (q (q (q (q (w 0x29418181f703e6 0x23144ab82c503a6 0x17bc0e340a593d6 0x2d245d4815482ff) (w 0x188c2d641c7825e 0x4dc48342638bde 0x1aa63548e068e63 0x7cc0fb8e1902fd)) (q (w 0xc8c5f1417f858a 0xad41aa8ba703ef 0x5fe0e9817f120e 0x1d2610183b11711) (w 0x1f0c2908fcf11cd 0x24c40fb8a0d13da 0x126c4db890706aa 0x44402083030962))) (q (q (w 0x2940e982b502fe 0xad40fb40a593d6 0xbcc052417f86aa 0x3fcc367430393d6) (w 0x1e943a18a0910e2 0x2e262c68770926f 0x3666297846b0e89 0x1cc1048ae702a9)) (q (w 0x20ec13b85c295cf 0x30243db8fc70cfa 0x4bc1038bbb06a6 0x30261168c6c8cfb) (w 0xc5c37386850d59 0x26dc11683551d66 0x1484462871d1812 0x241c18180a513d6)))) (q (q (q (w 0x2940bf89ec814b 0x2eca052c90703a6 0xc841668abb0f8a 0x239c46280f703a6) (w 0x2960f78303014a 0x161c28385111aed 0x116c3c0417f8b06 0x126c69684cb09be)) (q (w 0x118426241ef8d4a 0x131a116c6a50b9e 0x3562181c45d08c2 0x14344734bb38106) (w 0x1cc02a81549813 0x3566791828e9a5b 0x35de28f850d001d 0x306635283cb1831))) (q (q (w 0xb32791c5111e19 0x21127b2c0f7065e 0x29147d24845893e 0xa941a686da9f3f) (w 0x3ef624f84b08db7 0x1e7c0968eeb0549 0x9cc3cc873d0e66 0xe5a775c37b06ea)) (q (w 0x76c5c443978832 0x2e262a687508833 0x3caa732c47d1cc9 0xe7c7fb4f2b8b1e) (w 0x3f3e08688e69f8f 0x2b2a7fbc50d095d 0x2b2e2c68a270406 0xc844738aaf13d9))))) (q (q (q (q (w 0xe4c7a74ff98646 0x2b2e15a86131596 0x16c27fec10d095d 0xe742fa8e070d26) (w 0x17bc38e8a989fff 0x127c08484ae9533 0x40262fd8e42a00f 0x163c67e86d91c79)) (q (w 0xad407b8b728db3 0x327c22886f299fb 0x3cc02a8a4316be 0x3a428087c30052) (w 0x2c041ba81f716e6 0x33f435882b51622 0x13025afc32906ae 0xbac403883b1846))) (q (q (w 0x4dc2a289550406 0x1c6c67c42eb8762 0x201e09e84ca8983 0x308e202840d0a49) (w 0x2f42050c5f50141 0xefc0074bd18a62 0x10bc7014baf975e 0x12ba67cc4df08ae)) (q (w 0x402e27984ff151a 0x327a718c3a31c61 0x37a26c5c4711b16 0x257c6138de99666) (w 0x23bc71a8e4912de 0xbcc49f82030bde 0x131a806ce1912ca 0x2a644b6500f88aa)))) (q (q (q (w 0x403639182f3201a 0x31f2060c2950181 0x5742664adf95be 0x15546184d039a06) (w 0x40461ae8b149863 0x257c809c69f01cd 0x405e1949010a02b 0x26244ae80810779)) (q (w 0x258c2f185fb12ca 0x4066179893f201a 0x406e44582a31c6a 0x121449f85890372) (w 0x2e0a80ec71905e6 0x40744af4c87990e 0x1554701851112de 0x40764b7854f0aa6))) (q (q (w 0x144c28a8d8b12d9 0x407e279901d0a4e 0x632810c1b91df1 0x149c1b28c9f150a) (w 0x23bc179893f203a 0x407c39190211116 0x1a2480c86aca03b 0x58455684af12be)) (q (w 0x408444582a31f2a 0x25b438f8a65203e 0x4f44285019a03a 0x40640e4901aa03b) (w 0x1280dc2f3127e 0x2b044b685131bca 0x23bc806901b12de 0x40640e4888b0546))))))) (q (q (q (q (q (w 0x3432560c2f3127e 0xeac3c284c7141a 0x204686c3bd0446 0x40244b2895d0406) (w 0x259280dc96d1ebe 0xa8c04088571eaa 0x10e45be501f927e 0x17ec244857f0cd6)) (q (w 0x1bcc31a901f12ba 0x1ac41bc87c31486 0x407e365893f0546 0x3d544b282031a19) (w 0x25bc715895d0102 0x2b044af901b203e 0x23bc44582a306aa 0x258c17981c9127e))) (q (q (w 0x4072560d019201a 0x1c8c5604d0d827e 0x356403388509583 0x2c8a033c693093e) (w 0xfe2591c50b0a1a 0x2c8c70183c108f6 0x19c5158d63095e 0xbcc34e86ad02be)) (q (w 0x381c58c500d8bc6 0x17742c780671ab2 0x2584686900d1b5e 0x19e179869d1582) (w 0x2bec44584751f55 0x2c661d5845f08aa 0x2bec3e1818d1115 0x33e42318355145a)))) (q (q (q (w 0x1314477896f0a4e 0x257458c8147140e 0x2c8c01d839f1c06 0x37342588a2b09e6) (w 0x24fc08e8ac112c2 0x19c004800b05e6 0x51e34e815d0d5a 0xe94742842f07f5)) (q (w 0x246422e8e0307a6 0x1a4c24d849d1ab2 0x2b044b0815f028e 0x19c00482f30d3a) (w 0x51e76985d880cf 0x19a0afccbf0ad5 0x31bc47740678bc6 0x180435645d98f76))) (q (q (w 0x1c442f78c6c95f7 0x15647014b1992da 0x1b9c329850b0efa 0x159c1a089331502) (w 0x1c4463686bd18ae 0x17f417a434192da 0x25b43888c6d0ca7 0x14743a543418682)) (q (w 0x31e42ab8e0309de 0x126c58c834114aa 0x25b438886bd0d36 0x1d2e7028adc8683) (w 0x107c71585fd00a5 0x14e1a0895f12da 0x366c61c43419d86 0x14847c48c790bde))))) (q (q (q (q (w 0x1c4435e869b0682 0x92a029c05312da 0x208c41843418526 0x24ce38e8d169063) (w 0x257c540cfb311dd 0x2574804896c95bb 0x2c647d9895e9633 0x2c66477805312de)) (q (w 0x85c53281ff1159 0x25b454c80049647 0x38626cdcb1907b2 0x2c8c4b24ec38e3a) (w 0x25bc4b68d9b1fda 0x17f47214b2380a6 0x3b4e29c88ee9b37 0x25b45918d9b12bd))) (q (q (w 0x11d45dc8f4a9f57 0x3d2e004811a9773 0x387449483d51ad6 0x3fb624d869f0996) (w 0x1634806c3ab1901 0x1d5c562896512c6 0x21547f6811d15ea 0x5247af8a990e3a)) (q (w 0x3eac49f8b1907b2 0x40664b68b2312be 0x257c24d87e91b99 0x38546b147e99646) (w 0x131429387e92037 0x2bd43b088272032 0x2a6442a8fed023a 0x52424d871d1ebe)))) (q (q (q (w 0x1a7c58c83d912da 0x3eac49f8b2312be 0x37341aa816a8fd3 0x126c08e8d0d11de) (w 0x257c3f488ad1da6 0x5ae029896f1646 0x15742048a990751 0x14c4b6856107b2)) (q (w 0x12b46e68b191f56 0x5ac4648e1d1f12 0x257c34f896d0936 0x315c45640539646) (w 0x1eec0a28ba082d7 0x5ac7d5888c8fd3 0x25b4591895f00a6 0x11f42428e0280a7))) (q (q (w 0x2236151822282d7 0x258454ccac11649 0x17f47854b2380a6 0x2c8c49f8513182a) (w 0x1c7c58c83d90b26 0x2c66029896112da 0x25b4591c71f19c1 0x2c644b1805312c2)) (w 0xa7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473081297118850762317849),(1,67),(2,1139536063473451095),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,12101392913613734584325),(23,128450877253388956818538501),(24,53332153073695),(33,69217054412140212074381445),(35,3468379716069084962823),(38,124830151204862002941583385),(39,572010483016966175),(40,1387177408263856153),(41,136901278269492),(43,108202661339683947062591529),(49,1035941177416278159),(51,75264155477504775639171124),(53,64987179143083960426365063),(58,12101455965657785245703),(61,1335449),(66,178283314408939000453610389508),(80,1121522215256924358),(81,126035128835749417312296977),(82,17047003262),(83,846779399837820634627183788036),(88,389300641935232441916208542080267184160785),(89,391842307860848669),(90,227055661408287),(96,131405465116806),(102,12986944728738600427537),(104,7416370328337436999816),(110,7342691439533838475398),(113,125908511482057),(115,135254830145734),(116,34088887402518),(117,66196437058138960729112723),(126,1033125766064871882756),(127,77380587638366978658607266),(129,968373436022988947),(161,14362542231),(162,3449191),(163,633902378211985201343145492646),(167,1261090910469521416),(175,38386973864503723826855958),(180,2150128559605231266784510059003908),(181,1013429776953016372),(183,1335320),(184,140754468610253),(185,1270082716897075218),(186,175930249560117),(187,10940022939),(188,1720444885033295959),(190,197370860421158),(191,77379738971042148947386528),(193,139649251532840),(194,1157563659410702489),(196,1441203012210237461),(198,175926021529617),(201,9150634525732254580777),(202,1585320401323089951),(203,1148544913002610895),(206,1144052860663341242),(207,572010484828864537),(208,118210990350469),(209,66498963579883003948712076),(210,1071984268623061157),(211,1265559329550417945),(215,1144037465621504206),(222,1117002668414541833),(224,1585320401322975249),(225,14093426709),(226,1040449724912705683),(227,3210003713942578470920),(228,1153045214564393105),(236,2576128492271751832375075084115988),(241,10773132750418941878276),(242,51177306242105847302383458256748167174),(243,732948758531360015135107252228),(244,572004986129915935),(247,571997517307447887335921991812),(249,810742502202318980),(250,1026915284316102788),(251,562984041838952484),(252,1026919682631049348),(255,572013784035155993),(256,163423802734133856290178482180),(258,77380587629361430081011912),(261,1400689311288639550),(265,95668787273862),(266,126455515512999),(269,563009333223718960),(271,139103724937380),(274,2693503890926592098321),(275,1013429776953188487),(278,70126220951342273326080198),(280,1108003719927357575),(283,1860056473481756734),(287,15237474527328594370601),(290,391846156487090201),(292,9445872507300859060397),(293,102266259734690),(298,1603336999258267693),(302,76774021236728125773815860),(304,1153052362061512877),(305,1121522216464916676),(314,10551758312384208519190),(316,10847144917140509089798),(317,170432825565206),(319,945896811412547758550583722047),(327,74357498236005667501834374),(328,17114800357),(334,175926021578769),(345,9076843046386605293731),(348,2576128490155799620174094440710188),(353,102266662445202),(359,1121523314164293729),(362,9445872513349582553256),(366,8412530502476195242009),(367,15237506057473788264511),(368,15790975927630359339028),(373,5111583206361390863820424969961503),(374,125908511432852),(382,572017632325533727),(383,886454532439467931273647169540),(385,131406069620886),(386,228701438812189),(389,423355409080950803),(390,609136020754357694537387278470),(392,169328817643540),(393,67707225059972261620293657),(394,1022421581635739802),(405,51177427936563469212387985891740778502),(408,19949194611137382822494212),(411,1139514621251829917),(412,851279847053607069),(415,13134536697924198768681),(416,1076465326785659042),(417,138551150149807),(418,138551150149788),(420,3210012724991264759828),(423,175930249535519),(424,8523413693780588830886),(428,175925014814737),(432,20892801507336),(435,14093884489946221633567),(437,2080959),(438,1035950524204638342),(443,210560637960240),(446,80273342496835),(447,120960708944025),(448,188022797295683),(450,125908847091913),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(456,9187469451138377777317),(458,1459208065542299652),(459,1459221260285812740),(464,8560320698774204096645),(468,1026932878649892996),(474,262474421489161483201370275844),(476,117653515739159),(477,507587455961990950708201242668),(478,3800484181232660586504),(489,963883583378350214),(490,1035941177416278150),(491,1035945575865442438),(493,11363649242107861958661),(494,17047683159),(495,446468079699696563647250176208109058965570),(496,1333105624627838993),(499,1148553160010948758),(506,8449545644995675234440),(510,25568968752),(512,1396185709312122905),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,9408974512256620175567),(520,986377388634980484),(521,15436906723),(522,119860593524899),(524,31133566403653505653219348),(527,140204713124072),(529,1639370194458026028),(532,9297771570875368996936),(533,170430141210655),(537,1153060606586691772),(541,2150173131189928875084353894891550),(548,1044949476249747589),(549,13209454080476299665487),(550,74357535088955371162083490),(551,140204243116195),(553,8560226109437932347527),(568,98966516506685),(581,8560302670631463428232),(586,1540282755445891091),(587,10920936384940078211079),(588,1801489334743490578),(601,4686036011753104908319),(604,463918595072901145),(605,15200572009439448866836),(608,9408884439714115485872),(611,122060220711062),(614,1013428127551529110),(621,1040449725517078678),(622,126035128804232467466305562),(630,14698111124),(631,139102650998985),(641,262472305979671133941301526556),(644,1153060607929073883),(647,1139540462795194525),(652,68010231796101449700802584),(657,1153060606586618013),(672,2576128491667288936085706875715628),(676,129757943210147),(677,2555846082063747991168796903096350),(685,10201260055),(687,139103322169492),(691,1564845),(712,999917328669024391),(714,9408956492909435797708),(720,815235105437220888),(721,120960708747417),(722,76775275948592059533041689),(723,9445872513349582594236),(724,1049454175321366676),(732,17114800359),(733,38388006954235494054682697),(734,1612356293946564646),(736,139103590686889),(738,1076488417469587590),(739,34088081997846),(741,1032535088169139764695795048484),(742,1144038015242321948),(745,1071984270166769830),(747,125357748822163),(748,1950157600536821798),(751,127008962584740),(758,14020336212679850819691),(764,1062975419631083684),(769,572010484828905497),(772,2031679),(774,170428463538214),(775,14093884496543895789647),(776,32947139744644019507281964),(777,11363649245956354228265),(782,1639370194458083372),(783,99515802632220),(790,9335097462319832735945),(791,5132066198220934963634022787743912),(792,71637304344289428509073540),(793,1135037413527748780),(798,84122638991388),(799,1648386740299874350),(807,1148554809681100897),(808,1144045712428351662),(809,136904835498136),(819,619044376919515665840421159092),(830,3800421130838011666457),(833,1108007568822427783),(852,70126147051756743531069572),(861,1148557008704381135),(868,1144052860663316666),(876,75264413966151874383954022),(877,32038858730242633994928144),(887,572008833883791398),(888,1010191112170163810792387452994),(893,9482775003198496850098),(894,270242367599198228),(895,8264573738418889465881),(901,1153061708313116862),(902,126450683011095),(903,14430011540),(906,1148557008301703387),(915,1751936540138848260),(916,1396185706023608345),(917,118779396986059571631013892),(918,139104865722574),(919,3449113),(920,139646433157143),(921,1823994134176776196),(922,1842008532686258180),(923,7748447747163028619411),(924,1265544484197122068),(925,4685936918815998263337),(926,1769972931565568044),(927,9076843046387611984070),(928,175930383663135),(929,3547445),(930,3579091736498750930966),(932,3800421132487279058966),(933,29319919527919613517226009),(934,15975159623998274682921),(935,13208332681420103868489),(936,1108007568822427798),(937,3252503),(938,51509329287318229499362734643490111492),(941,391839557940879368),(943,3514649),(944,3547417),(945,214020291254243630300654520572190951052600703864324100),(947,9224493560170953719986),(948,13134644785966536564809),(949,3416349),(951,3514653),(952,30528992813381748808515604),(953,262463237744553761983627837444),(954,3514655),(955,3547423),(957,3252517),(958,1148557009912447198),(960,125908712800453),(961,252559716987521837668862312452),(964,3449129),(965,3481897),(967,3547433),(968,103915929854108),(969,14499618272979467206722),(970,1783483730447679532),(971,307041169708493860410606764060),(972,1819512527466643500),(973,1842030525603495980),(974,32038674262801896899411984),(977,11252991316006586122306),(979,2951807853050911178760),(980,175930249445405),(983,9408852909568585629841),(984,2924855),(986,170427859386399),(989,3547447),(990,14942340130748496445506),(991,1585336894333083677),(992,80273342496875),(998,3547457),(999,1144052852139499615),(1000,15089733919008555704326),(1001,1607818055877165076),(1003,36875853429412795251048468),(1004,170427658002457),(1005,9445872513895646904477),(1006,463904849701183510),(1009,3449161),(1010,3481929),(1011,1616836251590639624),(1012,15976776443755646926886),(1013,1878068121400131634),(1014,1896082519909613618),(1015,14610298737421724516418),(1016,11363649242107862130708),(1017,3318109),(1018,756685010740740136),(1019,1026900988382969956),(1020,279245718563225617),(1022,900800198816596040),(1023,1134987379439861884),(1024,125908846616709),(1026,3449175),(1027,9076766473646993776787),(1028,31133049957880832490545174),(1030,1143994578694602878),(1031,8560329705974398263431),(1032,4706091021332848757699276466045081),(1033,963850593599782998),(1035,140204712845475),(1036,1035908187637710950),(1040,1585335794821480477),(1041,3514721),(1042,684627416702812184),(1045,3416421),(1046,3449189),(1047,3481957),(1048,2924897),(1050,255046176679795866753950859272),(1052,139103322128532),(1053,3481959),(1056,65969227100266819955268136196873854997),(1058,13154820243),(1060,29319919473868719998050324),(1061,1008886589873487968),(1064,810728206269186100),(1065,1860053722890649650),(1066,140754468692168),(1067,572013780746444808),(1068,4422080338314117699579800034803847),(1069,1032519373351505834276999733268),(1070,1148557008301211796),(1071,9335065921724982919302),(1072,2213848007114865426452),(1073,9445881521098727366875),(1075,15385147558008749203476),(1076,15385039458423552778281),(1078,572024229395677276),(1081,3137893),(1082,138548934582325),(1089,2693503884329522348057),(1090,725163654659670032),(1091,139103322169365),(1094,1333088032240312328),(1098,572010484829044761),(1100,423386195809214484),(1101,1333121018059104264),(1107,1153060607928795284),(1108,140204712960188),(1111,139103590490260),(1112,51177427936563469212387987540404125700),(1119,12987985061900783788040),(1124,136904097587350),(1125,139103590449315),(1128,75264081897717705106325636),(1129,1153058410315161801),(1136,76170591758966841065111705),(1140,14093884498193632993367),(1145,31133566489232894494941225),(1152,12130544221903226470881691335905116169),(1156,75264709141078651300290758),(1158,140202833838287),(1160,70126147096801536703266948),(1161,125909182521480),(1162,172881887584468717800025651669693069017118),(1163,136354073264332),(1164,9187550532977523703905),(1166,1148554808607236246),(1168,1153045214430617760),(1170,15053034108739421585474),(1171,270245118056062996),(1172,9187514494832574906515),(1174,1044961021792952484),(1175,15369576611),(1176,170430141186079),(1177,139104933036233),(1179,93394131737687874263891990),(1181,9150490364358582894632),(1185,1445712111812001830),(1192,210015244632123),(1197,4612235510914549719069),(1204,122406174390860263425384454),(1209,9445804950009323200717),(1211,1148541615004549255),(1213,636377351706862708714290880668),(1214,1044958822098567304),(1215,756688860038086696),(1216,125907571515539),(1217,1013420430365892744),(1218,140204712960220),(1219,572013783833526319),(1220,8486403092793753395252),(1222,136349240836228),(1224,486445391383273513),(1226,983027757818548728225922727940),(1232,262463237744544753136515039236),(1240,2150190453584401461496005454520324),(1247,14647106653327127003140),(1253,15089828501747556081668),(1258,1396172513494769686),(1263,170435509993494),(1265,4686035996358532907030),(1267,562974695184695304),(1271,21475328031),(1272,12618036868861838114889),(1273,12618036870511105556559),(1274,391846156487041044),(1275,2892057),(1276,3579091739243838603272),(1277,1720444885033271358),(1278,1720444885033271327),(1279,1720444882952806462),(1280,3468379737509561810964),(1281,3468379737509561810952),(1282,3579060201952221798408),(1283,1148536116574019782),(1284,3383639),(1285,1108003719121903763),(1286,3383607),(1287,154485544763414),(1288,279252315633008660),(1289,1720444885033295903),(1290,3416445),(1291,1715924790651093072),(1292,38388006945224996063772752),(1293,4612235516962065334364),(1294,4612235513113774637133),(1295,175936893616188),(1296,4990062092083231716573771790172182),(1297,1153045214564942031),(1298,1153061708313116883),(1299,13134545706772720951337),(1300,137455463973027),(1301,14094540948),(1302,227057674731542),(1303,1544804497485185046),(1304,1540282755446104086),(1305,140204444664040),(1306,16846127252),(1307,1153060608667254932),(1308,170428463489046),(1309,1396163717401845791),(1310,140754603188429),(1311,1148539965200285846),(1312,4686035995257209241638),(1313,3383679),(1314,14942159953224739758086),(1315,115462211010693),(1316,115462211281029),(1317,11363464594523139842073),(1318,31133049917337438513209366),(1319,1148557009912430812),(1320,1153060609405583580),(1321,120960373399705),(1322,1148557009912316094),(1323,572024229797994543),(1324,7674552683927042113669),(1325,1148557009912299708),(1326,3579091739247999860758),(1327,4686022494356415168604),(1328,210562987049040),(1329,99517077856296),(1330,10268082216),(1331,1067478469435760772),(1332,3449141),(1333,2941271),(1334,2548021),(1335,3579091739247999860806),(1336,436899746759016496),(1337,176478126587984),(1338,140754468380829),(1339,30527664611779644701933609),(1340,1932097572764876880),(1341,4686035998008136040479),(1342,6641535013599545688116),(1343,123709152665801),(1344,98964570038324),(1345,210015244730462),(1346,3137857),(1347,1148557008301686972),(1348,140204444541154),(1349,2629943),(1350,84122639171612),(1351,120960038019220),(1352,227053312294950),(1353,1153045214430568608),(1354,136905774579798),(1355,756688860037414952),(1356,1121520014353399849),(1357,9335183030162929844424),(1358,20871364656),(1359,1143996227424518168),(1360,262470492037476332793191841836),(1361,13422362687),(1362,896315842521899142),(1363,7933005284632488460420),(1364,76775349870719781553152165),(1365,74357719601440902301991080),(1366,14765711508),(1367,139102315061401),(1368,391846156487090196),(1369,67400824447229518330118164),(1370,139102315061396),(1371,77380587633839737786450082),(1372,1044947826982305928),(1373,3416373),(1374,9371909852130196578344),(1375,112713432014995),(1376,1121520014354227252),(1377,1153060607592603709),(1378,3383655),(1379,9187519004480523280552),(1380,1720444883154198590),(1381,31133566426180850310094889),(1382,4685968444013859700798),(1383,9445872500154973159629),(1384,123155570753576),(1385,1153045214363123867),(1386,9445804950007913750725),(1387,270242367599198216),(1388,9224371956933029240979),(1389,1153060609405452476),(1390,117659824807988),(1391,38387896273771052065603625),(1392,85838345315539249942134796),(1393,762648444787428043440544718889),(1394,20871364668),(1395,3800358069446434275335),(1396,3121461),(1397,37783433305389451108917273),(1398,3121509),(1399,37783433282875301464260644),(1400,37783433282875301464145940),(1401,14020097521897922011165),(1402,1261048030589820950),(1403,9076816019291618558130),(1404,3579091732649990455304),(1405,1153058410314932393),(1406,112713432014996),(1407,37783433305389451108974621),(1408,69827377725500),(1409,1720444884831887391),(1410,11807073769181906911292),(1411,11400659863431165681693),(1412,135254830145686),(1413,170432825540646),(1414,27649359932),(1415,32988905914399),(1416,69823015305254),(1417,274854729019115366590001463342),(1418,572025878327312444),(1419,1337602078234935316),(1421,139103322128580),(1422,1044961022799585444),(1423,9076816018191838306482),(1424,1044947826982289544),(1425,139104932896993),(1426,12080840745),(1427,571986293089943581),(1428,881490083173019089726008107049),(1429,3579082725450735730696),(1430,3579091732649990471688),(1431,9445881522749001547998),(1432,1144037465621381325),(1433,3137847),(1434,4686022485557972975654),(1435,14093997089284835516440),(1436,1540278906014343187),(1437,30528070408622419048865812),(1438,3579082725450735714312),(1439,1139514621721690274),(1440,1878069772278267964),(1441,1044945627757289607),(1442,4612235510914550038588),(1443,4612235510914415722556),(1444,169328817643556),(1445,1603349094557589540),(1446,77682671077908100805984285),(1447,21475876912),(1448,170428463489062),(1449,4686022487209388245054),(1450,1157563659410440288),(1451,3514711),(1452,2810167),(1453,10920927384338698674214),(1454,170432825565222),(1455,572025879266762781),(1456,9335160511064878760114),(1457,1711437685778513980),(1458,4686035998005317124127),(1459,1387199398496583700),(1460,4612172460519632535612),(1461,14765711381),(1462,23689936956),(1463,436900847075967036),(1464,563017030140674077),(1465,279256165802983444),(1466,188572754493532),(1467,423386198426689567),(1468,140754200363239),(1469,16643203095),(1470,77380550686333686760734924),(1471,11879637126),(1472,1148555905367113890),(1473,563017030878871612),(1474,69827377405990),(1475,1819524075560099884),(1476,1108009218089869462),(1477,3468379737511440990233),(1478,126035128835757662777286697),(1479,13208332683068834390057),(1480,2990405),(1481,1787965337157812228),(1482,12101392913613734617113),(1483,1288081172555046926),(1484,9076798001593969737874),(1485,6641476438213530296372),(1486,238048428572710),(1487,9187518998432538239112),(1489,1445724207111176252),(1490,4686035996358532907033),(1491,141303955308668),(1492,2531609),(1493,3800484180132679155720),(1494,170982581944430),(1495,8043748802220925706402),(1496,227057674731558),(1497,10920936402532599889945),(1498,20937876489859058136833828505528745992),(1499,756683907134595081),(1500,3579082721599223398417),(1501,170431214927919),(1502,9076843046387410395302),(1503,11437445230549153341465),(1504,4685896367176086364180),(1505,69827377766429),(1506,279244069295800328),(1507,2213847999418284015624),(1508,163279154610184),(1509,1108007568553951367),(1510,9076870067985173766183),(1511,153934379556871),(1512,4686035998008136097852),(1513,170426852696089),(1514,140754200477865),(1515,13134536697924534214661),(1516,3209972179398599802899),(1517,1144034165945630846),(1518,153940822007830),(1519,14093623317),(1520,238710573406298120),(1521,279256165802983460),(1522,1855552871975321687),(1523,1261037034399662085),(1524,1540278906014556182),(1525,1044961022799282309),(1526,10920927384338228887560),(1527,68723637919782),(1528,9335174028461703037104),(1529,13023964316573926596628),(1530,27917795388),(1531,70126147137333933349601433),(1532,16979828883),(1533,17046683711),(1534,1261055727171215367),(1535,1134986279256465449),(1536,138546787311639),(1537,571978045477560328),(1538,68723033817119),(1539,175925887311889),(1540,1144035816084848668),(1541,103367843513964111937658905),(1542,15237506057473788264470),(1543,1261089810957910024),(1544,2150128559605231334346751075393563),(1545,1121523316177813670),(1546,9445872512250003816648),(1547,1607853794636169276),(1548,1040455223410835663),(1549,12618036865012607426579),(1550,135254360244374),(1551,900799093062967305),(1552,314470321470415540720478142508),(1553,1135030266232430748),(1554,1153060607929049303),(1555,1720444885033213983),(1556,12617996332615759978518),(1557,1153045213423935648),(1558,29139004497942),(1559,8412679160296561352741),(1560,1153061707440578720),(1561,1153045214095073440),(1562,115458654150789),(1563,1153060608667295932),(1564,1153060609606852796),(1565,9076843046387410083975),(1566,115461875736729),(1567,1873567272162672702),(1568,9445881518900173889726),(1569,118210654806169),(1570,1067447680156934276),(1571,1139533865859792992),(1572,127558852305022),(1573,1013430327111630998),(1574,9335178538108174434461),(1575,572017632124321840),(1576,1400679964164792358),(1577,1148541614467727510),(1578,14362534021),(1579,139102650605721),(1580,13208332683068834390054),(1581,1040455222470705287),(1582,9076811512392852299977),(1583,1720444885033402430),(1584,77380661402821425928437922),(1585,1135033560404377661),(1586,1135017067729715261),(1587,93701196901652660139024406),(1588,14093884498192089202719),(1589,9445872502353862181033),(1590,140754200363223),(1591,170430141087775),(1592,77380587633821038034722840),(1593,76472860093831350999777426),(1594,1445681871416770596),(1595,2150190453584585897409895756611588),(1596,9445881522749001294014),(1597,1787965337627713540),(1598,1612349146651205673),(1599,1585320401323122719),(1600,1612345298024710185),(1601,1589840494832894014),(1602,13208364209366677250121),(1603,563009331210453014),(1604,136349911851069),(1605,108313439338637),(1606,767549120781034768296862334980),(1607,170428463259667),(1608,1148557008100319422),(1609,9445795929614452318384),(1610,120960373399709),(1611,139102315258013),(1612,4686035998008135876639),(1613,1612345298226036777),(1614,1720444884026662943),(1615,210015244755038),(1616,140204444549335),(1617,9445881522749269713084),(1618,1148536116574019785),(1619,9371594577064925274121),(1620,1139548711078707401),(1621,120960373399685),(1622,10330568534579856220180),(1623,17614238560735380151456110419145769004),(1624,563003281815871513),(1625,210015244501051),(1626,1026940575633997924),(1627,1396149972902338585),(1628,136347965464671),(1629,1148557009711014095),(1630,14130629332913430413334),(1631,1589840493758890006),(1632,208924121587772),(1633,14765670421),(1634,208915598762076),(1635,120960708944029),(1636,208915598639163),(1637,1153060607593193645),(1638,544758600627463339923745218568),(1639,10551960975468025602070),(1640,1612345298225651719),(1641,53332488675359),(1642,421967749342211455522458737093282501902340),(1643,1148554258851373191),(1644,127008492937417),(1645,1148541614467260561),(1646,1148557009711120606),(1647,487322567291501352247799435107966036549698),(1649,936859236700397701),(1650,1445703310819639303),(1651,138546786803735),(1652,170427591024662),(1653,8560226109437798326437),(1654,14020966716625669029933),(1655,14020088501504192159789),(1656,1612345298225864751),(1657,175925887344657),(1658,25703202876),(1659,9371914347487110922366),(1660,1004424226965717044),(1661,1603340847884836932),(1662,279256165802811417),(1663,8032705751221024315005589015511069),(1664,1603336998922854436),(1665,9445746393866841956505),(1666,8781690632659889864870),(1667,175930384293947),(1668,1585385272844730389),(1669,108312969494662),(1670,7932910683750807928884),(1671,1333088032240345093),(1672,68916667739741308687400985),(1673,279256163923705876),(1674,127008023060630),(1675,140754200477897),(1676,235846922059796),(1677,14094897809208564785231),(1678,990910128676315293),(1679,14093884496543492988990),(1680,1787976885251268612),(1681,136354073288905),(1682,9298167939327006572692),(1683,31133566489232893689511958),(1684,9335079445721226248392),(1685,140204712886460),(1686,1261048030455603207),(1687,269902968788186869195566759980),(1688,33551602663459632861003820),(1689,1819512527466668073),(1690,981902380337037398),(1691,572024229194088508),(1692,29058646076),(1693,279249567927812104),(1694,1585320400517718047),(1695,119688342092277903713206338),(1696,140202431144134),(1697,423386198627786759),(1698,72241878047169870420320452),(1699,9408884439714182652111),(1700,16644243497),(1701,16643334169),(1702,17114800360),(1703,2951807851951399550984),(1704,29319144656548039114235912),(1705,1153060607593316540),(1706,12101519016052702519301),(1707,9408947490108965724358),(1708,74357498236005667501834391),(1709,1612345298226110505),(1710,1400689311489990687),(1711,4686035998004511760409),(1712,9408961004756541432034),(1713,1026936177184374916),(1714,170430141087763),(1715,1711436586065690677),(1716,756658070088245288),(1717,8412697197792869286036),(1718,26297162171447533185081369),(1719,2941239),(1720,122408425186410819356295234),(1721,905331838540906661),(1722,1585320401457192977),(1723,121509860581509),(1724,139652338819167),(1725,1139548160517742812),(1726,139103322013844),(1727,1153060609606852828),(1728,5192928283521803745930055792517254),(1729,6198754580444501057576),(1730,2535563670948496279326199804018734),(1731,9297915671219567656989),(1732,83573018345605),(1733,6641530497904686121052),(1734,38388006895683748747452445),(1735,85837127740363342447091732),(1736,4612122919274464043068),(1737,63778253305456582278062212),(1738,74357424376962982666748038),(1739,92362466721816),(1740,3579060206902843064342),(1741,139104932782249),(1742,1044961022799421613),(1743,435579043897361968613270922093486078681105),(1744,1585320400987488287),(1745,129757876101284),(1746,1121526065091354820),(1747,1139532215585407016),(1748,815243901531111464),(1749,562997785734127641),(1750,12618036868861838041110),(1751,1121527164602982497),(1752,463918595274252313),(1753,12618523288958749302857),(1754,8560329699926614810820),(1755,14765711556),(1756,140754200355017),(1757,125908847050953),(1758,9445795942809799827632),(1759,708130115659372115451963482134),(1760,9445872513349582594196),(1761,563003285842878486),(1762,1711543788650594349),(1763,1153045214564786336),(1764,262470492332655769768214151186),(1765,153937466564628),(1766,14765670533),(1767,1914069978505052168),(1768,9187528000683587739782),(1769,153933305790469),(1770,1148545463832068262),(1771,309517049676330112222436499502),(1772,9335174033409303806120),(1773,122060220211335),(1774,21475229727),(1775,1544804497686716438),(1776,1261048029516054545),(1777,4686036005155297280092),(1778,1153045214564942025),(1779,120959769223301),(1780,1724948482110046239),(1781,981897982155882520),(1782,136904298913961),(1783,1108012517094449353),(1784,65894242622850078675615876),(1785,1153061709118496990),(1786,1044948926493917320),(1787,9445881514501254799550),(1788,1153061707440578750),(1789,99516138307731),(1790,1139541011276013700),(1791,1040449725517054102),(1792,1153060607593439420),(1793,981897982156111924),(1794,1860038328989499417),(1795,125908175888532),(1796,17181909223),(1797,8560329699926145007752),(1798,1139548160517439645),(1799,69827377725469),(1800,77380587633858430155210914),(1801,15385147558008279416877),(1802,6641530511650326749316),(1803,138003609215111),(1804,140754200355045),(1805,56630687506439),(1806,1108003719927685270),(1807,1540281106178498585),(1808,140754200477925),(1809,4685909895569302077462),(1810,4685909895569301823513),(1811,1396185707030241305),(1812,139102650605716),(1813,17114800329),(1814,124809335308436),(1815,29319661156389747737985049),(1816,125909182554260),(1817,140754603155688),(1818,140204444549345),(1819,1261055726500126728),(1820,193520556818509),(1821,136904097587335),(1822,1121527164602982598),(1823,423365854844108825),(1824,1035941177416278183),(1825,139104932921559),(1826,31133566520765789206003734),(1827,136905708339425),(1828,136904768757975),(1829,3468267136524163956758),(1830,47832782749727),(1831,1139538264443338916),(1832,563017030140936221),(1833,125908846977172),(1834,1031445274437263513),(1835,9445881507354093740240),(1836,14765162643),(1837,9445804952206936891567),(1838,1585336894333091871),(1839,175930383761439),(1840,9408852908469007302810),(1841,6641516992599805034512),(1842,1121520017173348559),(1843,1121520016703258776),(1844,6198813155830516449320),(1845,1139534415212748953),(1846,3969679664935280474793129573946818688950059052),(1847,1044945627757215877),(1848,1008926177124515936),(1849,2515281262251981717995589676318748),(1850,3468379733111917977608),(1851,1819630178432155689),(1852,15238406781248626540566),(1853,8154384229017440518280),(1854,945868635180155013),(1855,119687567288493311217205314),(1856,20871348255),(1857,32988704530454),(1858,120959769190533),(1859,1396163717401845785),(1860,193528878342224),(1861,140203236565158),(1862,10920927384338698674184),(1863,9076870068535266394247),(1864,1396172513494868009),(1865,140203236565127),(1866,519972560685230346670207241320874834755615),(1867,9187514498681872695496),(1868,70126184003803232857030790),(1869,1391638675888308232),(1870,3726512548007251353608),(1871,1711436586065633325),(1872,5050909320894186727920939218616524),(1873,95668787273879),(1874,139103322169540),(1875,11363757328498919055401),(1876,139103322169477),(1877,9187591007089449050137),(1878,1842030525804879918),(1879,1010196854899879905402200621122),(1880,572025878461734937),(1881,391847256468660249),(1882,11363649242107258052628),(1883,1035942826683719814),(1884,572017632325853209),(1885,98964569841716),(1886,1148544912062988454),(1887,123315119627687931564097602),(1888,140203236565190),(1889,139104932913381),(1890,1612349146650951721),(1891,1035951066040311847),(1892,129757876101316),(1893,222108462866476),(1894,1135026966690889852),(1895,9371959419221405409406),(1896,1035947774888738918),(1897,810717758425391156),(1898,8523332621290513662121),(1899,981897982156013608),(1900,9445881522747390468275),(1901,1711436585126035509),(1902,15385147558008749203492),(1903,1441185969645920293),(1904,71946493676245762537683182017566621702),(1905,1819512527668027438),(1906,756690507694317608),(1907,1603338098971279396),(1908,9445795938959898312873),(1909,3568500365629886830936668127471297031057850372),(1910,3726481016211514793992),(1911,60755385385630143480086664),(1912,4523492387239070366870912740982920),(1913,981897982155915292),(1914,1387164214124494893),(1915,11363685274753373192237),(1916,1153045214430232721),(1917,122060220711091),(1918,139103590228131),(1919,3579082729299630088217),(1920,125907840344228),(1921,1148554259522642124),(1922,14094852773212156780569),(1923,4685936921013209440297),(1924,1112516666678870180),(1925,1139547611433074913),(1926,1153045214430601376),(1927,1139547060267884750),(1928,1117024113858846924),(1929,16643710999),(1930,1261055726500126740),(1931,9187519001181518635156),(1932,1116962533086240797),(1933,136904834859108),(1934,127007486189734),(1935,1391626030229389320),(1936,14765744324),(1937,140752589529248),(1938,572010482547023901),(1939,8781695141206782714022),(1940,981897982156275784),(1941,1121523316177797284),(1942,1076487319165960318),(1943,9445872497402972487837),(1944,16980336836),(1945,572025878662783007),(1946,9445795942808659026095),(1947,3209972182147781599249),(1948,69825297088550),(1949,7748194942240954539450896461873196),(1950,4685936918815998287913),(1951,103374632023873477340020758),(1952,9445872497403442348194),(1953,37782510923154717831061533),(1954,1121520017173192864),(1955,1108013067185733795),(1956,9445777915215942647983),(1957,6641530511650192507015),(1958,633901773896041289189545123881),(1959,11400551763843016368132),(1960,8560226109437932413063),(1961,9408843898519966613556),(1962,16711999713),(1963,140204712886333),(1964,1035911479930707992),(1965,5903647236803349586053),(1966,1148554809681158351),(1967,16980582631),(1968,124809201172684),(1969,194065480204308),(1970,11363757328497979400217),(1971,1044961022799741061),(1972,139103053307932),(1973,756652568838610967),(1974,860289795288826018),(1975,21476171824),(1976,4685896366076104794132),(1977,589329584920738304981307015302),(1978,139103053660188),(1979,1044962122512277637),(1980,262463237855234218180017823750),(1981,1026935627428962436),(1982,1441321209106374676),(1983,1116979029250982020),(1984,572010484828905494),(1985,14906410433264178659369),(1986,125908243038405),(1987,123160269340877),(1989,1139537711398584407),(1990,628949711544995949054438998202),(1991,1540300897656692758),(1992,17614238568165740544017971682778382365),(1993,1076480171736342663),(1994,16980385952),(1995,391847255998717981),(1996,122406174444905658178486278),(1997,262470492037476332793191866409),(1998,1387164214594281513),(1999,792313664112018044867548717062),(2000,11474338740137854574621),(2001,28412966764657727445843988),(2002,1819630178432000029),(2003,1585320400316342301),(2004,175930383654953),(2006,10939768893),(2007,837766849014022289),(2008,628949711471123401617901682851),(2009,8523538463),(2010,123153825923159),(2011,123615875086324775648419849),(2012,1261037035473543173),(2013,175924880678941),(2014,13154549907),(2015,1365185175439622160390),(2016,1860126292537253975),(2017,1031448572972048548),(2018,65894242622850079749456006),(2019,115462211051653),(2020,8485894127208901099545),(2021,77077323003655157993062534),(2022,1044949476249731207),(2023,1143998427991883804),(2024,119860794826885),(2025,12618036868861837647879),(2026,5192923324204900888526354222653589),(2027,279252317310844957),(2028,1108009217821368518),(2029,1153045214363574432),(2030,123709488013469),(2031,1121518367436062918),(2032,68723637919766),(2033,9408960997608574828742),(2034,75264155684696749931561094),(2035,123709152592029),(2036,58492522495126516876928237622786490412),(2037,569496548808012795157101748249),(2039,9076811512392852299911),(2040,9076811514592211124359),(2041,1540298698364862486),(2042,10367398970685036765209),(2043,120410617389204),(2044,9371891829487295766581),(2045,1711436584522055740),(2046,120960373203097),(2047,1121522214786859156),(2048,29319661214948087363190792),(2049,1585335794821341257),(2050,9076843046387612049615),(2051,14765432979),(2052,139104932782281),(2053,7748321630426986422324),(2054,1612398074918617129),(2055,999917328803684502),(2056,572025878327296031),(2057,136904097587398),(2058,9187478456688364404788),(2059,572025878327058461),(2061,564564133899171536574528807044),(2064,1153045214430175377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fbc7ef8eb70b0d 0x399a58cc69f0aa2 0x17147f14ba19582 0x38d2670c68f1c2e) (w 0x9a41a04e178bde 0xd0618386750ce6 0x310634d8c411231 0x21e24d0c2bb1341)) (q (w 0x1fa6379887f0fd2 0x399e076838f0e1d 0x27ea5d2c5311749 0x604546437786ee) (w 0x132427486989f13 0x1a62274c0db01be 0x138c0f78fab81ca 0x126c27484af0962))) (q (q (w 0x40120f7c58f0d4a 0x188c7644fed8d4a 0x7ba802c7811d93 0x343426550198016) (w 0x1a94428811b07a2 0x407e7a98a3ea03b 0x1a0e6a0868307a9 0x2e4a060c4650181)) (q (w 0xf4a232c07900e6 0x281a811cec11d26 0x2e844af5025944a 0x5ac2838960a04f) (w 0x1154812416b92c2 0x196c382445988b2 0x25ac2718e330d36 0xd5c379465b99f2)))) (q (q (q (w 0x40a653d88ee9c67 0x11a432d896f00a6 0x196e4b5816b09e6 0x5ac2798cd311dd) (w 0x11544b58cf9202a 0x196e217865b1c06 0x14c34d817912dd 0x40564f98aa099f3)) (q (w 0x40a2815c4552025 0x1c5c4b7805309e6 0x5ac4b584690cb6 0x196e1aa89d482d7) (w 0x2756206854d1d2d 0x364a814c05312d5 0x10145984d93812a 0x15643518cdc9663))) (q (q (w 0x1b2c8144cdd8c8e 0x3fb62ed8feca053 0x28f213fc27f0de9 0x11ac2b24a3d8e26) (w 0x1784407502d8a6a 0x3646e4502f8b1e 0xf446ff40d989ae 0x23c1e183f489af)) (q (w 0x27c44df87ee87eb 0x25aa4dfc5310c6e 0x37fe2658dc98d3e 0x1cca818c49b078e) (w 0xc9c66787991ba6 0xdd41bc8d07191e 0x1f0c3ab87bb0eee 0xd9464f8a2d10fe))))) (q (q (q (q (w 0x40a44b6896712b2 0x23bc08e88ad008a 0x37245e585272062 0x12b2667c49b12ba) (w 0x3d4c1cc83f302d6 0x37245e58ccf12de 0x25741e3903100b6 0x4fc6ff4ccf8936)) (q (w 0x257424d83c7199e 0x30d60888c34999f 0x299404082a30779 0x308c22f8a591116) (w 0x1b2c09f83ab07aa 0x37340b5806712ca 0x258c56080530936 0x1c3c1cf895d074e))) (q (q (w 0xef6686811112d6 0x118c53d8a591735 0x3d4c2ae852512de 0x25741de84c509be) (w 0x25841cf84f302d6 0x1c3c6e686cb1456 0x25ac029869f1582 0x23bc68681110936)) (q (w 0x29665338d7a877b 0x27bc101858d1285 0x35342f78a6512c6 0x23bc34f84cb0756) (w 0x25940298a8d0652 0x4140868111203a 0xef44b7901f1456 0x12ba4a1c96b0936)))) (q (q (q (w 0x362a0d7ca8d035e 0x250c37681af0302 0x387429389612016 0x14c34f88c91582) (w 0x6be24d83bd12d6 0x1d5c1ae8539046d 0x257449f8af511de 0x232408e8d170bfa)) (q (w 0x258463680530d3e 0x8de0d788ad1742 0x226c2b484f51e75 0x1d84521878b104e) (w 0x1ac450e87570eba 0x12bc26f8d6a877b 0x55c08e80ed1c3a 0x258c04183bd15ea))) (q (q (w 0x17bc4ae8965127e 0x256468b8e090bfa 0x31b434f80530936 0x6bc4568ba112c2) (w 0xea211bc2370a4e 0x373425683bd9662 0x149c24d856909e6 0x3aec37a494392c2)) (q (w 0x250c50ec81b1486 0x1c8c02986b10dda 0x29f24a1c527046e 0x11843374a7b822a) (w 0x137c67d855d0c2a 0x12c4257838f02d6 0x20ac3a0829914f6 0x233c43f88770f9a)))))) (q (q (q (q (q (w 0x23bc1ae8b7113f6 0x250c1ec85fb199e 0x1ac4376849b0a4e 0x259411b872312c2) (w 0x78a4a1c05312c6 0x1f8c3bd859d172a 0x207c18e87951056 0x2d1412c8639103a)) (q (w 0x1ac450d8a5f0ad2 0x358c00e8ed30b1a 0x243c4b38baf12ba 0x8dc391896100a6) (w 0xeac4b181af115a 0x13cc258838f1456 0x21420f1c49b095e 0x3a5c34c839f01ca))) (q (q (w 0x12bc0f1840d09c6 0x259434f849b0962 0x232471d90130826 0x17ec1fd40e59286) (w 0xcc0b58c231d2e 0x29ec70a8dcd007e 0x250c71d88c901ca 0x14c36581af0936)) (q (w 0x18ca01fc2370e46 0x137c3a840e584d6 0x10e401985251c2a 0x29ec0b5897b07f6) (w 0xbb41c2839d199e 0x1b2c34f81af07b2 0x5ae2f7872300a6 0x38ec46480db0711)))) (q (q (q (w 0x1ac443641e3a026 0x14e4711425980a6 0x232408e88ef06ae 0x149c50e85688ef7) (w 0x14c35884f30ef6 0x1dee11b872312c2 0x94408f80790ec5 0x1d0472f815102ae)) (q (w 0x1f343b087771a0e 0x1bd453d887f008a 0x13fc27a835d119e 0x3b4293825911de) (w 0x1dec6e68aad03c6 0x256401f816b12ba 0x1ac424d890f12ce 0x8dc391896100a6))) (q (q (w 0xef201fc1af115a 0xf4411883d91826 0x12b46e6869f199e 0x13fc12c416b8936) (w 0x1bb40b58a7b119e 0x8dc391896100a6 0x9620b5c527007e 0x2584293816b09e6)) (q (w 0x344a0b5c2370e46 0x29ec08e84711d76 0x3b40b58e3b1192 0x5ae0d788ad00a6) (w 0x14342388c9911dd 0x14c80983cb1c06 0x7ec6af425989e6 0x380c22d86430ba6))))) (q (q (q (q (w 0x12bc12c84df11de 0xfc2f1816b1456 0x14c11b872312c2 0xfe0d788ad0936) (w 0x3d2a0b5c27d0f31 0x37427842378022 0xfc4b540dd895a 0xba46478200807f)) (q (w 0x96669f8cfe8403 0x1c247088293165d 0x78c55642938d7a 0x34f23b1c49b1b9a) (w 0x1c4c149477b88d6 0xfc6a6896e903f 0xfe0d7896b0ca6 0x256a0d7c3570319))) (q (q (w 0x6cc05646538d62 0x230a056c0cb019e 0x1caa067c95505e6 0x97c7b6472b81f2) (w 0x3dc46b425f860e 0x2e441cb4307916a 0xb412b85970846 0x165e2db8cde8847)) (q (w 0xe4c2498cd1137d 0x1da42ce89f1097e 0x21e44158805028a 0xec42c6853110ee) (w 0xe4c011459d8b76 0x1da402a8493137e 0x31644f88c85097e 0x20ac29883b10b3a)))) (q (q (q (w 0x5143f1880510ee 0xe52011c58d10f2 0x4945c94393804a 0x2a947034395823e) (w 0x234c05086890786 0x1ffc0b38dfa8b3b 0x50c05780b90356 0xeac671901308ce)) (q (w 0x1dd463e85bf0c6a 0x49c3db87b91076 0x15cc482835517a6 0x14442838ecd0af6) (w 0x27644aa82030b1a 0xbbc17888c31b72 0x145417881bb0afa 0x1f474d8eb48173))) (q (q (w 0x59e15181db01ee 0x241468180b31369 0x59e15181671186 0x26d407b83570691) (w 0x38d463680cf13da 0x6ae19089550c02 0x62c013842502d1 0x1dbc24b8a27031e)) (q (w 0x1eac3d6878b105e 0x230c48280f71d6a 0x76c0b3889f0372 0x27644b683210356) (w 0x263c4f08db90172 0x1454472857d09e6 0x14442838ecd0882 0x2e62528af6804f))))))) (q (q (q (q (q (q (w 0x2d820b3c10905b5 0x16a416d41698942 0x6ae2a28c4e831f 0x8da212c7810b59) (w 0x127425884ad0a1a 0x10943188f2a8a8b 0x15ee2ee858f0f02 0x16ee28385111dad)) (q (w 0xe241c385e507ed 0x9cc20e8aa08c63 0x33241bd83750dae 0x1c8c70c47e39b8a) (w 0x1b662ee86d890db 0xf9a3d7c1b70f5d 0x13d465743e78d46 0x243e71c85690ada))) (q (q (w 0xb9a4a1d0031541 0x1b4213cc2e504f2 0xdce193837304a6 0x25662838511122d) (w 0x3dda4adc513188d 0x16dc36c49678bc2 0x1c562a787148db3 0x169a4bdc71f1b81)) (q (w 0x1a7448445a78e3e 0x1cfe2ed873e9213 0x201a4c7c4a11fe1 0x156422c48078946) (w 0x3fe77e80fe88b3 0x8b2021c1150085 0x97c1a0422d8796 0xd062ac902484bf)))) (q (q (q (w 0x34c24dfc4572055 0xad417f49f18c0e 0x1a9e3538c1485ff 0x36620e6c1cd1021) (w 0xe044ca4811875a 0x26560788bd88703 0x3d0a20dc41b1ce5 0x14cc3a54a1b8652)) (q (w 0x28760958ae68e97 0x13023f1ccc50fc5 0xad45104a5f8912 0x18142f64a7b825e) (w 0x29f61cd8ec88bdb 0x19bc2e882831555 0x1c6c36188629583 0x2b9e1938cf290c7))) (q (q (w 0x174256acad516f9 0x1a843468b810506 0x2cbe23e846695ef 0x213c201853b04fd) (w 0x134c369427f9d7e 0x2a1472f453b8d66 0x1c8c77c4a85984e 0x2e06127859a96c3)) (q (w 0x212a525c32f1495 0x26ea5c8c13d027e 0x3cac7ff89a90626 0x7c41d381190e1e) (w 0x541e7873e8627 0x98e34e858f04c6 0x1cfe35185531795 0x2e5628385111e51))))) (q (q (q (q (w 0x38ca5cdc721186d 0x39625d0c35719ea 0x17bc7244bd9820e 0xc5c0768f70982b) (w 0x1b9c4ed88fd1072 0x149c35f871509ce 0x146c49085831da2 0x275c38f8a7512ca)) (q (w 0x142423e8ed089cf 0x1c7c0b884e70aea 0x216c4a644e793ae 0x276c5818afb10ee) (w 0x1a1435789c70752 0x354c2d38433150e 0x3b408a819b189a 0x162447e8a7512ca))) (q (q (w 0x275c28d871f09ce 0x2f5400244e7935a 0x12bc4bd86891266 0x26b44eb871f09ce) (w 0x5c47ea44e78a36 0x1d8c55685511da2 0x309428d892b1d4a 0x139e4eb84e70e3e)) (q (w 0x6aa291c3170a45 0xe5c1f141ab86ba 0x141c766439787ca 0x1afe17880528b4f) (w 0x10bc283847d1d99 0x300443a8e8290b7 0x153425789b5021a 0x160c4908ecd093a)))) (q (q (q (w 0x2414178896d056a 0x227c79b89b49243 0x6e42ba88e51192 0x121449081b502ba) (w 0x524067890510b6 0x241242dc2f112da 0x8a41fc49219c4e 0x2d5c2938f3e950f)) (q (w 0x8e43284b038f72 0x2df477484610c66 0x38244c180a1045e 0x1ab43448a7f0912) (w 0xd5c5814c018bfa 0x230c4b68921025e 0x21d40db80c89607 0x1b403f82c9113e))) (q (q (w 0x10b407689a5029a 0x12b42578a7f086e 0x2e5c057849b0a22 0x49c55d875f0eea) (w 0x241476687b30f72 0x149c2a685511242 0x17ec72440af856a 0x36c1d4870e9243)) (q (w 0x374420281410016 0x1a6c6298fdf1796 0x38d42fb81490aa6 0x52416282f50936) (w 0x57442d85868bef 0x230c2a987191192 0x17de49085f6972f 0xd1a613c4590b0d)))))) (q (q (q (q (q (w 0x1a4436282db0ace 0x2a94382870b0b52 0x38ec2268fdd0b8a 0x1a7c49c849b2026) (w 0x38d402985530e32 0x2dca226cb970bee 0x21d407445f7856a 0x23243b1811d0a2a)) (q (w 0x25b405782b51272 0x27b41ab80cf05de 0x2412057c955089a 0x8ac7e14b979816) (w 0x9c4e78429186f 0x2e5c4d28f451bca 0x2c0c20087b916ae 0x2de434389ed13b2))) (q (q (w 0x25b417986ad1c6a 0x33c05789b505de 0x25542fe856116aa 0xd540418e74804f) (w 0x6e45ff80b2815f 0x3d544ec4b0391ca 0x9c10b890505d6 0x1c8c2c142eb86ae)) (q (w 0x153c2888ecc972f 0x216c2c385890aaa 0x2ffc0da8b0297ff 0x26d435f8027120a) (w 0x58c70346bf889a 0x10a64d289cf0852 0x10a43f88d0f05fd 0x27641018d170d12)))) (q (q (q (w 0x2aec3c5883b1b72 0x28ec4d287b30f6e 0x9c2b089b505d6 0x241435f89ed06ca) (w 0x10a6178896d056a 0x1afe55681610b11 0x306458c815d1c39 0x1afc28385111d9a)) (q (w 0x1a7c24d885b1242 0x10a62b08b550852 0x1afe2148ce71185 0x30cc49089d51d99) (w 0x15845aa8e091e46 0x16742308b7c90b7 0x2a4c7a285071d9a 0xbac4d285fb0912))) (q (q (w 0x2d54791885b136a 0x10a417a85611272 0x269242dc027042e 0x16e471589d91b62) (w 0x11364f6844d136a 0x10a4461802710b6 0x15dc2be876290b7 0x404c2b984ae8aef)) (q (w 0x16fc0a683ab01da 0x1edc3dc883b0ebe 0x273c101858d05d2 0x31b470485ef13b2) (w 0x26d424d86bf0aee 0x216c49c835705d6 0x10a446180270106 0x10a44618027089a))))) (q (q (q (q (w 0x11361aa890485d7 0x164c63e863516f9 0x16742d38dba8aef 0x1edc41d8577139e) (w 0xd5c1018a7f05d2 0x12244f689d90d12 0x38ac7048d170bf6 0x158449c812f16aa)) (q (w 0xbac4d282f51186 0x9e01382170852 0x269401389211369 0x3e417f402785d6) (w 0x1e2c3d98abb0fe2 0xb9c175c7b71076 0x15de28a8de68853 0x15f624e85071b75))) (q (q (w 0x32a054c0a901a1 0xf4c14740d1852a 0x16765dd8cd4852b 0x31022d3c2a31a75) (w 0x165a35fc7170c82 0x216e5048ac513e6 0x334a4b6cfb31209 0x4f43ff49f389e6)) (q (w 0xbc44f44a3b827e 0x12742838a529607 0x270c01389e89633 0x4f42518c5296ab) (w 0x27e604189f88947 0x2eee0a88fb702ad 0x2ffe4ae8e2b12d5 0xa7c19386190435)))) (q (q (q (w 0x31065ff896e8437 0x18ca477c0b511dd 0x379221ec26b087a 0xf242294c478e36) (w 0x31362f48db488a7 0x2c92629c5311d61 0xaec0744b258292 0x4bc6724c85863a)) (q (w 0x28245f482e49933 0xe9425a4be9941a 0x2a6654c893e995f 0x25ba614cc2905c9) (w 0x17f4540cd4d1502 0xab61568fae998b 0x2df254cccc51531 0x2a648134cc588ba))) (q (q (w 0x16e41ea8d409533 0x14e45a94ccf881a 0x1aae3558d8099a3 0x334266ac5fd1a99) (w 0x78c6b14cd186ba 0x33544b74cdf8936 0x21fc3e681ae99ab 0x3396019870e99c7)) (q (w 0xe4625683911259 0x1a4c48880351639 0x25846298cd4925b 0x14c01f895f1532) (w 0xa7c1fe8e9e99ab 0x2c9449f43fd864e 0x474614493f99aa 0x6cc1fc81650756)))))))) (q (q (q (q (q (q (q (w 0x2a340d7888b091a 0x1f343dd8805119e 0xd5c43f887916e2 0x25bc358853102f2) (w 0x2a644b085fb17fe 0x24fc456803f12be 0x29940d7c05307b2 0x2ffe036893f115a)) (q (w 0x2a0601f8a8112bd 0x80c5c785d9107d 0x2ffc4ae803f12be 0x17bc2f1896312ca) (w 0x24fc4568a651502 0xca427f8a708bb3 0x2a06671817894e3 0x2a644b08e631882))) (q (q (w 0x22b4532803f12be 0x25740d78053127e 0x6be49f88ad14ca 0x2a644b088ef0fbd) (w 0x36ca477c03f12be 0x20f4258816516ae 0x17bc4b18b8f151a 0xe3c4458d4d0366)) (q (w 0x23bc1f283e308ea 0x25842dc89651312 0x176401f895f1532 0x233c49f88ad14ca) (w 0x59241ec1af07b2 0x2a344b2888500ce 0x25bc79e8fb31502 0x14c54c8961107a)))) (q (q (q (w 0x22b4532803f12be 0x2b72033c1af127e 0x3ef4428483d807e 0xe3c44580910112) (w 0x26241f283e308ea 0x20f44b785b911de 0x6bc1ec806702c6 0xfc4af8a9912c2)) (q (w 0x19e49f88ad0bb2 0x29bc40e86791681 0x2082048c533032a 0x21f44b788230a62) (w 0x25840298cf90d36 0x19c01f895f1532 0x20f61ab8374835f 0x25840338b4d1a2d))) (q (q (w 0x14c49f88ad1532 0x108c36b4851835e 0x20dc3c78a150442 0x17bc4b18b8f107e) (w 0x80c1f283e30d5a 0x23bc2dc89651312 0x21444ae8bd112de 0x13fc5328b4d035e)) (q (w 0x22b42ec80670652 0x258401f895f127e 0x2cb201fc0531532 0x29ba029c46b075a) (w 0x1e9a033c5290926 0x2bb467d41af8ac6 0x8c79d86191d3e 0x15b2011c6b10a62))))) (q (q (q (q (w 0x42c7ad43ad88d6 0xca43f1856e87cb 0x374c1da442389fe 0x107436745d9897e) (w 0x311220ec4fb0aca 0xfc4b5426b84d6 0x18e22f8062807f 0x34d22b2c415175d)) (q (w 0x10c6218885188aa 0x22164c78fef0029 0x222e2c785db1b39 0x2b3a456c96d1369) (w 0x4d407e48cf8e42 0x2dcc07480290262 0x23be1aa82b503ee 0x377c2988a3101d1))) (q (q (w 0x16562ac8594927f 0x135a4aec511195d 0xaf44d0495f827e 0x258e178803e92c3) (w 0x10a24b2c115148d 0x3c463b44298406 0xad41758e9092d7 0x80c6af88f485d7)) (q (w 0x26266ae8e2692df 0x14c452e867916a5 0x26865838f64931f 0x2a9a214c2b50851) (w 0x28c6361855715b2 0x1d42053c029014d 0x2a3a540c6a30aae 0x2a3e0898a8d8a22)))) (q (q (q (w 0x2f6254cc3c307e1 0x10e43194acf8a2a 0x2b7624d8a7e95b3 0x1622583c3bf1fb1) (w 0x18ca596c58709be 0x15346f24b418472 0x2ade55b803e969b 0x102a5e8cb031185)) (q (w 0x356426b4bff8066 0x3b8c7c14c2987a2 0x3ccc47b4c419f52 0x335679988a4988b) (w 0x3092671c1ef1a15 0x19ec6b34cf38e3e 0x33fe01389c299f3 0x138636384e10ecd))) (q (q (w 0xd02363cb75097d 0x1baa1a0c64d0796 0x33e4164451b8a36 0x76c55d85ca96eb) (w 0x172c2798b8c8b97 0x19e47288330971b 0x1d8452e8dd302a2 0x206c5048495104e)) (q (w 0x1ce40a646798ad2 0x119440887ee8e73 0x132a52ec0f10296 0x29cc3a04cf9859e) (w 0xb7401f47418a72 0x340e02788f694e7 0x2a12686c69309b5 0x14642c44d318646)))))) (q (q (q (q (q (w 0x58c17a4519965a 0x174a0b1c05f154a 0x23c10883f90cba 0x2d065a0866e965b) (w 0x241269ecb7f0426 0x11a43a24d59940a 0x357e6bb8dcc9abb 0x360632183cb0ba5)) (q (w 0xfe266accd51185 0x3f9402e8d8b8cba 0x1b626ccc58f1826 0xc547774db38caa) (w 0x18c418b8211101e 0x2ab40768a0b16e6 0x241c26f84eb06aa 0xe7c22b8bdb06d6))) (q (q (w 0x24f47058b9f07f2 0xfc15a869d0bd2 0xf1466c80a505de 0x28ac26f8bda862b) (w 0x174c5058461095e 0x23c04b8229101a 0x336424d83c5062a 0x3b5218ac69d0bd2)) (q (w 0x3aca1b5c399085e 0x27b419188c517f6 0xbcc18a89b71f16 0xbd218ac2ef007e) (w 0x127c80384af020a 0x2834215890689d7 0xb1c4db880f8f4a 0xad40ed8ff9038a)))) (q (q (q (w 0x127c4ab803f05ea 0x1f41518ad6838b 0x9a6134863280fb 0x2f6c05c85c90cdd) (w 0x22822e4c3f90782 0xb74246812f00fa 0x2fa25fdc579138a 0x1f0c64c8a451d96)) (q (w 0x239c3d4821b0dfa 0x26dc5ed812f0a1a 0xeac1e283c10532 0x9a45fd83f90b92) (w 0x28ac18b86df13da 0xb0408488c505b6 0x279400181c505e2 0x255c27584f3093e))) (q (q (w 0x2942ef89d1062a 0x7166dc869d0bd2 0x17265bf865f0ba5 0x209c410852f0845) (w 0x1d7c3b08a150f96 0x4bc0aa88e70eb2 0x3cb416e833909a2 0x3d5433789c50c8a)) (q (w 0xfbc1f582690b92 0x42442288c51456 0x4449e800305e2 0x27b40e2806d093e) (w 0xc544ab84eb0dbe 0x2942ef8db90bd2 0x147c78e8bda84d3 0xd0c1a282130a1a))))) (q (q (q (q (w 0x13ac00886df04d2 0x59a134cdb9062a 0xa8c74e41678582 0xbd47fc80991142) (w 0xc544ab85df13a2 0xfc0e2806d093e 0x716052826902ce 0x22e049808b1019)) (q (w 0x24e15a81db0ee1 0x9a62f483c91685 0x18c41cf848d07f5 0x7142f4893d04d2) (w 0x12d408c82f484d3 0x29c44e243399d0a 0x27b42bc834388d2 0x10bc4738bdb1e62))) (q (q (w 0xf0431883391aee 0x24f41fd83f70792 0xd164ab88a10546 0x11ec5ed83431811) (w 0x2e9a1f5c57913da 0x228415183eb0d96 0xf241fc839912ae 0x9a41a2839f0c62)) (q (w 0x24f40e28db9062a 0x1a7449944d18bd2 0x43408b82f489d7 0xd0c24e88e7095e) (w 0x13ac4f6847b17b6 0xe644ab88a10546 0xe7c31883c907f2 0x36e418a8269068a)))) (q (q (q (w 0x13442f4893d038a 0x30ec1c542699eaa 0x17a425683390d26 0x24cc1f543438d3a) (w 0x24f41f78343085e 0x2284151869d1b72 0x255c0e282690116 0xc5c03e4343862a)) (q (w 0xbd4097807d85b6 0x12c404a8697118a 0x26dc1e48163101a 0x29449e8c4d07e2) (w 0x228418a89570bd2 0xd0c0e282690116 0x294255807c812b 0x1a5418a82f512ae))) (q (q (w 0x228434e85e91876 0x34544db812f0116 0x203404688c500b6 0x9a40e28095073e) (w 0x1f2c3d48ba680fb 0x45c0a688e70ebe 0x4bc03e8f1701da 0x231417a8d15136e)) (q (w 0xe7c406808d00b6 0x22841518343012a 0x714134806d0116 0x1f66dc831512ae) (w 0x111426c83011541 0x62c1ba829b0ade 0xca43d484ff1042 0x3eec7d38e09174e))))))) (q (q (q (q (q (q (w 0x1d843b587cb104e 0x20c0ab87590ebe 0xb1408b8a9f11ce 0x1f44d389e50006) (w 0x2e9a045c0ed138a 0x24c33b8e0915fe 0x16ba04ac2b503b6 0x1b6470c81638caa)) (q (w 0x2544e8858f0bba 0x2c94462810d11ce 0x2714052808b007e 0x33e4119408b81da) (w 0x4740978299136e 0x55c0a8837b00da 0x1eb455d875f0f8a 0xfc05283230622))) (q (q (w 0x17ac17988c505de 0x2de45d380958d3a 0x12a404589570bd6 0x22e4e2838f01da) (w 0xe2c1088c3b0465 0x29ec32f8f2d074a 0x1a4c24f849d007e 0x12bc1778b790922)) (q (w 0x2ab44db80a5127a 0x17ac17988c50116 0x329c56b41c58d3a 0x4bc1918299055e) (w 0xc061278eea84d3 0xb1c6e9837b01e2 0x2aec3af87c30622 0xc3d987b9141a)))) (q (q (q (w 0x4bc19180e9069a 0x7144ab4315856a 0x283410c82e6838b 0xc8c3ab81c715ae) (w 0x20c09789ed02aa 0xfc15a88c51f16 0x105c7968a208687 0x1a7414f8aa10bc6)) (q (w 0x27421a2c9e50006 0x184c0fd83ab1826 0x282455d82e7097a 0xdec3e187c5141a) (w 0x370c1a9834d068a 0x1f44d3881101d2 0x27b43988323056a 0x12743498491007e))) (q (q (w 0x2ab44db81c5095e 0xd167af808b138a 0x3cb473b84170f79 0xb6c48c8dc3062e) (w 0x1a5c349849d174e 0x279400184af1c12 0x5543af87cb2002 0x4bc03e89a70106)) (q (w 0x26dc05282f1118a 0x7141a285e3155a 0x22e7aa89c50116 0x185433b8da31651) (w 0x20bc43886d70da6 0xc8c16487ab0e86 0xd4c64741c5856a 0x332403a8aa11726))))) (q (q (q (q (w 0x226c00e85291cfe 0xc4e88d6305ba 0x1d64d3808313ca 0xd162c78db30b5d) (w 0x15bc235846f00ea 0x28343c587e5104e 0x1d5c3ae8761142a 0x20c4fc81570eb2)) (q (w 0x71401f82f1118a 0x27145d3809512ae 0x2942f18f551c12 0x13cc1c7807d134e) (w 0x1d604584ab094e 0x2562f180a50689 0x1f2c7d28ecb0401 0x1d5c3af87bd141a))) (q (q (w 0x2cf457a8dc308de 0xb7410d812f2002 0xfc17888c50106 0x7164e889e50006) (w 0x20bc4388ffb067d 0xc8c30987ab0e86 0x7164e881c5056a 0x1ef463d8ecb01d1)) (q (w 0x186430b86b30fde 0xad40018edb0da6 0xd4c36d42018646 0x5d41bd8ef50382) (w 0x21bc3e687431046 0x35dc220820110e2 0x3dc15a832311ce 0xbcc17788c5007e)))) (q (q (q (w 0x358c00e81c512ae 0x27145d3809513a2 0x269c4f28f551c12 0x129c279838f00fa) (w 0x7603a808b0956 0x3b2c69981fd1105 0x332445f87bd1542 0x1f94413821b1b86)) (q (w 0x1d743b089ed142a 0x20c57a80050eb2 0x27444f28003042e 0x1d64d3812f1022) (w 0x243c10085631fd1 0x77c50a87cb104e 0x1d643af876103c2 0x8cc0368155038e))) (q (q (w 0xb9c1a9834d03f6 0xc5419182691d0e 0xfc7c582b513da 0x33dc26b880c8117) (w 0x25624d81050222 0x135c08e8f630ad1 0x149c27980ed0936 0x38246db8571138a)) (q (w 0x743878095118a 0x209c3a18a4a838b 0x2f6c28e856913da 0xfc70e88e7056a) (w 0x20342eb80db020e 0x137c2b889c5038a 0x24f434e8cdf0a4e 0x38240528f2b00fa)))))) (q (q (q (q (q (w 0x23146db84f30936 0x71600e870f012a 0x27b42b4832f17e5 0x15c45ed89c50a3a) (w 0x3874464852709be 0x30b2100c4f30936 0x4544738201023a 0x23140e28119007e)) (q (w 0x36dc38780ed012a 0x25634e8e09003a 0x85c2f582ef0115 0x3cac4e889e50006) (w 0x20440a480a5003a 0x271403e89a7025e 0x22e04a89b71eaa 0x1d44f682c504b9))) (q (q (w 0x22c4ab80050686 0x2714052801d1e56 0x269c04a89b71eaa 0x1e9203ac14900fa) (w 0xad40ed82c71f82 0xbc401f832312ae 0xbcc4db800513da 0x274404a8f55138a)) (q (w 0x1f400e80a51e56 0x358a00ec075118a 0x35dc65740759abe 0xc041bd407d801e) (w 0x1d7c3e182c71982 0x1ee45068abb142a 0xc8c07c80f10f66 0x359c49286d28117)))) (q (q (q (w 0x28246608ff30f36 0x1d5c127852f142a 0x71c56b8a030eb2 0x1e0c025805902aa) (w 0xd4c1a6808b05ce 0x4bc00183231d66 0x12e07c80f1056a 0x17ac759834b0d7d)) (q (w 0x2a747434059803a 0x5241628001089a 0x387c221841a8117 0x334c2998b771b42) (w 0x1ee45ab8823120a 0x164045836f1d0e 0x85c02589e10006 0xb1400080f70b6e))) (q (q (w 0x4482404b8292 0x1d5c05a8149058a 0xc42000c12f02a2 0x2aec00080598646) (w 0x4bc02581510eb2 0x28543e58cec8003 0x12e19387590ebe 0xfa045c34d1909)) (q (w 0x71e00081c585de 0xc8c4528a1b11dd 0xbbc179834b007e 0xfe2100c5eb0d7e) (w 0x4e4053424f9f26 0x201413d82c70592 0x21fc43c87bb0e86 0x14c41ab81791b1a))))) (q (q (q (q (w 0xc8c15a8201003a 0x2292100c2ef007e 0x22d42dc8095009e 0xbbc01f83230402) (w 0x2547af80ce812b 0xc8c4774095842e 0x349408e8a808403 0xd545b980ed1d06)) (q (w 0x256179809484bb 0x290c2e886351c65 0x2d8c520886503f6 0x3d5445b42698d62) (w 0x25617980950603 0x3b2c09c80290e65 0x359416382c91dea 0x1eec3a18b5105ce))) (q (q (w 0x9ea18ac2b50006 0x149c08e86f71666 0xd0e1ab84c50996 0x47407443458c6a) (w 0xf141a285d2874b 0x290c4fe43458d3a 0xb944b082e887d7 0xd5c00e43ef8006)) (q (w 0x11363268df68887 0x258a221c5b90885 0xad43a644a98646 0xa6c53b861c89a3) (w 0x1ef45898843046a 0x1bcc269842708a2 0x2d8c11ac6d1193e 0xad4268887110fe)))) (q (q (q (w 0xc2db82f1007e 0x25244de84430602 0x16e400e86b1012a 0x2362180c3010952) (w 0x95473644a998ae 0xc047af8cfe84ab 0x2d8c66082348603 0x1ac4268887110fe)) (q (w 0x8d619182b50006 0xc0226cc5b90039 0x135c1c343019eaa 0x36dc6e6815b020a) (w 0x34f22b8c49b155a 0x11ec1e08f1d1ea2 0x14c450c45798c86 0x747d988a48b93))) (q (q (w 0x13fc2d084ae8c27 0x168645a849b09e6 0x8b43c084e9070d 0x36dc5568f671852) (w 0x163c04a869d0936 0xb1417a461d8bba 0x1b6624e8ff68cbf 0x3e1c018846916f9)) (q (w 0x1c5c320864f114a 0x22d418086cb0ac2 0x164c45a86130bc6 0x193e8028dea8063) (w 0x22e42c78a890c25 0x8d2018c8b50062 0xbc4018461386ae 0x1bf611a88ec8db7))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c398c03f1e66 0x163c544801d06ae 0x1b2c18080950b6e 0x4dc7f089628e9b) (w 0x1d3447d877186aa 0x184c00e474d8062 0xfc36585b71512 0x251c4d5858f0db6)) (q (w 0x33423a6c0950e9a 0x76c0fb47838d62 0xbc401f82b503ef 0x251c3a6803106aa) (w 0x1afc00e4031812a 0x178c180834b06ae 0xc601888f68e9b 0x359a089c113007d))) (q (q (w 0xd547f048439696 0x290c0bc84d89143 0xfc19183750f86 0xc4180874d0db6) (w 0x5e636586128063 0x132c2e9811d13bd 0x1b6e6868ac68c27 0xaf409d80490445)) (q (w 0x34fc17182e90ea6 0x27c430b829b03fa 0x1bcc68f86cf1d3e 0x16dc3588a1313f6) (w 0x22ac45e874d0006 0x1f0c5218a0d012a 0x285466487c70f12 0x12dc17885a10f8a)))) (q (q (q (w 0x3a8a09dc3010062 0x38741188b7f1682 0x37ac3218d8108fe 0x220408b8a2b0db2) (w 0x4ec5b8818d1146 0x16e424d801d0d62 0x25434e82f11156 0x178c01883010d96)) (q (w 0x1bf209dc5930e9a 0xc8c2dc801d009e 0x2542db813b007e 0x4ee3a683010d96) (w 0x2542db82f10e61 0x7f63a683010d96 0x92c15f8b1f0c9d 0x3fb401f8d9d0c8a))) (q (q (w 0x22e411a858f1b5e 0x1a742db81fd1156 0xc04365809502de 0x4ec3a685e30062) (w 0x3b0c461403189b2 0x273a09dc0311172 0x190c6d781fd9ebe 0x15c211ac3010062)) (q (w 0x32d400289ab0a3a 0xc40b78095139e 0x23822b8c2350276 0x109424d86dd0872) (w 0xc042b0861d0f02 0x38642ee858f02de 0x16862b882350276 0x2400a82f10af5))))) (q (q (q (q (w 0x25434e85a1052a 0x17742c782350276 0x18bc76642358ae2 0x38646cc845d14fa) (w 0x25434e858f1b5e 0x7f42f480310602 0x4ec018823505e2 0x7f601881fc8277)) (q (w 0x740188f5f1159 0x10467142358b72 0x30a432a85af1b4a 0x36bc11a84a11c32) (w 0x4ec0fe858f0bba 0x5bc18080950d3a 0x3b41f28d628277 0x6cc13d87f1023a))) (q (q (w 0x21fc44f87bb0e86 0x241417e8c9d0546 0x18d43218ecd0942 0x747eb88e50b26) (w 0x76c15a874d0b72 0x255409d8b03007e 0x7f60188301012a 0x1ffc766810101d5)) (q (w 0x3ae51d84d71c3a 0xf2c19f87b10c25 0x42c3878075071e 0x1a54349858b01d6) (w 0x164c34e81fd1232 0x1d347eb88e50bc6 0x2c0c01f81db056a 0xc0404a89550276)))) (q (q (q (w 0x126c03a40eb8062 0x1d347eb88e50b26 0x255409d81db056a 0x3ac2028031012a) (w 0x1d347eb88e5021a 0x2c0c01f81db056a 0x254018813b12aa 0xc42dc801d115a)) (q (w 0x406388829281d7 0x3aa085c52111ad 0x50470e40eb9ebe 0xc47af88c283fb) (w 0x8d627580eb81d6 0x1b6457e85791d99 0x1d347eb88e5021a 0xad407585e90b26))) (q (q (w 0x230c581803f03b6 0x25411a89550276 0x366471e40318062 0x4bc1dc40958bd2) (w 0x11e41138fc481d7 0x35644da413b8902 0x30ec1fb422799fe 0x197475042358792)) (q (w 0x37c214ac5e90906 0x35e46f14301801e 0x18d4036801d044e 0x89e2f489190062) (w 0xcfe67f8e0f11b1 0xfec180851f044e 0x3d7c38b801d052a 0x8d47f283ab0782)))))) (q (q (q (q (q (w 0x127424d849f094e 0x17a46dc82ef0d26 0x3122113c4f30d3a 0xa564258813112a) (w 0xeac2588845154a 0xeac14a83888773 0xc40a48142852b 0x11e658084d88287)) (q (w 0x37ea240c8d90652 0xa5400c84e50286 0xf141e483b90732 0x29242f480310782) (w 0x120467f43b9844e 0x1206279850b0a1a 0x120400c89331845 0x128642283990d3a))) (q (q (w 0x190c0b381a51ae5 0x1364580831708f6 0x211467f82ef0bd2 0x6427984a10a42) (w 0x128642283990902 0x3274659825113e1 0x21fc2e38f3904de 0x174c3dd81fb0426)) (q (w 0x32942308613003a 0x23b400c83550882 0x336408e852709be 0x16dc16e89470db6) (w 0x1a742f482ef0062 0x21141ce83990022 0x13ae1ab898e894f 0x50a2b8cee512a9)))) (q (q (q (w 0x1345f24143896e 0x59c11c8d728af3 0x34942e981990426 0x15e400e87110c9a) (w 0x50c39b84ed0032 0x4241cc84a1094e 0xbbc0188011108a 0x89c27985e91b72)) (q (w 0x15e426c41438772 0x6662f484f30062 0x137c2e9824f1c15 0x1b6c66c823100b6) (w 0x25416e89470fea 0x29246dc82ef0062 0x89c0cc85e90d3a 0xfc7aa81430772))) (q (q (w 0x66623d8014812b 0x6ac47c424f885e 0x26a431a864d003a 0x5415186db0ba6) (w 0xe64449805b00ba 0x93c1f8845307f2 0x212c24089490bd2 0x29241dc8143012a)) (q (w 0x3d5401f82ef044e 0x741ab87f8812b 0x2d0c01888930e2e 0x3b41e489490bd2) (w 0x3c8452484af070e 0x248c8038db9093a 0x3c7400a414385de 0x175434984ad0732))))) (q (q (q (q (w 0x6ae2f481430d3a 0x1741fc8ab90331 0x50e0a185e90356 0x3f9442586931491) (w 0x50e80382ef0286 0x50a0ccc39f0671 0x664803884b0792 0x13426c414385de)) (q (w 0x4bc07681510eae 0x3e4c2e741ab8062 0x12bc25a8693093a 0xc40d582dc844f) (w 0x15bc3888d868357 0x1d840268827003a 0x93e0188dcb0eae 0x27bc43f87771b7d))) (q (q (w 0x32fc3e186f70ad6 0x740c18a2d0c6a 0x47429388ed0ba6 0x1b6c66c82310b72) (w 0x233412789470936 0xb6408b85df0356 0xbbc234822701da 0x6ae2f4869d1b72)) (q (w 0x251c113ceb909b1 0x89c16e424f8062 0x18d41778031049e 0x16c02e86db0ba6) (w 0xbbc0d580a107f2 0x3f9202ec1430bd2 0x664803805d071a 0xf2414a405d85de)))) (q (q (q (w 0x401c0cc805d078a 0xc42f48f55012a 0xb7202ec03f05de 0x174425b86550a92) (w 0xb3c2f18e090566 0x212c3fa838d0712 0x25617780310d3a 0x25244cc8d6d1351)) (q (w 0x7444a8d108287 0x11740a189190d56 0xf4c1c783a708b6 0x1244349849b096a) (w 0x25465581190d1e 0xbbc018869d0756 0x178c1474095a00e 0x1a7465586930333))) (q (q (w 0x6620d5c09505de 0x1a7404a81ab071a 0x2cc204ad00705de 0x720ccc3a90e02) (w 0x2de44d487171f6a 0x314c4d241ab8bc6 0x4bc026875715ea 0xbbc688800509b2)) (q (w 0x1c5c00e42278062 0x2de4113895518a6 0xbbc0188d11000a 0x6ae2f181ab044f) (w 0x8c46db81990ba5 0x1a740d5849b2026 0x178c5bc80950012 0x12bc16c81628333))))))) (q (q (q (q (q (q (w 0x98a0b1c58f16f2 0x3caa0d5c6430f02 0x6aa127c4b505b2 0x66471e8163093a) (w 0x93a0ccc0950bc6 0x89c0a141ab8f02 0xf3c24e81ab071e 0x6641d5809507a2)) (q (w 0x178c01882ef0922 0x26a40d38cac8287 0x178c11389491332 0x6ac0a184b501da) (w 0xbbc0188491093a 0x6641e883cf0756 0x3fd46564143812a 0x69e4a489991352))) (q (q (w 0xc40d385e3044d 0x6641e883ab05de 0x3b4256838f012a 0x17420d3c143095e) (w 0x69c2c785dd02c6 0x2540cc80690286 0x174a034cf550d3a 0x174034409587a2)) (q (w 0xca446b4069807e 0x58e5f487568287 0x1d5a0cccd111351 0xb4427041a7945a) (w 0x15246d184250496 0x163c2f186450caa 0x36bc19f41ab9116 0x7461184f30356)))) (q (q (q (w 0x15c458042278e2e 0xcfc2bc82dd12aa 0x382438b801d044e 0x3d5427985e31ebe) (w 0xfc177803100d2 0x2d4c2939012844f 0x255476b86b10796 0xd5c2bc819905ba)) (q (w 0x742f182ef0062 0x2b020ccce090e2e 0x2aac22a823915b2 0x12c2127c6430b9e) (w 0x1a4c16d8d630082 0x2c0418b824f0d2a 0x13cc0cc8cff1ce2 0x1a742f182ef1eaa))) (q (q (w 0x6667048717003a 0xb0424f819d0ecd 0x3a3c555884b0486 0x25241898e710c86) (w 0x163c2f180310d3a 0x36bc32181aa849f 0x382438b8199049e 0x63a0cccf5505de)) (q (w 0x63e3828a250d22 0x6620d5c12f09d5 0x148408b850d0a3e 0x17401f8069044e) (w 0x1a6093815480bb 0x23b20ccca0d07dd 0x84404a42279c5e 0x2562f58919071a))))) (q (q (q (q (w 0x51a08bc117007d 0x2fa470283ab0a4e 0x2bd45e2875703f6 0xc020a3c083025e) (w 0x2f0c46b424f802a 0x320c2b44263936a 0xace1908cfc851f 0x1e45f38ba907b5)) (q (w 0x1eec71342cf81f2 0x149c46442d190fe 0xcfc2bc826285bb 0x1b6425784f30603) (w 0x16e400e8f5f0062 0x4bc2988a008627 0x2d7c46c433984c6 0xce467f83b9937a))) (q (q (w 0xf1418980ed020e 0x3d7c018805d0756 0x16e400e84a50bd2 0x17541148d8a8627) (w 0x52417a83131212 0x36e402e82c50062 0x1b62189c5e90d3a 0xc4c00c43cf820e)) (q (w 0x246419f801c8627 0x2594279865d1ac2 0xe7c1fd849d095a 0xf2414a8097001e) (w 0xc4c6dc8f5f078a 0x17a402e82c505ea 0x18c219fc0310292 0x175410882291cde)))) (q (q (q (w 0xc4c17a833f1e8e 0x17416280310292 0x1a746f785e90d3a 0xfe411482f48423) (w 0x52423084570ba6 0x17a4018805d058a 0xc4e34e83c5098a 0x36c1c382310689)) (q (w 0x745568db71b9a 0xc4c7b08d4109be 0x1a741e284db098a 0x1a4c0e885e900ba) (w 0xf2459682f48627 0xc40a48db90bd2 0xc0219fc05d058a 0x3d7c01884f30a1a))) (q (q (w 0xee462982628603 0x12b46e68387079e 0x3d7c018805d0602 0x17a47b0833f09b2) (w 0x844189869303a2 0x26a469888f883a3 0x3c7423d8a8684c7 0xc40a482f50782)) (q (w 0x7442f4805d058a 0xbd47c0800083a3 0x74467f89b5025e 0xc40a482110626) (w 0x7467af805d058a 0xf1419c80011369 0x3b41b5851f0756 0xc402e8a2b095a)))))) (q (q (q (q (q (w 0x7441cc8f5f19fe 0x18d475c80008423 0x1a4c24d8919136a 0x17a402e80310422) (w 0x72000cf5f19fe 0x417a42118e02 0x17416280310292 0x36dc2178c4c8003)) (q (w 0x8a45cf43018732 0x1bec00e431386a2 0x3b408380df0672 0xa541d5849f1456) (w 0xc411480970baa 0x8d448c8db91ebe 0x17a40e883130732 0x17a41cc8b210d3a))) (q (q (w 0xce426c40df83a2 0x3b41b5851f0756 0xe641808a2b095a 0x1a4c0e88f5f0062) (w 0x2eb413d40df81be 0x8a602e84d90d62 0xd5c31a8d610039 0xad419180e90452)) (q (w 0x4bc00085e900ba 0xc4c01880df1352 0x13cc23c40df83a2 0x1a4c1918399095a) (w 0x17400081d101be 0x174162814905ea 0x2baa000cf550062 0x7c003876502e6)))) (q (q (q (w 0x62c09381210256 0x1dbc0ab815115c2 0xcbc27f87ad0ebe 0x3dc15a80031496) (w 0x287a06fc03100ba 0x292c55d87c5065e 0x17415a8f5f19fe 0x30b20b9cf550062)) (q (w 0x3d7c06f805d19ce 0x109206fc1730062 0x40bc3ff865503de 0x163c4b38daf1fda) (w 0xbd47048f5f1272 0x5242f1805d058a 0x41c04a41738062 0x25624d80011ac6))) (q (q (w 0x2c00481fd1abd 0x126c01881490d3a 0x389c1088b7883a3 0x255450685eb012a) (w 0x4740a88b3b0eae 0x41c3ff84d7120a 0x273c6b18cdf01da 0x269449c805d056a)) (q (w 0x126c0188f5f0002 0x3d7c472817303a2 0x2f6428f8018812b 0xd0c796417383de) (w 0x5cc1c484070822 0x15220b9c49b0c6a 0x10e46db41fd8caa 0x7bc3c08ef3084a))))) (q (q (q (q (w 0x8b40fe81730036 0x1a7424d896718da 0x40bc2ee858f00ba 0x52417a8daf03df) (w 0x37c018805d058a 0x20bc438884283fb 0xc8c16387ab0e86 0x55407884648423)) (q (w 0x3494667801c8453 0x13cc00481d11602 0x2dcc0768aad1ac6 0xc8c0fe849b0886) (w 0x15840008f5f056a 0x25602e80df012a 0x358c076892711f1 0x2364191849b03a2))) (q (q (w 0x33fc00082b51eaa 0x5ca0fec05d1ebe 0x126c0e881ef1852 0x17742c7805d0d3a) (w 0x17742c78f5d1ac2 0x5ce46c892303fa 0x2f6417a902f070d 0x9a427981d11b6e)) (q (w 0x23641918173003a 0xb140a4869d1246 0x3d7c67f8031056a 0x7f42ee858f00ba) (w 0x37c04a81fd10da 0x3ac45088f6812b 0x3d7c4da803100ba 0x2ba41884095812a)))) (q (q (q (w 0x3a320b9c6d101bf 0x11940aa41d18532 0x3dc197817283df 0xd2c0a3895483fb) (w 0x1c5c32086bf038e 0x33fc04a869d0dda 0x178c00089a50062 0x3e0400e41479ebe)) (q (w 0x3d7c02e8cff028e 0x51e0188095025e 0x1e544208b590701 0x71e07c812f0006) (w 0x1cc1c08b5904f1 0x3dca116c12f00f2 0x9fc0fd86350882 0xecc43e8b8b11d2))) (q (q (w 0xe045c98b57008a 0xc2db879b0f2a 0xd8c1af812f096e 0x1ac4432841d174a) (w 0x3c4026881b0a62 0x3bdc368423581f2 0x8b40a94269865a 0x14c409785b7046a)) (q (w 0x1cf43bf87950eae 0x13443287a504d2 0xd7c1b182b50d62 0x1a747234153974a) (w 0x9a40e381d8845b 0xd8c43287a502a6 0x2e9402688ff06be 0x1ac415a85311312)))))))) (q (q (q (q (q (q (w 0x4018805d04c6 0x51c00e8095096e 0x314c4cc404d845a 0x4018822d009a) (w 0x178c00e8147012a 0x338438540018b72 0x154c38c869b0e12 0xc62fe8e34803b)) (q (w 0x6ea026c2f31165 0x8dc1b689830136 0x12bc3738a930336 0x1ab434286890a26) (w 0x17f417980011c86 0x36f202ec72305de 0x25614482390c66 0x19cc56a822f12f9))) (q (q (w 0x25432841478912 0x29fc0478913028e 0x3004344836d08b6 0x402e86ad18da) (w 0x17639185fd0062 0x33fc28985c10d4d 0x9ec3dd887f193e 0x265c177812f007e)) (q (w 0x149c2b086ad18da 0xc44d387230bfa 0x17602e82f31166 0x14543448cc30691) (w 0x37b446a86ad132e 0xc8c15985fd0e46 0x269c1ab82ef007e 0x11f479440958062)))) (q (q (q (w 0x144c284857f02e2 0x158404a8cff0e3e 0x228a026c04d00ba 0x144c28a802716be) (w 0x1224177857f007e 0x17417988bd0e46 0xbcc4624095809a 0x3c8204ac031012a)) (q (w 0x18041fd8ecf0a0e 0x2f6a0a3c031009a 0x37942838513198a 0x180439184891306) (w 0x1740a38399073a 0x26da0a3c031009a 0x1ce408e812f1192 0x2b3c473832101ee))) (q (q (w 0x2034177803f056a 0x51c0368097011e 0xc4026809500ba 0x2561ab8fe08063) (w 0x2dca0a3c3231601 0xc8c0a9c2b506ae 0x2c020e3c4af01da 0xbbc279851508e2)) (q (w 0x13401887231bca 0x144c6f2403180ba 0x15840188cff0e3e 0x3c02018c04d00ba) (w 0x136241839b19d6 0x255a02ecc5116b9 0x1aa20ecc9491c6a 0x364c1788e990012))))) (q (q (q (q (w 0xe742fa80010962 0x6dc5b0422d9302 0x8d62908de6845f 0x98e4448bb71aa1) (w 0x1e52134c5571dad 0x2c6c442798d72 0x16ec3c084ac84ff 0x40bf90128513)) (q (w 0xbbe34f8b0682ff 0x3272178c7bb16a1 0x1e046db42d185a2 0xc060868afc85eb) (w 0x161c2c485550b75 0x3b5c2a785828627 0x3c8c189847d0b76 0x32dc53680508673))) (q (q (w 0xcfe29d87e280a3 0x9a208ac1151cd1 0x242c66e881f147a 0x17bc07242698d46) (w 0xab433986710196 0xd0e1ce8bf681cb 0x1fd21a2c5e514bd 0x126c5158e7d1416)) (q (w 0x12b402d8e7a8693 0x3b5c60e83990692 0x350424d8ca50d46 0xd467ee803e8693) (w 0x1b2c2b88323022d 0x3b40938d1286bf 0xc421b1c35f06aa 0x22ac3e28a971576)))) (q (q (q (w 0xd541af836306ea 0x298c01f436381da 0xdd43e28abb0622 0x3c321b5c8ab06aa) (w 0xe066198ed70a2e 0x2e021d9c5511cc9 0x29143d082a50c32 0x1d5c41483711e2a)) (q (w 0x23b41aa8be90f86 0x2edc0db88cd0ae2 0x12e45da820700fe 0xec44a0812f1c36) (w 0x44a6858d12aa 0x14f42a184028773 0x1dd410480b10e6a 0x1ee469382a10146))) (q (q (w 0x2cc07d80f30f66 0x2ac42158355026e 0x252c4768889119a 0x17bc4a281b9036a) (w 0x25043568d170672 0x1a6c000894d129e 0x28e53282b50646 0x1c1a058c485119d)) (q (w 0x23b2059c6491cb6 0x126c51582a186c6 0x250411343c992aa 0x1762113c9471042) (w 0x206c3b08a09092a 0x370c4a78227104e 0x44a68417025e 0x251c4aa8d69128e)))))) (w 0x6ba113cd970792 0x3fcc3f786d308ca 0x253c4a08811097e 0x6be60d83b1082e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,67),(2,1139536063473451095),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,77078208528443739909718206),(17,1416267478904515321151768943224255464084111426),(19,138555177050236),(23,128450877253388956818538501),(24,136904298537032),(31,1474612),(33,8449347462419258081413),(35,3468379716069084962823),(37,154489773064237),(38,1044961021390299305),(39,572010483016966175),(40,4611965270743423623193),(41,3579091736498683846664),(43,108202661339683947062591529),(44,169333179719700),(46,4685968447312864124966),(49,126457260597391),(51,436899747497435206),(52,153933708468232),(53,64987179143083960426365063),(58,8412661166796424061076),(61,1335449),(62,981897979001733253),(66,178283314408939000453610389508),(69,8389091350),(72,37782510945686460534587423),(73,3726683693039764185108),(74,69827377405974),(80,1121522215256924358),(81,5192928283218797235003388733349928),(82,17047003262),(83,846779399837861169223054827526),(84,7416370328338242347144),(86,4219246330294658315468693994274948),(87,3468379739159903068185),(88,139103322226893),(89,77380661420849021664755887),(90,227055661408287),(92,9076816019291618295955),(96,16040190086),(102,12986944728738600427537),(103,1135044003616849944),(104,72240992360238507778736264),(108,262472003489930288054682533909),(110,5071152112789361013403091452731526),(111,209460992057364),(113,125908511482057),(114,348491019459817525076127573807638479224968),(115,135254830145734),(116,34088887402518),(117,14361501719),(126,1033125766064871882756),(127,9445872514449094074537),(128,77078356174465468966076578),(129,968373436022988947),(133,1139532216121606172),(137,10268876852),(138,756691059061342248),(139,10537312308),(157,68010121084113462272213138),(161,963856090553565245),(162,3449191),(163,69827377725493),(167,1261090910469521416),(169,69823015329812),(175,38386973864503723826855958),(177,1265559328745046038),(179,103366241058963),(180,9335160511064878801074),(181,14905469169393964777511),(183,1335320),(184,140754468610253),(185,4612235516959581970452),(186,175930249560117),(187,10940022939),(188,572025878998327337),(190,197370860421158),(191,77380439947316950916989088),(193,139649251532840),(194,1157563659410702489),(196,1441203012210237461),(198,175926021529617),(199,42540468488704678120736745594021126292),(201,9150634525732254580777),(202,1585320401323089951),(203,1148544913002610895),(204,124825501864201457617780740),(206,1144052860663341242),(207,572010484828864537),(208,118210990350469),(209,66498963579883003948712076),(210,1071984268623061157),(211,154489907298326),(213,572010485164728345),(215,284381000442653493186822029987496144079473540637859862),(222,1117002668414541833),(224,1585320401322975249),(225,14093426709),(226,16711491636),(227,990907375266275381),(228,1153045214564393105),(230,574474001627545014367587459225),(232,10921269684298993442824),(236,9187523476188339896360),(241,9187478466033005797508),(242,51177306242105847302383458256748167174),(243,732948758531360015135107252228),(244,572004986129915935),(247,119996218102232281298157586),(249,810742502202318980),(250,1026915284316102788),(251,4612140916078169964585),(252,1026919682631049348),(254,4612235516959112011801),(255,572013784035155993),(256,562979092560052248),(258,77380587629361430081011912),(261,1400689311288639550),(264,4612172462716038299684),(265,95668787273862),(266,126455515512999),(269,563005484932898857),(271,139103724937380),(274,2693503890926592098321),(275,76171514037600634460864552),(276,983009018693486863787871092757),(278,616563358463404093862654976148),(279,1121520017038614673),(280,1108003719927357575),(282,139101711081605),(283,810733705035423879),(287,15237474527328594370601),(290,391846156487090201),(292,9445872507300859060397),(293,102266259734690),(295,981900731069595794),(298,3969679664935280474793129573946818689151483950),(300,8032705751221024314995693410861085),(302,42374254087526438780745439715495657503),(303,9445777915214869012642),(304,1153052362061512877),(305,415991378108391049474926125078),(308,9408979009258304897064),(309,130302598029444),(314,10551758312384208519190),(316,14610393331157719957548),(317,170432825565206),(319,10201784453),(324,69219305189670870863642664),(327,4685968444013859799102),(328,17114800357),(329,77380661434359819607441570),(330,4706091024053079385222146354610201),(334,175926021578769),(336,92368976977960),(342,102266460979345),(345,34088417468441),(348,2576128490155799620174094440710188),(353,102266662445202),(359,3726571094802541256709),(360,4685968444011107835929),(362,9445872513349582553256),(366,136903627292767),(367,15237506057473788264511),(368,15790975927630359339028),(373,3800484176834949619737),(374,125908511432852),(375,1121520016703480009),(376,238048428597286),(378,1031445275578392782),(382,572017632325533727),(383,108209781791927237704228868),(384,112713432015001),(385,131406069620886),(386,228701438812189),(387,7895909108658213396501),(389,423355409080950803),(390,609136020754357694537387278470),(392,169328817643540),(393,77380661308238135695769640),(394,130870131137938629734080550),(405,51177427936563469212387985891740778502),(408,19949194611137382822494212),(411,1139514621251829917),(412,9445881507350603628584),(415,7708107968795214563182758626607164),(416,1153061707843297487),(417,70126147137336682128670873),(418,1148544913673625776),(420,9408807862025963503656),(423,175930249535519),(424,123709487816756),(428,175925014814737),(431,756686659403620392),(432,20892801507336),(433,756686659403448351),(435,14093884489946221633567),(437,6198376246736364699668),(438,1035950524204638342),(441,14020966716627682312237),(443,4686035996356855169072),(446,80273342496835),(447,120960708944025),(448,633901772974222062140492349480),(450,125908847091913),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(456,616564265711256713582966374568),(457,1459208065542299657),(458,14647012049144898576388),(459,99143871148959455724503044),(464,8560320698774204096645),(466,83017289138226),(468,1026932878649892996),(470,1585320401457242185),(473,1121520017039089871),(474,262474421489161483201370275844),(476,343046002641632934016364742353266336399385),(477,507587455961990950708201242668),(478,76775202269755489650253956),(484,1135025317356044328),(490,1035941177416278150),(491,1035945575865442438),(494,17047683159),(495,446468079699696563647250176208109058965570),(496,1333105624627838993),(498,5903665252851260727429),(499,140202833797270),(501,1860056473481756703),(506,8449545648294411444359),(510,563017030408970281),(512,1396185709312122905),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,9408974512256620175567),(520,986377388634980484),(521,15436906723),(522,119860593524899),(524,31133566403653505653219348),(525,307041169708493862060008423452),(527,140204713124072),(529,7708187255893969360900892949757981),(530,8707908163813708087502),(532,3800484171886341857302),(533,170430141210655),(536,8744738593318865789014),(537,1153060606586691772),(541,2150173131189928875084353894891550),(542,138554371768461),(548,1044949476249747589),(549,13209454080476299665487),(550,9445881510652964102334),(551,140204243116195),(556,1153061706769506511),(562,14647043593583743614985),(581,8560302670631463428232),(587,10920936384940078211079),(588,1801489334743490578),(593,1148541614467260563),(596,9335061425821332537372),(601,4686036011753104908319),(604,463918595072901145),(605,15200572009439448866836),(608,9408884439714115485872),(611,122060220711062),(614,1013428127551529110),(616,1950092727538851881),(622,126035128804232467466305562),(627,1139537164662710374),(628,74357276821027540949966995),(631,139102650998985),(641,262472305979671133941301526556),(644,1153060607929073883),(647,1139540462795194525),(652,633893309866241387797308178456),(653,9445872506202488275101),(657,1153060606586363965),(669,1711436584253612092),(672,2576128491667288936085706875715628),(674,986396082614501511),(676,129757943210147),(677,2555846082063747991168796903096350),(685,10201260055),(687,139103322169492),(690,8043748803320638677191),(691,1564845),(696,1134999475543580712),(699,123708548292741),(702,125909182669001),(712,999917328669024391),(714,1148554259388358860),(715,59485508650031222213458178638443257922),(718,51509735027125421816706388805197905924),(721,120960708747417),(722,76775275948592059533041689),(723,279245719435616264),(724,1049454175321366676),(733,1013431426019033128),(734,1612356293946564646),(736,139103590686889),(738,1076488417469587590),(739,34088081997846),(740,38388006945224995929514064),(741,15385575404921151725609),(742,1144038015242321948),(747,125357748822163),(758,1711466822836895851),(763,34088887427092),(764,1062975419631083684),(769,572010484828905497),(772,2031679),(774,170428463538214),(775,14093884496543895789647),(776,32947139744644019507281964),(783,99515802632220),(790,9335097462319832735945),(793,1135037413527748780),(798,84122638991388),(799,1648386740299874350),(808,1144045712428351662),(809,4686035998008270037021),(813,1396172512085401622),(815,11275534389),(819,619044376919515665840421159092),(828,20771155060631400615686471342157381638),(830,3800421130838011666457),(833,631423777459952433327421112520),(852,70126147051756743531069572),(853,5172633494215527766799702256312454),(861,1148557008704381135),(867,3579091739247999762454),(868,1144052860663316666),(876,14698127508),(887,572008833883791398),(888,1010191112170163810792387452994),(895,8264573738418889465881),(901,1153061708313116862),(902,126450683011095),(903,14430011540),(906,140204712927451),(915,1751936540138848260),(916,1396185706023608345),(917,14499438108649850052614),(918,139104865722574),(919,3449113),(921,1823994134176776196),(922,1842008532686258180),(925,4685936918815998263337),(927,1148541614467727495),(928,572010484359102495),(929,3547445),(930,3579091736498750930966),(932,3800421132487279058966),(933,3579082729298287910937),(935,13208332681420103868489),(936,1108007568822427798),(938,51509329287318229499362734643490111492),(941,391839557940879368),(943,3514649),(944,3547417),(945,1121518367771648162),(948,13134644785966536564809),(949,3416349),(951,3514653),(952,1121480428244099103),(953,262463237744553761983627837444),(954,3514655),(957,1585320400450560031),(958,1148557009912447198),(960,125908712800453),(961,572025878663102495),(965,3481897),(967,3547433),(968,103915929854108),(969,14499618272979467206722),(970,1783483730447679532),(971,307041169708493860410606764060),(972,1819512527466643500),(973,1842030525603495980),(974,32038674262801896899411984),(977,11252991316006586122306),(979,2951807853050911178760),(980,175930249445405),(983,9408852909568585605265),(986,170427859386399),(989,3547447),(990,14942340130748496445506),(991,1585336894333083677),(992,80273342496875),(998,3547457),(999,1144052852139499615),(1000,15089733919008555704326),(1001,1607818055877165076),(1003,36875853429412795251048468),(1004,170427658002457),(1005,9445872513895646904477),(1006,463904849701183510),(1010,3481929),(1011,1616836251590639624),(1012,4686022494356817559590),(1013,1878068121400131634),(1014,1896082519909613618),(1015,14610298737421724516418),(1016,11363649242107862130708),(1017,3318109),(1018,756685010740740136),(1019,1026900988382969956),(1022,900800198816596040),(1023,1134987379439861884),(1024,125908846616709),(1026,3449175),(1027,1108003719121936531),(1028,31133049957880832490545174),(1030,1143994578694602878),(1031,1391751931290640437),(1032,436896997912944662),(1033,963850593599782998),(1035,140204712845475),(1036,1035908187637710950),(1039,9408979023552426246306),(1040,1585335794821480477),(1041,3514721),(1042,684627416702812184),(1045,3416421),(1046,3449189),(1047,3481957),(1048,2924897),(1050,255046176679795866753950859272),(1052,139103322128532),(1053,3481959),(1054,21475876924),(1058,13154820243),(1060,29319919473868719998050324),(1061,1008886589873487968),(1064,8043744301370278731862),(1065,1860053722890649650),(1066,140754468692168),(1067,572013780746444808),(1068,4422080338314117699579800034803847),(1069,562167407583662236450322718366854871064642),(1070,1148557008301211796),(1071,9335065921724982919302),(1072,2213848007114865426452),(1073,140203236532443),(1075,15385147558008749203476),(1076,15385039458423552778281),(1081,3137893),(1082,138548934582325),(1089,2693503884329522348057),(1090,9076811512392852275335),(1091,139103322169365),(1093,127008962420909),(1094,1333088032240312328),(1100,423386195809214484),(1101,1333121018059104264),(1104,68723033759766),(1107,1153060607928795284),(1108,140204712960188),(1111,139103590490260),(1112,51177427936563469212387987540404125700),(1124,136904097587350),(1125,139103590449315),(1128,75264081897717705106325636),(1129,1153058410315161801),(1136,76170591758966841065111705),(1143,4611956263544168874008),(1145,31133566489232894494941225),(1152,12130544221903226470881691335905116169),(1158,140202833838287),(1160,70126147096801536703266948),(1161,125909182521480),(1162,172881887584468717800025651669693069017118),(1163,136354073264332),(1166,1148554808607236246),(1168,136904298913993),(1170,15053034108739421585474),(1172,9187514494832574906515),(1174,574473397017020715468198314121),(1175,15369576611),(1176,170430141186079),(1177,139104933036233),(1179,93394131737687874263891990),(1181,9150490364358582894632),(1183,4685909891718998097942),(1185,479138343962291101425352960164701283926060),(1192,210015244632123),(1196,136354543149262),(1197,139103053660256),(1198,123708816654469),(1199,1040449725516685447),(1200,32038969419713175794016260),(1201,16711360564),(1204,122406174390860263425384454),(1205,144296838723706290205792430200727596605444),(1206,138546988941399),(1207,495214403721074816956099797017),(1209,9445804950009323200717),(1211,1148541615004549255),(1213,1139547610292166804),(1214,1044958822098567304),(1215,756688860038086696),(1216,125907571515539),(1217,1013420430365892744),(1218,140204712960220),(1219,572013783833526319),(1222,136349240836228),(1224,486445391383273513),(1226,391842307055493139),(1232,38388006895661207014055961),(1240,2150190453584401461496005454520324),(1247,136903627776207),(1253,15089828501747556081668),(1258,9187514500331408646344),(1265,4686035996358532907030),(1267,562974695184695304),(1271,21475328031),(1272,4095636594410358423596),(1273,121502545141791),(1274,391846156487041044),(1275,2892057),(1277,1720444885033271358),(1279,1720444882952806462),(1280,3468379737509561810964),(1281,3468379737509561810952),(1282,3579060201952221798408),(1283,1148536116574019782),(1284,3383639),(1286,3383607),(1287,154485544763414),(1288,279252315633008660),(1290,3416445),(1291,1715924790651093072),(1293,4612122915424159653917),(1294,463910897149222919),(1297,1153045214564942031),(1298,1153061708313116883),(1299,13134545706772720951337),(1300,137455463973027),(1301,14094540948),(1302,227057674731542),(1303,1544804497485185046),(1304,5172559208745083154613084496306308),(1305,140204444664040),(1306,16846127252),(1307,1153060608667254932),(1308,170428463489046),(1310,17114833101),(1311,1148539965200285846),(1313,3383679),(1314,14942159953224739758086),(1315,115462211010693),(1316,115462211281029),(1318,31133049917337438513209366),(1319,1148557009912430812),(1320,1153060609405583580),(1321,120960373399705),(1322,1148557009912316094),(1323,572024229797994543),(1324,626473226154857061909792333956),(1325,1148557009912299708),(1326,144295842289559089481199881114190740627465),(1328,210562987049040),(1330,10268082216),(1331,1067478469435760772),(1332,3449141),(1333,2941271),(1334,2548021),(1335,3579091739247999860806),(1337,8412152194057900466201),(1338,140754468380829),(1340,1932097572764876880),(1343,123709152665801),(1344,140202431144086),(1345,210015244730462),(1346,572025877991751711),(1349,2629943),(1350,123708817088660),(1351,1013422629590573209),(1352,227053312294950),(1353,1153045214430568608),(1354,136905774579798),(1356,8560226112736668975239),(1357,9335183030162929844424),(1360,262470492037476332793191841836),(1361,13422362687),(1363,7933005284632488460420),(1364,76775349870719781553152165),(1366,14765711508),(1367,139102315061401),(1368,391846156487090196),(1369,67400824447229518330118164),(1370,139102315061396),(1371,77380587633839737316589620),(1373,3416373),(1374,9371909852130196578344),(1375,112713432014995),(1377,1153060607592603709),(1378,3383655),(1380,1720444883154198590),(1381,31133566426180850310094889),(1382,4685968444013859700798),(1383,15100780691),(1384,123155570753576),(1385,1153045214363123867),(1386,77380550686333686760734917),(1387,270242367599198216),(1388,1135037413527888044),(1389,1153060609405452476),(1390,123709488210121),(1391,38387896273771052065603625),(1392,85838345315539249942134796),(1393,762648444787428043440544718889),(1394,20871364668),(1395,175930249420817),(1397,37783433305389451108917273),(1398,3121509),(1399,37783433282875301464260644),(1400,37783433282875301464145940),(1401,14020097521897922011165),(1402,1261048030589820950),(1403,631425288912419899384035377314),(1404,3579091732649990455304),(1405,1153058410314932393),(1406,112713432014996),(1408,69827377725500),(1409,138550613057660),(1410,11807073769181906911292),(1412,135254830145686),(1413,170432825540646),(1414,27649359932),(1415,32988905914399),(1416,69823015305254),(1418,572025878327312444),(1419,1337602078234935316),(1420,123709756448921),(1421,139103322128580),(1422,1044961022799585444),(1423,9076816018191838306482),(1425,139104932896993),(1427,571986293089943581),(1429,3579082725450735730696),(1431,8781663611061588770958),(1432,139653010940109),(1433,3137847),(1434,4686022485557972975654),(1435,14093997089284835516440),(1436,1540278906014343187),(1437,30528070408622419048865812),(1438,3579082725450735714312),(1439,1139514621721690274),(1440,623993719446414914264226988207),(1442,4612235510914550038588),(1443,4612235510914415722556),(1444,169328817643556),(1446,9445746396616426447049),(1447,21475876912),(1448,170428463489062),(1449,4686022487209388245054),(1450,16912449632),(1451,3514711),(1452,2810167),(1453,10920927384338698674214),(1454,170432825565222),(1455,572025879266762781),(1457,1711437685778513980),(1458,4686035998005317124127),(1459,1387199398496583700),(1460,4612172460519632535612),(1461,14765711381),(1462,23689936956),(1463,436900847075967036),(1464,563017030140674077),(1465,279256165802983444),(1466,114859316620748507757060116),(1467,423386198426689567),(1469,16643203095),(1470,77380550686333686760734924),(1471,11879637126),(1472,13134568224772871036973),(1473,563017030878871612),(1474,69827377405990),(1475,1819524075560099884),(1476,1108009218089869462),(1478,15385147562956551528489),(1479,13208332683068834390057),(1480,8265109703064537825376),(1481,1787965337157812228),(1482,1013431426019295304),(1483,1121520017173348512),(1484,9076798001593969737874),(1485,139104060448956),(1486,238048428572710),(1488,69827176546364),(1489,1445724207111176252),(1490,4686035998007800348697),(1491,141303955308668),(1493,3800484180132679155720),(1495,8043748802220925706402),(1496,227057674731558),(1497,10920936402532599889945),(1499,756683907134595081),(1500,3579082721599223398417),(1501,123622995624126564679229460),(1502,9076843046387410395302),(1503,11437445230549153341465),(1504,4685896367176086364180),(1505,69827377766429),(1506,279244069295800328),(1507,2213847999418284015624),(1508,163279154610184),(1509,1108007568553951367),(1510,9076870067985173766183),(1511,153934379556871),(1512,138550612819992),(1513,170426852696089),(1514,140754200477865),(1515,13134536697924534214661),(1516,14765236371),(1518,153940822007830),(1519,14093623317),(1520,238710573406298120),(1521,279256165802983460),(1523,1261037034399662085),(1524,1860034479557951510),(1525,1044961022799282309),(1526,10920927384338228887560),(1527,68723637919782),(1528,9335174028461703037104),(1530,27917795388),(1532,16979828883),(1534,1261055727171215367),(1535,7637681711578803675270),(1537,571978045477560328),(1538,68723033817119),(1539,175925887311889),(1541,103367843513964111937658905),(1542,15237506057473788264470),(1543,1261089810957910024),(1544,2150128559605231334346751075393563),(1546,136904567431383),(1547,1607853794636169276),(1548,1040455223410835663),(1549,12618036865012607426579),(1550,135254360244374),(1551,900799093062967305),(1552,314470321470415540720478142508),(1553,1135030266232430748),(1554,1153060607929049303),(1555,77380661308245835431665824),(1557,1153045213423935648),(1558,29139004497942),(1559,8412679160296561352741),(1560,1153061707440578720),(1561,1153045214095073440),(1562,115458989695109),(1563,1031448572972048521),(1564,1153060609606852796),(1566,115461875736729),(1567,1873567272162672702),(1568,14906410433264178602025),(1569,118210654806169),(1570,7895778489426351145013),(1571,1148541614937571529),(1573,1013430327111630998),(1575,572017632124321840),(1577,572025878663061529),(1578,14362534021),(1579,139102650605721),(1580,13208332683068834390054),(1581,1040455222470705287),(1582,9076811512392852299977),(1583,1720444885033402430),(1584,77380661402821425928437922),(1585,1135033560404377661),(1586,1135017067729715261),(1587,93701196901652660139024406),(1588,14093884498192089202719),(1589,9445872502353862181033),(1590,140754200363223),(1591,170430141087775),(1592,77380587633821038034722840),(1593,76472860093831350999777426),(1594,1445681871416770596),(1595,2150190453584585897409895756611588),(1596,9445881522749001294014),(1597,1787965337627713540),(1598,1612349146651205673),(1599,1585320401323122719),(1600,1612345298024710185),(1603,563009331210453014),(1604,136349911851069),(1605,108313439338637),(1606,767549120781034768296862334980),(1607,170428463259667),(1608,1148557008100319422),(1609,9445795929614452318384),(1610,120960373399709),(1611,139102315258013),(1613,1612345298226036777),(1615,210015244755038),(1616,140204444549335),(1617,9445881522749269713084),(1618,1148536116574019785),(1620,1139548711078707401),(1624,563003281815871513),(1625,210015244501051),(1628,136347965464671),(1629,1148557009711014095),(1630,14130629332913430413334),(1631,1589840493758890006),(1635,120960708944029),(1637,1153060607593193645),(1638,544758600627463339923745218568),(1640,572024229395660831),(1641,53332488675359),(1642,9297843630118472687640),(1643,1148554258851373191),(1644,127008492937417),(1645,1148541614467260561),(1646,140204712845519),(1647,75264044986225605880332420),(1650,118210654445701),(1652,170427591024662),(1655,14020088501504192159789),(1656,1612345298225864751),(1657,1139547610023682263),(1658,25703202876),(1661,1603340847884836932),(1663,138555176222816),(1664,1603336998922854436),(1665,7895778474032449945653),(1666,8781690632659889864870),(1667,175930384293947),(1668,1585385272844730389),(1669,108312969494662),(1671,1333088032240345093),(1673,279256163923705876),(1674,127008023060630),(1675,140754200477897),(1676,235846922059796),(1677,14094897809208564785231),(1678,990910128676315293),(1680,1787976885251268612),(1681,136354073288905),(1682,9298167939327006572692),(1684,9335079445721226248392),(1685,140204712886460),(1686,1261048030455603207),(1687,269902968788186869195566759980),(1689,1819512527466668073),(1690,981902380337037398),(1691,572024229194088508),(1692,29058646076),(1693,279249567927812104),(1695,119688342092277903713206338),(1696,140202431144134),(1697,423386198627786759),(1698,72241878047169870420320452),(1699,9408884439714182652111),(1700,16644243497),(1701,16643334169),(1702,17114800360),(1703,2951807851951399550984),(1705,1153060607593316540),(1706,12101519016052702519301),(1707,9408947490108965724358),(1709,1612345298226110505),(1710,7711175923657333063702),(1713,1026936177184374916),(1714,170430141087763),(1717,8412697197792869286036),(1719,2941239),(1720,122408425186410819356295234),(1722,1585320401457192977),(1723,121509860581509),(1724,139652338819167),(1725,1139548160517742812),(1726,139103322013844),(1727,1153060609606852828),(1728,1044962121573064870),(1729,6198754580444501057576),(1730,2535563670948496279326199804018734),(1735,85837127740363342447091732),(1736,4612122919274464043068),(1737,7785431311701242953865),(1738,74357424376962982666748038),(1741,139104932782249),(1743,435579043897361968613270922093486078681105),(1747,1139532215585407016),(1748,815243901531111464),(1749,562997785734127641),(1750,12618036868861838041110),(1752,463918595274252313),(1755,14765711556),(1757,125908847050953),(1758,9445795942809799827632),(1761,563003285842878486),(1763,1153045214564786336),(1765,153937466564628),(1766,14765670533),(1767,1914069978505052168),(1769,153933305790469),(1770,1148545463832068262),(1771,309517049676330112222436499502),(1772,9335174033409303806120),(1773,122060220211335),(1774,21475229727),(1776,1261048029516054545),(1778,1153045214564942025),(1779,120959769223301),(1780,1724948482110046239),(1783,1108012517094449353),(1785,1153061709118496990),(1786,1044948926493917320),(1788,1153061707440578750),(1790,1139541011276013700),(1792,1153060607593439420),(1795,125908175888532),(1798,1139548160517439645),(1799,69827377725469),(1801,15385147558008279416877),(1802,6641530511650326749316),(1803,140204444524769),(1805,56630687506439),(1806,1108003719927685270),(1808,140754200477925),(1810,4685909895569301823513),(1812,139102650605716),(1813,17114800329),(1814,124809335308436),(1815,29319661156389747737985049),(1816,125909182554260),(1817,210015244730478),(1818,140204444549345),(1819,1261055726500126728),(1820,193520556818509),(1823,423365854844108825),(1824,1035941177416278183),(1825,139104932921559),(1826,31133566520765789206003734),(1827,136905708339425),(1828,136904768757975),(1829,3468267136524163956758),(1830,47832782749727),(1831,1139538264443338916),(1832,563017030140936221),(1833,125908846977172),(1834,1031445274437263513),(1835,9445881507354093740240),(1838,1585336894333091871),(1839,175930383761439),(1840,9408852908469007302810),(1842,1121520017173348559),(1843,14428971029),(1845,1139534415212748953),(1852,15238406781248626540566),(1855,119687567288493311217205314),(1856,20871348255),(1857,32988704530454),(1858,120959769190533),(1859,1396163717401845785),(1860,193528878342224),(1861,140203236565158),(1862,10920927384338698674184),(1864,1396172513494868009),(1865,140203236565127),(1866,519972560685230346670207241320874834755615),(1867,9187514498681872695496),(1868,70126184003803232857030790),(1870,3726512548007251353608),(1874,139103322169540),(1875,11363757328498919055401),(1876,139103322169477),(1877,9187591007089449050137),(1878,1842030525804879918),(1879,1010196854899879905402200621122),(1880,572025878461734937),(1881,391847256468660249),(1883,1035942826683719814),(1884,572017632325853209),(1886,1148544912062988454),(1888,140203236565190),(1890,1612349146650951721),(1891,1035951066040311847),(1893,222108462866476),(1896,1035947774888738918),(1899,981897982156013608),(1900,9445881522747390468275),(1901,1711436585126035509),(1902,15385147558008749203492),(1903,1441185969645920293),(1904,71946493676245762537683182017566621702),(1905,1819512527668027438),(1907,1603338098971279396),(1910,3726481016211514793992),(1912,4523492387239070366870912740982920),(1914,1387164214124494893),(1917,122060220711091),(1919,3579082729299630088217),(1920,125907840344228),(1921,1148554259522642124),(1922,14094852773212156780569),(1923,4685936921013209440297),(1924,1112516666678870180),(1925,1139547611433074913),(1927,1139547060267884750),(1928,1117024113858846924),(1929,16643710999),(1932,1116962533086240797),(1933,136904834859108),(1934,127007486189734),(1935,1391626030229389320),(1936,14765744324),(1937,140752589529248),(1938,572010482547023901),(1939,8781695141206782714022),(1943,9445872497402972487837),(1944,16980336836),(1945,572025878662783007),(1946,9445795942808659026095),(1948,69825297088550),(1949,7748194942240954539450896461873196),(1950,4685936918815998287913),(1952,9445872497403442348194),(1956,9445777915215942647983),(1958,633901773896041289189545123881),(1959,11400551763843016368132),(1960,8560226109437932413063),(1963,140204712886333),(1964,1035911479930707992),(1968,124809201172684),(1970,11363757328497979400217),(1971,1044961022799741061),(1972,139103053307932),(1973,756652568838610967),(1975,21476171824),(1976,4685896366076104794132),(1978,139103053660188),(1980,262463237855234218180017823750),(1981,1026935627428962436),(1982,1441321209106374676),(1983,1116979029250982020),(1984,572010484828905494),(1986,125908243038405),(1988,86321931657268),(1990,628949711544995949054438998202),(1991,1540300897656692758),(1992,17614238568165740544017971682778382365),(1994,16980385952),(1995,391847255998717981),(1996,122406174444905658178486278),(1997,262470492037476332793191866409),(1998,1387164214594281513),(1999,792313664112018044867548717062),(2000,11474338740137854574621),(2001,28412966764657727445843988),(2002,1819630178432000029),(2003,1585320400316342301),(2004,175930383654953),(2005,9224480046622016987283),(2006,10939768893),(2008,628949711471123401617901682851),(2009,8523538463),(2010,123153825923159),(2012,1261037035473543173),(2013,175924880678941),(2015,1365185175439622160390),(2019,115462211051653),(2020,8485894127208901099545),(2021,77077323003655157993062534),(2022,1044949476249731207),(2023,1143998427991883804),(2024,119860794826885),(2025,12618036868861837647879),(2027,279252317310844957),(2029,1153045214363574432),(2032,68723637919766),(2033,9408960997608574828742),(2035,123709152592029),(2037,569496548808012795157101748249),(2038,127008962699471),(2044,9371891829487295766581),(2045,1711436584522055740),(2046,120960373203097),(2047,1121522214786859156),(2049,1585335794821341257),(2050,1040457422635385037),(2051,14765432979),(2052,139104932782281),(2053,7748321630426986422324),(2054,1612398074918617129),(2055,999917328803684502),(2056,572025878327296031),(2057,136904097587398),(2058,3813571725788089097428966604677465285943738412),(2059,572025878327058461),(2060,8523427206779433664659),(2061,564564133899171536574528807044),(2064,1153045214430175377),(2065,9408879935014238273736),(2070,12987079838376689000521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1c3ae802d1b9d 0x272c23280f917ce 0x253c4a084030fde 0x6ba016c323082e) (w 0x2bf44a28323025e 0x19a0d7c001129a 0x11945f3406789ea 0x100c3f789cb079f)) (q (w 0xf6e29783ac87a7 0xf6c3f783d303dd 0x21c443787611046 0x253c4a08c1b035e) (w 0x25141d88067082e 0x6be000894d15fa 0x7be0a88a5d02a9 0xf6c0f781230059))) (q (q (w 0x202c50487611036 0x25141d88067035e 0x105c4a7894115fa 0x2e4a016c001129a) (w 0x4b40918e7f003e 0x5440ab882115c2 0xb843ac881d0ede 0x7e27f80f710ce)) (q (w 0x1a0415b82732029 0x3df427a817506f6 0x219c50487cb0592 0x1d643ab875f1576) (w 0x3dac0a841238646 0x233401680ed0246 0x25344a78941003e 0x7e19184170002)))) (q (q (q (w 0x7c191836b11d9 0x6cc6c18744805b 0x23b40d180d50a66 0x10dc02283b101fa) (w 0x2bf425a87f5128a 0x25340c0851f00fa 0x127c20484050002 0x11645580ed1456)) (q (w 0x1d1c53783b1010d 0x1f65c987271cfe 0x1f3450a881b0845 0x14bc40588031412) (w 0x1240338a6f097a 0x13fc079807d076e 0x28ac2488045119a 0x250401680ed0042))) (q (q (w 0x44a68417129e 0x244476401f803e 0x14a472840218646 0x3ec01083b50d66) (w 0x25344a784ff01e6 0x216c3ef40218002 0x252c033802307c6 0x25141c783a30762)) (q (w 0x233428f8afd096a 0x3b451584910042 0x253420b894f1282 0x251c016801f0002) (w 0x7e1e48955044e 0x219a010c2a112a9 0x8e3ac812309f6 0x1b0c5408fab0fe9))))) (q (q (q (q (w 0xd242098ed7078e 0x126c1768ca5073e 0x10342ab8682805b 0x242c1488cde808b) (w 0x39436287048093 0x26fc48582630e2e 0xdc22f845d023a 0x156424d8a070092)) (q (w 0xe3c0228ed7123a 0x1a7c387802d128a 0x126000801f0042 0x22ac476820112c5) (w 0x11469281810092 0x15840008955005a 0x1c3c24d869f003e 0x1e0c476401f8042))) (q (q (w 0x8455684f312aa 0xfa00fc01f12ae 0x297450140218582 0x48c0ab402d9f46) (w 0x1acc27a8b448093 0x1b1c1db867880fb 0x13fc71740878a66 0x2994455812f010e)) (q (w 0x21e000894d1282 0xed40168e2b1289 0x25344a7894109f6 0x3e4078807d0002) (w 0x3bfa016c3231f46 0xc8c094802d1b22 0xb679989570a66 0x21c7998e2b12ad)))) (q (q (q (w 0xec404840e591da 0x44a680e5128a 0x24647680870646 0xb404884ff11dd) (w 0xb647680870646 0x21e1d88bb70f4d 0x24630b847316d1 0x255400f802d128d)) (q (w 0x2dc433d8b72805b 0x189c5cd40e58642 0x48e088895c81fb 0xb0a096c1370e91) (w 0xb6c01f41a3858a 0x46e162811a835f 0xfa084c109007d 0xb5c01f410f821e))) (q (q (w 0x46608c803e83df 0xfa113c2d9007d 0xafc01f426385a6 0xa86199803e84e7) (w 0xfa15bc335007d 0x7c401f41eb83d6 0xafe16282fa83e3 0x7ca160c2c505ed)) (q (w 0xb140fc41f3858a 0xb0e19e803e83f3 0xfa169c33b007d 0x30f401f42d794a6) (w 0xb6e621803e85b3 0xfa17bcb3f007d 0x347401f42fb992e 0xcd62eb803e8667)))))) (q (q (q (q (q (w 0xfa19dca49007d 0x187c01f433d9b52 0xdae663803e8693 0xfa1e4ce55007d) (w 0x39ac01f41038206 0xf8e162891087a7 0xfa0d0c1a1007d 0x332c01f437f86fe)) (q (w 0x102653a803e87df 0xfa206c2c50f21 0xb146ec44179db2 0xe861d0803e883b) (w 0xfa211c2c50ccd 0xb1446844439e82 0x116e1628e1488a7 0xfa22fc2c518e5))) (q (q (w 0x211401f4471a00e 0x1206162901a88f3 0x151224ac2c50bd9 0xb1411b44a1858a) (w 0x129658c803e846f 0xe42253cb03007d 0xb144964391858a 0x12fe5e8803e897b)) (q (w 0x1aa20b3c167007d 0x2a3c01f44d7858a 0x136e445803e89b3 0xfa0c7c18f007d) (w 0xb141a1403f992a 0xd0e3ec88f6858b 0x1ab2270c1371141 0x2baa275c5ef083a)))) (q (q (q (w 0x9cc34c44ed8d62 0xc5c0d745178d8a 0x6ba2a1c6d503a6 0x5ea150c2730542) (w 0xad4276417b89ca 0x137c217891689cb 0x13fc50b8af289db 0x15666f38f7e8a8b)) (q (w 0xaca2bcc49b1949 0x28545ba42b386aa 0xacc481457b9576 0x5c06e80188567) (w 0x116c08d84cd098e 0x2b7424d86851b9a 0xbe64c182f881bb 0x132a2d0c3c71bb6))) (q (q (w 0x22140a08b890aca 0x1534278456598ba 0xe1c2668177082a 0x5de2b286850282) (w 0xf1c2668c4b0029 0x16e426185a08b73 0x1a7c6e684ad02ee 0x5de56e849b0aca)) (q (w 0x642a680dd0ea1 0x4423880db099a 0x16e206ec17715ba 0x5bc2568387027e) (w 0x126c0a48e85020a 0x2cbc00a417795ba 0xfe40c8865909e2 0x1842448de50b02))))) (q (q (q (q (w 0xf1c2dc84c300b6 0x5dc06e8add0936 0x379c34f898d0d0a 0x15940bb80dd020e) (w 0x126c0bb80dd020e 0x18624d84af15ba 0x240c4f4836500a1 0x14646088e313d6)) (q (w 0x304206ecd190f71 0x392c0d886f90502 0x1ac430c861701b2 0x150c2cf417786ca) (w 0x1faa0c8ca151056 0x3a520bbc6b102ee 0x3740bb82bb0d62 0x1ee43dd877510fe))) (q (q (w 0x133408e8441096e 0x18641b2858d13ba 0x14fc26e40dd8c2e 0xaec1038c111542) (w 0x37417287290d02 0xc0c886190c2e 0xe3c0288efb0882 0x154424d811d0962)) (q (w 0x23044ee84f3175e 0x163428a88e3027a 0x1ac406d82ed139a 0x240c1b2851313d2) (w 0xbbc2bc89eb099a 0x18428885070032 0x2f744c14051802e 0x1ecc3ac8bbf12a6)))) (q (q (q (w 0x230408e8baf00a2 0x13344818365027a 0x64177857913d6 0x5c03085110a0e) (w 0x6460c82ef13ae 0x126c03085110a0e 0xfcc6ed8bfe80a3 0x16c17c40db8956)) (q (w 0x133449080510282 0x291c20540dd877e 0x5bc1df849b01b6 0x154406e81490b22) (w 0x2564244805100c2 0x10ea028c0611242 0x2452030c50109a6 0x17bc78540db89f2))) (q (q (w 0x94c5c040dd883a 0x1b0c2ab870482ef 0x14cc72241918d46 0x20bc5eb41b1826e) (w 0x3a92140c7ab1e9e 0x1445cd8ea91bfa 0xbbe2a98c2685cb 0xbe66198f0f0b11)) (q (w 0xe6c31185f10b59 0x23409f81648737 0xad419080e887e7 0x38ac68189b68877) (w 0xf413381f288e3 0x1a2478485ad0962 0x42c4da44c38d0e 0x692085c3230642))))))) (q (q (q (q (q (q (w 0x301c448848d1a8a 0x7cc1668abb0f8a 0x16fa0d2c94703a6 0x28416683ab0432) (w 0x21c4332837b0e86 0x219c76d87c5106e 0x162c30a86dd136a 0x44d68b1d0b6a)) (q (w 0x42c279839d0bea 0x86401e81a48433 0x1ab44a3800101da 0xe741c8810b0986) (w 0xd474c41a58bea 0x69426b8fff0012 0x6961ce85f50002 0x5423d83c30141))) (q (q (w 0x7c42d688130872 0x3ffc25a8693093a 0xe7423c85f51c0e 0x50c5d18b048143) (w 0x12b427986dd136a 0x16d434986ad0c2a 0x45c1138b1d1e12 0x2861ce85f50142)) (q (w 0x26d408580df1db5 0x185425684f30dba 0x3c242da86930d5a 0x37e1ce85f5163a) (w 0xfdc250842f10a1 0xbcc1158e9907f6 0xe740a1c1a50002 0x16b20d2c0ed01be)))) (q (q (q (w 0x1a4c1fd83f70862 0xe4479084ad0456 0xe7407680df034a 0x3ffc0a184b481bf) (w 0x286050839d01be 0xfea06fc2031709 0x26d20a1c5f11fa2 0xc8419188d70a36)) (q (w 0x9451341a5862e 0x1e2c41780258442 0x6947ce87ab1e9e 0x1c8c10189910c2a) (w 0x44d68947185e 0x258c4d982f31356 0x5f42de41a59366 0xd5c0bec7e90cf6))) (q (q (w 0x80c58788f683e3 0x26d41918001135a 0x3764a3896301ba 0x86610183570fd1) (w 0xbcc4d980dd0349 0x127c6b140dd9366 0xe4617989b2834b 0xf0e4d98e2b132d)) (q (w 0x2b8a218c5ef083d 0x10c44d5858d0502 0x26dc35e87110786 0x251c4d98001135a) (w 0xac17f42818722 0xbfe15a87f1144e 0x1c7417f84eb1355 0x2aec415878b1076))))) (q (q (q (q (w 0xa045ae87b30f6e 0x26cc00089ad0406 0x15a140c391128e 0x28345628b51069a) (w 0x26447ce86190f4a 0x26b44d583c38406 0xc8c4a389b30002 0xe461c88281136a)) (q (w 0x2a544db87171c41 0x26a414089b5188a 0xa064d9839101ba 0xdd47d48fbb0571) (w 0x26cc14089628573 0x10e60868e068723 0x24bc6c985f107f5 0x1492266c39d1302))) (q (q (w 0x29e417044eb885e 0xb8619789030a66 0x27a44e088e309fe 0xe4423482c50bea) (w 0x13ac72980ed0936 0x260424e84cd0276 0xbcc691413b925e 0x348a162c4cd093a)) (q (w 0x133409d810d045a 0xb1424d849d125e 0x8b622a800e8277 0x8b2278c4f71f21) (w 0x1a4c1fb83e30c5a 0x364c1ce813b0be2 0x260424e892f099a 0x11ec127413b858a)))) (q (q (q (w 0x133409d83c9085e 0x27a209dc981093a 0x8b64e088e305c2 0xfec1f8808d0711) (w 0xfdc04e8452858b 0x24bc1c4898d071a 0x3f1c1ce82d91302 0x1ab204ec5f10276)) (q (w 0xb6417984c3030a 0x10bc00a850b0872 0x26047e382c508f6 0x17c409d8dbb125e) (w 0x3b411642e1873a 0x142c1e382e10722 0x274046801507ee 0x13cc703843905b2))) (q (q (w 0x12246dd842f08d2 0x3f1c2f882c508f6 0x24bc1ce89810276 0x3d843108424813b) (w 0x14c4329413b8a4a 0x345c4f589e911c6 0x8b632b86650e0a 0x8b6116822b0bf1)) (q (w 0x2712050c0a11365 0x2364715832f1602 0x28411689c11386 0x30dc34384890be2) (w 0xcc04f845b098e 0x137c28584e31c0e 0x123423d813b093a 0xfdc1f8842f0912)))))) (q (q (q (q (q (w 0x13cc2f8809d073a 0x13bc798813a845b 0x38e07185f1073a 0x31e2c380c70ce5) (w 0x25c01984bd1c0d 0x32e42a242c5873a 0x27a44e088e313d6 0x195c3328c6d0322)) (q (w 0x50c1fd85b508d2 0x17c41ce8033007a 0x27aa019c05105da 0x27a44e088e309ca) (w 0x116c0f18a3f1182 0xbb404e892f0066 0x2682019c49b00a2 0x53201ecf0103a6))) (q (q (w 0x1d7c0c580e50352 0x3d9453487ad0eda 0xf40528e2b1206 0x74c17680ed09e6) (w 0xfec03685251e02 0x14407184df09d6 0xf6197839d0be2 0x38ac554804d03e5)) (q (w 0x2702026cf010be2 0x23044f488e3007a 0x3c041fd8035009a 0xcc26f852509d6) (w 0xe7402883c501c6 0xce11685f1013a 0xd646082b311c5 0x130c68b403d813a)))) (q (q (q (w 0xe741ec80310e46 0x1c74335404d8be2 0x11740268c230c42 0x474c83d707da) (w 0xe741168033007a 0x244c29240338be2 0x135c349808f0736 0x8dc2508e07115e)) (q (w 0x2741ce80330012 0x3d9c08d40338be2 0x12b425a8693093e 0x17c404e839d0066) (w 0x23c6fa80148067 0x12741f1838b0736 0x12b44008bd90d26 0xcc2f8839d125e))) (q (q (w 0xe2c23d83f4807b 0x24bc24f824f07c6 0x2a62026c5f1073a 0x27a071c01508f6) (w 0xfc458e848d0456 0x41c1c4838d07ee 0x274497804d1c0e 0xf428f850d01c6)) (q (w 0x1361ce85f10066 0x143402682c50285 0x17c41ce8033007a 0x38c1d0840a8067) (w 0x381c36c8693049e 0x17c4497811715fa 0xf61ce803308f2 0xfc425684890275))))) (q (q (q (q (w 0xe24203840b0716 0xcc23c85f1125e 0x3f3201ec03d073a 0xcea026c0e30906) (w 0xf2071c3a10d26 0xcc071839d009a 0x2b142e1403d8be2 0x4ee11385b481cb)) (q (w 0xe7401985f11c0e 0x27aa0a1c03d093a 0x2844f489c10b92 0x50c30a86570e0a) (w 0x138c2798f310afa 0x1a1c5e58fcd08d2 0x24bc2f880e30822 0xcc25684df08f2))) (q (q (w 0x28601e849d073a 0x28409dc6650275 0x38c2088fcd1c0e 0xcc23c892f0be2) (w 0x28601e849d073a 0x1a1c050813b0d59 0x24bc07184111f9a 0xf424e8e0708f2)) (q (w 0x2861ce85f10066 0x381c05082271639 0x17c4019803d093a 0x127c24e824e8067) (w 0x1b7c79a82f6807b 0x38e7d989028143 0x4ee10186090b8d 0x50e5dd8bfd0fa1)))) (q (q (q (w 0x1cd43ae878b092d 0x151c28141438286 0x1c6c6fc418b8a7e 0x78e13e89f08353) (w 0x89e3998cb30f31 0x8ae1348cdd1b4d 0x2c79289630281 0x35ac6b188cd1c3a)) (q (w 0x23b434f849b1c52 0x1c7442a8e430bde 0x3c94466414192a6 0x23b40a08115067a) (w 0x1fd422d89288283 0x3aa408a833d12fe 0x254c24d80011072 0x8ae1158956822b))) (q (q (w 0x24cc08a89490282 0x254a08ac9530d3e 0x32fc72e4141a012 0x3874256811d09e6) (w 0x1584598855d0752 0x4545e585270012 0xd74376849b0d3e 0x215472185ef11da)) (q (w 0x8b60a089530e3a 0x7bc0b0819b08bd 0x8b44a482e50702 0x390c2f788551ac6) (w 0x444a9849b0e3a 0x8ac0a081150012 0xd1c1b1818e8023 0xc3c47685670cbe)))))))) (q (q (q (q (q (q (q (w 0x1714355851502ba 0xf9c00e876302fe 0x1cfc2a98fe30e32 0x126c485895703b2) (w 0x252402889550d3e 0x764a98011003e 0x744aa901111d9 0x1d8c28a857109e6)) (q (w 0x254c00f89491216 0xd7c67a41158022 0x15341448d6b13f6 0x149c2a888ed06ba) (w 0x1444aa849b022a 0x74008801f1292 0x123c043401192a6 0x37942bf894508d2))) (q (q (w 0x44a681290e46 0x23b44a98011128e 0x7e1aa8f96803b 0x22ac53281b5119a) (w 0x23b40088947003a 0x251a00ec953172e 0x21e4a980110ee2 0x2a144ab87190671)) (q (w 0x145400889470ae2 0x74289895512a6 0xee44a5411591da 0x45468b85ef128a) (w 0x1a6c38c80871156 0x15c4542895703b2 0x74289851512aa 0x251c4a9856111da)))) (q (q (q (w 0x191c6d3401d8022 0x1c44485869b0526 0x744a4802d0efa 0x17bc002408792a6) (w 0x45638e89330d5a 0x251c00081ff1299 0x89a094c9530022 0x3f5c52180fb03be)) (q (w 0x4e44c387c302a6 0xad44a583750266 0x258c20e83210876 0x4a44558183022a) (w 0x253c0438957157a 0x253400889471282 0x744a4802d0002 0x2abc32f408792a6))) (q (q (w 0xb5400289330d12 0x4a6290871d0812 0x25240168087119a 0x254c0088947003a) (w 0x21e34d8100803b 0x1447689f31309 0x7fc4ab869b1266 0x251c4a98001129a)) (q (w 0x7bc41c41018022 0x197c34286890dce 0x252428981150283 0x1c7400889470202) (w 0x19aa080c8ab12a6 0xb546d3845708c2 0x1c7400e85ef0c42 0x32cc3ca417f92a6))))) (q (q (q (q (w 0xa40ef8a431a42 0x3f5c21d8b730f86 0x261c15a832106ea 0x4044668963056a) (w 0x38ac4ab81830252 0x253c0bf894b000a 0x253400889471282 0x7429389530002)) (q (w 0xb1c5af80a68053 0x8243a188050622 0x27ec59a887f10f2 0x253c4ab81830d62) (w 0x742938011128e 0x254c1918001129a 0x28c15a802912aa 0x444a3814912c6))) (q (q (w 0xa4016894912aa 0x3ac44ab40a392a6 0x444a3801d0a4e 0xa44aa80a31156) (w 0xc4c1dc8944814f 0x3b5c1b18485151a 0x1bb42aa854f11da 0x740088947014e)) (q (w 0xa4016894912aa 0x28c455894b12a6 0x1e041b184b48023 0x15542a788ed0b76) (w 0x255400e8011014e 0x254c014802d1292 0xa401689490e46 0x1c7416a401192a6)))) (q (q (q (w 0x18442288950803b 0x44ea40299a5e 0x1114191833e805b 0x29e1ee89b28147) (w 0x4064d18dad1365 0x4a648b80011da1 0x240a0bfc54d122d 0x4bc500418393de)) (q (w 0x1c7c2fe8204831f 0x89e28983d903b3 0x144c51e890d122d 0xf64390885507ba) (w 0x7644d94227844e 0x7661ec8513044e 0x354c37384331535 0x3bc42bf42278a26))) (q (q (w 0x198469a80370b12 0x322c21a8a670cc6 0x7bc42a8d7d146e 0x89c32f840905a6) (w 0x144d9871f040a 0x8ae0ec83d90a26 0xf64115800501b9 0xd9450840dd83b2)) (q (w 0x1ccc620422b824e 0x2f7c369422d9f72 0x9a604085a6849f 0x4ae090812b0e4d) (w 0x1c742d7868d0dc9 0x265a144c6210bde 0xb162f785fb01ba 0x20e428981ef0dcd)))))) (q (q (q (q (q (w 0xbac35686850d12 0x1c7400089ad1356 0xb4e1c888b5058a 0xd5c16985130039) (w 0x2a5478542d3842e 0x762162c2c505a6 0xb1400880310b82 0x3e47a78b4883b3)) (q (w 0x17ec4cb8083178e 0x26a45398217185e 0x22d42f789ab03b2 0xb1600089ad0722) (w 0x55c7dc896b17d9 0x166c41987610f1e 0xc6418f86eb0c2a 0x235c29082c5062e))) (q (q (w 0x163461780831dda 0x17ec4d58a73132e 0x26b44ba89af0bde 0x7644d4871d0002) (w 0xb161c888b5042e 0x1de07c8077178d 0xe44169c2170cbd 0x16bc34386ac85ab)) (q (w 0x22d453982e18c42 0xb540ec89a90722 0x2eca162c2c50e3a 0x29ca175c0831792) (w 0x26a41c888b50066 0x235a176c2d503b2 0x1f245e785211f3e 0xbac3c6878b0ebe)))) (q (q (q (w 0x74c17689971766 0xb54539801d058a 0x26b44ba89af042e 0x26a41c888b50002) (w 0x31ec12c401d83b2 0x55c0a88fa700f2 0x4212cc75f1046 0x3fc63542c5838a)) (q (w 0x28341a140ff9afe 0xb561c888b50f4a 0xad4085830716e5 0x107c4db81c506ae) (w 0x4429083910bfa 0xb54164410b803a 0xc5c23842d5860e 0x1a143738d7f040a))) (q (q (w 0x17f40ec89a90e3a 0x74008810b038a 0x77c13c885285db 0xdd45f18c7b0f86) (w 0x21c4db827981d2 0xa5c5f8834b08ae 0xf410680bd0c96 0x108c248849f0716)) (q (w 0x26bc121826f054e 0x1634209891f12ea 0x26ac1678001135a 0x71415a85fd132e) (w 0x299c3138391116a 0x7400882ed15f6 0x2f6085871d0dc6 0xe4448f833705a9))))) (q (q (q (q (w 0x7400881c5056a 0xa5e085871d0dce 0x21c4db835704f1 0xf43258bf108ae) (w 0x2c0d186990922 0x90c13782a7017a 0x26bc3718627052e 0x1634209891f12ea)) (q (w 0x26ac1678001135a 0x17f41768afb132e 0x42c0e282b50e3a 0xe4445a801d0022) (w 0x214c56484988017 0x4843e180071486 0x26dc1ab80e906ea 0xb3c00586af0d7a))) (q (q (w 0x28744ba89ab0b1a 0x1c741768afb132e 0xe4445a8001135a 0x71415a81d91352) (w 0x2842003c01d0022 0x1e543998c7b01e2 0x3cbc1ab826f1dc6 0xc7c52d88d7136e)) (q (w 0xb3c18b83210632 0x287407f89ab000e 0xad41768afb132e 0x25d44d7810b038a) (w 0x44d6871d123e 0xe4445a801d0022 0x2e65e86f4800f 0x320200ec1eb0021)))) (q (q (q (w 0x4fc4c640bd9ade 0x2744dc40ff827a 0x4f67d988fc8217 0x2aec50a824f0621) (w 0x7661d3870e8347 0x1fda0f5c00111f9 0x2c5c746424f9596 0x12ac026426f83b6)) (q (w 0x68c3d9404d8a16 0x1cb465486e684f3 0x82e1058a38852f 0x328a16ac0011359) (w 0x40244c642ed8d7a 0x10640a58baa860f 0x29cc0ed82b50852 0xf547f1430f8fee))) (q (q (w 0xea47d8849b080a 0x2632189c001182a 0x1ff46d8892b0002 0x3dba19bc3870022) (w 0x1bcc31a86730532 0x28343dd87c310fe 0x2034358835705d2 0x17ec40c82031c56)) (q (w 0x122449a80010e46 0x44409812f066e 0x30544c64337870e 0xcf638d8e568673) (w 0xe1c36583131319 0x117c0f7431380a2 0x157c791819b00f6 0xc4c49c8721044e))))))) (q (q (q (q (q (q (w 0xe1c02883390752 0xcdc2fe866a80f7 0x4391816f0ca2 0x263403d83870482) (w 0x1ffc21a842d080a 0x1ec1cc87fd01ba 0x2f52189c6ed0746 0x5bc19b89350d36)) (q (w 0xe643fe80dd0ffe 0x24f438d83a300f6 0x2632189c3870626 0x2a1447543398bde) (w 0xe1c03d88131f5a 0xd0e715898c867f 0x24d449980310281 0xcfc49c87210a26))) (q (q (w 0xea41ec8343101a 0xe1c0b781490626 0xcdc0b981c48283 0x12bc7d686b101da) (w 0x152434487ff0c2a 0x1c8c2f786ad1c9e 0x5bc03d8d0b071a 0x7f203dc141070e)) (q (w 0x6c1a381af0d62 0x145425587ff0c2a 0x17bc03d8e4f0a92 0x8ec685838d126a) (w 0xe1c0b78247039e 0x385c4c6407b8282 0xe1c0a0807b127a 0x50629d807c80f7)))) (q (q (q (w 0x71a0b9c0ed02a5 0x35340e2880d033a 0x126c51482470bfa 0x67636583870d3e) (w 0xe3c0ce830f0021 0x440c807b1096 0x71e1c38813126a 0x20c338878703a1)) (q (w 0x7bc008865110d2 0x10cc2fe8405062e 0xea47bd8a671ac6 0x1c7440b8e430ffa) (w 0xe3c0e389392012 0x424d87f70482 0x5bc4098387126a 0x5bc1c341c7870e))) (q (q (w 0x20640ff880c839f 0xe1c49a80011c56 0x71c03d884b039e 0x71c0008fea83a3) (w 0x7443fe898d039e 0x17f46a6893c83a3 0xe1c49a81d10022 0x1ec0ff884a83a3)) (q (w 0x440c81cf038e 0x1ee0e88387126a 0x67440984e111d5 0x17bc72787ff070e) (w 0x197c1c68d0b00f6 0x6761c3816f0292 0x1a7c51487171f19 0x4123849b18da))))) (q (q (q (q (w 0x12e41018010838f 0x204c1d8816f038a 0xe346858e4f038e 0x1ff400088190bde) (w 0x67403d8387125e 0x3da46db407b931a 0x212c53980831dda 0x1fdc0b784b71d4a)) (q (w 0x246a0cec07b1196 0x676008819d060e 0x2c6c27981ab1095 0x3534344880d095a) (w 0x1449a85fb1266 0x5bc03d88cb1026 0x24d2002c7ff033a 0x67600287ff1b36))) (q (q (w 0x113c20a836918f1 0x91c120869b147a 0x37401841c78e3a 0x71c40681ff1096) (w 0x204c49a80011032 0x232c0b78005033a 0x42002c7ff00f6 0x56c265403194e6)) (q (w 0x1ec387898d0d3e 0x56e002838b0712 0x80c7d08b5d1019 0x12b43fb869b1eea) (w 0xbcc0088453022a 0x56c40989170252 0x102c1c5807b071a 0x1ffc00284070822)))) (q (q (q (w 0x141c5807b05b2 0x45434d880c8253 0x13cc4ad81c50356 0x20941c5807b095a) (w 0x101c3ff89170252 0x456002840b0822 0x12c425685210235 0xe2c03d811502b7)) (q (w 0x45609487ff000a 0x17bc2fe815b0061 0x20944c6871d18da 0x212c002838b0252) (w 0x204c3ff807b1d4a 0x17fc0084005822a 0x4564c38ee28063 0x3a5a094c45709d9))) (q (q (w 0x182c24a415b8002 0x7160d983e4833b 0x1120e3c4052009 0x181430840458d46) (w 0x38607084e8839f 0x34ba06cc38301b1 0xd5c49f41d18c0a 0x14e297805283fb)) (q (w 0x12ca11dc3230af5 0x123c06342418d62 0x28637080a0818f 0x42123c2531a5d) (w 0x17f4008425385e6 0xaae155801085e7 0x42183c5f30021 0x179c008430f8bc2)))))) (q (q (q (q (q (w 0xabe15780108627 0x42153c2a70021 0x23c008409b8136 0x8361068010811f) (w 0x42107c20f0021 0x25c00841ed83da 0x461198010812f 0x84a10ac2170429)) (q (w 0x85c0fa4213842e 0x7ce10b81f283eb 0x27a119c2170561 0x85c15f409f842e) (w 0x85e10b82c08563 0x31fa011c3230045 0x742d842bf89ea 0x234c33283f08583))) (q (q (w 0x99c0f943378d3e 0x56a133c5ad0b62 0x32842ae415b8816 0x102c2088c1502b6) (w 0x26341c685ad066e 0x56e03d83890672 0x84a19bc6a11aad 0xc1c160428b8516)) (q (w 0xce6129898c8583 0x99c19183c30fed 0xe3403d800512c6 0xce44c680011032) (w 0xe2c03d82d8867f 0x20621a1c14902de 0x17bc3fb80011e0e 0xd0c0028323067e)))) (q (q (q (w 0x93a1a3c98d0672 0x1ff400088190762 0xd0c00283230bf6 0x263419f85ef0672) (w 0xa047f188e0849f 0xd0c1a3880d049e 0xe2c1c484070822 0x1ec0a4898d02de)) (q (w 0x99a0b7c0050d96 0x51c406424f8bde 0x1417982679942 0xa0603d8db709e6) (w 0x36dc27982670009 0xbac3fe426780f6 0x1fdc0ed82670bf6 0x20640768281049e))) (q (q (w 0xe3403d80010e1e 0x2634133c16f104a 0x76c0418be08503 0x17bc17987fd0fee) (w 0x1c8c34486ad1a2e 0x46c00d898d0962 0x6e0b7882500f6 0x26c463b86b50fad)) (q (w 0x1f844018b391aaa 0xa7c1d888350b1a 0x1fdc04185cb04de 0x345c2f782f30ffa) (w 0x206434484910d5a 0xdf400087231fce 0xc8c14088130f82 0x3b40b78825000a))))) (q (q (q (q (w 0x1ec00d8515096a 0x185c108401b931a 0x20d402984031362 0xec4041806713ce) (w 0x76c03b89950286 0x186c5b440538646 0x203203bc46f09f6 0x20941798c531a9a)) (q (w 0x1400d884b02de 0x8b20a1c2811026 0x20343e2875917fa 0x26543fe8e2b171a) (w 0x93c3fb81db00a6 0xdf400088190286 0x204c1c6807b0f82 0xc8c0b788250502))) (q (q (w 0x2634002801b1096 0x27c1b680c68037 0xb141fd8d4507e2 0x5bc03d85fb0912) (w 0x14e39180010036 0x203204fc01b0589 0x36c43fe8e2b18a6 0x5bc4128005013e)) (q (w 0xb12063c0011032 0x212c02987fd1b62 0x6c0b78825018e 0x263425b80011032) (w 0x27e04f898c80a7 0x56c2f781cb0b61 0x204c4c6838d00f6 0x3f2c40640c780a6)))) (q (q (q (w 0xd2427983291602 0x1424d870f1b6e 0x27c539884b00f6 0x204c0b78825018e) (w 0x319a002c01b00a6 0x44e9401b8f76 0x14e4712405393ba 0xaac153824a80f7)) (q (w 0x31e2a8817e813f 0x120a1c2f31c91 0x3e00c8015001e 0x5631183a30b69) (w 0x10fc132803903e5 0x6624286230b66 0x28c201ccd771bcd 0x15e401c8d410a1a))) (q (q (w 0x56e1aa85f68073 0x20ac3c5883b05fd 0x5be3d987b71576 0x120bfc0710445) (w 0x56a04bc097011e 0x22400241cb8646 0x21c47fd8c808113 0x8463d28743158a)) (q (w 0x2faa111c2990021 0x93e187858f03da 0x3a42132cdcd08b5 0xe9c16d426f817a) (w 0x59410b810e8503 0x85e25489c2821f 0x390c175c2d305e5 0xce624d8d94861f))))))))) (q (q (q (q (q (q (q (q (w 0x339202fc05f1839 0x16c02f433f806e 0x20ec17f810a80bf 0x1edc55d882b0f16) (w 0x258c15a8b0b0f66 0x44dd82530406 0x42c71589c48217 0x20fc3c78b5a8217)) (q (w 0x23cc5c78acb06de 0x266417fc3b10406 0x44dd82530216 0xa444dc434392c6) (w 0xa221a1c343068f 0xb2c4e1831703a6 0xa2615a80590592 0xde45a4821d072d))) (q (q (w 0x1ccc39a8ee30faa 0x3b1431c82891a1e 0x1e2c3f2883b0f86 0x283409c81331576) (w 0x26e43a487b30f6e 0xbfc1ab82b516ba 0xec44de89790406 0x27144b180011376)) (q (w 0x94c08589990686 0x3b2c306410b9382 0x317a10ec29f1a66 0x1192144c35b0c72) (w 0x77c2cd42cb9836 0xcb430c8c170c32 0xd0e22a8c92865b 0x1b8c17b842f0165)))) (q (q (q (w 0x2ce35e862705da 0xbb632384590ce5 0xd26189820f1779 0x2fa1adc5511445) (w 0x7242c88d05051a 0x2fe2a883cb165e 0x194412482330ce1 0x19c40c9809e8493)) (q (w 0x1040f9428d8cd6 0x1894155867483e7 0x742da42ab860e 0x1cfc186435f860e) (w 0xd0a186c6a30aa6 0x1c3c14283a715b2 0x564002856706d2 0x243424d873f0946))) (q (q (w 0x1b1417783e70352 0x1a8c073845d0e0a 0x6415541598aa6 0x10fc08986930156) (w 0x1e047188623095a 0x6d424281232042 0x70c16640199e46 0x20fc41b874310d2)) (q (w 0xa1c11940ab83b6 0x70e2ed89728247 0x1904260826115ed 0x1c2c22e830c8467) (w 0x9862a9849b01ce 0xa16283854f0b09 0x19c2143c47d001d 0x3a155c4850c56))))) (q (q (q (q (w 0xbbe6198fdb1e46 0x371c2aa854f001d 0x42c4d443639856 0xda675684028217) (w 0x3a1b6c0b3001d 0x189c007436f8162 0xe062ab800e86fb 0x3a1c1c10b116d)) (q (w 0x8cc6a38387890a 0x1c6c2a98df30d1a 0x644007438990c6 0x64666e87130166) (w 0xdb638d8cbb06d9 0x22ea1c5c5170495 0x9cc58f438d8cb6 0x52c3bc81e6872f))) (q (q (w 0xe02095cd0f0256 0x1c4c6488cdd0166 0x3a4c145414b8d46 0xad475341e79d16) (w 0x32ec284836e8517 0xdbe2a986a30e36 0x6a438486c3001d 0xe062a986a30e36)) (q (w 0x22a40c8864905ed 0xc8c577439b8d46 0xe8619184d0873b 0x1c6c43181c3001d) (w 0x1fc48041c38c82 0xe9e285800e8747 0x1a8c51e8cdd103e 0x390403284ce8773)))) (q (q (q (w 0x7418380108787 0x133c032805b078f 0x4c002405b879a 0x10a006c017001a) (w 0x83c1c5401383da 0x34745858f09b6 0xc1c2b38ad8802f 0x1b1404f82ed0686)) (q (w 0x984323890d0e0a 0x1441dc849b061a 0x3438d86a301ce 0x3418983888087) (w 0x223a021c04300cb 0x44c51541ed911a 0xc8410b420f8936 0xd9c55042178646))) (q (q (w 0x9c417842619842 0x18ec37b8c4f10fe 0x2b32176c3570a6a 0xbc629a846b0c6e) (w 0x20fc43f8d1b0895 0x283c0a84343904e 0x207c51e859486cf 0x240a1c5c00d0d46)) (q (w 0xad429584d51c7e 0xc7c18583a28773 0x13c115874115f2 0x3ab45b643a38a72) (w 0x11ac17688150ada 0xd5c3cb85050a6a 0x1d0413b83a285db 0x1084237890305a2)))))) (q (q (q (q (q (w 0x60436583b905da 0xe2c4f5898b13ba 0x315c46089a309e6 0x6f423a8ccc85db) (w 0x27c21d1c9a3113a 0x199414b43b984ee 0xc5c691847b0a1e 0x24ec553815307f2)) (q (w 0x8d40188bd901da 0x341c589eb155a 0x31b214bc4f305da 0xf2638e82ed85e6) (w 0x9643e54297852e 0x3c644f54259907a 0xf56471838b079b 0x126c082895f0009))) (q (q (w 0xa5c27983d4820b 0x21c2ab837c87af 0x21e0068cdd149e 0x3821bec32102a5) (w 0xe14070c00f0826 0x46c19c8e1d09de 0xf8e24d845b046e 0x126c5568dcd04a6)) (q (w 0xa5c1eb80010d3e 0x3ff4460429789e6 0xf9624d88e307af 0x240c1f6c1271d05) (w 0x13fc1f28323056a 0xf96279829713d2 0xe52114c2291a25 0x1fbc114811f079e)))) (q (q (q (w 0x1f2c39788230ef6 0x5d619181750f8e 0xe42ac8afd122d 0x3424d8cd7194a) (w 0xe5615a83ec8453 0x17c118822306f5 0x41c55d82670f8a 0x3b447380a500b2)) (q (w 0x126c5568dcd1942 0x13cc19182f30d3e 0x21da111c4ff07ca 0x149c1bdca830346) (w 0x1ac4191849b0ec6 0xf942798223001a 0xbcc5d38c6c8447 0x3b41158904879f))) (q (q (w 0x33c1e784f3155a 0x1e945b380108457 0x4741fc8a2d0cd2 0x99c60e805f0462) (w 0xdf44728107154e 0x149c0768ba7056a 0x1d8c5568dcd18da 0x34179869f0936)) (q (w 0xf94111822a820f 0x5241584223852e 0x3fb40e389168457 0x126c11583d6838f) (w 0x1f4c513422b91c6 0x74411d423183b6 0x11ac3ac81d503b6 0x20c4248157178e))))) (q (q (q (q (w 0x3b40e588f511e2 0xc8c3b18aad0a4e 0x13ec27a822b001a 0x746279822309fe) (w 0x3cea0e5c0ed0395 0x1ac451383fd10e6 0x241c47e88f111f6 0x149c1c78e2b0396)) (q (w 0x1d8c6db8aad070a 0x8ac0e8800d0002 0x88c27f84fb09ea 0x43445d41cb89e6) (w 0x43446d41d191ba 0x3f3c46241d59172 0x3ccc31e88a48477 0x8c40ea82910476))) (q (q (w 0x2ab41c780ed03a2 0x72c00083231b6e 0x88c27984ff0456 0x1fcc69987408397) (w 0x7463cb850508d6 0x756210846f15f1 0xd7417e81e31105 0x78c1dc82d083c7)) (q (w 0xc6418f89a303c7 0xffc1c589eb009e 0x13c18c81d503a2 0xe2c4f5898b13ba) (w 0x13cc0e589e90a4e 0x240c11189a30106 0xad451684ba8457 0x34544e680ed023a)))) (q (q (q (w 0x27ac1158033155a 0x88c27985270716 0x8ae4eb81cb13d2 0x72c4f484f3103d) (w 0x344eb822b0d4a 0x7441ff81e28477 0x13c18f831903aa 0x72c11d89eb0a72)) (q (w 0x268c041898b13ba 0x88c4eb822b19b2 0x108457c41d59206 0x8b20e8c1d10836) (w 0x49408f87cd0ec2 0x1354564800b10fe 0xc6417881d10d6e 0x2e041804f06ba))) (q (q (w 0x149c1c589eb1206 0x27a44c589dd09e6 0x75411189a30396 0x13cc351881e823f) (w 0x49600681cb13d2 0x27ac48185390015 0x88c4d1811f024a 0x7540e5898b13ba)) (q (w 0x16341c780928017 0x2ab44e680ed095a 0x13cc0ea800b0066 0x2732005c49b0446) (w 0x2f1c77681d3043e 0x3dc19089a30106 0x2ab41328d14823f 0x60424d8149023e))))))) (q (q (q (q (q (q (w 0x27ac1a182b8823f 0x1d7c3b0838b0f96 0x27744d1808302ae 0xe3c11841259316) (w 0x49401989cd095a 0xc8407b811f13ae 0x126c00584fd09ee 0x72c4f4822309e6)) (q (w 0x27a462b83d48017 0x2c46081cb09e6 0x47e79288fc8017 0x373463685ef0779) (w 0x1c7424d87631b6e 0x276400680872012 0x40e5856109e6 0xa0c10a41258016))) (q (q (w 0x2ab408682d283a3 0x393c0f985ac83ab 0x7520f1cd7f0d1a 0x390a0eac22309e6) (w 0x37341f141f38bde 0x1a7c000849b155a 0x8dc22d8338843f 0x126c5568dcd0066)) (q (w 0x1a7c000821f139e 0xad41018b268457 0x390c2f788db13a2 0x614636422d810e) (w 0x8b44e785ef030b 0x3b4049422b8456 0x16346db8aad071e 0x88c27981d50456)))) (q (q (q (w 0x2e092800b0396 0x1c742f7862103c5 0xbbc0cd82e48127 0x8c2092c9b90abe) (w 0xe3c1d480ed0a46 0x126c6db8aad1b9a 0x3cbc11c80932012 0x24c092800d0e3a)) (q (w 0x3438e8f2f0472 0x49627389ba8127 0x49438e809305d9 0x24e00584f30002) (w 0x149c1918f7111f1 0x30547b888fa824b 0x4962938323024a 0x27420e5c3471389))) (q (q (w 0x4940e58c150aa6 0x6dc1f08896824b 0x1c8c177878b133a 0xb344dd87ab1242) (w 0x3b409281db0462 0x1d8c6db8aad071e 0x49600683230002 0x72e3918b4d0059)) (q (w 0x1ac41bd41d5870e 0x32842938e49138a 0xbcc191849b0ec6 0x2742092c125001a) (w 0x49467f41e38462 0x2c2798093024b 0xe141cc80e08127 0x116c08d83391c3a))))) (q (q (q (q (w 0x36dc5568dcd046e 0x38634f80010936 0x92c32882ad0555 0x35ec20682490d82) (w 0x3c313848501fa 0x1c7c04380010766 0x752043c00d19e6 0x1c642a9857f1cca)) (q (w 0x24c27980e08237 0x17bc721818483ab 0x44dd82311372 0x3b4568838f042e) (w 0x2f020c2cdb7155a 0x15fc293835716d6 0x1c8c0e5800f090a 0x61404388750766))) (q (q (w 0x3b43c081e2810f 0x2ab42a8854d071e 0x276c19087631b6e 0x46c000808711ce) (w 0x754129800d030a 0x21e00584f30126 0xb94390819b05dd 0x109c0c540938abe)) (q (w 0x240c1ae82411a6e 0x1ac4191898b13ba 0x61604382b08237 0x21c00580931381) (w 0x2c0c0811a8317 0x46e043818b13d2 0x10e4f585530085 0x2c4e081850236)))) (q (q (q (w 0x1214063411b810e 0x61639082f90b06 0x46e27985a30235 0x154c4f58f711205) (w 0x230407b83210a4e 0xd6c007418b91c6 0x2c639080b1184a 0x41436086510519)) (q (w 0x157c75480191af6 0x15342a8872100a2 0x31c31381850aea 0x3f4206800d0162) (w 0x6637680b1018e 0x3f6471888706f9 0x2c04389c10236 0x27a44ee8b5e820b))) (q (q (w 0x21c08d88e3020a 0x46e5af89e8820b 0x121400788630089 0x61619e890d0912) (w 0x21c4e0810513d6 0x322005c4f30016 0x3c1a031c0631d6e 0x183a043c9911586)) (q (w 0x552064c46b14c2 0xbd2082c46518f6 0x2a820cdc54d0aa2 0x143400741cb8a8e) (w 0x147c00741d58a3e 0x3411485790072 0x3374396838a8073 0x9c4237836883c7)))))) (q (q (q (q (q (w 0xdd45a7856f205a 0x1f2c4138b5d1592 0x1d7c3b08a0d1486 0x15ba111c3570eae) (w 0x1f2c69f882308de 0x3a41ba8b6f18f6 0x1ec481422986ae 0x14841c5422b8016)) (q (w 0x15a4051856e845b 0x1d8450a87cb104e 0x5d2051c7590ebe 0x400c48183550a5a) (w 0x262c4ee800b0ad2 0x60a0bac22d13d2 0xc8c0ba88270f9a 0x8ac4f5822d13d2))) (q (q (w 0x230401a89a31382 0xe411589ea806b 0x230401a82b311c6 0x3c7c18840359382) (w 0x92a01cc32f01ee 0x3417b4175801a 0x8ae0068c608307 0x217a116c00d10b9)) (q (w 0x3455b4231801a 0x8ee0068bae846f 0x110a120c00d0fb5 0x3412f4249801a) (w 0x97e00690188497 0xa4a132c00d103d 0x341564267801a 0x28600680a08507)))) (q (q (q (w 0x27a059c00d0165 0x34119409f801a 0xa3600683888467 0xdb20c8c00d0321) (w 0x340a54293801a 0x36006839a8297 0x3aa4240818b0991 0x2c214bc0350936)) (q (w 0xd40cdc5130336 0xab680889028557 0xac647183210016 0x10e4f480350086) (w 0x1a1452c42ab8556 0xa5c7548ea50a26 0x10e1558043006a 0x27aa14bc0930069))) (q (q (w 0x2c28a8185055a 0xaae4f48323006a 0x2c2021c043052e 0x2c601a85130316) (w 0x27ac1f3811d0071 0x238c05889e90562 0x268c0218083006a 0xaac14b80399182)) (q (w 0xd601a80510072 0x76201cc25f0009 0x208c72e40438222 0x2c61b28e910f72) (w 0x257c0e380430071 0x3ec3aa40398936 0x28341be82b501e6 0x20f458887c30412))))) (q (q (q (q (w 0x78c4f58f2506ae 0xd40a4898b096e 0x44647182b50642 0x3ec35a8e130ee5) (w 0x4d409882070f8a 0x2c3c4f7815b16e2 0x2c48183551d06 0xad4190898b13ba)) (q (w 0x3ec08889e881f7 0x3f44f540fb91c6 0x56418640fd86de 0x27a45af89eb0e36) (w 0x238c4ee849b01fa 0xd44eb80fb1382 0x27040f183cc81f7 0x974481411191c6))) (q (q (w 0x27ac15a83210936 0x238c4ee89e916be 0x3f408d41118222 0x1944f588e313ba) (w 0x2fa07ec11101f6 0x27ac00c8f0f0c86 0xd4088872106de 0x5e407e401981f6)) (q (w 0x644f480fb0b6e 0xa8c74e89cc8033 0xa3444e85db0102 0x3ec00c89eb19b6) (w 0x268c190811101fa 0x73200cc8e3006a 0x3af46a086931a46 0x14408840bf866e)))) (q (q (q (w 0x8044f440198032 0x60401a814918ae 0x240a00cc9030032 0x11cc6cf403596ca) (w 0x32fc516856b0f86 0x98207dc53906ae 0x290c4118ac9019a 0xbf43e187cb0c6e)) (q (w 0xd7429c82a3031a 0x3f61018c04819b 0x1d2088c53902bd 0xf1405f411b832e) (w 0xe3c59e40bf8bca 0x4d618b88608263 0x207408e82dd0ad1 0x3a0acc86702a2))) (q (q (w 0x47c46e415b8a22 0x4461b28110823f 0xc8c1d0887116c5 0xc8441e415f86ae) (w 0x44623481108317 0x27120e3c09b0915 0x14445b41cd80a2 0x97635a80568403)) (q (w 0x20c5d58e671675 0x53a12fc1db056a 0x53e3d688c90ebe 0x98666e8a3d001d) (w 0x358c6b5827f1239 0xa3600080450936 0xa5e4ed814713b1 0x8a439985270229)))))))) (q (q (q (q (q (q (w 0x47409080791192 0xd5c1118a1102ae 0xad450e89ed13c2 0xc8c0518158822b) (w 0x1ec4824115822a 0xe54483407b93da 0x56619181470243 0x51c4d2407b80f6)) (q (w 0x51c67f4223934e 0xf2403d82ab938a 0x35402c407b982a 0x1ecc3a18ee104f6) (w 0x2d8c10481a310e2 0x2e1435882b506ae 0x126c1e480cf0646 0x445d80030b26))) (q (q (w 0x166169807b118a 0x3b8c31c820700b9 0xb3c07882290e66 0x278415a8a1d022a) (w 0x414b8003139e 0xc8c090405d828e 0xf24111805d13da 0x3924155407b80b2)) (q (w 0x1ec06ac2f30792 0x183c3b480d880f7 0x20b40f089ff1162 0x1fb410488770e86) (w 0x68c438886b073a 0xad41ab8b8514ae 0xc8c3588b63065a 0x12dc24d83c9019e)))) (q (q (q (w 0x22ec2c688bd0006 0x22da067c8b30002 0x231445c80cf0286 0x6203dc05900f6) (w 0x2c02e40cf861e 0x125c399405d8032 0x3e40788b870f0e 0x1ac45788b151dba)) (q (w 0x26940ed821b0646 0x25c44cf899d1336 0x16400080cf00ba 0x176005801900f6) (w 0x276c4d3825f13a1 0x1ec02c800100ba 0x87a02ec00b0032 0x33fa06cc0930a26))) (q (q (w 0x6400580cf02be 0x174005801900f6 0x6428a8124822b 0x3dc0a78f648243) (w 0x48407088e70ae6 0xbbc06c81db19fe 0x27144e880830e46 0x1ec02c8115134e)) (q (w 0x16602e800b0032 0x335202ece1d1ad5 0x1ee02c88c5019e 0x230c43a90111149) (w 0x1ec45b80d90242 0x2c00c8059118a 0x1641758ca080b3 0x3dc0a940598032))))) (q (q (q (q (w 0x41c0ea88e510ea 0x227a03dd00913da 0xfe435b809b01f6 0xefc18f83190416) (w 0x13c1aa812708f6 0x27843e7890500f6 0xc2fd900913da 0x2c16980d502b2)) (q (w 0x335203dc01900b2 0x1ec10088c52012 0x17ec650801900b2 0x2cd202cc01900b2) (w 0x149c1d5826f0cee 0x80c15a84c90996 0x33e0bc89d880f7 0xc8441d805711b5))) (q (q (w 0x2c443db831f0632 0xad41ab82031d22 0x1ed206cc11f01ab 0x274447382031f42) (w 0x17bc06c89db120e 0x126c0008aaf1c86 0x37c058890481b3 0x3f448340b1819e)) (q (w 0x36405889db13da 0x172058c2530002 0x1c8c177815d02c2 0x126c34f802d182a) (w 0x10c5c8807a80bb 0x1ecc55d8f9d1372 0x23e41ae82171d22 0x126c02e89c51376)))) (q (q (q (w 0x2c4129869f0002 0xad41aa81f68087 0x276402ec8fd138e 0x273c0b787b480f7) (w 0x97206cc203120a 0x2644055839d0c32 0xc8c07e88fb03b6 0xbcc03d82b501b2)) (q (w 0xa4424d8ca104c2 0x10e0008043008a 0x402467f815f0399 0x328412980430162) (w 0x6402c80430bf6 0x66053800b8016 0x542021c0e31365 0x1f4402440238046))) (q (q (w 0x14bc73f840308ca 0x2192024c3b100ce 0x27dc6ba4059981a 0x5c478840679bc2) (w 0x1ee42a866d0cea 0x1f4420184fb0121 0xc40e3406f80de 0x1d14236806e814f)) (q (w 0x1bda037c07d1406 0x1ae4521873302d6 0x7840ef80f300aa 0x3ce421d8d370f86) (w 0xc840c58fd706fa 0x240a02ac357056a 0x148469583171c9a 0x138447189e91366)))))) (q (q (q (q (w 0x26cc00c8903003e 0x137200cc2b50016 0x3c9a00fc53d02da 0x3c0c0e4407d8c9a) (w 0x2c60dc871b1e46 0x22ea06cc3911169 0xb4a070c00104a6 0x91446340f38292)) (q (w 0x3f600389b481f7 0x26ea083c3170dfd 0x7ac00c41159b62 0x21604281548243) (w 0x20443a287d10de1 0xad4097818f143a 0x12403b8794824b 0x22c07c80f11726))) (q (q (w 0x4bc4fa8a1d0cfa 0x212024c323056a 0xed427d80910146 0x1de6e18323076e) (w 0x82431f80e50f49 0x2a845c988471dea 0x163415a8e7f0f26 0x21c43dd859c810b)) (q (w 0x185c49b8edb1dea 0x2caa048c2b509f6 0x4b2051c4fb08de 0x1640ce40e5856a) (w 0x138445240598c0e 0x2560978094825b 0x3f2064c5350191 0x50e0058019188a)))) (q (q (w 0x1a241ab81a317e9 0x50c4d487230d5a 0x3f419182f30d62 0x28ca0a1c00b0032) (w 0xbcc0a189b7152a 0x52416980190016 0x51e0978a108287 0x149c5a3801b104d)) (q (w 0x49427d846f2006 0xec44088dc30806 0x302c47c401b825e 0x21fc78280011376) (w 0x10043dc8b570f76 0x23620a7c0190286 0x54407680f7156a 0x2a7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,67),(2,9798992004),(3,139104932773974),(5,1761333),(6,1148557008570081332),(7,14631420108),(8,8560081975006121230376),(9,8449315930624192716840),(10,127558718431396),(11,77078097838974297084166184),(12,2031669),(13,305325232901753461880810484368541503741922129744404505),(14,125905154768936),(15,1032479775090480891390486372381),(16,12013690932),(17,20771337624602265345131650651827388436),(18,7221270710536817952140875106910213),(19,138555177050236),(20,519972560360672178024530102026839299309612),(22,1121520016971981000),(23,128450877253388956818538501),(24,15638011944),(25,1876169),(26,9150157086438600359974),(28,1117019716550582425),(30,14161658060),(31,120960373202996),(33,16644751487),(34,1148544363515273416),(35,3468379716069084962823),(36,170158797820741760125944974716858628743193),(37,154489773064237),(38,9335097457920108044423),(39,572010483016966175),(40,15101255881),(41,876646),(42,38387305937423346562408477),(43,108202661339683947062591529),(44,37782879930107530626637846),(45,40878406091895764278397132244477444136),(46,8486529163347756490793),(47,135254359744647),(48,20771337607270500553677534112361201693),(49,569512871704780454913102643334),(50,1148544913673740328),(51,3579091728798478155793),(52,153933708468232),(53,64987179143083960426365063),(55,93545788363844781701224414917070612520900292606337041),(58,8412661166796424061076),(59,766327098459348761936578776650848115942782788623336095748),(61,77380587624860029745168560),(62,9408884439712907468966),(66,51838717169353347103998211526970719561281023975157399501802717188),(67,633901772789344732260157792297),(68,689131017068421252),(69,8389091350),(71,110510113611816),(72,93545788386150971916086288825734894347113961722363908),(73,139103322169501),(74,572025877991694361),(75,110510717607976),(77,110510650499112),(78,15369576601),(79,12483698728),(80,76473118375285377283366964),(81,4612122909927340032008),(82,17047003262),(83,1013420430231478312),(84,7416370328338242347144),(85,13245708056374570033193),(86,4219246330294658315468693994274948),(87,3468379739159903068185),(88,1148554259522068625),(89,9445881522749001277492),(90,227055661408287),(92,9076816019291618295955),(94,1400676115538296873),(95,9408956497307482267801),(96,16040190086),(99,1117016417613045964),(100,4686022490508124348489),(102,172881056756109266926182776045955352616977),(103,9298194910889743130665),(104,72240992360238507778736264),(106,8412417928979326345257),(108,14362001432),(109,11602063193991935350354824634216382410221104119837),(110,1139536065151549513),(111,572025879065436201),(112,136896043089944),(113,16644038743),(114,3800421132487480385567),(115,135254830145734),(116,34088887402518),(117,14361501719),(121,3557105689),(125,5755775997153867169817),(126,136903559970902),(127,1117010915356762244),(128,103372308125991632708026390),(129,968358592548855860),(130,119996218102232281298124804),(131,8264992578133849186329),(132,10000425012),(133,123159664861280),(135,74959304463343811375964201),(136,7711311033295756845078),(137,10268876852),(138,69521499201579597307387929),(139,10537312308),(140,10000310324),(141,631419243914310372026976805012),(143,8486204905274097803317),(144,6845538334),(145,797231701709414441),(146,144296839352550130785973156280777268699161),(148,136354408931537),(149,6003840850637946191236890502553621),(150,684615868675956760),(152,7268454064788322459656),(154,6973107978131929743380),(157,1116949335658274838),(158,126452360855639),(160,1711436584387829820),(161,5771796505),(162,3449191),(163,391847255998668820),(165,1148557007630352436),(167,1008876140418736153),(169,693322894822990732962551767062),(173,123709890969806),(177,1265559328745046038),(179,103365100068916),(180,9335160511064878801074),(185,81922139586613),(186,12483674284),(187,1603336999258169389),(189,121508518396059),(190,572017632728301606),(191,10920688686960707051527),(193,139100905914420),(194,140202833838295),(196,1441203012210237461),(197,175930383704093),(198,175926021529617),(200,9408979023553499947060),(201,9150634525732254580777),(202,1585320401323089951),(203,1148544913002610895),(204,124825501864201457617780740),(205,139103590686935),(207,572010484828864537),(208,118210989957172),(209,15385530382123178360885),(210,1026930676136566916),(211,154489907298326),(212,140202833731774),(213,572010485164728345),(215,846774597487591476),(216,31133566534276588088115231),(222,1117002668414541833),(224,1585320401322975249),(225,1148544913942257870),(226,707149264204210309),(229,21103644603739337658778825546034151455),(231,4021840609816753848364),(232,126455716831273),(234,14832746653),(236,125908510998661),(241,140204713115863),(242,51177306242105847302383458256748167174),(243,1148544913941979177),(244,572004986129915935),(246,89467889997669974260629512),(247,12684795956),(248,69826371182630),(249,139104932896983),(250,1026915284114505769),(252,1026915284114505781),(254,572010484828962838),(255,572013784035155993),(258,77380587629361430081011912),(262,96218475716648),(263,118211258556468),(264,93394131715169874986106921),(265,95668719894569),(266,126455515504681),(268,572024230268166185),(270,14906365385719207501862),(274,2693503890926592098321),(275,9445872501804441862332),(277,9445881518899099844780),(278,140204712927380),(279,1121520017038614673),(280,1139534414272954502),(281,77380661425344924375326928),(282,139101711081605),(283,9445872513896452309044),(285,981902929958609095),(287,15237474527328594370601),(288,1153060609606402205),(291,269902968788186869195566759985),(292,1153060607593136180),(293,1153049061915877565),(295,127008962027560),(297,16711360552),(298,3969679664935280474793129573946818689151483950),(300,2576128492271235292019661310468116),(305,12013707316),(306,1148557009710989532),(307,9445881522749001416924),(308,328796860410282001),(309,130302598029444),(313,12550823988),(314,10551758312384208519190),(316,11474820638496753418293),(319,10201784453),(320,1031442522436575284),(321,12483698833),(322,9445881507354026573984),(323,123709689569484),(324,1720444885033345071),(325,1387177408263987241),(326,77078208505920243207700628),(327,4685968444013859799102),(328,17114800357),(329,9408979023552627556404),(330,4706091024053079385222146354610201),(334,175926021578769),(336,842263300809064500),(339,11879702568),(343,11879456808),(347,139100906020916),(351,1585335794821455903),(352,1031448572635545640),(353,139100905775156),(354,16710533160),(357,983027758150590121552694681609),(361,10200981545),(362,136903559790678),(363,120960373170228),(364,115461875507252),(365,118210654576692),(367,15237506057473788264511),(368,9445872513349783953572),(370,139103322169532),(375,140752589611168),(376,4685936918815461417022),(377,16712015912),(381,139102315061300),(383,3800484190580187242537),(384,112713432015001),(385,131406069620886),(386,228701438812189),(387,15638241320),(389,423355409080950803),(393,15638257704),(394,130870131137938629734080550),(405,51177427936563469212387985891740778502),(408,19949194611137382822494212),(409,990910128676118580),(410,125357748543540),(412,9076834030390317596806),(413,115462210887732),(415,14429528197),(416,1153061707843297487),(418,1148544913673625776),(420,1108012517094187048),(423,175930249535519),(424,123709487816756),(428,175925014814737),(431,1062975419294580776),(432,20892801507336),(433,1153061707440529568),(435,279244069295800340),(437,120960708747316),(439,140204712927447),(441,14020966716627682312237),(443,4686035996356855169072),(447,120960708714548),(448,1148541614467678398),(449,123159664394264),(454,93700237206977352862728214),(456,14362550358),(457,1459208065542299657),(459,9076816018191838306356),(465,614084758338628171746503278617),(466,83017289138226),(467,139103053660364),(468,1026932878649892996),(470,1585320401457242185),(476,4095636594410358448172),(477,507587455961990950708201242668),(481,4990042282019698233650276585496711),(483,8449401510561984184360),(484,139104932782120),(489,1139534415212519476),(493,1585320400987480137),(494,17047683159),(495,446468079699696563647250176208109058965570),(499,140202833797270),(501,1860056473481756703),(503,1153060607593127988),(505,7933005263191407755399),(512,1396185709312122905),(516,140754468184116),(519,9408974512256620175567),(521,15436906723),(523,9445881522747390451764),(533,170430141210655),(536,140204713124069),(537,1153060606586691772),(541,34088417468438),(542,138554371768461),(548,1044949476249747589),(549,13209454080476299665487),(550,9445881510652964102334),(594,123709756219444),(595,138548733771828),(604,463918595072901145),(607,138546787024920),(620,1013422629590343732),(621,127008962355252),(624,68725315641375),(632,2150175606465101724096830399414301),(652,633893309866241387797308178456),(672,2576128491667288936085706875715628),(677,2555846082063747991168796903096350),(685,10201260055),(687,139103322169492),(691,1564845),(699,123708548292741),(700,140202162643145),(712,999917328669024391),(714,1148554259388358860),(715,59485508650031222213458178638443257922),(722,76775275948592059533041689),(724,1049454175321366676),(742,1144038015242321948),(769,572010484828905497),(772,2031679),(793,1135037413527748780),(799,1648386740299874350),(808,1144045712428351662),(830,3800421130838011666457),(861,1148557008704381135),(867,3579091739247999762454),(868,1144052860663316666),(876,14698127508),(887,572008833883791398),(901,1153061708313116862),(902,126450683011095),(906,140204712927451),(917,14499438108649850052614),(919,3449113),(921,1823994134176776196),(922,1842008532686258180),(925,4685936918815998263337),(927,1148541614467727495),(929,3547445),(930,3579091736498750930966),(932,3800421132487279058966),(933,3579082729298287910937),(935,13208332681420103868489),(936,1108007568822427798),(941,391839557940879368),(943,3514649),(944,3547417),(948,13134644785966536564809),(949,3416349),(954,3514655),(957,1585320400450560031),(958,1148557009912447198),(960,125908712800453),(961,572025878663102495),(965,3481897),(969,14499618272979467206722),(970,1783483730447679532),(971,307041169708493860410606764060),(972,1819512527466643500),(973,1842030525603495980),(974,32038674262801896899411984),(977,11252991316006586122306),(980,175930249445405),(983,9408852909568585605265),(989,3547447),(990,14942340130748496445506),(991,1585336894333083677),(998,3547457),(1000,15089733919008555704326),(1004,170427658002457),(1006,463904849701183510),(1010,3481929),(1011,1616836251590639624),(1012,4686022494356817559590),(1015,14610298737421724516418),(1027,1108003719121936531),(1028,31133049957880832490545174),(1031,1391751931290640437),(1032,436896997912944662),(1040,1585335794821480477),(1041,3514721),(1045,3416421),(1048,2924897),(1052,139103322128532),(1053,3481959),(1066,140754468692168),(1067,572013780746444808),(1068,4422080338314117699579800034803847),(1073,140203236532443),(1100,423386195809214484),(1101,1333121018059104264),(1107,1153060607928795284),(1108,140204712960188),(1168,136904298913993),(1170,15053034108739421585474),(1176,170430141186079),(1177,139104933036233),(1185,479138343962291101425352960164701283926060),(1199,1040449725516685447),(1200,32038969419713175794016260),(1201,16711360564),(1204,122406174390860263425384454),(1206,138546988941399),(1207,495214403721074816956099797017),(1211,1148541615004549255),(1213,1139547610292166804),(1214,1044958822098567304),(1218,140204712960220),(1222,136349240836228),(1224,486445391383273513),(1265,4686035996358532907030),(1271,21475328031),(1272,4095636594410358423596),(1274,391846156487041044),(1280,3468379737509561810964),(1282,3579060201952221798408),(1283,1148536116574019782),(1286,3383607),(1290,3416445),(1293,4612122915424159653917),(1294,463910897149222919),(1298,1153061708313116883),(1301,14094540948),(1302,227057674731542),(1303,1544804497485185046),(1306,16846127252),(1307,1153060608667254932),(1310,17114833101),(1311,1148539965200285846),(1313,3383679),(1314,14942159953224739758086),(1318,31133049917337438513209366),(1320,1153060609405583580),(1322,1148557009912316094),(1330,10268082216),(1331,1067478469435760772),(1333,2941271),(1334,2548021),(1337,8412152194057900466201),(1343,123709152665801),(1345,210015244730462),(1346,572025877991751711),(1349,2629943),(1350,123708817088660),(1352,227053312294950),(1353,1153045214430568608),(1360,262470492037476332793191841836),(1361,13422362687),(1366,14765711508),(1367,139102315061401),(1368,391846156487090196),(1369,67400824447229518330118164),(1370,139102315061396),(1373,3416373),(1375,112713432014995),(1378,3383655),(1380,1720444883154198590),(1383,15100780691),(1385,1153045214363123867),(1386,77380550686333686760734917),(1387,270242367599198216),(1389,1153060609405452476),(1391,38387896273771052065603625),(1393,762648444787428043440544718889),(1394,20871364668),(1395,175930249420817),(1398,3121509),(1402,1261048030589820950),(1406,112713432014996),(1408,69827377725500),(1412,135254830145686),(1413,170432825540646),(1414,27649359932),(1425,139104932896993),(1433,3137847),(1434,4686022485557972975654),(1435,14093997089284835516440),(1438,3579082725450735714312),(1440,623993719446414914264226988207),(1444,169328817643556),(1449,4686022487209388245054),(1450,16912449632),(1451,3514711),(1452,2810167),(1463,436900847075967036),(1464,563017030140674077),(1467,423386198426689567),(1469,16643203095),(1470,77380550686333686760734924),(1471,11879637126),(1473,563017030878871612),(1478,15385147562956551528489),(1479,13208332683068834390057),(1482,1013431426019295304),(1484,9076798001593969737874),(1486,238048428572710),(1488,69827176546364),(1490,4686035998007800348697),(1491,141303955308668),(1496,227057674731558),(1500,3579082721599223398417),(1503,11437445230549153341465),(1505,69827377766429),(1506,279244069295800328),(1510,9076870067985173766183),(1513,170426852696089),(1515,13134536697924534214661),(1524,1860034479557951510),(1527,68723637919782),(1528,9335174028461703037104),(1532,16979828883),(1537,571978045477560328),(1543,1261089810957910024),(1546,136904567431383),(1550,135254360244374),(1551,900799093062967305),(1554,1153060607929049303),(1558,29139004497942),(1560,1153061707440578720),(1561,1153045214095073440),(1562,115458989695109),(1564,1153060609606852796),(1567,1873567272162672702),(1571,1148541614937571529),(1577,572025878663061529),(1578,14362534021),(1579,139102650605721),(1580,13208332683068834390054),(1581,1040455222470705287),(1585,1135033560404377661),(1586,1135017067729715261),(1588,14093884498192089202719),(1591,170430141087775),(1592,77380587633821038034722840),(1594,1445681871416770596),(1597,1787965337627713540),(1598,1612349146651205673),(1603,563009331210453014),(1604,136349911851069),(1605,108313439338637),(1606,767549120781034768296862334980),(1607,170428463259667),(1613,1612345298226036777),(1615,210015244755038),(1624,563003281815871513),(1629,1148557009711014095),(1631,1589840493758890006),(1640,572024229395660831),(1641,53332488675359),(1643,1148554258851373191),(1646,140204712845519),(1652,170427591024662),(1655,14020088501504192159789),(1656,1612345298225864751),(1661,1603340847884836932),(1663,138555176222816),(1664,1603336998922854436),(1667,175930384293947),(1668,1585385272844730389),(1669,108312969494662),(1675,140754200477897),(1681,136354073288905),(1682,9298167939327006572692),(1684,9335079445721226248392),(1685,140204712886460),(1686,1261048030455603207),(1689,1819512527466668073),(1691,572024229194088508),(1692,29058646076),(1693,279249567927812104),(1697,423386198627786759),(1698,72241878047169870420320452),(1700,16644243497),(1701,16643334169),(1702,17114800360),(1703,2951807851951399550984),(1709,1612345298226110505),(1710,7711175923657333063702),(1713,1026936177184374916),(1714,170430141087763),(1717,8412697197792869286036),(1719,2941239),(1720,122408425186410819356295234),(1724,139652338819167),(1726,139103322013844),(1727,1153060609606852828),(1728,1044962121573064870),(1730,2535563670948496279326199804018734),(1735,85837127740363342447091732),(1749,562997785734127641),(1752,463918595274252313),(1755,14765711556),(1758,9445795942809799827632),(1761,563003285842878486),(1765,153937466564628),(1766,14765670533),(1769,153933305790469),(1770,1148545463832068262),(1771,309517049676330112222436499502),(1774,21475229727),(1776,1261048029516054545),(1778,1153045214564942025),(1780,1724948482110046239),(1783,1108012517094449353),(1785,1153061709118496990),(1792,1153060607593439420),(1798,1139548160517439645),(1799,69827377725469),(1803,140204444524769),(1805,56630687506439),(1806,1108003719927685270),(1813,17114800329),(1814,124809335308436),(1817,210015244730478),(1818,140204444549345),(1819,1261055726500126728),(1820,193520556818509),(1827,136905708339425),(1829,3468267136524163956758),(1831,1139538264443338916),(1839,175930383761439),(1840,9408852908469007302810),(1852,15238406781248626540566),(1856,20871348255),(1859,1396163717401845785),(1860,193528878342224),(1865,140203236565127),(1874,139103322169540),(1876,139103322169477),(1877,9187591007089449050137),(1879,1010196854899879905402200621122),(1881,391847256468660249),(1883,1035942826683719814),(1884,572017632325853209),(1888,140203236565190),(1891,1035951066040311847),(1893,222108462866476),(1903,1441185969645920293),(1905,1819512527668027438),(1907,1603338098971279396),(1914,1387164214124494893),(1921,1148554259522642124),(1922,14094852773212156780569),(1923,4685936921013209440297),(1929,16643710999),(1933,136904834859108),(1934,127007486189734),(1937,140752589529248),(1945,572025878662783007),(1948,69825297088550),(1950,4685936918815998287913),(1956,9445777915215942647983),(1958,633901773896041289189545123881),(1959,11400551763843016368132),(1960,8560226109437932413063),(1963,140204712886333),(1964,1035911479930707992),(1980,262463237855234218180017823750),(1981,1026935627428962436),(1984,572010484828905494),(1986,125908243038405),(1988,86321931657268),(1991,1540300897656692758),(1994,16980385952),(1996,122406174444905658178486278),(1997,262470492037476332793191866409),(1998,1387164214594281513),(2002,1819630178432000029),(2003,1585320400316342301),(2004,175930383654953),(2009,8523538463),(2010,123153825923159),(2015,1365185175439622160390),(2020,8485894127208901099545),(2022,1044949476249731207),(2025,12618036868861837647879),(2027,279252317310844957),(2032,68723637919766),(2038,127008962699471),(2044,9371891829487295766581),(2049,1585335794821341257),(2052,139104932782281),(2053,7748321630426986422324),(2054,1612398074918617129),(2055,999917328803684502),(2057,136904097587398),(2059,572025878327058461),(2065,9408879935014238273736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732746 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a240a9809519fd 0x3c140a789991a2e 0x1eec3af8b5710fe 0x4bc00c84010f72) (w 0xd5447e414f8286 0xc5c2908d2a82a7 0x54c21d8eb311ba 0x6400089d913b6)) (q (w 0x28020acc143025e 0xec400589c51af2 0x5760a1812f02b2 0x278436183bb001d) (w 0x29543848647049a 0x14a4297870b0456 0xd2c1a683530a4e 0x6400181471402))) (q (q (w 0x1b9a0a3c143025e 0x236435e8521020e 0xec40ae814719fe 0x50c0978159149a) (w 0x1a3472741078032 0xb7c3d241479afe 0x3b2c0a389d11dea 0x213c771863f1d66)) (q (w 0x287440887d10e66 0x271447385210cfa 0xbcc4f689e5014a 0x29341d882b50032) (w 0x3c407c8143025e 0x237c77180fa828f 0x35745f840fb8286 0x99432482a70a4e)))) (q (q (q (w 0x1ccc07d85210482 0xad4179867d143a 0x50c0978a4d0762 0x23e207dc6bd0032) (w 0x1484132852716ee 0x29341d880fb11b2 0x2dda07dc143025e 0x3ec67f89050a66)) (q (w 0x41c07c80f1028e 0x53c0ac83b10006 0x57207dc1430032 0xc07d869b028e) (w 0x3ee00c814f02b2 0x2ad437380ed0269 0x1a2461688e70a42 0x27b44d38d170d0a))) (q (q (w 0x640a1812f056a 0x3ec00c82f31a9a 0x370c09240fb829e 0x27944e283b10092) (w 0x126097800313b6 0x6a083c32313e9 0xec450e87d100b2 0xad400184e10242)) (q (w 0x1a6c1918143025e 0x81c152401b8032 0xdc46f081e518b2 0x1f0c3ab87a51076) (w 0x3b2c7438be90f6e 0xad450e83b1025e 0x1f0c76f82c680b3 0xd543d98a0d1576))))) (q (q (q (q (w 0x1e7c02c88f90fb2 0xad450e872b0e66 0x26ec4de80f101f2 0xc02481070036) (w 0xc8c00c80010286 0x1b1c22080848037 0x1dc27981d50122 0x27443448353095e)) (q (w 0x239c07680f901e2 0x345c7f0808b1b86 0x269c6d580230066 0xc4ed89e5138a) (w 0x640a1812f0002 0x2a8c7f040598036 0x6c02c869b1a2e 0x3ec0a1812f0032))) (q (q (w 0x7e4008401b829e 0x1411c82a7041a 0x8d45fc8241012e 0x191c1d340598066) (w 0x28f434d877d04ce 0x1004358827881f7 0x2acc6f241078646 0x20e4102831701da)) (q (w 0x1a143448d7f0dce 0xbcc0a186ad0a26 0x4bc00d8019004e 0x173425741218286) (w 0x241a07bc0ed01ee 0x1a2408380f71562 0xbcc0a186ad1a9a 0x6c09083230032)))) (q (q (q (w 0x2543018cfe8037 0x640a1801b0e3a 0x1d140378476812b 0x2443c980850ff6) (w 0x274400780770882 0xcc1a98afd0db2 0x239c07680f901e2 0x370c4d3808b01d2)) (q (w 0x4bc0248c2d0046 0x276c4f28323056a 0xc04a8ba7138a 0x6c39187170002) (w 0x35e200dc1430032 0x3cc00d40238016 0x269c01989d08037 0x1be243800e8093))) (q (q (w 0xcc2f78e471331 0x2163918d1680ef 0x24603b899b1372 0x276c4ce87171a2d) (w 0x2144d340958002 0x3efc5a44085938a 0x276a074c2b50592 0x3e02078c001027a)) (q (w 0x6c06c82530ab6 0x241a079c0190016 0x3c41d880f316ee 0x6c06c8d790032) (w 0x148470040f18016 0x276418b8ab50e3a 0x47c799804f021a 0x6400088bb11fa)))))) (q (q (q (q (q (w 0x3c479e804f8036 0x3ce005801b01b2 0xbfc4e885ef05c1 0x2c06c8ba713da) (w 0x6c052800113b6 0x3e6476540a58032 0x8441a9828b0656 0x80c19184ff17de)) (q (w 0x8fc2b183de81ef 0x1eac10887e509f6 0x4e407b80e90f4a 0xad417f87490266) (w 0x276c1d889e50006 0x6c06c80190002 0x3cc05283230016 0x2ddc45240a581e2))) (q (q (w 0x6c06c80fb0a4e 0x3c600c87170016 0xec4078812d1185 0x6c00580d901c2) (w 0x38600c80a504a6 0x20a468084d50f2d 0x110405a8cd31c96 0x3c7eb88fd0e1a)) (q (w 0x3ec42a81530a4e 0xf6400189d9147a 0xad400580d913a6 0x6c3568f1b03b6) (w 0x29434d87170002 0x12078c0e10032 0x17407840f3834a 0x6405280010522)))) (q (q (q (w 0x39447d405d81c2 0xa44005801b01b2 0x29400c80e100ba 0x2c00d80d905fe) (w 0x22e202ec05d01c2 0x94c052c8b30066 0x1a1402c88a281c3 0x22cc46286ad00aa)) (q (w 0xc129871d117a 0x16600d801905e6 0x164078c96d13d9 0x6c070800b01b2) (w 0x1d0c07440598032 0x327c099813910fe 0x231405280551f02 0x36402e8003117a))) (q (q (w 0x94c191800b0036 0x17401180590032 0x15600c82f31a9a 0x64000804f13b5) (w 0x1b9c29088da809f 0x62c07483171872 0x28343578abb0f86 0xedc59a81330f66)) (q (w 0x1cec1ab8f811616 0x36415a805d0092 0x154101800b0036 0x35202cc0190e3a) (w 0x21e2c980870a42 0xd34473830500ad 0x3fe455780ab1576 0x1a143448ae31e9a))))) (q (q (q (q (w 0x16404389a71266 0xb4c00c804f0e3a 0x3c402e80550046 0x8e00d800b01b2) (w 0x6400080cf13b5 0x20cc3c38024809f 0x3e7418a8b8d1e9e 0x279402481db004b)) (q (w 0xc8c027820301be 0x1b2c00d800b01b2 0x8e02a805d0046 0x15e35e8aa31e99) (w 0x15c4d283230049 0x267c4cd81db0406 0x1a6c1488e2b012a 0x36401186ed0e2e))) (q (q (w 0x6c02e80190016 0x7a4452402380aa 0x22ec71a83b1118a 0x364000825305e6) (w 0x64005801b0706 0x15659180dc804b 0x6c1c1801919fe 0x37c48340578016)) (q (w 0x6c06c804f01ca 0x9402b86cb0016 0x29b421540578046 0x271c47e8f9d00b3) (w 0x6c06c80190002 0xbfc47d405d8016 0x33fc191805d01ca 0xe0c06c801901ba)))) (q (q (q (w 0x96012800b0036 0x28f465d8715001d 0x2ae5698e60810f 0x8c02b82910049) (w 0x5cc41c40258032 0x64391801b18e2 0x18d40d18c3e80af 0x33fc5be83230d62)) (q (w 0x1a143448a7f00ae 0x1ab4019848906ae 0x94c17988b3118a 0x6400d83830e46) (w 0x264402e40578016 0x1a2430a83170122 0x58441c8a37114e 0xb4c2898b231f2a))) (q (q (w 0x6c1c1872319fe 0x17602b80190016 0x1ac4585868904f1 0xad400c80490122) (w 0x1b2c02782030646 0x203c7ce404980ae 0x13c19180491e0e 0x36402b805d0d96)) (q (w 0x94005801b0046 0x2d2402c88f48093 0xbcc67f81db0646 0x353471580870122) (w 0xe0c06c80490d36 0x94005801b0046 0x1214143400b8032 0x35c41d687bc8033))))))) (q (q (q (q (q (q (w 0xe9a00dcfa70f7e 0x79c22640238a3a 0x542012c71b2046 0x13ec75740499a12) (w 0x103c283815a809f 0x15e0188033188e 0x25f462d839f0009 0x6ea02cc031012e)) (q (w 0x3c1b182af157e 0x1c6c1a28059081e 0x166019803110c6 0x37ca02ec5011b1d) (w 0x70c23e85550466 0x3e1441c40878e36 0xa1400740979afa 0x33e38d8c311e46))) (q (q (w 0x299206ac1b9091e 0x201c00240df8016 0x386352895f0796 0x3772072c00b12c5) (w 0x11fc337829918ea 0x3340e985a9113a 0xc5c192831b035e 0x80c4ee85391e72)) (q (w 0x126c00189030016 0x3874181868b13ae 0x39447189eb01fe 0x2740898621001a) (w 0x38406f84f318ae 0x126c140837f0046 0x3941e989c10016 0x33600584a70016)))) (q (q (q (w 0x38600582c31c19 0x3a600589631345 0x209c4f887cd1f51 0x15a422083250636) (w 0x13cc0118b6f051e 0x3de07280e281e3 0x26142798cd31205 0xe4407b80e513d6)) (q (w 0x202435d89d681ef 0x3ecc09b835513d6 0x20e44d184911206 0x3dc085897b012e) (w 0xe4404e811301be 0x2c25380cd0016 0x5d40058396812f 0x3fb41a482c10f02))) (q (q (w 0x2c352858f09b6 0x5c24f8294819b 0x3b043508307049e 0x6ba00bc00b1d26) (w 0x3de00586e90956 0xb0c17d8697035d 0x38207cc00b022e 0xb1207dc521146a)) (q (w 0x300c48241078016 0x41c10189a50106 0x25c461800113b2 0x27b2086c03313d2) (w 0x4364f4810d0522 0x47e04b81071181 0x1fba090c3c91345 0x208c5648fa7020a))))) (q (q (q (q (w 0x3bc07a8a430e5e 0x9643e187c70f96 0x3dc471831706ea 0x1a3434a82f101c2) (w 0x3341af8e4f13ae 0x27741ab8621060e 0xcc0908003003a 0x41c00689eb0016)) (q (w 0x4640ec400d8016 0x434006811e81c3 0x340cd89c0801b 0x3522006c10d020e) (w 0x7cc00680ef812e 0x10e021800d821a 0x22a403d82b7013d 0xcc31083070e26))) (q (q (w 0x10c4f589e90016 0x2c08b80fa8087 0x10e077804280f7 0xe0a077c00b058a) (w 0x164c0528b231e7a 0x3f408380011176 0x340868043012e 0x29421888c4814b)) (q (w 0x25e0868043012e 0x2964ce81ff1331 0x4bc07ac1a715e9 0xcc05281150a62) (w 0x25c0778b230002 0x434021800d01fa 0x41c21885a481df 0x25c07780010066)))) (q (q (q (w 0x3402180fd021a 0x10e06f88c0801b 0x1a2c0d783171601 0xdfc08981d51c3a) (w 0x25e005849b2016 0x16ac3358129201d 0x238c0ea80970b52 0x80c3f486351c1e)) (q (w 0x1ac407f803913ae 0xdfc1ab809d0226 0x126c805828105b6 0x10c1c8800b001a) (w 0x1b2c37685610e4a 0x383c4714039801a 0xdfc27989c106a2 0xe41c8800b001a))) (q (q (w 0xba201cc8c101c6 0x28fa04bcbe9179a 0x83c140859501fe 0x3be00580d90936) (w 0xd3c1ed8f9b06f1 0x370c3e1881b1c72 0xc08580b50a66 0x3de1aa8137096e)) (q (w 0x2c60c680b11139 0x31bc101802513ad 0x12dc05887c3141a 0x268c07b89eb06aa) (w 0x240c006809d13ba 0xe406f89eb01de 0x124c27c801e804b 0x9601288c0803f)))))) (q (q (q (q (q (w 0x9201cc00b01c1 0x7ec01a409d96f6 0x1cc19883c7057a 0x5540a88dd300da) (w 0x268c001800d013a 0xa8404f80250066 0x2c00e88e3022e 0x341c1b98942806b)) (q (w 0x1f2c41382891592 0x1d7c3b08a151486 0xc01a87590eae 0x1ac4064835713ba) (w 0x344d180cd13ae 0x400c6eb40358066 0x209c1448ac906ea 0x1d7c3b08a430f96))) (q (q (w 0x2c635880c90eae 0x1ac41ab8b710069 0xf0a01ac9c1001a 0xf1c069898d00b6) (w 0x1cc0de83310026 0x5540a88dd300da 0xcc4d180250006 0xa8404f80cd0936)) (q (w 0x2c00e88e3022e 0x1dec1038d848027 0xc5e989ef057e 0x1f2c41389032006) (w 0x1d5c3af8761141a 0x277404e808b0026 0x3344eb80331346 0xc1c00a85950d46)))) (q (q (q (w 0x2c012800d003a 0x16e7408bd28027 0xca401281fb1206 0xabc1e3409f801a) (w 0x326005806d037a 0x27c064809d02a9 0x27601280330026 0x400c1a68353039d)) (q (w 0x1f2c41386d706ea 0x1d7c3b0804b142a 0x13fc194809d0eb2 0x268c00685930026) (w 0x270401a89eb0066 0x185403086d68027 0x49c58486870b5e 0x1584001800d023a))) (q (q (w 0x95c12d802e806b 0x1cd4064838f01da 0x8246db84af0052 0x13e4280892503f6) (w 0x2c0464382e909e6 0x290c50a8c8f006a 0x1f0c3e287c9141a 0xdd469b86370c72)) (q (w 0x164c35883571742 0x126c01989dd0006 0x741838015018e 0x238c0068329004a) (w 0x3344eb801306a2 0x59a014c00b1366 0x39c4c68eb70496 0x1c6c1c086a30e7e))))) (q (q (q (q (w 0x334063802913d6 0xcc00e8307002a 0x26cc00980390936 0x1e419840138016) (w 0x281444c830b1a86 0x240c00580030a66 0x2a82014c9c11346 0x3240aa80a30096)) (q (w 0xc25c81fb040e 0x20446e1808b13ba 0x13fc4d183b1025e 0x5c4eb83b10052) (w 0x3462989eb096e 0xcc4d180250026 0x58c6f040179382 0x1ebc481889d06aa))) (q (q (w 0x145407189eb1e06 0x2c32014c12f1346 0xa4644802f97d2 0x344d183b1025e) (w 0x182401280330026 0x5c183801d002a 0x21c1ee40158016 0x4c183801513ae)) (q (w 0x2d641654013802e 0x374c0a88795191a 0xbc3ab832702aa 0x4bc045800317d2) (w 0x400c6b840158762 0x28345d88823043a 0x55c09587850f1a 0x80c42b80b1178a)))) (q (q (q (w 0x2c1ab80830006 0x209c7448332802f 0x5546a78761071e 0x2e0a00ec00b024e) (w 0x114428084d3048e 0x8645808f391a76 0x80c001832906ae 0x352c01240298d62)) (q (w 0x258c45940138026 0x19fc8068c1c804b 0x51417482e3023a 0x2cdc43f88790f76) (w 0x258c45d83570406 0xd6005869f0002 0x22da01cc9631189 0x3460a8963006a))) (q (q (w 0xd60058013020e 0x2c01cc2910071 0xd600980d9006a 0x12e4ce896f1331) (w 0x1ac400b86070431 0x13cc66888fc802f 0x186005849b007e 0x5c0308b7111b9)) (q (w 0x23e2030c3570d62 0x1844dd82031806 0x42c9804b0106 0x3400981070066) (w 0x241a025c013182a 0x276c041820306c2 0xcc0008291134e 0x12e0258013020e)))))))) (q (q (q (q (q (q (q (w 0x18600582c50025 0x14543568689007d 0x235c00b89a90e46 0x265c4db80830052) (w 0x164c01985ef0522 0x44d689af001a 0x12c030800b0026 0x3cf40124017806a)) (q (w 0x258c45d40358016 0xd60058001006a 0x12e0058515007d 0x228c1948a851149) (w 0x258c35686890096 0x12dc01a83830e46 0x1a2402540358016 0x4c00080a500ee))) (q (q (w 0x36c409e40878066 0x2e940008087013b 0x18401985ef006a 0xd5c00b800d0026) (w 0x319457282e8810f 0x27e0978db10406 0x22c228829f0771 0x20c5d08ad713c6)) (q (w 0x21c04f899d18c6 0x5c3658035025e 0x3435880610002 0x4c2f7803306ae) (w 0x2c01c8012806b 0x9600580248073 0xe2043c0e50ab5 0x1c44b44039806a)))) (q (q (q (w 0x2f142998d330616 0x2a8c47a87dd06ce 0x267c101812f0006 0x36c403b808b1b62) (w 0x169434d812f001a 0x18401a80390066 0x360098001002e 0x5543ab80b511f9)) (q (w 0x3404a89bb0106 0xcc2d2869b1c2e 0xd403080130002 0x3600b8039025e) (w 0x3e92009ca0d1cf1 0x19ec54840178036 0xca45b883750f86 0xce00581ae8037))) (q (q (w 0x42201ac00b022d 0x2c0f740398016 0x1c6005811880c3 0x98a010c00b0041) (w 0x2c13940778016 0x28e00582d6813f 0xb6a058c00b05b1 0x2c0c140c78016)) (q (w 0x33600582fa8193 0xcd2070c00b046d 0x2c19d40ef8016 0x3f6005833081f7) (w 0xdaa07fc00b14e5 0x2c08141058016 0x42600581a08207 0xfba085c00b06fd))))) (q (q (q (q (w 0x2c204410d8016 0x45e0058416822b 0xd4208cc00b0491 0x2c805411f8016) (w 0x49600584be8243 0x1362094c00b02cd 0x2c01f412b8016 0x4b600583d2807f)) (q (w 0x44a099c00b0949 0x2c7c441138016 0x4e600582a0826b 0x2ca050c00b0141) (w 0x2c14940b38016 0x50e005814a827b 0x83a0a2c00b0321 0x714044400b8016))) (q (q (w 0x31a2044c13502ca 0x2a2c5df41359bd2 0x23e20a3c3571cbe 0xd84481414b86c2) (w 0x54e07488b2829f 0x1ba0abc2d51365 0x2162037c0cb08fe 0x6fc10a81d10472)) (q (w 0x1ae1f9808d00d6 0x8f418481f50251 0x34085810302f6 0x1644231806a811b) (w 0x11ec0468005027e 0x1ae00581130212 0x6fc019847f0141 0x64c19c810f0d16)))) (q (q (q (w 0xcfc06380410012 0x142c011806b1ac6 0x34089849b0216 0x40e14c87dc811b) (w 0x5d2070cf4901c1 0x1b74337826d0c96 0x27c08180a101c2 0x44405080330d22)) (q (w 0x16dc0c984f306aa 0x23408e8903001a 0x1ac6b180410076 0x31c06f850b0046) (w 0x16dc24d81130216 0x1e0c481406b801a 0x13cc290808d824a 0x3c4471409f8216))) (q (q (w 0x39c29380df06aa 0x42c01183cb0d4a 0x23403589d71206 0x230408584f3013e) (w 0x2366f7800e80d7 0x1ae4e0806b01b1 0x32fc51687570091 0x240c1ab81270a72)) (q (w 0x1264e0806b1366 0xe601c80710009 0x15b41bc80c502a9 0x28b465f87c30eae) (w 0x1040fa406b86ae 0x1da441890028083 0x27e083804880e3 0x3424d80351ac5)))))) (q (q (q (q (q (w 0x327c599838c818b 0x39407f8125114a 0x404c293800d0002 0x1b64066809f0476) (w 0x387408e80351456 0x1a7c24d803f03aa 0x3fc01240df8092 0x12404f80df01c3)) (q (w 0x2f0c45140df801a 0x3407280ff024a 0x24cc073c049013e 0x38402480df0d3e) (w 0x37e006809f0092 0x387402480e504fd 0x1a7c01a80c500ea 0x37c1ec80490936))) (q (q (w 0x10cc1d440c5801a 0x12bc6db8dcd00c2 0x5a070c00d0936 0x1ee450688230f86) (w 0x8c70e811d05d2 0x1c741ab820301c2 0xc45e88bb1146 0x126c34f800101fe)) (q (w 0x39c00680e507b2 0x37c024809f018a 0xeac05e82e8802f 0x80c26484c5023a) (w 0x149c43f8a82817b 0x80c17480bd0f76 0x3874358811d06ae 0xfc06681d519fe)))) (q (q (q (w 0x26e42c6869f0936 0x12400080171376 0x12201fc00d013e 0x185c06d40c581ca) (w 0x2c040a3817d1e72 0xd5c35883291706 0x20c0a540cd8406 0x3344e190091332)) (q (w 0x26f44bc89b90406 0x236402480011376 0x5c06288b7007e 0x7c200bc00d013e) (w 0x3fc45a403f8406 0x5c4d4809f0722 0x344e64017801a 0x3e3c22387a28093))) (q (q (w 0x28bc2b682a51c72 0x1ac1288277197e 0x67c75c835703fa 0x4bc001853113ba) (w 0x2762035c0170086 0x41c035409f83fe 0xcc11c81f480d7 0xce7a880a10426)) (q (w 0x8c78e83c108f6 0x1a2434584af01f6 0xe6404640a1801a 0x28c25a8693093a) (w 0x1a542248032811b 0x3c741e08def08f6 0x34050808d0046 0x19ec5ce88268047))))) (q (q (q (q (w 0xc942788b530ad2 0x1bbc79c86390c6e 0xce1ab8203007e 0x3e425a86290081) (w 0xfe006852100f6 0xfa020c0e3002d 0x394451403f806a 0x18402686e680f7)) (q (w 0x1c742fd89330d0a 0xcc45d404d8072 0xfc03d80e5117a 0x49400180010a62) (w 0xce020806b002e 0x1c74499831715b5 0x6ac04f81fd09e6 0x29201fc001025e))) (q (q (w 0x5c298812f01ea 0x1ac00b8033007e 0x278a019c0410002 0x5c2988357010e) (w 0x372a019c0330082 0x386c3ab82071ef2 0xec45f484b9005e 0x3ed400b403f825e)) (q (w 0xce09680178066 0x1062af806105c9 0x273c00680171356 0x18441c406b801a) (w 0x24434286890dce 0x39408388b91b62 0x1240008513138e 0x15844e7872100d6)))) (q (q (q (w 0x2732035c00d002e 0x1ee00688b901ca 0x20c014811f11b5 0x24844e3899b020e) (w 0x5c03d89cd0002 0x344d5806b1392 0x80c09a88fa8053 0xd5c00089c7020e)) (q (w 0x1ac01489cd001a 0xcc0924029801a 0x2c04279810a8067 0x5c08f88e30652) (w 0x5a019c03301ca 0x30cc28c40418082 0x2f2035c48f036e 0xca479c849b0a4e))) (q (q (w 0x9a4440806b1146 0x80c1ab8041004e 0x54c08388bb0b1a 0x248439180010d3e) (w 0x5c06c80331182 0x3bc5cc40338052 0x8c2020c00d0936 0xaa4037406b8072)) (q (w 0x6ec528805f016e 0x32453384370072 0x157c28982ef1a52 0x126c1728ea91d4a) (w 0x24c0068721184a 0x524028856116aa 0x26ca02fc033002e 0x15845aa805f000e))))))) (q (q (q (q (q (q (w 0x47c00b4007802e 0x186413e81ca80bf 0x2e8469b850109f2 0x2c0402dcb8300b6) (w 0x22c02f88e30652 0x1ac40198903024e 0x1c4ee80030052 0x226c4b0407b86ae)) (q (w 0x1d5c29383ea810f 0x3b47bd814d0afe 0x49c6db84af1b9a 0x23600680170936) (w 0x1b2c632835706ed 0x23442b88fc8123 0x19c414c80910106 0x1a6436482430ca2))) (q (q (w 0x35ac6db843500ee 0x15442ba8573001e 0x126c17780410a4e 0x1b2c01981490dda) (w 0x1c8c083869f000e 0x104c00b8921005a 0x3402f807b0002 0x405c045805a805b)) (q (w 0xd9409386b10652 0xb408389b280b7 0x224428a822e80bf 0x5c02f87dd0546) (w 0xd9401681571366 0xb447b803301d6 0x1c02d88f680bf 0xcc4d789750052)))) (q (q (q (w 0x1e016805f11ae 0x23c0dd826b01a1 0x2a4c6de86730012 0xa9c244803100d6) (w 0x37408c81151346 0x2600687210a26 0x3b9a016c0e3000d 0x1ccc0ee82210726)) (q (w 0xce3cd87990faa 0x20e202dc1070059 0x18d410c404d809a 0x1340138b7d0d62) (w 0x345c45d868914fe 0x424480e50bf6 0x16c00b802d0e46 0xa242a0404d801a))) (q (q (w 0x1da41b98b0b193e 0x20ac50a887b0d62 0x20ec01387cd0f76 0xd5c02a883f106e) (w 0x22f42c68b8f0406 0x1340a980e51176 0x400384b70052 0xc02d8017005a)) (q (w 0x144c03086e6809b 0x318c69c40559072 0xd5c7198adf10fe 0x9c5be86b10c6a) (w 0x1a240258a7f00aa 0x12242fd8d170d0a 0x16c39180010052 0xa60068017005a))))) (q (q (q (q (w 0x118c01b806f0375 0x198c01e83a91916 0x28dc25784b50c4e 0x6403085890afe) (w 0x21541138205021a 0x343918513022a 0x80c09a88f4806f 0xdc0138001133a)) (q (w 0x2741ab80170292 0xb400380290002 0x10a003c04d00b6 0x78c4f54017820e) (w 0xb600380d90053 0x5a2025c0bb0159 0x2cc381800f022e 0x5140a1871319ba))) (q (q (w 0x1c014404d8d46 0x622014c9b313d2 0x1d2c05a88990f86 0x270202dc3550a66) (w 0x240c471805b0012 0x27ac0a48713022a 0x3f2004c007096e 0x22643ab830b1ba6)) (q (w 0x4bc299805b016a 0x10a02fc90300b7 0x264f480290012 0xa670d805f1381) (w 0x2e2021c1d50209 0x142578d250042 0x10c66b80218072 0x144084849b0af2)))) (q (q (q (w 0x27ac4d986a30d96 0xd341ba405f800e 0xd4c14e4061863a 0x30421e80ca80d7) (w 0x29c1578ad50cea 0x122401881bb0136 0x104c02f406f801a 0x17e00680090b6e)) (q (w 0x7603f84750039 0x1e746788d6f19d1 0x27bc6ee8327003a 0x1d3a00ec061024e) (w 0x13c1d183af0fce 0x13e4d189dd09e6 0xac3b08c7b1bc1 0x7045dc8b3d104e))) (q (q (w 0x1ac3cd8795009e 0x2774061847515ce 0x240a015c0611346 0x26cc4ee8009003a) (w 0x5c02f80491346 0x323c10480fc803b 0xd545e981511ba6 0x28343978903024e)) (q (w 0xc00e87c30f8e 0xaa00ec181002e 0x33ba015c9a300fe 0xd4c3ce817715da) (w 0xdd43d480610056 0x26cc4ee858d0006 0x5c024832900be 0x2400e88e309fe)))))) (q (q (q (q (q (w 0x2084225854a8057 0x2b1450a88230282 0xca43e187c50f96 0x238c658802b000e) (w 0x16340018071003a 0x268c4ee80170012 0x10200ec04900be 0x17c35180170292)) (q (w 0x26cc00e89c10aa6 0x95200ec00713d6 0x204441486cd040e 0x6c46e1808b005e) (w 0x4dc1aa80b519a6 0x165a015c3b10b1a 0x2044038810114d6 0x163409b85331b86))) (q (q (w 0xbe00389a3096e 0x14546897700ad 0x162bb8acf006a 0x1bc78183991f99) (w 0x122402b803106c6 0x1b2c4f580050e36 0x2d646374031800e 0x16c29982091fa6)) (q (w 0xc00280288093 0x5c4f580090d96 0x2702002c007003a 0x5244818cb10062) (w 0x5c004800511c6 0x386c01f8014800b 0xd541d884b9040e 0x5c4ee80090006)))) (q (q (q (w 0x240c00289a3003a 0x262bc8042800b 0xd640308ae71285 0x1d7c3b087cb104e) (w 0x19c6f0852d0a6e 0x35c07e4015824e 0x1dd403c807304ea 0x9c43dc814f06ce)) (q (w 0x3774193879d19d2 0xd54093837500c2 0xc4ee8903002a 0xf440698d0a803b) (w 0x4407e81d51c5a 0x1b46c085d11baa 0x1a46e981fb1a5a 0x283439782e902a2))) (q (q (w 0xabc00e87c30f8e 0x49c1aa8015113a 0xc4c4ee80031206 0x1a84320814513d2) (w 0x244d180350302 0x27ac4d980651382 0x1c00b800513ae 0x238c65889028023)) (q (w 0x5144f480170022 0x1944e086a10c82 0x144eb89eb1366 0x3d5c4f74011800e) (w 0x286c3e184f313d2 0x27ac1aa80b519a6 0x11c0344015800e 0x14cc02d80b50eae))))) (q (q (q (q (w 0x5c014c903003b 0xa2018c0030022 0x6f43ad40298006 0x19cc02c8299055e) (w 0x218c00c813d1206 0x1a8418986410e36 0x444f5800513ae 0x5c0a480311382)) (q (w 0x102002c107000e 0x27aa008c5530d46 0x5e00388c501ca 0xb2018c7130229) (w 0x61c0ca403f896e 0x208c3e181ad13de 0x14cc3dc8a0d0eea 0x240c1aa8c6f026e))) (q (q (w 0x270410189b311c6 0xfe0028125007e 0x275c08985e50045 0xc401f88c101d2) (w 0x8e0028017024a 0x49434d89330049 0x268a011c0170046 0xfe4d980098012)) (q (w 0x10600282a30275 0x4e40ba82830095 0x2a40b28c5503ea 0x10444e81b30132) (w 0xc04691800f1e26 0x2401a89a30db2 0x260068005007e 0x3d441098b7f1681)))) (q (q (q (w 0x348c007807d0782 0x1b6418086410bca 0x1b2c00489a313ae 0x2304002800d006a) (w 0x42420980208013 0x2fc24d86a319ae 0x5c36589a31366 0x286a010c8c1001a)) (q (w 0x2704471890306aa 0x5c01180090042 0x2471580248013 0x48c2334009802e) (w 0x2c431983e90ce2 0x191c2078a250ace 0x122438d80d50352 0x4cc095800f0aaa))) (q (q (w 0x44c116800d000a 0x2600b800902a6 0x244598e2b1181 0x744834009802e) (w 0x1400480ff1326 0xca010c00d000e 0xaec1a9829902fe 0x359417382e90cea)) (q (w 0x1eec0eb86150c2e 0x1e144148ee70b32 0x31f4009838f107e 0x9c5be86351a8a) (w 0x1634101805514fe 0x17ec4ed86850d12 0x27ac00080850e46 0x264c4f28009025e))))))))) (q (q (q (q (q (w 0x1444db848913a2 0x144d38021138a 0x3fa009c007001a 0xa2010c005001a) (w 0x2400980211c56 0x8471589c08043 0x12447a40218026 0x3400280ff12e2)) (q (w 0x1a6c04a89990012 0x1c01080131346 0x5247158d488043 0x8e00280130012) (w 0x645ca803d0155 0x1c6c0678c311e46 0x1460f81ec804b 0x1e4c522805c8067))) (q (q (w 0x1854423884d19f6 0xa6414d86710c7e 0x2354632801f06e2 0x18d4019848f036e) (w 0x326c63e8d5b076e 0x20ac3c5883b0f86 0x1ecc3db8a0d0ed6 0x267c47a8aa318de)) (q (w 0x1c4cd820312e2 0x265c012800d000a 0xdc04a80270022 0x240a489a30d36) (w 0x8c01080130e36 0x44f54009800e 0xf6400b80ff0b4a 0x340028007138a)))) (q (q (q (w 0x48409840138012 0x20406c849b018e 0x275c017800508ea 0x2274481800307b2) (w 0x273401881251382 0x46a00fc00d01ca 0x7c07b80d90936 0xf6407289dd1206)) (q (w 0x340188125006a 0x47ac401f800a 0x2304440835504d2 0x7e002801f114a) (w 0x4fc503819700c5 0x358c03a8c350076 0x126c06380ef0112 0x277448180f701b2))) (q (q (w 0xd41ec80e50366 0x3400f8031024a 0xac45d401f800a 0x2304146800101b2) (w 0x22e445e88b7114a 0xd40188125003e 0x7e006800307b2 0xb424d80451a49)) (q (w 0x275c10181b101b2 0x144e689c107b2 0x19ec1d24021801a 0x16541948b710ea2) (w 0x126c00581251a4a 0x1a8400a80d9005a 0x240c47183550042 0x7c08980e51382))))) (q (q (q (q (w 0x13400d81248017 0x22ec10181b101b2 0x23041aa80010826 0x22e445b88a3114a) (w 0x34002801f0016 0x3fa005c0130012 0x4e00680050052 0x1407f801d1f91)) (q (w 0x240098001001a 0x476340138006 0x20c00989c10296 0x2e00580050012) (w 0x103c13f80e50325 0xe4079800f0682 0x61439f85110a0e 0x36424d83e706de))) (q (q (w 0x3e00680050e36 0x1f0c0eb81dd0331 0x238c1948371044a 0x6d4151813706aa) (w 0x27344f4889d1206 0x8b400c80cf13ba 0x44c09980e501aa 0x2292009c00d000a)) (q (w 0x2e3c41f87bb18de 0x230400088bb0406 0x5c00780131172 0x14005800907b2) (w 0xd2c04b400f801a 0x1a846f9870b0d1a 0x1d7c60740138c82 0x49c2b987b9155a)))) (q (q (q (w 0x5244838b9917a6 0x126c00089db0406 0x26dc1778005000e 0x1c8c75585a501de) (w 0x20c1ec89eb0002 0x240068007000a 0xd82003c00f0016 0x23dc00282030106)) (q (w 0xf640a4801102ae 0x149c50680128023 0x240c0aa80af0eae 0x36c4097808313ae) (w 0x2f5c0434013800a 0x28343c589310cfe 0x1d643ab875d1056 0x23f44e383611c6e))) (w 0x1c6c04180130002 0x340028db100a6 0x3c00480030022 0xb000e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z944 27),(R u37 Z1882 37),Z2693⟩,⟨⟨Z160,Z3895,Z160,Z160⟩,(R u21 Z1145 21),Z2048,(R u57 Z2928 57)⟩,⟨⟨Z486,(R Z3976 u79 79),Z486,Z486⟩,(R u21 Z1461 21),Z2349,Z3245⟩,⟨⟨Z671,Z4089,Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),(R Z2483 u108 108),Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1910 37),(R u120 Z2790 120)⟩,⟨⟨Z247,Z3917,Z247,Z247⟩,(R u32 Z1196 32),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨(R u27 Z515 27),Z3999,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u32 Z1512 32),(R u106 Z2374 106),(R u120 Z3304 120)⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,Z1754,(R (R Z2567 u52 52) u58 58),Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),Z1958,(R u120 Z2837 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3937 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1271 121),(R Z2196 u59 59),(R u121 Z3138 121)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4020,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R Z1547 u96 96),Z2399,Z3337⟩,⟨⟨Z830,(R Z4138 u60 60),Z830,Z830⟩,Z1797,(R (R Z2619 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z441 65),Z3956,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u27 Z1362 27) u28 28),(R u101 Z2307 101),Z3204⟩,⟨⟨(R u92 Z603 92),Z4041,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u27 Z1570 27),Z2435,Z3439⟩,⟨⟨Z903,Z4158,Z903,Z903⟩,(R Z1840 u44 44),Z2677,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z172,Z3900,Z172,Z172⟩,(R u85 Z1159 85),(R u120 Z2054 120),(R u121 Z2937 121)⟩,⟨⟨(R u106 Z495 106),Z3981,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1481 85),Z2358,Z3260⟩,⟨⟨Z690,Z4093,Z690,Z690⟩,(R u101 (R u65 Z1698 65) 101),(R Z2487 u108 108),Z3510⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1023 92),(R u37 Z1915 37),(R u120 Z2794 120)⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,(R u120 Z1218 120),(R u106 Z2152 106),(R u92 Z3087 92)⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,(R u32 Z1516 32),Z2383,Z3318⟩,⟨⟨Z736,Z4124,Z736,Z736⟩,Z1761,Z2583,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),(R u37 Z1962 37),(R u120 Z2841 120)⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,(R (R Z1311 u28 28) u58 58),(R Z2219 u108 108),Z3155⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,(R Z1552 u96 96),Z2404,Z3372⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4142,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1801,Z2632,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),Z2011,(R u120 Z2905 120)⟩,⟨⟨(R u65 Z450 65),(R Z3961 u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨⟨Z619,Z4045,Z619,Z619⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3449⟩,⟨⟨Z922,(R Z4165 u60 60),Z922,Z922⟩,Z1847,Z2681,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z178,Z3908,Z178,Z178⟩,(R u85 Z1169 85),Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z500 106),Z3989,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1490 85),(R u106 Z2366 106),Z3291⟩,⟨⟨Z698,Z4100,Z698,Z698⟩,Z1724,Z2537,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1033 92),(R u101 Z1934 101),Z2798⟩,⟨⟨Z308,Z3927,Z308,Z308⟩,(R Z1229 u96 96),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z524 27),Z4008,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1525,Z2388,Z3323⟩,⟨⟨(R Z749 u16 16),Z4128,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1773,(R Z2591 u122 122),Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z2858⟩,⟨⟨Z405,Z3947,Z405,Z405⟩,(R u92 Z1316 92),Z2276,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4029,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u32 Z1557 32),Z2413,Z3418⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4147,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1811,Z2642,Z3635⟩⟩,⟨⟨⟨Z149,Z3879,Z149,Z149⟩,(R u21 Z1130 21),Z2024,(R u120 Z2909 120)⟩,⟨⟨Z462,(R Z3967 u79 79),Z462,Z462⟩,(R u92 Z1436 92),Z2325,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4079,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2464,Z3458⟩,⟨Z929,(R Z1865 u108 108),(R u120 Z2685 120),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R u37 Z1906 37),Z2771⟩,⟨⟨Z185,Z3912,Z185,Z185⟩,Z1182,(R Z2086 u42 42),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 Z505 106),Z3993,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u32 Z1501 32),Z2370,Z3296⟩,⟨⟨Z707,Z4105,Z707,Z707⟩,(R u106 Z1749 106),(R (R Z2562 u52 52) u58 58),Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z2824⟩,⟨⟨Z333,Z3932,Z333,Z333⟩,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z532 27),Z4014,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1543,Z2392,Z3331⟩,⟨⟨Z821,Z4133,Z821,Z821⟩,Z1787,Z2613,Z3578⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3840,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z415 1),Z3952,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 Z1328 92),(R u37 Z2291 37),Z3187⟩,⟨⟨Z592,Z4036,Z592,Z592⟩,(R u32 Z1561 32),Z2425,Z3433⟩,⟨⟨Z897,Z4152,Z897,Z897⟩,Z1818,Z2646,Z3644⟩⟩,⟨⟨⟨Z156,Z3883,Z156,Z156⟩,(R u21 Z1140 21),Z2042,(R u57 Z2924 57)⟩,⟨⟨Z473,(R Z3972 u79 79),Z473,Z473⟩,(R (R u92 (R Z1445 u91 91) 92) u96 96),Z2339,(R Z3237 u59 59)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4085,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2475,Z3488⟩,⟨Z934,(R Z1869 u108 108),Z2689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z945 27),(R u37 (R Z1888 u5 5) 37),Z2697⟩,⟨⟨Z161,Z3896,Z161,Z161⟩,(R u85 Z1156 85),(R u120 Z2049 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z488,(R (R Z3978 u60 60) u79 79),Z488,Z488⟩,(R u21 Z1467 21),(R Z2351 u42 42),Z3257⟩,⟨⟨Z677,Z4090,Z677,Z677⟩,(R u37 (R u1 Z1677 1) 37),(R Z2484 u108 108),Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨Z262,Z3918,Z262,Z262⟩,(R u32 Z1199 32),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨Z516,Z4000,Z516,Z516⟩,(R u32 Z1513 32),Z2375,(R u120 Z3307 120)⟩,⟨⟨Z719,(R Z4111 u60 60),Z719,Z719⟩,(R u106 Z1755 106),Z2568,Z3551⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u120 Z2838 120)⟩,⟨⟨Z353,Z3938,Z353,Z353⟩,(R Z1282 u91 91),Z2215,(R u121 Z3143 121)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4021,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R Z1548 u96 96),Z2400,Z3339⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4139,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1798,(R Z2620 u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z443 65),(R Z3958 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨⟨(R u92 Z605 92),Z4042,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u27 Z1571 27),Z2437,Z3445⟩,⟨⟨Z904,Z4159,Z904,Z904⟩,(R (R Z1842 u44 44) u52 52),(R u120 Z2678 120),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z174,Z3901,Z174,Z174⟩,(R u85 Z1166 85),Z2055,(R u121 Z2938 121)⟩,⟨⟨Z496,Z3982,Z496,Z496⟩,(R u85 Z1484 85),(R u106 Z2361 106),Z3261⟩,⟨⟨(R Z694 u16 16),(R Z4097 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1029 92),Z1931,(R u120 Z2795 120)⟩,⟨⟨(R Z294 u69 69),Z3922,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1221 120),(R u106 Z2161 106),(R u92 Z3096 92)⟩,⟨⟨(R u27 Z520 27),Z4004,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1517,Z2385,Z3319⟩,⟨⟨(R Z745 u16 16),Z4125,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1765,Z2586,Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u120 Z2842 120)⟩,⟨⟨Z402,Z3942,Z402,Z402⟩,(R (R Z1312 u28 28) u58 58),(R Z2220 u108 108),Z3158⟩,⟨⟨Z567,Z4026,Z567,Z567⟩,Z1553,Z2408,Z3388⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4143,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1808,Z2636,Z3618⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,(R u85 Z1112 85),Z2016,(R u120 Z2906 120)⟩,⟨⟨Z455,(R Z3962 u79 79),Z455,Z455⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨⟨Z621,(R Z4047 u60 60),Z621,Z621⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z2459 u16 16) u64 64),Z3452⟩,⟨⟨Z924,(R Z4166 u60 60),Z924,Z924⟩,Z1848,Z2682,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z983 u91 91),(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z180,Z3909,Z180,Z180⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z501 106),Z3990,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1493 85),(R u106 Z2367 106),(R u120 Z3292 120)⟩,⟨⟨Z701,Z4101,Z701,Z701⟩,Z1728,Z2541,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,(R u101 Z1936 101),Z2804⟩,⟨⟨Z309,Z3928,Z309,Z309⟩,Z1235,(R (R u106 Z2168 106) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z528 27),(R Z4011 u60 60),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1532,Z2389,Z3325⟩,⟨⟨Z814,(R Z4130 u60 60),Z814,Z814⟩,Z1774,(R Z2592 u122 122),Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),(R u37 Z1974 37),(R u120 Z2886 120)⟩,⟨⟨Z406,Z3948,Z406,Z406⟩,(R u92 Z1317 92),(R u37 Z2278 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4031 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 (R u27 Z1558 27) 32),Z2414,Z3425⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,Z1813,Z2643,Z3639⟩⟩,⟨⟨⟨Z150,Z3880,Z150,Z150⟩,(R u21 Z1131 21),Z2026,(R u120 Z2910 120)⟩,⟨⟨Z465,(R Z3968 u79 79),Z465,Z465⟩,(R u92 Z1440 92),Z2329,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4080,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2465,Z3460⟩,⟨Z930,(R Z1866 u108 108),(R u120 Z2686 120),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R u37 Z1907 37),Z2773⟩,⟨⟨Z186,Z3913,Z186,Z186⟩,(R u32 Z1187 32),(R u121 (R u106 Z2093 106) 121),(R u121 Z3026 121)⟩,⟨⟨Z506,Z3994,Z506,Z506⟩,(R u32 Z1503 32),Z2371,(R u120 Z3298 120)⟩,⟨⟨Z709,Z4106,Z709,Z709⟩,Z1750,(R (R Z2563 u52 52) u58 58),Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u101 Z1940 101),Z2826⟩,⟨⟨Z336,Z3933,Z336,Z336⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2193 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z534,Z4015,Z534,Z534⟩,Z1544,Z2394,Z3333⟩,⟨⟨(R (R Z824 u79 79) u96 96),Z4134,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,Z1788,(R (R Z2615 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1086 21),(R u101 Z1995 101),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z434 65),Z3953,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1339 u122 122),(R u37 Z2296 37),Z3192⟩,⟨⟨(R u92 Z594 92),Z4037,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u32 Z1562 32),(R Z2430 u79 79),Z3434⟩,⟨⟨Z898,Z4153,Z898,Z898⟩,Z1822,(R u120 Z2674 120),Z3645⟩⟩,⟨⟨⟨Z157,Z3884,Z157,Z157⟩,(R u21 Z1141 21),(R u120 Z2043 120),(R u57 Z2925 57)⟩,⟨⟨Z476,(R Z3973 u79 79),Z476,Z476⟩,(R (R u92 Z1446 92) u96 96),Z2343,Z3239⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4086,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2476,Z3491⟩,⟨Z936,(R Z1870 u108 108),(R u120 Z2690 120),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,Z946,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z164,(R Z3897 u79 79),Z164,Z164⟩,(R u85 Z1157 85),(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨⟨(R u106 Z489 106),(R Z3979 u79 79),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1470,(R Z2354 u42 42),Z3258⟩,⟨⟨Z678,Z4091,Z678,Z678⟩,(R u37 (R u1 Z1678 1) 37),Z2485,Z3508⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1912 37),(R u120 Z2792 120)⟩,⟨⟨(R Z270 u5 5),(R Z3919 u79 79),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1205 u56 56),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨Z517,Z4001,Z517,Z517⟩,(R u32 Z1514 32),Z2379,(R Z3313 u96 96)⟩,⟨⟨Z722,Z4112,Z722,Z722⟩,(R u106 Z1756 106),Z2577,Z3563⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R u120 Z2839 120)⟩,⟨⟨Z372,Z3939,Z372,Z372⟩,Z1288,(R Z2217 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4022,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R Z1549 u96 96),Z2401,Z3341⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4140,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1799,Z2626,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u120 Z2899 120)⟩,⟨⟨(R u65 Z446 65),Z3959,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨⟨(R Z613 u108 108),Z4043,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u27 Z1572 27),(R (R Z2456 u44 44) u64 64),Z3446⟩,⟨⟨Z906,Z4160,Z906,Z906⟩,(R (R Z1843 u44 44) u52 52),(R u120 Z2679 120),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z176,Z3904,Z176,Z176⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z498 106),Z3983,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1487 85),(R u106 Z2362 106),Z3262⟩,⟨⟨(R Z695 u16 16),(R Z4098 u60 60),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3514⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1030 92),(R u101 Z1932 101),Z2796⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z521,Z4006,Z521,Z521⟩,Z1518,Z2386,Z3321⟩,⟨⟨(R Z747 u16 16),Z4126,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1770,(R Z2588 u122 122),Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u37 Z1970 37),Z2849⟩,⟨⟨Z403,Z3943,Z403,Z403⟩,(R (R Z1314 u28 28) u58 58),(R Z2221 u108 108),Z3178⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4027,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u32 (R u27 Z1554 27) 32),Z2409,Z3412⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4145 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1809,Z2639,Z3619⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,Z1128,Z2020,(R u120 Z2907 120)⟩,⟨⟨Z459,(R Z3963 u79 79),Z459,Z459⟩,(R u92 Z1434 92),(R u101 Z2320 101),Z3211⟩,⟨⟨Z622,Z4048,Z622,Z622⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3454⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,Z1851,Z2683,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z984 u91 91),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨Z182,Z3910,Z182,Z182⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z503 106),Z3991,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1496,(R u106 Z2368 106),Z3293⟩,⟨⟨Z703,Z4102,Z703,Z703⟩,(R Z1734 u42 42),Z2551,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1937 101),Z2806⟩,⟨⟨(R Z323 u5 5),Z3930,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z529 27),(R Z4012 u60 60),(R u27 Z529 27),(R u27 Z529 27)⟩,Z1533,Z2390,Z3327⟩,⟨⟨Z816,Z4131,Z816,Z816⟩,Z1782,(R Z2593 u122 122),Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z408 1),Z3949,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1325 92),(R u37 Z2285 37),(R Z3183 u58 58)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4032,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u32 (R u27 Z1559 27) 32),Z2416,Z3427⟩,⟨⟨Z894,Z4149,Z894,Z894⟩,Z1814,Z2644,Z3641⟩⟩,⟨⟨⟨Z151,Z3881,Z151,Z151⟩,(R u21 Z1132 21),Z2029,(R u120 Z2911 120)⟩,⟨⟨Z470,(R Z3969 u79 79),Z470,Z470⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2332,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z651,Z4083,Z651,Z651⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2470,Z3465⟩,⟨Z932,Z1867,Z2687,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z1001,(R u37 Z1908 37),(R Z2776 u56 56)⟩,⟨⟨Z187,(R Z3915 u60 60),Z187,Z187⟩,(R u32 Z1190 32),(R u121 (R u106 Z2096 106) 121),(R u121 Z3027 121)⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,(R u32 Z1504 32),(R u106 Z2372 106),(R u120 Z3301 120)⟩,⟨⟨Z713,Z4107,Z713,Z713⟩,(R u106 Z1752 106),(R (R Z2565 u52 52) u58 58),Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3791,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨⟨Z345,Z3934,Z345,Z345⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z542,Z4016,Z542,Z542⟩,Z1545,Z2395,Z3334⟩,⟨⟨(R (R Z826 u79 79) u96 96),Z4135,(R (R Z826 u79 79) u96 96),(R (R Z826 u79 79) u96 96)⟩,Z1791,(R (R Z2616 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1355 27),Z2299,Z3198⟩,⟨⟨(R u92 Z597 92),Z4038,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u32 Z1563 32),(R Z2432 u79 79),Z3436⟩,⟨⟨Z899,(R Z4156 u60 60),Z899,Z899⟩,Z1825,Z2675,Z3647⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R u57 Z2926 57)⟩,⟨⟨(R Z481 u42 42),(R Z3974 u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1447,Z2344,Z3240⟩,⟨⟨(R Z669 u69 69),Z4087,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1659,Z2477,Z3495⟩,⟨(R u27 Z941 27),(R u37 Z1875 37),(R u120 Z2691 120),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z165,Z3898,Z165,Z165⟩,(R u85 Z1158 85),(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z492 106),(R Z3980 u79 79),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1475 85),(R u106 Z2356 106),Z3259⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,(R u101 (R u65 Z1692 65) 101),(R Z2486 u108 108),Z3509⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1020 92),(R u37 Z1913 37),(R u120 Z2793 120)⟩,⟨⟨Z284,Z3920,Z284,Z284⟩,(R u120 Z1215 120),(R u106 Z2148 106),(R u92 Z3085 92)⟩,⟨⟨(R u27 Z518 27),Z4002,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u32 Z1515 32),Z2382,Z3317⟩,⟨⟨Z723,Z4113,Z723,Z723⟩,(R u106 Z1758 106),Z2579,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1069 85),(R u37 Z1961 37),(R u120 Z2840 120)⟩,⟨⟨Z396,(R Z3940 u79 79),Z396,Z396⟩,(R (R Z1310 u28 28) u58 58),(R Z2218 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4024,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R Z1550 u96 96),Z2402,Z3351⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4141,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1800,Z2630,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),Z2009,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z449 65),Z3960,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,Z1573,(R (R Z2457 u16 16) u44 44),Z3447⟩,⟨⟨Z908,Z4161,Z908,Z908⟩,(R (R Z1844 u44 44) u52 52),(R u120 Z2680 120),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z177,Z3906,Z177,Z177⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R u121 Z2940 121)⟩,⟨⟨Z499,Z3984,Z499,Z499⟩,(R u85 Z1488 85),Z2365,Z3263⟩,⟨⟨(R Z697 u16 16),Z4099,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1712,(R u121 Z2516 121),Z3515⟩⟩,⟨⟨⟨Z61,Z3780,Z61,Z61⟩,(R u92 Z1032 92),(R u101 Z1933 101),Z2797⟩,⟨⟨Z300,Z3926,Z300,Z300⟩,(R u120 Z1227 120),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3105⟩,⟨⟨(R u27 Z522 27),Z4007,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1519,Z2387,Z3322⟩,⟨⟨(R Z748 u16 16),Z4127,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1771,(R Z2589 u122 122),Z3570⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1077 21),(R u37 Z1971 37),Z2850⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,(R u92 Z1315 92),Z2222,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4028,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u32 Z1556 32),Z2411,Z3417⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4146,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1810,Z2641,Z3620⟩⟩,⟨⟨⟨Z146,Z3878,Z146,Z146⟩,Z1129,Z2022,(R u120 Z2908 120)⟩,⟨⟨Z460,(R Z3964 u79 79),Z460,Z460⟩,(R u92 Z1435 92),(R u101 Z2322 101),Z3231⟩,⟨⟨(R Z640 u5 5),Z4049,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u32 Z1608 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3456⟩,⟨Z927,Z1857,(R u120 Z2684 120),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,Z1905,Z2770⟩,⟨⟨Z183,Z3911,Z183,Z183⟩,Z1180,(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z504 106),Z3992,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1500,Z2369,(R u120 Z3295 120)⟩,⟨⟨Z706,Z4104,Z706,Z706⟩,(R Z1737 u42 42),Z2560,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2823⟩,⟨⟨Z332,Z3931,Z332,Z332⟩,(R u57 Z1242 57),Z2170,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z531 27),Z4013,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1536,Z2391,Z3328⟩,⟨⟨Z818,Z4132,Z818,Z818⟩,Z1785,Z2594,Z3577⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z411 1),Z3951,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1326 92),(R u37 Z2287 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4033,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u32 (R u27 Z1560 27) 32),Z2420,Z3432⟩,⟨⟨Z896,(R Z4151 u60 60),Z896,Z896⟩,Z1817,Z2645,Z3642⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,(R u21 Z1133 21),(R Z2034 u56 56),(R u57 Z2923 57)⟩,⟨⟨Z471,(R Z3971 u79 79),Z471,Z471⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4084,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2471,Z3467⟩,⟨Z933,(R Z1868 u108 108),Z2688,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1909 37),(R Z2777 u56 56)⟩,⟨⟨Z188,Z3916,Z188,Z188⟩,(R u32 Z1193 32),(R u121 (R u106 Z2100 106) 121),(R u121 Z3028 121)⟩,⟨⟨Z513,Z3998,Z513,Z513⟩,(R u32 Z1511 32),(R u106 Z2373 106),Z3302⟩,⟨⟨Z717,Z4108,Z717,Z717⟩,(R u106 Z1753 106),(R Z2566 u58 58),Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3792,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),Z1957,(R Z2830 u56 56)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3935,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z547,Z4017,Z547,Z547⟩,Z1546,Z2398,Z3335⟩,⟨⟨(R (R Z827 u79 79) u96 96),Z4136,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,Z1796,(R (R Z2618 u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z440 65),Z3955,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 Z1358 27),(R u101 Z2304 101),Z3200⟩,⟨⟨(R u92 Z599 92),Z4040,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u27 Z1566 27),(R Z2434 u79 79),Z3437⟩,⟨⟨Z901,(R Z4157 u60 60),Z901,Z901⟩,(R (R Z1839 u44 44) u52 52),Z2676,Z3652⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,(R u21 Z1144 21),(R u120 Z2047 120),(R u57 Z2927 57)⟩,⟨⟨(R Z484 u42 42),(R Z3975 u79 79),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1449 21),Z2345,Z3242⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4088,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2482 u108 108),Z3500⟩,⟨Z943,(R u37 Z1879 37),(R u120 Z2692 120),Z3703⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
