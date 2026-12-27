import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138550545711156) (lf 286725) (lf 286725)) (lf 3288703013) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 86321394720901) (lf 16643981419) (lf 86321394720901) (lf 86321394720901)) (lf 837768498751226002) (lf 136904298930391) (lf 2056315)) (node (lf 119857237680274) (lf 1564735) (lf 140202833862863) (lf 3162411)) (node (lf 125905692598437) (lf 44535120437257) (lf 9076843046387410583718) (lf 136349106503696))) (node (node (node (lf 2483101701) (lf 16643981379) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 132505178579089) (lf 62129789829200)) (node (lf 44533509529617) (lf 846777897163456660) (lf 9224371956933029675162) (lf 68727731888189)) (node (lf 121506572230797) (lf 12685090993) (lf 123710025212121) (lf 3195205)) (node (lf 3154436103) (lf 1925327) (lf 1117024664621465768) (lf 131951865233436))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 14698569875) (lf 1007667)) (node (lf 12013756563) (lf 12685107355) (lf 15101305037) (lf 69827176546398)) (node (lf 270353) (lf 1630403) (lf 8634112179769926238370) (lf 3277139)) (node (lf 22542538801160) (lf 15906480325) (lf 68727060930605) (lf 1925283))) (node (node (node (lf 40134925950983) (lf 139653010145376) (lf 40134925950983) (lf 40134925950983)) (lf 132503030833321) (lf 51682885648454) (lf 17114800375)) (node (lf 810733704834072708) (lf 12685107357) (lf 69825498701911) (lf 3293443)) (node (lf 1351843) (lf 47833655336967) (lf 1062977070777794724) (lf 3187075)) (node (lf 385069) (lf 14027448519) (lf 8855504637150434525356) (lf 15771959336)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 62128917192777) (lf 140203773452495)) (node (node (lf 95118293049477) (lf 17046683755) (lf 95118293049477) (lf 95118293049477)) (lf 32988906012692) (lf 6376104027) (lf 8523833435)) (node (lf 1286173) (lf 516143) (lf 1144037465621479630) (lf 3309867)) (node (lf 125906229502117) (lf 43985364615176) (lf 136904835916005) (lf 10940022812))) (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 1080978823360118928) (lf 62129655382064)) (node (lf 7674638247921714299016) (lf 507942) (lf 68725718605853) (lf 68727664771132)) (node (lf 8117414157133615939732) (lf 855787295642878112) (lf 123710025179297) (lf 3211591)) (node (lf 96218610196615) (lf 1679437) (lf 909419) (lf 11275624488))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 14832787653) (lf 67076786634802)) (node (lf 29139004465171) (lf 16845856923) (lf 123709890863261) (lf 1148555360443678942)) (node (lf 6509830173) (lf 55530505183301) (lf 59380406698052) (lf 3318163)) (node (lf 101716705222823) (lf 15906480269) (lf 110016382146554406048989228) (lf 16912769148))) (node (node (node (lf 40134925950981) (lf 131956697071716) (lf 40134925950981) (lf 40134925950981)) (lf 16174686377) (lf 122610110881991) (lf 17114783959)) (node (lf 2214764553) (lf 139100906021021) (lf 8523620447) (lf 3211529)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 61029808136231) (lf 92368640737296)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 69826572574823) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 15301640259) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 1171471) (lf 139654083887216) (lf 1171471) (lf 1171471)) (lf 103916265447589) (lf 4501428942933745877018) (lf 16980599003)) (node (lf 33537319477269) (lf 17114325179) (lf 53332690051105) (lf 3309873)) (node (lf 8412526037914533249156) (lf 876635) (lf 136904835915945) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 15301640264) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 6107619411) (lf 1085498367919587536)) (node (lf 1204243) (lf 16711622825) (lf 68725718491165) (lf 139105000063196)) (node (lf 6375858209) (lf 104465954111648) (lf 1013431976714764448) (lf 3195211)) (node (lf 783718705347707014) (lf 6241755205) (lf 1958123) (lf 1335368))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 14832672917) (lf 2023603)) (node (lf 29139004465157) (lf 68723570860061) (lf 16980353181) (lf 1148553160883421374)) (node (lf 123705863938193) (lf 15369609413) (lf 130307766132933) (lf 3309933)) (node (lf 128104447385737) (lf 6376005711) (lf 132507057823949) (lf 11274838056))) (node (node (node (lf 4899282953) (lf 15435915366) (lf 4899282953) (lf 4899282953)) (lf 434227) (lf 9076798002144061571270) (lf 136905775456441)) (node (lf 262152) (lf 12684992669) (lf 69825364418639) (lf 3178789)) (node (lf 55528894308389) (lf 118211393151111) (lf 56631426072614) (lf 9664266256)) (node (lf 1925293) (lf 14966972559) (lf 69826572574767) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 1925187) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 123709085573265) (lf 62129856946257)) (node (lf 113261375774854) (lf 846777897163571364) (lf 16846151899) (lf 16846119099)) (node (lf 2213753419977885646860) (lf 12819341473) (lf 436900847076114464) (lf 3277117)) (node (lf 56628003282983) (lf 1794253) (lf 136905372803241) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 16107044936) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 1794259) (lf 1085498367650955440)) (node (lf 10403094675) (lf 4094124083) (lf 139103322218715) (lf 139104060407996)) (node (lf 51681207517198) (lf 581699) (lf 1859683) (lf 3342667)) (node (lf 22542605918217) (lf 14832771277) (lf 68727060930661) (lf 15301640227))) (node (node (node (lf 7305658333200028598407) (lf 15772418144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 120960373522580) (lf 1859795)) (node (lf 99516339626117) (lf 68723570745373) (lf 53332690034775) (lf 3195139)) (node (lf 303139) (lf 1630279) (lf 1062977070778040516) (lf 3285391)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 132507057627309) (lf 123156577386536))) (node (node (node (lf 79174032212100) (lf 138553901154406) (lf 79174032212100) (lf 79174032212100)) (lf 417811) (lf 9076798002144061472918) (lf 136905708339384)) (node (lf 102814874558611) (lf 139100905971885) (lf 123710025195735) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 1035941177349128326) (lf 131407143297191) (lf 126453501706256)) (node (lf 1532067) (lf 53331750412361) (lf 110621361578709332567638062) (lf 12080472116))))) (node (node (node (node (node (lf 548869) (lf 139650057355316) (lf 548869) (lf 548869)) (lf 4094042157) (lf 44535388905489) (lf 140203907735759)) (node (node (lf 95118293082253) (lf 16644923512) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 16711950553) (lf 8523849851)) (node (lf 119859250954395) (lf 516155) (lf 140202699612375) (lf 3195179)) (node (lf 99517145063557) (lf 43985364631620) (lf 9076870068535266164902) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 16644595832) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 132506252353681) (lf 62129789829168)) (node (lf 114910844559501) (lf 4161159206) (lf 1810525) (lf 68726792364093)) (node (lf 103914386137229) (lf 12685090977) (lf 123710025212113) (lf 3227973)) (node (lf 6912598055) (lf 1794243) (lf 1117024664621449384) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 14832836819) (lf 811091)) (node (lf 1220629) (lf 16845873339) (lf 16980386013) (lf 69827176546366)) (node (lf 794657) (lf 1728707) (lf 1876069) (lf 3178845)) (node (lf 26391030841352) (lf 13758931085) (lf 62129722466349) (lf 16107462768))) (node (node (node (lf 1140924421) (lf 126459138850916) (lf 1140924421) (lf 1140924421)) (lf 11879686289) (lf 6308946002) (lf 16712130791)) (node (lf 10134634630) (lf 16980091067) (lf 6510338135) (lf 3326211)) (node (lf 1368227) (lf 56629748359175) (lf 1892455) (lf 3219847)) (node (lf 483373) (lf 14966989007) (lf 9298240007368015970476) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 17047576702) (lf 112711552966797) (lf 112711552966797)) (lf 29140413874196) (lf 6241869907) (lf 8523833403)) (node (lf 18143888236565) (lf 8523341871) (lf 1144036915530088654) (lf 3326251)) (node (lf 125906229436549) (lf 630851) (lf 128108608659625) (lf 92369446043676))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1080987069898670224) (lf 132507192107185)) (node (lf 7674638256168252850316) (lf 12416622761) (lf 68725987057741) (lf 563017030879117372)) (node (lf 8117414157133615939724) (lf 104466222612656) (lf 123709622460577) (lf 3227975)) (node (lf 127005338443943) (lf 5436448837) (lf 876643) (lf 12080930868))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 62125695688721) (lf 14832836805) (lf 2056439)) (node (lf 1946329093) (lf 9224227824150620029082) (lf 139103322218653) (lf 1148555360443678910)) (node (lf 53328528777233) (lf 55530236715013) (lf 59380406698020) (lf 3309923)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 110016824881924623630434348) (lf 17046683683))) (node (node (node (lf 2751602697) (lf 136354743648356) (lf 2751602697) (lf 2751602697)) (lf 132503030800529) (lf 122610110881943) (lf 16577781975)) (node (lf 2147647496) (lf 12685058221) (lf 69825364451415) (lf 3244301)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 60480052543558) (lf 98965710602256)) (node (lf 1433773) (lf 16040714439) (lf 62129856897103) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 96216999387271) (lf 138555109113976) (lf 96216999387271) (lf 96216999387271)) (lf 103916265447573) (lf 14967087323) (lf 16980598971)) (node (lf 51129505521685) (lf 17114325167) (lf 53332689952801) (lf 3326257)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 136905372803301) (lf 10469572636))) (node (node (node (lf 11074117765) (lf 15435874376) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 5839151123) (lf 1085498367919587504)) (node (lf 3422724115) (lf 136351858458792) (lf 12839366271999406604316) (lf 139105000063164)) (node (lf 34087008157710) (lf 103366442483872) (lf 1013431976714698912) (lf 3244363)) (node (lf 1035923583015338118) (lf 7315497029) (lf 1925347) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126800) (lf 120960776290500) (lf 2056419)) (node (lf 10182836931262867980292) (lf 33538661785629) (lf 139103053652125) (lf 9408965512754617893054)) (node (lf 15100813469) (lf 13758931077) (lf 130307766132901) (lf 3342701)) (node (lf 128105521160329) (lf 7449747535) (lf 132507057823917) (lf 13087604776))) (node (node (node (lf 79791760605864921497911300) (lf 15772467302) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 8191327264458147414166) (lf 136905775325369)) (node (lf 2147647496) (lf 16980091053) (lf 6376054863) (lf 3227941)) (node (lf 55528088969221) (lf 127007486173319) (lf 60480052314150) (lf 117657408552976)) (node (lf 1433763) (lf 16040714383) (lf 69826438291535) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 1597547) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 132505178595473) (lf 62129856946225)) (node (lf 1187857) (lf 846777897163571348) (lf 14967070875) (lf 9372081034554964132026)) (node (lf 3394345040695296950284) (lf 12819308721) (lf 53332622934048) (lf 3326269)) (node (lf 2751782919) (lf 1925325) (lf 1117024664621465828) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 16643981384) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 1728659) (lf 1085497268139327664)) (node (lf 12013707411) (lf 8254890043) (lf 123709890977949) (lf 2089087)) (node (lf 1318945) (lf 680003) (lf 6913040483) (lf 3178833)) (node (lf 26940786663433) (lf 15906513101) (lf 62129722662989) (lf 15302156388))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 120960776175764) (lf 1859763)) (node (lf 10537312389) (lf 11658617006051033448476) (lf 69825498701915) (lf 3227907)) (node (lf 319523) (lf 47834058006599) (lf 1062977070778040484) (lf 3309935)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 139104127590605) (lf 125355600674856))) (node (node (node (lf 92368171745412) (lf 139653412798566) (lf 92368171745412) (lf 92368171745412)) (lf 12550840499) (lf 9076798001593970114710) (lf 136905708208312)) (node (lf 120407060603027) (lf 139100905971869) (lf 140202833862875) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 1035945575395639430) (lf 9076870068535266394310) (lf 9664552976)) (node (lf 1925307) (lf 62127843434569) (lf 110621361574202983892762670) (lf 15772057652))))) (node (node (node (node (node (lf 548883) (lf 589891) (lf 548883) (lf 548883)) (lf 7315267629) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 112710479126669) (lf 16912449643) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 136354476007638) (lf 8389615707)) (node (lf 981886983818403986) (lf 8523341883) (lf 140202699579599) (lf 3244331)) (node (lf 125906229469349) (lf 40136872591368) (lf 9076870067985174806694) (lf 139647641436176))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 1080987069898670284) (lf 508967238280806448)) (node (lf 6493974569610265067656) (lf 507954) (lf 68725987057755) (lf 68727664902236)) (node (lf 6936696433977169445004) (lf 12685025441) (lf 123710025212065) (lf 3293509)) (node (lf 6912532487) (lf 1925339) (lf 1925227) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 8781505959783715618958) (lf 14564352197) (lf 811059)) (node (lf 1946329107) (lf 12819325083) (lf 15101304989) (lf 69827176415294)) (node (lf 6509830161) (lf 1859779) (lf 59930162520101) (lf 3277149)) (node (lf 26391030824968) (lf 15906611405) (lf 68726792429645) (lf 16644333688))) (node (node (node (lf 2751537157) (lf 15301697636) (lf 2751537157) (lf 2751537157)) (lf 16174686381) (lf 5839142982) (lf 16712130775)) (node (lf 14362534034) (lf 103916399665309) (lf 69825498701903) (lf 3350935)) (node (lf 1466531) (lf 56630687948871) (lf 61029808365607) (lf 85771570872336)) (node (lf 385059) (lf 16040730831) (lf 9298226494919463764140) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (lf 3984766962290204639244) (lf 62127843385361) (lf 131407143362735)) (node (node (lf 918828891648401540) (lf 136355548954736) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988905898004) (lf 8255152219) (lf 8255135803)) (node (lf 33537051025429) (lf 1040447) (lf 1843297) (lf 3178801)) (node (lf 6641602578041397330052) (lf 876621) (lf 136905372803303) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 14362001480) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 1080987069898653840) (lf 132507192074417)) (node (lf 7674638256168252850312) (lf 16711622837) (lf 53332555702301) (lf 68726725247036)) (node (lf 8117414155484147122316) (lf 104466222612640) (lf 1013431976714764496) (lf 3342663)) (node (lf 127004935774343) (lf 6241787981) (lf 1007723) (lf 1335363))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 14832836757) (lf 2023651)) (node (lf 3557007381) (lf 1548349) (lf 16980353229) (lf 1148555360443547838)) (node (lf 6509830161) (lf 11953832472922519257092) (lf 55531914428452) (lf 3178861)) (node (lf 128104984289445) (lf 1695823) (lf 110016824868412175078228012) (lf 17046986878))) (node (node (node (lf 4899086345) (lf 138553766936676) (lf 4899086345) (lf 4899086345)) (lf 16174686353) (lf 119311441649815) (lf 2039929)) (node (lf 262164) (lf 12685058205) (lf 6376087639) (lf 3227925)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 60480052543526) (lf 9664225296)) (node (lf 1417379) (lf 13893165199) (lf 62129856897071) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 101553901350691461298487312) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 139654620758136) (lf 113809185431687) (lf 113809185431687)) (lf 101716973625493) (lf 16846135515) (lf 17114816731)) (node (lf 51131384602653) (lf 12819341497) (lf 53332555735073) (lf 3178813)) (node (lf 1368103) (lf 1695949) (lf 132506789388457) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 876616) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 12470404365078690807826) (lf 8892402629997261095088)) (node (lf 5570207763) (lf 1531963) (lf 12839492372788972978204) (lf 139104999932092)) (node (lf 51679194202126) (lf 1597507) (lf 1013431976446263456) (lf 3260747)) (node (lf 1384489) (lf 7315628109) (lf 2056427) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 120960776290452) (lf 2056403)) (node (lf 10537312403) (lf 68723570810925) (lf 9298167940976811278492) (lf 3162371)) (node (lf 15100813457) (lf 15369543813) (lf 128108474179749) (lf 3211631)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 139104396091597) (lf 11274879016))) (node (node (node (lf 92918464454791) (lf 131956831289446) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 9076798002144061571222) (lf 136904835801273)) (node (lf 1269787) (lf 16980091037) (lf 8523604055) (lf 3309861)) (node (lf 55528894341157) (lf 127008023044231) (lf 131407277777095) (lf 123154966773776)) (node (lf 1532079) (lf 8781650092566125265038) (lf 69826438291503) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 16107044931) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 132506252353741) (lf 62129856716849)) (node (lf 44531361898505) (lf 828761849185206420) (lf 14698569883) (lf 2072701)) (node (lf 88521223397525) (lf 12819308705) (lf 53332622835744) (lf 3350935)) (node (lf 6912548903) (lf 1695939) (lf 1080992019110461608) (lf 10469859356))) (node (node (node (lf 1105927) (lf 16912449608) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 14698602707) (lf 1007715)) (node (lf 10403111059) (lf 8254906427) (lf 16980353243) (lf 69827243532351)) (node (lf 270365) (lf 811075) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 26940786647049) (lf 14027432077) (lf 62129722662957) (lf 15436374118))) (node (node (node (lf 2751537159) (lf 136354475212896) (lf 2751537159) (lf 2751537159)) (lf 132503030849681) (lf 1761367) (lf 1728691)) (node (lf 12147990677) (lf 11658900734477227884572) (lf 6510338139) (lf 3252619)) (node (lf 417827) (lf 56630151028807) (lf 1044961022799544484) (lf 3342703)) (node (lf 8560118009301034123400) (lf 7449731087) (lf 139104127590573) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 16107044971) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 15101272279) (lf 1121531562716496056)) (node (lf 120409073885339) (lf 139100905906333) (lf 123710025162959) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 40136939708425) (lf 9076870068535266394278) (lf 15771762704)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 140203907735783) (lf 131953475846196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 53331750395921) (lf 132507191861423)) (node (node (lf 112711552868493) (lf 16913358972) (lf 112711552868493) (lf 112711552868493)) (lf 32988906012708) (lf 1794139) (lf 8389615675)) (node (lf 119859250946194) (lf 8523341883) (lf 1008928926708973774) (lf 3260715)) (node (lf 125905424130181) (lf 43985364631560) (lf 132506789404901) (lf 10469269532))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 1008921229322190992) (lf 62129789599792)) (node (lf 7674566190327676371080) (lf 409638) (lf 53332555816989) (lf 68727664902204)) (node (lf 8117288054694580748428) (lf 12416589985) (lf 123710025179345) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 893035) (lf 139648446742556))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 14564352149) (lf 679987)) (node (lf 3556941843) (lf 12550824091) (lf 139103322218701) (lf 69826371108926)) (node (lf 2214830097) (lf 1613893) (lf 59930162274341) (lf 3342685)) (node (lf 97318121824421) (lf 14832738445) (lf 68726792429613) (lf 16912449571))) (node (node (node (lf 4899020805) (lf 15772450916) (lf 4899020805) (lf 4899020805)) (lf 11879653521) (lf 6308945990) (lf 17114783975)) (node (lf 14362534022) (lf 139100906021045) (lf 6510338127) (lf 3178761)) (node (lf 1859747) (lf 56630687883271) (lf 56631493189671) (lf 10939924496)) (node (lf 483375) (lf 14027448463) (lf 1957999) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 62128917192721) (lf 140203773255855)) (node (node (lf 918828892453707908) (lf 138554572243056) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517816152213) (lf 6376087635) (lf 17114833147)) (node (lf 51129237069845) (lf 8523341871) (lf 53332690051153) (lf 3211569)) (node (lf 8412490009117514285188) (lf 647235) (lf 132506789404841) (lf 10469531676))) (node (node (node (lf 11074084997) (lf 15033172040) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 1728595) (lf 132507057856721)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 68725987057693) (lf 139104127525053)) (node (lf 8117414157133615890572) (lf 104466222547104) (lf 8302034753247350751392) (lf 3162443)) (node (lf 127005338427527) (lf 7315529805) (lf 1941739) (lf 1597603))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 14564237461) (lf 2023635)) (node (lf 3556941829) (lf 68723570860085) (lf 14832738461) (lf 1148555359906676926)) (node (lf 10805813393) (lf 11953940561512599404548) (lf 59380406452260) (lf 3195245)) (node (lf 128105521160357) (lf 5436465223) (lf 139104396091621) (lf 98967321215016))) (node (node (node (lf 40134926016521) (lf 139653278580836) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 135804250415255) (lf 136905775456473)) (node (lf 163848) (lf 16980091061) (lf 8523604059) (lf 3277077)) (node (lf 29139809902597) (lf 127008023109831) (lf 495452590436827174) (lf 13087408144)) (node (lf 1532077) (lf 16040845519) (lf 69826572574799) (lf 12080185396)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 132506252353743) (lf 1974385)) (node (node (lf 113811198713999) (lf 139654889193596) (lf 113811198713999) (lf 113811198713999)) (lf 103915996881045) (lf 14832853147) (lf 17114816699)) (node (lf 51131384569877) (lf 12819341489) (lf 53332622934096) (lf 3244349)) (node (lf 3154452519) (lf 1679555) (lf 136904835899561) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 1925192) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 1761491) (lf 1085498367919390896)) (node (lf 10134659219) (lf 4228358203) (lf 15101305051) (lf 1139548160517701820)) (node (lf 51681207517210) (lf 565315) (lf 1013430876934635680) (lf 3293515)) (node (lf 26940786663461) (lf 14027432133) (lf 1941613) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 15033262176) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 118761350267028) (lf 2056371)) (node (lf 12147925139) (lf 68723570810909) (lf 1826911) (lf 3187075)) (node (lf 123156108116112) (lf 1026932878448541828) (lf 130307497435301) (lf 3244399)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 139104396091565) (lf 117659019165736))) (node (node (node (lf 92918464454789) (lf 136354877866086) (lf 92918464454789) (lf 92918464454789)) (lf 483379) (lf 9076770979996205891734) (lf 136905708339416)) (node (lf 6107144219) (lf 103915996946589) (lf 8523604047) (lf 3326245)) (node (lf 55528894275589) (lf 963883583311200390) (lf 128108608413863) (lf 125353990062096)) (node (lf 1925295) (lf 1712209) (lf 110620845065368920025317422) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 16107724912) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 123709085556881) (lf 62129722499121)) (node (lf 44531361882121) (lf 846776247694688404) (lf 16846119067) (lf 68727732019293)) (node (lf 86322065875085) (lf 12819243169) (lf 53332488618016) (lf 3178821)) (node (lf 56627600613383) (lf 1794255) (lf 1117020816129425576) (lf 15771861020))) (node (node (node (lf 2617319431) (lf 17046683720) (lf 2617319431) (lf 2617319431)) (lf 12819226767) (lf 14430134419) (lf 1007699)) (node (lf 12013723795) (lf 12819341499) (lf 14832853149) (lf 69826438225983)) (node (lf 6509830173) (lf 1614019) (lf 15504023779) (lf 3293521)) (node (lf 26391030841380) (lf 14832738501) (lf 68727060930637) (lf 1335403))) (node (node (node (lf 4899020807) (lf 138553498501216) (lf 4899020807) (lf 4899020807)) (lf 11879686313) (lf 52232641470535) (lf 1126035161941164210)) (node (lf 12147925125) (lf 12685107381) (lf 53332690001999) (lf 3260675)) (node (lf 811043) (lf 56630687899719) (lf 1062975421309026468) (lf 3252619)) (node (lf 8560118009301034107016) (lf 4058707078566841466894) (lf 130307497500845) (lf 11275165736))) (node (node (node (lf 9887797121270329483268) (lf 16108052592) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 16711885015) (lf 136904768684216)) (node (lf 102265051635858) (lf 9298010295745849426076) (lf 140202833862871) (lf 3326247)) (node (lf 99517413531813) (lf 44535120453641) (lf 8781695141208057757862) (lf 131951059927056)) (node (lf 1417261) (lf 53331750395977) (lf 132507192058063) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b1244cc35f08c1 0x2276186889b8d06 0x227e188831303f9 0x232450c63f0d89) (w 0x138c23348a38786 0x19a42828470914b 0x15c432282a6914f 0x22ae1af84669153)) (q (w 0x4b2456c4e91139 0xa8a457c3c3077e 0x5ec0f4830b032e 0x1b5c36e86f10e0a) (w 0x22c600386d50db6 0x2a2459c5e90d85 0x22d61d3808f012a 0x22de32786550d91))) (q (q (w 0x11542e7803906ad 0x10e434886b108a6 0x47405c80fe9173 0x4bc16081068173) (w 0x1b407848bb824e 0x22fe32082a4917b 0x191c23148c18d8a 0x1ac432a84549187)) (q (w 0x231e13882a4918b 0x11d2464c68f0d61 0x1a0c35448cb8cd2 0x11cc3278478919b) (w 0x11e6066828888e7 0x1ff440085cf0fe9 0x234632586b0919f 0x1ad2469c53b0ad5)))) (q (q (q (w 0x198441f48d58d1e 0x1d8c39848d78cf6 0x236e17788d491b3 0x118446ec63f0d81) (w 0x238634786b291bf 0x5fc0c2886703f9 0x194414d48e382c2 0x239e12f81fc91cb)) (q (w 0xa2a474c2690665 0x199442848eb84e2 0x173c35c48ed8cc2 0x23c632b86b291df) (w 0xe4c38487490e6d 0x199433d48f383d2 0x35c13e829a91eb 0x23e606b801a91ef))) (q (q (w 0xf661ec83dd11bd 0x1ad21eec2690655 0xb3435a48df85de 0x46608d81190946) (w 0x46e0f486e50e15 0xcaa385c43708a9 0x23ee177817f113e 0x1ad247ec6450a99)) (q (w 0x1a4c0fe48ff85f6 0x240e26884549203 0x6a482c20f03f9 0x19e2411c7c51046) (w 0x9a40ef49078cc2 0x5840b181da9213 0x24362db86b89217 0x14b2487c6890d89))))) (q (q (q (q (w 0x1c240f44911898e 0x244e330867a8e13 0x128248ac4c311a9 0x118a220c44101f6) (w 0xb5c35449179142 0x9c41444919895e 0x24760b8828c9237 0x11d247cc0df11f1)) (q (w 0x5c4143491f886e 0x248e34c865e9243 0x1aa2492c2d7050d 0x138423049278c82) (w 0x24ae204851c9253 0x23661c988d90ea9 0xd1c1c1492d8bee 0x24c613882a2925f))) (q (q (w 0x1b6a499c68f0d91 0x24d600387050ebe 0x15642ae82190bc5 0x24e617c81fc926f) (w 0x116249dc171037d 0xb9c49c493d8946 0x24fe2dc86289273 0xa1a4a0c4090705)) (q (w 0x18f42a5494384e2 0x251e09d80ac928b 0x7f24a4c085014d 0x1532174c2e905fa) (w 0x13a428e42fd82e2 0x1b8e37286e29297 0x197a372c6190d81 0xb34197494d8d22)))) (q (q (q (w 0x2546204851e929f 0x18cc1f085d9074d 0x18c24a9c3410c72 0x6c24aac6390426) (w 0x1b4411d89578562 0xd0433c837707d2 0x19da4acc05702c6 0x198c4ac895b88fe)) (q (w 0x6c24acc5790aee 0x7f20e4c2330392 0x58c4ab495d8d2e 0x257e204838692af) (w 0x1f5c425896180e2 0x255c11981ab0c72 0xd041bb882d07c2 0x15dc2bc805706b2))) (q (q (w 0x258e038838692af 0x119a4b2c35912c1 0x9c4153496789c2 0x1fbc4b287ce92d3) (w 0x259c448496592d2 0xddc1f0863912d7 0xab40d8823312ca 0x6540b183590682)) (q (w 0x255c2bb857900ae 0x15dc331895b0562 0x15dc331867912b2 0x1b7436d80068af3) (w 0x1b7621386308db7 0x255e11d8233065d 0x18cc31c83bb0bc9 0x25961fb863892b3)))))) (q (q (q (q (q (w 0x248a4b6c06b01e1 0x1c41c24923887a 0x25c61d986a492df 0x2ba4b9c1ab03f9) (w 0x24d40f4497584ce 0x25de2db86a4926b 0x25e60b483470ab9 0x9fe34b827f0cbd)) (q (w 0xa8a382c70503d1 0x18f42a4497b8c8a 0x1cce399839292fb 0x1ab24bfc2df03f9) (w 0xbc03d49818b72 0x261610a829a9307 0x1dc24c3c0c10501 0x1da24c4c409081e))) (q (q (w 0x1a4c5c07100da 0xaa236ac6d70daa 0x52428d46d7861a 0x25762da895c931b) (w 0x3c24c7c06b0ee5 0x30c07649918286 0x265634786ca9327 0xaa20e4c1630391)) (q (w 0xd041bb49978602 0x266606780f286ef 0x1f524cdc06701e5 0x187428e499d9256) (w 0x119432382a6933f 0x268e1aa855c9343 0x7024d2c07101e1 0xd1c4a049a782e2)))) (q (q (q (w 0x26ae04180aa9353 0xa224d6c9270511 0xa224d7c65f04de 0x9c44d8c0cd05ae) (w 0x26d634189189367 0x3ca4dbc35508b5 0x1c44d349b980e2 0x1f5c27087e89377)) (q (w 0x2941de8424937b 0x10ec48149bf815a 0x270e2dc86a49383 0x271616482c70cbd) (w 0x271e2e082d50d4d 0x145a4bfc2eb12fd 0x17c436049c9895e 0x120c4d088409397))) (q (q (w 0x15e40ca867706b2 0x198c4ad86630aee 0x198c33b45778aee 0x273e2418676939b) (w 0x156a4e8c0710385 0x116a4e9c55d0782 0x10dc22b49d5868e 0x2766322854a93af)) (q (w 0xeec31949db8516 0x11fc33e49dd8c72 0x2786241867a93bf 0x278e1af84f508cd) (w 0x11944f2c6430ad5 0xcb412c897e93cf 0x120c33f49e98662 0x1acc2a9829893d7))))) (q (q (q (q (w 0x19fc33d864b0ca2 0xccc131889e93db 0x120447a49ef865a 0x195c107829891eb) (w 0xe1a4f8c2130d66 0x17a436049f3881a 0x162429f858093eb 0x20c09749f78cc6)) (q (w 0x27ee30581fc93f3 0xbfa4fec4fd08e1 0x275a17fc33102a6 0x10dc23b49ff88fa) (w 0x1c403587709403 0xbbc443897e9407 0xb8417881fc940b 0x281e1a3855e85c3))) (q (q (w 0x1c82504c53b0ad9 0x282e39e87218ec6 0x7bc13d818f0531 0x283e0a98332941b) (w 0x184a508c1690541 0x17d44794a1387d6 0x190c2b845f58be6 0x23e61a088f8942b)) (q (w 0x17a450bc19d0ae5 0x286e27a889c9433 0x1dca50ec25b0661 0x1a0c3604a1f8846) (w 0x105c27e85349443 0x13e425d85309447 0x289e2dc86a6944b 0x225a514c3590b09)))) (q (q (q (w 0x28b64278a2b89ea 0xe22517c4a308b5 0x195c14d4a31881a 0x6541ac85809467) (w 0x28de50a8464946b 0x247a51cc4c30d71 0xbc150491f88fa 0x173c3594a3b805a)) (q (w 0x28fe27a889a947b 0x2906425835f1071 0x1602482c2351209 0x9ec4824a438096) (w 0x2416199829b0542 0x1b2a522c5e91441 0x199c2c28a478ca6 0x292e32d82989493))) (q (q (w 0x2922526c3470711 0x196c14e4a4f8c16 0x294e335858494a3 0x1a52ac2390d95) (w 0x199c2be46e38dc6 0xcc4120863694af 0x1a0c3524a5984b6 0x161c335858094b7)) (q (w 0x1bc1c44a5d8a7e 0xb34180832c94bf 0x2244127878494c3 0x29961af846494c7) (w 0x232a4c2c9850539 0x17a431148cb89fe 0x28461668a1094cf 0x4ba534c40d0c51))))))) (q (q (q (q (q (q (w 0x149c3644a6b8066 0x29be29d857094db 0x25743654a7186be 0x20e4127877094e7) (w 0x39c00880e494eb 0x39e261845481cb 0x29de17982e303f9 0x1b0a53cc53f0af5)) (q (w 0x18144ae4a7b8d06 0x1b3253ec6d10d9a 0x190434082a50602 0xbac132833294ff) (w 0x1ac4329855e9503 0x195c2d786b29507 0xbbc196829b120a 0x1b3c32586d0920b))) (q (q (w 0xcc10b818e8d9f 0x228e01a88a28da3 0xa02368c1610da1 0x16d434d428182ca) (w 0x18562d886148d37 0xde2308c5b10c21 0xd142a043798682 0xd5e19f83568a83)) (q (w 0x6ca0d8c1630361 0xd041bd41b382c6 0x184e2d8861286f7 0x178a2f0c5af0bc1) (w 0x16bc2f245e38b5e 0x63e0b0818e8bcb 0x6420c6c1610319 0x5840c9419182c2)))) (q (q (q (w 0x256e332895a8327 0x277a163c2c7130d 0x16c450949878cca 0x17362d385cc93bf) (w 0x17222e5c5a70b95 0x56c0d345c98b4e 0x10d619d8434834f 0xda21a7c337069d)) (q (w 0xce41b643698672 0xdae19c836a86db 0x17e20bcc15902f1 0xcdc1a645f98b52) (w 0x17ee2d485fa869b 0x14f22fbc5a90bed 0x5640bd453d8b56 0x5f60ac817c82f7))) (q (q (w 0x254a4f8c2f913e1 0x7e4506495383e2 0x22e61d188b8941b 0x26321ecc4f107b1) (w 0x16a42fa4a13895e 0x23ee0b088fa8beb 0x22c245ac0151169 0x1b8400348b182b2)) (q (w 0x1b6636c80068dc3 0x7a2003c6df000d 0x1c0c0f446df8e02 0x7a638381e88e03) (w 0xe4a381c72f0725 0x1cd41c947078e62 0x1cc639b83928e5f 0x10d21c9c7390725))))) (q (q (q (q (w 0x1d2c29e44358e82 0x1b7e3b086de8a7b 0x1d3a381c7610e05 0x1d8c36c47358ec6) (w 0x1c063b187008db3 0x1bb2383c7630e0d 0x1d7c37946ed8ebe 0x1bee3af86fa8de7)) (q (w 0x1caa391c75f0e45 0x1d64003472b8ebe 0x7a63ac81e8800f 0x1c92397c7590e5d) (w 0x1d2439f47258e92 0x1b863a486e08e6f 0x1bda398c7490e61 0x1c7437f46f78e3a))) (q (q (w 0x1c6e38e871a8dff 0x6a389c71d0e25 0xd0c00d439d873a 0xcfe19f801a8687) (w 0x6a38ec81b0035 0xd0400d4335866a 0xd161a2801a8683 0x6a1cbc3970035)) (q (w 0x1f4c00d43a38746 0x1cfe409801a8e73 0x6a3a0c8070035 0x20ac00d4749904e) (w 0x1d3e40f801a8e97 0x6a3acc80b0035 0x203c00d475f902e 0x1d8e3f6801a8ec3)))) (q (q (q (w 0x6a3b7c76f0035 0x641d3401b8f22 0x1e463d783a68033 0xe9a007c00f074d) (w 0x1f043c84015802a 0x15060b38540874f 0x1c72163c165058d 0x1eb419a471d8f7e)) (q (w 0xd160b38344866b 0x1ce229ec15f0a79 0x1eec39f47398f52 0x1e463d887408e7f) (w 0x1d2a3a4c7c90e91 0x1f0c3a7474b8f9a 0x1d663da87588e9f 0x1d823afc7bd0ebd))) (q (q (w 0x1eac3b147618f6e 0x1d9e3b3876e8ec7 0x22e200dc7890035 0xaac47d476f8732) (w 0x1f4e00488b48f5f 0x157a3f6c17113b5 0x5c42a748078b6e 0x5c447e82869017)) (q (w 0x9d41398934901f 0xa34144816f1027 0x5400c8822902f 0xa1a40dc883001e) (w 0x140400a481f93b2 0x87435a482789f6 0x195445ac5e11057 0x231422a845b0782)))))) (q (q (q (q (q (w 0xc3446348b98986 0x8141d988f291f7 0x27662a5854d0b4e 0x276e3f7835f0fed) (w 0x2a162c785fd0c65 0x119c21983610db5 0x13b43984a8788c6 0x17a43fb4a8989e6)) (q (w 0x60c14e4a8b8ffa 0x22d645a86b0951b 0x1404547c4170a59 0x114c1e088b49523) (w 0x2a4e26188c90d1e 0x2a56127806b0389 0x248254bc34708b1 0xa9254cca270c82))) (q (q (w 0x8fc0524a9b84de 0xdc14c4a9d846a 0x2836506827b153f 0xcb44f8823503fa) (w 0xd32550c9050666 0x152438181730e3e 0x18f43524aa38a96 0x10241c44aa58a96)) (q (w 0x2aa6202851e954f 0xf14555c2190bc1 0x1acc35a8299155b 0x2402557c64b0ca2) (w 0x240635c86b50426 0x2ac6332847f0cf5 0x2ace0cc819f1269 0x2a8255ac68f0d99)))) (q (q (q (w 0x8640c74aa185de 0x195c14c829b006e 0xa6a55bc6b90d6a 0x7f2506c27b141a) (w 0x2ba131c26304b2 0xc041944ab980b6 0x243e26d890e9577 0x2af61fe84050725)) (q (w 0x1ada55fc6890d81 0x21414f85e10cae 0x2b0609786d10106 0xaa2561c65508ed) (w 0x136c55f4ac58376 0x46a55fc61d157a 0x187455e86c30d16 0x32c0794ac7921e))) (q (q (w 0x2b2e0ce8a089593 0x1b22566c4dd0a35 0x146c567c5e709ae 0x1ad42db84a30c46) (w 0x2b46334868f11c2 0x1ad2569c30d1181 0x9dc49a4ad58d02 0x2ae655c80f0926b)) (q (w 0x2b5e31386bf0a39 0x2b662d385a90c45 0x2b6e0ad8159037d 0x1f1444182630f01) (w 0x2b7e54d829e95bb 0x1d442e64ae18186 0x17437145cd8e62 0x17bc1c94ae380ca))))) (q (q (q (q (w 0x46c13b82a495cb 0x7140e1816d032e 0x2ba613c82a495cf 0x2b8e5748ae315cd) (w 0x2ad2573c4db0a35 0x128c4864aeb8cd2 0x1782576c51f0c52 0x140c40d4aef878a)) (q (w 0x2bce32382a495e3 0x228a57ac6930d69 0x4bc22c8ac1043e 0x2bde26880dd0d6e) (w 0x37409786d1053d 0x3745604af989a2 0x2b063b9879509a2 0x2bde57c865715ed))) (q (q (w 0x280a377c0070ddd 0x10dc0da8af7029e 0x185c07880710f26 0x2b9e2538ae695ef) (w 0x3b406286e3157a 0x20fa57cc05d00ca 0xf0c0474afb80e2 0x3c41868afa95fb)) (q (w 0x4dc087851a95ff 0x3c2087c4e901da 0x2bfc0878afb95f6 0x153a57bcaf7021f) (w 0x5cc1a64aff869a 0x2bda580c5490a96 0x2b460a18ad10286 0x3b257bc03b06ad)))) (q (q (q (w 0x6742b84b03818a 0xc3427486c6960b 0x35c06f8334960f 0x2b0457c80f09613) (w 0x2b6c30b81b5081e 0xe4a560c80915b2 0xed41ed848915c6 0x1474314862715ae)) (q (w 0x2b5e56c8adb0a3e 0x1dcc0a7810f0f29 0x214456b840f1582 0x43e42188090286) (w 0xc0457184dd1579 0x146c2f384d70d9e 0x1ad42db84a30c46 0x43c34788e115da))) (q (q (w 0x202456c8adb0286 0x1c4416410f9086 0x43e568810e9583 0x2b4626880dd08a9) (w 0x206a56bc3c50d69 0x238435a83c5097a 0x3143704ae38d1e 0x14ec2f4856a95db)) (q (w 0x7142a3862895f3 0x2c2e03884090712 0xa8a087c2ef021d 0x66c1534b0d8c82) (w 0x3c00a874a961f 0x16dc3104b119116 0x2c5604180a49627 0x188258bc3070d89)))))))) (q (q (q (q (q (q (q (w 0x1ee258cc5a70b52 0x1ee60ac815f0a96 0x2b1c36082bd0235 0xaf628e861d157e) (w 0x147c1a380c31279 0x1c4204838901e6 0x128c46a883e957f 0x3c258dc51f158f)) (q (w 0x20fc55a8301158a 0x135c563851a958b 0x2b2c43d4ac5958a 0x2b14334866b10de) (w 0xaf2562cb1b0c3a 0x267c58342bd89d2 0x10dc55f8ac509d2 0x2b1618082a4933f))) (q (q (w 0x14ec4228667156a 0x1ccc3918b010c8a 0xff420284d709ba 0x16dc28f851b0812) (w 0x214446a88e10946 0x20244238843057a 0x9240a1899f0f66 0x43e177810f049a)) (q (w 0x209415ec5b90a91 0x267e19b833d1022 0x169c2d686a71109 0x2c6e3418a26958f) (w 0x1b7c38ac71505b5 0x46c55e4b1d8576 0x1a9428f86850576 0xf6c28e4b1f8d5a)))) (q (q (q (w 0x2b6455e83930c4e 0x18f43428aa29643 0x2c8e06184549547 0x10dc0a18abf1079) (w 0x1a942d68b1c964b 0xc041974b1d8d5a 0xf0c01a8356964f 0x2ca606e812f08b2)) (q (w 0x2c7c595c5ad0d49 0x14ec4a585fa963f 0x1c1c38f87551602 0x18842d483db0e06) (w 0x2afc2dc82490a3a 0x53c53a494b886e 0x1e4c596c4371652 0x185c5518a27059a))) (q (q (w 0x2cb2597c3fd0b72 0x2cbc563879d059a 0x12ac4a5899f0c2e 0x2c7c25184af094a) (w 0x93459285b90f72 0x50c55f899f0492 0x187c28f47b9886e 0x2afc418494b963e)) (q (w 0x43c3dc8abf8286 0x2c2c41e47b9886e 0x1941a64b1f90da 0x226a592c1c50a9e) (w 0x2cb62fd811b056e 0x5b459681e705b5 0x1d54580853b164a 0x1c0c383871b0e3e))))) (q (q (q (q (w 0x12bc28a850f1642 0x2a8c51386a5094a 0x18a431183fd080a 0x2b6456d85b91616) (w 0x143e13b864883cf 0xb4438dc6870d51 0x2c2e33486d29547 0x1ee458f81e7157d)) (q (w 0x43c4cf8283086e 0x252c0a48b1c8f73 0xa7c32e8b289297 0x53c55fc12f0da2) (w 0x12bc3ca80dd05da 0x9343b9894b0946 0x6d4141824f0492 0x79c42185b90f66))) (q (q (w 0x267c3dc8843109e 0x15b2087c10f0506 0x2a9a0f3c5ed0332 0x8a436147b380e2) (w 0x8a436347b9844e 0x179c31b494b844e 0x175c44f8aea963f 0x30c0794b2191c2)) (q (w 0x2cb602e80f0964b 0x94c2e587350e1d 0x172a597c205075e 0x2cc62d387030e9a) (w 0x2c343dc4b33840a 0x1c32586c227044a 0x153a59ac2530dbe 0x1c0c39d4b37804e)))) (q (q (q (w 0x21f440e84131673 0x2cf618282a29677 0x1c84383833d1601 0xa8a59fc4130e7a) (w 0x153c5a0c645036e 0x8142e54b438a92 0x2cf613b8b3c8b97 0x9c1a686e30e4d)) (q (w 0x6ec1534b45866e 0x2c043228b4781e2 0x1cf439087350b96 0xcdc4b745cb8826) (w 0x26942e547218672 0xc0457545cb87a2 0xebc1ff8b43107e 0x172e26b85cb0756))) (q (q (w 0x1ec441b8b21107d 0x172c04d840b14ea 0x135c28f82ef09d2 0x16ac2a545cb8a36) (w 0x50c08785ca8e6b 0x2c064d2883c8b97 0xe4a2e5c1430b96 0x8941544b218e26)) (q (w 0x89c1514b43844e 0x2cae2d38b2a9693 0x2d2e0ad81590381 0x2d362e382030d59) (w 0x104c39084dd0e0d 0x1a1c39b86a50b8a 0x94c59a870f0e22 0x147c1e88b4d1656)))))) (q (q (q (q (q (w 0x1cec4d28412969f 0x17f431b473b8e06 0x15bc2a488150b6e 0xcdc19e881d1052) (w 0x137439d456f8672 0xfdc2b783d11656 0x25f4352473b8a3e 0x1cea5a8c5c50756)) (q (w 0x91c5a78229044a 0x1cee0a1851f16a2 0x1c41a687250e21 0x7945a5854d04a6) (w 0x1cec000815902be 0x50c28f8b51169a 0x79650584128003 0x34a2a2c5450c91))) (q (q (w 0x25b400046ef8dde 0x172c087814309d2 0x172e0a1851a8003 0x14ec2a540018002) (w 0x1cee1ed856a8e23 0xbb43d24a0b87aa 0x2cbc2a54b4b85de 0x2d1c5a181bd0c8a)) (q (w 0xeac1a64b2f81e2 0x2d3e2fe8638969b 0x2cda5a9c53b0a91 0xbbc4704b3782e6) (w 0xec41da854e96ab 0x1d1406284b496af 0x2d66399872f0db6 0x14725adc1bd01e1)))) (q (q (q (w 0x195c35a4b2f965e 0x2d7e1778b5d853e 0x43c274896d165d 0xbbc4864b2f8286) (w 0xcdc19e88250a92 0x2cce1da8b3296c3 0x2d8e2d685a90d81 0x2d9644288db1111)) (q (w 0x15325b3c5fd0d9d 0x191413c8071168a 0x2cb45a380f101da 0x50c5ad8b4796ae) (w 0x236c3e54b5b8002 0x42518b5b0f8e 0x10dc22c47c7965e 0x14741e986c08f97))) (q (q (w 0x169c39a4b2f89ca 0x171c10186a68e6b 0x2da6390880496b7 0x153421b80dd152d) (w 0x5660ac815f0f0e 0x1a9a0afc69f0a89 0xfe41c3454592fa 0x6f60de89908d3f)) (q (w 0xe223c3c03b067d 0x5645a34b6b8816 0x2d6a0acc4a3095e 0x5625a3c5c7128a) (w 0x43e381bd0286 0x56628a80f08003 0x6f607880711061 0x6f23e3c5d7031d))))) (q (q (q (q (w 0x600081bd8286 0x1cfa5adc0250381 0x2db60078019002a 0x7125b7c5c90d49) (w 0xa9a5b8c17300ca 0x37c3a44b738372 0x2dde0b481c496eb 0x281617787c91409)) (q (w 0x10dc3b8814f1651 0x1c4035879305da 0x12bc2518b7981e2 0x1ccc56a8b2e96f7) (w 0xbbc46a8835107e 0x1c436d8ad5907a 0xdb25becb61165a 0xd1c1c4838507f2))) (q (q (w 0x30c0ce87cb15aa 0x1ca45be80f30386 0x2c0c5b086db0db2 0x2dec5bc84a7095a) (w 0x45968adb16e2 0x37422c4ad58946 0x50c56a4adb886e 0x1e1e0b0878695ab)) (q (w 0x17da581c1690a9d 0xeac0f24b618eae 0x2c7c2b741e5969a 0x1db42a6826d0372) (w 0x1cf42db8707067a 0x7942098b3f1676 0x1522209c3f700d6 0x1b0a2b7c5a70b56)))) (q (q (q (w 0x19145b9473d8d16 0x104c1d785490a9e 0x3c403581e50ade 0xf445b884e909ba) (w 0x43c4d2851f0a36 0x1352000cad50002 0x24ca087c457077e 0x175c47041e58c06)) (q (w 0x256ac2f90827 0x13a428d40018286 0x1cc43a885c8963f 0x17de3ae85f69677) (w 0x1b2a000c0010379 0x543ac41bd913e 0x2cfe4248019001e 0x45a6cac101e1))) (q (q (w 0xfe428e40018286 0x2dee038838896f3 0x10dc23d4b7d868e 0x2e061a3838496ff) (w 0x29ca53ec89f14f9 0x29ce132825b113e 0xe125c1c65508a5 0x14ec2a64b858696)) (q (w 0x2e26266881a970f 0xd5a5c5c19d0381 0x2e3622a8457077e 0x1aca5c7c00b01ae) (w 0x6741544b918d26 0x24e42eb86b29727 0x1540714b9583fa 0x146a5cbc47508e2))))))) (q (q (q (q (q (q (w 0x3c1ab4b99895e 0x115422b83bf1737 0x1b24329857c973b 0x15ea5cfc58d0bfa) (w 0x17f42bc86c90ca6 0x1cc25cfc58d173e 0x2c425d0c4e509b6 0x1152588c88b0032)) (q (w 0x14725d1c43708fe 0x7f25d2c40909ae 0x14725d3c26504b6 0x1b244454ba98816) (w 0x58414c4bab8b6a 0x16c45d54bad82ca 0x2b5656a889e9757 0x20fa5d7c6570539))) (q (q (w 0x37c00d4bb19256 0xbb41504bb381ba 0x1e241768bac976b 0x6400a874e976f) (w 0x35c5d94bb990fe 0x5944a683a69767 0x6c24a6c3450682 0x2eee2c0857b047a)) (q (w 0x1b5a2a0c5b30a81 0x103c3144bbd833a 0x2a7e54f829a977f 0x24cc5e0c2410c21) (w 0x2b5c4704bc395d6 0x10fe21f834295af 0x1b2a5e2c085025d 0x13344644bc78c0a)))) (q (q (q (w 0xd1c5c34bc98baa 0x2f3633086769797 0xa625e7c451053d 0x19443598a9f0f8e) (w 0x254441647c78c96 0x1b45b54a9f9096 0xe0c1ea851c96d7 0x17c0784bd187f2)) (q (w 0x56c0ae82a697a7 0x57606e829e82b7 0x152239dc35d0e75 0xd5a5eac3490b8a) (w 0xcdc1c14bd78782 0xd741c14bd98672 0x282e505851c97b7 0xa9a5eec05b03b1))) (q (q (w 0x2f7e38486e1034a 0x2f861e983cf0ad5 0x1d542fc4a0b9416 0x2f96166854497c7) (w 0xce419b83831009 0x2fa6273851c97cf 0x5e25f5c50308e1 0x18fc3544bed8412)) (q (w 0x15de2bb857c97df 0xde25f8c6610af6 0x2fd62ba8bf387d6 0x12dc05b800f0681) (w 0x15422984570982 0x2fe605e810697ef 0x2ea25fdc4e30a35 0x155c22c4ba9829a))))) (q (q (q (q (w 0x2b4015808e97fb 0x16e4311402b8156 0x3006261845a97ff 0x22d2601c5cf0d61) (w 0x16e42a24c058aa2 0x199c2fe8a72980f 0x302e5fa86c89813 0x290a606c5c50d55)) (q (w 0x174431d4a438092 0x30462db8548981f 0x29dc195862b11c1 0x1cca609c9950c0a) (w 0x103c28f4c1586b6 0x11d41f48378982f 0xd742b54c1988ee 0x227c1964c1b8bd6))) (q (q (w 0x1f1c5574c1d9502 0xec2aa818e8f8f 0x30861ac857a983f 0x308e14e8985031d) (w 0x2262612c43908b1 0x6242ad4a15942a 0x198c33c4c278ba6 0x30ae2dc8a5a9853)) (q (w 0x198c616c58d0cf1 0x15ec2bc857c985f 0x30c6271851c8af3 0x19e2619c53f0ab5) (w 0x14fc2ac4c358b26 0x35c39c4c378b12 0x2b546094c3981be 0x16dc1fb86369877)))) (q (q (q (w 0xbd426888d4987b 0x162429f8578987f 0x162433c4c418cc6 0x17bc3604c438cc6) (w 0x311e5438732988b 0xd6c1ecc3d907bd 0x234461a43df8bde 0x98c19948d18b9e)) (q (w 0x14ec15e4c49829e 0x63c51d80a89897 0x2c841284a3b847e 0x31361af83869643) (w 0x1c2a627c6611569 0x1b45184c5188fa 0x314e24189129463 0x315625284d90a35))) (q (q (w 0xa9457481a31269 0x1b43b649358552 0xce42324c5781e2 0xaac4744c598676) (w 0x316e29f865e91d3 0x115262ec47f08e9 0x147a01cc4530072 0x9f43c34c5f8292)) (q (w 0x3b2630c2a10536 0x31960a48c63819a 0xbb4633cc6108b1 0x31644044c6981ba) (w 0xcec138864898d7 0x18143674c6d867a 0x31c623e8c6a98df 0x125c24e8b0908aa)))))) (q (q (q (q (q (w 0x54c631878e98e7 0x1fac63885310276 0x31ce24b849b18e6 0x250619b83391281) (w 0xbd414480cd0f1d 0x31d641286b5059a 0x1a0c414866914fd 0x20243248c7518ef)) (q (w 0xcf419d827118b2 0x31e624b849b093e 0x29f43e882ab1309 0x22b4078882900e2) (w 0x20a263dc8190f5a 0x9bc4568c7b0cd2 0x126c19e833b0c92 0x250440e8c770286))) (q (q (w 0x31644048b09100a 0x25044024c7d8936 0x31f446f882498ff 0x125c24f8c790fd6) (w 0x2022639cc73101a 0x108c2994c7988ca 0x32062a6881098fb 0x320e33385fd0d91)) (q (w 0x321619d83391251 0xcf419d82bb0a1d 0x71e0e3857c8577 0x180c287c5010d9d) (w 0x640078334990f 0x412645c4171913 0x40a082c2c105da 0x5c45c34c8d8582)))) (q (q (q (w 0xcdc19c8384991f 0x324e33584769923 0xbf619e833705f9 0x2c1264ac2f50d71) (w 0x1ad2582c33d0672 0x10746454c9785ea 0x61415582a09917 0x326e5b487d09933)) (q (w 0x61464d4c9d8556 0xcf419b81691902 0xa7c13d81069903 0x4166398c81020a) (w 0x4140608c9d0539 0x2092060cb091902 0x246c16682d70d66 0x9c43248681019a))) (q (q (w 0xcf42a485b70676 0x1ada082c811066e 0x172c4064c8189a2 0x20a463b84d709fe) (w 0x3204412868302be 0x16dc3408c591012 0x204419b85490a9a 0x57e19d833d0c92)) (q (w 0x20a430286690379 0x20944cf8683103a 0x57c17a82f105c2 0x192434081050f1e) (w 0x20643d68c591012 0x1fac138833d0676 0xbcc35941058182 0x6f62ee868f02bf))))) (q (q (q (q (w 0x6416084cd0d69 0x2bac28281030202 0x1a3c0de8c3f113e 0x1ad2081c8190f5a) (w 0x1a043244c8d991a 0x5ea64dc33d0676 0x24c437581b90de6 0xb4c04f86bd00fe)) (q (w 0xa2408c851b0a3e 0x524475864901e6 0x323425184c3101a 0xe2c19e80030676) (w 0x40c414854301ea 0x1e3c0668c591012 0x31d203fc2711936 0x1fc26886490d02))) (q (q (w 0x9c419e833b0d3a 0x9a40a780ac80ff 0x16c1fb87d10eda 0x14740ce8091013a) (w 0x50c153813501e2 0x207204ecc7709ae 0x27604e809f98fe 0x27440684ff18ed)) (q (w 0x19a432f853f102a 0x192434086831052 0x10dc07a833d0676 0x1e3a04ecc591012) (w 0x1fc412809d1362 0x1fac1638271020a 0x11e203fcc730182 0x106429a409d84e2)))) (q (q (q (w 0x11d41f484768183 0x4163328c5c8207 0xa6a08cc48301cd 0xefc22b46eb855a) (w 0x43c22a4c5d88aa 0x205458287d0821f 0x31ce21b8c78960b 0x322a63cc5e70ad5)) (q (w 0xb143664c7f9032 0x13142984c8b8592 0x198c2c68676991b 0x32762c489cc9937) (w 0x116a64fc1530a65 0x19844e74ca18982 0x329621b84709947 0x156238805508e9))) (q (q (w 0x152653c49b020d 0x32a6332843708fe 0x32ae02d826b03b1 0x32b633284810ced) (w 0x11da657c5cf0ab5 0x177c0c64cb180a6 0xcec19c84608bbf 0x32d6148855a9967)) (q (w 0x300432785510ced 0x17541ab4c01918a 0xfdc1c14cb78b9e 0x1b245e086cc9973) (w 0x20a265dc6611783 0x18ac1974cbd89d2 0x127424b8454997f 0x53c1758afc893b))))))))) (q (q (q (q (q (q (q (q (w 0xcc419580a90f96 0x2441fb876d0946 0x2ea428d805b0602 0x3c409b813517b2) (w 0x20741348c591012 0xaac07a81431282 0xb04162832a826b 0x9a406e82c581fe)) (q (w 0x1f4440e82ab026a 0x2440287211282 0xfdc28b41358022 0x251c28d4cc18d42) (w 0x54251841b012a 0x127624e845518ba 0x47463a8cc1015d 0x3842288289023e))) (q (q (w 0x47634087eb0186 0x251e0a780851175 0x126c2828101002a 0x31d43418c771052) (w 0x206408e849d0896 0x1fac13880090022 0x47640e84370d02 0x52405781210f1d)) (q (w 0x145c28d83f70276 0x1a842e541218946 0x1f2c63a80c30512 0x9a403a811d0242) (w 0x25045d4881d0eda 0x20245b487d1100a 0x9c46368c590d02 0x3fa08ec1350fd6)))) (q (q (q (w 0x32f43348c3f1916 0x446368c77104a 0x102c3b640ff89ae 0x20744748bd9029e) (w 0x201439089410fa2 0x9a4162412185da 0x25043e8881d0556 0x1fac09088050e42)) (q (w 0x474635801101fe 0x476137865e81ff 0x14c207fc0ff00fd 0x195402a412188fa) (w 0xfdc5f341358c96 0x12762628454858b 0x20a2350c41d0a5d 0xb142974bd991f6))) (q (q (w 0x315a635c4970936 0x40409e8c6b02aa 0x14da080c8050f1e 0x4040a982c5098a) (w 0x1fc07f880d0022 0x406262853280ff 0x3fc4068c7100fd 0x54c176812880ff)) (q (w 0x315e134863a81ff 0x77c0eb804900f1 0x268c13481550556 0x31ae5b487d1030a) (w 0x14da63ac01518fd 0x31c46358c7f858a 0x4ec4c9845498d7 0x31c4635865918fe))))) (q (q (q (q (w 0x161c2ca8b0498d7 0x10ec22a4b0598d6 0x1cdc036841498d7 0x14341c5838f0dea) (w 0xe2c5b481788717 0x15245f383850412 0x2c1440888050a9a 0xcf419b80030672)) (q (w 0x20121c5c6170506 0x1db409d80f100da 0x54644438f82aa 0x2c162e78b908e6f) (w 0xee420b881918e9 0x202451187369723 0x2e4429a84d708c2 0xce41c784b70982))) (q (q (w 0xe2c638833b1032 0xe3e40c87368717 0x157239bc21f0bc5 0x31cc0734b918a7e) (w 0x31ce638833b0672 0x15ac453836f1029 0x1ab446686191052 0x326263ac33d0672)) (q (w 0x12dc1c78c75059a 0x10dc22a8c5d0946 0x267c40487d117ce 0x31cc4128c590e42) (w 0xe2c40e880518e2 0x75402780ac97cf 0xb14155815504ce 0x1b43e8876d030a)))) (q (q (q (w 0x267c648872100b6 0xcca162c8050d3a 0xbbc155815504ce 0x1f441c2806d0eda) (w 0x2c2416288250e42 0x2f9c40283370672 0x2f62162c38b103a 0x11841c5c80909fe)) (q (w 0xcec19c853109ae 0xb143f58c71098a 0x1184404472182a6 0xf8c1f286ce8edb) (w 0xe3c21c80e6933f 0x227c144899f0186 0x235410e83bb059a 0x2c2640c87ad1192))) (q (q (w 0x2c245ecc9b11049 0xb3423c4b0984e2 0x1a0c41286b508f3 0x1a041388b091052) (w 0x31641c54b0998da 0x1e3c6388b090a5a 0xe2e16287eb0e42 0x1e3c1c584c317b1)) (q (w 0xb143f582710e42 0xe2e32a86b0858b 0x1c861db83bb08a6 0x178a584c40d0c4d) (w 0x10f402a4bd9843a 0x31c62c8867c97cf 0x147a390c3b90e41 0x19cc14d4c738946)))))) (q (q (q (q (q (w 0x21405746738ca2 0x31fe156867898eb 0x1b3c33484d70ed9 0xe3c44f8603132a) (w 0x238426684bd0bae 0x20643d6833911aa 0x52458f476d8676 0x128c268878f1913)) (q (w 0xb14406876d1052 0x1ae460888108edb 0xcf419b876d11de 0x30461f286328edb) (w 0x322e3f5809d0f1d 0x1db416682ef05ea 0x30f428e476d904a 0x135c34081430d4e))) (q (q (w 0xc4c3028a7d0d96 0x20643d681eb04b6 0x322a61ec8290cd2 0xb3461e897f05c2) (w 0x316440488190f5a 0x30f63b682c5101a 0x1aa428d84d718ed 0x316440484af0292)) (q (w 0x1f2a63bc2c5101a 0x3b426780c3115e 0x140c2828143071e 0x20a4162880d00fe) (w 0x9bc63d880480ff 0x31b432487eb071f 0x50c0768a7f0186 0xcec63b878f00fe)))) (q (q (q (w 0x20244148669067a 0x1db4162880d18b2 0x1bb438b48af987a 0x29fc63680d305b6) (w 0x29f40ff814301da 0x20643d6878f00fe 0x20a433480050006 0xaec61e8c591012)) (q (w 0xe162880d115e 0xcec53f838f0c91 0x19a428d84d7067a 0xb144068c591012) (w 0x22bc16b87eb0eda 0x20a40018149095e 0x264c3b682c5101a 0xb1440680030292))) (q (q (w 0xb14406876d115a 0xe162880d013e 0x167a002c6070c65 0xde4238407f836a) (w 0x34e4cf8636813f 0x11d215dc26d015d 0x1a3c60142c5887a 0xcee11785f885b7)) (q (w 0x23221c7c4c308a5 0x13fc36446ed8986 0x79628081e48e2f 0xa9a227c44f0ab9) (w 0xdd421f476d9186 0x10fe335847308ea 0x184a093c085024d 0x9ec14c42398472))))) (q (q (q (q (w 0x954473478f830a 0x180412b8632915f 0x772473c6b905d2 0x15ea61ec1ab04ae) (w 0x19ac1bb4c6d8cce 0xe4a63bc57d0afe 0x23ca63dc3b50912 0x632645c3050616)) (q (w 0x156410a8c918076 0x194c660c55b197b 0x330e2e788ef0d62 0x100435283b10705) (w 0x230c1524cc58b7e 0x87415f81fc998f 0x2ee2664c6b50d62 0x318a5dcc87f001e))) (q (q (w 0x204c1444ccb827a 0x19a421e8bea9027 0x333616a86a897d7 0x1842667c2090d59) (w 0xa1a668c24307e6 0xdaa667c2d5199e 0x16e42a54cd3879e 0x335e038899099ab)) (q (w 0x118a546c0df1519 0x16dc2a54cd989ae 0x237646e846299b7 0x1aca66ec4c30d61) (w 0x265266fc4c70bc2 0x338e2fe8ce18cce 0x1b3a672c3b30705 0x33a62f38ce789ae)))) (q (q (q (w 0x11ea675c5990cf1 0x27d2676c6d30caa 0x1b02677c68309c2 0x147a678c68309c2) (w 0x17f44ac4cf3895e 0xaac16f878e99eb 0x33de0a380f28f1f 0x2a044bf889f1439)) (q (w 0xfac1bb4a1d983a 0x188267cc57d183b 0x50c5fd4cfb8bce 0x33fe2fe8bf099fb) (w 0x1782486c2cd1219 0x30da680c3c9043e 0x195422c4c378896 0x275606189d49a07))) (q (q (w 0x29da682c2cd050d 0xf8c29b4d078c0a 0x342e1d684b49a13 0x24a2686c1430a39) (w 0x24a659783cf0c7e 0x33fa687c2130bc1 0x107431d4cff8b1a 0x108c29a4d118baa)) (q (w 0x10dc23e80e69a27 0x345e262870a9a2b 0x1cda19ec33d0a79 0x10dc082453d8792) (w 0x1cde3308c7e820b 0x2e7a616c6671859 0x198c2bc4b9f8cce 0x346633086cc8af3))))))) (q (q (q (q (q (q (w 0x31ea61ec58f1879 0x12f43b74c7b8b4e 0x2b5e3478ad68edf 0x2f0a2e6c5a70b99) (w 0x8045a34bc38cd2 0xf7e27883de968f 0x10aa473c58f11cd 0x160a215c42d072a)) (q (w 0x30d2216c57f0c9a 0x10ec5c7457f8cc2 0x2e3e2c98cc28b07 0xf7a5a8c3ad16a1) (w 0x5c447543df87f6 0xb3c16a8b349987 0x32c5764d1b82b6 0x19545fe4aed82b6))) (q (q (w 0x2ff635a86b916ba 0x347606e82fb09a2 0x195422c803b17ad 0xbec47f8b5d0d72) (w 0x4ba47fc4d101ba 0x25a268fc6b91a02 0x1c8c1a64d21833a 0x16f42fc4d238e66)) (q (w 0x56c3ab85a90e0a 0x349e0bb828a9a4b 0x41a694c19d054d 0x1ae2695c12d0016) (w 0x6745384d2d8782 0x34c60ce876c9a5f 0x11924b2c5e712c9 0x34d61af8d338866)))) (q (q (q (w 0x10cc36086e315c9 0x2b960ad863f0862 0x34de15b82b90545 0x8a4113897b0ad9) (w 0x15562aa835692f7 0xd7c2b54d398076 0x2db269ec53b1a77 0xbe435c4b6d90ce)) (q (w 0x16ec2a442f98bae 0x11ea69fc6430692 0xa9a6a0c669087a 0x8bc2fd4d4384f2) (w 0x5f6100817c9a8b 0x24aa6a3c4e31155 0x138c4284d49827e 0x16e43884d4b89d2))) (q (q (w 0x245e18689169a9b 0x25145134d4f89ea 0x16e42a749458b72 0x1e545cc884e9aa3) (w 0x4fc0a287649aa7 0x16142d889fa828b 0x98c3b849fb8cce 0x3556204840f106e)) (q (w 0x355e207840b1071 0x19c07780270711 0x56c233835b188e 0x3c00c87669ab3) (w 0x14c26adc77d002a 0x13fc23d4d099a12 0x13242994d5d8cd2 0x8bc3134d5f883a))))) (q (q (q (q (w 0x18fc6224d61844a 0x358e23e838e988b 0x188431382050b99 0x10d624784348b9b) (w 0x123e029805708e5 0x3596023804b08e5 0x152c1d985bd11e5 0x1b026b3c15b0a9a)) (q (w 0x2372344c68909d6 0x13b42314d6989ea 0x35b645f86c29ad7 0x23ca396c72d06d5) (w 0x35be0ad84eb09e2 0x146a32cc65908b1 0x17d26b8c51d075a 0x56c40b45f582b6))) (q (q (w 0x2ace0ad8ab2902f 0x1b524ecc15b13b1 0x56c00346d582b6 0x1b660ad86d8800f) (w 0x1b6a371c15b0dc5 0x56c37046db82b6 0x1c260ad87088dc3 0x1c1208dc15b0235)) (q (w 0x56c36f470582b6 0x1c060ad87008dbf 0x2a1a0f4c15b03d1 0x56c58e4a8782b6) (w 0x23ce0ad88f2963b 0x2d1259ac15b1669 0x56c5ac4b4582b6 0x1bbe0ad86ee96b3)))) (q (q (q (w 0x24d25efc15b17bd 0x56c623493582b6 0x322e0ad8c8a988f 0x141a0adc15b1025) (w 0x256c3eb48138926 0x1b8437e81a69ae7 0x35de39787449aeb 0x1b843844d0b9a16)) (q (w 0x35ee1b185709af3 0x4b26bec3f30151 0x1b543734d7f820e 0x1b8437a46d580e6) (w 0x198449946e782f6 0x360e20486269b03 0x3616330866310f5 0x6400780150ec1))) (q (q (w 0x1b8c1c94d8790b2 0xfe41ad83829b13 0x283e1708a0e9b17 0x15b26c6c14f065d) (w 0x34b26c7c2a70c8a 0x5c41454d2d877e 0x341e68389949b23 0x364e0ee802f03ad)) (q (w 0x365610f821d025d 0x12ca4b9c16312e5 0x1b9a6cbc7030e86 0x1b9e1438289004a) (w 0x366610e8213065d 0x17bc36083d10c41 0x6b41ba85809b37 0x13643994d9d8cd6)))))) (q (q (q (q (q (w 0x1a0c4594d9f89be 0x28a60ca8a289167 0x361c2708d551391 0x1f0455889e11092) (w 0xe941d0839b03f6 0x3743cf49c98636 0x16d435988871392 0x31fc2c6887f0b5e)) (q (w 0xc6c18b82a10cc6 0x161423f83769393 0x7c40c780090362 0x198c2d981f70b62) (w 0x46c34da18742 0xe841cd845d0902 0x120c2834da3874a 0x36844e48bab1b46))) (q (q (w 0x310c33d85910fc2 0xc6c1d283a118fe 0x5c40e249c98cc6 0x16443f080711b47) (w 0x310c614883716da 0xe941d0839b048e 0x27264e487fb0636 0x36962d785b50d65)) (q (w 0x27426d3c1950b09 0x16cc2d889631452 0x36ae18088c69b53 0x10243be826d10fd) (w 0xc5c6d24dad8816 0x36c606188ea9b5f 0xa626d9c5870af9 0x7140b48db59536)))) (q (q (q (w 0x9a46ad87e100d6 0xe841cd824704da 0x1fec18d8301074a 0x1f826dbc3171b56) (w 0x3bc2168071039a 0xa6c23280c306b2 0xaa41378647032a 0x20dc6da85b1054a)) (q (w 0x36ee23e8db99092 0x219c471858b0ab5 0x36a431487e10b72 0x121433588371aaa) (w 0x7ec0fb87c1048e 0x36ec6c385b30b5e 0xe6c1d083010636 0x21fc6d587fb074a))) (q (q (w 0xc5c6d288871b6e 0x7340e349c99392 0x15ea0e3c5b30b62 0x307c6d4c57d00ae) (w 0x9f422b8787038e 0xa8414d86510cba 0x36de2d985b103e2 0x36a62d985b11b51)) (q (w 0xa3e180828f1b69 0x20dc6dac07101dd 0x36e20e3c1c70fc2 0xa3c14c81c70cd6) (w 0x27246db80c30602 0x36ac3fd831b062e 0x1ccc395836a838f 0xa8e0ce82a2851f))))) (q (q (q (q (w 0xe941d085071755 0xa8e13882a29393 0x1b726dbcda5110d 0xe841cd85b104da) (w 0x281c1c446dd8b5e 0x20dc2cd806d081a 0x9a40e68d5b10fe 0x19b42d985af04ce)) (q (w 0xe6c1d083a5038e 0x36e415187e09b73 0x36e60e388730602 0x21cc1808b930fc1) (w 0x5040764dbb838e 0x7346ad82a10186 0x36e43fd8dbb04ce 0xe841d283170636))) (q (q (w 0x17042a54db98736 0x76c49a816911c6 0x504078805b00c6 0x99c1348d5b10fe) (w 0x19143f08195034a 0xa945c982a90ff6 0x16940fd81f7118e 0xe9418d83011032)) (q (w 0x71c439839b0742 0x24d66d788871b72 0x27225ffc5e917fd 0x222c3308ab113c2) (w 0x21cc18d824717fe 0xc6e49a8883038e 0x1f845ffc19d0385 0x368e6d187fa9b5f)))) (q (q (q (w 0x356c3f0806b1b5d 0xc6c43f826d04d2 0xe6c1d083a5048e 0x369444381c710e6) (w 0x231c3fd4317862e 0x165c2ad88e30637 0x16cc2d781fb03ee 0x220c18b88670602)) (q (w 0x274441b4317926a 0xc5c3f08883833a 0x71e12381c710e6 0xe2418bc169140d) (w 0x24d62d985af038a 0x1042503c14101e1 0x13a451044119672 0x27a6dcc5e91b5f))) (q (q (w 0x36ee3328ca9086e 0x220a6dec5c111e5 0x2862441c7e1048e 0x337250cc83706be) (w 0x1b2a66ec5b50b5e 0x67449d4dbf8cc2 0x221c5028da49277 0x1afc1544dc183ee)) (q (w 0x37164f088589b87 0x1e7a6e3c303118d 0x20da6e4c289019a 0x135c4248dcb9156) (w 0x16c436586cf0cd2 0x1b441b4dcd8b6a 0x37360e38dcc9b9f 0x356c1238b09106d)))))))) (q (q (q (q (q (q (q (w 0xe6c1d283a104ce 0x220c134887f0bd2 0x19fa441cdcd1116 0x128c4ea41c98392) (w 0x91c1568da293ab 0x16245b686630cf6 0x1c41d0839b074a 0x220c43985910fc2)) (q (w 0x55429b4b09906e 0x368e6e08da29b9b 0x374634182cd144d 0x3744196813b01e1) (w 0x1c458486751b46 0x164443f8b6d0fc2 0xe6c123858d0b12 0x220c43983a50742))) (q (q (w 0x16c40e38dbf1116 0x722584c8370b6a 0x15e41bb88590902 0x2c242be857b1b52) (w 0x198c2d983a10b62 0x1b2a0e4c88310e6 0xd642164b098cce 0x2124270876c9b47)) (q (w 0x10b42bd81950cd6 0x1df26e8c5b30b62 0xe1c3f0806d04ce 0xd646e84dd392c6) (w 0x1b7443f8d551ba6 0xe6c0fd87c11b0e 0x2c2444583a50742 0x16c40e3888310e6)))) (q (q (q (w 0x1b5a36ec8370b6a 0x37462168d55832a 0x1bba6eac9d10fc1 0x3bc04784330212) (w 0x2124053817108ca 0xdd4025805116da 0xd1c63b85610012 0x6540cd81690052)) (q (w 0x1c44e881c5070a 0x1df413381550fc2 0xfdc318887f081a 0x91c41b86dd1ba6) (w 0xe941d0839b03e2 0x21cc40c85b30b5e 0x37441ac85b11106 0x220c4398b091116))) (q (q (w 0x1b762da85b1038e 0x194414f83210539 0x100c5be81a698ef 0xe4c37e883708b2) (w 0xc2c37186e1098a 0x169446380c7019e 0x3ba201c0c31032 0x1552201c4031b9e)) (q (w 0x1bbc22c8c77003a 0x1e7c20184c50ff6 0x3bc07880c3028e 0x220c40c839b00da) (w 0x10c43b680430c9e 0x20dc1ad84630866 0x94572440388ce 0x24d407781c50802))))) (q (q (q (q (w 0x1f842d1887f00e2 0x100c3be826704da 0x119c2318043106e 0x20642d282470eda) (w 0x220c4398b091116 0x7242da85b1038e 0x16cc6aa858509ea 0x220c4398b091116)) (q (w 0x1b742da85b1038e 0x6540e58dd48807 0x2cfc3358585106e 0x21cc2d982470806) (w 0xe9436e85b11106 0x1cb20e5c39b0742 0x19ac24244038dc6 0x16cc0e58d550b0a))) (q (q (w 0x220c4398b091116 0x7242da85b1038e 0x15566d688368397 0x3c421981470ddd) (w 0x11f4424846501de 0x70c0e2819b02e2 0x1f845b6806d16e2 0x9b413485871ab6)) (q (w 0xe941d0839b048e 0x1cb644188731032 0x1c40e283170709 0x99c3f083178b46) (w 0x2b9643f840d0efa 0x374c2aa88590e5a 0x91c0e58359106e 0x72436e85b30b5e)))) (q (q (q (w 0x16bc1238ae48397 0x1b7441b8dd30b66 0x296c44341c98392 0x2122396c4a30986) (w 0x10bc21b84d708c2 0x151c39684530a5a 0x1b44b781c5068e 0x161c6ad87e116da)) (q (w 0xfdc0e4826d04d2 0x222c12388371ba6 0x71c44188731612 0xe9436e85b50b62) (w 0x7260e5839b0742 0x7220e5cd4f1091 0x35542c241c986b2 0x72c2d985b10cd6))) (q (q (w 0x220c4398b091116 0x72e2da85b1038e 0x554078806d1ab5 0xe941d0839b0276) (w 0x1cb603889348dbb 0x374a0e4c1c90395 0x16141ac88370aaa 0x21cc2d985b10cd6)) (q (w 0x1ac444341cb9106 0x145c6ac84a30956 0x16bc2d288370aaa 0x138423184311032) (w 0x220c4398b091116 0x21242da85b1038e 0x7246c38d550396 0x220c4398b091116)))))) (q (q (q (q (q (w 0xe942da85b1038e 0x27420e3c39b0742 0xc5c41b41c9832a 0x72e3f085b30b5e) (w 0xc5e2ad8c910ab1 0xe962d985af03e2 0x6c22aac6bd0c91 0x2bcc23246bd80a6)) (q (w 0x24d621b8d629107 0x2b9626184370071 0x16c42da84ff0da5 0x81c105854a98ef) (w 0x16d433487169ab7 0x24f44a847178b62 0x36b623f88489ac7 0x28da50ac35f1429))) (q (q (w 0x67450a4a3786ce 0x1b3c33484d71092 0x28562d885b50d96 0xa62379c6f30e09) (w 0x1c40e24dcf8ca2 0x32c602b8cb09ba3 0xde23aec11b0eb9 0x17b44794dd380ae)) (q (w 0x15f46d481b09bab 0x33448e4da98cc6 0x1f843cf891d90ce 0xac417a87fb074a) (w 0x221c6d282cd1b82 0x37660b887109baf 0x16cc0fb85b11b51 0x376e2dc8dd89b53)))) (q (q (q (w 0x36a443983a510ce 0xab415887fb0fc2 0x71c319887f1bae 0x1a9a1d2c5af0b62) (w 0x17a44f34da98d06 0x21246eec35f1baf 0x198433288371116 0x21fc614867910e6)) (q (w 0x16bc2d881c70c66 0xd7c4b143a5874a 0x12942fa4ddf8812 0x162448e87e09bc3) (w 0x24763cf83a50b22 0x16cc2da8443135d 0xb3433d879f019a 0x369417a82ef0ff6))) (q (q (w 0x110e2da85af0d62 0x3ca4d7c1690519 0xd7c57c4de38292 0x166441b887f1bcb) (w 0x24843f04de7874a 0x21fa6f3c2711bce 0x165c2c987e11432 0x379c4334a19874a)) (q (w 0x199444588491432 0x247443984430cc2 0xbd417782cd0ff6 0x368415044439b4a) (w 0x12bc3cf82ed01ba 0x11744e484e10a2e 0x1f8428685430002 0x102422188870b22))))) (q (q (q (q (w 0xe9441b858d10fe 0xccc0a7879e923b 0x2a5416682d70efa 0x24743fd81711532) (w 0x16443f081c70cf6 0x221c1d2858d10fe 0xd5c229491d8886 0x1f841fb89629433)) (q (w 0x20dc2cc863706be 0x71c2d785b110fe 0x1a0c27089f5074a 0x3686286845d1392) (w 0x36b26f3c2ed0f3d 0x110c443867b1b42 0xcaa48ec91d10e6 0x71c0fd81f105fe))) (q (q (w 0x247648e8dc485ff 0x19944458a1b1091 0x221c48e8da18cc2 0x33bc4e4491d8886) (w 0x14342c4887308ba 0x2474433859310fe 0x24762218887074a 0x4ec0a48de70665)) (q (w 0x24746d649c9838e 0x221c6d08dc50cf6 0x13a44fa44438886 0x33be15b88f2923b) (w 0x36860b9834b0a99 0x23ca6d6c5071975 0x18a22ddc5bd0b76 0x275455245bd8802)))) (q (q (q (w 0x5c42dc828b1016 0xc04156831a93ab 0x110c338888b0d96 0xc6e2d885b5074a) (w 0xab43fd819d134d 0x21cc43380710886 0x16642c685930fc2 0x19c61d2887f106e)) (q (w 0x5c41388d051b49 0xab43fd82b10fc2 0x27544434d058886 0x19c41d286751a0a) (w 0x1fec13882b10fc2 0xa8a338c443055a 0x219c2c48873061a 0xac43fd87e10ce2))) (q (q (w 0xc6c1d28443055a 0xe9602883788637 0x66c09e80270ddd 0xaa407880ef0712) (w 0xc040388ae9118e 0x2a1458487e1106e 0x18dc1fb88190b6a 0x110e0e385af0b62)) (q (w 0x19c616682f51b91 0x1fec4438da504e2 0x19c46d249d59b82 0x53c17683329a0b) (w 0x272428f84af0f3e 0xe841cd8859084e 0xe1a4e4c3f7038e 0x1df41af8da580da))))))) (q (q (q (q (q (q (w 0x272438b84231092 0x275441b83f70556 0x16c431b844310e6 0x21226e2c1c70b5e) (w 0x1b438b838706be 0xe841cd877d084e 0x14726e4c83707ee 0xa940a1830119ce)) (q (w 0x9c46e4842310b2 0x18dc1fb8dc50ff6 0x21cc0e385af0b62 0xc045c94dc58886) (w 0x37143f08837142a 0x3562221c44310e6 0x42708517094a 0xd2440c85a51b82))) (q (q (w 0x285643380710712 0x65c1668d1b1b6d 0x9c44d38287038a 0x169450a87fb02e2) (w 0xfdc221888b00e2 0x219c2c787e1106e 0x109c04d88590b0e 0x18cc1cd86370742)) (q (w 0x21fc2d785b1038e 0xccc0a38de6942b 0x35660e386dd01e2 0x4bc18086d115c1) (w 0x36de06182ed065e 0x1fec1598dab05fd 0x1e7c2628db7192a 0x3bc36e80f1028e)))) (q (q (q (w 0x1df43f080710636 0x16bc2d886370846 0x163c41b8a15038e 0x21fc2d886330b0e) (w 0x272217fc1c70b5e 0x2f7a36ecdc10556 0x285606789c9818e 0x9c468288ad110d)) (q (w 0x110c44586dd0ff6 0x16bc2d8863710b2 0x2ba436c46dd838e 0xa459a870f060a) (w 0xd8c100897b04a6 0x258c0e181c10712 0x1b743f0819d00e2 0xe6c41b84270136))) (q (q (w 0xfdc40c85a50742 0x16c40e388730c6e 0x21fc221888b0b5e 0x1b41558d5884a7) (w 0x18dc41b84230efa 0xe6e2d785b1038e 0x6740e081690abd 0x16cc1cd87e10b3e)) (q (w 0xc6c1c4834710e6 0x108c3be806d07ee 0x16c431b88370c66 0x1b021cdc1c70b5e) (w 0x15a43248007086a 0x3bc1538683018e 0x14ec1a58935110e 0x21241a383631032))))) (q (q (q (q (w 0x1f821d0c27106be 0xe8443385951a52 0xe241cd87fb04e2 0x18cc221888b070e) (w 0x1df4036887307ee 0x16c431b88370846 0x6321cdc1c70b5e 0xe6c12943a1806e)) (q (w 0x1522129c87f05fe 0xa1a17fc54d17da 0x346c59a839b84e6 0x110e59e8b34884f) (w 0x1b7627285f30d81 0xd7c21884eb08c1 0x105659c841490ff 0x67e0cf836714dd))) (q (q (w 0xffc1c483b10a3d 0x2cf614182b29673 0x216466e889d110d 0x34162448d9697db) (w 0x16943148b5117da 0x289c08a8d9b1032 0x221c34185b90d4a 0x346e129885919ba)) (q (w 0x356640c85a51b2d 0xec45ab8b410579 0x366c31086bf1ab2 0x1a942448a27022a) (w 0x337444386830b72 0x29ea5a0c25310b2 0x2d4430e88f3056e 0x9345f684891682)))) (q (q (q (w 0x20642d28d1b0492 0x16e43528d9b144e 0x216466e88870d06 0x20da5a0c7e104a6) (w 0x9e4324472d8e5a 0x1cc41c986e3067a 0x3bc275845f004a 0x10c2c2866b1092)) (q (w 0x5a42ad81cb06b2 0x1c42008195038a 0x1cb41e8883713a2 0x16942d8887317da) (w 0x185c40c85b30b5e 0x216466e88870d06 0x219c3f082530636 0x4c445941cb9682))) (q (q (w 0x1a0c0e5831b93ea 0x94c42c8cdd110e 0x2334088879e8397 0x30c22c84a3098a) (w 0x6542c2864f01de 0xd1c2af81690382 0x1c44b1838906b2 0x16bc2d88873106e)) (q (w 0x216466e88870b66 0x221c341831b10ce 0x1f845a0885919ba 0xeb4682431b84a6) (w 0x366c35286a7022a 0xc6c30e861f0d82 0x1a0c40c85a50396 0x94c42c8cdd110e)))))) (q (q (q (q (q (w 0x186439688668397 0x20da18dc2530b72 0x72e0e587e1134a 0x1b6a30cc22b0385) (w 0x3202396c7050336 0x16d40a4879f05ea 0x5ac08d4b418b5e 0x9cc55e828d1396)) (q (w 0x19c457380cd0c82 0x281417a87fb0f3e 0x147425186b7059a 0x16940fb85b50a36) (w 0x2d0412988190b5e 0x1f840e584e9110e 0x1b0430d831a8b5f 0xc6e274868304a6))) (q (q (w 0x2a54197814f0ef9 0xc0415b88f3040e 0x20642d2889b1396 0x12ac2528d9b038e) (w 0x12bc3cf86a7059a 0x1a0c129831b0d4a 0x1f840e585af09d2 0xc6e6b082a88397)) (q (w 0x21ca2d7c66918ed 0x1db4180819d1612 0x16d438b8849198e 0x72c44587e10b62) (w 0xaa40ce88728c37 0x186e30d88588ce3 0x222c2d883010d9d 0x1df630d84d70396)))) (q (q (q (w 0x272e34284890d49 0x1df436486670ce1 0x72c44585b10b6a 0x186e3f0861b09ae) (w 0x146c28e84a51579 0x147420488368ce3 0x94c30d877d8286 0x21243348baa8fc3)) (q (w 0x222c3f084d709c6 0x11520e5c61b0396 0xb3c353461b890a 0x337442c47e18d0e) (w 0x17c43824887910e 0x31de00f86ee9683 0x1c1c4338d3f106d 0x69c21686f90b16))) (q (q (w 0x16c44fa8c4510e6 0x6d412988190b4a 0x20de31f81950396 0x222c4fd8dcb10e5) (w 0x10c1ac8431106e 0x119c23181950456 0x7ec3e081f10eda 0x222a0f8ccc70b66)) (q (w 0x216418085af17da 0xa922d7c1f11092 0x16cc2da8437023a 0x226c4458669023b) (w 0x16bc0f88849110e 0x189c102862083e3 0x94c3be81f08b5f 0xeb41da862083e3))))) (q (q (q (q (w 0x1df61b086da8b67 0x26823cfc13d0f3d 0x7c23e0c041007e 0x1c0437c483789c6) (w 0x221e1808a9a90cf 0xaac19982ed0f3d 0x71e0e581c70276 0x238a3cfc4f503e1)) (q (w 0xa7445f82cd144e 0x1b3c32883010536 0x30c3cf888b1756 0x1fec0e382ab01da) (w 0x72c0fd81f70b62 0x275442481f109ae 0xeb431041c784a6 0x322a0e5c5bf0d4a))) (q (q (w 0x13ac35f81cb138e 0x20642d2868309e2 0x231c12989d503e2 0x7dc367888a83ef) (w 0x135c2d888c70602 0x71e0e3884903e2 0x22cc08e866b10e5 0x71c12989d5061a)) (q (w 0x47438b888a823b 0x69a0e3c1c710b2 0x20dc0e341f790ce 0x212433486c8838f) (w 0x16d408e888b038e 0x4760f884d70b62 0x32520e3c5c711e5 0x36c4db41f18996)))) (q (q (q (w 0x94e0ca82a883f7 0x15b22d2c4230c6d 0x8c431345b18c7a 0x1c5e0d28a368b6b) (w 0x1e7e11582310ad9 0x145a3fdc20b0c51 0x17407748198812 0xf6c1e88626906f)) (q (w 0x1b8c1b384649093 0x1236246864890b3 0x1182433c3d71441 0x1a1c353487399a6) (w 0x15962b286489117 0x18a2471c62110f9 0x5f40e149b78406 0x7a438c417d8382))) (q (q (w 0x9dc38441e985ba 0x1c66177833285bb 0x1ae45ae85b71605 0x28de00f8b5a93ab) (w 0x2c0e00f80250389 0x16b62d685ab0c91 0x1612345c68b162d 0x5ac4584b178c02)) (q (w 0x1472458c17104e2 0x8bc3124b5b879e 0x31b25aec2490386 0x2eae2c385fd0a7e) (w 0x1c1219ec7310679 0xe6a5f6c24d0492 0x236c42f439b859e 0x1fe2622c8610fe6)))))))))) (q (q (q (q (w 0x19043524b6596ca 0x200416d87fc9903 0x2a0a645c8030fea 0x173c47782cd135e) (w 0x5ac169828c935f 0x2a0e13a86e285a7 0x36ca669c5fd1611 0x3376333853f0bfa)) (q (w 0x1861b080610709 0x1562392c7250de9 0x161c2ac4d058ca6 0x1fdc66e87fc9a37) (w 0x6326acc7f51006 0x6741b54db38bba 0x346e29f8d1a86d7 0x1fd43fb88cf0ffa))) (q (q (w 0x227e08e889e9b6f 0x1f4a0fec11d03f9 0x4743d747d3823a 0x256608e89588f5f) (w 0x24da174c11d05d1 0x4744bf4937823a 0xb8608e82e092ff 0x24e253bc11d14ed)) (q (w 0x4744f44939823a 0x3e08e800e93d3 0x27ba550c11d1541 0x47448049ef823a) (w 0x98e08e82629203 0x6200ac11d0029 0x4744134019823a 0x29ce08e8a72904f)))) (q (q (q (w 0x2e725cac11d1729 0x47453e4b9d823a 0x2e6e08e8b9a94fb 0x304a61dc11d1875) (w 0x4745d34c13823a 0x2fde08e8bf6974f 0x2b5250ec11d1439 0x4746044ad5823a)) (q (w 0x312608e8c489813 0x22ba664c11d1991 0x47447348af823a 0x33d608e8cf491cf) (w 0x25ca507c11d141d 0x4746834973823a 0x18a411485fa823b 0x2cac4424d078c42))) (w 0x1f0c66e87bc9b83 0x37160b187bb0f9a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,67),(2,8892393620597305114799),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,515044718053547161499015979150),(28,120960776290437),(42,9076798002144061571207),(48,391853304319385607),(63,1117020816129425449),(78,4026966045),(79,609136020754362200886062203014),(92,102265387180181),(96,8302034751047723122833),(105,77077913403062605470744752),(114,1753239),(115,1139534415280095380),(127,8302025724603659403412),(128,1013431975908999325),(129,9076770979996205965462),(130,136904097587350),(135,76170591758970140002320532),(140,1139547610023608468),(141,1842030525603495980),(142,77078356160951919157158050),(144,1013431976714756256),(147,66498483964537087903039633),(154,1130525566757953671),(162,85771571437601),(172,53332555735048),(173,2150098844208105591415719610859524),(174,846776247694688413),(175,139105000063149),(188,10773132750418941878276),(189,10773348923201055662084),(190,88255274414892394825711620),(198,810742502202318980),(199,1026915284316102788),(200,1026919682362613892),(201,1026919682631049348),(207,463926292795170823),(211,10847144907794660253702),(216,95668787273862),(217,126455515504774),(222,140204712960173),(227,20771398479259925572409339057071931438),(228,91814120259625),(229,563017031214809165),(242,9408979023553701355727),(243,508963389318750249),(244,37480611392548597035008028),(248,139104060448925),(251,262474118076930293647676858374),(253,1031445275443699845),(254,102266259734690),(284,1144046262788145329),(297,1368126),(305,102266460979345),(319,9408947487359112798355),(320,102266662445202),(327,2150187984958800258232302042628102),(337,56629010014249),(349,8892267480221159096456),(350,563012082607079492),(354,9076798003793396162710),(355,12081062043),(361,238715522013962260),(365,1148557009375502556),(366,1819512526996881452),(368,103915527094429),(372,1139514621251829917),(380,1139543211641315501),(382,55529833930793),(383,88255311515560969450618884),(395,71335183677961894102401192),(397,62127776186415),(410,80273342496835),(413,13503584177088541343783),(414,262474119626695511910847709250),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,1459208065542299652),(423,1459221259950268420),(427,125358017388676),(436,12027664488512367419398),(437,98530332314965985013850118),(438,12027736550504854511622),(443,117661570228358),(444,126457663250566),(445,126458200121478),(453,139104060408019),(455,1139534415280095428),(457,15053020595190753755202),(459,923326993851793540),(461,68723436593188),(462,932334193106534532),(464,810742502202318997),(465,986377388634980484),(466,126457663250575),(467,119860593524899),(492,38387453479846891496267846),(494,1085471976418902185),(495,572019280922140745),(513,252563344724350999821138575364),(520,2150173129678439523142843855552528),(521,1148557009375166637),(522,2271892347914856037619194541916176),(531,2535578531063748523536143618441232),(533,131956429430928),(534,1071984270166769830),(538,1801492083522560018),(543,69823657410009289765077124),(544,9224371956933029240979),(545,314470623812366244741155962896),(551,8560320698775277699221),(569,999917878962077846),(572,103907406004253),(582,441403896880578610),(583,999917878961823879),(590,1013428677508309140),(647,1148548761964372158),(670,138554573168781),(672,15436906723),(674,563009333827764284),(682,4685914399718014181426),(690,4501505510174120886311),(695,7181475908),(699,75264709141079201391853767),(700,9187550532977523703905),(703,1148554810352246968),(705,125358822563987),(722,8892402629996791070865),(726,7181320242),(727,62129789599789),(728,67627347927078),(729,62129789706317),(730,508950742586228783),(733,2292182188181463838263381710028846),(734,508966136688746544),(740,13429734148748914294828),(741,6510329948),(742,2515298598550835422096582739853378),(751,71637304344289428509073540),(752,1080994217999302828),(753,1135039063399170220),(754,1135037413527748780),(762,314470321470415540720478142508),(763,15053047628335000698926),(764,13503584177088541343790),(765,13503584176538181550126),(776,1080995317645164718),(777,1144046262788145326),(778,1144045712428351662),(780,283753167957860360),(781,9150593987837110665364),(812,124809335308436),(824,1010196855158174857030877593632),(825,9187591057124946780308),(836,69826371084375),(837,8523595835),(845,1144052860663316666),(847,436892599463755784),(848,72846082666534655126773920),(862,95668787273879),(871,140203706269886),(872,125355601207437),(874,178283314408939000453610389508),(875,1040422),(876,1769950938648330244),(877,1787965337157812228),(878,572024229798355023),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(882,4686022496006487916625),(883,2028404386586195586886435954900998),(885,1121499673456427156),(886,140204713017569),(887,19949194611137382822494212),(889,1319612968828518444),(891,3350821),(893,3252519),(895,3350823),(896,1769972931565568044),(897,14352044320389790793794),(898,1783483730447679532),(899,14499618272979467206722),(900,1819512527466643500),(901,120960776331412),(904,59380540940324),(905,3350833),(906,14314948152665208881180),(907,6912925703),(908,1139511872942637216),(909,68725651243067),(910,80273342496875),(912,139102718140621),(913,3252549),(914,2662693),(917,3252551),(918,2150098843603384418182525842767876),(919,14794766178158820032578),(920,14942340130748496445506),(921,14610298737421724516418),(922,7181475876),(923,140204444549301),(924,756685010740740136),(925,463924644064911433),(926,69826370846779),(927,1026900988382969956),(928,729663412976517192),(932,1134987379439861884),(933,1143994578694602878),(935,1080944183911415920),(940,963850593599782998),(942,1652879341253935148),(943,1035908187637710950),(944,1008886589873487968),(945,810728206269186100),(947,657604719426961424),(950,6308945958),(951,139104395944152),(958,119989097659022580941733892),(963,108312969494662),(967,125906632220841),(968,80273342496840),(975,56631426015279),(983,9408978987815210918053),(985,508960089106317353),(988,69827176046639),(992,5838544903),(995,76473671809121789301661864),(997,120960709066900),(1001,4422080338314117699579800034803847),(1008,68726724976693),(1014,486444288650321940),(1021,508950742452011053),(1027,1031448572636463213),(1029,486444289657053225),(1031,454900949786730537),(1033,1008928926910300366),(1035,2150098844208105591415721020260358),(1036,508960090515800137),(1037,1117012568181407864),(1039,486444289120182308),(1041,1116972980930379896),(1043,1148541615004549255),(1045,1139548160584810669),(1051,2751627271),(1060,62128782958640),(1068,123616465476733269268643844),(1075,572025878461669447),(1081,807167736690847856388574085126),(1087,572013783632502857),(1089,5839044670),(1091,1564851),(1093,68726724984891),(1100,463922444504809545),(1101,69827377741886),(1102,8523849822),(1103,140200551743650),(1104,69825297276990),(1105,108313439240333),(1106,6510272582),(1107,9408812373322977894598),(1108,6912786470),(1109,56631157776457),(1110,8523849825),(1111,102266461036706),(1112,21103644531929143125007023640412209156),(1113,572025879736934462),(1114,9335178533160573698252),(1115,140203706269907),(1116,9335133490567028867220),(1117,66498963579883003948712076),(1118,4899209233),(1119,1007678),(1120,8523595838),(1121,6308945971),(1122,1139540462862532756),(1123,507957),(1124,140204713017564),(1125,9408852906269715611798),(1126,69827377725500),(1127,8744567407048492089396),(1128,9335174030110769250488),(1129,60480052568134),(1130,140204712886460),(1131,1121515066820116552),(1132,13540387581146570522690),(1133,140204712886453),(1134,69826371108951),(1135,139104999932085),(1136,140204713017532),(1137,1080924390957080656),(1138,1112492474403037332),(1139,626470506366937855769185632413),(1140,1085470876437389472),(1141,3557064724),(1142,136905774579798),(1143,1139543212245614780),(1144,139104060145843),(1145,262470492037476332793191841836),(1146,136904298913976),(1147,103366442524819),(1148,896315842521899142),(1149,1040437),(1150,55529901023268),(1151,139103523217565),(1152,9335043396581027332258),(1153,1139529467074683028),(1154,9334881263145144549524),(1155,140204444549304),(1156,8892375579807966331016),(1157,1044936279962443912),(1158,139102985756733),(1159,69825498669118),(1160,9335065933273479381197),(1161,140204444418232),(1162,140204712927420),(1163,8523595863),(1164,563017030140600349),(1165,4026966036),(1166,572024230469492833),(1167,1108009218291196054),(1168,454896551270432809),(1169,9076816018191838306482),(1170,562979093835186205),(1171,68725651243059),(1172,4685909891720273322016),(1173,508960090515644448),(1174,2271904730338006202848682145497134),(1175,108307264643142),(1176,4161183782),(1177,1148557009711120606),(1178,139103322169540),(1179,76171182117838041390874820),(1180,1139514621721690274),(1181,463926290513526825),(1182,115461875466333),(1183,563012082606932016),(1184,62128917127235),(1185,4026966052),(1186,563012082606768164),(1187,66498963782544987180384401),(1188,62871706505693199774892168),(1189,69825296998447),(1190,5132058759699407531524040141357188),(1191,104465417109565),(1192,508960090381426720),(1193,72846562326915467196104877),(1194,1085498367650955437),(1195,103365838430368),(1196,76171219038349435975631020),(1197,16712007895),(1198,1148555905367113890),(1199,508960089106333704),(1200,508960089106333737),(1201,43985364631593),(1202,1085495065357181009),(1203,69825498636358),(1204,434214),(1205,9372026914934182568006),(1206,2751725585),(1207,40136872591401),(1208,563017029805252677),(1209,1040433780048076967),(1210,7674606730970861240456),(1211,130300517498972),(1212,1044961022798503973),(1213,56628137549862),(1214,67627213692996),(1215,103915996954786),(1216,563012082607030332),(1217,92370050818182),(1218,828761849185280148),(1219,136904768676024),(1220,79172421296209),(1221,92368641007625),(1222,53332622934045),(1223,963849490866184201),(1224,794632),(1225,1220640),(1226,1148557009711120574),(1227,1564710),(1228,29139205685253),(1229,40134322061317),(1230,6198614968856924717088),(1231,140201759989950),(1232,5839044646),(1233,1044961022799282309),(1234,4899282976),(1235,454892702174330888),(1236,887271255509114950),(1237,62870636653085369849487502),(1238,563000534983155732),(1239,76473450452714097404715028),(1240,68723033915421),(1241,8389042205),(1242,572025878662783005),(1243,508966136889974829),(1244,40134926139412),(1245,454903698095939622),(1246,9371909852130196578344),(1247,594278926303732231058777817224),(1248,1139529463517839507),(1249,563017031214735452),(1250,1108009767241474203),(1251,563017031214342189),(1252,17614360195764928003663795611616059396),(1253,68726725271643),(1254,136904768807128),(1255,136905708339425),(1256,40135395975206),(1257,1044961022799618212),(1258,76472675504793973183782980),(1259,118761685811348),(1260,2048766033420227578026672261546020),(1261,1035926876180766772),(1262,1085498367650930864),(1263,1144046262788087982),(1264,136905708282040),(1265,69825901289545),(1266,60480052420678),(1267,60480052453446),(1268,7010591509857741045905),(1269,136904768757944),(1270,76473745600617077198487733),(1271,9408686255487759679633),(1272,1139511872942645421),(1273,508946894765039624),(1274,572024230469492830),(1275,1121523316177813670),(1276,66497856833787026402869393),(1277,631419243840446821342454792354),(1278,74357239914028594649227462),(1279,123709488136340),(1280,1108004270018969750),(1281,9664012297),(1282,103915996954748),(1283,139272),(1284,60480052568102),(1285,463924644199129120),(1286,8412562077158187901096),(1287,8301863592269435912349),(1288,828761847171096613),(1289,68725987065885),(1290,2150190453584585937947240675246101),(1291,60480052314153),(1292,8412706208290927378564),(1293,8523849815),(1294,9408924946269285400736),(1295,8892344071105932869648),(1296,69827377872990),(1297,8892344072205848141984),(1298,8302021240249377882269),(1299,563017031214735420),(1300,9076870067985173766183),(1301,1144052852139483223),(1302,1144052858179518559),(1303,118760410349661),(1304,62127306473489),(1305,1130506872912519316),(1306,9076843046387409543207),(1307,22542538678277),(1308,139104060448956),(1309,20828717869472982687118714755260691850276870693004),(1310,1139548160853319868),(1311,69827377684542),(1312,1080981565830127687),(1313,9076843046387410083975),(1314,572025879736934494),(1315,1148553160883462334),(1316,9408911461310067622054),(1317,1022420481855627428),(1318,108307264643080),(1319,9408879917970197176486),(1320,1022418282630906004),(1321,8781690634858913120422),(1322,9408965512751396298927),(1323,9408911461862038323366),(1324,8892393607401622069408),(1325,69827377856604),(1326,8892371100950437871782),(1327,360328106927792145),(1328,101165807689789),(1329,9372026932528314458153),(1330,56630687973449),(1331,572019282331623472),(1332,508966136420106257),(1333,66497856797758229383905413),(1334,77078245480485829981446353),(1335,56631627399206),(1336,463926292795432998),(1337,9408947495607328972962),(1338,1080943080238358569),(1339,139100905914530),(1340,9076870068535266418886),(1341,69827377872958),(1342,9408947495606255190178),(1343,140204243140731),(1344,1085468677414166688),(1345,15089733919010300411908),(1346,9408924974859943280809),(1347,14647138180724012105732),(1348,14942340133497879494722),(1349,8855473082259450224692),(1350,828761849185247365),(1351,8892344075504718643407),(1352,9408924968811891458255),(1353,77078356133923176916386002),(1354,62125158727697),(1355,120960373129285),(1356,4612194980714644938793),(1357,1466430),(1358,7047444454062500708488),(1359,8855400979033330728992),(1360,76472970634684755369803936),(1361,68725651234845),(1362,563009333827960868),(1363,508960089106317320),(1364,508960090381459488),(1365,1080994217999302821),(1366,1080994217999442085),(1367,76473671863186975331123381),(1368,16711868600),(1369,2150190453584585897409895756611588),(1370,1148557009710989502),(1371,76472970796818191319736488),(1372,7674638256168252833824),(1373,846777896827879487),(1374,123314603042287727034376258),(1375,564567155771003225575670390932),(1376,117653515870217),(1377,9261373529272213880982),(1378,1564722),(1379,16912310332),(1380,17594132267013),(1381,60480052568105),(1382,53332488708128),(1383,1148555360442638431),(1384,1139529467074879645),(1385,1040478),(1386,9408979020801566482594),(1387,140204712763580),(1388,7584178224),(1389,990910128676315293),(1390,1116994974048518160),(1391,846776246755033150),(1392,846776246754328597),(1393,9408979024650863870072),(1394,1139534415280136325),(1395,572010485097168925),(1396,507923),(1397,1148557008100319422),(1398,1823994134915096582),(1399,1080994217999442092),(1400,77078171589914098054824056),(1401,679998),(1402,139102986404027),(1403,125358017388709),(1404,572019281996062790),(1405,139646432780320),(1406,887303695062114436),(1407,97926976340410233052758020),(1408,138546786934816),(1409,26391030702085),(1410,1139543212245352635),(1411,8523726945),(1412,1148555359906750654),(1413,9408965508355497582782),(1414,8523227183),(1415,3355779079),(1416,1144034165945630846),(1417,130299712094288),(1418,53199119357155448965939336),(1419,74357830277398994273820838),(1420,7584178256),(1421,572025879736918076),(1422,37782916774036839080493084),(1423,69825498677280),(1424,17614096554156082120596519043035627536),(1425,120960776290325),(1426,9999482888),(1427,103365905481791),(1428,68916889231285583149793437),(1429,8389484636),(1430,2751725575),(1431,572024229395554336),(1432,307042983687519092713074475052),(1433,307042983687532610109160570929),(1434,33853833920188962826453008),(1435,486444287844851717),(1436,436891499951816712),(1437,2271899778577775274351287710793772),(1438,136351858360373),(1439,981902380337037398),(1440,119688342123810798424244268),(1441,401455),(1442,2804229396311583113222),(1443,68726255132717),(1444,27491079413798),(1445,103915996545052),(1446,117653515870240),(1447,9408924972660920287408),(1448,68726255394893),(1449,59380540940356),(1450,140204713017525),(1451,55531578957860),(1452,20605184100368234123130393486312914948),(1453,436900846203625504),(1454,4169450593401734242312),(1455,1139531664151838868),(1456,14610325770565971460142),(1457,8523702366),(1458,990861195576434740),(1459,1148550411634589886),(1460,548905),(1461,53331213451281),(1462,1026940575633997924),(1463,901258132033129809413424119852),(1464,55528558764037),(1465,27490542460937),(1466,9297974246605583335548),(1467,90712930852872),(1468,436900846203641888),(1469,43985364615209),(1470,108307264643113),(1471,1108007568553853078),(1472,108306794856456),(1473,138003475005636),(1474,454903699236519941),(1475,56631627382820),(1476,9335169515515287289976),(1477,56627600588808),(1478,1026939476390346884),(1479,76473745654667421699965096),(1480,1044962122512498852),(1481,6912720937),(1482,76473782548131927001776290),(1483,9076798002144061571218),(1484,563003286043754525),(1485,1026940575633998021),(1486,8412697201091672653972),(1487,9408961006405741690977),(1488,122408425186410819356295234),(1489,136903963369620),(1490,1004364845820747808),(1491,132503634845858),(1492,53332622778385),(1493,1148550411634647238),(1494,103366442524835),(1495,1130504673687797908),(1496,9371513505126418202656),(1497,99515802632220),(1498,828761848245624980),(1499,101167217795100),(1500,1080983771162443888),(1501,74357498236005667501834374),(1502,8523669545),(1503,508966138030718993),(1504,77078245480486929828659406),(1505,77078356133924276226678990),(1506,66498484090639526938181777),(1507,9408965512754818957487),(1508,140204713058509),(1509,108308808376356),(1510,140204444549336),(1511,8154348193072454975652),(1512,436892599463739424),(1513,4899209223),(1514,563005485335814217),(1515,130307430326404),(1516,1135039063399170237),(1517,463914747386470468),(1518,8560081976655523119113),(1519,2150190453584585924434242635448324),(1520,56631426162767),(1521,14462814868921438027822),(1522,851249056298344516),(1523,9076798003793396162695),(1524,53331683303456),(1525,1148538315999994054),(1526,14610330271413866733609),(1527,68725651431484),(1528,9408961004756541432034),(1529,131407076188294),(1530,131407277514886),(1531,557138307421240675575851663511),(1532,119859250946199),(1533,53332488675360),(1534,9335083946570597965972),(1535,56628070391816),(1536,626472923960295646400991617172),(1537,1139548160853319900),(1538,626473226597632970022517833925),(1539,563012082606833724),(1540,1148550411634221218),(1541,77078245480483081000902790),(1542,4612235513113438953532),(1543,8892375604549595537584),(1544,8892393620597439586480),(1545,77078356160951919157117090),(1546,980480550969046753614878007362),(1547,508960090381090833),(1548,74357424381469331744276614),(1549,508963389319012425),(1550,131406002446470),(1551,1049447026616762533),(1552,9076870068535266394183),(1553,68915560935102388437680260),(1554,120960977502356),(1555,8892375604550803300525),(1556,136904768807096),(1557,572025879736918108),(1558,1148554810352263352),(1559,136905372786872),(1560,53332153073696),(1561,1062977070912282788),(1562,1121531563320582328),(1563,9187541525228378890457),(1564,815243901531111464),(1565,77078356160951918754439330),(1566,8892371076208741654664),(1567,17114833053),(1568,1121527164602982497),(1569,136904701681848),(1570,8265132206217455468596),(1571,2150168177918503742550628840783876),(1572,6936813542411424997521),(1573,563012082741321796),(1574,463918595744276488),(1575,1148557009912316094),(1576,123709823836308),(1577,140204444491960),(1578,563003285842878496),(1579,1085497268139327657),(1580,712771),(1581,9224480049372071608498),(1582,118761350340756),(1583,53332488618013),(1584,7268863942938726662278),(1585,3557031965),(1586,6509994013),(1587,66498668558093459783843974),(1588,8117513249521168261254),(1589,120960775782547),(1590,9408911461862038323398),(1591,1148550411030347951),(1592,9187586561223779877033),(1593,121502545084448),(1594,62871706577752443885592712),(1595,19949194611137382822518790),(1596,131398552535110),(1597,15053034108739421585474),(1598,8892344075504718184593),(1599,136905708339381),(1600,68726725247027),(1601,1148555360108077278),(1602,69825498636355),(1603,1148550411231813822),(1604,69825498677277),(1605,66497561474192870334038068),(1606,1013431976445870237),(1607,463926291520200745),(1608,887308094182588581),(1609,8523368657784919343254),(1610,139104060407965),(1611,139104999932061),(1612,1031427680908943508),(1613,136905372786904),(1614,136904701681880),(1615,1013431976714698909),(1616,1013428677173084308),(1617,140204444549345),(1618,1108007568621101254),(1619,122608030015634),(1620,136904097587335),(1621,72846340682231216505757705),(1622,136904768757975),(1623,9335137996365948010660),(1624,9076770979996205637767),(1625,6308945987),(1626,71335183677961894706487477),(1627,1139543212782297220),(1628,114903864623172),(1629,77078245493997728710770894),(1630,584377824689863841435209760933),(1631,8892407134143825543328),(1632,71335183677961894706446504),(1633,55528894308372),(1634,4612235519709502054470),(1635,6308945982),(1636,9335178522162974015650),(1637,434205),(1638,563017029805056045),(1639,563000534513369133),(1640,131957436235919),(1641,1148555360108077246),(1642,563012082607079460),(1643,6510157865),(1644,14965989458),(1645,130298906689572),(1646,1148550411634647206),(1647,626473226597592433227891966124),(1648,1148557009174192318),(1649,1148557009375518910),(1650,490936345016475718),(1651,140203706007647),(1652,140200484135007),(1653,1121531563320213673),(1654,631423777755100336306609701014),(1655,2150158270771006118244577354039340),(1656,572025879535558743),(1657,563003285104230429),(1658,631425591254555267487008948396),(1659,15944260919304),(1660,609136625549358436973200851078),(1661,131399223705680),(1662,6510313559),(1663,1148554810352263394),(1664,131957302001805),(1665,138003474841748),(1666,1130533264413204676),(1667,110621361583211282659147854),(1668,1013430876934627488),(1669,2515281262251981717995589676318748),(1670,6510329936),(1671,1080994217999302833),(1672,9335137996365679403184),(1673,8892344075504449749137),(1674,139103322169492),(1675,1013428677843853460),(1676,1148555360644874430),(1677,1085497268072390852),(1678,139103590326429),(1679,626470203840285489743847989396),(1680,6912647209),(1681,262470492037476336092465086468),(1682,980486596373007170792585642030),(1683,454892702778163205),(1684,6912622633),(1685,544759510679549845812714504325),(1686,139101979844796),(1687,463926292795433001),(1688,56631157776425),(1689,5839044627),(1690,56630687899667),(1691,4094124070),(1692,128106796458149),(1693,495452590436966473),(1694,495452590638293065),(1695,508962288800735305),(1696,9408839397120100843670),(1697,311315),(1698,13503584176538181550119),(1699,56631359103049),(1700,508960090515644445),(1701,139652338819167),(1702,563012082741321764),(1703,1040471),(1704,563012082606833700),(1705,76170222544800060187263008),(1706,1368191),(1707,131947905556497),(1708,54407786769205916978675764),(1709,55531914371117),(1710,9408852905719624155286),(1711,8892344075503711551645),(1712,62127776063527),(1713,63475837320039799584268320),(1714,999917878961578119),(1715,18777495625973433720823837405930176548),(1716,8523726935),(1717,6107619410),(1718,8523726910),(1719,2576128491667288936085707345477676),(1720,53332622811168),(1721,1121523861839069224),(1722,252559716987521837668862312452),(1723,12876304794493026664514),(1724,262463237744553761983627837444),(1725,463924642588180487),(1726,72240992499850645983035528),(1727,544759510679549845812714553484),(1728,1148557009912447198),(1729,508967237542551600),(1730,136905774579814),(1731,1008926177124515936),(1732,262470492037476332790507159556),(1733,436896997912944708),(1734,855787295105851537),(1735,7382818854),(1736,454892702778335252),(1737,8560118009301034123397),(1738,8744747577974843482260),(1739,262472305979671133941301526556),(1740,130304879992992),(1741,572024230469533775),(1742,8560329705974398263431),(1743,119687567288493311217205314),(1744,454917443333464069),(1745,1071984270166507591),(1746,43985364631569),(1747,9076870067985174806567),(1748,69827377856572),(1749,1564725),(1750,5172633494215306392361119579291854),(1751,69827377872993),(1752,9999654948),(1753,76473302878739515617616004),(1754,4899282964),(1755,59244006547491298290204724),(1756,572025879736934497),(1757,9187514498681939878094),(1758,20771479616327491572077834781940203566),(1759,1148555360645005502),(1760,16912310364),(1761,69826438225958),(1762,734156016010969188),(1763,483381),(1766,1013430876934635665),(1767,1112492474403037348),(1768,40135395975204),(1769,126457663250599),(1770,18777597050402363529304283675741339692),(1771,572019281995948102),(1772,486445391383273513),(1773,4612194981816908029993),(1774,572019281995948105),(1775,4169428084752130842665),(1776,21104030009139818081447655068085469228),(1777,53328260268040),(1778,4685981958111746515017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18842fd82490c51 0x372e00787629b93 0x28465528a110d59 0x23ca38ac6df0e29) (w 0xbd468f4de78606 0x6400a875e9bd3 0x194c3644deb801e 0x344e0aa8d129bdb)) (q (w 0x227a508c5b91421 0xcc41998def85d6 0x25fc44f832c9be3 0x37c66f8825504be) (w 0x372a6f9c6870e29 0x37de00c8df5802a 0xcb4199825f113d 0x6042e9855a9bf3))) (q (q (w 0x1ebc13d88ae9bf7 0xbbc5d682a10536 0xf7656a83dc8f5f 0x37f600780190e71) (w 0xb8c44f88af0661 0xf726fccdf905e6 0x337a1eec2ef175a 0x22bc480878f0d26)) (q (w 0x1c64474825513e2 0x1904143471985de 0x2e462c58b9093e3 0xa7266fc36108c9) (w 0x1b3a6ffc16502c2 0x6145c84e018bce 0x381644f83309c07 0x381e12b826103f9)))) (q (q (q (w 0x141a704c13d01d9 0x382e55a899507de 0x6a706c6050c6d 0x383e0078019002a) (w 0x1242708c9390d69 0x9843194e138d0a 0x37f270ac58f0bfa 0x8ac0d34dfd802a)) (q (w 0x386605b87629c2f 0x28ce1778a3311bd 0x1c6270dc05b03a9 0x16540c94e1d975a) (w 0x1b0a70fc1d503ba 0xeb41c44e218be2 0x389610482869c47 0x188a713c4170a65))) (q (q (w 0x173c6824e298be2 0x1cca682cc030b2a 0xeb41c14e2b8df6 0x38be5d3832e9c5b) (w 0x33e62c88cf90b01 0x2182718c9df0af9 0x16446144e339a96 0x38d6300857c9853)) (q (w 0x38de20c841f1035 0x208a71cc6070c6d 0x16542ad4e3b8092 0x53c1944e3d8b9e) (w 0x39062cc867e9c7f 0x22624bec97d1385 0xf042f14e4389ae 0x30841c24e458ab6))))) (q (q (q (q (w 0x1ee47144c218bce 0x31c63318c709c53 0x7f2723c2010c45 0xa6c150827b02fe) (w 0x137c1b284669c93 0x237c32586789c97 0x17b40d1856c9c9b 0x36f62df8dbc9c9f)) (q (w 0x394625d84c90031 0x1e32729c5e71625 0x35846ba4e5585ea 0x18a41e986229caf) (w 0x396e01f8d749cb3 0x397627d85011035 0x256272fc66119d5 0x398617082f10c0a))) (q (q (w 0x37d625d8e511be9 0x3c4728c06d0ed5 0x7f44b98e349cc7 0x3ba732c6530d26) (w 0x179c2164e6780be 0x39a666886d2885b 0x1572735c3611b11 0x6541534e6d8c9a)) (q (w 0x39c62cb867c9cdf 0x145a60bc14d182d 0x107429b487390e6 0x39d60a087809ce7) (w 0x75a73bc5970cf1 0x33e273cc16102c6 0x165c33f4cf98cc6 0xc0409d832c9cf7)))) (q (q (q (w 0xd9c1b28d889cfb 0x39fe0d28d7886cf 0x5ea216c3590859 0x131c40d417b8de6) (w 0x95448046f38972 0x7a610381e89d03 0x3a0e0b08e3d0f85 0x22c2742c693115d)) (q (w 0x8d448048b182de 0xfa41f085329d0f 0x3a2e02883769d13 0x1b340dec1bd113d) (w 0x18b63168a729d1b 0x29dc44f860b0d95 0xbcc17a879b0f12 0xfbc55a4e8f8d1e))) (q (q (w 0x2eea748c68f0d96 0x1b6c5f64c1d983a 0x3a560a6896c9d27 0x1f1e15682ef0f8d) (w 0x1fb2169c2d3102d 0x227a40bc28d121a 0xbcc0c9490d8bae 0xbcc1778c909d2f)) (q (w 0x2382648c5590ab6 0x3a6e6718e99921a 0x36ce2ac8db30ab9 0x17f4671890d0c65) (w 0x14c2c04e9d9812 0x242c45781dc9d3f 0x33863058ce09217 0x1602750c60b0af9)))))) (q (q (q (q (q (w 0x227c6704e319c62 0x33da670ca7705e6 0x543c84ea380d6 0xcba752c019001e) (w 0x4ec5934e819d02 0x3a9e5828ba6964f 0x199c0fe89731d41 0x3aa62ea863a9d43)) (q (w 0x18042ff83a703f9 0x194c34886930af2 0x2c42755c5d50bae 0x7f2756c5fd0bfe) (w 0x163441d4eaf8bae 0x19346608a3c9d63 0x33062c985cf0c96 0x3ace18b820f0ab5))) (q (q (w 0x37f2216c1950859 0x161c6194eb58d22 0x3ad675a88b49867 0x134e2ed84d30d61) (w 0x22d2458c8b1050d 0x157a75bc6b10776 0x17ac6ea4eb9842a 0x3aee0b582869bab)) (q (w 0x350257ec03515f9 0x11f45724d418a06 0x3af61d88b4495cb 0xf723d7c2ab0f5d) (w 0xab472643dd8556 0x3a0e0b38e829c9b 0x36ea6b5c4311ad5 0x1a746db4dbb88fe)))) (q (q (q (w 0x100e19c84029b6f 0x1c626f8c2ab1be1 0xaac70e47198556 0x39265d68e489c3b) (w 0xa3a755c58d1d55 0x169c6de428f8672 0x16ee2d385ba9b7b 0x375219cc33906cd)) (q (w 0x68c4bd43678b52 0x359e39a8d6692f7 0x155c633800917ad 0x195c35b865d08b2) (w 0x37415084d10536 0xe41ab4c6785f6 0x114c1e0867f0aa2 0x130c35884830c9e))) (q (q (w 0x23fa6eac9e10c96 0xbbc70e48ff9a3a 0x387617a8e609a3b 0x398620080691b11) (w 0x1ad435c86931d5d 0xa8a174c2e91d5f 0x343c1994ebf8602 0x39841c24d0f8d66)) (q (w 0x1d742fd4e618706 0xb9e1738a0c9d83 0x14fc2c4860917e1 0x97612e80ac941b) (w 0x13ec41380191b95 0x24e47244bf18a02 0x14fc65e8c329b97 0x381c4a98ea0997b))))) (q (q (q (q (w 0x173c26588e69d87 0x7f2473c6171d06 0x295a49cc93915ea 0x58c0b387cd0bfa) (w 0x64007834494af 0x194c35a4af5802a 0x3b1e1bf851c9d8b 0x3b2607980710f9d)) (q (w 0x3b2e41d89cf105d 0xa2a40bc171102d 0x273c3ec4ecd84ea 0x2e3a768c7e51d9f) (w 0x30de64d85cf186e 0x161c2e78cbd11dd 0x12f42668dfc9da7 0x270606a89c09dab))) (q (q (w 0x3b5e20481431861 0x235276cc4d11929 0x50c0764edb99c2 0x3b7e01b845a9dbb) (w 0x240619782591201 0x20ae347882b1191 0xcba770c4d10f11 0x3b8e17a82e904b6)) (q (w 0x145c43984311579 0x20406d812e90e7 0x176c1a8855e9dcb 0x130c3d889009dcf) (w 0x82410086289dd3 0xcb474383329dd7 0x364c10c81929d0f 0x12f45c4419383ae)))) (q (q (q (w 0x8d611a81fc9713 0x30a2755ceab0d69 0x13347074eed8562 0x61c4d14eef897a) (w 0xd2c47e4ef18a7e 0x1cca0bbc1771a4e 0x2a1c21888fd9a7e 0xedc1ab4d2788c6)) (q (w 0x3bce0a1892a9a7f 0x220a77ac2730511 0x94c6b685e71b46 0x10cc2d6870084a7) (w 0xadc0d38d750df2 0x8ac01087c1040e 0x231c15380ef1236 0x368e001827111d6))) (q (q (w 0x1db477bc42d11b9 0x3543b14ef992ce 0x3bf60a480ec9df7 0x3b6c3c684c30fe6) (w 0x1eac6a78803187e 0x3bfe2b181b51b46 0x9c44758b731b45 0x200c67089ee96e7)) (q (w 0x1eac035876b1a9e 0x3b409d8b730f9e 0x19b477f82b301de 0x138477c4b738ac6) (w 0x3c066d589009df3 0x3b6c781c8fb1129 0x2172782c7c50986 0x3c165b98f051dba))))))) (q (q (q (q (q (q (w 0x14dc684841f1d69 0x120c26185890b1a 0x1b409d8ed10ed2 0x198c07780ed1b6a) (w 0x130c76d4eb58a1a 0x3c1e3d487e91da3 0x162426188171061 0x2dcc75a87d51d96)) (q (w 0x3c1428686631dfe 0xbd42688f0096e7 0x4ec0a487690f16 0x1ea407780ed00da) (w 0x2dcc77f8db50fb2 0x3ad476e882e9d6b 0x36d43f74b7396e6 0x2dce77f8b730f9e))) (q (q (w 0x3ad6153804308cd 0x2e6c0098e071a21 0x160422c85ff06ee 0x195434986910afa) (w 0x163c261864b0ca6 0xfac00a83769c0f 0x25cc1a885810afa 0x1954349869108b2)) (q (w 0x3b2e2c5853f0c96 0x3b2a77fc06d0711 0x2e6c22c4ecb8986 0x207a782c6550d22) (w 0x6419f481f82e2 0xd541a883a7002a 0x641a184589e13 0xe9c00a800f1736)))) (q (q (q (w 0xe1c1a48e6a9e17 0xf5c5b04e6b8712 0x2d8623388dd150e 0x1ad468f85dd1d95) (w 0x3a1a68fc1f102a6 0x128c67e4ecb82a6 0x3c3e38f834e9e1b 0x1fca1d5c3ab0709)) (q (w 0x8c44504f118286 0x22865b088dd08c6 0x347a5b0c19b0ddd 0x3b2a68fc4d105ea) (w 0x6ac7034ecb85ea 0xbd417488e70d6a 0x327445c42e98986 0x3aac64a48e78906))) (q (q (w 0x239a703c4d105ea 0x1e5a473c4831936 0x3aae3d387891da2 0x347c789c2b31d95) (w 0x30fc26888610f9a 0x353c061845d1d56 0x6268fcb73019a 0x13ec7074f158882)) (q (w 0x1bb464181e50baa 0x1e9c3cb868f0cce 0x1f341748f129c1f 0x383c26880c308ba) (w 0x353c5b980cd1a3e 0x175427d8f0a85d3 0x1bb464181e505b6 0x30c174868f0cce))))) (q (q (q (q (w 0x33468f8e0f09a2 0x21820f2cd4f16e6 0x33470781e5187e 0x7966a78d1f16e6) (w 0x25443aa8c7b1a0d 0x3a436c86e308c6 0xd1c5538d8b19be 0x1214481845b085e)) (q (w 0x33c061845d0812 0xba6268850d018e 0x3c402083fd051d 0x35ac452851d1ae2) (w 0x158c22e81431a96 0x224417488911112 0x353c2b188290f4e 0xba60f28b73019a))) (q (q (w 0x3c3406687891db5 0xba45b981e5187e 0x240e1e78b5885d3 0x3c428e8d710082) (w 0x50c4528d6b19fa 0x117444488291a96 0x338e6d58ce298f7 0x33c6a7869d18f6)) (q (w 0x79617481e516e6 0x353c34e8c7b10c1 0x30c0f288e7019e 0x24ac3d042e996e6) (w 0x338c27181430f26 0xe642834c7b8f2e 0x30fc63d4ce3872a 0x33406188e705d2)))) (q (q (q (w 0x3b420f2c1e516e6 0x7946a788030f56 0x200c3d58eda85d3 0x1fcc78681e51a9e) (w 0x1f3a174c1e505d2 0x10c42314b73934a 0x189c2e18b4098f7 0x1ccc5f684010c52)) (q (w 0x341e21984629683 0x347e18581971261 0xdcc2c283f300b1 0x96612c83309c1f) (w 0x1ac442985b7103d 0x30c54b4ed19806 0x3c5e40b880f1e27 0xe3a2fbc11b0bed))) (q (q (w 0x9c44904f1986ae 0x3c760c7829e9e37 0x3c7e61f8ccb0f41 0x3b274dcce11d35) (w 0x1e642db8711050a 0x1a3c1668a3d11c2 0x3bbc30186329e43 0x3c8e16d85cf0b2a)) (q (w 0xc0c792c17517bd 0x14ec66382870f3e 0x33c0638f230f32 0x138c0a18f2101da) (w 0xc1388c650f3a 0x7da790c269187e 0x332c3cd4f238612 0x3194790878a9e4f)))))) (q (q (q (q (q (w 0x3c9a790cc3f1e4e 0x3c8661f8f211a42 0x2436470890d0655 0x3c9e2db834716a5) (w 0x12f435780d30a0d 0xfa41bb40d38d9e 0x4c0b181670b0a 0x1a3c6418e9b0d5f)) (q (w 0x2f5a74dc6670bfa 0x32f2794c4530072 0x243265ec5cf0b0e 0xd7c3ea490d84d2) (w 0x1e9a795c4671a62 0x202a796c2f518ca 0x11742424f139e26 0xf7478e4f2f8a1a))) (q (q (w 0x343d588e10bae 0x3c9c2294f1d82ca 0x34c3278c8b1192 0x7f444f8605023a) (w 0xb8c3d587f7174e 0x3a6c34e82ef05e6 0x30c57e845681a7 0x55c0e980ed0152)) (q (w 0x9a4486832f0c72 0x1b3c1f88d310f9e 0x37dc09f8603133e 0x193c5e48c3f0f1a) (w 0x23842eb889f1c16 0x143406988d5097a 0x50c4c9490d88ba 0x1c440b4829f1917)))) (q (q (q (w 0x3c9c69887da9e4f 0x382c328890d07ba 0x12f43478a3d113e 0x23842eb85b711aa) (w 0x243622e850d01a6 0x3c741ee8d311871 0x28f448680130f56 0x1a3c22e850d01a6)) (q (w 0x2cdc0388402921b 0x3b407884671a0e 0x4fc1e687dd165a 0x1e6c4318deb07ba) (w 0x2f2461f890d0fee 0x12f43478a3d1d36 0x34c47085b711aa 0x3cbc271845d0a1a))) (q (q (w 0x9a4155832a81a7 0x24e43258b16921b 0xbbc46f82f91d8a 0x382e1808cc6962f) (w 0xbbc69887e9121a 0x20fc1bf80f09e3b 0xd6458b84a30a32 0x1f343b68467032a)) (q (w 0x4fc78e887b1006 0x3c7640188ff0f4e 0x3c9e155817f0531 0x20ea5e7cbcf0abd) (w 0x245a797c78100da 0x1d43e94f3189c6 0xbcc44f811c8fa7 0x3cce21c865e823b))))) (q (q (q (q (w 0x3cd60b28167074e 0x3a66330811d1d31 0x1e2a79bc00b17ad 0x31943cd4f3998ca) (w 0x3cf663287929e77 0x39da79dcf3b1156 0x103c3bb4e778562 0xd0c07084589e7f)) (q (w 0xe9c00c800f002a 0xa027a0c5db1e12 0x3d0e32f84590176 0x1fa2794cf290d61) (w 0x23ec4374f4591f6 0x3d262db87109e8f 0x21ea7a3cdd91e8d 0x245c3d34f4b91f6))) (q (q (w 0x5240784f4d9996 0x3d327a8c0711e9f 0x3d2a7a6c45d1a96 0x32542db8f451e8e) (w 0x32567a684d11c0e 0x29c2703cccb0f15 0x30dc79d4f45832a 0x352c64a8b8f09a2)) (q (w 0x3346c84c3788ba 0x3cee431879b192b 0x1aca7a3ccd7107d 0x64c0eb8d931d2e) (w 0x325e2688c968327 0x173c468844b0ab1 0x34143488f089d2f 0x33fc3de4d059806)))) (q (q (q (w 0x27b43e34f4d82ce 0x27b617782ad0cf6 0x55a555caab0d65 0x2e542eb862f1476) (w 0xa8432b86d10d66 0x2e9c226832b0dd6 0x1f1c1738ab718fe 0x2eb44f688ff1542)) (q (w 0x3a5a173c2ef055a 0xb9c2c98c350c9a 0x2aaa173c2ad13da 0x113437582a10cae) (w 0xbbc1568ab7099a 0x376442a47c793da 0x28ee3f987d910a6 0xb4a550c01901c1))) (q (q (w 0xb4e11180cd106e 0x20de78b86551da1 0x1164555c3471015 0x1ae455bc6550b6e) (w 0x30c41b82cd0d6a 0x399c0ad4837902e 0x191466d86b09da3 0x130c78b89210caa)) (q (w 0x2adc35a4cdb82e2 0x30c66d82cd1472 0x1e6255bc4c3102e 0xb3417a8a7705a6) (w 0xb4e40887bb10ca 0x1074785800f1541 0xc8c29b8d090ede 0x258a408c4c305ea)))))))) (q (q (q (q (q (q (q (w 0x1fdc4ed8d3d12ca 0x1fbc3fa87cf0b3e 0x1ea47658e0692cb 0x332c3cc4aa18986) (w 0x1eea66dc2f5156e 0x36ac1954f53956e 0x336c35a8693174e 0x2a8655084c31ea6)) (q (w 0x3b6466dcccb0f2d 0x21527a9c7f30b9e 0x30c4d74f55989a 0xe8422c49af88b2) (w 0x2e9c71c43a18abe 0x320a71cc2e314ee 0xd1c4b74f5789f6 0x21ec41f835f135e))) (q (q (w 0x3b4c16d88030fd2 0x26be2618c030caa 0x3b4e36784d71a61 0x12f442a8d870c06) (w 0x117446d8ad51d36 0x3d665e487d90f6e 0x3d6e18084d7198d 0x3d527aec13d1325)) (q (w 0x18cc31b858707ee 0x6243db81fd0c0e 0x13346c38071179e 0x23bc32986570d22) (w 0x20bc51e8ea7160a 0x2c162e787b705de 0x11627aac13b1325 0x237c32a8b5f183e)))) (q (q (q (w 0xbbc54b89d49ebf 0x3aba4eac8df0caa 0x325c66d4eaf94ee 0x1fcc22e861b0caa) (w 0x3d8e166891a9ec3 0x353c4304f6591aa 0x3d840618f651ecf 0x1f4c3b04f618fe6)) (q (w 0x35c06f8d870836 0x28cc34881570baa 0xaac46f88e90d72 0x7ac7b088ff05de) (w 0x1f4e13487b71d5e 0x23a64638b2701d9 0x2c9e25e84cd1b0d 0x1453b4f619a0a))) (q (q (w 0x11e43d3400584d2 0x143a23ccc970d6a 0x51c45e4f658626 0x5d40bb8ed09ed3) (w 0xaac14c4177851a 0x3b460b0816505de 0x14ec7b5cd75054d 0x11641a385490c8a)) (q (w 0x30c06580c50f82 0x3c627b6c0ed01e2 0x35e278cc4c30072 0x350c38b8e4f04ee) (w 0x14ec3888173054e 0x2a5c7304173833a 0x285c6a180c30bd6 0x9c40ce8b0f1236))))) (q (q (q (q (w 0x215442b880d06be 0x235416687b71db6 0x361c21c8487105e 0x2c9c62288c90bb6) (w 0x2a5e3ec88610d3a 0x6746c785e71da5 0x1f64748866710aa 0x1edc0de885b152e)) (q (w 0x3343c54a9790c2 0xb4a622c91b1a42 0x1e6a730ce071bb2 0x39846658ed39d56) (w 0x235437685b70d76 0x5ca730c4c3187e 0x3b6c3fb871102da 0x1fac3e787f50ffa))) (q (q (w 0x16dc73087f90f56 0x398626188db0dda 0x34bc0768d431689 0x3b4a7b7c19f033a) (w 0x1aec48d8c45019a 0x30fc26188d5059a 0x3b4e0ce89a0988b 0x3b6c7b8c7f713b6)) (q (w 0x236c62287ab0f9e 0xd7c4d04c458986 0x37a27bac19d1ee7 0x30c06687a102a6) (w 0x1e826f4c869102e 0x1ff447f89d51eba 0x130c3f188691bd2 0x3d963078f649bd3)))) (q (q (q (w 0x11740ce8a411341 0x6bc1b985849eef 0x353c44843738c1a 0x3de606680ee8c1b) (w 0xbd417787a71006 0xacc73e80f09ef7 0x1c47bd8803118e 0x265273ec7e9107e)) (q (w 0x2d143278d3d0bce 0x1c5c06180c908b2 0x3dee29d85491236 0x3df63d0809d0ff9) (w 0x3aac3cd842f14c9 0x30c06684590f26 0x10c46c44f7f9236 0x3e065328d351836))) (q (q (w 0x1c5c2a480290fde 0x3b6c3fb853b0e22 0x3dfc3fa8b650f56 0x1aec34e80031efa) (w 0x235416685b7187e 0x22d41e083a911b6 0x3df6376868f0986 0x22bc0ca8bdd0709)) (q (w 0xd1c2a8855706be 0x1e24755879b054e 0x30c06684590f26 0x279a5eec2710512) (w 0x3dfe3678eab8bce 0x3b6c44f87f713b6 0x20ac35d8bdd0f56 0x10e427d88db187e)))))) (q (q (q (q (q (w 0xb341718f7d1e82 0x1bb446a8c3f11b6 0x3343d34bdd8986 0x3e0e16682f50512) (w 0xaac68e8f551465 0x195c14c4f859006 0xbbc15588df030a 0x1eac04e87889f0f)) (q (w 0x236c7b282cd14ee 0x3e2626188d5187e 0x3a0406681530f4d 0x336455a4f8b91d2) (w 0x30c22c864f085e 0x3e36463891b0602 0x380202cc09300b1 0x380644189e70602))) (q (q (w 0x20ea7c7c0b701c1 0x194c65a4f919eea 0x300c46888ef171e 0x3c62468c5930b9e) (w 0x1ad42ea8b8f8caa 0x204626188111472 0x3adc65ac3230a6d 0x32d46964f938d6a)) (q (w 0x195478c84530e42 0x204626188111f26 0x2f5c65ac655071d 0xa4c06f8a390d6a) (w 0x1f546ec87ee9f27 0x3e5e30a86369f2b 0x37527c9c4c31f25 0xab47ccc4831022)))) (q (q (q (w 0x1c845c74f9b9baa 0x273a5c7c4c31d6e 0x164c6018eb78c96 0x300408c4f9d8986) (w 0x32d208cc4830986 0x130c51c86b50aa2 0x3d041c5838e9803 0xd0a1c5c4c31e12)) (q (w 0x19542698015074e 0xe2c1c789c103f6 0x3ada0fdc4c31e12 0x120c26186b51802) (w 0xd246ad8b308717 0x5c464789210e22 0xbe449c44d38a76 0x33ac32581929383))) (q (q (w 0x64e2cc82b104d2 0x3804598c4d708cd 0x3a6c79087d89803 0x3c8442a4cb588ba) (w 0x3492700c45d1d36 0x29c444c822f0e76 0x9c5a286db1a7a 0xa3432380b304e6)) (q (w 0x16dc47082cd1242 0x67c647854b0766 0x1aec17e853b02e2 0xbf4790885285fb) (w 0x117474d8cb51c02 0x34c7ac87f29a4b 0x1aec30b866d1a4a 0x33a61808ce89a4b))))) (q (q (q (q (w 0x1fa2700cd4f10f5 0x3d063ea8eb793c6 0x191c21885f309a5 0xd327acc8991a7a) (w 0x2ccc38f88171606 0x146c50587030946 0x3b643c9813f15ce 0x32cc29d869d1eb2)) (q (w 0x1c441d985b70e6a 0x3d047a38c8f02e2 0x282e30b845d1a96 0x20ca599c2e90fb9) (w 0x2ccc1418cd705d2 0x134a505ca0b0506 0xd2c27583931506 0x323c0cf8f590766))) (q (q (w 0xba41e688551476 0x20bc41b8b2710c2 0x282c40688570fb2 0xa0c69286170d3a) (w 0x134e1748862833f 0x34940cf8d4f10dd 0x11746a58f1c833f 0x282e0a4879a906f)) (q (w 0x67c6928d4f106d 0x2a0e0a48b249477 0x1c4692c13d01e1 0x1e5c41787d91e3b) (w 0x28ec0cf87f311fe 0x28ee09d89b8833f 0xffc256c4ad0a3d 0x185c33680d29eb3)))) (q (q (q (w 0x3e7e0a4878881a7 0x34a7c6c3471f19 0x32e265ac7e9196a 0x1f547d0ce3906be) (w 0xe843ee83471e12 0x1a4417982ef197a 0x300c47786530caa 0x26327d1c7a90b9e)) (q (w 0x32d42708fa30946 0x67c2e78ed90f16 0x3c247d0883e996b 0x32f41d0887b068e) (w 0x195434882f305de 0x300c47787cd0ca6 0x2fea7d0c5cf05b6 0x3c827d1cfa10946))) (q (q (w 0x3c862e788e1197a 0x3c847d2c13f0f4d 0x3c867d18fa109a2 0x3c8679080d31005) (w 0xa0c41b828301a5 0xc1445840d39e42 0x32141388b0f1a0e 0x1b1447782cd16c6)) (q (w 0x34c2708c030d02 0x1fbc4ed8cb8906f 0xe845d383470c6e 0xbbc1798cbd0f56) (w 0x195432988ef0b9e 0x179c41b8c030d26 0x138460186810d82 0x524777483781a6))))))) (q (q (q (q (q (q (w 0x13447cf84d11c72 0x1e240a587669163 0x3a9c00b800d0026 0x1b042f3863704da) (w 0x173c4588a3d0d02 0xaa3c4c4d109c2 0x1e22458c0ab0436 0x128c28d851707ee)) (q (w 0x34e06984e1106e 0x300c47786531921 0x34c65a47898b9e 0x2c147a940d3833e) (w 0x34e06987d9033e 0x3b6c3c58f7b0fb9 0x1fa43e782f5113e 0x16dc16687db0f52))) (q (q (w 0x8742f083c10752 0xb3440f82d2833f 0x3dbc3fb48378b6e 0x152440187ab1db6) (w 0x200c76d87f70a76 0x67c41b87f50f56 0x8742f083a90b6e 0x2c1609f878a833f)) (q (w 0x4fc3c64c9185ea 0x67c648883705ea 0x3c5c401419f9e62 0x2cca41bc86f0fd2) (w 0x2a2a599c7e313ea 0x3c5c1694cb585d2 0x1b045998cb5059a 0x1954340883709c2)))) (q (q (q (w 0xb340cf88c90d62 0x26320cfc0d305de 0xc4c30786cf09ae 0x98c04b802a85a7) (w 0x52c1fb8769012f 0x26f428d85170276 0xb8c1798a7705a6 0x11743d48ed50f16)) (q (w 0x52e26684d10946 0x2c4417e8ce11bd5 0xb4e5b683a71bee 0x29dc44f860f0d9d) (w 0x3c6c3d542fd85e6 0xb3417e860f8f76 0x9cc1118d6685fb 0x5c44908a770c8a))) (q (q (w 0x1f3441488031122 0xb3416982fd10de 0x135c27084df09b2 0xac3078262906f) (w 0xb3417e83f1028a 0xae17982e30276 0xb4c0158f2d1005 0x207c32086e48057)) (q (w 0x2db45dc8df71242 0xbf6461892085a7 0xbcc171809714ed 0x103c3b587ab012f) (w 0x3cfa207c3f70ffa 0xbf43dd8869012e 0xfdc01582d3081e 0x20dc28d85170276))))) (q (q (q (q (w 0x13340a582ef059a 0x67c25184d1097a 0x4fc5fd402b81a6 0x30fc46a878b0946) (w 0x1e2c0a48f6c812f 0x8c43ee82e911fe 0x1a0436286c113ea 0x1ae435a85b70caa)) (q (w 0x1fa43f187db0fa2 0x67e22e8097137a 0x128c2688b050a35 0x117404b89bd033e) (w 0xb4e7898816833f 0x1e9c17ec0c31df9 0xb4c40188ff13aa 0x1ad443785b70caa))) (q (q (w 0x67c78688d50d72 0x21a44fa84d2881f 0x134e35a868109c2 0x16dc26982d31969) (w 0x138436086550d72 0x512169c6b50d02 0x3b409d8f9f1202 0x1b14180861b0186)) (q (w 0x195434082d311fe 0x67c336845d0d6a 0x34c015840f09c2 0x5166cc85e08057) (w 0x282c2f481490f41 0x3c34015419f85d2 0x32472386e68057 0x246c38b85e7050e)))) (q (q (q (w 0x267426b86cf04e2 0x1f740a588c90b6e 0x6f4670878b0f9e 0x1f8c3f482f505de) (w 0xb342a187d10f52 0xbbc78f87fc8297 0x1b8a169c0d31122 0x9c448d8b0f01a2)) (q (w 0x20d455e40d19a0e 0x1fba068cc5901a2 0x342a207c92b1996 0x32cc34e8ad918f6) (w 0xa1c0db876c89a7 0x395416684d304e2 0xff46b8851b081e 0x1e6a0dbc2ef0a3a))) (q (q (w 0x103e17a8e8f0cce 0x6da269c2ef1ca9 0xac0a582d309c6 0x3484207402b81a6) (w 0x6de648802a8297 0x1a34151879f0e11 0x10c424888730c7a 0x145c20480d10722)) (q (w 0x5ac48d810b0226 0x1b6439486e30dc2 0xa1c0b78c591a0e 0x1b3a068c271161e) (w 0x179c11485fb1d7e 0x144c3ad86210c52 0x34437084d709be 0x2c3c48d8c590192)))))) (q (q (q (q (q (w 0x52c138828702de 0x32646485b7059a 0x324068c13f09a5 0x32417a8fa48193) (w 0x34409f814a8193 0xac06484d11f4a 0x1fa2015c1b705a6 0x3c3435a4097812e)) (q (w 0x2ec2064c02b0d1e 0x2efc3c240d189c6 0x2242085c89114c6 0x3c0408540d181a2) (w 0x42e3e686b90b6e 0x4ec08584d11f49 0x200c47f8fa48217 0x25c06480d10216))) (q (q (w 0x342a015c0d30056 0x321434e8ccb1ad6 0x24a46b8851b16c6 0x35a204bc4e10a3a) (w 0xbbc04b82e91516 0x13840cf88dc812f 0xac04b82ef05ea 0x18fc44c409781a6)) (q (w 0x264c30d40c993ea 0x146c25186b50caa 0xac270866d08ba 0x2e0c35a402b812e) (w 0xae0a1802a812f 0x363a068cbad0f55 0xdcc6fe410b833a 0x24e432586911872)))) (q (q (q (w 0x14fc3d486b517fa 0xbbc66587f2827f 0x52e01582f50f2e 0x2c240cfcf5b1265) (w 0x5cc42a86670c12 0x7fc3478857101a 0x216c3ec88530bc2 0x23841e285b701a6)) (q (w 0x52c34786b5164e 0x21840698a970056 0x42a015cd4f0056 0x30c6da414b8bd2) (w 0x6de2f48d6882e7 0x12d2169c4050959 0xd2c55344059aee 0x934479406980d2))) (q (q (w 0x12d60328ac88923 0x234a032c0651331 0x2222269c5eb06ca 0x30c3f6451396c6) (w 0x183e286802a8bf7 0x157c2b0853f0b41 0x7141a385b702d2 0x93c0378a5f0c52)) (q (w 0x1a2c5438b4080df 0x1a360ca89968c37 0x2af2372c26703a9 0x205e28e851b094e) (w 0x18e240fc35b1a4d 0x34f443848379d5a 0x16a447148738b52 0x8bc5f148998b4e))))) (q (q (q (q (w 0x21cc69e8a710e0e 0xe0c011834e90e7 0x194c2c248e3870e 0x24a61af8c009203) (w 0x10124cbcc3f0f39 0x35c423183cf0862 0x138c233851d0a36 0x1a7466589970006)) (q (w 0x33c06386e2932f 0x265e0a18996933b 0x297e28e837f08cd 0x297a531c7af0ff1) (w 0x2d6252fcf591b3e 0x35c423383cf094e 0x12b254bc51d0a36 0x1cc54b8d9f080e))) (q (q (w 0x1b6c36c86e914be 0x1e32039c01f018a 0x298c03987af187e 0x3b407880c30f82) (w 0x50c00181b50d3a 0x240a039c60f132e 0x147428d8d710862 0x352c289846708c6)) (q (w 0x3b407887c1003e 0x1cc001845d0d3a 0x117c2b540738286 0xa42a444078c86) (w 0x84011854e895b 0x541a285588a27 0xf9400c8f09001e 0x315c319876f0e42)))) (q (q (q (w 0x2592307c5cf04d2 0x130c757825b1542 0x1ba633682b301a6 0x18e406186071e09) (w 0x130c09d852b01da 0x96c68886551e32 0x37f45c98dea8c0f 0xc041208639082e)) (q (w 0x1a446888607065e 0x130c17788df04b6 0x34c26186e91382 0x1ef469787b081a7) (w 0x167c06987a90f76 0x353c4d740d38cda 0x28e4177802b01a6 0x34e01580d30b9e))) (q (q (w 0xe82374c35f12dd 0x37943f443a19d72 0x1f8c03987db1cc2 0x3adc61f8e068edf) (w 0x240e3ee87d50f9e 0x18344b2c0731889 0x259473e81b70c1b 0x33c30d49978cda)) (q (w 0x13d40388d6b01de 0x1fdc4b2887b07be 0x205443888751066 0x240c01580d3132e) (w 0x1dbe3b787d48c37 0x3ddc7ba814b107d 0xac26188db0ede 0xa54743414b81a6))))))))) (q (q (q (q (q (q (q (q (w 0xd1c09d855d02c2 0xbbc76286e91372 0x55477442958186 0x299c3618a750602) (w 0x3d0414a883f0bd2 0x16840a58bfd0c1a 0x16dc34088db0cda 0x130c46f82ef1472)) (q (w 0x34e069802b0c36 0x1f74431817313a9 0x52e01584c31066 0x20cc0a5817317f9) (w 0x130c17780d30fba 0x3642069c61b0056 0xb34474414b8186 0x215c40680cd02ee))) (q (q (w 0xa561ee8f6682ef 0x34ec538822f02ed 0xa543f9882f0a76 0x9a43e984d10f2e) (w 0x1cc069866d10a6 0xb347c68b5282ef 0x130c37688d50b6e 0x1f347c18f8a852b)) (q (w 0x9c44638301052a 0x183613482958986 0x1834418892910dd 0x276c600460d9a9e) (w 0x1eaa376c3dd0c37 0x1bb47c2476f9da2 0x34c30684c31a9e 0x3004430417782ee)))) (q (q (q (w 0x216c417835f15f2 0x11e2306c07310a6 0x9c426182951d0a 0x34f435f88aa852b) (w 0x11e40db883888f3 0x11e43e6829488f3 0x37943d84295918e 0x1ff223cc7c30f9a)) (q (w 0x2752376c7ef1bca 0x1bb438c87d39eaa 0x3df423c84c31f0a 0x18347be829500e6) (w 0x3774437429580e6 0x3df414a88691062 0x336a14ac0730c1a 0x37c223cc073187e))) (q (q (w 0x34a306c7af1eaa 0x29920bbc177052a 0x19c5c2429595e6 0x23bc0028d048ddb) (w 0x3a0c2e785950986 0x3e245ee40058c2e 0x1ebe6ee885a8e33 0x9a462b8c111ec1)) (q (w 0x155240ac5950b9e 0x279c46e856708be 0xa9c23c88610bd2 0x216c03988c704e2) (w 0x386a22fc073102a 0xd7c4d080ef032a 0x22bc64c80c3105e 0x6143c782ef0556))))) (q (q (q (q (w 0x1cc3db845f0fe6 0x54c63187a688bf 0x1f347c18e810276 0x9c44638c010602) (w 0x1cc002871888f3 0x117c26184788aab 0x20fa23cc35f13c6 0x117c23c8d4f0aaa)) (q (w 0x1c647c3880288f3 0x117c00284c300e6 0x1556069817708f2 0x220c4f386bf08cd) (w 0x3e1c6ee87fc902b 0x11e422f80050986 0x23a47c387ee91d3 0x117c26184790aaa))) (q (q (w 0x266a0bbc0d302ee 0x1be437e86d915da 0xb3404e840e88bf 0x130c46d88d50fee) (w 0x276039817710aa 0x23ec3fb87d31a39 0x130c069809d10f6 0x5dc431807310aa)) (q (w 0x1c647a587f6813b 0x27400284c31f0e 0x34c039817710aa 0x1edc3068860800b) (w 0x1401582e91a9e 0x207c233402b80e6 0x276174800480e7 0x1474e89d510dd)))) (q (q (q (w 0x34e015809d0986 0x237c12d8607065d 0x94c18084c305de 0x130c4e0800501a6) (w 0xbe47af809d0056 0x34e04e802b0986 0x130c069816116bd 0x20fa069c02b013a)) (q (w 0x3a6c0bbcf071b6a 0x353c015800508ba 0x1162069c0d30186 0x86432a85e11a5a) (w 0xbbc5af88df0d72 0xac04e840f8986 0x30c0bb447981a6 0x15560ca876c82ef))) (q (q (w 0x188c11c86bf0afa 0xcbc0a28247072a 0x94c07683010276 0x3b1432585b702ee) (w 0x236c46f8de90d72 0xac261800505de 0x274061866d0b46 0x2702069c0d308f2)) (q (w 0x1e20a2c1f903ea 0x2c5c0aa8d930096 0xaac68e82691216 0xbe40a289730ede) (w 0xac26180050b1e 0x5de069809d0506 0xac68e8f55081d 0x34e0bb80d3013a)))))) (q (q (q (q (q (w 0x2ff20bbc13d1371 0xac04e84c305de 0x36d409f423981a6 0xbbc35c85db0bba) (w 0x27426182390186 0x4fe00280d30056 0x1e4475283731271 0x35c06f85db0bba)) (q (w 0x2ff435c864b0d22 0x4fc3d882ef11be 0x14069853f013a 0x272002c02b0986) (w 0xac26180051f0e 0x3e54418400581a6 0x3243f4402b9066 0x1f643ee89bd0fc6))) (q (q (w 0x30fc79c409d88ba 0x34c61b809c81a7 0x143ec87e50faa 0x3dd461f8f3a827f) (w 0x3cc443d423984e2 0x8e611c8f7510aa 0x16dc6328ed90f25 0x4fc11c882f0056)) (q (w 0x4fe7ba87ce8057 0xac3fb82398fde 0xbe627080c88057 0x11e63f78cd70f9d) (w 0x21aa2eec6df0e19 0x3e643f24607956e 0x14303460d800a 0x181e015860d1f36)))) (q (q (q (w 0xac3038f990ffd 0x3cc444a402b800a 0x1f947a887a28c0f 0xac47f800510ba) (w 0x30c2306c02b05ce 0x1e8c38cc4090292 0x23fc002885d111a 0x29942f384068fa7)) (q (w 0x27423384d71b02 0x18343e98ed306be 0x269204ec35f0056 0x215401588ff1416) (w 0x20ea04ec09d0fba 0xac3e3800505ce 0x27604e80051076 0x143f28f9110ed))) (q (q (w 0x183424189ec8c1b 0x181a015c09d0056 0xac002845d1d36 0x181e47f82e8813b) (w 0x181c3d18d491119 0x3a42303c4e1000a 0x33845718609033e 0x27430388950cce)) (q (w 0x20ec3e2885d0056 0x317457b409d800a 0xb9e17382e8833f 0x27417387c705d1) (w 0x3e4c174409d8056 0xac2418dd511ce 0x38243d142e7813a 0x1417488ff0c0f))))) (q (q (q (q (w 0x34b42f0460d8186 0x274306840e8bc3 0x276173802b05d2 0x3a6c207cd4f1129) (w 0xb9c015845d013a 0x544299402b800a 0x21940b88734813b 0x13fc48f42e78b0e)) (q (w 0x21f420488988c1b 0x1f4e2c68bcc8f8f 0x15ae2d585a90ad5 0x11c240fc7c71069) (w 0x15b244cc43708fa 0x29e22b6c5ab0b52 0x54c29845ab8bfe 0x23a609880ec91cf))) (q (q (w 0xa9c396c1970e59 0x240e13880c7019e 0x15f42bd80570361 0x24e616f8ba69217) (w 0x39c25082c10171 0x1ad425c86910872 0x2e625c85310d22 0xb060b281670cbd)) (q (w 0x12e62eb82f30d71 0x39a4b2c0050f69 0x10dc23e8ae501c2 0x34b468483a692e7) (w 0x25cc26182f502a6 0x5c3da847d126a 0x269c11281c4932f 0x1f524cdc17100e2)))) (q (q (q (w 0x38824d7c98b1406 0x4f43c949bd861e 0x275607680ef00e2 0x302501c06b140d) (w 0x13e405c40c189fa 0x1ac43258ac28173 0x298e00480e294bf 0x299e304836f18d9)) (q (w 0x1b9e2e085b90dcd 0x29d6078801f01d9 0x15ea53cc1550159 0x2a5e331853f0b12) (w 0x2a865d5805719b9 0x2ade78484c108a5 0xb5475d4ac39d4a 0x2b662c78e649593))) (q (q (w 0x29460c58a511345 0x15c2579c4a50725 0x15c6078803f0082 0x11c257cc0dd18a1) (w 0x6a582c3410686 0x2c5e25184af15b6 0x2c9e3568df30d49 0x1572037c40d00dd)) (q (w 0x1a146de4b338b12 0xd9c3104b418d0e 0x279c567846696bf 0x54c170832c959f) (w 0x2e1626b8a209707 0x3922484c5991211 0x1f5a5d6c2ab12fe 0x2ee63f88bb18002))))))) (q (q (q (q (q (q (w 0x2efe0b181670b01 0x2f7628285031bed 0x1ce25f1c0050fe1 0x9a473c4bfb934a) (w 0x59c0b18a5297fb 0x30462cb87ba94a7 0x30de34784370581 0x38b261cc5cf1865)) (q (w 0x1a5479a4c458762 0x116c25186ac98a3 0x3216262812e98af 0x32460b381610ab5) (w 0x151e1a3854718ad 0x30da5edcbe117b5 0x19a41604be18cd2 0x10f41d34c378d02))) (q (q (w 0x32663478a3c98af 0x59c0b085cf0abd 0x32e61ea88f2996b 0x19a41f683f319d9) (w 0x33862048cf2997b 0x1882676c3791131 0xf841bc4cf39b7a 0x342e1668bee9a0b)) (q (w 0x3463d582ef01a1 0x285c4698c110f51 0x1eac5d9829e942f 0x59c0b089d29823) (w 0x25324e9c55b0bc6 0x5c2c2836f18ae 0x59c0b18013001a 0x315e589855e929b)))) (q (q (q (w 0x119a693c4e91de5 0x7b44e94d3d86b6 0x1f2a4e9c16702c2 0x352606180e9149a) (w 0x157a0aec2ed02b9 0x942497c359125e 0xbd469645dd8bba 0xac46c887389aef)) (q (w 0xe646bb869b1226 0x2e8c1ab80c301c2 0x1cfc14181f908a6 0x11fc009800d002e) (w 0x35de33284370582 0x1ed26c9c0e108ad 0x1c4c1284d9989c6 0x3c41c9807100da))) (q (q (w 0x1efc3d685110956 0x37ce0a1851e9bd3 0xf6c5a389cb1bd2 0x18a431082291de6) (w 0x5c39f85b90812 0x37a63e48013001a 0x12ac47987e11821 0x1a9c35282cd095e)) (q (w 0x1eb40b0801302ca 0x38c23d4c118f7e 0xd1c1c183591c0f 0x59c0b085b70abe) (w 0x343ac843709ae 0x304270dc013002e 0x102470d86a7136e 0x10dc16086811de6))))) (q (q (q (q (w 0x4c00b800d0eb2 0x315a4dbc7c91bd2 0x5841e683db1e12 0x13744db4c1182ce) (w 0x10dc16086951822 0x5c00687590cd2 0x10247798de90026 0x18a41148620936f)) (q (w 0x3bcc20489b71c36 0x5c00687590cd2 0x4124dbcde90026 0x3046009801701c6) (w 0x18242db8f090abd 0xe646284c578c42 0x179c62b4c51873e 0x26da62bc16702c2))) (q (q (w 0x1a6a4dbcef309c6 0x19946dd82c1073e 0x33ca70dc43703f2 0x17a453d83050616) (w 0x4c00680170ebe 0x33ce3e687c90f5a 0x184c2f1892f0b09 0xb0434d839f0732)) (q (w 0x1d6421b8cf30cd6 0x1f3426d84e109ca 0x7b430b8de9136e 0x584009800d002e) (w 0x7e40f9816702c6 0x3ba497cef30812 0x2fec0a48ee11a92 0x2efc2c5873900e2)))) (q (q (q (w 0x185c335894d13be 0x584773840903e6 0x13843ac892f02ce 0x5c0068ef30f9a) (w 0xadc38049b78026 0x1dbc48d8d6d0e1e 0x2dec2d080e904a2 0x254460b8c910712)) (q (w 0xed42e185b70766 0x189c2e6862112f6 0x1efc3d686170cda 0x150c497869d0812) (w 0x17a477984e509b6 0x3400b89b70ebe 0x285a2e1c7cd0026 0x11fc4ad847106b2))) (q (q (w 0x17a42e187c50cca 0x1d6421b89b70ebe 0x3400b87cd09c2 0x170e77984d70026) (w 0x1cf22e6cbe11b31 0x18842dd870f860a 0x1d7c29d85e91c9e 0x139426d84090f5a)) (q (w 0x17342e1873f0f9a 0x3400b8ef3125e 0xc2c2dd473d8026 0x26de3618621060a) (w 0x1bf4498803f034d 0x2e841c381b50ede 0x15f41d483590b46 0x17c435f894d0b0a)))))) (q (q (q (q (q (w 0x58c33689b70bce 0x10243df87ad02ce 0x170c39f84e509b6 0x19ac16086810ac6) (w 0x13843ac84370e7a 0x3bcc30b85cd0f9a 0x24bc0098017001a 0x9c42668d76936f)) (q (w 0xab44ef8763129a 0x1f1423f8ab108e2 0x10dc39e866b136e 0x1f342e184e10eb2) (w 0x5c30b892f0b9a 0x135c0f98013001a 0x1d7a2e1c7b11de6 0x198c3da87cd1bca))) (q (q (w 0x5c4f08ab10cc2 0x170c3db8013001a 0x5c009800d0f22 0x4c00680170e7e) (w 0x33c0638d788b9b 0x3644564819b059e 0x1eb44cd89a71286 0x9c403881710f7e)) (q (w 0x19d440887c90e7b 0xac439c85c30f6e 0x1e442e682ad0ec6 0x4c00b800d0e7e) (w 0x24be2e187b7139e 0x198c3e48ddb0ebd 0x1ce4241892f1022 0x173415682b10ec6)))) (q (q (q (w 0x4c00680170e7e 0x39ea2e6c5c30f6e 0x13e434d492f8562 0x10dc16081f91c36) (w 0x13fc608494d8cca 0x253405c8996934f 0x1d6455882ad134e 0x1d7c49787391eea)) (q (w 0x170c3db8483193a 0x4c00685cd0f22 0x38c23a45cd802e 0x28e42f08096925f) (w 0x28ec68445e18986 0x178405c8f090f22 0x30c23e84c3126a 0x3b445028739053e))) (q (q (w 0x5840b281ed0c2e 0x1a742e187b703e6 0x173441180050eb2 0x17860098017001a) (w 0x162c3c881770e71 0x30c51387bb13a6 0x6c35484a308aa 0x1edc23e82cd0f92)) (q (w 0x5c00685e10b86 0xb0434086170026 0x14c24a6c4370cd6 0x33b24d3c4f9096e) (w 0x24ba4dbc39f09f2 0x192c4db869b09fe 0x170c3db847d03f2 0x1a6e0098017086e))))) (q (q (q (q (w 0xf541a383830f21 0x12a46de845307a2 0x1a9c18583050946 0x1a0c4598a450d52) (w 0x6c3d686690f9a 0x1d7c21b847d059a 0x1f242e187b7129a 0x4c00b800d0bc2)) (q (w 0x26dc34d82c0936f 0x1a6e2f08437129a 0xa9c1ea81971681 0x2fbc320846308ca) (w 0x25363d686a90d5a 0x1c46da811301e1 0xaac39c894d0f22 0x1a6c3da82cd0036))) (q (q (w 0x5c00685e10f92 0x382400d45e18026 0x5942f0829d0186 0x5c009800d02c2) (w 0x17847ae829e8bc3 0x3400d816102ca 0x6a2f0c013002e 0x16dc52d469b827a)) (q (w 0x58c0b086e4929b 0x26de2628af88dcb 0x17840b0816502b9 0x1450d87c882bb) (w 0x4c2e688230f9a 0x24a42f0c00d002e 0x277e744837693a7 0x16e43dd8c5118ad)))) (q (q (q (w 0x208c00287c90c42 0x277c2c285e70b9a 0x1ef4333845d098a 0x1edc0a9879113a6) (w 0x5c009800d0b86 0x1eee0b181670bc2 0x118c6cb8d0b0255 0x329c1d38d6b010a)) (q (w 0x4043b384d709f6 0xfdc20083fb081a 0x277c2c286090f76 0x1e444e987bd0cce) (w 0x58c0848153098a 0x1efc3d681f902ce 0x208c00287c908ba 0x4c00b800d0b9a))) (q (q (w 0x7e62e187b70bc2 0x173626084b7074d 0x7e42f0cccb0035 0x5c006815d0ec6) (w 0x19a449741f98026 0x10dc23e87ad89fe 0x5c00681f90eb2 0x7e62e187b70026)) (q (w 0x1d8c0fc88fb0f99 0x4c00b800d02ba 0x1994240847082bb 0x170e2f48d6c83f3) (w 0x1d023ddc47d1b0d 0x8f4309474182ba 0x115a3dfc5810af6 0x4ec19849d388fe)))))))) (q (q (q (q (q (q (q (w 0x28ee15688f4942f 0x114a403c80716d9 0x170c3af4bbf88fa 0x1d225f7c30d0cd6) (w 0x135c44d8509126a 0x1aec1d1839d067e 0x1e425fdc15d061a 0x2fec44c8d871a4e)) (q (w 0xe741a083a317de 0x7e25f7c15d072e 0x24ac7524bfb89fe 0x13fc6c384d70286) (w 0xe741d18bef0e96 0x1e42608c15d072e 0x5741a1833f1ac6 0x1eec0a180ed0186))) (q (q (w 0xe8c1ce839708e2 0x5741a183411822 0x1eee5f7874b0cd2 0x114a517c0c3145d) (w 0x5d44f84bef898a 0x11624f8c9c705aa 0x304625184af1766 0x30a2628c2ad0cf5)) (q (w 0x1c5c7c04c57855e 0x14ec2a4834b0692 0x165c39f8ced8b72 0x1d7c3a083350e6e) (w 0xe743dd8b3f18ae 0x57438e83a3072e 0x165c49b4cf38e92 0x33cc6eb874a9a17)))) (q (q (q (w 0x1d0462b875f06be 0xe5c1ce87bb167e 0x32ea679c15d0746 0x1d2c455868f09ae) (w 0x37546c38cbb85f2 0x1d7c157861719e6 0x1eec59f874118ae 0x5741d18397073a)) (q (w 0x120c0b9845698af 0xcfc1a18c570e72 0x1ce2679c15d0e82 0x361c3a08c5719ae) (w 0xe8c1cb839d19e6 0x6544b44c5782ba 0x1d8c3dd8cf919e7 0x1d7a6a4c34518ae))) (q (q (w 0x1eec59f8d4914ca 0xe5c3a083a3073a 0x120c1c74d4982ba 0x2fbc6c9438f9b0e) (w 0x17c7354d638906 0x10cc26f8d9f0db6 0x15241a583490862 0x10242dc88ab0c86)) (q (w 0x1eec59f83350e3a 0x342c39f8d631b0e 0x35243a48617068a 0xe7419f834318ae) (w 0x1d040ae83a3072e 0x1d7c7378cf89a17 0x191c3dd83451a16 0x185c65d4d0b9a92))))) (q (q (q (q (w 0x315c68582e90ebe 0xe5c1ce87bb167e 0xe3c3a0815d0746 0xe7419f83a31a16) (w 0xe3e0ae8343072e 0x120c5f78c571b25 0x32ee0ae833f0686 0x145c251817308b1)) (q (w 0xd0c19f874b09c2 0x1eec59f838f0e72 0xe7465d8d870812 0x1d040ae83a3072e) (w 0x315c2fd87629a17 0x2a926a4c38f0e72 0xcfc6a484590946 0x1d8c0b8815d0686))) (q (q (w 0x16e41c7873918ae 0x16246ef875e9a93 0x1a746a48b6d126e 0x361c19f83450c2e) (w 0x1d043dd8b3f1976 0xe741cb838f0e72 0x36b25b6c15d0746 0xac3478db30b12)) (q (w 0x32ec6858b6d0e92 0xd1430b8c57071e 0xe743dd8b3f067e 0xe3e0ae83a3072e) (w 0x361c2428f0d08a5 0x1eec59f8343067e 0x5741d18397073a 0x3344d64b6d871e)))) (q (q (q (w 0x128c262801b05ae 0x32ee4948da298af 0x289c3538169100d 0x17a469d4807851a) (w 0x1eec6d18b3e9a17 0x5741d18397073a 0x72c1158d6e9a93 0x17a44fa85731166)) (q (w 0x201c1678d4906be 0x32ec3a58683138e 0xd1462b84590186 0xd0c19f83350e3a) (w 0x1eec59f80050e92 0x5741d18397073a 0x2db43a0838f1046 0x27d42038a64900f))) (q (q (w 0x1d2434187410bd2 0x2cfc1c78823000a 0xe8c1cb839d0f76 0x38a44794c5782ba) (w 0x12c425482d105b2 0x128c22c8bb31977 0x1cfc4e185b9144e 0xf7c62b875f1c06)) (q (w 0xcfc19a871d0d06 0x2cfc00287490686 0xe8c1cb839d0f76 0x1d041c7882302ba) (w 0x2ecc08a80ec87bf 0x289c25184590186 0x143a483431386 0xe5c1ce87bb167e)))))) (q (q (q (q (q (w 0x1cfc1c788230746 0x4560ae833f1c06 0x69e1ad8e2b034d 0x337c23282a70456) (w 0x18fc3428bd5117e 0x1cfc08a86410c7a 0xcd438e875f1c06 0x2cfc0028749067e)) (q (w 0xe8c1cb839d0f76 0x1d041c7882302ba 0xf7c3a589290e72 0x2cfc39c88070ec6) (w 0xe8c1cb839d0f76 0x1d9a08ac74102ba 0x444354438f9ed2 0x116406180ee87bf))) (q (q (w 0x5741a1833f098a 0x6a39cc74100e2 0x1c45b687391a4a 0x6a08ac741022a) (w 0x136428b47398222 0x13f402a47418812 0x201e27c80548f77 0x1a5434b8ec318d9)) (q (w 0x320c2fe858f0ca6 0x315e31f846496db 0x1a9a636c6951e65 0x352608d8dbd05b2) (w 0x16026b1c4231b99 0x35de2c3853f1cda 0x296c6cd8cbb144d 0x1b6265dc5b90d06)))) (q (q (q (w 0x231c3774d93818e 0x36126ccc00315d2 0x115a6d6c8ed1eea 0xa8469ccc5d1a72) (w 0x106420f8b109b67 0x37962c686389b9b 0x37a606381711d99 0x22e624181191171)) (q (w 0x19541e08c050ced 0x115422d88c50c9e 0x2e34327867a918b 0x2f2c22b4c05855e) (w 0x2abc66a88969c07 0x19ec33f85991122 0x21ec29d8c05052e 0x60c157816918e2))) (q (q (w 0x225a602c18510de 0x22944304cd599c2 0x214441f835f0906 0x99c0ee4e1b88fe) (w 0x16c0784e29855e 0xa5c5d681ab1c52 0x1e1444a85910f9a 0x1d40d68e289c57)) (q (w 0x1e1471588f70e96 0x22542c882af0306 0x386c43d8143117a 0x3014241883f10c2) (w 0x115a602c8951006 0x19ec33f864f183e 0x3d1c3f44e1b8906 0x386c715c8611c53))))) (q (q (q (q (w 0x225410a8291052e 0xa46255851e842b 0x120c7154e1b87fe 0x16ae1b785aa9c5b) (w 0x38e643d8f75107d 0x2bec3f44e479936 0x393e2578cfc95f7 0x36ca57dcc0515f5)) (q (w 0x239414d867d0cba 0x5243d382ad01ba 0x301410a8e2d15f6 0x235a10ac8951006) (w 0x27844288d851eea 0x19f63f482ad1476 0x218246bcd4d112d 0x301471682150cfa))) (q (q (w 0x1e9a10ac8951006 0xec22d84c5124a 0x21ec44b85890322 0x21447238f751172) (w 0x5a44e78d39086e 0x36b413884830506 0x2e2c43d467d8fd2 0x19f401b81910b12)) (q (w 0xa0c0b48dad139e 0x19f641f87e900e2 0x3b7a472c0c30515 0x3d1c43049258076) (w 0x19f63f4867d15f7 0x301605783e70149 0x261a33ec67d1129 0x239469c4d4d9a72)))) (q (q (q (w 0x9c432781690cde 0x23960b488ea8cdf 0x274a69cc4df08cd 0x31c6ba49d3886e) (w 0x2ac40e7895a9c5b 0x27846a388609c8f 0x352c2334e55907e 0xd7c33f848310c2)) (q (w 0xac441f8eed10f6 0x21ec72a866f10a2 0xac47238eed10a2 0x85610a867d112a) (w 0x21ba337c0cd11d5 0x19f644b8891128a 0x1fa43d38177107d 0x5de061818501ba))) (q (q (w 0x200a307c5950c1d 0x30c0b4817711d6 0x124c1f48f0882ef 0x19ac21b843f08ee) (w 0x15ec1f78470887f 0x31c40144778cd6 0x1fa439981850db6 0x1c402f83ff09ba)) (q (w 0x3c453a851f0a36 0x20fc414888901da 0x10dc0a184550946 0x1c43f44e4782ee) (w 0x4f440180f1030a 0x5a426287a70cde 0xfe428f466f88aa 0x21840a184a31c8e))))))) (q (q (q (q (w 0x10dc41f84550cde 0x1c45c5417782ee 0x2e2e5e986da8cdf 0x2bea723c14310c1) (w 0x363257dc17708fa 0x250c18082cd04ce 0x1e9c0368785118e 0x6144018c6301e2)) (q (w 0x5a40a18afb0fd2 0x5dc23e8861107e 0x2bee74f8bba82ef 0x2eee26784bf001d) (w 0x27f6335836f13f9 0x249426084b7001d 0x2be406189d4924b 0x11f421b84c118ba))) (q (q (w 0x2c4425b8a1895f3 0x27f4492819115f2 0x10dc714886108fa 0x2f2c22949258fd2) (w 0x286623e886f086e 0x1e9c09e89931c05 0x10dc0b48a19098a 0x11f4492887b10de)) (q (w 0x2e1c43d49259c56 0x24960bb89249433 0x184a0cfc437033d 0x99c2c780a90486) (w 0x21ec0ca85850b02 0x191429c853b054e 0x16c036854d0f0a 0x11bc236814301e2)))) (q (q (w 0x2c43a5446d868e 0x2f4c11583751aea 0xa9c152847b14ea 0x218441485090286) (w 0x191429d887b0cd6 0x6d421b81690a9a 0xedc236803b068e 0x21841ca83990786)) (w 0x67c23e883f06ae 0xee01d886f02d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(1,67),(2,16979533911),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,139103523110999),(28,120960776290437),(29,628942456661678467253219262590),(42,9076798002144061571207),(44,59848285179029953738506375),(48,391853304319385607),(50,29139809861637),(52,4169419077551936315397),(55,614090803484090946724127121425),(57,279806489139381418888289337348),(63,1117020816129425449),(75,1139531666500911292),(78,8302034753246813462673),(79,609136020754362200886062203014),(92,1139534415481471191),(96,8302007728900203085969),(100,4685981958111276752969),(104,139100570279988),(105,9408978980663082786856),(114,1753239),(115,1139534415280095380),(127,8302025724603659403412),(128,1013431975908999325),(129,9076770979996205965462),(130,136904097587350),(133,7382818857),(135,76170591758970140002320532),(138,80273342496881),(140,1139547610292166804),(141,1842030525603495980),(142,9408979023553701060770),(144,1013431976714756256),(147,66498483964537087903039633),(154,1130525566757953671),(159,6641584527903524724788),(162,1139543211641364661),(165,671091873372586025),(172,53332555735048),(173,2150098844208105591415719610859524),(174,1335409),(175,139105000063149),(185,9999818793),(187,1144040213863243902),(188,10773132750418941878276),(189,262473513614020486333089488900),(190,88255274414892394825711620),(198,810742502202318980),(199,1026915284316102788),(200,1026919682362613892),(201,76473745654666869259706534),(211,1182078345683406479799258878105598260983160838),(216,95668787273862),(217,126455515504774),(219,69826572509271),(222,1148557008569884834),(227,20771398479259925572409339057071931438),(228,91814120259625),(229,563017031214809165),(242,1139537711398051893),(243,508963389318750249),(244,37480611392548597034950684),(248,139104060448925),(251,262474118076930293647676858374),(252,9187491980683735875782),(253,76473007712840831697797300),(254,102266259734690),(266,139649050722424),(282,860289795288826018),(284,810740298816348212),(297,1044962115666501694),(300,855785096015511697),(302,72845455265533976401526920),(305,102266460979345),(319,9408947487359112798355),(320,102266662445202),(327,262474119257666047147497807878),(328,563003285104599072),(330,56630687899710),(337,56629010014249),(349,8892267480221159096456),(350,563012082607079492),(352,137455463973027),(354,9076798003793396162710),(355,12081062043),(361,508960089374457885),(365,1148557009375502556),(366,1819512526996881452),(368,103915527094429),(371,8892380109241955295273),(372,139103724535895),(380,4685981958111478079561),(382,10000015389),(383,88255311515560969450618884),(395,71335183677961894102401192),(397,62127776186415),(410,80273342496835),(412,262474421489161483201370275844),(413,13503584177088541343783),(414,262474119626695511910847709250),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,1459208065542299652),(423,1459221259950268420),(427,125358017388676),(435,279808000370424893023302664236),(436,12027664488512367419398),(437,98530332314965985013850118),(438,12027736550504854511622),(441,9076838540037728886919),(443,117661570228358),(444,126457663250566),(445,126458200121478),(453,1139547610292166844),(455,5387097861545668452381),(457,15053020595190753755202),(459,923326993851793540),(461,68723436593188),(462,932334193106534532),(464,4787215711312213245700122248380584),(465,986377388634980484),(466,126457663250575),(467,119860593524899),(469,364833905914200072),(492,38387453479846891496267846),(494,1148557009375109289),(495,4612235508161676812309),(513,30830486416546749686530052),(514,307041169708493860410606764060),(515,495452590235639891),(519,139654620708951),(520,2150173129678439523142843855552528),(521,1148557009375166637),(522,2271892347914856037619194541916176),(531,2535578531063748523536143618441232),(533,131956429430928),(534,1044962114592628775),(538,1801492083522560018),(543,4685803661782650067628055927636100),(544,9224371956933029240979),(545,314470623812366244741155962896),(551,8560320698775277699221),(559,89160972718468832767918086),(569,999917878962077846),(571,574474002033400409435856822470),(572,98967321583668),(582,441403896880578610),(583,999917878961823879),(584,18777495598732707710884516554229530665),(590,1013428677508309140),(598,486444291670188037),(602,22542136090629),(604,139104395952301),(617,508963389520404559),(647,1148548761964372158),(649,59380405968901),(670,138554573168781),(672,15436906723),(674,563009333827764284),(675,65287455058441276850929701),(682,11207950423),(690,4501505510174120886311),(693,7181492294),(694,7181492262),(695,7181475908),(696,56631425761287),(699,75264709141079201391853767),(700,9187550532977523703905),(703,1148554810352246968),(705,125358822563987),(722,8892402629996791070865),(725,74357830281905344760963279),(726,7181320242),(727,62129789599789),(728,67627347927078),(729,62129789706317),(730,508950742586228783),(733,279807395833728110513388732462),(734,508966136688746544),(737,69826572509246),(740,13429734148748914294828),(741,6510329948),(742,123709890871459),(750,32038674262801896899411984),(751,71637304344289428509073540),(752,702641815212294197),(753,1135039063399170220),(754,1135037413527748780),(762,314470321470415540720478142508),(763,277332120402588641210264829996),(764,13503584177088541343790),(765,671095724884533289),(771,136349911810068),(774,1148553160010948758),(775,1139543212245581993),(776,1080995317645164718),(777,1144046262788145326),(778,1144045712428351662),(780,283753167957860360),(781,9408875404469125963828),(790,9408947495606993428642),(812,124809335308436),(823,56629748113444),(824,1010196855158174857030877593632),(825,9187591057124946780308),(830,76776087785531365558550564),(836,69826371084375),(837,8523595835),(838,1564839),(845,702641815212294177),(847,436892599463755784),(848,72846082666534655126773920),(855,9076870067984973611171),(862,95668787273879),(871,140203706269886),(872,125355601207437),(874,178283314408939000453610389508),(875,1040422),(876,1769950938648330244),(877,1787965337157812228),(878,572024229798355023),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(882,828755251108651144),(883,20771479616315401206964439781539463174),(884,463918595274473513),(885,1121499673456427156),(886,55530236723205),(887,19949194611137382822494212),(889,9335169517714511872120),(891,3350821),(893,3252519),(895,3350823),(896,1769972931565568044),(897,14352044320389790793794),(898,1783483730447679532),(899,14499618272979467206722),(900,1819512527466643500),(901,120960776331412),(903,8523726907),(904,59380540940324),(905,3350833),(906,32038784983802034472189980),(907,6912925703),(908,508960090045882397),(909,68725651243067),(910,80273342496875),(912,139102718140621),(913,3252549),(914,2662693),(917,3252551),(918,262463237744544753136515039236),(919,14794766178158820032578),(920,14942340130748496445506),(921,14610298737421724516418),(922,7181475876),(923,140204444549301),(924,47153494017794982931603477),(925,463924644064911433),(926,6014201573512971722793),(927,1026900988382969956),(928,4169401060405856100425),(932,1134987379439861884),(933,1143994578694602878),(935,1080944183911415920),(940,963850593599782998),(942,1652879341253935148),(943,1035908187637710950),(944,1008886589873487968),(945,810728206269186100),(947,657604719426961424),(950,6308945958),(951,139099563647028),(958,119989097659022580941733892),(963,108312969494662),(964,9335137996365947961512),(967,125906632220841),(968,80273342496840),(975,56631426015279),(982,77077323008161510291816582),(983,72543813890236556329541705),(985,508960089106317353),(988,69827176046639),(989,74357239914028594649227399),(991,628947897750361596845895565510),(992,5838544903),(995,131948576776265),(997,120960709066900),(1001,1148554810352263384),(1008,68726724976693),(1014,486444288650321940),(1021,508950742452011053),(1027,74357239927539943622721671),(1029,486444289657053225),(1031,454900949786730537),(1032,9335079445721628745908),(1033,1008928926910300366),(1034,69825901289542),(1035,1010193228122421062063626649629),(1036,508960090515800137),(1037,1117012568181407864),(1039,16107004001),(1041,1116972980930379896),(1043,1148541615004549255),(1045,140204712886445),(1051,596757225156468602128991387774),(1060,62128782958640),(1068,123616465476733269268643844),(1075,572025878461669447),(1081,313080715180081920597080500675855549800514),(1087,572013783632502857),(1089,5839044670),(1091,1564851),(1093,68726724984891),(1100,1108009218291196102),(1101,69827377741886),(1102,8523849822),(1103,140200551743650),(1104,314470623664994976676645978116),(1105,108313439240333),(1106,6510272582),(1107,9408812373322977894598),(1108,6912786470),(1109,56631157776457),(1110,8523849825),(1111,102266461036706),(1112,515044718533180521813973803150),(1113,572025879736934462),(1114,9335178533160573698252),(1115,140203706269907),(1116,1139547611030364308),(1117,66498963579883003948712076),(1118,4899209233),(1119,1007678),(1120,8523595838),(1121,6308945971),(1122,9335174029560409424020),(1123,507957),(1124,140204713017564),(1125,9408852906269715611798),(1126,69827377725500),(1127,8744567407048492089396),(1128,9335174030110769250472),(1129,60480052568134),(1130,140204712886460),(1131,76776087272057784576548900),(1132,13540387581146570522690),(1133,140204712886453),(1134,69826371108951),(1135,139104999932085),(1136,140204713017532),(1137,11953940563712092479558),(1138,11073396756),(1139,1013431976714764445),(1140,6375858196),(1141,3557064724),(1142,136905774579798),(1143,1139543212245614780),(1144,139104060145843),(1145,262470492037476332793191841836),(1146,136904298913976),(1147,103366442524819),(1148,896315842521899142),(1149,1040437),(1150,8032114009535200851285402601463874),(1151,16980025501),(1152,9261373541367915528358),(1153,32038969451243321189277717),(1154,9334881263145144549524),(1155,140204444549304),(1156,9187564017383965491336),(1157,74357719601440902301991080),(1158,1085471976418877609),(1159,69825498669118),(1160,9335065933273479381197),(1161,140204444418232),(1162,140204712927420),(1163,8523595863),(1164,563017030140600349),(1165,4026966036),(1166,572024230469492833),(1167,1108009218291196054),(1168,454896551270432809),(1169,9076816018191838306482),(1170,1144032514127732862),(1171,68725651243059),(1172,140194645467209),(1173,508960090515644448),(1174,2271904730338006202848682145497134),(1175,74357129233564152391417990),(1176,4161183782),(1177,1148557009711120606),(1178,139103322169540),(1179,76171182117838041390874820),(1180,1085471426193268898),(1181,463926290513526825),(1182,115461875466333),(1183,563012082606932016),(1184,62128917127235),(1185,4026966052),(1186,563012082606768164),(1187,66498963782544987180384401),(1188,62871706505693199774892168),(1189,69825296998447),(1190,130300651741276),(1191,104465417109565),(1192,508960090381426720),(1193,72846562326915467196104877),(1194,1085498367650955437),(1195,103365838430368),(1196,76171219038349435975631020),(1197,16712007895),(1198,1148555905367113890),(1199,508960089106333704),(1200,508960089106333737),(1201,43985364631593),(1202,139102583545977),(1203,69825498636358),(1204,434214),(1205,9372026914934182568006),(1206,2751725585),(1207,40136872591401),(1208,563017029805252677),(1209,9335065929422772338834),(1210,7674606730970861240456),(1211,130300517498972),(1212,1044961022798503973),(1213,6912614447),(1214,4612194984565687418948),(1215,103915996954786),(1216,563012082607030332),(1217,92370050818182),(1218,828761849185280148),(1219,136904768676024),(1220,79172421296209),(1221,92368641007625),(1222,53332622934045),(1223,963849490866184201),(1224,794632),(1225,1220640),(1226,1148557009711120574),(1227,9335065931072039837782),(1228,29139205685253),(1229,454903698095988777),(1230,1842008535035191302),(1231,140201759989950),(1232,5839044646),(1233,1044961022799282309),(1234,4899282976),(1235,1013430327178879136),(1236,887271255509114950),(1237,62870636653085369849487502),(1238,563000534983155732),(1239,11275468809),(1240,68723033915421),(1241,8389042205),(1242,572025878662783005),(1243,123709488013469),(1244,40134926139412),(1245,454903698095939622),(1246,69827176570927),(1247,594278926303732231058777817224),(1248,9335137989765656592546),(1249,563017031214735452),(1250,1108009767241474203),(1251,563017031214342189),(1252,17614360195764928003663795611616059396),(1253,68726725271643),(1254,136904768807128),(1255,136905708339425),(1256,40135395975206),(1257,136903627669652),(1258,10469318676),(1259,118761685811348),(1260,2048766033420227578026672261546020),(1261,1035926876180766772),(1262,1085498367650930864),(1263,8302025742748419883142),(1264,136905708282040),(1265,69825901289545),(1266,60480052420678),(1267,60480052453446),(1268,7010591509857741045905),(1269,136904768757944),(1270,1139547609419391144),(1271,9408686255487759679633),(1272,563012082606710829),(1273,508946894765039624),(1274,572024230469492830),(1275,1121523316177813670),(1276,66497856833787026402869393),(1277,631419243840446821342454792354),(1278,8523409190731657134287),(1279,123709488136340),(1280,1108004270018969750),(1281,335889),(1282,103915996954748),(1283,139272),(1284,60480052568102),(1285,1035913683048079393),(1286,1148554809681158351),(1287,8301863592269435912349),(1288,55617266090229096805867612),(1289,68725987065885),(1290,2150190453584585937947240675246101),(1291,104465954111521),(1292,9371981886634758537252),(1293,8523849815),(1294,9408924946269285400736),(1295,8892344071105932869648),(1296,69827377872990),(1297,8892344072205848141984),(1298,8302021240249377882269),(1299,563017031214735420),(1300,9076870067985173766183),(1301,1144052852139483223),(1302,1144052858179518559),(1303,118760409899029),(1304,62127306473489),(1305,1139531664353304724),(1306,9076843046387409543207),(1307,22542538678277),(1308,139104060448956),(1309,136904298913973),(1310,1139548160853319868),(1311,69827377684542),(1312,1080981565830127687),(1313,9076843046387410083975),(1314,572025879736934494),(1315,1148553160883462334),(1316,9408911461310067622054),(1317,1022420481855627428),(1318,108307264643080),(1319,9408879917970197176486),(1320,8560320675683117465733),(1321,1071983719337214115),(1322,9408965512751396298927),(1323,1085495069048594558),(1324,8892393607401622069408),(1325,69827377856604),(1326,8892371100950437871782),(1327,76473265944738765915865238),(1328,101165807689789),(1329,10134634629),(1330,56630687973449),(1331,9408884439714182652111),(1332,508966136420106257),(1333,66497856797758229383905413),(1334,77078245480485829981446353),(1335,56631627399206),(1336,463926292795432998),(1337,9408947495607328972962),(1338,262149),(1339,139100905914530),(1340,8301971678658546483336),(1341,69827377872958),(1342,9408947495606255190178),(1343,140204243140731),(1344,1085468677414166688),(1345,81920126066696),(1346,9408924974859943280809),(1347,14647138180724012105732),(1348,14942340133497879494722),(1349,8855473082259450224692),(1350,828761849185247365),(1351,8892344075504718643407),(1352,9408924968811891458255),(1353,77078356133923176916386002),(1354,62125158727697),(1355,1121527164602982598),(1356,4612194980714644938793),(1357,1466430),(1358,7047444454062500708488),(1359,8855400979033330728992),(1360,1148550411634647175),(1361,68725651234845),(1362,563009333827960868),(1363,508960089106317320),(1364,508960090381459488),(1365,887268506998317097),(1366,1080994217999442085),(1367,76473671863186975331123381),(1368,16711868600),(1369,2150190453584585897409895756611588),(1370,1148557009710989502),(1371,69219305189674169667272909),(1372,7674638256168252833824),(1373,846777896827879487),(1374,123314603042287727034376258),(1375,564567155771003225575670390932),(1376,117653515870217),(1377,69219305189674169667272776),(1378,1564722),(1379,16912310332),(1380,562979093835259945),(1381,60480052568105),(1382,53332488708128),(1383,9408965512745557090374),(1384,1139529467074879645),(1385,1040478),(1386,9408979020801566482594),(1387,140204712763580),(1388,626473529050466815860102471842),(1389,990910128676315293),(1390,1116994974048518160),(1391,846776246755033150),(1392,846776246754328597),(1393,9408979024650863870072),(1394,139103322169477),(1395,572010485097168925),(1396,507923),(1397,1148557008100319422),(1398,1823994134915096582),(1399,1080994217999442092),(1400,77078171589914098054824056),(1401,1010196854899879905402200621122),(1402,124809201172684),(1403,125358017388709),(1405,74357498236005667501834391),(1406,108313439338637),(1407,97926976340410233052758020),(1408,138546786934816),(1409,26391030702085),(1410,609133602681357510002217107588),(1411,8523726945),(1412,1148555359906750654),(1413,9408965508355497582782),(1414,8523227183),(1415,3355779079),(1416,1144034165945630846),(1417,130299712094288),(1418,53199119357155448965939336),(1419,4361203391989789400602839052197981),(1420,7584178256),(1421,572025879736918076),(1422,37782916774036839080493084),(1423,69825498677280),(1424,17614096554156082120596519043035627536),(1425,120960776290325),(1426,9999482888),(1427,309517654729598767095030841372),(1428,68916889231285583149793437),(1429,8389484636),(1430,2751725575),(1431,572024229395554336),(1432,14965989446),(1433,9187519006130528878756),(1434,33853833920188962826453008),(1435,486444287844851717),(1436,436891499951816712),(1437,2271899778577775274351287710793772),(1438,136351858360373),(1439,981902380337037398),(1440,37783470270965980770877486),(1441,401455),(1442,2804229396311583113222),(1443,68726255132717),(1444,27491079413798),(1445,103915996545052),(1446,117653515870240),(1447,9408924972660920287408),(1448,68726255394893),(1449,59380540940356),(1450,140204713017525),(1451,55531578957860),(1452,20605184100368234123130393486312914948),(1453,436900846203625504),(1454,4169450593401734242312),(1455,2292179711394285029385142635282476),(1456,163423802734133856290178482180),(1457,8523702366),(1458,990861195576434740),(1459,1148550411634589886),(1460,548905),(1461,53331213451281),(1462,9408924972110560174242),(1463,901258132033129809413424119852),(1464,55528558764037),(1465,810740296802795552),(1466,9297974246605583335548),(1467,90712930852872),(1468,436900846203641888),(1469,43985364615209),(1470,108307264643113),(1471,1108007568553853078),(1472,108306794856456),(1473,8301890618265246646429),(1474,122604070346862),(1475,56631627382820),(1476,1139547059999326328),(1477,14647043593584213377028),(1478,1026939476390346884),(1479,9335133490567028867281),(1480,1040457421158686884),(1481,6912720937),(1482,76473782548131927001776290),(1483,9076798002144061571218),(1484,563003286043754525),(1485,1026940575633998021),(1486,8412697201091672653972),(1487,9408961006405741690977),(1488,122408425186410819356295234),(1489,136903963369620),(1490,1004364845820747808),(1491,132503634845858),(1492,53332622778385),(1493,1148550411634647238),(1494,815247201408401556),(1495,1130504673687797908),(1496,8412679167448890220630),(1497,99515802632220),(1498,828761848245624980),(1499,101167217795100),(1500,8412679160297299820596),(1501,121509860581509),(1502,8523669545),(1503,1013430876867543236),(1504,77078245480486929828659406),(1505,77078356133924276226678990),(1506,66498484090639526938181777),(1507,9408965512754818957487),(1508,140204713058509),(1510,140204444549336),(1511,584376917884796147473245946020),(1512,436892599463739424),(1513,4899209223),(1514,563005485335814217),(1515,130307430326404),(1516,1135039063399170237),(1517,463924642991120452),(1518,9408843898519966613556),(1519,2150190453584585924434242635448324),(1520,140204712845475),(1521,1139528365549494324),(1522,851249056298344516),(1523,9076798003793396162695),(1524,53331683303456),(1525,1148538315999994054),(1526,14610330271413866733609),(1527,1013428677508628637),(1528,9408852910117267865652),(1529,131407076188294),(1530,131407277514886),(1531,557138307421240675575851663511),(1532,119859250946199),(1533,9408960997608574828742),(1534,1085495065894527139),(1535,56628070391816),(1536,140194645467206),(1537,1139548160853319900),(1538,7637744768020833730696),(1539,563012082606833724),(1540,1148550411634221218),(1541,77078245480483081000902790),(1542,4612235513113438953532),(1543,8892375604549595537584),(1544,63475837468670134038831197),(1545,77078356160951919157117090),(1546,980480550969046753614878007362),(1547,62128917282833),(1548,74357424381469331744276614),(1549,508963389319012425),(1550,609138741206458775317888958598),(1551,1049447026616762533),(1552,609136625549358380339895500808),(1553,68915560935102388437680260),(1554,120960977502356),(1555,8892375604550803300525),(1556,136904701313193),(1557,572025879736918108),(1558,1148554810352263352),(1559,136905372786872),(1560,53332153073696),(1561,1085497268072390820),(1562,1121531563320582328),(1563,1148536116573659259),(1564,1139543212379906212),(1565,77078356160951918754439330),(1566,8892371076208741654664),(1567,17114833053),(1568,1121527164602982497),(1569,136904701681848),(1570,51132458672198),(1571,2150168177918503742550628840783876),(1572,6936813542411424997521),(1573,563012082741321796),(1574,463918595744276488),(1575,1148557009912316094),(1576,136905708208309),(1577,140204444491960),(1578,563003285842878496),(1579,8255103046),(1580,712771),(1581,9224480049372071608498),(1582,118761350340756),(1583,53332488618013),(1584,7268863942938726662278),(1585,3557031965),(1586,6509994013),(1587,139100570427549),(1588,8117513249521168261254),(1589,120960775782547),(1590,1148553160078090418),(1591,1148550411030347951),(1592,1121523315305283753),(1593,121502545084448),(1594,62871706577752443885592712),(1595,19949194611137382822518790),(1596,131398552535110),(1597,6308978775),(1598,8892344075504718184593),(1599,136905708339381),(1600,68726725247027),(1601,1148555360108077278),(1602,8301881597870711406732),(1603,1148550411231813822),(1604,69825498677277),(1605,1220705),(1606,1013431976445870237),(1607,463926291520200745),(1608,129757943210147),(1609,8523368657784919343254),(1610,454892702778335261),(1611,16980590749),(1612,1148557009375502524),(1613,136905372786904),(1614,136904701681880),(1615,1013431976714698909),(1616,1013428677173084308),(1617,140204444549345),(1618,1108007568621101254),(1619,122608030015634),(1620,136904097587335),(1621,72846340682231216505757705),(1622,136904768757975),(1623,9335137996365948010660),(1624,9076770979996205637767),(1625,6308945987),(1626,1139543212245418147),(1627,1139543212782297220),(1628,2150170653798176453410861072367660),(1629,38388006967747942472499229),(1630,77077212323189069018480783),(1631,8892407134143825543328),(1632,76473745681695617137934504),(1633,55528894308372),(1634,4612235519709502054470),(1635,6308945982),(1636,9335178522162974015650),(1637,434205),(1638,563017029805056045),(1639,563000534513369133),(1640,131957436235919),(1641,1148555360108077246),(1642,628949706932697367950674624541),(1643,6510157865),(1644,14965989458),(1645,123155772080181),(1646,1148550411634647206),(1647,47834259333127),(1648,4612194978516493926429),(1649,123160269340877),(1650,490936345016475718),(1651,140203706007647),(1652,140195182403647),(1653,1121531563320213673),(1654,309519165886922851918186881090),(1655,2150158270771006118244577354039340),(1656,572025879535558743),(1657,1368117),(1658,631425591254555267487008948396),(1659,15944260919304),(1660,75264155684703894810968198),(1661,131399223705680),(1662,6510313559),(1663,1148554810352263394),(1664,131957302001805),(1665,138003474841748),(1666,126457864577158),(1667,6308945939),(1668,1013430876934627488),(1669,4685981958111545188425),(1670,6510329936),(1671,626473226597592421680805249184),(1672,9335137996365679403184),(1673,1085491220154351761),(1674,139103322169492),(1675,1013428677843853460),(1676,1148555360644874430),(1677,1085497268072390852),(1678,1139534412930949280),(1679,69822545518633),(1680,6912647209),(1681,262470492037476336092465086468),(1682,237576),(1683,69826572460105),(1684,6912622633),(1685,544759510679549845812714504325),(1686,139101979844796),(1687,463926292795433001),(1688,56631157776425),(1689,5839044627),(1690,56630687899667),(1691,4094124070),(1692,53332153065542),(1693,495452590436966473),(1694,51682885623881),(1695,125358352932996),(1696,1148538315932745878),(1697,311315),(1698,13503584176538181550119),(1699,56631359103049),(1700,556722723944823243670832252445381093605405),(1701,139652338819167),(1702,75263602232839889606713492),(1703,1040471),(1704,563012082606833700),(1705,76170222544800060187263008),(1706,1368191),(1707,131947905556497),(1708,54407786769205916978675764),(1709,55531914371117),(1710,9408852905719624155286),(1711,8892344075503711551645),(1712,62127776063527),(1713,1085491220020134033),(1714,999917878961578119),(1715,2292162378722577750530310229311524),(1716,8523726935),(1717,745559),(1718,8523726910),(1719,2576128491667288936085707345477676),(1720,53332622811168),(1721,1121523861839069224),(1722,252559716987521837668862312452),(1723,72846304058976641062584484),(1724,262463237744553761983627837444),(1725,463924642588180487),(1726,72240992499850645983035528),(1727,544759510679549845812714553484),(1728,1148557009912447198),(1729,508967237542551600),(1730,136905774579814),(1731,1008926177124515936),(1732,262470492037476332790507159556),(1733,436896997912944708),(1734,855787295105851537),(1735,7382818854),(1736,454892702778335252),(1737,14499438108649581494276),(1738,8744747577974843482260),(1739,262472305979671133941301526556),(1740,279238571469094916),(1741,572024230469533775),(1742,8560329705974398263431),(1743,119687567288493311217205314),(1744,454917443333464069),(1745,459414994304696340),(1746,43985364631569),(1747,9076870067985174806567),(1748,69827377856572),(1749,1564725),(1750,1121532105357598761),(1751,69827377872993),(1752,9999654948),(1753,70427898931851280143261844),(1754,4899282964),(1755,76471790025011701868167220),(1756,572025879736934497),(1757,1121522765952377038),(1758,309519165997544756919495245870),(1759,1148555360645005502),(1760,16912310364),(1761,69826438225958),(1762,734156016010969188),(1763,483381),(1764,906210194089666827543739220009),(1765,76471347307691621823561876),(1766,9371959419221404950654),(1767,1112492474403037348),(1768,40135395975204),(1769,126457663250599),(1770,139104932864184),(1771,572019281995948102),(1772,486445391383273513),(1773,4612194981816908029993),(1774,572019281995948105),(1775,4169428084752130842665),(1776,21104030009139818081447655068085469228),(1777,53328260268040),(1778,9187564047074940551344),(1779,262470492037476332793527386156),(1780,55528894308371),(1781,1035947774888738918),(1782,1148553160883462366),(1783,1148522921024987298),(1784,1148517422124515488),(1785,6510313552),(1786,68010231742057156204273716),(1787,981897982156111924),(1788,9408978989464008540320),(1789,8892375604550803234985),(1790,981897982156013608),(1791,101167217795220),(1792,139653412601943),(1794,9408668236691874791584),(1795,74357129229057803179671686),(1796,237588),(1797,12818563159),(1798,9408924974858399776943),(1799,609136323133350497794323972231),(1800,9335178522162302927010),(1801,4612109407376003186714),(1802,9408924974859943256233),(1803,10847144917140509089798),(1804,6641507992001781465140),(1805,563003284903239712),(1806,631422266376491896438263136413),(1807,4888516330822665503396764843049092),(1808,572024230469156911),(1809,418877101442629640),(1810,490925348289396781),(1811,8892344075504718569632),(1814,2068969203677620443952951140073476),(1815,8892186430823780860064),(1816,628947897750361596845895303334),(1817,1144037465016746079),(1818,74357830281905344559308966),(1819,9150598490336890331256),(1820,1144040757645729833),(1821,9150337241971252297848),(1822,9335137994716478775460),(1823,7010609525906457469073),(1824,1121528812863422633),(1825,1004359347591594057),(1826,623994323909329235073576566948),(1827,139653010145313),(1828,6936804533563708219540),(1829,56631359103055),(1830,1139547610493452469),(1831,68725987008541),(1832,810727102663262217),(1833,131407545245776),(1835,2292164849161604518157858751168516),(1836,62129655373872),(1837,252559716987521837668862337028),(1838,9408956494009484279928),(1839,1148554810351878313),(1841,810727102663262240),(1843,4899110919),(1844,631424986976148929156377723023),(1845,144296506903556983148246651605430898327556),(1847,1368114),(1848,9187586560124268249257),(1849,8892344074404938490016),(1850,136349106503713),(1851,136905708314793),(1855,2150190453584585906418744278794244),(1859,9335043396581496996000),(1861,117661570228367),(1862,77078356178969069063225506),(1864,1148557009710866622),(1865,2292174748450383325177172637827076),(1866,6509895697),(1867,626472924403049034315885912248),(1868,9408979025202968518818),(1872,631419546256495266526410383522),(1873,22541934690321),(1874,119860593524808),(1875,9335137994713928704162),(1876,9335137996364538552496),(1877,131398552444998),(1878,8892407130847169839230),(1879,1139543211641258146),(1880,1085495618804056136),(1881,71335183677961894102442152),(1882,51682885386247),(1886,3431418694817707868166),(1887,105010273099817),(1888,311994441502579288907440308268),(1890,139103456428220),(1891,3579091728801565245449),(1892,6641584511408501162004),(1893,9335065932171819892893),(1894,29139474219027),(1895,9187586561770313744424),(1897,56630687875113),(1899,62128917241929),(1900,16980476061),(1901,1148557008704340130),(1902,794644),(1905,76473450412165205803139229),(1906,8117414157133615865989),(1909,62127776047141),(1910,16711999657),(1912,1044962122512277637),(1913,62128917299273),(1914,32989308690452),(1915,70126220505419381507416103),(1916,1044962115666583639),(1917,6641535013599545688116),(1918,6509797396),(1919,43985364615185),(1920,76472675504783528628985909),(1921,139654620708917),(1924,125908712800453),(1925,8412706209390170570900),(1927,1747451636101980164),(1928,123157382332449),(1930,75566055071188231870718099),(1932,9335079445721628950732),(1933,55529364168745),(1934,4899282973),(1937,262474118261451777580300820486),(1938,144296839433610434885718817571138760228868),(1939,846776247694762153),(1940,9335178526562967027922),(1941,92365889716311),(1943,136349106503689),(1947,130307430326419),(1950,85768417116213),(1953,619044376919515665840421159092),(1954,752157769398411337),(1956,130299040931876),(1958,1148554810351706214),(1959,6509797384),(1960,53331213230109),(1962,1319061),(1963,9408965510005369086171),(1964,436891499951816733),(1965,14966841431),(1966,1220637),(1969,12684009492),(1970,140202833731759),(1972,4899184657),(1973,252559717135122812406058762244),(1976,1035926876180611113),(1977,56630687899686),(1978,56630687899689),(1980,3557007368),(1983,9408839381169665138758),(1991,810733704968315012),(1992,1116958685198475305),(1995,628946386445504106124769886382),(1996,1139547610225057972),(1998,1139547611097506017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea0cfca1910dd 0x3743d3813d1326 0xec06188e51006 0x224201dc92502ee) (w 0x38243d3446d91ae 0x36c4401846f81ba 0x10dc22b81690186 0x130473945098076)) (q (w 0x23961be80f091af 0xe0428f84a30f95 0xc0c3804a198a9a 0xa9c1158e170df2) (w 0x30c50c86450a76 0x6d444480ed01e2 0x5a4437883f17a6 0xec284847d10c2))) (q (q (w 0x2862380c177124a 0x3b407886450186 0x20fc0b48701054a 0x21bc284847d10c2) (w 0x38fa380c1770076 0x200c3d382ab05da 0xc046ba80c7018a 0x14ec13382a5054e)) (q (w 0x1b450c87850c8a 0x29d407680f10186 0x7845e981b51052 0x218441f81690e02) (w 0xec437850908fa 0x21840a18177124a 0x2d1201dc50908fa 0x2f40924177818a)))) (q (q (q (w 0x125c08341e1816e 0x9547244497825e 0x4ec3d3832901ba 0x142615580ed1c12) (w 0x1bbc0a98e331a0d 0xec42888290f4e 0x35d4486846c8e03 0x4ec53a8701018a)) (q (w 0x88c12a82a70652 0x30c14d8e4904de 0x140b488290a12 0x6d410a803b10a2) (w 0xf40c2886f0506 0x60c15588f70e96 0xa6c061846e88db 0x11b418082a504de))) (q (q (w 0x2d5c606446d8556 0x1b8c15283930c82 0x13b406580c50082 0x3824078888309e6) (w 0x2224180813d198e 0xb3443788971052 0x119c1ed85f888df 0xecc5a2837d1a76)) (q (w 0x21ec0cf853b0e22 0x1f0436c8c3d0eaa 0x3c453a80c500b6 0x21bc0b4882901da) (w 0x185c01d88510446 0xb34155867d142e 0x95417687a708de 0x61423687cd12fe))))) (q (q (q (q (w 0x85401d8851000a 0x4c4233419f82d2 0x1f0402180f108db 0xb3c5ef8d7508df) (w 0x8ac06380cf05aa 0x231c15388eb1286 0x6d40cf880304e2 0x225c0b488291112)) (q (w 0x85401d8851000a 0x1426167872c833f 0x250c56480c7019e 0x200c13882a711d6) (w 0x225c0b488291112 0x3092380c7e9000a 0xf541474925896e 0xbb42628abe851f))) (q (q (w 0x3da474a87a710c2 0x115a50bc83f0fd2 0x10842428b110872 0x29405783e70846) (w 0x2c4421c8b8c87cf 0x106c2118421090a 0xbc4c180450156 0x108457b402f8da2)) (q (w 0x1e1401780af07ce 0x18ea017c6d1142e 0xd1c2ab8b7b07ee 0x108c41b43e78b0e) (w 0x161c3c28e47124a 0x32122abcd1b0ba2 0x2343d3886105da 0x155c04d8f691d2a)))) (q (q (q (w 0x62c1f38d1b0ba2 0x30c09d802f0312 0x36d443d80f1048e 0x20fc7ba80711ba2) (w 0x1c043f4866d02d2 0x22fc0e5402f90a2 0xad438481311512 0xdcc2c281fd0bce)) (q (w 0x118c232874b06b2 0x1164327842f0876 0x225c41488890f9a 0x26e4928b11000a) (w 0x131415acd250f4d 0xad204dc0f10136 0x1efc2a983cb010a 0x193c217846506b2))) (q (q (w 0x26c1ca84c108b2 0x62444889251b9a 0x1ab204dc53f0316 0x118a15acb270222) (w 0x44c6cb84311396 0xf3c30f8401056a 0x26c1a38b7b070a 0x20a44448e470a1a)) (q (w 0x21ec54a87850506 0x1444b80f11eea 0x22446e8824d1686 0x6546da80c3005e) (w 0x1fa438080710382 0xec428819f02d2 0x128c55f409b842a 0xb340888aa50f4e)))))) (q (q (q (q (q (w 0x26c437867d0b72 0x36d407880c30276 0x225c0b4883f00e2 0xbc44887010fd2) (w 0xec4288005033e 0x1704356402f842a 0x7ec408403b85b2 0x130c0a980b91a12)) (q (w 0x10dc0738ae51f1e 0x67e27c82c48137 0x75a10ac53f1665 0x115215ac2ab04d2) (w 0x24c12e42c5897e 0x10ec06b845484bb 0x36142bb8a9686e7 0x165431d43e78a7e))) (q (q (w 0x16c54145538ba2 0xe541cf84d48aaf 0x187e1dc8df68aef 0x119a33ec49307c6) (w 0x198c368c76d146a 0x3282380c5890a7e 0x12dc6fb47bf86a2 0x107c20c8df69053)) (q (w 0x90e1218098906f 0x16124c1c4c11bed 0x13342294a179bda 0x3a442818f091bee) (w 0x11fc4008661189e 0x20043d581bd086e 0x229c1b7859c9433 0x20ac56b84bd1bee)))) (q (q (q (w 0xac474c889f062a 0x2004558895b0f56 0x28d650c843708fe 0x140c6fb84cd1e51) (w 0x286451a8c4f1d22 0x1a3c330847f086e 0x276c2334a199002 0x200462784d705d2)) (q (w 0x1fc24edca190fe2 0x1fcc2518a1919fa 0x1fca50cc8010986 0x20ac44f4a3599fa) (w 0x20043d589db1432 0x28660de8e9093b7 0x2a0e18e83e50a69 0xbe4544c2e90fed))) (q (q (w 0x276c4018c350ffa 0x1fda54bc8010fde 0x64a57bc7fd05f2 0x193474b87f51e8a) (w 0x1ff47208ceb0b32 0x1fbc17487f705f2 0x64e40089db1006 0x2a5c1748cc115ed)) (q (w 0x276c40181930056 0x1e320c9c8010fde 0x128c2688a97931a 0x138417c87fd11a2) (w 0x200401589db1006 0xac44008a890fde 0xac433d41938326 0x1fc4544c66508fe))))) (q (q (q (q (w 0x10847544af78326 0x2c4602980e295f3 0x2e32593c00901c1 0x3d443f74b339f1e) (w 0x2bde3c68af70f9e 0x114c01c8bd71db1 0x2f2e23f843709a2 0x114c4ad85511db1)) (q (w 0x200423f843709a2 0x2f2c57b81930fe2 0x20040c987f115ee 0x105c20e8df68327) (w 0x64c7cc87f28aa3 0x204257bc5431002 0x14c25e5c8f50902 0x1ff406484d70646))) (q (q (w 0x130c6ea8f9d0716 0x276c40187f10906 0x64c3f988010fde 0x40a4edcaf70fea) (w 0x2e421b81fb0136 0x276c332848111ea 0x1fcc4008af70fea 0x32745e5409b8326)) (q (w 0x1fdc17487f10902 0x20040c987f30136 0x14dc27c88368137 0x13246fb41938a62) (w 0x276e34a88368993 0x288c6af8df50a61 0x2f2e2cc8cac95ef 0x14c429b84f90aa1)))) (q (q (q (w 0x1eec005892e981b 0x12dc6fb835709fa 0x256c5d183bf0b26 0x3ac06189d3086e) (w 0x1322075c13d0cca 0x288c57b8c0d09f2 0x3ac3c643bf82a6 0xac43e78071077e)) (q (w 0x200c26b889c81d7 0xe47c788cb08ea 0x199404d84371746 0x227440143bf8946) (w 0xefc47384d709fe 0x20da1dfc09b0946 0x64c29a84c9896e 0x189c127876b02aa))) (q (q (w 0x14d40aa876a8327 0x1fd2465c3f7081a 0x64c5458c9d1856 0x232c15887cf0136) (w 0x276c29a41938ffa 0x130429b48cb8d92 0x239e27d8df7106e 0x200c0aa88cb0a02)) (q (w 0x280c3b548cb9b5a 0x187a465c8cb125f 0xc7429a853107c2 0x22dc34a81f90cf6) (w 0x7e627f86cf0d92 0x16e4206824f0c49 0x3dd43fb8c9d0fea 0x1324298461f8136))))))) (q (q (q (q (q (q (w 0x55447381550a6a 0x1ff430f876b0993 0x3dd43fb85fd0c12 0x27841df81928c3f) (w 0x185c3f784810cca 0xefe1588c708327 0x189626b889d0135 0x26c52284d70325)) (q (w 0x2fd45fd48e78fee 0x13fc2408655026a 0x2f0454186cc93a7 0x19945e6891313a6) (w 0x10a24edc4ff0902 0x14d45f588370772 0xc7430485750a62 0x3ac15886cd0b3a))) (q (q (w 0x13fc5e6891313a6 0x1fbc240866503f2 0x2a0e2c98bcc93a7 0x7e44e98c9d13b6) (w 0x1fba0fcc4810cca 0x23d447387fd01d6 0x166411c40eb8902 0x1ff427a8a4491cf)) (q (w 0x1fdc07587f111ce 0xac44f540eb8136 0x2ef43e740eb81d6 0x24ba075c0eb0fee) (w 0x12cc35248e782aa 0xc3c1838d491b7a 0x1a0c1c9872f0e8a 0x1d161b183848e5f)))) (q (q (q (w 0x1f3a4e9cc530ffd 0x351c4d287f71852 0x1fcc3ff87ef0286 0x311a4e9c7f113a6) (w 0x1a6233835b00d2 0x1fd246cc8d91b91 0x3dd43fb870100d2 0x12943f787f90fd6)) (q (w 0x1ffc04d85170956 0x1a420487ee80d3 0x138c3ff82b10f9e 0x1c064e987f100d3) (w 0x15e63308a470af1 0x24ba4edc2e1065d 0x19d42628d090992 0x274c15887cf1946))) (q (q (w 0x1ffc38087f302a6 0x1c0613b872c8993 0x326c3298a6d1bc9 0x1fdc67f85fd1812) (w 0x19843d587ef1eea 0x274c15887cf0fe2 0x24be26487fd0ffe 0x87c18e849b0255)) (q (w 0x15e433e83e30a0e 0x25646f28e1d0c66 0x2e7c604858d0a7e 0x1a743d58cff0bfa) (w 0x24bc7b887f30136 0x1f3c3f884c90ffa 0x13263ff89d30562 0x1fba33eca890f9d))))) (q (q (q (q (w 0x7e43f98143134a 0x132433e87ff0992 0x2f9c60544c98ffe 0x43c5ee8beb0d2a) (w 0x198404d869d18ba 0x264c4ad843708fe 0x1fcc264878d0292 0x1fba0fcc7ff03f2)) (q (w 0x52404d84af12a2 0x13243c684830fe6 0xac45b9467d8ffe 0x120c3f981490fde) (w 0x13263ff84c90f1a 0x30b472f813f0fed 0x1fbc33e87fd0992 0x4fe0fc87f10ffe))) (q (q (w 0x1fdc48982b10471 0x1fc43ff813f1936 0x179c30f423983f2 0x7e43f886bb1196) (w 0x1ffc15887cf027e 0x1ffc48987f30fde 0x1a448944c9827e 0x4fc11c87fd0992)) (q (w 0x1a63ff81f90fe2 0x4fe182830b0e29 0x15320fcc5930ced 0x22b404d41b98372) (w 0x8e603488030ffe 0x2562264c4090c41 0x153617082f10c02 0x226a30fc24d0c51)))) (q (q (q (w 0x245c401467d89c2 0x120464d48cb80d2 0x200c11c87f301d6 0x64a075c7ff00d2) (w 0x1fcc07587fd0c4a 0x1ffc03488030472 0x1fc427a88ca81d7 0x1a6034880301d6)) (q (w 0x3ae12d8a771d4d 0x197a0c9cab71bed 0x2dc05d84750932 0x10fc05f865e8177) (w 0x2ec22a8457092a 0x2ee29f866b086e 0x346a11cc66b0b55 0x1e3221fcf090ba2))) (q (q (w 0x128c257845901aa 0x20042db86830d4a 0x3a8223acdb70ab2 0xe470c427f84fe) (w 0x12dc0cf880708aa 0x19ac21b89fd0326 0x125600580ba833f 0x197c30981f50501)) (q (w 0xdd424c8bdd0b0a 0x19ac21b8cb100aa 0x52476441f58732 0x1e345c884998fde) (w 0x115c25f80c3006e 0x7d43b183550072 0x14fc21b87ab092a 0x12620fac19f0fe6)))))) (q (q (q (q (q (w 0xf143c685590b16 0x317422980c3099e 0x10dc0fa8df71e12 0x7d60cf87f30a7e) (w 0xdbc23b858b08f1 0x10dc0cf87f303ea 0x50c47241f58a7e 0x1f3c0388961154e)) (q (w 0x7d423e87f30fde 0x135c77944798ffa 0xb1c25044998ffa 0x112c78486950cbe) (w 0x14fc13f81810aba 0x13a449542c78b16 0x50c3fe88030b57 0x10dc53382c68c27))) (q (q (w 0x184c2c5853f0cd6 0x11f43f987ab0932 0x367477887630fde 0x11e42c5853f03ea) (w 0xc3427488c083eb 0x11f423cc7f3058f 0x19ac13f88030933 0x36747788763086e)) (q (w 0x14fc0fa85871bf6 0x3c2423a46138f56 0x184c0cf80bb0fe6 0x8e430b85630a86) (w 0x10dc335827f1006 0x37ec6ce8ef10ec6 0x1eac29f81f50b0e 0x13a46108a20833f)))) (q (q (q (w 0x1254038847d0fe6 0x15746fb87ef068e 0xc5c0c685d1119e 0x14fc33585430f56) (w 0x7d42c382390c2e 0x9fe005819f0f9e 0x714345894b11e5 0x50c2748bd11672)) (q (w 0x1254038847d0fe6 0x3c240b487ef090e 0x174c2ac8c33068e 0x1fe43f5827f03fe) (w 0x161c11c853f0f56 0x9fe0cf87cf03ea 0x1c40e089790709 0x2eac0ca87ef06b2))) (q (q (w 0x158c2a188031ab2 0xc5e2c386170a7e 0x634251803708b1 0x20042db85d314b6) (w 0x150c6db8d1b0aba 0x161c30b853f0ac6 0x8045868704806f 0x70c0e0870f0e56)) (q (w 0xf3c0ca85e706da 0xe145bd8a5d0af6 0x1fbc01e837500e2 0xdc1a383550ec6) (w 0x158c21b845d0ff2 0x9fc2c3853f0cd6 0x7d40cf87cf062e 0x2fac5f38378806f))))) (q (q (q (q (w 0x28dc13c86ee833f 0x5240ce81f5854e 0xd8c3f580ef01e2 0x9fe0388347070a) (w 0x1b6a121c3f30485 0xdb6033831780be 0xfce5d58aa106ed 0xa9c15286f91c2d)) (q (w 0xfdc6f987f288eb 0x1b450344958946 0x1fbc20c876b0c27 0xee424a8829092a) (w 0x189663c86d2892b 0x229a345c30d14f5 0xf941f0870f916e 0x199423f8ca49053))) (q (q (w 0x232e39188e29183 0x23961cf84f91b75 0x3a3248bc6691431 0x13a4686492f8cd2) (w 0x25e633489329297 0x200a4e9c26d1b19 0x14144bc49eb858e 0x161c11c49798c06)) (q (w 0x13941fc85168473 0x86e10d808e89cb 0x281e29a84950a61 0x1434034866d0909) (w 0x11ec33489ea948f 0x3622536c051009a 0x1e340628a8989ba 0x1dac53680ad029e)))) (q (q (q (w 0xfdc20583ff07f2 0x135c01e87f90fd6 0x2c363348a7c95ef 0x53c052808313d6) (w 0x3c4036876b14da 0x2bdc28f84af0f1a 0x3b453a84d70f56 0x2145ee89ea95ef)) (q (w 0x53c05680af14da 0x1dac1fb84af0f1a 0x2bdc5d4851d0a36 0x291c13487ef086e) (w 0x38457e87ca93d7 0x24c12e80a9029e 0xfdc2518eaf03d6 0x24008851d0a36))) (q (q (w 0x2c3408e84128127 0x13a4401425d8cd2 0x135c3d5841384ba 0x29b44f5880094db) (w 0x27aa536c075148e 0x22f43f749eb80ea 0x27ae4f5876b15ef 0x1eac5d484d70825)) (q (w 0x29b404944138fde 0x1eac209876b00ea 0x27ac4008a4704d2 0xf045ee8aea8127) (w 0x20ac46487cb113e 0x31cc0348be30f56 0x1ff2209cc3f01c2 0x200a2d5c7ef0b56)))))))) (q (q (q (q (q (q (q (w 0x1fbc20485ab0826 0x104e3fe80090022 0x1b342d5c24512b9 0x20c212889f07ca) (w 0x53c05680a5077a 0x144026847a9057 0x1dac13380751056 0x135c2578af70f1a)) (q (w 0x1fbc204892b0a3e 0x1eac20984371002 0x24c3fe850d0cd2 0x24e1ba8c9280a3) (w 0x3ca209c60f0ff9 0x15241a5838116b2 0x179c31b85b7119e 0x226c36286c70c7a))) (q (q (w 0x1ff41fb87f90fd6 0x3b8a307c03d061a 0x1e344008301029e 0x183c25384a5121e) (w 0x128c27481430f56 0x10243fe83f904da 0x1dac0a18d710a36 0x129e4a584e91752)) (q (w 0x281a2d2c26d0b49 0x19b4034460f89fe 0x1b1e06d8efa8d8b 0x32a408280b70681) (w 0x133c54b482b9182 0x135c2e548c18946 0x81e103854e919f 0x1e3462f84090825)))) (q (q (q (w 0x1fbc251880109a2 0x18d42f38dae8827 0x18d63f9826b0b2a 0x16fc26d822719dd) (w 0x2a2c5228d831166 0x16dc10586350ffa 0x1dac20988cd14b6 0x9fc5b584e50f9e)) (q (w 0x1fac01b87f70fde 0x125425183470ff2 0x4ec58f42278fe6 0x1dac01880350576) (w 0x1ff41a38b6b06ae 0x9fe3fa86831386 0x20042688c890f19 0x125411387ef04fe))) (q (q (w 0x89e38587f30946 0x128c13fc4e90b95 0x89e3f9822708b6 0x29ec576822f0e11) (w 0xc345e980ed0dae 0x20043fc87eb0fde 0xb6409e843701ce 0x39c40088cd05a2)) (q (w 0x128c26284370f1a 0x317421b8455044e 0x13a44604227886e 0x25d215dc4c10fe6) (w 0x1f3c036876b02aa 0x4f4079805b00e2 0x114c06183b70786 0x10dc23c82bb044e))))) (q (q (q (q (w 0xf040f844138fde 0x104c3c68479126a 0x135c3508a8a89b7 0x1cba2e5c89b14f6) (w 0x29144e18c1b0912 0x54c2e588d70ffa 0xaec1d487f90fd6 0x24c3fb853b0a1a)) (q (w 0x136c40086830fea 0x10dc1ca84790326 0x1e3436387ef0732 0x252215dc2270826) (w 0x4ec0a0876b106e 0x1b1c023804d01da 0x1ff2209c3990186 0x1fe43f58cbb11ae))) (q (q (w 0x25cc400878d0fea 0x10dc1ca81930826 0x89c15d80b70732 0xaee09d80ec8327) (w 0x64e11380c30326 0x30c0c98edd0fe5 0x129c3f74193844e 0x2c9a209c2270d8e)) (q (w 0x3bf43c644798022 0x104e11380c30826 0x129e27c84fd1bed 0x14ba26dcf5d044d) (w 0x170a2e5c4c50576 0x108c3fe85c3861a 0xfdc1c4806d0ed6 0x114c3fb83470b96)))) (q (q (q (w 0x1b1c3f780550cd6 0x129c26d878d098a 0x30c0c984130fe6 0x1cca0c9c437044e) (w 0x53445e4227862e 0xaa45748b60829b 0x64e24c8192862f 0x1f2a209cb810f95)) (q (w 0x12661a38381164a 0x64c401847d0c1d 0x2baa253c13b1e22 0xbcc3fe889f174a) (w 0x200446a87ef023a 0x200c33487ab095e 0x1e3425184a70326 0xd646d287ee85e7))) (q (q (w 0x2f0226dc76b07ee 0x55426d45cb8d2a 0x13fc44c8a070a5a 0x64c401866908fa) (w 0x18d667d86d289b7 0x2f4c0768c7701e1 0x1a863f580e30162 0x1a82385c3550f95)) (q (w 0x23063f78109094e 0xf34399836d0825 0x104e1ac87f90fd6 0x104c6fb86950881) (w 0x11ec36387ef0162 0x64c40186691182 0x53c7284413886e 0xbc4044812f070e)))))) (q (q (q (q (q (w 0x10242dc8635113e 0x1a541bc8c830ffa 0x200433487ab073e 0x1fcc0c98803187e) (w 0x1fd41ac87ef09b6 0x5e2044c6c70e16 0x25842a586290402 0x8bc2fc84090b72)) (q (w 0x1d6c29d88d314de 0x1c0c39887f70de2 0x2246fb83cd06de 0x1d8c00e870b0fea) (w 0x230423d83590826 0x10dc3fc87eb0d8e 0x200c61f88010cd2 0x1fbc26d87f30326))) (q (q (w 0x1460288b72803b 0x2260c9880300a6 0x22423d805700a1 0x10dc00e805180aa) (w 0x64c40184a70cd2 0x763f784db0fe6 0x200c334843700a1 0x12644b740518326)) (q (w 0x3852044c4a712c6 0x2c82209ca7d0bb2 0x1b41148b4707b6 0x24ac1c386290c42) (w 0x104c3fe84090b72 0x1fe43f580890f9e 0x64c40186690f56 0x1fd426d87f3094e)))) (q (q (q (w 0x1fbc1ac8379006e 0x4243504037872a 0x74028803708f6 0x129c33484370fde) (w 0x64c4018c3f1002 0x251a00ec4db0fe6 0x1b4377876b0162 0x3b407880c3003e)) (q (w 0x2f7428187ef17a6 0x200425584a5003a 0x1fcc1798109187e 0x200c3f584a709b6) (w 0x24ca00ec4a30326 0x1a3c3668cc90482 0xe44158ba2806f 0x14ba028c43708fe))) (q (q (w 0xfe45f4408982a2 0x262209c73305e7 0xdb43994441847e 0x260a26dc0c50933) (w 0x33c6c94635896e 0xafc10882348d43 0x33c01088ea8423 0x1f5215fc999046b)) (q (w 0x26bc07746c79316 0x1c2e06687948de3 0x3da43b547638fe2 0x21ca460c0cd0fde) (w 0x8c1a648738ac6 0xd3600288248047 0x1f0a4a3c0d7053d 0x1f240b0815d1872))))) (q (q (q (q (w 0x15744d1833e9293 0x1d3e08a874e92e7 0x1f0a4b9c9730316 0x1a5c4fd497582ba) (w 0x182463680149307 0x26be78485589333 0x3c244d785df0429 0x37f22efc5890a7e)) (q (w 0x3024f5c4b70982 0x16241f340c182aa 0x291e3238cde87cf 0xaac6ff8f5d176d) (w 0x231c5c987ab0f52 0x1bb409e831694db 0x1cf403880f101de 0x294c2c783590f52))) (q (q (w 0x1ef46e28a570bfa 0x2f843e487b114da 0xc5e0ae87c30d76 0x17f42c283591105) (w 0x58c53687bd0cce 0x1ed40ae87c302ce 0x227c0018301062e 0x29bc19d88d282cf)) (q (w 0x276211809c862f 0xa9a19dc6690c19 0x1892306c2a51c2e 0x3392312c6810c7a) (w 0x1f0e6228a5b075e 0x206a529c2311441 0x3712536c4b70982 0x3d344ba415d82ba)))) (q (q (q (w 0x295e52b897494df 0x25d2545ccb512e9 0x158c1f34a9797fa 0x2bae1758f2687cf) (w 0x2422528c0df14a1 0xfc465e49098562 0x201e21e880687e3 0x20a258fc48317dd)) (q (w 0x132c76548298a0a 0x2b663258ad89643 0x1c3a23bc36f08ed 0x194c4c1470f8a0a) (w 0x17de2d485f69307 0x3b32592c35b1a71 0x32cc5434b27818e 0x2afe06e8abe950f))) (q (q (w 0x1ca1bdc7ad06f5 0x6d403740739966 0x29c11b809880df 0x1a547ab40a7815e) (w 0x1eb66048b4e846f 0x194c4ae82330af9 0x105c1fa42338cce 0x1b3c346857c9673)) (q (w 0x3c3a7468d8cce 0x16b419e864896e7 0x36a41048942867b 0x12cc52d45ad85aa) (w 0xe4c3418dbd1a92 0x1aa2324c7030e86 0xf2a5c0c6850912 0x1ea5c8c08b0bb2))))))) (q (q (q (q (q (q (w 0x6fa5d2c00b0022 0xadc15241bf9692 0x13fc02a42b78572 0x130475242b98cd2) (w 0x3546354b49896e 0x119414784629783 0x106427e852e851f 0xf561ea886697a3)) (q (w 0x219e08881131199 0xf4e1e983d11441 0x2d41538b450371 0x17414786470c86) (w 0x341c37740b580e2 0x1f0453a80ed0373 0x12bc271814301e2 0x2d1600287e6851f))) (q (q (w 0x15ce11582310ae5 0x9c41528a610511 0x2f76414853494c3 0x2f9e29883b90a69) (w 0x2fae1c987170dc5 0x225c4278a2d0191 0x20f463888791226 0x1f9c2418e41111e)) (q (w 0x3263f382b111ea 0x2fee15486531b4d 0x213c51d89691001 0x2ff6064819d1eea) (w 0x20f204dcc510135 0x10e47854bfd97fa 0x342422a845b076e 0x1e940a984c50a6e)))) (q (q (q (w 0x225a605c0c3019a 0x302c6c84c0d91f6 0x327404d886d04e2 0x3245fe88790cc6) (w 0x674454409b8906 0x1e3c45781d68193 0x16545fec2ab030a 0x30862708d309817)) (q (w 0x20f22bcc5fd0af1 0x30a643c8c2585f2 0x1b6c3718d9f102d 0x2bb407648178dde) (w 0x313e2688ada987b 0xa42635c30d0549 0x13641c98291957a 0x1792338c67109be))) (q (q (w 0x36a210fc21f0792 0x1b8a55ec5c71ab6 0x2f4c078827900ce 0x31b63f58301054a) (w 0x8842a181cf0b3d 0x1a941668b3b0656 0x1764043863b0d52 0x1a0434a86031bee)) (q (w 0x31b45b386cd0d9e 0x1fac3fc84dd0726 0x7fc13680690cda 0x1dac3d587fd14fa) (w 0x19a44a883ff0816 0xf440c98803119e 0x129c28f83f70a36 0x972034c7ef003a))))) (q (q (q (q (w 0x147c20487fd119e 0x64c401801d0f56 0x1a440087ef094e 0xdb41d58386803b) (w 0x17e43aa87570e0e 0x16fc1b38d3a80d3 0x1aa4356863d0d0a 0x7600e87f286cf)) (q (w 0xf7a1d5c3471aa1 0x404299878d0946 0x1a0407780f10276 0x2d441c443df8d92) (w 0xd6c34f440b8692 0xd4e1a9845a894f 0x38a3abce430a65 0x68415448cf8016))) (q (q (w 0x10dc4158b8c8343 0x283650683f298db 0x31c65cf8f5b0af1 0x1846308895d0da5) (w 0x317a297c4230a5d 0x31ce2048c5f895e 0xce24a6c4a31299 0xebc3524c7794ea)) (q (w 0x31da63cc4ab0a2e 0x138c0a188a51a0e 0x32161238dd098ef 0x28d230fc5c10c3d) (w 0x2f8c40087eb051e 0x1fcc36287ff08ba 0xa3c00e87f0851f 0x9a42c78b4e803b)))) (q (q (q (w 0x13fc66387f0851f 0x6ca3f9c01d09ae 0x64c5f14a358092 0x186e30d87f69913) (w 0x55407688c10f19 0x183c3fbc13b02a6 0x183e401801d08fa 0x1aac048810d0265)) (q (w 0x382444183591672 0x1a0418085b7027a 0x29cc36486cf0c6e 0x131430185010f1a) (w 0x1eac25184950c6a 0x554731410d803a 0x1fdc29944958276 0x1fde00e84170a02))) (q (q (w 0x186c0388b6d0f9d 0x3562460c7ab0fde 0x1be419c8e17016a 0x1b640ca84310752) (w 0x1db423384631bee 0x135c27d87f31a0e 0x3c453a87c11182 0x743f587f901da)) (q (w 0x2f8c400810d0fee 0x185c401860f0fe2 0x381205ac6c50ffe 0x18dc14785d90566) (w 0x8dc2fe85511bee 0x2d409d861b1812 0x4343fb801d0f56 0x1b143ff8be31002)))))) (q (q (q (q (q (w 0x2d6401860f0fe2 0x1fc405a86670c35 0x64c05ac8030c1e 0x2f8c50d8800821b) (w 0x1ffc05a810d0fe2 0x10742a940b58d8a 0x15465f8801c821b 0x55441b84fb140d)) (q (w 0x50457b4553803a 0x2222a9c5530ed6 0xce46ba4089898a 0x35ac68383090f82) (w 0x3c453a876d08ce 0x135c2a883a90fe6 0x14dc296813b11ce 0x154c3f887eb0ff2))) (q (q (w 0x22fc35247f7803a 0x1c241c983090b7e 0x3143e086e10dc6 0x3b40788a751ad6) (w 0x14d4551803b0276 0x13141e685010f1a 0x154c3fb84a30c6a 0x743f887eb0ff2)) (q (w 0x2d43fe8be31002 0x1a322a9c6c50ffe 0x194c3fa87cf0b16 0xf7c36489c300e2) (w 0x186c333860914fe 0x1fbc25186350a42 0x1ff42a987f1003a 0x1ffc5f18801016a)))) (q (q (q (w 0x125400e43df8d8a 0x80c31144958fde 0x36f447985e70d4e 0xd6c31f84311492) (w 0xc24181819506b2 0x119c23183a90602 0x135c2a887f30eda 0x1fe41ef861b0a66)) (q (w 0x2d43fe87ef0fd6 0x200c00e87f1092a 0x1b143ff8be31002 0x93c37f860c87bf) (w 0x72c313876b0726 0x1b3c34a85e7106e 0xd841ad84310d9a 0x119c46184630602))) (q (q (w 0x743f587f9198e 0x2d43fe8a7f07ee 0x1dac1258de6892b 0x20dc0e5862703fe) (w 0x1a542f3860b03fa 0xc0436686cf0d2e 0x743f587f90f56 0x199c1fb80b50ffa)) (q (w 0x3514101875c8a43 0x36f435386210c52 0xaa41528d6104ee 0xfdc3f587f90a42) (w 0x186c2b1866714fe 0x2d41ef85270ffa 0x2f8c4008553003a 0x200c3f886c50ffe))))) (q (q (q (q (w 0x1f040338f6a8a43 0x258c1c38b430c8e 0xd6c42484651a66 0x1bc2c587ce8aa3) (w 0x28c429f83470ab2 0x270c2db876b0fea 0x121c24489cb106e 0x29fc24a85510a42)) (q (w 0x149c30d85630cce 0x154c3f783df07ee 0x1fac3f88be31002 0x1ff400e86c50ffe) (w 0x172a00ec803016a 0x183c00e40b5873e 0xf7e13c860c803b 0x188431382050bb9))) (q (q (w 0x746448800892b 0x72290c6c50ffe 0x370c3b641938326 0x7450d85208aa3) (w 0x1c1200ec1930fe2 0x64e574836d056e 0x23a1d2c3ed0749 0x8fc54e80ad077a)) (q (w 0x23e4bf82eb0422 0x148619689390661 0x27220dfc197037d 0x140471345538606) (w 0x14fc2c3890a8ab3 0x2ffa2e5c6670bfa 0x1776123826d131e 0x2112307c97f0039)))) (q (q (q (w 0x172e3eb85cb1726 0xbd430dc70b1235 0x173c51c4635859a 0x340c64b468d8c6a) (w 0x16dc40583470d8b 0x30c38584cb03e2 0x1f5c34688431b22 0x16142cf41f184e2)) (q (w 0x105c713863907d2 0x255c7178b3f0482 0x1754325869104b6 0x23bc76289c1028a) (w 0x1ed42618a3911be 0x51600e8d1d05de 0x18d4120c2ef0039 0x18d61d889708997))) (q (q (w 0xb8400e87631235 0x1a3616687b512fe 0x1d7627d8501167d 0x179c44b86510da5) (w 0x101c40a829d175e 0xd7c061830109ae 0x3bc14a8a651156 0x162c02d883d10f2)) (q (w 0x6141558bfd03aa 0x101e3e4878f115e 0x281406b81a90e91 0x9bc14c829d151a) (w 0x142038195054e 0x2dd2203c1850556 0x1f244bf8bad11ee 0x23f4034476b8556))))))))) (q (q (q (q (q (q (q (q (w 0x1bb435f84310db6 0x119c2328d3507b6 0x26840d1888313ce 0xd7c203886d0e2e) (w 0x20944428879107a 0x145154407800a 0x6b40d5876a8ddb 0x3747ae87a48ed7)) (q (w 0x143e48bad0f1b 0x20f403380ee8f1f 0x4ec1948b4b0196 0xc040218d7514ea) (w 0x331c233876d1a0e 0x158c15581b5104a 0x260c1f68e8a8f57 0xc4c30586d3048a))) (q (q (w 0x1eac26b86ed0cce 0x1e3c0f5822304aa 0x143e4845d0ed6 0x35c5ba4245880e) (w 0x2a74019808e87db 0x280c078878300b6 0xc6450282ed0f92 0xa6c14e8b4b027a)) (q (w 0x23e443878d0fce 0x52203cf1d1079 0x2c02376c8070f76 0x1dae3f3885f0292) (w 0x1ac3c1815513d1 0x23c3f38d250f92 0x2a543c1476b8ed6 0xca45d38263111e)))) (q (q (q (w 0x25b43c143298f92 0x5a4194813b029e 0x37414d82a104f6 0x23c3b58b4b0f4a) (w 0x2c043f3408f8fce 0x1dae51b86ee8653 0x217c194c1430651 0x14fc2c38c268f1b)) (q (w 0x85c44f8a2c8f1f 0x331c152826f053e 0x4bc180884f0f92 0x26dc0a980dd098a) (w 0x40441387488f57 0x353c42740f981f2 0x1eee3d2878d136e 0x21413180a301f1))) (q (q (w 0xcbc50187831dca 0x4a43e487bb112e 0x54c06e84c5025e 0x2d2c3d2878d0f56) (w 0x11f44d340a38fce 0x28c20387e681f3 0x199c34a86cc8147 0x1e365238b0e880f)) (q (w 0xa823d5ccd71079 0x3a1a227ca4b089e 0x1eee1778905089a 0x20b2161c2c303f9) (w 0x141457847cf800a 0x1fbe1848e5a8fd7 0x1c023f8c5b91015 0x22b441e470184f2))))) (q (q (q (q (w 0x20fc24187bb105e 0x1f523ddc2ad143a 0x1eec33f85991726 0x14841808c2f1066) (w 0x7441c87b1055a 0x1eee28180b48a43 0x1d3a3f9c06b1669 0x23823fac0db01aa)) (q (w 0x3a6408e8995197e 0x2b24213411d8cc2 0x1fca213ce95038a 0x169c1028d1f1a6e) (w 0x376449d8f1b0382 0x20ca102c19d02e2 0x1fde3ea87f3977a 0x20b22a6c3210a99))) (q (q (w 0x1ff64ad87f98cfa 0x9b43ffce950ee1 0x1ff41808801865e 0x1a743d885430a9a) (w 0x3ac434189190f26 0x18ac75948038cda 0xcbc18087fc8c57 0x14fc30082e10c56)) (q (w 0x3ac440188311882 0x24643c987f7185e 0x1ec4141866d0d06 0x1fde3ea85211072) (w 0x3a923fec5fd07cd 0x227c6df899f0d2a 0x18cc31c89dd0ba6 0x164c33087b114e6)))) (q (q (q (w 0xb844d887929007 0x1f52405c2710f62 0x18144058ebf1002 0x20c43fe88331006) (w 0x4e23fec83f0faa 0x2945cf809109ae 0xa8c04188330286 0x9b43d88301113e)) (q (w 0xcbc16689208123 0x9b4138805b0122 0x20fc74a87711322 0x24464a87928123) (w 0x9c43ea87f70ffa 0x1fe2048c5211072 0x19e441f83010cca 0x9a42cc8e5f0662))) (q (q (w 0x24641c80910562 0x9a419982f51e79 0xf9475241398562 0x12f426686330c76) (w 0x164c3c480eb0b9e 0x20c2075c7b10056 0x16342c98833040a 0x1f54075882d12b6)) (q (w 0x20f408e883f0272 0x20e429087b10122 0x3ae1588e408123 0x326c08ecd291065) (w 0x120c07587d504e2 0x148441c8091105e 0x3ae11d81b28123 0x24240eb832b0092)))))) (q (q (q (q (q (w 0xa2c1448169059a 0x9a41588eed04e2 0x325a09cc0cd0b32 0x20fa0d9c6790c96) (w 0x256c72f8d4b113a 0x54c41781b3107a 0xac42cc81390f26 0x6ce69088328273)) (q (w 0x24409c87d5185e 0x1f542c6811c8547 0x47613880910272 0x15e45a7852b105d) (w 0x23ec41f45218fa6 0x348441985210a57 0xc7408e81390faa 0x24604882a3064e))) (q (q (w 0x30bc41984e31a61 0x397c629882f0faa 0x741568d4f107e 0x2ac4416411d8122) (w 0x24400e811d055a 0x36c208ec8390123 0x23ec448413982d2 0xc9e167871a8547)) (q (w 0x7a2290c1531919 0xa9c15282b70456 0x1a8c555845a83d3 0x240436942b78946) (w 0xa9c1158e7e8e37 0xb2a3c4c271118e 0xb2e0fe816712ba 0x238446d8aad0541)))) (q (q (q (w 0x12bc49342ef85de 0x100a3e9c9b105ae 0x35c41e7804118ee 0x138c62a88a50a3a) (w 0x100e0a18a7501e2 0x17923fbc005111d 0xb5c6d447f9878a 0x20061368a788ffb)) (q (w 0x4921bdc37b08e1 0x200e1788497892e 0x34aa405cb950039 0x1a442e78bd7006a) (w 0x35fa349c6c50d26 0x127c16484591e6e 0xa32164c12d0caa 0x82616a8da90412))) (q (q (w 0x23e4278245011d 0x2112122cd710809 0x14420449f800a 0x2e1c1d98022902b) (w 0x12ac6f040238e22 0x14fc72282148e23 0x24a413c18d0b12 0x20e2049c37515f6)) (q (w 0x26c42f483799ae 0x101e27d84069093 0x2a943f680c3056d 0x22be54c82b782e2) (w 0x1c3e304836f0e1d 0x22ba460c41f0a6d 0x3344dc48af8b72 0x23f60b88aa491cf))))) (q (q (q (q (w 0xb22480c0010039 0x134464b8ed91a02 0x30c427876305ea 0x17f43298b088593) (w 0xe2484ccff120b 0x163463f490b9776 0x9f44a349198cc6 0x136626c8c7a9243)) (q (w 0xab444b87f10039 0x32744f0886f0056 0x249e0da86630906 0x16241f38e530ab5) (w 0x225c3f8886f0a7e 0xba441f8409005e 0x1fc649388610506 0x218249cc2ad1769))) (q (q (w 0x20fc49387b38f66 0x1fa2493c891068e 0x2562493c9271dda 0x16340f586011882) (w 0x9c40df84269277 0x109e0388171037f 0x271425084d70da1 0x198c49d81fd0d32)) (q (w 0x174c756862b0b1a 0x14fc1f3855b06a2 0x11143f4842710de 0x2734776889710c2) (w 0x31fc00e82e9139e 0x198c49386170b1a 0x20fc01788890f9a 0x21bc661801c85d3)))) (q (q (q (w 0x3bb464e82ad0fd2 0x30c23f86630cf6 0xba617488511746 0xf9e25b89fd1739) (w 0x326a222c5b912f9 0x225a315c2e90896 0xf9c3d946998056 0xab400e87f110a2)) (q (w 0x19ec64e85910fd2 0x11443158891139a 0xd1c174844b0892 0x2182174c83f0cc6) (w 0x1fa426283e799ae 0x1a62224c83f1dda 0x11fc430885118e6 0x3252315c83f0906))) (q (q (w 0x19ec156801d04e2 0x198c22487a70c56 0x8544378eed0fd2 0x114a224c02f05d2) (w 0x116a315c43708fe 0x3bb43f4883f02e6 0x37449c469985d2 0xf9a3d9c01d0da3)) (q (w 0x20fc22486990906 0x225a224ceed0fd2 0x1c40b8802b037e 0x273c00e885110c2) (w 0x22442c68c7f12b6 0x198c77687e90892 0x854437883f1112 0x311a0dfc02f05d2))))))) (q (q (q (q (q (q (w 0x2eec1a942159a7a 0xd841c342e9801e 0x11261b0846686a7 0xc15287010551) (w 0x143e304850e8d33 0x14da3f8c5890055 0x285a493c4c3171e 0x142249cc60907c2)) (q (w 0x1426143800305aa 0x24ee4f78def13d1 0x177e4cc83990bbd 0x2512162c4390589) (w 0x15162dc85450a8e 0x101628e84890809 0x1e4a081c0e30205 0x198c62845479426))) (q (q (w 0x255e6a781be928f 0x724aec2ad0039 0x545b94947928e 0x25c65d8884092db) (w 0x23024b6c01912d9 0x141449948c182a2 0x19146d0497d8c12 0x214a4c7c2a50d32)) (q (w 0x1cdc4ab4999928a 0x1dd24e0c01d134f 0x16443ec8c49152a 0x246442d89751382) (w 0xa6c13d86d102d2 0x7415680dd05da 0x271669287969383 0x20bc3ec80711382)))) (q (q (q (w 0x269e00e89a70b22 0x251c4d3847f1081 0x24d3c9470906 0x7415689a71886) (w 0x251c23f87d68003 0x31cc3ca40018002 0x677680009383 0x7439b8ef9037d)) (q (w 0x1f8a4e4c9a70002 0x24644a889cd934a 0x281600e8eed134e 0x3bb44d38cd70f15) (w 0x1fc40518c73140f 0x3bb44d380011392 0x281c0a489cd003a 0x7477689a71232))) (q (q (w 0x281460f893c8003 0xcb4195813b041e 0x1bac137865d158a 0x417680dd0da2) (w 0x741568eed1392 0x28e6ab877e8003 0x6fa06ec0dd0039 0x11fc4168ef918e2)) (q (w 0x441c858d134e 0x1cdc00e420f928e 0x151a368c1bf065b 0x1dc4271893b029e) (w 0x1b4433a87d51d2a 0x44a3801d037e 0x269c107861712ea 0x20b2107ceed1a9e))))) (q (q (q (q (w 0x251c107854788fe 0x1fc439b420f8002 0x151c00e81bf1dda 0x251c000820f107a) (w 0x44a385471a9e 0xa0c0f285468003 0x378c3ca420f8002 0x23ec00046758ec6)) (q (w 0x1c433a88408da3 0x3b6c3eb84c309a2 0x7943da820f1dda 0x1b440df80010506) (w 0x36c5eb420f88fe 0xbd44628ed9012e 0x19d6268820f1936 0x1cde25e84cd12d9))) (q (q (w 0x25d438787639db6 0x231647d81be8fe3 0x83c64d80010fe2 0xb244dc87d68fe3) (w 0x1a741df87f1105a 0x326c000828303ca 0x1fc60a18543041e 0x20443ec8c950f2d)) (q (w 0x198c1df867b0cea 0x83c000828304e2 0x214a3f8c7f10a86 0x198c33d8c9d1022) (w 0x246610780010506 0x19d43ed8f510f31 0x83c1df8c9d1062 0x26943ed420f9232)))) (q (q (q (w 0x1fc410746759062 0x1fc60678d90841f 0x14261388509054d 0x2e6a48cc9b30001) (w 0x2fdc25b84c11e12 0x198c44c891f00a2 0x10dc4fe8c9b12ea 0x83c4d88848923f)) (q (w 0x213a49ec00104e2 0x32724a3c20f1232 0xefc3f349a788fe 0x52400080cd1372) (w 0x83c48c883d08fe 0x242a49ec93d128e 0x198c00580090206 0x2e32081c43708fe))) (q (q (w 0x40c21b847f1916 0x242e10787a5134e 0x2ec5e084cf0031 0x40c0a58b8c8177) (w 0x9c43d088690fc6 0xefc64d84370002 0x1fb43ea494788fe 0x2e3426b80c31de6)) (q (w 0x10dc23f800118da 0x1fb648585b912ea 0x40c25188fd0f15 0x42dc87ed0072) (w 0x1fb6485843708fe 0x251c3f681430ce9 0x269c23f83bf1936 0x120464e4675927a)))))) (q (q (q (q (q (w 0x11dc05d87608fdb 0x10dc08183bf0126 0x1fb43db879708fe 0x24e331853f0b12) (w 0xefc5c6814b0fb1 0x214c23f84370206 0x24c00082710f2e 0x247c27f88c48127)) (q (w 0x19d400080930902 0x17ec22d4093927a 0x2ee42184c51a7e 0xe406d843905d1) (w 0x212c42185b90176 0x327429b8d090fae 0x131424183bf1936 0x54c107884f0002))) (q (q (w 0x2ee49e80930f2a 0x20b477689a50fad 0x50c42040db8126 0x24e06d80930176) (w 0x17c05dc6a108e9 0x9c400180f101da 0x42b189a501b7 0x52e24183be8207)) (q (w 0x9c43f88de90a11 0x120c15b42e982e2 0x3bb417487d4856f 0x40e0008103106a) (w 0xefe2c48663139d 0x27dc71883eb0bbd 0x209c0f7828103d6 0x4141820f0012)))) (q (q (q (w 0x11742c48c1d0022 0x39bc331853f0126 0x20bc008cc410013 0x413881b5077e) (w 0x11d608188310c2e 0x11d423bceed0fa9 0x3bb400887da88eb 0x40c30b800104e2)) (q (w 0x177e1df87d88023 0x1a8407645fb8fb6 0x33e401e860d0df2 0xc2b182a7032a) (w 0x24c22e800104e2 0x40c00885fb0a7e 0x52e0a588528ceb 0x40c00885fb0cea))) (q (q (w 0xc4818db48023 0x17ee1df88568207 0x4623a89a50021 0x40a23ac7031e1d) (w 0x19d61388ac91b8e 0x16a443284c90bf5 0x132600086750b4e 0x1f6a2fdc1430021)) (q (w 0x52e2fd84c90296 0x17ec0a58eed0bbd 0x17ec767414b8992 0xb5c35344c98cc6) (w 0x132677684c88bbf 0x34242fdc4fb12d9 0x1314350c8c10a62 0x120c30b81410ed2))))) (q (q (q (q (w 0x4409d84c90b22 0x1be409e878a8df3 0x255c26485910022 0x50c3ec46f98126) (w 0x4426485910df2 0x31c39a872c8993 0x2b243f88d91059e 0x13240b88a991376)) (q (w 0x413880030296 0xade15b80008297 0x152c288864308c5 0x24c15b882f154a) (w 0x16e454c800102e2 0xade0a580010022 0x20c41df8143105d 0x11dc0a58011056e))) (q (q (w 0x107c2fd40118296 0x52e0aa85370a62 0x1fc40b880c70a11 0x6d400442b79b22) (w 0x310430b800104e2 0x2610780111092 0x440048eed0fcd 0x13647354009841e)) (q (w 0x31c25384090006 0x1f9c0388d910fe2 0x2214004886d1dda 0x9c40088849107a) (w 0x26049820f0002 0x83c4248eed0651 0x16342c887e28023 0x389435343298012)))) (q (q (q (w 0x2b2408143bf85aa 0x1b440df410384e2 0x21f415b8868837f 0x9c42c685890652) (w 0xade00880090002 0x247768cd70fc5 0x1e7421387988653 0x204c24d812b0f16)) (q (w 0x18cc1f18af5043e 0xc5418e863913ba 0x17f45cf857914e6 0xca45068cff185a) (w 0x198c28689191dda 0x2422e820f0002 0x158c0df8a6f0022 0x2422008c2b70126))) (q (q (w 0x60df80011b56 0x4400089cf10b5 0x4740048663056e 0xabc00e40018012) (w 0x461588dd48013 0x4146368ca9119d 0x24e2c987a908fe 0x14143ec8c8b1739)) (q (w 0x10dc23f84ff0a06 0x22ac3eb41bf8b26 0x1f7430b8091037e 0x720dfc4d70002) (w 0x11746b9420f85da 0x1f7215bc1bf055f 0x185c04880011a8e 0x1f9a194c7d90fae)))))))) (q (q (q (q (q (q (w 0x120c2c988111362 0xa0c13889cf13c2 0x2782213c3290cc2 0x1984213801d055a) (w 0x6fc29044278652 0x109c3c589cf0906 0xaba0dfc6610652 0x24e0df82b70126)) (q (w 0x720dfc00b14c5 0x1fa415682af91f6 0x353c3eb42b78126 0x24c3f482b71562) (w 0x130c46888108127 0x114a15bc2ad0906 0x13ec05a43299e12 0xaba05ac0010cc2))) (q (q (w 0x1fa46a787d71476 0x109e50c81fa855f 0x1a8423bc6130ed1 0x26cc3c58153098a) (w 0x167400e84270fce 0x244c5e680b5055a 0x120c3ea82af0cc2 0x2d604980010f52)) (q (w 0x1f5423f8ed70fad 0x24c3f180b50fb2 0x1f8c4a887d4855f 0x109e04980b50fb2) (w 0x2e8c3eb8e4b17d5 0xa2401280c3018e 0x1f743ef87d1050e 0x2d7a143c2710002)))) (q (q (q (w 0x1f4435182d5059e 0x12ac25280010fba 0x128c3ea82870812 0x1f6421384ab094a) (w 0x7404987e3016a 0x50c1578913055a 0x1f72143c0b50fb2 0x24c3f180011b72)) (q (w 0xa1c3f480b50fb2 0xab62f48b06850f 0x19dc04980010b39 0x18aa213c2af0cca) (w 0x1eec48b87371e12 0x1f9c04980010f52 0x109e2138665050e 0x1fa400082ad0fb9))) (q (q (w 0x2d43ec87e3084e 0x34c3ec44278126 0xabc4f6801d016a 0x1f52069c2870fce) (w 0x1f7406987e905f2 0x1f6404987e30002 0x24e21387d7016a 0x263205ac68113e9)) (q (w 0xfac49940d389c2 0xa1e3348505114e 0x137407684db01e1 0x12bc509851f07a2) (w 0x5247ac87df0fa2 0x1ccc2518acc855f 0x31400e836d11b6 0xbcc0768ccb01e2))))) (q (q (q (q (w 0x5247ac82af0fce 0x1fa43ef87d10faa 0x1a9c13b8714855f 0x68c53f82a5118e) (w 0x16dc2e987db1412 0x1ea458681ff0fbe 0x320c3ee86cd0602 0x19a434a86c90bce)) (q (w 0x15c41168d788347 0x4cc53a8d8f04ee 0x14ec0a182a515d2 0x2b7a099c7df0fa2) (w 0x1f6c0c48221023e 0x99417881ff0266 0x1ea4586801d01ea 0x1b34180843d0942))) (q (q (w 0x1b242f38c830fba 0x1f9c0d186690d2a 0xc04463878b187e 0x4ce33486950d9a) (w 0x30c097814f0d8d 0x22c0a180f101da 0x1f8c3d48b0d05e2 0x4b47aa812a8347)) (q (w 0x174c2cf412b97f2 0xf841b789530c6e 0x20c0a68768845b 0x1f54116847b0256) (w 0x68c6fe8603116e 0x7bc33480930266 0x2c34132878b05e2 0x37ca095c7e30f52)))) (q (q (q (w 0x25da099c4a307ee 0x68e36486370d02 0x68c30184cf1bf9 0x1f8c33487e70266) (w 0x2c341328c3f0946 0x4ac25f87e30f52 0x9b463a412b8f16 0xfdc3638133829e)) (q (w 0x50c078805b0a3a 0x135c28285031bfa 0x4ae3c587e30256 0xbcc53a84a51b11) (w 0x68e0a1895117a6 0x4ba116cc110039 0x740a7808505da 0x31c25180c31316))) (q (q (w 0x68c4a88edd01e2 0x1f9c3ef87d10286 0x1e2c61f87d50752 0xf463f482af0256) (w 0x150c310856911c5 0xc241768abf1b7a 0x1834153801d0606 0x1c8c05980c715d2)) (q (w 0xe4c39981a30dfe 0x128c25284ab029e 0x10244a88bd31316 0x50c07880ed0faa) (w 0x1f7c3e88dfd079a 0x1e2c61f87e70256 0x158c73480ac884f 0x2ba430682630602)))))) (q (q (q (q (w 0x68c37f80fd0166 0x12ac0a783930942 0x262c17984250946 0x1f7c3e8895117a6) (w 0xe7c30b850d0f52 0x16c0768695090e 0x30fc3f3814301e2 0x1e2c09586690faa)) (q (w 0xf442138503087a 0x69a059c7e9055e 0x1f7c3e887d51e56 0x18fc1848c790257) (w 0x1364233876d054a 0x138c4618eb508c6 0x16d20d1cc3f0fce 0x68c3eb41a79686))) (q (q (w 0x1fa4157878b0166 0x68e68384028167 0x1162157c65508ad 0x3ba1e8c8bb0876) (w 0x402201c067019e 0x109605987d902a6 0x35ac23384490255 0x1f54663876d0612)) (q (w 0x13fc6fe87d70752 0x109426b84fb0a02 0x4ae05987d90fd2 0x10963b486130fa9) (w 0x1fa429385230d42 0x109e05987d902a6 0xcbc19882ed0565 0xd846b081f685db)))) (q (q (w 0xaa414a81ff04ee 0xc0444f82a51106 0x128407e826305da 0x10646fe86950872) (w 0x1f543098769083e 0x1314290847d0fae 0x54c3f487a90fbe 0xfdc04980b30fb2)) (q (w 0x3f630b812b084e 0x1f6427f847d0a69 0x24da095c7e90166 0x16e469d87db0a72) (w 0x143c31187dd0b42 0x13044f5844b0faa 0x1a7430b85350a66 0x213c7e5168a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,67),(2,16979533911),(3,1805979735667294212),(4,136901614182452),(7,119860593524869),(8,139104932864169),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1474612),(17,11953954086055577944073),(21,139103523110999),(23,17047003262),(27,9408979023552426246306),(28,120960776290437),(29,563012082002665501),(40,1121518367771648162),(42,9076798002144061571207),(44,59848285179029953738506375),(48,391853304319385607),(50,29139809861637),(52,171520924371703910905134335326793866002450),(55,74962256284648831390654481),(57,34156065568772145860386820),(63,1117020816129425449),(68,8302034751047790207121),(71,9298122884637088776313),(72,136905371811912),(73,16711483432),(75,1139531666500911292),(77,138555177050236),(78,8892344075504718160017),(79,609136020754362200886062203014),(81,1080943082923106385),(83,62871743399174749788635270),(89,92367433244712),(90,1130473333042503774),(92,1139534415481471191),(93,30830043609109044341678086),(96,1013428677844263057),(100,6912786473),(104,139100570279988),(105,572010485164728349),(109,459407297723301920),(110,10537312308),(114,1753239),(115,1139534415280095380),(117,126456656355462),(124,123709756727456),(126,756691057517666344),(127,8302025724603659403412),(128,1013431975908999325),(129,4612163440123956338729),(130,136904097587350),(133,7382818857),(134,8892362091551488606377),(135,76170591758970140002320532),(138,80273342496881),(140,1139547610292166804),(141,1842030525603495980),(142,16711024712),(144,1013431976714756256),(147,66498483964537087903039633),(149,7933036792787315441704),(153,8892267504960976068744),(154,1130525566757953671),(156,11074183221),(159,38387305766268417840873500),(162,626472622171562597210433175604),(165,77077876451018867406913681),(166,6510157841),(172,53332555735048),(173,2150098844208105591415719610859524),(174,89618654216292),(175,139105000063149),(179,17114325164),(185,9999818793),(187,2804229396312120008710),(188,10773132750418941878276),(189,262473513614020486333089488900),(190,88255274414892394825711620),(198,810742502202318980),(199,1026915284316102788),(200,1026919682362613892),(201,262465353659958059705802522633),(207,631423777459952433327488295118),(208,4161134599),(209,4612163453320512069704),(211,62127776194607),(216,95668787273862),(217,126448669466665),(219,69826572509271),(220,232759023957432530170441416708),(222,1148557008569884834),(223,1237125),(227,20771398479259925572409339057071931438),(228,91814120259625),(229,563017031214809165),(240,6936696433976968110220),(242,1139537711398051893),(243,508963389318750249),(244,4575269945378930466844),(248,76473450434696398481571893),(250,19949194669693524498358278),(251,262474118076930293647676858374),(252,1121531563320582360),(253,76473007712840831697797300),(254,102266259734690),(258,4685977454512118865961),(259,486444289657118765),(260,572025875709927444),(263,12684861492),(264,105016045478050),(266,262471701406067350285861797892),(269,918838238302544004),(271,138554371768461),(275,2150158270771006149771421127090180),(278,63475837256996001871011892),(281,631425288912419899384035377314),(282,3556843525),(283,1148550411634614491),(284,1085494519158989007),(288,16980090932),(289,16040190086),(290,20605184110272963916698429520840228892),(297,1044962115666501694),(300,855785096015511697),(302,9408979020803647135906),(305,102266460979345),(319,8523620444),(320,102266662445202),(323,9408979007059281985743),(327,1148550411634475177),(328,8275532637455768428794750962253856),(330,56630687899710),(337,139654083772469),(342,69826572509281),(343,138003206406292),(346,8892375578158698905764),(347,9335174030110500528296),(348,9408852906269715611783),(349,1318932),(350,563012082607079492),(351,3557031941),(352,137455463973027),(353,1130507421997170850),(354,120411020042388),(355,1040481),(356,72543961856044646663897109),(357,77075957777940727406543002),(361,508960089374457885),(365,1148557009375502556),(366,1819512526996881452),(368,103915527094429),(371,8892380109241955295273),(372,563008234316013609),(374,9150440841257436840093),(375,77078356133923174164635796),(377,53331616145440),(380,4685981958111478079561),(382,10000015389),(383,88255311515560969450618884),(395,110621361578704934185582662),(397,62127776186415),(403,68725651234869),(404,8449599697538260811982),(406,140204444549172),(410,80273342496835),(412,262474421489161483201370275844),(413,140202833797270),(414,2474706541639984282934696663859250),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,68177841807427),(423,1459221259950268420),(425,391857152945356807),(427,125358017388676),(435,20771479601467979749581632342684287020),(436,12027664488512367419398),(437,98530332314965985013850118),(438,1787969188669833225),(441,120960776052883),(443,117661570228358),(444,126457663250566),(445,42374132407927120099688654873073696902),(453,1139547610292166844),(455,5387097861545668452381),(457,15053020595190753755202),(459,923326993851793540),(461,68723436593188),(462,932334193106534532),(464,4787215711312213245700122248380584),(465,986377388634980484),(466,15436669071),(467,119860593524899),(469,887277853652852772),(479,563017027187785773),(488,66498963742014240405487756),(489,69827377635407),(490,69827377619015),(492,38387453479846891496267846),(494,1148557009375109289),(495,1324114368224452614),(499,1144037459110731817),(502,1135006621899997308),(504,9408807865323961368719),(505,9408924972111030304974),(513,4899381253),(514,20605184110272661205574135652058136604),(515,1148544913673773246),(517,563005483926495240),(519,139654620708951),(520,2150173129678439523142843855552528),(521,980480551227314681445693800480),(522,2271892347914856037619194541916176),(530,11275468840),(531,23295447943656903581080091538255579927846536478760),(533,131956429430928),(534,1044962114592628775),(538,1801492083522560018),(543,8892371100950639263949),(544,113262516625542),(545,314470623812366244741155962896),(546,563012082607030340),(548,51682885574663),(551,70126147123818736689520804),(559,89160972718468832767918086),(566,47833453944865),(567,47832983986183),(569,999917878962077846),(570,262473514794756239832709087236),(571,92368641007656),(572,98966516703367),(582,441403896880578610),(583,999917878961823879),(584,18777495598732707710884516554229530665),(586,279807698249605407915045617680),(587,56826376431345253139759244),(588,262470492037476336642019180553),(590,1013428677508309140),(591,1139537163924217958),(595,436896997912944648),(598,486444291670188037),(602,22542136090629),(604,139104395952301),(613,139102583758934),(617,508963389520404559),(620,6510305367),(626,572010485164662857),(647,1148544913673674942),(649,59380405968901),(656,123709958062237),(661,17046241333),(663,72846082666534655126405265),(670,138554573168781),(672,15436906723),(674,7969660041314437996604),(675,136903760986184),(678,5111763977345377460462385953521821),(680,69826438160422),(681,17614360195766439160938313898084442116),(682,11207950423),(683,81922810978333),(684,9408924968811891384480),(690,4501505510174120886311),(693,7181492294),(694,7181492262),(695,7181475908),(696,56631425761287),(697,56629546967087),(699,1135030266232430748),(703,1148554810352246968),(705,125358822563987),(722,1085498367919530129),(725,5172635966768994041551097521520782),(726,69827377405997),(727,62129789599789),(728,67627347927078),(729,62129789706317),(733,279807395833728110513388732462),(734,508966136688746544),(737,8523751527),(740,13429734148748914294828),(741,631422266265748373354347937854),(742,123709890871459),(750,8892294511161953140777),(751,563017030878797853),(752,702641815212294197),(753,1135039063399170220),(754,1135037413527748780),(762,314470321470415540720478142508),(763,33854018585804027250196524),(764,13503584177088541343790),(771,136349911810068),(774,1324114368895713286),(775,103915527094324),(776,42374132432687432042625728914939805858),(777,598033),(778,1144045712428351662),(780,283753167957860360),(781,963856087936106549),(783,563012081197359145),(786,77078097798420454123036742),(789,136903963369668),(790,9408947495606993428642),(794,68727664648261),(804,172884213875445636268416117091897860112430),(812,124809335308436),(823,56629748113444),(824,1010196855158174857030407831584),(825,9187591057124946780308),(826,563008232436965417),(830,572025878663061566),(836,69826371084375),(837,8523849838),(838,117660429172822),(841,626473528865981354678257164436),(844,477415648314859524),(845,702641815212294177),(847,436892599463755784),(848,631421963886746561794349965457),(855,9076870067984973611171),(862,95668787273879),(866,1139531665158414484),(871,140203706269886),(874,178283314408939000453610389508),(875,1040422),(876,1769950938648330244),(877,1787965337157812228),(878,572024229798355023),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(882,828755251108651144),(883,20771479616315401206964439781539463174),(884,463918595274473513),(885,1121499673456427156),(886,74357239914028594649202823),(887,19949194611137382822494212),(888,11275468820),(889,9335169517714511872120),(891,3350821),(893,3252519),(896,32038969419713175794016260),(897,14352044320389790793794),(898,1783483730447679532),(899,14499618272979467206722),(900,1819512527466643500),(901,963856087936049173),(903,1148544913069760719),(904,2576175538225075449395465035399212),(905,3350833),(906,32038784983802034472189980),(907,6912925703),(908,508960090045882397),(909,631423777755140872551546732710),(910,80273342496875),(912,139102718140621),(914,2662693),(917,3252551),(918,262463237744544753136515039236),(919,21104030014092484896046889293444563007),(920,14942340130748496445506),(921,14610298737421724516418),(923,139104328851662),(924,47153494017794982931603477),(925,463924644064911433),(926,6014201573512971722793),(927,1026900988382969956),(928,4169401060405856100425),(930,463910898357043207),(932,1134987379439861884),(933,1143994578694602878),(935,131951194325124),(939,557139516273066095543455465545),(940,963850593599782998),(942,9408852910117939150934),(943,1035908187637710950),(944,1008886589873487968),(945,9408979020254495228066),(947,657604719426961424),(949,163423802734129352690551111686),(950,6308945958),(951,139099563647028),(958,119989097659022580941733892),(963,108312969494662),(964,262474420603587150627922395140),(966,47833655091207),(967,1085494519158710445),(968,80273342496840),(975,56631426015279),(981,138546787393577),(982,9408924972660920287394),(983,72543813890236556329541705),(985,136900204798004),(988,69827176046639),(989,9408947495057036632279),(991,1031448024223162516),(992,5838544903),(993,572025877320769606),(995,131948576776265),(997,120960709066900),(999,139102583201864),(1001,68725986730013),(1008,68726724976693),(1013,9408956492909435781240),(1015,252559717614711136174987091972),(1017,126452360609833),(1018,131951932645510),(1019,1080932088410931287),(1020,1135037413527888044),(1021,508950742452011053),(1022,572025879400980509),(1023,79171347349545),(1024,8892344067803103477896),(1025,56221433906192022104064140),(1027,9076811514592278274183),(1029,76473782548131926531915828),(1031,454900949786730537),(1032,9335079445721628745908),(1034,1139533865389334624),(1035,1260136399559208892119734373530681077569470468),(1036,508960090515800137),(1037,1117012568181407864),(1039,16107004001),(1041,1116972980930379896),(1044,1148536666665394383),(1045,9187478466033005797508),(1051,131948912320553),(1060,138555176222816),(1068,123616465476733269268643844),(1075,572025874367619093),(1081,20937612818534210775861838628795260994),(1087,572013783632502857),(1089,5839044670),(1091,1564851),(1093,68726724984891),(1100,1108009218291196102),(1101,69827377741886),(1102,8523849822),(1103,140200551743650),(1104,314470623664994976676645978116),(1105,108313439240333),(1106,6510272582),(1108,6912786470),(1109,56631157776457),(1110,8523849825),(1111,7969556451925133008937),(1112,515044718533180521813973803150),(1113,572025879736934462),(1114,9335178533160573698252),(1115,140203706269907),(1116,1139547611030364308),(1117,66498963579883003948712076),(1118,4899209233),(1119,1007678),(1123,507957),(1124,140204713017564),(1125,14647165198473687015494),(1126,69827377725500),(1129,60480052568134),(1130,140204712886460),(1131,1085491219751608480),(1132,171521090464356158835883649262087309901865),(1133,140204712886453),(1134,69826371108951),(1135,139104999932085),(1136,140204713017532),(1137,11953940563712092479558),(1138,1121522766153736407),(1139,328791912607907869),(1140,6375858196),(1141,3557064724),(1142,136905774579798),(1143,1139543212245614780),(1144,139104060145843),(1145,262470492037476332793191841836),(1146,136904298913976),(1147,103366442524819),(1148,896315842521899142),(1149,1040437),(1151,16980025501),(1152,1026874047126208553),(1153,32038969451243321189277717),(1154,1148550411634630846),(1155,140204444549304),(1158,1085471976418877609),(1159,69825498669118),(1160,9335065933273479381197),(1161,140204444418232),(1162,140204712927420),(1163,9408979014206107541666),(1165,4026966036),(1166,572024230469492833),(1168,103366241058963),(1169,9076816018191838306482),(1170,123709756571796),(1171,9335133490567028867232),(1172,140194645467209),(1173,508960090515644448),(1174,2271904730338006202848682145497134),(1175,77078356178959722744570018),(1176,4161183782),(1177,1148557009711120606),(1178,139103322169540),(1180,77078097838970448727629990),(1181,9408668239439982755985),(1183,563012082606932016),(1184,62128917127235),(1185,4026966052),(1186,563012082606768164),(1188,127008962273404),(1189,8523620432),(1190,130306959990909),(1191,104465417109565),(1192,508960090381426720),(1194,1085498367650955437),(1196,76171219038349435975631020),(1197,16712007895),(1198,16711622708),(1199,508960089106333704),(1200,508960089106333737),(1201,43985364631593),(1202,139102583545977),(1203,69825498636358),(1204,434214),(1205,9372026914934182568006),(1206,131956026753228),(1207,40136872591401),(1208,8412724221587978780758),(1209,594281345004146879235148103814),(1210,1966243),(1212,1148557009375387855),(1213,6912614447),(1214,9408979023553030185167),(1215,103915996954786),(1216,563012082607030332),(1217,77078282306397989200248994),(1218,828761849185280148),(1219,136904768676024),(1220,79172421296209),(1223,3911164647325124886569),(1224,794632),(1225,1220640),(1226,1148557009711120574),(1227,9335065931072039837782),(1228,68917036422390967108599844),(1229,454903698095988777),(1230,1842008535035191302),(1231,140201759989950),(1232,5839044646),(1233,1044961022799282309),(1234,4899282976),(1236,887271255509114950),(1237,62870636653085369849487502),(1238,563000534983155732),(1239,8707908163813708087502),(1240,68723033915421),(1241,8389042205),(1242,572025878662783005),(1243,123709488013469),(1244,40134926139412),(1246,69827176570927),(1247,594278926303732231058777817224),(1248,64683287296545740565430345),(1249,563017031214735452),(1250,123155772080136),(1251,563017031214342189),(1253,68726725271643),(1255,136905708339425),(1256,40135395975206),(1257,1085471976418680977),(1258,10469318676),(1259,118761685811348),(1260,2048766033420227578026672261546020),(1261,7010555477212431384733),(1262,1085498367650930864),(1263,8302025742748419883142),(1264,136905708282040),(1265,69825901289545),(1266,60480052420678),(1267,60480052453446),(1268,7010591509857741045905),(1269,1013431426019033128),(1270,1139547609419391144),(1271,9408686255487759679633),(1272,563012082606710829),(1273,508946894765039624),(1276,66497856833787026402869393),(1277,631419243840446821342454792354),(1278,8523409190731657134287),(1279,123709488136340),(1280,1108004270018969750),(1281,335889),(1285,1035913683048079393),(1287,8301863592269435912349),(1288,55617266090229096805867612),(1290,2150190453584585937947240675246101),(1293,8523849815),(1294,9408924946269285400736),(1295,8892344071105932869648),(1296,69827377872990),(1297,8892344072205848141984),(1298,8302021240249377882269),(1299,563017031214735420),(1300,9076870067985173766183),(1302,1144052858179518559),(1303,118760409899029),(1304,62127306473489),(1305,1139531664353304724),(1306,126455515504777),(1308,139104060448956),(1309,136904298913973),(1310,1139548160853319868),(1311,69827377684542),(1312,1080981565830127687),(1313,9076843046387410083975),(1314,572025879736934494),(1316,9408911461310067622054),(1317,1022420481855627428),(1318,108307264643080),(1319,9408879917970197176486),(1320,1044961019980849285),(1321,572025878461538351),(1322,9408965512751396298927),(1323,127558852305022),(1324,8892393607401622069408),(1325,69827377856604),(1326,8892371100950437871782),(1327,76473265944738765915865238),(1328,101165807607828),(1330,56630687973449),(1331,9408884439714182652111),(1332,508966136420106257),(1333,66497856797758229383905413),(1334,1117016417478754424),(1336,463926292795432998),(1337,9408947495607328972962),(1338,262149),(1339,139100905914530),(1341,69827377872958),(1342,9408947495606255190178),(1343,140204243140731),(1344,1085468677414166688),(1345,1148554810352247000),(1346,9408924974859943280809),(1347,1787980734951661572),(1348,2150175607069564678944537427623940),(1349,139103590449315),(1351,8892344075504718643407),(1352,9408924968811891458255),(1353,77078356133923176916386002),(1355,127555698237603),(1356,4612194980714644938793),(1357,1466430),(1359,8855400979033330728992),(1360,1148550411634647175),(1361,68725651234845),(1362,563009333827960868),(1363,508960089106317320),(1364,508960090381459488),(1367,76473671863186975331123381),(1368,16711868600),(1369,2150190453584585897409895756611588),(1370,1148557009710989502),(1371,69219305189674169667272909),(1372,7674638256168252833824),(1373,846777896827879487),(1374,572025878931587117),(1376,117653515870217),(1377,69219305189674169667272776),(1378,1564722),(1379,16912310332),(1380,562979093835259945),(1381,60480052568105),(1382,53332488708128),(1383,9408965512745557090374),(1384,1139529467074879645),(1385,1040478),(1386,9408979020801566482594),(1387,140204712763580),(1388,76473819441644812828483746),(1389,990910128676315293),(1390,1116994974048518160),(1392,846776246754328597),(1393,9408979024650863870072),(1394,139103322169477),(1395,572010485097168925),(1396,507923),(1397,99517749108905),(1398,1823994134915096582),(1399,1080994217999442092),(1401,1010196854899879905402200621122),(1404,9335137996364336988305),(1406,108313439338637),(1407,97926976340410233052758020),(1409,26391030702085),(1410,609133602681357510002217107588),(1412,1148555359906750654),(1413,9408965508355497582782),(1414,9408924967162288111778),(1416,11208417426),(1417,130299712094288),(1418,53199119357155448965939336),(1419,4361203391989789400602839052197981),(1420,7584178256),(1421,572025879736918076),(1422,37782916774036839080493084),(1423,1121520016367845533),(1424,1139534413132218525),(1425,120960776290325),(1426,53332153065545),(1427,3557064723),(1428,68916889231285583149793437),(1429,8389484636),(1430,2751725575),(1431,572024229395554336),(1432,14965989446),(1433,68916741657328593749074052),(1434,33853833920188962826453008),(1435,486444287844851717),(1437,2271899778577775274351287710793772),(1438,136351858360373),(1439,981902380337037398),(1440,37783470270965980770877486),(1442,756672915240050728),(1443,68726255132717),(1444,123709890871368),(1445,103915996545052),(1446,117653515870240),(1447,9408924972660920287408),(1448,68726255394893),(1449,59380540940356),(1450,140204713017525),(1451,55531578957860),(1452,20605184100368234123130393486312914948),(1453,436900846203625504),(1454,4169450593401734242312),(1456,163423802734133856290178482180),(1457,8523702366),(1458,990861195576434740),(1459,1148550411634589886),(1460,548905),(1461,53331213451281),(1463,901258132033129809413424119852),(1464,55528558764037),(1467,90712930852872),(1468,436900846203641888),(1469,43985364615209),(1470,108307264643113),(1471,1108007568553853078),(1472,68725852823612),(1473,8301890618265246646429),(1474,122604070346862),(1476,1139547059999326328),(1477,14647043593584213377028),(1478,1026939476390346884),(1480,72845898136035275568423069),(1481,6912720937),(1483,9076798002144061571218),(1484,563003286043754525),(1488,122408425186410819356295234),(1489,136903963369620),(1490,11275493513),(1491,132503634845858),(1492,53332622778385),(1493,1148550411634647238),(1495,1130504673687797908),(1497,99515802632220),(1499,101167217795100),(1500,8412679160297299820596),(1502,8523669545),(1503,1013430876867543236),(1505,77078356133924276226678990),(1506,66498484090639526938181777),(1507,9408965512754818957487),(1508,140204713058509),(1509,1121528813467656361),(1511,584376917884796147473245946020),(1512,68010194893611054184792209),(1513,4899209223),(1514,563005485335814217),(1515,130307430326404),(1516,1135039063399170237),(1517,463924642991120452),(1518,77077323035183658147897504),(1519,2150190453584585924434242635448324),(1520,140204712845475),(1522,851249056298344516),(1523,1013431976446238880),(1524,53331683303456),(1526,14610330271413866733609),(1527,1013428677508628637),(1529,131407076188294),(1530,131407277514886),(1531,557138307421240675575851663511),(1532,119859250946199),(1533,9261373541367915528254),(1535,56628070391816),(1536,140194645467206),(1537,1139548160853319900),(1538,7637744768020833730696),(1539,563012082606833724),(1540,1148550411634221218),(1541,8892362067359816794274),(1542,139654889177141),(1543,8892375604549595537584),(1545,77078356160951919157117090),(1546,980480550969046753614878007362),(1547,62128917282833),(1548,74357424381469331744276614),(1549,508963389319012425),(1552,572013784035156009),(1553,68915560935102388437680260),(1554,76167012667224843346518103),(1556,76170812710020874381303895),(1557,572025879736918108),(1560,53332153073696),(1561,1085497268072390820),(1562,1121531563320582328),(1563,1148536116573659259),(1564,1139543212379906212),(1565,77078356160951918754439330),(1566,1823994135116488710),(1567,17114833053),(1570,51132458672198),(1571,2150168177918503742550628840783876),(1572,6936813542411424997521),(1573,563012082741321796),(1574,463918595744276488),(1575,1139528916379541661),(1577,140204444491960),(1578,563003285842878496),(1579,8255103046),(1580,712771),(1581,9224480049372071608498),(1582,118761350340756),(1583,68725986951197),(1584,7268863942938726662278),(1585,3557031965),(1586,6509994013),(1587,139100570427549),(1588,8117513249521168261254),(1589,1040434),(1591,1148550411030347951),(1593,563012082338439197),(1598,8892344075504718184593),(1600,68726725247027),(1601,1148555360108077278),(1602,97311678341156),(1603,1148550411231813822),(1607,463926291520200745),(1608,129757943210147),(1611,16980590749),(1612,1148557009375502524),(1615,1013431976714698909),(1619,122608030015634),(1621,72846340682231216505757705),(1623,9335137996365948010660),(1627,1139543212782297220),(1628,2150170653798176453410861072367660),(1629,38388006967747942472499229),(1633,55528894308372),(1634,4612235519709502054470),(1635,6308945982),(1637,434205),(1638,563017029805056045),(1639,563000534513369133),(1640,131957436235919),(1641,1148555360108077246),(1642,628949706932697367950674624541),(1643,6510157865),(1644,14965989458),(1645,123155772080181),(1646,1148550411634647206),(1648,4612194978516493926429),(1649,123160269340877),(1651,140203706007647),(1652,140195182403647),(1653,1121531563320213673),(1654,309519165886922851918186881090),(1656,572025879535558743),(1657,1368117),(1658,631425591254555267487008948396),(1659,15944260919304),(1661,131399223705680),(1662,6510313559),(1665,138003474841748),(1666,126457864577158),(1667,6308945939),(1668,1013430876934627488),(1669,4685981958111545188425),(1670,6510329936),(1671,626473226597592421680805249184),(1672,9335137996365679403184),(1673,1085491220154351761),(1674,139103322169492),(1675,1013428677843853460),(1676,1148555360644874430),(1677,1085497268072390852),(1678,1139534412930949280),(1680,6912647209),(1681,262470492037476336092465086468),(1682,237576),(1683,69826572460105),(1686,139101979844796),(1687,463926292795433001),(1688,56631157776425),(1689,5839044627),(1690,56630687899667),(1693,495452590436966473),(1694,51682885623881),(1695,125358352932996),(1696,1148538315932745878),(1697,311315),(1698,13503584176538181550119),(1699,56631359103049),(1701,139652338819167),(1702,75263602232839889606713492),(1703,1040471),(1704,563012082606833700),(1705,76170222544800060187263008),(1706,1368191),(1710,9408852905719624155286),(1712,62127776063527),(1713,1085491220020134033),(1714,999917878961578119),(1715,2292162378722577750530310229311524),(1716,8523726935),(1717,745559),(1718,8523726910),(1719,2576128491667288936085707345477676),(1720,53332622811168),(1722,252559716987521837668862312452),(1723,72846304058976641062584484),(1725,463924642588180487),(1726,72240992499850645983035528),(1727,544759510679549845812714553484),(1728,1148557009912447198),(1729,508967237542551600),(1730,136905774579814),(1731,1008926177124515936),(1732,262470492037476332790507159556),(1733,436896997912944708),(1735,7382818854),(1738,8744747577974843482260),(1739,262472305979671133941301526556),(1740,279238571469094916),(1741,572024230469533775),(1743,119687567288493311217205314),(1744,454917443333464069),(1745,459414994304696340),(1747,9076870067985174806567),(1748,69827377856572),(1749,1564725),(1753,70427898931851280143261844),(1754,4899282964),(1757,1121522765952377038),(1758,309519165997544756919495245870),(1760,16912310364),(1763,483381),(1765,76471347307691621823561876),(1767,1112492474403037348),(1768,40135395975204),(1769,126457663250599),(1770,139104932864184),(1771,572019281995948102),(1773,4612194981816908029993),(1774,572019281995948105),(1775,4169428084752130842665),(1779,262470492037476332793527386156),(1781,1035947774888738918),(1784,1148517422124515488),(1788,9408978989464008540320),(1790,981897982156013608),(1792,139653412601943),(1795,74357129229057803179671686),(1796,237588),(1797,12818563159),(1798,9408924974858399776943),(1799,609136323133350497794323972231),(1800,9335178522162302927010),(1801,4612109407376003186714),(1805,563003284903239712),(1807,4888516330822665503396764843049092),(1808,572024230469156911),(1809,418877101442629640),(1814,2068969203677620443952951140073476),(1818,74357830281905344559308966),(1819,9150598490336890331256),(1820,1144040757645729833),(1821,9150337241971252297848),(1822,9335137994716478775460),(1823,7010609525906457469073),(1824,1121528812863422633),(1830,1139547610493452469),(1831,68725987008541),(1835,2292164849161604518157858751168516),(1836,62129655373872),(1838,9408956494009484279928),(1839,1148554810351878313),(1843,4899110919),(1845,144296506903556983148246651605430898327556),(1848,9187586560124268249257),(1850,136349106503713),(1851,136905708314793),(1864,1148557009710866622),(1865,2292174748450383325177172637827076),(1867,626472924403049034315885912248),(1873,22541934690321),(1877,131398552444998),(1879,1139543211641258146),(1886,3431418694817707868166),(1888,311994441502579288907440308268),(1891,3579091728801565245449),(1897,56630687875113),(1899,62128917241929),(1900,16980476061),(1902,794644),(1909,62127776047141),(1913,62128917299273),(1914,32989308690452),(1915,70126220505419381507416103),(1918,6509797396),(1919,43985364615185),(1920,76472675504783528628985909),(1921,139654620708917),(1924,125908712800453),(1930,75566055071188231870718099),(1932,9335079445721628950732),(1934,4899282973),(1937,262474118261451777580300820486),(1938,144296839433610434885718817571138760228868),(1943,136349106503689),(1950,85768417116213),(1953,619044376919515665840421159092),(1956,130299040931876),(1959,6509797384),(1964,436891499951816733),(1969,12684009492),(1970,140202833731759),(1972,4899184657),(1977,56630687899686),(1978,56630687899689),(1980,3557007368),(1983,9408839381169665138758),(1991,810733704968315012),(1992,1116958685198475305),(1995,628946386445504106124769886382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea453a82150fa9 0x14046fe813d1ad6 0x1f7c3e884d709f6 0x85605987d90fd2) (w 0x1f74123894f06cd 0xec551850f084e 0x128c4f585e70faa 0x1f4410a85330d9e)) (q (w 0x2d1407e878b0fd2 0x2cc3ec812b0fae 0x27aa095c0930fca 0x331c3eb42158a02) (w 0x1f643f484d709fe 0xc6c0c943678166 0x3c444186a906fe 0x1f543f3813d117e))) (q (q (w 0x11f425184c30fae 0x1f441b385350a66 0x1e2c05987d90fbe 0x227c0ff830101fa) (w 0x4ae3f4812b0f52 0x182c0c9c9290fb9 0xacc3f487a912fe 0x189c123832f0662)) (q (w 0xfdc3f486cf0bce 0x11f43eb812b0a4e 0x2cc3ec87d50126 0x2ba45e98e568567) (w 0x4f453a82a9052a 0x1f5c3ea82b30602 0x2cc3ec87d108fa 0x4ac1fb80fd0f16)))) (q (q (q (w 0xfc57687088567 0x3c415482771ac2 0x7fc09e82a501da 0x1f7c3e88301113e) (w 0x52c212431b8f52 0x1f6418d899f13d6 0x3f43c586170166 0x1fa4159812b07ee)) (q (w 0x1e2c7b487d48257 0x4ac0aa876901fa 0x1e2a07ec0b30fb2 0x87408381251a4a) (w 0x41e3d4889f0622 0x321c58489eb1a05 0x1ec0168031020e 0x2ac02d8ba5008a))) (q (q (w 0x16942c3821f015e 0x1411b85fd0f5a 0x11dc13681550846 0x1fa407e87e30faa) (w 0x1f6423e87d70f52 0x64c04987e50166 0x2cc3ec847d0fae 0x14d2016c7d50fd2)) (q (w 0x108c0aa8d63042a 0x1f8c3f480b30fb2 0x1f54016847701fa 0xb445987dc805b) (w 0x12c68240318fc6 0xe9404189ab014a 0x3f606187ca8167 0x72083c4e30345))))) (q (q (q (q (w 0x10744884125936e 0x52e26f8b788257 0x64e1cf8503033d 0x146a0cfc27d0039) (w 0x1ee431341a3894a 0x1444242158be2 0x18d42008388843b 0x9f617b801c843f)) (q (w 0xa020bfc17f0039 0xa6400e42818506 0xa7614e801c8533 0x7214dc29b0039) (w 0xbac00e42b385be 0xa7e14f801c85bf 0x382150c2a10039 0x36400e40e18506))) (q (q (w 0x35e06b801c81b3 0x72149c2930039 0xaac00e40df81be 0x60e0c1801c8557) (w 0x7213dc27b0039 0x61400e42e585ca 0x6260c4801c830b 0x6320c5c18b0039)) (q (w 0xa0c0c8418d8506 0xa5e14b801c8323 0x72175c2fb0039 0x261400e42f79502) (w 0xc6e4f4801c85f7 0x721b3ca4b0039 0x2abc00e442595a2 0x10e6570801c884f)))) (q (q (q (w 0x72225cadb0039 0x160c00e44579652 0x132646d801c8943 0x7226dcb4b0039) (w 0x30ec00e45099766 0x149e50e801c8a47 0x7229acad50039 0x3fc00e45798dd6)) (q (w 0x160e630801c81ff 0x722c4c8df0039 0x19cc00e458d98d2 0x16d647f801c8b23) (w 0x722fdc8f90039 0x284400e46639b9e 0x1b1e1418e1e8ce7 0x72368cdf10039))) (q (q (w 0x28cc00e46eb9a3a 0xf761ee801c8df3 0x7237fce4d0039 0x27b400e470998ce) (w 0x79614181e48e47 0x7239ac2831e85 0x372c00e47a9979e 0x1f6e486801c8f5b)) (q (w 0x20423f6caeb0039 0xa0c1d047f18506 0x7ee14181fa8743 0x72408ca510039) (w 0x384400e4813962e 0x21a65db801c904f 0x3e3a453c283132d 0xdcc00e48c18506)))))) (q (q (q (q (q (w 0x230e6d9801c86e7 0x72462ca3b0039 0xad400e48cf9846 0x234647b801c856b) (w 0x7246dc2831665 0xa0c23c48df92e6 0x23de5d7801c88f3 0xb2247ccc4f0039)) (q (w 0x23c00e42838506 0xb26227801c811f 0x72227c9210039 0x2d5400e43ed87da) (w 0x1e3e3c7801c91fb 0x7247fcc0b0039 0x24ec00e42ef85de 0x764b8801c9213))) (q (q (w 0x242e1e983d5070d 0x243630b866d00dd 0x24460e18a29070d 0x20b248cc16b0519) (w 0x54c3b987951ed2 0x71c421491f82aa 0x13dc2778277076a 0x227415286a911fe)) (q (w 0x214434188fb1b52 0x1a3411183130476 0xc0416684cb109e 0x211c48f83310666) (w 0x212c13488090f6a 0x23fe44d8850838f 0x247e0e38dab0555 0x1f5c0e388c70555)))) (q (q (q (w 0xc0c79288449243 0x1074086828f1086 0x20244238c6f0eba 0x436111827104d2) (w 0x21142c78c330a99 0x36a418285b717be 0x248408688510b5a 0x1c2c063868d0446)) (q (w 0x246c4278169004a 0xcbc16684cb1286 0x20243da8847123e 0xaac138884b04d2) (w 0x3b2012c7d7038e 0x43609d81530e16 0x1f5c0e382ab004a 0xc0c4818a60804b))) (q (q (w 0x7c44278ac9054a 0x19b41388b3d021a 0x6d44258809108e 0x135c47f410d804a) (w 0x20c080830102ce 0x71e425842313a6 0x71c0f8c6130ee5 0x1314107812f105a)) (q (w 0x4344258145109e 0xd1c49241c78cda 0x105c20e8389167e 0x7fc34c44cb87ee) (w 0x219c078454d908e 0x1c42a6816710a2 0x212c0a2884f105a 0x32c012866d021a))))) (q (q (q (q (w 0xc0406181c70f2a 0xa7c0358b768a9b 0x2e9c136827b0ee6 0x1ed42a6832f048e) (w 0x30c012810d1096 0x12fc267896c8a9b 0x6744b4895c8b5b 0x211415887d711ff)) (q (w 0x23ec476491f8002 0x469088449243 0x24de47d8850924b 0xa0c64b864b1ced) (w 0x1cba141c84f0e16 0x197a397c4ef09ee 0xa7a49dc69704f6 0xca2172c27b05ca))) (q (q (w 0x2dfa194c47d086e 0x154582493d8cd2 0x10dc57280e7016e 0x11f419d84ff0cd2) (w 0x13ec25d809c816f 0x1db477b84668977 0x6742a88d8e928f 0x94c35f89468aa3)) (q (w 0x1a5428186c884a7 0x32dc49a49478cd2 0xa724a7ca3915ca 0x13fc5ee49538ca2) (w 0x1e0456e8b1492af 0x7bc401497183de 0x19b4037884a9007 0xed61da85c892e7)))) (q (q (q (w 0xa724bbc25b0655 0x26d43ca497f84de 0x26541088632930b 0x8bc11889308423) (w 0x1a1c2dc817a9263 0x262e3548ccf0d5a 0xed24c6c27b13f5 0x78c1cd87e102e2)) (q (w 0x53c0a68772876b 0xcba4cac2bb0e16 0x9c456289950d1a 0x2b1413787ec8d1b) (w 0xaac307832b02ce 0x20b401288410d1a 0x212c13481b50f6a 0x354a346c84b0c0a))) (q (q (w 0x1b3c3ed84d7041e 0x1b4409d83dd02ce 0x264c15043dd8f6a 0xf740bf82df0fb7) (w 0xaac0da80251082 0x212c3da86d10276 0x1b461fb8d0c87bb 0x1fb636784d70c72)) (q (w 0x3c2368c4d70da1 0x18dc2db8b530702 0x135c28e884b0da2 0x165442149958d9e) (w 0x163c4228143132a 0x9c4562882d0fda 0x1a34012884107ba 0xf7642581b504d2))))))) (q (q (q (q (q (q (w 0x2ee2346cb4d0fad 0x59c56285d304e2 0x52417687948fdb 0x19b43f6868d0276) (w 0x16c692468d8c6e 0xbb405787950fdb 0xf24501877302aa 0x1f5c33686cf0eba)) (q (w 0x1a3634688410c6e 0x1a6442184ad0a95 0x2b140ff85d30c8a 0x211c346830102ce) (w 0x12b631b85b70fae 0x1b44420841d0eb9 0x172c00e468d8d9e 0x280c3b98423118e))) (q (q (w 0x1f5c34683010626 0x30242ee88448b97 0x12b22eec7d70f6a 0x2112256c5dd0b96) (w 0x12b42f385fd0216 0xf7642583dd0fae 0x72256c91f1cbd 0x12b43eb89e1124a)) (q (w 0x213448f857f0cc2 0x21021eec84b07ba 0x213408684ad858e 0x722bfc7d7124a) (w 0x212c48f8c3513c2 0x172e186898e803b 0x78c0b689d90389 0x1b5c0cb80710b96)))) (q (q (q (w 0x20b418682a50c8a 0x210c56984ef09ee 0x78e3eb8809108e 0x296411f85d11161) (w 0xc6c199860f041e 0x1dcc136842302aa 0x1f5c3da81e31406 0x12b442841e3895a)) (q (w 0x71e06e81c6847f 0x108c2d2894d0a65 0x71c3ca81470ee6 0x179c079889b09ae) (w 0x5142a6884f14f6 0x8fc560884d1096 0x1f5c180831d062a 0x1dca11fc8510afe))) (q (q (w 0x1534197826d1d46 0x179c5c2431b9096 0x1c426586370a66 0x36a425185b7105a) (w 0xb3419082930d52 0x213c3ca86830636 0x21344258145038e 0x5545018772828b)) (q (w 0x78c11f84ad028a 0x1f5c425857f003a 0xee426a401d90a2 0x19140f3815a828b) (w 0xa34144816b02de 0x5ae0d78e3482b7 0x23741ea85691259 0x12943b6896716c6))))) (q (q (q (q (w 0x19f452d830b0956 0x21420d7c4e10006 0x138c42641c787ba 0x79e44f86ca83c7) (w 0x217211fc13d0f45 0x2cb44ce431b89c6 0x279423043b981da 0xf5626f85eb06ca)) (q (w 0x14ba230c4e31ae1 0x2c8c07686f10276 0x1fa2256c47d086e 0x132e26b84ff15a6) (w 0x1f547b480c10ed1 0x22423b44df88fa 0x1f5420b84df0f16 0x27ac256408988fa))) (q (q (w 0x14c2044c4cb0112 0x2b4c26b80ed0276 0x27ac01680c308fa 0x11f421b89eb08aa) (w 0x29140e5872e88ef 0xb401886830bd2 0x1f8c28687d10fbe 0x22407387e70fba)) (q (w 0x10dc23e847713fa 0xc44748a448397 0x30c3ee87e3005a 0x10dc23e89fd0112) (w 0x2f42018c1cb08ee 0xd1c51887690576 0xc43f389350986 0x1f8c23b81cb0186)))) (q (q (q (w 0xc623e87d50112 0xc43eb8a1b1689 0x19244964031805a 0xc3c183846706b6) (w 0x35ac4f18d6909ea 0x1043714089947e 0x72e0c4829e8083 0xc3e06780c71715)) (q (w 0x1b7c5d08a53121d 0x13943a687511676 0x2f1223bc6a30b92 0xb1c01644ad899e) (w 0x1f92016c0310fb2 0x1882016c02d0126 0x8942d8403187f6 0x447240938f72))) (q (q (w 0x81e1058206844b 0x3b4144813d03d1 0x186a0f4c27111d6 0x30fc26484cb859a) (w 0x342226fc4c3122a 0x139606184c30576 0x33438580050f45 0xc8c6ea82bb09eb)) (q (w 0x115432a84370d6a 0x130c684815309ca 0x54c27a80ec89cb 0x139423e84830276) (w 0x14044cf85328a5f 0x23ec46388950602 0x14bc27284830986 0x1442381e88a03)))))) (q (q (q (q (q (w 0x139423e869d0a02 0x1406207884c83d3 0x153641d88ab1099 0xd5c2e789751e01) (w 0x365409788a3006a 0x13d43628ed905ea 0x120c29781e90186 0x130c1ca84e508fa)) (q (w 0x206c0008dea806b 0x1a4478483a083d3 0x23bc60186530caa 0xe86261802b0b9e) (w 0x21341ee89210039 0xe8630b80350742 0x247c272c92119d5 0x3822297c3a1109a))) (q (q (w 0x2c8427ac7a309ea 0x3974637457f8f8a 0x103c3e2889f1792 0xe8400887c51d5e) (w 0x4629784c30972 0x344431b8bf514bd 0x11e446087210baa 0x39c17a825b1036)) (q (w 0x11f44a78eaf0172 0x1f143798ae5086e 0xada1d0c011006a 0x441d088f51796) (w 0x5c00980e28023 0x15d43008a5f14ee 0xc9468886370b3e 0x175435c841d0a6e)))) (q (q (q (w 0x6407042b7898e 0x3e407388d705ea 0x2b9421b847d129e 0x18dc11e86c68743) (w 0x34fc5eb81fd00f2 0x11e44538f19056e 0xb8c17a8323064a 0x39c05c81fb1ac6)) (q (w 0x10dc23e894f0742 0x12e4086893515ca 0x4433684c3000a 0x34b2008c0350c2e) (w 0x2e4061896d1ec6 0x24d421b847d01ce 0x24da086c011006a 0x436002810d09be))) (q (q (w 0x34b404b84830a01 0x25e261810d122a 0x120c19181fb124d 0xbd427a42b79baa) (w 0x441cc8097056e 0x33ea04bc10d006a 0x397429986cf07ee 0x223419183151e06)) (q (w 0x1ac42db810d0afe 0x25c4b686910d6a 0xade00884c3006a 0x30c15889d50059) (w 0x325c15b88b91baa 0xd404b896d0d22 0x375478140978022 0x2e40fd87f11526))))) (q (q (q (q (w 0x43404b843708fa 0x7201ac011006a 0x278c43b40978056 0xbc01280051076) (w 0x1dbc1558ad90532 0x3c642418097036a 0x253c25c85d511de 0x90448a8a390c2e)) (q (w 0x162432b86550c96 0x1be204bc0350986 0x1bac155813b1326 0x1e52086c0350986) (w 0xd42da882d1e3a 0xac1c5840e83f7 0x43401681fb000a 0x43601a8241122a))) (q (q (w 0x34b41b986ed067d 0x43449a8ae508fa 0x192c32a809712ea 0xd412084c30b12) (w 0x5940b0829e812f 0x7ee2f383f4821b 0x1ad215bc5db12d9 0x208a191c6b315de)) (q (w 0xc96016807700ea 0xe8639984151195 0xf4c2f984f107b1 0x56c5598d7a87a7) (w 0x1914139827502de 0x1020adc289051a 0x1061c48383003e 0x192c2c8844d0d69)))) (q (q (q (w 0x192c675801c82df 0x185c48f83dd0d6a 0x9d64dc802c84e7 0x1c2c3ca814909ca) (w 0x247c139824105ea 0x25c42086170122 0x2484120857884e7 0x33ac7208651089a)) (q (w 0x9d2144c273123e 0x24412082758e16 0x1e540a482890c2e 0x2421c1c0971082) (w 0x72048c61704ea 0xe0c048872302de 0x185c1ee87950292 0x134414480971082))) (q (q (w 0x1a0448e401d84e6 0x24646a86b510a2 0xbd4590884109a2 0x212c00088450f6a) (w 0x21120b7c91f003a 0x7442580010122 0x904492802c8123 0x2a7a048c8410122)) (q (w 0x1e544208149003a 0x25c04884a302de 0x1ed415d8df88123 0x74048891f0506) (w 0x2c4c464416f8d3a 0x3a4436587370bce 0x7442584090d1e 0x20b433080971082)))))))) (q (q (q (q (q (q (q (w 0x209c22687ac84e7 0x2433d82730626 0x1ed4347866102de 0xab442840918122) (w 0x211400e884b0122 0x7604b88410002 0x3bf2048c0430709 0x210461f87950e16)) (q (w 0x6946c4416f812e 0x9d629182ee84e7 0xa820efc1df0059 0x90414d4283841e) (w 0x13241e288e08513 0x196c14d43838482 0x6160c2802c878b 0x22743d343d990a6))) (q (q (w 0x103e456874a87eb 0x28a25cc19f0539 0x260443540a39312 0x137e32b829a898f) (w 0x227c0fe8a550655 0x128c1d5845889cb 0x13d6738802c8757 0x214a280c4f308c5)) (q (w 0x93c4868a690b72 0x7a655b81e88a47 0x18e20edc1db0059 0x17f41f98c0907c2) (w 0x320a1f0c5871756 0x14be2828a670ca6 0xa3c2c783bb1b0e 0x251c3db8c09150a)))) (q (q (q (w 0x1af42c245758bfa 0x22dc189865308f6 0x14141b78b671906 0x1dd22bfc6670bfa) (w 0x176431b84210c26 0x4f417687968b0b 0xb403880f10276 0x15d44178c090002)) (q (w 0x16140b342ed8f6e 0x15fc6c3882f05da 0x30242fe8575128e 0x2fec64142ed8f6e) (w 0x331c44184d706b2 0x15d618086670bfa 0x29222bfc2ed1082 0x2d9c26b83e90aaa))) (q (q (w 0xbb442085fd0afe 0x1b2c34a8b670a0e 0xbb42fe86670afe 0xd640ca89a085db) (w 0x8821f4c57b0afa 0x227c197422184ca 0x57e2eb815e84cb 0x125a283c0011089)) (q (w 0x7bc13e808303c2 0x15560028794892f 0x15f62e2863516a5 0x25b22bfc0dd025d) (w 0xe9a2c2c5030a0a 0x24021d3c4f909fa 0x38c2394591991e 0x11ce23e8351074e))))) (q (q (q (q (w 0x296c34483ad1b2d 0x5742db825310ce 0x1ef42a18c330b0e 0x6c057838e82bb) (w 0x233c14f820f0642 0x1cfc1ab873d0786 0x30c1fb83cf02ba 0x4ec6da8b7b070a)) (q (w 0x1ec7ba807101e2 0xcd438e874f0f22 0x5943c38347005a 0x17320aec50d067e) (w 0x16946898d6307de 0x5760ae875884a7 0x14b43b383f71dfd 0x16dc35284a31ac6))) (q (q (w 0xd1c1d3847d1922 0x1d3c3418791067e 0xdea190c74b06a2 0x19a427f843708fa) (w 0x32bc190874886f7 0xc863c383450e9e 0x58c3a78cdd06f5 0x11ca190c321067e)) (q (w 0xb41a3896f06b2 0x1d3c19f83210b2a 0x22f43b343218f22 0x1d3c46b82530276) (w 0x2f5c3c8833f08fa 0x222129c32106ae 0xea419a871d0a1a 0x1d643c880970e92)))) (q (q (q (w 0xd7c755408984a6 0xa3c134875f0c6e 0x94c3ac874f02ba 0x25c3a480890f9a) (w 0xcfc1db83c10f22 0x26c425d801a8113 0x9c430180791e12 0x165415a863903b2)) (q (w 0x9a4044878706ae 0x94c19f816302ba 0xa3e3a780970e92 0x1e4134859503b1) (w 0xa3c211835702ba 0x94c19f81630f0e 0x25c3a4874f0112 0x25c50d87488113))) (q (q (w 0x2243a582530eb2 0x576134874e8113 0xd5c69f83951f2d 0x16dc0f9874f02ba) (w 0xd1c19f875f16a6 0x1d7c2c8802d0e7e 0x1d645f0873f068e 0xcfc3e480890ec2)) (q (w 0x163c407802c82bb 0x34b457c82cd0482 0x2dac3b3834704da 0x1d3c0ae879106ae) (w 0x2243b0873f068e 0xe120aec33f0f92 0x1d9c4b7802d1956 0x1d3c2c08b6b06b2)))))) (q (q (q (q (q (w 0x58c3c38347068a 0x94e0448761067e 0xe6c4cd820b1669 0x5c44078dd10a9e) (w 0x163c016890116d6 0x1d3c335879104a6 0x1d641a3871d022a 0x2243b0815d0e7e)) (q (w 0x1b942ab88f6851f 0xb0615582c110d2 0x6c0a780990155 0x7cc3c382c10fa6) (w 0x2243b08437067e 0x1d3c13583950786 0x68e5c081a28133 0x34fc04c8669081d))) (q (q (w 0x1e445b5876706ae 0xb40448761068e 0x574147875f0b22 0x1cfc0448761068e) (w 0x29d462340998eb2 0x5760a184e31ad6 0xea46c583350e3a 0x2243b083470f22)) (q (w 0x2a5a04cc09906ae 0x164c19f828f8562 0x1d62160c74f0132 0xb040168f7512b6) (w 0x43af874f0b26 0x1d62160c0990f22 0x94c2db866b035e 0x1d3c2c38c3314ae)))) (q (q (q (w 0xcfc3c88787022a 0x6be04487610132 0x33c1b687450dc5 0xe4c399829f018e) (w 0x36a425584a5059a 0x30c34186dd14b6 0xb340b389d284a7 0xc8619f81ed0e9e)) (q (w 0x1ccc020836d02b1 0x2f6c25584a50726 0xc84353863d0d5a 0x1d9c06380cd0036) (w 0x16dc12987cd16d6 0x1d843c881af0ebe 0xd1c3c381650112 0x56619f871d066a))) (q (q (w 0x94e257820f0035 0x56414f82cd0d5a 0x1d8406181650b6e 0x5663c3833f0112) (w 0x94e04482530ec1 0x23343548c370f99 0x1e1c14f82cd04a6 0x59621b833f02ca)) (q (w 0x12943428ccd16dd 0x33c37187530726 0xd8c1ff8165018e 0x25bc5bd875906ba) (w 0x32442ca802d0dd2 0x30c0d7875f02b2 0xcd438e81150e9e 0x2243b08791068e))))) (q (q (q (q (w 0x56619f80990a86 0xebc2ca8b7b0059 0x296c2db84771922 0xb5419082cf0e96) (w 0x1c7408a874f135a 0x2dac3b38543066a 0xd1c04c833f0f22 0x2243b087d30036)) (q (w 0x2dec28a89b884a7 0x3cc28a83888643 0x165413581d900b6 0x1d3c1298321005a) (w 0x2dac3b381630f0e 0xd1c04c833f0f22 0xb2079c0890ec2 0x165415a42538556))) (q (q (w 0x14240b242ab82c6 0x1ba44dc87590292 0x1d7c07982ab005a 0x1e1c1a3874f035e) (w 0x1d8404c833f0f22 0x1852079c1590112 0x3b6431b8afd1afa 0x2dec3b383f704da)) (q (w 0xb45f0807b16d6 0x252471e85cf12ca 0xd143a780f30f92 0x7cc0f68787068e) (w 0x1d8404c833f0f22 0x1ee16088230112 0x1d82044c599051d 0x1d2404cc097058e)))) (q (q (q (w 0x566473802c81e7 0x1ec545802b1202 0x25c3b08149005a 0x6c3e280890f62) (w 0x1f345f08c3f12ca 0xae3a4874f01e6 0x304c4ae82b102b1 0x227c08a811d0cc2)) (q (w 0xac3a7868f02be 0x1d2404b87610292 0x7f4631893a8113 0x143ac8669178e) (w 0x227c0a480891046 0x1a3c61f815f0036 0x1d3c0158343068a 0x2263a480970ec2))) (q (q (w 0x1d2404480990e95 0x26627088aa8113 0x3ce01682b119d5 0xaa0acc04d0881) (w 0x46dd402b802e 0x59633487ba82bf 0x10fa0d7c4231001 0x199c4be41ed872a)) (q (w 0x64e334819283e7 0x25da099c4210265 0xc4c5e3428f8626 0xad6347892e8557) (w 0x3b02160c3e31271 0x1ec40943218b52 0xe3e4ba88de867f 0x2cea1cdc5a91259))))))) (q (q (q (q (q (q (w 0xcdc69143a78b4e 0xf3e0a886a0866f 0x9d2049c2290125 0x50c23040d181a2) (w 0xf4e1b283d284eb 0x15c21f1c5430b21 0xb0c26f440f8a76 0xb2161c65705f6)) (q (w 0x97c01642fb8b32 0x986130802c84bf 0xb20bfc17f0059 0x99c016425584aa) (w 0x9a6134802c84cf 0xb221fc5970059 0x162c01644418b2a 0x11ce2c7802c88c3))) (q (q (w 0xb2158c2b10059 0x95c016426b84d6 0x7360e6802c84af 0xb203bc0770059) (w 0x60c016407580ea 0x74e0e9802c8307 0xb20e7c1cf0059 0x6ac01641a98352)) (q (w 0x6b60d6802c8357 0xb20c0c1810059 0x7440164187830e 0x26004802c83a3) (w 0xb20ebc1d70059 0x77401641d583aa 0xb60ec802c83bb 0x63a0d8c1b50361)))) (q (q (q (w 0x6d40c6418f836a 0x6460da8190831b 0x16820ecc1b50b45 0x6d42ce4477836a) (w 0x6d60da8b3c8a13 0x1a2037c61700dd 0x2fbc07040698b52 0x2b32070c9ff08fa)) (q (w 0x9dc59a4515894a 0x19bc1008613054e 0x1c42a7c1c312f6 0x161c3c8875f033a) (w 0x1d3c08a871d0882 0x15c60c2855c8aaf 0x1d7a2c5c0e31ab9 0x7040ca8a5d0cde))) (q (q (w 0x15740b4874f0682 0x1c42ab807b068a 0x1d2c2f3868a8b1f 0x1d7c5d5866b0af6) (w 0xd04044874f068a 0x3843b045918aae 0x1a0c1a186c109d2 0xd1403d85570ae2)) (q (w 0x1c42274c58f0112 0x36a452d8d8705aa 0xc1c4d785b701c2 0xe8c1cb8343066a) (w 0x1ec2ab8571073a 0x163c2c88089068a 0x155c2b888c709d2 0xc1e2c7834500f6))))) (q (q (q (q (w 0x146c251899308b1 0xe5e1a1807b0286 0x135c4d785d314f9 0xc1c3a58669072e) (w 0x155c1ce83a30e9e 0x162c3a54397868a 0x1d841a18341060e 0x1572183c791072e)) (q (w 0x11042ae43978272 0x6c611d81b0873b 0x1d2a11dc4410ae1 0xd042bd43a394b6) (w 0xd143a785fd14ae 0xbec4ad44e98e96 0x26943c845578e9e 0xdb40d184128af7))) (q (q (w 0x1c7419a80c7050a 0x3c407687910112 0x1914351854a8347 0x3f4142c28b051a) (w 0x68c03d851f0946 0x3f604487911c36 0xa14146c30f0e65 0x68c38e8335094a)) (q (w 0x3f41fc80891c36 0xcd414641a38f22 0x146c26e80ed0e3a 0x386c07e83f90346) (w 0xc1a07ec7910112 0x3f439f839d02c2 0xd1403d874f0af6 0x11cc27440fd8286)))) (q (q (q (w 0x10dc07041a38e9e 0x38607e876100f6 0x18e431b84410bc9 0x6bc05782430106) (w 0x1d9c09982690846 0x4ec0a0805b00e2 0x332c07680ef0036 0x1e44044869d0e9e)) (q (w 0xd6c5ea8c4681fb 0x135c23184670c86 0x35ac3098767013a 0x2243a7871d066a) (w 0x1e4439f80e10eb2 0x3f4066801b019e 0x18bc3ab875e835f 0x58c2ae855f1aee))) (q (q (w 0x1164217834302c2 0x1d3c0a989df035e 0x3843ac834500f6 0x33400d80c30f22) (w 0x13142f0401b81fa 0x33f43ac401b8036 0x3f600d876101c2 0x41c0ae814305e5)) (q (w 0xcd407e84ab02c7 0x3843ac80890e3a 0x68a00dc01b0ec2 0x8640eb40e18cce) (w 0x179c0ca863312b2 0x9a408e8cf114e2 0x8ec483873f0e96 0x1d3c08a82fb0012)))))) (q (q (q (q (q (w 0x22434e834500f6 0x3f6000875f0036 0x45407e8f750239 0x19fa07ec0010ebe) (w 0x1e447ba82fb0012 0x1d3c07e87610906 0x208c000875f0036 0x3f42ab875881fb)) (q (w 0x5842ae41a39046 0x1ec3a783070b26 0x3f43ac8823068a 0x24044628760835f) (w 0x3f43ac81af0346 0x86a07ec01b1046 0xccc05783c7041e 0x6c12981550a66))) (q (q (w 0x1d9c135842300b6 0x1d3c078807100da 0x13fc44e874a8347 0x1e4404481a309ae) (w 0x68c092869a8347 0x135c53f41a38036 0x19a40a1851b0d52 0x1d8419f827f0e96)) (q (w 0x6be044801b0346 0x30c23d810d0681 0x38c28d80ed09ae 0x1d2c3348143086e) (w 0x68c3b0833f04fe 0x6bc16680890036 0x353c070874a821b 0x21ca070c10d0eb2)))) (q (q (q (w 0x119c35f84310e76 0x34ec1af888308ca 0x45419a8bd50a76 0x224070875f0a76) (w 0x3863c8810d0eb2 0x2b2c6988ce90551 0x1ce435441a3833a 0x340c24284a3098a)) (q (w 0x2246418a7f055e 0x3f4336807b0e9e 0x6be0618667021a 0x1abc3b683411b4d) (w 0x36d407881af09ae 0x17f4333879100e2 0xd143a781a30ebe 0x68e086875901c2))) (q (q (w 0x19141cd8bd50f21 0xa9427884eb045e 0xcd46638d6d0552 0x1d2c2a88089022a) (w 0x38408687590346 0x10c45ea839a835f 0x118c3c8835b0c86 0x45419a86bf08ce)) (q (w 0xc2c08687590112 0x12c41038714822b 0x171431a8a5b1b52 0x374457f42078d06) (w 0x2d1c0b6871f16e2 0x81c6b787030b8e 0x4543448a2109e2 0x15440d7830b060a))))) (q (q (q (q (w 0xcd407081a30e96 0x1d64044801b0e3a 0xe8a070c73f021a 0xd0422c8bab0946) (w 0x16dc2ae81610686 0x1d7c0618d1b0b0e 0x8ec3c88f751b6a 0x6c086875901c2)) (q (w 0x2243a7807b068a 0x2c0c5b081c28037 0x2934681407b8006 0x23a044c0c301d2) (w 0x100c6ba40e184a6 0xa2a021c04306be 0x8606780ef0042 0x7f2086c2530655))) (q (q (w 0x158208ac26104ae 0x2efa0b0c5d106a2 0x110431d41a3886e 0x179c0f341af84d2) (w 0x1f146858d3b112a 0x194c326884d03cf 0x3cbc4f942078a72 0x6040f3421b8f02)) (q (w 0x158432686530a72 0x21dc1cc8395135e 0x13041a881a3109a 0xef40d7888d1076) (w 0x33da0f3c4830792 0x1e8c121c7811e5e 0x30c103808b010e 0x13041a881a30cb2)))) (q (q (q (w 0xef40d7888d1076 0x20ea103c4830792 0x227c285421b8436 0x86c0aa85330662) (w 0x157c0e781cd0302 0x1f141cc8395040e 0x68c426887706be 0x223441d84c106a2)) (q (w 0x120c1e483bd035e 0x35430341cd83ce 0x6c21d84590186 0x107c057807700ea) (w 0x13041a8815504ce 0xd7c10d41cf8906 0x6ba0f3c83b10ee 0xf2a0d7c41d0ba2))) (q (q (w 0x7361a884c1039a 0xe640e68e3703cd 0x13041a881a3109a 0x73624181af111a) (w 0x176c29e81cf03cd 0x21340d7888d039a 0x120c26083510346 0xd440d1884d1eea)) (q (w 0x120c43b883b0982 0xc62f58030835f 0x1ccc39383fb11c5 0x19c02f836d0dc6) (w 0xa941318aba80cf 0x2aa0e6c26f04f6 0x20ea022c0af008a 0x22ea055c483134a))))))))) (q (q (q (q (q (q (q (q (w 0x11643d1843b02a6 0x5a447580c3019a 0x15c42ae85db0a7a 0xe540558461135e) (w 0x7b424184c106a2 0x2ae0d7853f0732 0x1c9c1ac834f0709 0xf40d686e30b02)) (q (w 0x1164327843b0686 0x30c07480cf018e 0x20843e282710516 0x15740b481871076) (w 0x150c1d484610ae2 0x8fa0e7c53f06a2 0x93c5bb41e79176 0x38dc1dd87810abe))) (q (q (w 0x632103c0710732 0x157c1e582170066 0x5cc29e83d08067 0x26c43d182070066) (w 0x21340f2889304e2 0xe640f6888d0a7e 0x6bc05581cf0276 0x20ec26083510346)) (q (w 0x37411f418d8906 0x116421d81e6839f 0x7b42ed853d039e 0x634055813b0732) (w 0x13041a88483035e 0x2ac0428e74835f 0x13040d783cb0906 0x120c055823f06a2)))) (q (q (q (w 0x1e8c107857e835f 0x38dc1de8781028e 0x2ac09d818d035e 0x2ae24184c10732) (w 0x25a20c6c0dd0505 0x6be32184650ace 0x12cc12885bf0b79 0x46c36f87470e1a)) (q (w 0x10041fd8732839f 0xd1c03083890db6 0x3bc06180c708b6 0x25b20f2c40300e2) (w 0xc3445941e7896e 0x214c603885a83db 0x215447f82b0840f 0xac4558421b8002))) (q (q (w 0x133c1a8845a847f 0x14fc0c389a284af 0x86c558418788c2 0x98654c88528437) (w 0x244a13fc0391181 0xd544eb428392ba 0xa361868d6c8517 0x3062157c1a903a9)) (q (w 0x12c5004307886e 0x1ebc42a430b808e 0xa401388ea861f 0xcfe1678ef4866b) (w 0xc8630f83210c41 0x365a1a0ccc51bcd 0xbec48343438802 0xe2669a836c868b))))) (q (q (q (q (w 0x234c510879f1971 0x1a0c29d85f50d86 0x171c0ba854a872b 0x94c54d82988737) (w 0x24cc10c85e70216 0x3a44282830102ce 0x23f41c182411b0e 0x3d2210cc8150cd2)) (q (w 0x23dc429863702d2 0x1dd412984410842 0x30c417861300e2 0x361c07680f113ba) (w 0x18142818505027a 0x2c345d387970556 0xb7c159820f0c1e 0x19a417688550f6e))) (q (q (w 0x2f7c0ba8852873b 0x277469083030882 0x1a542828d87118e 0xc4c155860518de) (w 0x1e5c170822304b6 0x26cc4a180c7019e 0xb341ce891b04e2 0x217c3db8857101a)) (q (w 0x88e33482ed10aa 0x274c3ba8613105d 0x26c43cb88c70602 0x5fc3ed425b84e2) (w 0x43429381670276 0xe763db826904a6 0x4ec53a8b2d0db1 0x29cc2fc832f0eaa)))) (q (q (q (w 0xf5c11882790602 0x42c15382a90bce 0x8c60ce86170192 0x1edc406825b073a) (w 0x96e33482ed10aa 0x96a13ccf090f95 0xaa111c85f0446 0x59a015c00d0026)) (q (w 0x5fc0ef425b82fe 0xe760d4804903fa 0x231c3c1830113a5 0xb343d283a38c26) (w 0xeee4758943019a 0x31c18181750f11 0x221441288c70776 0x128c39d851882eb))) (q (q (w 0xe041be8459062e 0x1bd43ad82ff068e 0x149c0a787a515da 0x30c00f878302ea) (w 0x50c076861301e2 0xae29d88250056 0x5d630188290c71 0x195c16f817f0531)) (q (w 0x180c28286c9161a 0xa8218bc2530cd2 0x96e129810d04b6 0xbd476c84d10d25) (w 0x30c06687a7192e 0x113418581d48703 0x6c35a880b0352 0xa6406f865704f6)))))) (q (q (q (q (q (w 0x94c22786630542 0x38d2185c2690482 0x23220d5c4730356 0xad439b8503056e) (w 0xb8c39a42b7922e 0x22d446486b50782 0x1d8a171c68f0992 0x13f454741f383e6)) (q (w 0x18dc03f81148777 0x6142b0407f8c62 0xae404f43c98882 0xf2204fc66909fe) (w 0x1c3a1e8cf090ba2 0x255411943d788fa 0x7f2119c5fd169e 0xcbc34b860b04be))) (q (q (w 0x2422209c6cd0d9e 0x6040ea443b82aa 0xb0c364418180f2 0xae41f585fb1eca) (w 0x10dc23e8899013e 0x21e2161c4ff0cd2 0xfac04f44b79eea 0x10dc23e88990d9e)) (q (w 0x31740f344e989fe 0xf5c15c85fb08aa 0x2220f3c47d1132 0x101c4b6408987ee) (w 0x22436644eb8a1e 0x2df2044c13b0a66 0x10c45018459082a 0x119c231835b085e)))) (q (q (q (w 0xea4260808909ae 0x21f4333850d09d6 0x26cc3cd40898186 0x54c4ed441590f2) (w 0x13c63098778885f 0x6a403c450b9066 0xe761ce81d680f3 0x6400a800f0035)) (q (w 0x2d3c4ee8417001f 0x17f411b847304d2 0xcbc0da8292802b 0x116422985290662) (w 0x130420e86370782 0x1a5c00786af174e 0x334c28784ff0caa 0x199c2fe823716ce))) (q (q (w 0x235c0074019802a 0x3e623e8a2301f2 0x105e19783010871 0x10e62a1859b0059) (w 0x166a101c2030ff5 0x7760ea81dd030a 0x195409a8bf308e1 0x4d633486cd0d9e)) (q (w 0x25b2238c48b0919 0x1140568085012a 0x107c20c896c812b 0x3c5470340ad812a) (w 0xe6434a843d06f2 0x22a221ec669073e 0x2a9a1b1c363034a 0x2a2211ac335046a))))) (q (q (q (q (w 0x24ac1798e1b018e 0x8d40a18edd06c6 0x12360a380f0866b 0x2fa228cc5e70b5d) (w 0x6540ea43fd87fa 0x59456b800e8a53 0x38fa29cc975122e 0x90429c453d84ce)) (q (w 0xa9c1fe82728a97 0xcc412a8b8284e7 0xb540bd455182a6 0x5ee48d88eb067e) (w 0x11c623885b31b2d 0x9c415285531db9 0x155e0a482d28aa7 0x8cc533841d001d))) (q (q (w 0x8dc27f8c830ca6 0x8d42048e568467 0x99c3b942378006 0x251c297800e883b) (w 0x14fc1f4452f8bfa 0x11cc4ee852e8acf 0x1fba297c2690bfa 0xa9c53a80f1018e)) (q (w 0x9c40a18edd118e 0x15fe1e08bd88af7 0x8622c0c4d7188d 0xa7a0b2c85502ca) (w 0x27ea06cc0d914d6 0xa9c23d8195092e 0x9bc32d865d04f6 0xc2438242198cd2)))) (q (q (q (w 0x329a2c5c6990606 0x72a2c7c27b033e 0x321419741cb84fa 0x72c14f816702d2) (w 0x255c007427d841e 0x9ec491459197ce 0x189c0ec842c8b2b 0x103448689d112c6)) (q (w 0x1cca0ecc66d049e 0x31c36d86e30522 0x19407880ed00ba 0x2aa202ec51507fa) (w 0x50c02e40658956 0x3bc181890280bb 0x2d741904291918e 0x58e13a81628643))) (q (q (w 0xecc5a084330679 0x1bbc25381970e02 0x187c49f86291606 0x1c43c689d116f6) (w 0xcf626c84091b6a 0x88a1d9cdbd0c45 0x2a840d842238d76 0x9c456441b199ba)) (q (w 0x1aa410586a4885b 0x129e6d581348417 0xc042a985190da5 0x112a28cc8c7034e) (w 0x1dc3a74597868e 0x12f4007407780ea 0x374c029847a897b 0x34009801a8b33))))))) (q (q (q (q (q (q (w 0x59c308400d802e 0x4e006825f04aa 0xde46e9804b03b9 0x166402381dc802f) (w 0x7ea2cec01708f6 0x91c1338d830856 0x14c026804703ba 0x19a4336837108f6)) (q (w 0xb0a0fdc253086e 0x10d42b242c3801a 0x31c2d78681000e 0x3b742a985191256) (w 0x9c420488850286 0x25a40d381a5046a 0x217c43c8409118e 0x2f0c003c00308ba))) (q (q (w 0x53c4df41a58cd2 0x1dd43bd833486e3 0xdc400186130a16 0x12e1d283790096) (w 0x10543cb879d0669 0x2f0c02580031366 0x19406382268097 0x3b7428a83fd01e2)) (q (w 0x89e40f84030286 0xcd60268047137d 0x25b406a80bd024d 0x53c19a843d01c6) (w 0xc11386130eea 0x694025847b0b5a 0x12e33484370026 0x12c4d982270f2d)))) (q (q (q (w 0x9ca025c003034a 0x84063851500ca 0x20f41388edd0286 0x2f64178833106a) (w 0x12e5e180030096 0x14541798e1b1b11 0x3b740a18403018e 0x696447812786c6)) (q (w 0x21f442d88751072 0x12e0018bc30096 0x197c23d80bf0501 0x24cc2a0831107d6) (w 0x19a43478917156a 0x1a05fc00d086e 0x1e02580bf0cd2 0x2c2a140c003044d))) (q (q (w 0xfac05983118b56 0x34334847b07e2 0xf940418310866b 0x1340238095014a) (w 0x11c2023c00d073e 0xefc31e86250ad2 0x38c0588789199e 0x99c0a78335008e)) (q (w 0xc041818775032a 0x231c30982a70806 0xa0442b88550f2e 0xf3400184370cd2) (w 0x1c02589b304e2 0x216c0d28874800f 0x2fc001800710fa 0x2f441c40078096))))) (q (q (q (q (w 0xc02580bf000e 0x1c23e84a6800f 0x1bbc1698b58800f 0xd8c24484e7003e) (w 0x147c76e80b101e2 0x221423d80e31256 0x4c00b859d10f2 0x10dc334866d1786)) (q (w 0x1024001800704a6 0x3d6426d40478286 0x1f2c0fd8b590b06 0x30c00f805f16ca) (w 0x3b407884890946 0x11c1e6892b0a3e 0x94c16186bb0286 0x7e2048003000e))) (q (q (w 0x344023c44d050d 0x19a42a58bc3006e 0x217a025c00d086e 0x94c02582c3003e) (w 0x10476e401f800e 0x8b407183470162 0x4c00b859d08f6 0x94c21b86690cda)) (q (w 0x50c28f8003000e 0x2c41aa874e8027 0x3b7462580410f32 0x1634116879b068e) (w 0x128c257801303f6 0x19428f83fd0726 0xb0c21b81430a2a 0x1024001800704a6)))) (q (q (q (w 0x2c2a009c01f103e 0x6144cc401782ce 0x234414e82cd02d2 0x11ea020c0d7033e) (w 0x65445483591622 0x99c020807703ba 0x4c42a86130eea 0x10dc334866d003e)) (q (w 0x4e00382530586 0xdb40ee81951a85 0x1dfc399805b04ce 0xbcc28a8e1b01e2) (w 0x94c33681430c26 0x216c447801f90fa 0x94c02582c30026 0x9ca009c0070006))) (q (q (w 0xa743c9826f018a 0x312c4188185031a 0x19453a80c3066e 0x50c76e83fd0a2a) (w 0x20f4026c83504a6 0x4c41c882f1066 0x94c161804b0006 0x31943d24007800e)) (q (w 0x12e00681f28027 0x118478483970f95 0xc040ca871a812b 0x18241b788c712d2) (w 0x158c2bd40a58cd2 0x23ca058c0070006 0x399a05ecd97199e 0x12b40fb80e38186)))))) (q (q (q (q (q (w 0x121c342896d138e 0xb841fd8401017a 0x1b4c2f3860b092a 0xa9c3ba8301029e) (w 0x184c46383090606 0x9c442b885b0ac6 0x19a400689b30f2e 0x294025885f105e)) (q (w 0x38c25640bd800e 0xa9c3ba81f7029e 0x215c30988c70612 0x1f8416680e384e2) (w 0x25b442985b9144e 0x1a0434a8095138e 0x1e5c2d680bd0ca6 0x20bc42f80a51366))) (q (q (w 0xc2b180b110b6 0x14b204ac0070096 0x13ac2608bf7076e 0x19a444c88c70602) (w 0x1c21b847d13fa 0x25600680950676 0x147a052c05b03a9 0xf7c1b640b1880a)) (q (w 0x3c45e987330df6 0x50c1fe851500ca 0xa6c0a78218817b 0x3d641ac84db0f4a) (w 0x30c5ac8783188a 0x53453a848900be 0x24ac28f80f101da 0x158c0a180bd07fa)))) (q (q (q (w 0x207c025809504a6 0x2f60068409000e 0xf140d683751319 0x16b42c6817f0536) (w 0x10dc0c6820f01ba 0x5a0d2c00d04a6 0x6940bf84df0c12 0x1c0c6820f01ba)) (q (w 0x68200bc09504a6 0x31447986d50612 0x29d460b803b1546 0xb4c076851501e2) (w 0x1e4c0a183fd095e 0x12c40f80bd107a 0x214a05ec017000e 0xa6c0c282cd144e))) (q (q (w 0x18341378641053a 0x30c062845f0343 0x1e5c09e80ed17a6 0x158c05e882f10be) (w 0x12c04a82530006 0x126205ec017000e 0x3141fc83ff09ba 0x3b74078851f0a36)) (q (w 0x223c3d08143095e 0x2f443e885b1072 0x5c003804b0006 0x10dc33481e6802f) (w 0x1c04a8017001a 0x5e1d1883c800f 0x2562bd856b024d 0xc242a940bd86b2))))) (q (q (q (q (w 0x20d40a188c7057e 0x4e409641e79066 0x133c2ec808b0442 0x1a54301800f17f2) (w 0x231c18086cd0d9e 0x5c0f380bd08f6 0xc12e843705e2 0x19a453e81ff03de)) (q (w 0x154a00bc00d000e 0x8ac3e984030f3a 0x79c20a88c712d2 0xc12e80170026) (w 0x1c3348a7d03fe 0x1c12e8223001a 0x14bc0034013801a 0x752009c013002f))) (q (q (w 0x1b2403a86030b32 0x55c06f86570036 0x234412d818d0532 0x94c16f817f05ee) (w 0x10dc334826914fa 0x5c0068013000e 0x5e0df88da8027 0x1a5c08a81750882)) (q (w 0x180c54886c9098a 0x11f419d8437013e 0x8ca045c00d0cd2 0x22c05ec00d08e6) (w 0x11f405e809f062e 0x3421b80070026 0x4e6908854800f 0x21e2045c0bf1785)))) (q (q (q (w 0x22e003808b1a42 0x21d204fc05d000d 0xc40f809f1a42 0x10b4148409f800e) (w 0x20bc42b80bd80e2 0x1c045809f017f 0x12c3d5408b8006 0x217a04fc08b000e)) (q (w 0x22e045809f0096 0x207c045800300b9 0x2fc0038837000e 0x22e00380030116) (w 0x22c12e87ab000d 0x335c003409f801a 0xbc462487fe817f 0x29f40f780bf0f26))) (q (q (w 0x19b404f87d3036a 0x3404580070cd2 0x34045825d0446 0x240415a87aa8117) (w 0x34045800708ba 0x6ec6a283b2813f 0x350c06483090606 0x1d54371836915d2)) (q (w 0x29d438383930e52 0x19428a83fd01e2 0x20e441a86bb165a 0x2fc0a1800708ba) (w 0x20ca032c003013e 0x29f416f878f0462 0x117403280bf1202 0x22c00386690d76)))))))) (q (q (q (q (q (q (w 0x592032c00d0006 0x194045825d0096 0x2f4c61e409f801a 0x6741b181f4817f) (w 0x25bc2d68596822b 0x316a096c35906de 0x7040c781951306 0x6fc24b829f02d2)) (q (w 0x2154096847b0432 0x203421b80ef022a 0x374107810900e2 0x216c2918775029e) (w 0x19a442f80070446 0x194045809f105e 0x20bc03889c5001a 0x27fa032c065000e))) (q (q (w 0x1c41a380ef0186 0x22641ac800712de 0x2da045c66900ca 0x14843c9409f801a) (w 0x20ca05bc2711362 0x11545a489fd0192 0x22c41e80b70bf6 0x11f421b82b9000e)) (q (w 0x27c334889906b2 0xb8a003c00d00ca 0x133402582b70a82 0x3421b86691792) (w 0x1e9402d81328097 0x1e0c66580f1111e 0x217c0a18ba91256 0x3c27f84d70096)))) (q (q (q (w 0x19600385050a06 0x14142818383001d 0xac43c408b800e 0x21b45e982530a5e) (w 0x50c495888f07a2 0x10dc35d808b10be 0x140c00784ff09ae 0xae03280070a0a)) (q (w 0x99c042814f1571 0x24ac28e877f07ee 0x140c00781431752 0x19600384d70a0a) (w 0x1e74045c1270af5 0x9c44d8800300ca 0x158c2cd40658056 0x5a42a180e3005a))) (q (q (w 0x5ec03a82cd05aa 0x30c3fa891b11d6 0x26c43cb88570cda 0xa9418183090806) (w 0x99c13882a7032a 0x73a016c6130eea 0x289c4a2898b0d0a 0x12b442982cd13e2)) (q (w 0x1dd40a7802d04f2 0x100c30983090606 0x216c3cb82a50b5a 0x9c44d8806510ae) (w 0x1414281800f09fe 0x88a016c02b000e 0x252032c00709fe 0x50c078851d06fe))))) (q (q (q (q (w 0x135c001802d00ca 0xb6015869d000e 0x12bc00f81a50f41 0x141426b851b1256) (w 0xb4001802b000e 0x3834307401f8286 0x30c3e5825b0782 0x146c1fb84a30576)) (q (w 0x9a4293813b0a3a 0x140c00784d7003e 0xb412980070a0a 0xaf41ec401f801a) (w 0x9bc322837d053a 0x7740ca82a71152 0x30c078866d10aa 0x68204ac85b01da))) (q (q (w 0x6943cb8aed0dfa 0x2f4c06180950ac6 0x1dc133880d01da 0x184c3ba82530082) (w 0x216c0158505005a 0x25600f800709fe 0x1dd404a813b1211 0xb400f82530c26)) (q (w 0x194006800709fe 0x7e015869d003e 0x83c256402b99ae 0x2f243d5402d81ba) (w 0x1c2828503001e 0x2564d2801e80cb 0x12b413c82cd04c1 0x217c111885b02e6)))) (q (q (q (w 0x1e5c3ba8c3f099e 0x25409d813d0282 0x7c2828503001e 0x7e00384ff0056) (w 0x5043cb802d0ee9 0x7c04a813b027a 0x140c00784ff0056 0x29a00fc0070a0a)) (q (w 0x53c042805b008a 0x20f43e987931322 0x3c05182670096 0xfdc00f85050a06) (w 0xae00384d70a3a 0x79a016c441181d 0xb4418853b0736 0x9a4297883d1066))) (q (q (w 0x14741fb802b1792 0x1414281800f09ae 0xae00f8805000e 0x20e402e804b1079) (w 0xac2828503001e 0x1c00f8835100a 0x47c15582ca805b 0xf2c329865b0246)) (q (w 0x174413c8b910066 0x140c00786691e12 0xce00680070a0a 0x1161f1840f1d79) (w 0x176468181671611 0x17f460486370782 0x2c9c02280c31066 0xcc4188171050a)))))) (q (q (q (q (w 0xb403287d30f26 0x146c28e84a307ee 0x140c00784d708ba 0xac003801f0a0a) (w 0x6943c9402b801a 0x13428d84af1066 0x135c41c8383107a 0xac2828503001e)) (q (w 0x7c40280070286 0x1e4c107825a805b 0x146c76e84af0186 0xb45e4883d04d2) (w 0x1414281800f09ae 0x1c00f81430056 0x128c4c98278805b 0xb448084d70a36))) (q (q (w 0x140c0a1802b08ba 0x7c41780070a0a 0x1faa003c00709fe 0x3433480371792) (w 0x230423c8306803f 0xb6230855a8057 0x1612019c43f0cf1 0x330c43740459506)) (q (w 0x2e8c01c802a809b 0x1994000843708fe 0x106420f800e8057 0x196251802a80bb) (w 0x3014056808101f9 0x3a040c07702a2 0x38dc04080af010a 0x3a040c07702a2)))) (q (q (w 0x21609580b90776 0xcec04ac27f08a9 0x19fa04fc43708fa 0xb5448c40a78562) (w 0x99409d89a4815b 0x18dc30282e10442 0x34fc1e1804d0c5a 0x6444ad8bd706ae)) (w 0x18ac30b81f9023a 0x30c01580390cca 0x10dc23f84a31746 0x4d801a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,67),(2,16979533911),(3,17114521721),(4,136901613223976),(6,163),(7,14631420108),(8,139104395993141),(9,1035951066040410153),(10,1148550411634614312),(11,8412688190590258700341),(12,9408956502806114345150),(13,9798992004),(14,139104932773974),(15,77078356169959120425377912),(16,3557179397),(17,11953954086055577944073),(18,1013427571419430952),(21,1121517267923992629),(22,8707903660214080274472),(23,17047003262),(24,508966138433626185),(25,1121531562514907176),(26,16980385845),(27,9408979023552426246306),(28,120960776290437),(29,563012082002665501),(32,554652753611458405849723469864),(33,1764750396224299499497015348617234),(34,77078208510428241955840204),(35,77078356048347636164059285),(37,140204712845517),(38,75264524569997389488103465),(40,1121518367771648162),(42,9076798002144061571207),(44,59848285179029953738506375),(46,123709689569425),(48,391853304319385607),(50,1121514515184984117),(51,18777495623495135274082497735338115081),(52,20937612838337926415639070234420559890),(55,9150616447001911697425),(57,34156065568772145860386820),(58,79723788034088),(59,1080944184649654312),(60,6457112606110146134056),(61,15717806727084234682548232),(63,5030634340744343984657919081136290),(64,41210936204776179090470946564966645800),(66,76473450434700800018809047),(68,2843671722270920942372064436784599550084259861),(69,37782843009590088593481768),(71,9298122884633263546420),(72,328800158810701831),(73,69825900978223),(74,8117540285410905874485),(75,2072801),(76,572013784035156041),(77,138555177050236),(78,8892344075504718160017),(79,9408852908468738424885),(81,131951059804241),(82,6789194543930003488777),(83,136904768684072),(85,1031448024290271352),(86,562979093499682836),(88,2515281263460538589216845594886172),(89,69520577224711166858862737),(90,1130473333042503774),(93,30830043609109044341678086),(94,4612163440124493209641),(95,1823997985688911901),(96,1013428677844263057),(104,77078356160944771928588340),(105,572010485164728349),(107,10000425012),(108,66497856856305024539598900),(109,459407297723301920),(110,10537312308),(111,10000310324),(112,9298122851647712821288),(114,1753239),(115,1139534415280095380),(117,126456656355462),(121,136905708412968),(124,132506252402848),(127,8302025711409318494260),(128,1013431975908999325),(129,4612163440123956338729),(130,136904097587350),(131,563008234047856712),(133,7382818857),(134,855787295104991272),(135,76170591758970140002320532),(140,1139547610292166804),(141,1842030525603495980),(142,16711024712),(144,1013431976714756256),(146,123709487816756),(153,1085480220675416200),(154,9408875427566454497470),(159,38387305766268417840873500),(162,9298167940976811319452),(165,436896997912944672),(166,6510157841),(172,113262516691087),(173,18777495630917637206067979594068467732),(174,32040113279994026418315330),(175,136904097587406),(176,1085495068914720932),(177,563008234047856706),(179,17114325164),(181,74357830281905344559308935),(183,1148557007562391605),(185,9999818793),(187,2804229396312120008710),(188,10773132750418941878276),(189,309517050045152387211523686404),(190,88255274414892394825711620),(191,95118829191208),(192,4645127414369808931194982588514344),(193,90718635196456),(194,125905154768936),(195,127008962027560),(196,125905692565556),(197,125905155432500),(198,101166076895284),(199,1026915284114505769),(201,1148544363515281623),(207,12013690932),(209,123709823836356),(211,62127776194607),(212,96218475716648),(213,9076883578784056729640),(214,127004801294376),(215,56631493320757),(216,9408924972111030116393),(217,126448669466665),(218,136351857418281),(219,69826572509271),(220,232759023957432530170441416708),(222,1148557008569884834),(227,117656200806486),(228,91814120259625),(229,8449410521610939695156),(230,56826302729940100805959732),(232,128104178720808),(233,128105520898088),(234,6789194543930004275240),(235,8560118009300832780328),(236,72544072117637486513299473),(237,8560118003803140194344),(239,8560118009300698333224),(240,6936696433976968110220),(241,1117010363385913439),(242,36558151164366063999187783136223600681),(244,567044548113810797914298974310),(246,69827377897575),(248,117657408553033),(251,262474118076930293647676858374),(252,1121531563320582360),(254,102266259734690),(257,62127776178221),(258,4685977454512118865961),(259,72543961901050404488642620),(260,572025875709927444),(261,68727664771117),(263,12684861492),(264,5172640920948884669455339540160674),(266,572024230469304367),(269,136904231805024),(270,68177841971287),(271,4612235519709502054408),(274,136904298946775),(275,72540161371856266976575541),(282,508960089106194437),(283,2292164854299797564484410998407174),(284,1085494519158989007),(285,8892362092100639424552),(287,16711868456),(288,16980090932),(289,1116971880478384148),(290,20605184110272963916698429520840228892),(297,12415565864),(298,11879702568),(299,1031443075682246804),(300,855785096015511697),(303,11879686184),(305,102266460979345),(307,11879456808),(308,16174686248),(309,132503030603816),(314,6510272589),(316,8449599697538193670292),(317,12550823988),(318,5172581479272271300373548464767017),(320,8855000167462923214901),(321,140204444418100),(324,1139511872741081140),(325,1031443076353261701),(326,1040494),(327,1148550408748597423),(329,103916265185332),(330,56630687899710),(331,103914923008052),(332,846777896962129972),(333,846777896961998900),(334,828760198978109492),(335,846774597487591476),(336,846777896022474804),(337,139654083772469),(341,1148555360443703471),(342,69826572509281),(343,55617081744406991669878824),(344,16711622696),(345,12685107252),(347,9408979020254361084066),(348,9408852906269715611783),(352,9408947490107824922790),(353,9408875429215654576180),(354,120411020042388),(355,1040481),(356,70126147123818736689381428),(365,1148557009375502556),(366,1819512526996881452),(367,12684992564),(368,103915527094429),(370,842263300809064500),(371,8892380109241955295273),(372,563008234316013609),(373,139100905775156),(374,1148550411634606176),(375,77078356133923174164365364),(380,4685981958111478079561),(381,136905372803112),(382,10000015389),(383,88255311515560969450618884),(389,76473450389632914014240808),(391,72544035688027798838632521),(397,1117015860944035927),(400,20937876514619975096159613612529623048),(401,9335178533160573436076),(402,9150242665829321605160),(403,68725651234869),(404,8449622216636043550926),(406,140204444549172),(412,262474421489161483201370275844),(413,140202833797270),(414,1393950400152352200647840075184060364205924380),(415,68723436593172),(416,1393962651480716963048860119071020206478704684),(417,18777495613592522170709033767429226524),(418,1148554810351878184),(422,68177841807427),(423,1459221259950268420),(425,391857152945356807),(427,125358017388676),(433,6912811015),(435,1022420481855488052),(437,98530332314965985013850118),(438,1787969188669833225),(441,120960775774260),(443,117661570228358),(445,9408875429215654264966),(448,9372085532649784254485),(449,140204712763444),(452,14647178713120658440201),(453,1139547610292166844),(455,72544109497576520995094580),(457,15053020595190753755202),(458,21104029996760417836154294109888528428),(462,4705979597358883394684320961953832),(464,152464114680003253823326610698850307424272),(467,277331515718263861816842534956),(469,63474066329025932306391076),(474,110016861775403971802210345),(476,1842008535035355168),(479,563017027187785773),(484,8892393618947298459688),(487,77077876451018867406512273),(489,572025879065714767),(490,508963389251969103),(491,1148544913673740495),(494,140202094755926),(496,9408924972111030304930),(499,1144037459110731817),(500,9076870068535266394199),(502,1134989028707237940),(505,9408924972111030304974),(506,1144000075648450588),(513,4899381253),(515,1148544913673773246),(517,563005483926495240),(520,2150173129678439523142843855552528),(521,5172623585254161658102655493603368),(523,6936768495419899936789),(526,963867632808034320),(530,1139529467074682932),(531,76473671863186975331123252),(535,8301890613867200135325),(540,5030631862444199877113700430946344),(541,9408852888673972265012),(543,136904835899432),(544,132506789388328),(545,314470623812366244741155962896),(546,563012082607030340),(548,51682885574663),(549,990910128676118580),(551,103365100068916),(555,68916889231285581740482612),(560,128108608659496),(566,47833453944865),(567,47832983986183),(568,18777576767991248941787825420458410012),(569,132506789404712),(570,262473514794756239832709087236),(571,1117024664621465641),(582,1946296328),(583,999917878961823879),(584,18777495598732707710884516554229530665),(586,279807698249605407915045617680),(590,1013428677508309140),(591,1139537163924217958),(592,125358822285364),(598,7564011834922329342097),(602,22542136090629),(603,9298194909239469219881),(604,828752501322965044),(605,9408924968811823866001),(606,139103053660364),(611,74961813094420552090353724),(612,140204712886324),(613,963874234575798325),(617,508963389520404559),(620,6510305367),(621,103912170749980),(623,1130506872912248884),(626,631424986975914717783948361890),(628,9408947489559142916286),(629,9408920468511134417086),(632,126453501706313),(634,9187586560124268249128),(640,5839142991),(643,136903559790678),(644,1080992019110461481),(645,15436218470),(647,1148544913673674942),(649,59380405968901),(656,123709958062237),(659,9408924946268010315828),(660,6789194542828612812839),(661,17046241333),(663,1148550411634532392),(666,9408979020801566326836),(668,77078356133924276696441020),(670,7010609525905182302248),(672,15436906723),(674,7969660041314437996604),(675,136903760986184),(678,1117010363385962590),(679,33853834122864139862065160),(680,8301890618264441298984),(681,262474421747321311995067990020),(682,1139528363938881564),(683,62128917159965),(684,9408924968811891384480),(691,9076870068535266418775),(693,7181492294),(694,7181492262),(695,7181475908),(696,8560320698773867495464),(697,56629546967087),(698,1148550411634335831),(699,1135030266232430748),(700,1121499673254854708),(701,459420492735356968),(702,563017030543646797),(703,1135039063399112893),(704,4523239812106692031279054820229124),(708,139104999931956),(709,1783483729508114436),(711,122607560253492),(712,77077323035184757726699680),(714,9076816018191838306356),(726,131956228079773),(730,16979828788),(733,279807395833728110513388732462),(737,8523751527),(751,563017030878797853),(753,1135039063399170220),(762,314470321470415540720478142508),(763,33854018585804027250196524),(774,1324114368895713286),(775,103915527094324),(777,598033),(780,283753167957860360),(783,563012081197359145),(789,136903963369668),(794,68727664648261),(812,124809335308436),(817,1112492474402897972),(823,56629748113444),(824,1010196855158174857030407831584),(825,55616048501530842670792756),(826,563008232436965417),(847,436892599463755784),(871,140203706269886),(874,178283314408939000453610389508),(875,1040422),(877,1787965337157812228),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(883,20771479616315401206964439781539463174),(887,19949194611137382822494212),(891,3350821),(895,1139547610493452340),(898,1783483730447679532),(900,139100570230836),(901,963856087936049173),(905,3350833),(907,6912925703),(908,508960090045882397),(914,2662693),(917,3252551),(918,262463237744544753136515039236),(920,14942340130748496445506),(921,14610298737421724516418),(925,463924644064911433),(928,4169401060405856100425),(949,163423802734129352690551111686),(950,6308945958),(958,119989097659022580941733892),(964,262474420603587150627922395140),(966,47833655091207),(967,1085494519158644788),(975,56631426015279),(980,584376917884796147473044504628),(981,138546787393577),(985,136900204798004),(991,1031448024223162516),(992,5838544903),(993,572025877320769606),(995,131948576776265),(997,120960709066900),(999,139102583201864),(1001,68725986730013),(1013,9408956492909435781240),(1014,1122333),(1017,126452360609833),(1019,1080932088410931287),(1020,1135037413527888044),(1022,572025879400980509),(1025,6383294111765480226956),(1027,9076811514592278274183),(1032,1044961019980455988),(1034,1139533865389334624),(1035,1260136399559208892119734373530681077569470468),(1036,508960090515800137),(1037,1117012568181407864),(1039,16107004001),(1041,1116972980930379896),(1045,9187478466033005797508),(1051,131948912320553),(1060,138555176222816),(1068,123616465476733269268643844),(1087,572013783632502857),(1089,5839044670),(1091,1564851),(1093,68726724984891),(1101,69827377741886),(1102,8523849822),(1103,140200551743650),(1104,314470623664994976676645978116),(1105,108313439240333),(1106,6510272582),(1109,56631157776457),(1110,8523849825),(1111,7969556451925133008937),(1113,572025879736934462),(1114,9335178533160573698252),(1119,1007678),(1121,70427898931851280142991412),(1122,136904298913844),(1123,507957),(1126,69827377725500),(1128,103366442246196),(1130,140204712886460),(1132,171521090464356158835883649262087309901865),(1140,6375858196),(1141,3557064724),(1142,136905774579798),(1144,139104060145843),(1145,262470492037476332793191841836),(1146,136904298913976),(1147,1130504672546816052),(1148,1139528916379344948),(1149,1040437),(1152,1026874047126208553),(1154,1148550411634630846),(1155,140204444549304),(1156,9408668228994487951412),(1157,572025877454987272),(1160,4990062091780815136696132941717512),(1161,140204444418232),(1165,4026966036),(1170,1121513960731222057),(1172,140194645467209),(1173,508960090515644448),(1176,7449518127),(1179,139652338729013),(1181,9408947487359112798260),(1182,1148539965200187542),(1183,563012082606932016),(1184,62128917127235),(1185,4026966052),(1189,8523620432),(1190,130306959990909),(1192,508960090381426720),(1193,1112490274037334068),(1195,9408852906269715587232),(1197,16712007895),(1198,16711622708),(1199,508960089106333704),(1200,508960089106333737),(1201,43985364631593),(1204,434214),(1205,9372026914934182568006),(1207,40136872591401),(1208,614070551430912195864778702864),(1209,594280437755906915858330755089),(1212,1148557009375387855),(1213,6912614447),(1215,828752501322186803),(1218,64683287305559536889937973),(1219,136904768676024),(1229,454903698095988777),(1230,1842008535035191302),(1232,5839044646),(1233,1044961022799282309),(1234,4899282976),(1236,887271255509114950),(1238,563000534983155732),(1240,68723033915421),(1241,8389042205),(1244,40134926139412),(1246,69827176570927),(1248,64683287296545740565430345),(1249,563017031214735452),(1250,123155772080136),(1251,563017031214342189),(1253,68726725271643),(1255,136905708339425),(1257,1085471976418680977),(1259,118761685811348),(1262,1085498367650930864),(1264,136905708282040),(1265,69825901289545),(1267,60480052453446),(1271,9408686255487759679633),(1272,563012082606710829),(1276,66497856833787026402869393),(1278,8523409190731657134287),(1281,335889),(1285,1035913683048079393),(1287,8301863592269435912349),(1290,2150190453584585937947240675246101),(1293,8523849815),(1295,8892344071105932869648),(1298,8302021240249377882269),(1300,9076870067985173766183),(1302,1144052858179518559),(1303,118760409899029),(1304,62127306473489),(1306,126455515504777),(1310,1139548160853319868),(1312,1080981565830127687),(1313,9076843046387410083975),(1319,9408879917970197176486),(1325,69827377856604),(1326,8892371100950437871782),(1330,56630687973449),(1332,508966136420106257),(1334,1117016417478754424),(1336,463926292795432998),(1338,262149),(1341,69827377872958),(1342,9408947495606255190178),(1343,140204243140731),(1345,1148554810352247000),(1347,1787980734951661572),(1356,4612194980714644938793),(1361,68725651234845),(1362,563009333827960868),(1363,508960089106317320),(1368,16711868600),(1370,1148557009710989502),(1374,572025878931587117),(1377,69219305189674169667272776),(1378,1564722),(1379,16912310332),(1383,9408965512745557090374),(1385,1040478),(1393,9408979024650863870072),(1394,139103322169477),(1395,572010485097168925),(1396,507923),(1398,1823994134915096582),(1401,1010196854899879905402200621122),(1414,9408924967162288111778),(1420,7584178256),(1421,572025879736918076),(1422,37782916774036839080493084),(1423,1121520016367845533),(1426,53332153065545),(1429,8389484636),(1430,2751725575),(1431,572024229395554336),(1432,14965989446),(1435,486444287844851717),(1443,68726255132717),(1444,123709890871368),(1448,68726255394893),(1449,59380540940356),(1451,55531578957860),(1453,436900846203625504),(1454,4169450593401734242312),(1460,548905),(1469,43985364615209),(1472,68725852823612),(1473,8301890618265246646429),(1476,1139547059999326328),(1478,1026939476390346884),(1481,6912720937),(1483,9076798002144061571218),(1484,563003286043754525),(1491,132503634845858),(1502,8523669545),(1508,140204713058509),(1513,4899209223),(1514,563005485335814217),(1515,130307430326404),(1516,1135039063399170237),(1522,851249056298344516),(1524,53331683303456),(1526,14610330271413866733609),(1535,56628070391816),(1536,140194645467206),(1540,1148550411634221218),(1542,139654889177141),(1546,980480550969046753614878007362),(1549,508963389319012425),(1552,572013784035156009),(1554,76167012667224843346518103),(1556,76170812710020874381303895),(1557,572025879736918108),(1560,53332153073696),(1562,1121531563320582328),(1564,1139543212379906212),(1567,17114833053),(1570,51132458672198),(1574,463918595744276488),(1577,140204444491960),(1578,563003285842878496),(1579,8255103046),(1580,712771),(1583,68725986951197),(1586,6509994013),(1589,1040434),(1591,1148550411030347951),(1593,563012082338439197),(1598,8892344075504718184593),(1600,68726725247027),(1612,1148557009375502524),(1615,1013431976714698909),(1623,9335137996365948010660),(1629,38388006967747942472499229),(1633,55528894308372),(1634,4612235519709502054470),(1637,434205),(1639,563000534513369133),(1640,131957436235919),(1642,628949706932697367950674624541),(1643,6510157865),(1644,14965989458),(1645,123155772080181),(1648,4612194978516493926429),(1649,123160269340877),(1651,140203706007647),(1652,140195182403647),(1654,309519165886922851918186881090),(1657,1368117),(1658,631425591254555267487008948396),(1665,138003474841748),(1667,6308945939),(1668,1013430876934627488),(1670,6510329936),(1671,626473226597592421680805249184),(1674,139103322169492),(1675,1013428677843853460),(1676,1148555360644874430),(1677,1085497268072390852),(1680,6912647209),(1682,237576),(1683,69826572460105),(1687,463926292795433001),(1689,5839044627),(1690,56630687899667),(1694,51682885623881),(1695,125358352932996),(1696,1148538315932745878),(1697,311315),(1699,56631359103049),(1701,139652338819167),(1702,75263602232839889606713492),(1703,1040471),(1704,563012082606833700),(1706,1368191),(1713,1085491220020134033),(1714,999917878961578119),(1715,2292162378722577750530310229311524),(1717,745559),(1722,252559716987521837668862312452),(1727,544759510679549845812714553484),(1728,1148557009912447198),(1729,508967237542551600),(1730,136905774579814),(1732,262470492037476332790507159556),(1739,262472305979671133941301526556),(1740,279238571469094916),(1741,572024230469533775),(1743,119687567288493311217205314),(1744,454917443333464069),(1745,459414994304696340),(1748,69827377856572),(1749,1564725),(1754,4899282964),(1758,309519165997544756919495245870),(1760,16912310364),(1763,483381),(1770,139104932864184),(1771,572019281995948102),(1773,4612194981816908029993),(1774,572019281995948105),(1775,4169428084752130842665),(1779,262470492037476332793527386156),(1792,139653412601943),(1796,237588),(1797,12818563159),(1799,609136323133350497794323972231),(1801,4612109407376003186714),(1805,563003284903239712),(1808,572024230469156911),(1809,418877101442629640),(1814,2068969203677620443952951140073476),(1820,1144040757645729833),(1821,9150337241971252297848),(1831,68725987008541),(1836,62129655373872),(1838,9408956494009484279928),(1843,4899110919),(1845,144296506903556983148246651605430898327556),(1850,136349106503713),(1864,1148557009710866622),(1865,2292174748450383325177172637827076),(1867,626472924403049034315885912248),(1886,3431418694817707868166),(1891,3579091728801565245449),(1897,56630687875113),(1899,62128917241929),(1902,794644),(1909,62127776047141),(1913,62128917299273),(1918,6509797396),(1921,139654620708917),(1924,125908712800453),(1934,4899282973),(1937,262474118261451777580300820486),(1943,136349106503689),(1950,85768417116213),(1959,6509797384),(1972,4899184657),(1977,56630687899686),(1978,56630687899689),(1980,3557007368),(1983,9408839381169665138758),(1992,1116958685198475305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1144488ef3107d 0x14426b847f06a2 0x256a022c00d0c56 0x128c02680450a12) (w 0x3344367404d8002 0x23ec026823e816f 0x31943d1404d8436 0xadc02588b48173)) (q (w 0x23ec44a868f003e 0x12e006804d0946 0x17c064c99d01d9 0x21740a1882101e2) (w 0x208444084e70726 0x10240a1851d10ba 0x12ac41d885d111a 0x21740258893094a))) (q (q (w 0x3241c940e3809a 0x206c0ac8d408193 0x4cc05989d312e2 0x16c0368f2f029e) (w 0xf341fc835d070e 0x22041788bd30192 0x21dc41d82691042 0x3cba07ec1430a5e)) (q (w 0x1a7a08ac05b0266 0x50c5e980c906ba 0x3f458687eb022a 0x129425588211102) (w 0x224c25787a31076 0x14bc43b885d0096 0x13447d889501c6 0x335c41d404b801a)))) (q (q (q (w 0x13442e804b01c7 0x13e427e83288097 0x12c251809e809b 0x27c0a98120813f) (w 0x12c2518f0309fe 0x3f60a980f8813f 0x18aa032c065013d 0x14dc512800f076e)) (q (w 0x120403281531a12 0x12e02584a3013e 0x20ea028c00d00a1 0x196446804b12a2) (w 0x19204fc2ad1129 0x2172032c85d0286 0x12fc007411f8172 0x74c4ee4121899e))) (q (q (w 0xb5438241238266 0x5343c04127859e 0x48c3f5412b9076 0xcc41708c6f0c0a) (w 0x340a7826913a6 0x1fac0f0893c8247 0x20c05984ad1006 0x53c091889f05e2)) (q (w 0x9a476e80c30256 0x3447d88950a5e 0x19608f806510ba 0x7e4bc8b89003d) (w 0x19603280e310b9 0xb5c02588cd1129 0x2ce03280971126 0xc74075800b0301))))) (q (q (q (q (w 0x13a41bd831f113e 0x29b41eb89570182 0x19a419d82b9012a 0x11f421b87a30166) (w 0x12c263800d00ca 0x224c3d182d7111a 0x1482005c065012e 0x11f447d889509fe)) (q (w 0x1e8a005c00b00ca 0x225427f85211ef2 0x11f441d807111f6 0x7f2005c00b00ca) (w 0x34307404b801a 0x2ce00682e0812b 0x98a060c00d13dd 0x3453e40e3801a))) (q (q (w 0x47e0068ba681d7 0x14d2091c00d0a4d 0x34604412b801a 0x4ce0068a0e825b) (w 0x20aa09cc00d0379 0x345864159801a 0xde006803682cb 0x8420bac00d1211)) (q (w 0x341f04181801a 0x68600684e48323 0x2e0a0d2c00d0aa1 0x3420941bb801a) (w 0x6fe006842e837b 0xe720e6c00d0399 0x3403f41cf801a 0x74e006830a80ff)))) (q (q (q (w 0x1e8a006c00d0875 0x224c07c81531366 0x2e032800b012e 0x11f4261804d0109) (w 0x21611e81d480cb 0x12a0eec1ad1c1d 0x24c0e141e18c16 0xac401940938332)) (q (w 0x70e00080128333 0x2a0f3c47f0015 0x7d666b81f3847e 0x6ca0fdc2b109e9) (w 0x142433b41b38002 0x7d40d981f283fb 0x19940fd41b38016 0x130c026815883eb))) (q (q (w 0x10dc0e180e715ca 0x56647d886081cf 0x13f402684c1001d 0x84647d87a6809b) (w 0x13402884c51366 0x21240ac82250016 0x2c0d981e701ce 0x79c33281fd03e6)) (q (w 0x136005800103e6 0x2c0d981c303e5 0x23d418e859080a3 0x40c984ff026a) (w 0x2c0f3804d00a2 0x75c51a81de809b 0x214c102886080a3 0x149400b810481cf)))))) (q (q (q (q (q (w 0x10dc07c81530056 0x39c42a401788fe 0x164c30b8001002e 0x13400581b312b6) (w 0x11fc541402b83e6 0x400b801281cf 0x13400581b301ce 0x2dea005c02b03e6)) (q (w 0x36d2009c3b1075a 0x2ac40d4017819a 0x30fc05c402b83d2 0x3c0c449809710ba) (w 0x26741b68352809b 0x367c0768393018e 0x2e62048511164a 0x6f4367860b0165))) (q (q (w 0x2e2073c66702a6 0x20ec44688811042 0x1e8a05cc00b109a 0x16e454c85df01ce) (w 0x29fc32a802b10d6 0x217428784070d9a 0x223446383010172 0xae26b88770cce)) (q (w 0x39a05cc4f31b2d 0x21743d181059b56 0xac25584b10026 0xae43b883b09ae) (w 0x11244ce8b250725 0x20ec44088211236 0x365a09ac00b109a 0x22044108ccb1a7a)))) (q (q (q (w 0x20ec09a800b109a 0x64e70584ea826b 0x4d41d484ab10ba 0x21dc0268f030056) (w 0x6f2015c00b109a 0x21740a986671b56 0x2e209ac4d70f46 0x208427181350026)) (q (w 0x20ec781884d1102 0xb5c166800b10ee 0x7da009c04d0056 0xc240a18bd319ae) (w 0xb3c13882a7118e 0xc2436f40b985aa 0x4d62598743118e 0x217409a83a90325))) (q (q (w 0xb3c16a80130172 0x2134440802b05ae 0x134005883b1e06 0x2c0f1401390ee) (w 0x2c231884c8057 0x4e00984890916 0x39c05582e910d5 0x1e8c2908dab09d6)) (q (w 0x1efa05cc8811366 0xac28b40ab8156 0x20ec446885d0812 0x2ac263402b8026) (w 0x2e472e89ad0186 0x134781888d0056 0x2132015c01310ee 0x41205cc00b0636))))) (q (q (q (q (w 0x36ac27540e79b6a 0x39c061812f077a 0x2e42628153193e 0xb3441d8f0309ae) (w 0x2e602682d70f46 0x41641d86130f01 0x3540da82670101 0x397408280c1095a)) (q (w 0x2060a98f0309f6 0x59c0418e75026d 0x3d41de84eb0602 0x327c0618129025e) (w 0x13140a9808101ce 0x223405c881910ba 0x4c43b883b1e06 0xac16b87a3059a))) (q (q (w 0x36ac7bf4013809a 0x20ec005884d06be 0x1534781801309ae 0x1532009c0130016) (w 0x4c4064402b89ae 0x14fc016404d89e6 0x21da040c5b7005b 0x2c42684e30a9a)) (q (w 0x2f4c05d8edc8173 0x20ec0a1882104e2 0x20ec4d280b90ac6 0x3cbc07840b98286) (w 0x4c262809d01ab 0x25c44989b30f46 0x3c2073c0b910ba 0x4c0738e5d022a)))) (q (q (q (w 0x26cc3d188fb112a 0x2e442e80971126 0x54c015810081cf 0x224c00589b30f46) (w 0x5043c08423012e 0x4c05c885d01ce 0x54781402b90ee 0x2e442e80130056)) (q (w 0x4b418981328057 0x21dc3d188950032 0x6d47ba89b311f6 0x224c009800b109a) (w 0x20ec05c885d012e 0x97c02540138056 0x59c18a89f88057 0x39e0f086d28173))) (q (q (w 0x384a07ac25f02cd 0x17207bc4ed01ee 0x176298853709f6 0x178a082c0971125) (w 0x4560ef855b04be 0x1e6c3d382f90f25 0x2614428412d8f42 0x4d66ee88548267)) (q (w 0x4de42d882f10c2 0x2c0998b990259 0x213a0c9c0130002 0x30a444741338266) (w 0x4c00084e10326 0x20fa0c9c00b0266 0x4b40c9889119aa 0x4c000800b0266))))))) (q (q (q (q (q (q (w 0x74632812c8327 0x6ce00980010016 0x6f641f8d4b1155 0x2c00e81b3026d) (w 0x64c09bc0130002 0x2c099812d0292 0x4ce09b80130002 0x218442080010269)) (q (w 0x2c099885b105e 0x198456741338026 0x1e6c09ac35f0d1e 0x4c005801d0002) (w 0x4de79e813318ca 0x20bc000813510a9 0x4c005801d026e 0x31cc42741338266))) (q (q (w 0x30c209ac00b1096 0x1f4c44741378812 0x4d609981350e32 0x50c00581370f29) (w 0x20b209ac1350f42 0x20f43c9800b1c9e 0x4ce66d8133026a 0x4cc28680351091)) (q (w 0x84201ac9b30026 0x4d624182b11226 0x1e6c09a8f750f25 0x4c00587950002) (w 0x213a01ac0350266 0x252c43d401d803a 0x20cc43c8409187e 0x72099c00110aa)))) (q (q (q (w 0x2d435a41359bba 0x20f427082f509a2 0x2d600e8135105e 0x7405a81bd10c1) (w 0x351c41e40b58266 0x4cc05a8c3f1092 0x2c009801d006a 0x4ce66b8832816b)) (q (w 0x223c1af8c3f12d5 0x2d443a883910b6 0x4c00e80350002 0x91428d40b58016) (w 0x2d404b809a826b 0x2fa4064409b8026 0x25445e984ab094a 0x26c42388090286))) (q (q (w 0x2104005882d0812 0x349c41940b58016 0x6dc009800110aa 0x3b5c41940c9816a) (w 0x2ca09bc00110aa 0x138c05a40b38626 0x2cc19841939a1a 0x53c13382b10666)) (q (w 0x64c20480a3107e 0x28e06480350026 0x13b41a4804d0549 0x203438b8b5304e2) (w 0xd7c23385b910ae 0x19840cc8853105e 0x32409b80a310c2 0x136009809b016a))))) (q (q (q (q (w 0x21d4051ca411149 0x2c42580130002 0x4a026c04d10b6 0x4ca059c00b124a) (w 0xe4a05ac0130002 0x9d462a83650772 0x377c0a18805106a 0x2cc04d80b51da6)) (q (w 0x3dd441740b5809a 0x2d4420800110aa 0x2d602680130016 0x13405a883710b5) (w 0x2d621f867e809b 0x193c58f80391a7d 0x54c158853713c2 0xac405a84c50906))) (q (q (w 0x4c01a804d0906 0x26c50d80b28073 0xf3c278409b8072 0x4419809b10f6) (w 0x1342418035098a 0xd601c8d210026 0x24da01cc6610331 0xd4005861707ba)) (q (w 0x1360f580508017 0xd140178cf303ad 0xd417d82690562 0x12f204dc8fb0026) (w 0x19846c080370c06 0x335c04d40379792 0x400888548167 0x2c7ba80350026)))) (q (q (q (w 0x17428540b58136 0x1e6c24184c502a6 0x21ec42a82711362 0x2cc05a84b711f6) (w 0x26c00980010016 0x47404d800b1eea 0x2e00980350c2e 0x19fa009c421001d)) (q (w 0xd661a864d1d2e 0x1e9a02ecd4f112d 0xc2bd409b858e 0x7dc4b440b382b2) (w 0x8d40018552816b 0x24c44bd8d828193 0x250c77580c8826f 0x154a064c1370812))) (q (q (w 0x8d409b80c90406 0xc16388910812 0x2ce0598159103e 0x2ca02fc05f070d) (w 0x3882059c15919ae 0x2ad2064c2490c32 0x127c333892b09ae 0x2c4638301000e)) (q (w 0x52461f8794826f 0x2c0038005026e 0x8dc021805e826f 0x368c06382a7034e) (w 0x4dc4278271118e 0x2c2048941000e 0x57202fc2810166 0x21f440e8e1b0296)))))) (q (q (q (q (q (w 0x223c05980071096 0x212c00281430016 0x2c059800700be 0x4de24f887880bf) (w 0x25420acc5550f49 0x17a0aec9b9145e 0x132c46a405f99ae 0x213c0058007187e)) (q (w 0x2c4a884a3000e 0x319462280b08327 0x10244a0835f07aa 0x207c059819312a2) (w 0x212a058c14300be 0x2cc00380b10fee 0x202411340b18016 0x1c0588d471096))) (q (q (w 0x17e005805f0166 0x9c46d18bd30175 0x1c420880d0163 0x10c23640bb8016) (w 0x231c06389690456 0x203405d81939b46 0x2c05980071082 0xfec4b140bb80be)) (q (w 0xd8474941a786b6 0x6ce03889631222 0xe4c23a80610dc5 0xc9c30481b30802) (w 0x3bc25185ad018e 0x1e5c6b581e50806 0x1c44068857002e 0x199c45788530a7e)))) (q (q (q (w 0x121440a885f10aa 0x210405d81a70cda 0x17c42d80b3000e 0x271c1a040618016) (w 0x315c3cf8c1b0862 0xd7c46381af08ca 0x210440a885f0177 0x216c42b880d000e)) (q (w 0x17c05980610016 0x186252874080bf 0x1e92059c0971819 0x17a0d9cd15093a) (w 0x25c42740b38166 0x399c16a80b4836f 0xd1c04840b59236 0x31c074845b1aea))) (q (q (w 0xc0c26280b50186 0xa9c3d384030612 0x4f413888fb118e 0x24dc00180db08fa) (w 0x2cc33a80b300be 0x2d647d88888123 0x10dc0d940918122 0x3a606180db88fa)) (q (w 0x3343d3847d1a2d 0x214407681b38186 0x10e40bd41bd83da 0x5a4184819500b6) (w 0x231c153840301de 0x158c336827111d6 0x1e14133817b8016 0x21440d981bd0282))))) (q (q (q (q (w 0x24402f80b303da 0x33406d81b68167 0x3ba06dc9b90186 0x36c09e81b701d2) (w 0x36e059805f00e2 0x7b442881b301dd 0x17c059807101b6 0x6da048c0b50122)) (q (w 0x3c8a059c00b000e 0x231c1538e6705aa 0x1c42382711236 0x2d66da800b067e) (w 0xf40df8377149d 0x6546ba850f04ce 0xa9c56287730612 0x20241388613118e))) (q (q (w 0x2f40058007108a 0x2d406780c70e16 0x211c404805f0166 0x2d60058091000e) (w 0x211c309841d02f5 0x36e00580b3000e 0xb343b981b50181 0x210c09d815b12e6)) (q (w 0x36c6ed89b9015a 0x211c02f866d0166 0x2d404880071012 0x1a141a140ad8016) (w 0x271c6678eeb0062 0x49c38289430dce 0x231c36d83090606 0x211c286827106c6)))) (q (q (q (w 0x2c05980071012 0x33406380b3017a 0x202405a80ad019e 0x17c0488007108e) (w 0x1460640318016 0xaa048c00b0062 0x1ff4259402b84aa 0xe341c888891656)) (q (w 0x36d46d140ad8b4e 0x15ac62c80ba8167 0x24405980b586be 0x160408040b38062) (w 0x2ee73583f70802 0x11d4399877d0709 0x2c206dc21f017b 0xfec1c340b18326))) (q (q (w 0x3a62058d9706b6 0xc82080cc590161 0x2f434384010b7e 0x36e0d3807101b6) (w 0x316406380cf1ad6 0x24447d81011112 0x1ca093c0310166 0x2a94479815b8912)) (q (w 0x266c4f8840b059e 0x49c54c81710b72 0x33c0808071034e 0x24447d888918b2) (w 0x24405a80b30062 0x368c01840918062 0xc404889291b6a 0x2c1a680b08167)))))))) (q (q (q (q (q (q (q (w 0xc0412c81ba8163 0x2c33688c7036a 0x3340ac812782a2 0x2cc05881d90f06) (w 0x1422e813700be 0x244494800b0062 0x10343bd40b18062 0x40401840b39632)) (q (w 0x1e6c0ec876482a3 0x2ec06d41718016 0x2cc0b881531ad6 0x69c0388b690d76) (w 0x36d406380cd019e 0x24401880b102a2 0x2e0423140bb80be 0x2b1c54c80db0862))) (q (q (w 0x19b40da80c1059a 0x33c0058b690d76 0x2ec0aa8db5018e 0x24400280b102a2) (w 0x24602f80310016 0xc404880b50161 0x2c00382a28063 0x2f4a058c0310123)) (q (w 0x10c6ba84670262 0x207446389690456 0x212c6d180c7019e 0xed2021c0310162) (w 0x40c4ce83270ea6 0x223c05acdb50f1a 0x207443e800b000a 0xc4058884b0086)))) (q (q (q (w 0xc4048884a8087 0x23cc2b98a7a8123 0x21fc3e182090bea 0x2c619f835f07a6) (w 0x191c1938ccf0729 0xe2442c8d97017a 0x1ccc1c980cf019a 0xf4c43f87c30162)) (q (w 0x2242058cd3506be 0x1444780b11252 0x207402f850d0122 0x2c021803110fa) (w 0x18fc66c86cc8063 0x15ec43040438d02 0x210202fc00b000e 0x17e001805f0af6))) (q (q (w 0x6dc0038011112d 0xc447d805f0016 0x21ec00388448023 0x225c003884e80bf) (w 0x2c66a780108123 0x231c1f483011209 0x17f433384730177 0x225c005845d026e)) (q (w 0xc400880050162 0xd6452e40118016 0xd1c0e0896f032a 0x173c61c8d1b02d2) (w 0xe0466140b180e2 0xc400380b110de 0x4447d809100be 0x5bc42840bd8016))))) (q (q (q (q (w 0x2c47d8091017a 0x28b420188a0817b 0x117435d8b690c2e 0x2f400880050062) (w 0x1eac00840c18016 0x4600580bd000a 0x19b446383010031 0x225c008885f0016)) (q (w 0x117400281370182 0x460058031017a 0x36d44ce87470159 0x2b65b4878d016a) (w 0x71c00388890115 0x22e00580030c2e 0x1e9c04580fd10c1 0x185c0e380071366))) (q (q (w 0x2d666b808b8016 0x218400b80fd0f4d 0x71c003808b016a 0x440188617002f) (w 0x2182045c00b11f6 0x3c205ac841000e 0x229427181431d8e 0x306080808a817b)) (q (w 0x2ee2fe86670175 0x2a1c23383a91829 0x2742ac84d7001e 0x1e6c28584c50976) (w 0x35ac438887b10aa 0x2f430b80ac819b 0x19d417380ba815b 0x3c409d80cd015a)))) (q (q (q (w 0xc466580bd0806 0x1c45b488fb0022 0x3b72008c08b0182 0x1c04b88610702) (w 0x185c47d8091038e 0x2852045c00b0062 0x23ec00b40ad84e2 0x2c01886170116)) (q (w 0x211c0038888802f 0x2ee002885e8117 0x15cc218873b00d1 0x6bc23288ab13ce) (w 0x278c69a835f118e 0xc400b8c590c2e 0x133425e40118022 0xfcc0d8850e802f))) (q (q (w 0x1a60db88408063 0x1a4003809710c1 0x1c44840c18122 0xb1c41740cd9096) (w 0x1c41f40cf812e 0x20b4003852a81b7 0x1407ec0110016 0x874423400b8016)) (q (w 0x40e04b882e8203 0x20f209bc00500d1 0x20b2005c00b0022 0x1c3ca40db81b6) (w 0x20d408341518f4e 0x3f4005801102df 0x5ee2558af282e3 0x64e62c8e2d1b45)))))) (q (q (q (q (q (w 0x23a40a08d070da9 0x11c20a0c0ed01de 0x3004667856906ca 0x316441a883f0f12) (w 0x31c0d782710042 0xc2423781930282 0x231c6e382a70042 0x23ec665827118b2)) (q (w 0x18fc66c8c6e818f 0x2b413483bf037e 0x9c441a883f0f26 0x20bc463830118b2) (w 0xc2423781930282 0x231c6e382a70042 0x31c41c827118b2 0x4407e8ccb11f6))) (q (q (w 0x1dc2010c1710016 0x332c5018793024e 0x20ba010c0210022 0x3f40108835020e) (w 0x1654005c0110016 0x8ec784804b0023 0x14fc3c782390356 0x6a010c00b0cd6)) (q (w 0x77c02483ed0972 0x1104134881103ae 0x1260058253030a 0x12444785c30121) (w 0x2344521801a815b 0x15c41e08bd9022a 0x14fc230802d030e 0x2c12981850cd6)))) (q (q (q (w 0x31c0568878818f 0x1e92056c84f0092 0x217c09280fd9a4a 0x213c41e8071058e) (w 0x24600580ad0122 0x20f425b819100b9 0x2c048845d01c2 0x11743d580e080bb)) (q (w 0x13aa056c00b0122 0x45626284ad0172 0x3494005815909b6 0x353c44b80ad10be) (w 0x3c406187830276 0x12dc0388db500de 0x23c02e888f107a 0x19b4048845d01c2))) (q (q (w 0x114414f405d8016 0x2960d480a48123 0x17400280cf01b5 0x2c04886b6815b) (w 0xf24329865b0482 0x6142e78441195e 0x3bf404d40918016 0x94c38482a10186)) (q (w 0x2c00381850482 0x216c2e188548137 0x6b452181da819f 0x6c067812788c2) (w 0xd9c33182a101be 0x6141208253089e 0x24404d80970016 0xbf40a8409180ba))))) (q (q (q (q (w 0x90412987090542 0x17400280910182 0xa7a048c00b030a 0x37417584250cba) (w 0xbf43ca409b8016 0x90412987090542 0x61402e8005026e 0x2b2048c00b0122)) (q (w 0x1ea2067c09119ae 0x28f447886b90ca6 0x173c33781690482 0x19405888550016) (w 0x17404880ad019e 0x2ba430e807a80cb 0x2dec186828d01de 0x49447c885b068e))) (q (q (w 0x2c600580710212 0x17405880971389 0x33c04880ad00e2 0x1406780c100ca) (w 0x33c034406580ba 0x17602e800500ca 0x230a032c00b03a5 0x5243d284db01ba)) (q (w 0x10dc4ae8987134a 0x19940fd883d1092 0x2c02e889308fe 0x2b623f81f48123) (w 0x27a058c0df0515 0x19444688770a72 0x2c0c28241015a 0xa8406f8823024e)))) (q (q (q (w 0x94c22783670cc6 0x614048805d0482 0x2172032c00b015a 0x1740568065012e) (w 0x3d3c3d140658122 0x217441d80710b6a 0x244032800b012e 0x2574558406580ba)) (q (w 0x1e8a032c00b00ca 0x94c04d82a105fa 0x25c42e8241030a 0x21742428cd70016) (w 0x174449883b012e 0x16c0ed405d80ca 0x2464d08387032a 0xe44478c25112d))) (q (q (w 0x2124032801d0092 0xe602e800110f2 0xe402e87ab1091 0x10fc00480348073) (w 0x257401a40498016 0xe2a01ac00b0b26 0x2c08c8dd50526 0x6041f780168137)) (q (w 0x164c64c82db006e 0x1bfa01bc6610b9e 0x20bc3c980d30946 0x24ac43a409f8016) (w 0x138409681490132 0x1c2404f830f0d76 0x4004843f0092 0x17404d8065003a))))))) (q (q (q (q (q (q (w 0x20ca04cc00b0072 0x26c41780011842 0x27c66b830e813f 0x740008099006a) (w 0xe402e809b00ca 0x12401b8e38806b 0x3a4400b40378002 0x20fc33084c90272)) (q (w 0x102404840178016 0x2421f89071122 0xd7c01b8f75030a 0xe401a80170016) (w 0xde02e8065003a 0x19847ba80090065 0x5c04d803710c2 0x19400e8039006a))) (q (q (w 0x66200ec00b00ba 0x746c2885519ae 0xe404d8035002e 0x1e200bc05d0002) (w 0x75c02881df02aa 0x110413480f91022 0x2c12981850042 0x14cc4a68630803b)) (q (w 0x29ec2f3889b09ae 0xb42bf855c8067 0x61400b869d08c2 0x95404a40358016) (w 0x3594247866303aa 0xaa201bc00b00aa 0x268a01cc8831452 0x452024c00b0316)))) (q (q (q (w 0x340aa80dd041e 0x65c16e40558016 0x46a02ec2a9054a 0x1cc402e83030612) (w 0x3da02ec0030726 0x20ba032c4310952 0x1e600b80db115a 0x2460cf80d70539)) (q (w 0x94c1348d5503ad 0x614163885b0882 0x94c0c640998016 0x77c3f681508137) (w 0x1e141358253031a 0x2d403c8007029a 0x61404c80cd0882 0x26604c81c70016))) (q (q (w 0x17a4182814d0929 0x85430b881f1166 0x1e6a04fc6830812 0x31c056c00b0136) (w 0x1a742048c5f013e 0x2c30b8017030a 0x7b40638854813f 0x185c00b869d013e)) (q (w 0x26c3ca409f80f2 0x27c420840918be 0x1e404c8017030a 0x2c04d409f8016) (w 0x102462f81510137 0x1e404c809f016a 0x1e60058017030a 0x26603c816f002d))))) (q (q (q (q (w 0x3bc15380c312fd 0x77c0eb805b032a 0x94c0c2844104d2 0x3146c4409f8016) (w 0x32c70d814b17a6 0x21f43d081491dfa 0x136404c809b013e 0x1e400b81850006)) (q (w 0x27c42d40998016 0x133c2f140998132 0x1a7406e81cb0cb2 0x33e005865b002e) (w 0x2c0c2809b0f25 0x3143e0881681a7 0x3bf406580f11b82 0x1a740a484af0aae))) (q (q (w 0x34c07bc00b0006 0x26403c80bd002e 0x6547b9885481a7 0x1dc0ef81d508c2) (w 0x1e5c7b4877504ce 0x20bc129809b0082 0x1e404c861701a6 0x1060058185002e)) (q (w 0x1de41c801d1059 0x13bc2b487c30741 0xa3436b861309ee 0x2c203cc003113a) (w 0x1e443a40998016 0x74448887d018e 0x150c03b8025000e 0x10428680170d3a)))) (q (q (q (w 0x1de04f8838804b 0x2c600581cd0531 0x278c6d4808110e9 0x2060058185002e) (w 0xb3404081751121 0x3da43bf81550162 0x27c129809b0f42 0x1040c2802500ee)) (q (w 0x7b441940258016 0x1a7441680db018e 0x5a03bc617002e 0x31c3ca408183da) (w 0x2c600b869d0f36 0x29d45748bd31ae9 0xc3409e86d7137a 0x20405880d38006))) (q (q (w 0x1dc30b80170d06 0x1de00581850136 0x9bc12a8529054d 0x30c150829d012a) (w 0x4f469280ed00b6 0x544040c00b04a6 0x2c0c2809b00ee 0x212058cd4f00ef)) (q (w 0x25418986cb04aa 0x16c15088f712a6 0x51c07680f10186 0x26c00687930ee2) (w 0x216005883f04a6 0x17ac6f38d970415 0x315c66285730862 0xa54532856b13ce)))))) (q (q (q (q (q (w 0x73a084c00306be 0xe3c0f7821304a6 0x15c41e0844f0bc6 0x14fc230802d006a) (w 0xb60c280170d3a 0x2b201ac00b0c2e 0x19c69240ad8212 0x15ac62b8cc50862)) (q (w 0xc1af8d3514ca 0x1de4129800c80cf 0x2b47b4806710f6 0x1dc0588085006a) (w 0x150c020850d004a 0x960058185002e 0x9442e88ad002d 0x9a402680ea806b))) (q (q (w 0x225433487eb04a6 0x11040b08021006a 0x2c0128185111a 0x26c62f87a28043) (w 0x5c42e80210812 0x2c012883b030a 0x2134446801d0043 0x7b444a401d804a)) (q (w 0x94c06388770586 0x2134010801d0c2e 0x2c01280170d3a 0x860058090803b) (w 0x20440ef8e3b03ad 0x94c010844104d2 0x225201ac00b030a 0x153418085e719ce)))) (q (q (q (w 0xd7c44189e71bae 0x10622e883b10ee 0x2234020800b0059 0x76012801d006a) (w 0x20b2012c1250f35 0x2c3c9882f024a 0x34cc280836a805b 0x1cac36d84331a86)) (q (w 0x17f42b340358006 0x1062c388610cce 0x296c10583af074d 0x1362578c5f15ce) (w 0x19e06d82c70059 0x1363418b2f0099 0x2d245018d630ee1 0x19c026882f08fa))) (q (q (w 0xc2a187f30472 0x5c41c882d01b6 0x13409e8066809b 0x15b41008442809b) (w 0x6743378bff0126 0x215c03c406780e2 0x13400b854310aa 0x5f4392834e80ef)) (q (w 0x2845bd80290c6a 0x6743378bff00ce 0x246005868300e2 0x1dc04880251089) (w 0x5c02689a5058e 0x153a012c00b0a86 0x94045805f033a 0x2152012c04d00e2))))) (q (q (q (q (w 0x2d203bc84501f2 0x1dc03381c701f2 0x4ec0128149028e 0x132012c04d134a) (w 0x5ac00d4067934a 0x4a400880fb0096 0x374107812104f2 0x14fc2c380490f1e)) (q (w 0x46005866b0472 0x1de00880f90f2d 0xc345018a1f0065 0x5c16380771082) (w 0xce09e813b0b0e 0x71c008813d02a1 0x94033813b0066 0x49409e87a08023))) (q (q (w 0x269400582c710b6 0x13400880cd1096 0x963f980da8023 0x2b0c1b988070035) (w 0x11f44fe80991692 0x10dc33582c7105e 0x74416800b004a 0x16a4248402581b6)) (q (w 0x2ba403d827709de 0xa9444e828d01de 0x324001830d027a 0x242c4d2800b0d06) (w 0xce0388683043e 0x740088025002e 0x15740678560809b 0x317c1a387a700cf)))) (q (q (q (w 0x185c00b8409154e 0x34940a84077805e 0x22e05a812500f7 0x1c430b847700ee) (w 0x740088025000e 0x2c7203bc00b009a 0x157c25185b716ba 0x187c1a387a70896)) (q (w 0x5c2048aa718be 0x22c005802f00e2 0x4400380770a7e 0x13400e802500e2) (w 0x19c0a840778016 0x10245538c5f068e 0xcba033c617002e 0x37410784c50172))) (q (q (w 0x22e005800d02aa 0x91c03380b500f6 0x17c3378bff02d2 0x2144038861708ee) (w 0x1bc03b8773009a 0x17e00e8011004a 0x12141a3814302b9 0x19e038850d154e)) (q (w 0x19c05a805500f5 0x1dc428877300be 0x94038806f009a 0x4600e80110c2e) (w 0x966cb86351c45 0x1db2026cd4f0021 0x6745c9810b19d2 0x20e441f81911066))))))))) (q (q (q (q (q (q (q (q (w 0x13405e805f88ba 0x3fa033c011003a 0x9f42858c7d0b1e 0x4ec061879b098a) (w 0x21d442a807101e2 0x1c443d8d250016 0x83c08f841680df 0xc401787a705ca)) (q (w 0x4ec061845d0082 0x221c04440318016 0x22443d0885b04fa 0x4ec06180030062) (w 0x36d4037807101e2 0x3494005805f1eea 0x7402f807100ce 0x6e2018c04d0022))) (q (q (w 0x138c76e8b2d14ea 0x10600580030286 0x5c00880f7003a 0x2c3b5405f8062) (w 0x1db46a182a911d2 0x19e001819d0e2e 0x1e4c02a8a030ee1 0x19c419882f107e)) (q (w 0x12c4640406f8c2e 0x35ac25a8dbd0672 0x17b413b8365027a 0x42c2b68d43054e) (w 0x1de001819d1da6 0xb640b380430d4d 0x162c33381ff0b82 0xd44198835107e)))) (q (q (q (w 0x1dc09e8b2d096a 0x4402f801700de 0x10e00e8031009a 0x11d425185bf1639) (w 0xd1c013845b0492 0x2a9c242861f067a 0x136407b84090f8e 0x185c22e80030a1a)) (q (w 0x30c0d38f7500e2 0x119a013c00b1b6a 0xe4098876d1452 0x95c162800f0c12) (w 0x1e5c24286670a7e 0x13422e886110aa 0x30c03880f11eea 0xc402180271b6a))) (q (q (w 0x150c00b801d0022 0x9f413d80e28073 0x1e6c43d850b0116 0x82c02e405f8016) (w 0x176001821f004a 0x18fc45f813108c5 0x1e7402a888880df 0x17c037805d0166)) (q (w 0x69c7ba86171ad6 0x3c409d8db50186 0x13401c801700e2 0x440188043004e) (w 0xe62a18017003a 0x2a8c37a872d02f9 0x44c5768b2b0076 0x3c401c80c50196))))) (q (q (q (q (w 0x10c038878d1b6a 0x5c2a180110062 0x46005801d0006 0x494018ccd710b9) (w 0x20ec00e800b0f46 0x4441d8f1d0022 0xe6008884d003a 0x4441d8cd70039)) (q (w 0x126c2ff800e8087 0x9b4211809d0c72 0x54c07f812f011a 0x1e3c2c38049041e) (w 0xe47ba88770a7e 0x2ac262883b003a 0x374008804310ba 0x353c01c400f8016))) (q (q (w 0xb0412781c88093 0x15464f87810852 0x12444a86671cba 0x1314055800f111a) (w 0x21dc06e804310ba 0x20ec00e80391eea 0x72007c00b0022 0x4f4008883b134a)) (q (w 0x3e008800f0f46 0x41a006c00b0019 0x34943d140118f3a 0xe633281f8803b) (w 0xe2021c00b0505 0x71a01cc00f08fe 0x27c01c8845177a 0xe600780010c2e)))) (q (q (q (w 0xacc04a8255039d 0x204400d80a70592 0x614004843f0042 0x20fa004c00b001e) (w 0x20cc141819d0dae 0x86005847f0002 0x3744ae8d4d0f65 0x126005847f086e)) (q (w 0x2ef442a89a51416 0x231400780210002 0x43a026c00b001e 0x15dc0af849302e6) (w 0x1a7428680450092 0x3c23f8021086e 0x2182010c04d002e 0x3a022c00b0506))) (q (q (w 0x112024c00b118a 0xe402680490042 0x86007847f0012 0x5c14181ed10a1) (w 0x3c00088451096 0x9ec0d040498016 0x83c0c4857909be 0x3c4ae80dd0f66)) (q (w 0x23b44e0804d8016 0x120c42081ed10a2 0x211442580490a8e 0x400b80390042) (w 0x3dd442a4021801e 0x13472787928073 0x3dd46108e390cc2 0x840078001002e)))))) (q (q (q (q (q (w 0x400481330012 0x286c41f4049801e 0x257441784831226 0x8400780171eea) (w 0x2600580490012 0x257424189131c01 0x4024800910aa 0x260058021001e)) (q (w 0xa72007c00b0531 0x2c14d40178016 0x126005895c8043 0xa7a026c00b05bd) (w 0x2c15040558016 0x17e00580dc80bb 0x37a037c00b01ad 0x2c0cf40778016))) (q (q (w 0x226005817880f7 0xa5a045c00b04f5 0x2c120408d8016 0x24e00580948123) (w 0x109a04ac00b06cd 0x2c22540998016 0x27e0058456813b 0x1322050c00b0941)) (q (w 0x2c37740a78016 0x2b600589008157 0x4aa058c00b0245 0x2c2c440b98016) (w 0x326005832c818f 0x492065c00b0ce5 0x2c58e40cd8016 0x35e005813e819f)))) (q (q (q (w 0xbfa06ec00b11a1 0x2c40b40df8016 0x3ae00588f681c7 0x23a07dc00b0f65) (w 0x2c1f6408f8016 0x42600582ee81ff 0x83a085c00b0e11 0x2c0ba410f8016)) (q (w 0x456005893a8227 0x34208cc00b12a5 0x2c1c140d18016 0x47e00582528237) (w 0x137a090c00b0511 0x2c0c141238016 0x49e005817e824b 0x432070c00b01c1))) (q (q (w 0x2c0e7410d8016 0x36600580d88257 0x2132005c00b0b1d 0x43c010412d9f22) (w 0x4e642488928267 0x2132081c1031079 0x2d442e413f8a0e 0x69407a83328283)) (q (w 0x4a07ac10f02a6 0x6a009c0a90836 0x5a037c06f00ee 0x75200bc077024a) (w 0x52e08f825f024e 0x43604882690219 0x6c0aec12500b9 0x6c03b815c82bf))))) (q (q (q (q (w 0x57606e815e80ef 0x3b413780c30241 0x42c3cb813d18d6 0x17c099410b823e) (w 0x4ce5ea87328243 0xfc53a86db105e 0x4843cb8d25027a 0x13dc277826f0c8a)) (q (w 0x227463586d715d2 0x215c406811f061a 0x1da01fc00910a6 0xfc42f407781ba) (w 0x2b401fc2c70216 0x2ac07740dd8012 0x20bc0388da11a4a 0x1b5c57486450336))) (q (q (w 0x214c406830d18d6 0xfe01f80dd0012 0x224a055c0090159 0x353c01f408f811e) (w 0x49432e8b8c807f 0x47c04d805f0242 0x29d401a40dd8012 0x25c01f4035965a)) (q (w 0x20c2085c00910da 0x219401f850d00f2 0x2b4a03cc0090216 0x11f40508b9709ae) (w 0x19ac004803f086e 0x24421807910c6 0x15f447940799a9e 0x10dc0508b968217)))) (q (q (q (w 0xd1c06f415f8012 0x1c437089d70dea 0x3c457486450186 0xc3463580ed14ea) (w 0x2f4c01f847d0006 0x40c01f80f90276 0x37e03c803f0a1a 0x9dc55e810b0bed)) (q (w 0x13dc277822f0c8a 0x227436b8c6b0b52 0x1a0c03c8003051a 0x2fe00180be80f3) (w 0x40a06fc07901bd 0x1e403440f98a1a 0x37e06f803f0a1a 0xfc04b8079111d))) (q (q (w 0x33401f407981be 0x6c046803681bf 0x2e5c3288017171a 0x6e00480a1086e) (w 0x23a011c1690045 0x11742868037826e 0x1e66a780788217 0x27a09bc0970271)) (q (w 0x85c0c741618cba 0x197402ac0d900aa 0x17c087812f013e 0x154097409f898a) (w 0x27a02ac00900be 0x4da04fc00902a6 0x48206cc50d0216 0x2408784c502c2))))))) (q (q (q (q (q (q (w 0x2404b886c8217 0x5ae2e18078826f 0x11f400d80ff02b9 0xa46ba803d023e) (w 0x13bc6b385bb0a92 0x17bc322827709ae 0x1b5c5698ae90be2 0xc186828d18d6)) (q (w 0xfc04b813700f2 0x6e01f816b036e 0x3e4066807101f9 0xfc00d8097036e) (w 0x20c406987988037 0x2403c803f019a 0xf60b5801b0d06 0x21c465d80cd0f35))) (q (q (w 0xfd204bc079007e 0x11f40508b9709ae 0x1aec65d80df086e 0x1e404b866b007e) (w 0x6c001816b007a 0xd1c0d140978012 0x128c01f80970ade 0x6c01e85b914b6)) (q (w 0xcc418403d80f2 0xf4004801b00f2 0x5b412681c48067 0x944e5889b01ae) (w 0xfc286802d00e2 0x1a0c2dc8d9b1636 0xcc0018cbb1856 0x9603c801b007a)))) (q (q (q (w 0x9601285a90519 0xb60a9811f0215 0x54c016816100a9 0x128c1668cbb0f2a) (w 0x202401f8a5b1b52 0x9442185b9108e 0x353c004801b00f2 0x9606280e28037)) (q (w 0x1e9a016c34717c9 0x6c017809b0102 0xf624280dc8067 0x71c002816f01c1) (w 0x20ec00d8033000e 0x1e6003882c807f 0x219408340818066 0xeac06540978012))) (q (q (w 0x26c02f865d02d2 0x42066c11f0242 0xa4044401181ee 0x111401d8aa50dee) (w 0xa60a484af0ce2 0x38404b80cd0021 0xcc0038081000a 0x16e40144011807e)) (q (w 0x46008883a8053 0xcc00380bd038d 0x49c0d0403b8036 0x43c04d8657007f) (w 0x1faa040c11f0242 0x350449e8013010e 0x52c02b8053009e 0x1dc14780750096))))) (q (q (q (q (w 0x150408a8269023e 0x10dc01986690a5e 0x6a402c40138012 0x1bc234846b00ea) (w 0x2f5c3fc87cb08a6 0x1fac00b842100fe 0x181415581650cae 0x55c0098093009a)) (q (w 0x19a42a081150102 0x2c421b801f0a5e 0x4e004811f0066 0x1da00bc0b90219) (w 0x7bc02681270256 0x351c43b847319ea 0x9a4009884d002e 0xcc01d888d023e))) (q (q (w 0x2a9a009c0090a1a 0x23a00bc34b0a26 0x147c25184af014e 0x6c00381510292) (w 0x33c389817a803f 0x2d1c03983db04a2 0x24fc00b86210452 0x1e643ce85b9029a)) (q (w 0x7c00280e101ee 0x1c08f848501ba 0x102428680030066 0x5e00480110026) (w 0xd5c45183991afd 0x59c251853d013a 0x49c092814312a2 0x26c02f807b0116)))) (q (q (q (w 0x47c0198121021e 0x11c571401f8012 0x224c0488109014e 0x1e8c6398009086e) (w 0x47c30b8033003e 0x166c19281dc803f 0x25409580e502ae 0x343c0f7825f024e)) (q (w 0x2b8c03b80990646 0x224c048868f0236 0x28406e811f0066 0x1e8c6398009090a) (w 0x5c00f848501ba 0x143400880130c2e 0x21439380228023 0x18c3e080c50dc6))) (q (q (w 0x20cc3c987711c12 0x4ec0a9815501e2 0x2c44178831002a 0x440018839023e) (w 0x6c0198007038e 0x3d401e40138012 0x215200bc11f0066 0x218a00fc2ed1252)) (q (w 0x142a011c0091252 0x7c00680151252 0xcc08f8007038e 0x3da43bf40158036) (w 0x5442d87a1001a 0x1c009811f002e 0x352009c0110066 0x47c058800d0276)))))) (q (q (q (q (q (w 0xcc009888d10ba 0x33442940138022 0x1c61f80f501c2 0x56004811f0066) (w 0x32c75e8117040d 0x3b43e080c3018a 0x2ec429861701e2 0x4f400d8009016a)) (q (w 0x4c00a811f0f2e 0x36403440178022 0xee0048830803f 0x5da01ec6851385) (w 0x2a946a88b570f82 0x51c0b480f101da 0x16e43c98771010a 0x47c00680790076))) (q (q (w 0x5400b801f0036 0x1c0098011023e 0x191409940178066 0x1bf4039860d09e6) (w 0x2fc53a80c506da 0x38240328d2517a6 0x3a200fcced027a 0x28c4036834b02b6)) (q (w 0x210400681f0808f 0x3da43bb404b800e 0x244298799001a 0x13e168888a809b) (w 0x11c5a3824b019d 0x1e74006876514d2 0x7a023c5b90f2e 0x2cc00f405390ae)))) (q (q (q (w 0x47c0238053001a 0x5401b804b009a 0xcc0038017023e 0x5600980110006) (w 0x20ea00bc4a90079 0x19a40af401f802a 0x313201bc47d09fe 0x1ca01ec06d081a)) (q (w 0x90c0628e6b09e6 0x22040328a310696 0x1e04435806d081a 0x7c01b884d0012) (w 0x3408280f50f46 0x4c00a885d023e 0x3601980030022 0x1ba008c06d12bd))) (q (q (w 0x46402881d70352 0x417d80f304d2 0x31a009c00d0562 0x3c33d844d0cae) (w 0x225c048809900ba 0x24017800d0562 0x4c4488ce10036 0xbc07d87a70292)) (q (w 0x218441f801b001a 0x1134068400f8036 0x10c33082b1014e 0x202009c009001a) (w 0x198415881210116 0x22c01f4015801a 0xac4010805d0246 0x346200fc00d0cc2))))) (q (q (q (q (w 0x71a010c00d1662 0x21d442d8ab10146 0x3c15883450002 0x1e62017c01b001a) (w 0x21b4418885318e6 0x2400780150026 0x20f40148792807f 0xc417882d106a)) (q (w 0x4c00682b11562 0xa601f800f002a 0x29c40b381950295 0x16c01580478656) (w 0x7c2238387022a 0xd7c02186610a82 0x2ac4427800110f2 0x24009800d0562))) (q (q (w 0xd7c4d484588057 0x2941c340438caa 0x34158806f011a 0x42025c09304aa) (w 0x338c05b401186be 0xf1c00887830152 0x10c0e884d5028a 0x8434a804b01d6)) (q (w 0xac049831304aa 0x4427887906be 0xac455880c9068a 0x102400a8013001a) (w 0x46007803f0052 0xac45588d471381 0x1e6a015c015001a 0x4008802b18e6)))) (q (q (q (w 0xa40078015001a 0x340c18c80208023 0xe241c3402b803e 0xac4558884106be) (w 0x10e006800110aa 0xd7c00f802d0055 0x3415880468057 0x24c04682ae805b)) (q (w 0xb60378075005a 0x1dd413381130056 0x134c3998043081a 0x2104000885510ae) (w 0x128c2dc82b11562 0x543cb84b10952 0x4c006866d0272 0x1a043554015801e))) (q (q (w 0x7c16683190042 0x1dd41338113005a 0xd7c2dc8015007a 0x4442a88410272) (w 0x2ac4009803f0052 0x3c158866d0002 0x3e0178003001a 0x3c1588c530065)) (q (w 0x1f4106400d801a 0x171c0b682d9168e 0x6c41f400f815e 0x22945ad81348023) (w 0x4e442814309c6 0x20f200ac0ab0019 0x1c3e780db020e 0x6c41788350022)))))))) (q (q (q (q (q (w 0x4408e883a8023 0x108c136800e8023 0x29d43b8805b0b16 0x4f45018d25006a) (w 0x2400688351062 0x3c0aa8770801f 0x27c06d87931406 0x143408e81031076)) (q (w 0x6c00688390022 0x3400d83e6801f 0xbb401c4011801e 0x1c0e3800d017a) (w 0x2f400a40078036 0x11fc7ba81c6802b 0x2174176804510aa 0x440078007002a))) (q (q (w 0x2b2003c00d0036 0x46004800d1eea 0x3c0038cd710b5 0x1246294007801a) (w 0x27c78e87a6802b 0x1c007800d0036 0x34697879a803f 0x1c4011809f1a4a)) (q (w 0x15d400c4021801a 0x21da00cc0210cda 0x560068015025a 0x54000809f0039) (w 0x1c401b81c70032 0x3c00f801b001a 0x14244e74015800e 0x3400480010cc2)))) (q (q (q (w 0x27c78e87a08033 0x340078007002a 0x2184008887a800f 0x2b40a0400f8036) (w 0x5600680090036 0x6c00080191c71 0xc0094019801a 0x2cb4012401389b2)) (q (w 0x52477e84b50aae 0x40400280bb0026 0x5422e8003000e 0x4e41d8005801a) (w 0xc444816310c1 0x214a00ec01b002a 0x54001886502c6 0x104006401f8012))) (q (q (w 0x8e501800c8043 0x39643148b510821 0x59c07340258b72 0x20c32b808b0016) (w 0x128c094812f00aa 0x941268249019e 0x8c3ba814f1ad6 0x17c08788550cce)) (q (w 0x8442b879700ce 0x7c2dc80150006 0x340098007003a 0x34035848c8017) (w 0xd45f68024803b 0x16e4027813d002e 0x215c00bc00d003a 0xc00f800b01ee))))) (q (q (q (q (w 0x2e00a8013000e 0x4e0068027000d 0x4c2dc840b11b1 0x10244b087c706be) (w 0xc038861700c2 0x6c0068007034e 0x4440988d988027 0x30c59b854500e6)) (q (w 0x16e43c680ef01e2 0x14009885310ae 0x11742428071000e 0x24006800b002a) (w 0x16006800b0062 0x27c0ac8f1d0205 0x1428680c108ba 0x36a005c01b001a))) (q (q (w 0x27c0a88f1d0036 0x4e00d800d000a 0x34002809f0f25 0x5441a8016802b) (w 0xc002850d0076 0xe009800b000e 0x24006809f0f31 0x36640988072802b)) (q (w 0x1e346da80f1166e 0x542dc809f0f3a 0x1c0018071000a 0x349400680130016) (w 0xe006800300e2 0x27c3d18f1d0019 0x3400180051076 0xc05680448007)))) (q (q (w 0x1600d8009001a 0x151c4208011027d 0xc336800508fe 0x2e28480c8800b) (w 0x12447689e10009 0x20fa002c01b0006 0x6c0018001001e 0x1c30b800a801f)) (q (w 0x3400480030002 0x400c800e8003 0x1400180070c2e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h52 h58 h59 h64 h79 h96 h100 h106 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4048,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1077 21),Z2023,Z2839⟩,⟨⟨Z284,Z4156,Z284,Z284⟩,(R Z1282 u91 91),Z2255,Z3105⟩,⟨(R (R Z666 u69 69) u79 79),Z1553,Z2416,Z3517⟩,⟨Z922,Z1831,Z2644,Z3915⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4097,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,Z2053,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z373,(R Z1340 u122 122),Z2325,Z3168⟩,⟨Z706,(R u96 Z1643 96),Z2462,Z3633⟩,⟨(R u27 Z953 27),(R u101 Z1896 101),(R Z2698 u100 100),Z3957⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨(R u65 Z449 65),(R u85 Z1481 85),(R u106 Z2366 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u101 (R u65 Z1698 65) 101),Z2537,Z3703⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2768,Z4008⟩⟩,⟨⟨⟨Z151,Z4140,Z151,Z151⟩,Z1221,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3026 121)⟩,⟨(R Z506 u76 76),(R u96 Z1529 96),Z2388,Z3325⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,(R Z2593 u122 122),Z3866⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),Z2802,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2028,Z2849⟩,⟨⟨Z290,Z4160,Z290,Z290⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨Z671,(R u27 (R u15 Z1570 15) 27),(R Z2432 u79 79),Z3524⟩,⟨Z927,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2675,Z3942⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R Z2060 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z402,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2339,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z720,(R u96 Z1653 96),Z2468,Z3644⟩,⟨Z968,Z1905,(R u37 (R u21 Z2716 21) 37),Z3982⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u106 Z2148 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z465,(R u85 Z1493 85),Z2370,(R Z3258 u128 128)⟩,⟨(R u12 Z790 12),Z1724,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩,⟨Z1020,(R u101 Z1941 101),Z2776,Z4014⟩⟩,⟨⟨⟨Z157,Z4144,Z157,Z157⟩,(R u96 Z1226 96),Z2201,(R u121 Z3037 121)⟩,⟨(R u12 Z576 12),Z1536,(R u15 Z2392 15),Z3352⟩,⟨Z883,Z1787,Z2613,Z3900⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2811,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),Z2033,Z2855⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,Z1325,(R Z2299 u173 173),(R u121 Z3137 121)⟩,⟨Z683,(R u96 Z1583 96),Z2439,Z3550⟩,⟨Z933,(R u37 Z1885 37),Z2682,Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R Z2906 u128 128)⟩,⟨Z406,(R u96 Z1438 96),Z2349,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u15 Z734 15),(R (R u96 Z1657 96) u128 128),(R Z2484 u128 128),Z3663⟩,⟨(R Z983 u91 91),(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u32 32),(R u106 Z2161 106),(R u121 Z2938 121)⟩,⟨Z476,Z1510,(R u106 Z2374 106),(R Z3262 u128 128)⟩,⟨Z818,(R u106 Z1755 106),Z2579,Z3816⟩,⟨Z1031,(R u37 Z1960 37),Z2791,Z4020⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4148,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 (R u27 Z1239 27) 57),Z2217,Z3087⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),(R u96 Z1540 96),Z2399,Z3488⟩,⟨Z898,Z1809,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3906 u100 100)⟩,⟨(R u85 Z1064 85),(R u101 Z1999 101),Z2815,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2046,Z2862⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1336 u122 122),(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨(R Z692 u142 142),(R u96 Z1635 96),(R (R Z2457 u44 44) u176 176),Z3602⟩,⟨Z943,(R u101 Z1891 101),Z2691,Z3953⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4110 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),(R Z2910 u128 128)⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2358,(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R u15 (R Z749 u11 11) 15) u143 143),(R u37 (R u1 Z1672 1) 37),Z2488,Z3670⟩,⟨Z992,(R u101 Z1933 101),Z2764,Z4001⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,(R u96 Z1216 96),(R (R u106 Z2168 106) u122 122),(R u121 Z2942 121)⟩,⟨Z502,Z1520,Z2383,Z3319⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R Z2588 u122 122),Z3823⟩,⟨Z1038,(R u37 Z1971 37),Z2795,Z4025⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4152,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u57 (R u27 Z1251 27) 57),Z2221,(R (R Z3100 u122 122) u128 128)⟩,⟨Z650,Z1544,Z2409,Z3500⟩,⟨Z904,(R Z1814 u100 100),Z2639,Z3911⟩,⟨(R u85 Z1069 85),Z2016,Z2830,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4049,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),Z2024,Z2840⟩,⟨⟨Z287,Z4157,Z287,Z287⟩,Z1288,(R u106 Z2261 106),(R u57 Z3106 57)⟩,⟨(R (R Z668 u69 69) u79 79),(R u27 (R u15 Z1565 15) 27),Z2420,Z3519⟩,⟨Z923,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2645,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4098,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,Z2057,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z395,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2329,Z3178⟩,⟨Z714,(R u96 Z1644 96),Z2463,Z3635⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),(R Z2699 u100 100),Z3958⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u106 Z2144 106),(R u57 Z2926 57)⟩,⟨Z459,(R u85 Z1482 85),(R u106 Z2367 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u101 (R u65 Z1703 65) 101),Z2541,Z3742⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2769,Z4010⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4141,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u96 Z1222 96),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u121 Z3027 121)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u96 Z1530 96),(R u15 Z2389 15),Z3327⟩,⟨(R u85 (R u65 Z868 65) 85),Z1775,Z2594,Z3868⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),Z2803,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),Z2029,Z2850⟩,⟨⟨Z293,Z4161,Z293,Z293⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨Z672,(R u27 Z1571 27),(R Z2434 u79 79),Z3525⟩,⟨Z929,(R u37 Z1874 37),Z2677,Z3943⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R Z2062 u100 100),Z2889⟩,⟨Z403,(R u96 Z1431 96),Z2343,(R (R Z3183 u58 58) u190 190)⟩,⟨Z721,(R (R u96 Z1654 96) u128 128),Z2479,Z3645⟩,⟨Z969,(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),Z3984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1192,(R u106 Z2154 106),(R u121 Z2935 121)⟩,⟨(R u12 Z470 12),Z1496,Z2371,(R Z3259 u128 128)⟩,⟨Z792,Z1728,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩,⟨Z1022,Z1957,Z2777,Z4015⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4145,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1227,Z2203,(R u121 Z3039 121)⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u28 28) u140 140),(R u96 Z1537 96),Z2394,Z3375⟩,⟨Z894,Z1788,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3901⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),Z2812,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),Z2034,Z2856⟩,⟨⟨Z332,Z4165,Z332,Z332⟩,Z1326,(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨Z684,(R u96 Z1588 96),Z2444,Z3551⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2684,(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R Z2907 u128 128)⟩,⟨(R u1 Z414 1),(R (R Z1444 u76 76) u91 91),(R Z2351 u42 42),(R (R Z3206 u122 122) u128 128)⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),(R (R u96 Z1658 96) u128 128),(R Z2485 u128 128),Z3665⟩,⟨(R Z988 u91 91),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u32 32),(R (R u106 Z2164 106) u122 122),(R u121 Z2939 121)⟩,⟨(R Z484 u42 42),Z1517,Z2375,Z3263⟩,⟨(R u96 Z819 96),(R u106 Z1756 106),Z2580,Z3817⟩,⟨Z1035,(R u37 Z1961 37),Z2792,Z4021⟩⟩,⟨⟨⟨Z164,Z4149,Z164,Z164⟩,(R u57 Z1242 57),Z2218,Z3088⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 Z1541 96),(R u15 Z2400 15),Z3491⟩,⟨Z899,Z1810,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3908⟩,⟨(R u85 Z1065 85),(R u101 Z2000 101),Z2823,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),Z2047,Z2863⟩,⟨Z353,(R Z1337 u122 122),(R u101 Z2317 101),Z3155⟩,⟨(R Z693 u142 142),(R u96 Z1637 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),(R Z2694 u100 100),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4111 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),(R Z2911 u128 128)⟩,⟨(R u65 Z440 65),(R u21 Z1456 21),Z2359,Z3211⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3689⟩,⟨Z995,(R u101 Z1934 101),Z2765,Z4002⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R u96 Z1217 96),(R (R u106 Z2169 106) u122 122),(R u121 Z2943 121)⟩,⟨(R u106 Z503 106),(R Z1521 u32 32),Z2385,Z3321⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R Z2589 u122 122),Z3824⟩,⟨Z1039,(R u37 Z1972 37),Z2796,Z4026⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4153,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1268 121),Z2222,(R (R Z3101 u122 122) u128 128)⟩,⟨Z651,Z1545,Z2411,Z3501⟩,⟨Z906,(R Z1815 u100 100),Z2641,Z3912⟩,⟨(R u85 Z1073 85),Z2017,Z2832,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4079 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1080 21),Z2025,Z2841⟩,⟨⟨Z288,Z4158,Z288,Z288⟩,Z1305,(R (R Z2274 u76 76) u100 100),(R u57 Z3111 57)⟩,⟨(R Z669 u69 69),(R u27 Z1566 27),Z2425,Z3521⟩,⟨Z924,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2646,Z3917⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R Z2058 u100 100),(R (R Z2882 u52 52) u184 184)⟩,⟨Z400,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z718,(R u96 Z1646 96),Z2465,Z3639⟩,⟨(R u27 Z956 27),(R u101 Z1901 101),Z2700,Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,(R u106 Z2145 106),(R u57 Z2927 57)⟩,⟨(R u12 Z460 12),(R u85 Z1487 85),(R u106 Z2368 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1704 65) 101),Z2548,Z3746⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2770,Z4012⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4142,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u96 Z1223 96),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u121 Z3028 121)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1532,Z2390,Z3328⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2607,Z3896⟩,⟨(R u21 Z1049 21),(R u101 Z1987 101),Z2804,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1102 u150 150),Z2030,Z2851⟩,⟨⟨(R Z296 u69 69),Z4162,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨Z677,(R u27 (R u15 Z1572 15) 27),Z2435,Z3545⟩,⟨Z930,(R u37 Z1876 37),Z2678,Z3944⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4104 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R Z2063 u100 100),Z2892⟩,⟨Z404,(R u96 Z1433 96),Z2344,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z722,(R (R u96 Z1655 96) u128 128),(R Z2482 u128 128),Z3651⟩,⟨Z972,(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,(R u106 Z2156 106),(R u121 Z2936 121)⟩,⟨(R u12 Z471 12),Z1500,(R u106 Z2372 106),(R Z3260 u128 128)⟩,⟨(R u12 Z795 12),(R Z1734 u42 42),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3810⟩,⟨Z1028,Z1958,Z2778,Z4016⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4146,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u96 Z1228 96),Z2205,Z3052⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),(R u96 Z1538 96),(R u15 Z2395 15),Z3415⟩,⟨Z896,Z1791,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3904⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),Z2813,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),Z2035,Z2858⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,Z1328,(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨Z687,(R u96 Z1633 96),Z2450,Z3598⟩,⟨Z936,(R u101 Z1889 101),Z2686,Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R Z2086 u42 42),Z2908⟩,⟨(R u1 Z415 1),Z1447,(R Z2354 u42 42),(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R u15 (R Z746 u11 11) 15) u143 143),Z1659,(R Z2486 u128 128),Z3666⟩,⟨Z989,(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101),Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1213 96),(R (R u106 Z2166 106) u122 122),(R u121 Z2940 121)⟩,⟨(R u106 Z492 106),Z1518,Z2379,Z3317⟩,⟨(R u96 Z823 96),(R u106 Z1758 106),Z2583,Z3820⟩,⟨Z1036,(R u37 Z1969 37),Z2793,(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z173,Z4150,Z173,Z173⟩,(R u57 Z1245 57),Z2219,Z3098⟩,⟨Z618,(R u96 Z1542 96),(R u15 Z2401 15),Z3495⟩,⟨Z901,Z1811,Z2626,Z3909⟩,⟨(R u85 Z1066 85),Z2009,Z2824,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4095,Z35,Z35⟩,(R u85 Z1111 85),Z2051,Z2869⟩,⟨Z360,(R Z1338 u122 122),(R u101 Z2320 101),Z3158⟩,⟨Z698,(R u96 Z1638 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),(R Z2696 u100 100),Z3955⟩⟩,⟨⟨⟨Z88,(R Z4112 u100 100),Z88,Z88⟩,(R u85 Z1168 85),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨(R u65 Z443 65),(R u21 Z1462 21),(R u106 Z2361 106),Z3227⟩,⟨(R u15 (R u12 Z778 12) 15),(R u37 (R u1 Z1678 1) 37),Z2511,Z3690⟩,⟨Z1001,(R u101 Z1935 101),Z2766,Z4004⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4138,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1218,Z2170,(R u121 Z2944 121)⟩,⟨(R u106 Z504 106),(R Z1524 u32 32),(R u15 Z2386 15),Z3322⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,(R Z2591 u122 122),Z3825⟩,⟨Z1040,(R u37 Z1974 37),Z2797,Z4027⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,(R u121 Z1271 121),(R u106 Z2250 106),(R Z3102 u122 122)⟩,⟨Z654,Z1546,Z2413,Z3505⟩,⟨Z908,Z1822,Z2642,Z3913⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,Z2837,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4080 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),Z2026,Z2842⟩,⟨⟨Z289,Z4159,Z289,Z289⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,(R u57 Z3112 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1569 15),(R Z2430 u79 79),Z3522⟩,⟨Z925,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2674,Z3941⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R Z2059 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z401,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2333,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z719,(R u96 Z1649 96),Z2466,Z3641⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u106 Z2147 106),(R u57 Z2928 57)⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),Z2369,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z788 12),Z1712,Z2560,Z3749⟩,⟨Z1016,(R u101 Z1940 101),Z2771,Z4013⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4143,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u96 Z1225 96),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1533,(R u15 Z2391 15),Z3351⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2610,Z3899⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),Z2806,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2031,Z2852⟩,⟨⟨(R Z298 u69 69),Z4163,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1322,(R u37 Z2287 37),(R u121 Z3132 121)⟩,⟨Z678,(R u15 Z1573 15),Z2437,Z3546⟩,⟨Z932,(R u37 Z1878 37),Z2680,Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4105 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2064,Z2897⟩,⟨Z405,Z1435,Z2345,Z3204⟩,⟨Z723,(R (R u96 Z1656 96) u128 128),Z2483,Z3661⟩,⟨Z981,(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R u106 Z2158 106),(R u121 Z2937 121)⟩,⟨(R u12 Z473 12),Z1507,(R u106 Z2373 106),(R Z3261 u128 128)⟩,⟨(R u96 Z817 96),(R Z1737 u42 42),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3811⟩,⟨Z1030,(R u37 Z1959 37),Z2790,Z4017⟩⟩,⟨⟨⟨Z160,Z4147,Z160,Z160⟩,Z1235,Z2206,Z3086⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),(R u96 Z1539 96),(R u15 Z2398 15),Z3417⟩,⟨Z897,Z1808,(R (R Z2617 u52 52) u179 179),Z3905⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z2814,(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),Z2045,Z2859⟩,⟨⟨Z336,Z4167,Z336,Z336⟩,Z1331,(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨Z690,(R u96 Z1634 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),Z2688,Z3952⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4109 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u121 (R u106 Z2093 106) 121),(R Z2909 u128 128)⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R u106 Z2356 106),(R Z3209 u122 122)⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3668⟩,⟨Z990,(R u101 Z1932 101),Z2753,Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R (R u106 Z2167 106) u122 122),(R u121 Z2941 121)⟩,⟨(R u106 Z495 106),Z1519,Z2382,Z3318⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1761 u100 100),Z2586,Z3821⟩,⟨Z1037,(R u37 Z1970 37),Z2794,Z4024⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,(R u57 (R u27 Z1248 27) 57),Z2220,(R (R Z3099 u122 122) u128 128)⟩,⟨(R u15 Z622 15),Z1543,(R u15 Z2402 15),Z3496⟩,⟨Z903,(R Z1813 u100 100),Z2630,Z3910⟩,⟨(R u85 Z1068 85),Z2011,Z2829,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),Z2052,Z2875⟩,⟨Z366,(R Z1339 u122 122),(R u101 Z2322 101),Z3166⟩,⟨Z702,(R u96 Z1640 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z946,(R u101 Z1895 101),(R Z2697 u100 100),Z3956⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4113 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1169 85),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨(R u65 Z446 65),(R u85 Z1475 85),(R u106 Z2362 106),Z3231⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3694⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2767,Z4007⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4139,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u96 Z1219 96),Z2181,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u106 Z505 106),(R u96 Z1527 96),Z2387,Z3323⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,(R Z2592 u122 122),Z3854⟩,⟨Z1041,(R Z1983 u167 167),Z2798,Z4028⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4155,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R u106 Z2252 106),(R (R Z3104 u122 122) u128 128)⟩,⟨(R (R Z665 u69 69) u79 79),Z1551,Z2414,Z3506⟩,⟨Z920,Z1825,Z2643,Z3914⟩,⟨Z1076,Z2022,Z2838,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
