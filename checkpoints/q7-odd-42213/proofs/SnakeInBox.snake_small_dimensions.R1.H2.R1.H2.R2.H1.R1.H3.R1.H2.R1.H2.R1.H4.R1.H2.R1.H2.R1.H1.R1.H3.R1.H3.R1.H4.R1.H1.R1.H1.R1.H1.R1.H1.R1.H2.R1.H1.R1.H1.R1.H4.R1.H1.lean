import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16174686381) (lf 12839366271999406604316) (lf 3195163)) (node (lf 112711552966797) (lf 140200551866551) (lf 1612349146650951718) (lf 3391835)) (node (lf 12550643867) (lf 1477220814650114056) (lf 110620845065368920025317422) (lf 109960827043856)) (node (lf 8412526037914533249156) (lf 53331750395921) (lf 1711436586065690716) (lf 16644833376))) (node (node (lf 10000343173) (lf 1387137825643986964) (lf 15101321431) (lf 3522857)) (node (lf 7674638247921714299016) (lf 680003) (lf 136905372803301) (lf 3391845)) (node (lf 846764701413179532) (lf 1794253) (lf 62129856946257) (lf 98966515908636)) (node (lf 1333088032240467976) (lf 132505178579089) (lf 141304358887647) (lf 1333088032240467976))) (node (node (lf 10134560903) (lf 4228358203) (lf 53332555735073) (lf 3211583)) (node (lf 10268876947) (lf 125907571875973) (lf 1925347) (lf 3285391)) (node (lf 10805813393) (lf 13758931085) (lf 9445818463007429755056) (lf 16644374568)) (node (lf 12684992677) (lf 1720468) (lf 141304224751841) (lf 12684992677))) (node (node (lf 40133852274697) (lf 139100906021021) (lf 8634112179769926238370) (lf 3490121)) (node (lf 12282159239) (lf 127007486189767) (lf 139104396091565) (lf 3391869)) (node (lf 1466531) (lf 14027448463) (lf 2056315) (lf 1925302)) (node (lf 11745419407) (lf 6376104027) (lf 3326211) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 16174686353) (lf 69825498701915) (lf 3522845)) (node (lf 113809185431687) (lf 17114325175) (lf 1071984270166999238) (lf 3211615)) (node (lf 12550627475) (lf 128107132035209) (lf 132507192058063) (lf 10939990040)) (node (lf 10846892702916925472774) (lf 62128917192721) (lf 141304224768237) (lf 16644866148))) (node (node (lf 11074117765) (lf 855784546461073558) (lf 140202699612375) (lf 3260715)) (node (lf 1204243) (lf 1728707) (lf 136905372803273) (lf 3539301)) (node (lf 10403111055) (lf 1679437) (lf 1657386792662171696) (lf 139648446742556)) (node (lf 1433773) (lf 132506252353681) (lf 1153061709118423230) (lf 1433773))) (node (node (lf 13355835527) (lf 8254873627) (lf 1585320401457250336) (lf 3326271)) (node (lf 10537312389) (lf 15369543813) (lf 62129722662989) (lf 3441009)) (node (lf 15100813465) (lf 5436465223) (lf 811091) (lf 131953475846196)) (node (lf 15906218125) (lf 1761367) (lf 17249050849) (lf 15906218125))) (node (node (lf 110511187370119) (lf 139100905906333) (lf 1603336999258325028) (lf 3244363)) (node (lf 7896026202252887867526) (lf 127007083520135) (lf 130307497500845) (lf 3506557)) (node (lf 55528357437477) (lf 16040845519) (lf 8523833435) (lf 17047142526)) (node (lf 8781505959783715618958) (lf 104576584825608357357961242) (lf 3514795) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 12550856883) (lf 69825364451415) (lf 3227943)) (node (lf 11745222791) (lf 1548449) (lf 132506789404901) (lf 3440993)) (node (lf 85837127537679366701088780) (lf 1044945627757707400) (lf 132507191861423) (lf 109961363914776)) (node (lf 127005875364007) (lf 132506252353743) (lf 140754468946108) (lf 2031723))) (node (node (lf 13221798021) (lf 2039991) (lf 14967038159) (lf 3375413)) (node (lf 14161240211) (lf 42336097181701) (lf 9150634525732254580904) (lf 3457383)) (node (lf 999903581619568782) (lf 6241755205) (lf 1657386792527724592) (lf 1597603)) (node (lf 1532067) (lf 5839151123) (lf 141304359002353) (lf 1532067))) (node (node (lf 7305658333200028598407) (lf 33539064504349) (lf 140752589668512) (lf 3227973)) (node (lf 1237015) (lf 56630151028807) (lf 62129722466349) (lf 3539313)) (node (lf 10805813393) (lf 7449731143) (lf 2056419) (lf 1491011)) (node (lf 4228259887) (lf 1540278906820018198) (lf 9482770506747171700960) (lf 4228259887))) (node (node (lf 110511187370117) (lf 1564859) (lf 1062977070778040484) (lf 3359055)) (node (lf 1261025489527685140) (lf 127008023044231) (lf 1957999) (lf 3408255)) (node (lf 29140078338053) (lf 1712209) (lf 16980598971) (lf 17047249022)) (node (lf 62125695672361) (lf 1126021967331868826) (lf 3522833) (lf 62125695672361)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 140202833862875) (lf 3408169)) (node (lf 82209907429036952849055752) (lf 2105505) (lf 136905372803303) (lf 3539297)) (node (lf 720662262378037388) (lf 745549) (lf 9372026984762366017710) (lf 15771828248)) (node (lf 26940786663461) (lf 132505178579145) (lf 1720444884832075870) (lf 16913465468))) (node (node (lf 4764803079) (lf 2039977) (lf 1843297) (lf 3506485)) (node (lf 29138736029715) (lf 13758963909) (lf 876643) (lf 3309933)) (node (lf 18143888220177) (lf 14027432133) (lf 9445818464107210014896) (lf 2031779)) (node (lf 7315267629) (lf 14698602707) (lf 17249067257) (lf 7315267629))) (node (node (lf 40134925950983) (lf 68723570810909) (lf 1859683) (lf 3375433)) (node (lf 118207768879239) (lf 56630687948871) (lf 110016824881924623630434348) (lf 3449251)) (node (lf 319523) (lf 100949364644900102929432590) (lf 1859763) (lf 15033876576)) (node (lf 7449600047) (lf 118211594469526) (lf 3227907) (lf 7449600047))) (node (node (lf 86321394720901) (lf 1564847) (lf 1892455) (lf 3473751)) (node (lf 10805780629) (lf 1646665) (lf 69826572574799) (lf 3539327)) (node (lf 125905692565637) (lf 53331750395977) (lf 9372081034554964132026) (lf 16644751446)) (node (lf 11879702673) (lf 68725987057741) (lf 3424537) (lf 11879702673))))) (node (node (node (node (lf 1106053) (lf 132503030833297) (lf 12839492372788972978204) (lf 3244315)) (node (lf 918828891648401540) (lf 17114325179) (lf 131407277777095) (lf 3178845)) (node (lf 14698127515) (lf 1477224663142154248) (lf 110621361578709332567638062) (lf 125353990062096)) (node (lf 1368103) (lf 62128917192777) (lf 1711436586065690684) (lf 138553498501216))) (node (node (lf 11074084997) (lf 1387141674136010772) (lf 140202833862863) (lf 3162411)) (node (lf 7674638256168252850316) (lf 811075) (lf 132506789388489) (lf 3424613)) (node (lf 14966595739) (lf 1794255) (lf 62129856946225) (lf 12215091228)) (node (lf 1333091880732508168) (lf 132506252353737) (lf 140204578824415) (lf 1333091880732508168))) (node (node (lf 11208302727) (lf 4094124059) (lf 1585320401457348688) (lf 3244351)) (node (lf 10537312403) (lf 15369609413) (lf 2056427) (lf 3342703)) (node (lf 1319069) (lf 15906480269) (lf 1007715) (lf 12215287860)) (node (lf 11611185293) (lf 14094467220) (lf 17249050873) (lf 11611185293))) (node (node (lf 40134926016521) (lf 12684992669) (lf 1876069) (lf 3539273)) (node (lf 14429642887) (lf 113812943986823) (lf 132507057627309) (lf 3416479)) (node (lf 1859747) (lf 14966972615) (lf 8523849851) (lf 16107618416)) (node (lf 16040452263) (lf 6241869907) (lf 3350935) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 1466419) (lf 53332690001999) (lf 3211553)) (node (lf 11745239183) (lf 17114325167) (lf 1071984270166999206) (lf 3318163)) (node (lf 14698111123) (lf 1044949476249747652) (lf 132507192058031) (lf 92369177608216)) (node (lf 10847144907794593103878) (lf 123709085573321) (lf 139105067180221) (lf 15435915366))) (node (node (lf 13221601413) (lf 1499317) (lf 14967070935) (lf 3309867)) (node (lf 10134659219) (lf 1859779) (lf 136905372803241) (lf 3359079)) (node (lf 14966546583) (lf 5436448837) (lf 13577312605488510795824) (lf 12080930868)) (node (lf 1532077) (lf 8855446076609906966728) (lf 1153061708313116862) (lf 1532077))) (node (node (lf 11208417415) (lf 12819341499) (lf 1585320401323032608) (lf 3350935)) (node (lf 12147990677) (lf 8412634141899923931268) (lf 62129722662957) (lf 3457393)) (node (lf 1319057) (lf 6376005711) (lf 811059) (lf 16644472884)) (node (lf 8707709976289488437388) (lf 52232641372183) (lf 17249018097) (lf 8707709976289488437388))) (node (node (lf 110512261111943) (lf 1564735) (lf 1603340847750348836) (lf 3260747)) (node (lf 1253401) (lf 127008023109831) (lf 8855504637150434525356) (lf 3539325)) (node (lf 29139809902597) (lf 14966972559) (lf 8523833403) (lf 13422362691)) (node (lf 1450033) (lf 16846151899) (lf 3547567) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 12282388627) (lf 69825364418639) (lf 3309863)) (node (lf 13892706439) (lf 2105533) (lf 136904835916005) (lf 3473761)) (node (lf 85837127663781805736230924) (lf 1044949476249747592) (lf 140203773452495) (lf 123155503644696)) (node (lf 127005875298439) (lf 123709085573265) (lf 139105000063164) (lf 2031851))) (node (node (lf 1105927) (lf 1482905) (lf 17114587351) (lf 3391797)) (node (lf 7748434236364146507923) (lf 55530236715013) (lf 9150666052579047833768) (lf 3506535)) (node (lf 999903581619536014) (lf 7315497029) (lf 132507192107217) (lf 14362632278)) (node (lf 1053944579064430754) (lf 1761491) (lf 141304359002337) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 68723570860085) (lf 1153045214564843680) (lf 3342661)) (node (lf 47830433718291) (lf 56630687899719) (lf 68726792429645) (lf 3391859)) (node (lf 15100813469) (lf 5302181903) (lf 2056403) (lf 1597622)) (node (lf 7449485359) (lf 1540282755446259734) (lf 3162371) (lf 7449485359))) (node (node (lf 110512261177481) (lf 17114325179) (lf 1044961022799544484) (lf 3359063)) (node (lf 1261021641035644936) (lf 7896134315035445444742) (lf 69826572574823) (lf 3441023)) (node (lf 55528894341157) (lf 53331750412361) (lf 17114816731) (lf 123158724870216)) (node (lf 62125695639569) (lf 68725987057755) (lf 3277079) (lf 62125695639569)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 15101321435) (lf 3424553)) (node (lf 97316511015053) (lf 1153025970829394080) (lf 132506789404873) (lf 3162467)) (node (lf 846764701413228692) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 16644243480)) (node (lf 22542605918217) (lf 114912724066449) (lf 1720444884832075838) (lf 17047683198))) (node (node (lf 2617434119) (lf 2039961) (lf 53332690051153) (lf 3522869)) (node (lf 15944596496389) (lf 125907840344261) (lf 1007723) (lf 3342701)) (node (lf 53328528777241) (lf 15906513101) (lf 8892402629997261095088) (lf 17046986878)) (node (lf 7315234829) (lf 14430134419) (lf 17249067249) (lf 7315234829))) (node (node (lf 22541666164741) (lf 11658900734477227884572) (lf 6913040483) (lf 3408201)) (node (lf 12282159251) (lf 56630687883271) (lf 139104396091621) (lf 3187075)) (node (lf 811043) (lf 14027448519) (lf 1728691) (lf 15302312036)) (node (lf 11879702695) (lf 122060220711062) (lf 3252619) (lf 11879702695))) (node (node (lf 95118293082253) (lf 17114325167) (lf 1612349146651181126) (lf 3490135)) (node (lf 1270046982634954770) (lf 44535120453701) (lf 69826572574767) (lf 83572547584016)) (node (lf 125906229436549) (lf 62127843418185) (lf 2072701) (lf 125359358771296)) (node (lf 16174686383) (lf 53332555702301) (lf 3473689) (lf 16174686383))))) (node (node (node (node (lf 1335429) (lf 11879653521) (lf 1826911) (lf 3277083)) (node (lf 9731956871) (lf 12819292335) (lf 128108608413863) (lf 3277149)) (node (lf 120407060603027) (lf 1477224663142137864) (lf 110621361574202983892762670) (lf 126453501706256)) (node (lf 56628003282983) (lf 53331750363153) (lf 1711436586065559612) (lf 139653010145376))) (node (node (lf 13221568645) (lf 12282388647) (lf 15101321423) (lf 3195179)) (node (lf 7674638256168252850312) (lf 1614019) (lf 136904835899593) (lf 3457381)) (node (lf 10805764239) (lf 1794243) (lf 62129722499121) (lf 123155772080156)) (node (lf 1333091880732491784) (lf 123709085524113) (lf 1153061709118554334) (lf 1333091880732491784))) (node (node (lf 13355786375) (lf 4228341787) (lf 12986944728738600452128) (lf 3277119)) (node (lf 12147925139) (lf 13758931077) (lf 1941613) (lf 3375473)) (node (lf 15100813469) (lf 1062963875027648652) (lf 1007699) (lf 109963242962996)) (node (lf 15906218149) (lf 14094467220) (lf 141304224686305) (lf 15906218149))) (node (node (lf 40134926082057) (lf 16980091053) (lf 1603340847750594628) (lf 3162443)) (node (lf 14429905047) (lf 127008023060679) (lf 139104127590605) (lf 3441021)) (node (lf 1351717) (lf 16040714439) (lf 8389615707) (lf 2031798)) (node (lf 16040583343) (lf 6376087635) (lf 3416479) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 69825498701911) (lf 3277089)) (node (lf 13892722831) (lf 1564833) (lf 1044962122311188646) (lf 3375457)) (node (lf 981886983818403986) (lf 936859236700815496) (lf 140203907735759) (lf 12215058456)) (node (lf 100616656707719) (lf 132505178595529) (lf 140754468946156) (lf 16644882534))) (node (node (lf 11074183301) (lf 1499305) (lf 17114587355) (lf 3326251)) (node (lf 12013707411) (lf 1613893) (lf 136904835670185) (lf 3408231)) (node (lf 855771900466610318) (lf 6241787981) (lf 13577312605488510795824) (lf 1490979)) (node (lf 1925293) (lf 1728595) (lf 1148555359906676926) (lf 1925293))) (node (node (lf 13355901063) (lf 9224227824150620029082) (lf 140752589668560) (lf 3547567)) (node (lf 12147925125) (lf 1630279) (lf 68727060930637) (lf 3482023)) (node (lf 15100813457) (lf 7449747535) (lf 679987) (lf 138550545711156)) (node (lf 1433647) (lf 1540282755446358086) (lf 17249018081) (lf 1433647))) (node (node (lf 92918464454789) (lf 174826577149998) (lf 130307766132933) (lf 3293515)) (node (lf 18143619768341) (lf 118211393151111) (lf 9298240007368015970476) (lf 3359103)) (node (lf 55528894308389) (lf 16040714383) (lf 17114833147) (lf 2031683)) (node (lf 26941189333009) (lf 14967070875) (lf 3383707) (lf 26941189333009)))) (node (node (node (lf 1089541) (lf 12550824083) (lf 12913288357382577635406) (lf 3326247)) (node (lf 13892968591) (lf 12685025441) (lf 128108608659657) (lf 3490145)) (node (lf 88521223397525) (lf 1044949476249731208) (lf 140203773452463) (lf 125354526933016)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 140754468831420) (lf 17047576702))) (node (node (lf 1543577607) (lf 2039989) (lf 17114587343) (lf 3424565)) (node (lf 1220629) (lf 11953832472922519257092) (lf 893035) (lf 3539303)) (node (lf 999903581216882830) (lf 7315628109) (lf 132507192074417) (lf 1925283)) (node (lf 3288703013) (lf 1794259) (lf 17249067261) (lf 3288703013))) (node (node (lf 22541666164743) (lf 33538661785629) (lf 1153045214564843680) (lf 3227975)) (node (lf 47830433718279) (lf 47833655336967) (lf 68726792429613) (lf 3473779)) (node (lf 15100813465) (lf 7449862223) (lf 2056371) (lf 13423263816)) (node (lf 4228243495) (lf 122060220809414) (lf 3187075) (lf 4228243495))) (node (node (lf 1155085) (lf 1564855) (lf 1062975421309026468) (lf 3408215)) (node (lf 1261025489527685128) (lf 8486430125394151096454) (lf 62129856897103) (lf 3473791)) (node (lf 55528894275589) (lf 62127843434569) (lf 17114816699) (lf 126457259802696)) (node (lf 11215841098488869093392) (lf 53332555816989) (lf 3375385) (lf 11215841098488869093392)))) (node (node (node (lf 4630814725) (lf 1387141674136125476) (lf 123710025162959) (lf 3457321)) (node (lf 6493974569610265067656) (lf 565315) (lf 132506789404841) (lf 3309923)) (node (lf 846764701413228684) (lf 1695949) (lf 9372026984762365821102) (lf 139648178307096)) (node (lf 26940786647049) (lf 132506252353741) (lf 1720444884831944766) (lf 139654889193596))) (node (node (lf 4764917767) (lf 1116992775226982552) (lf 53332690051105) (lf 3178813)) (node (lf 29139004497941) (lf 15369576645) (lf 1941739) (lf 3211631)) (node (lf 53328528744465) (lf 14027432077) (lf 9445818464107209818288) (lf 12215189544)) (node (lf 11879686309) (lf 14698569875) (lf 17249067233) (lf 11879686309))) (node (node (lf 40133852209157) (lf 12685107357) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 14429642899) (lf 98531217785703672605851654) (lf 132507057823949) (lf 3219847)) (node (lf 1351843) (lf 14966989007) (lf 137454121795762) (lf 15436529766)) (node (lf 16040468655) (lf 999917328870719638) (lf 3260675) (lf 16040468655))) (node (node (lf 112710479126669) (lf 2089151) (lf 1612349146651181094) (lf 3539287)) (node (lf 1270064576834265106) (lf 1477224663142154308) (lf 69826438291535) (lf 85771570872336)) (node (lf 6641602578041397330052) (lf 44535388905489) (lf 68727732019261) (lf 126458870415456)) (node (lf 132503030849681) (lf 68725987057693) (lf 3490073) (lf 132503030849681))))) (node (node (node (node (lf 1597573) (lf 132503030800529) (lf 53332690034775) (lf 3490077)) (node (lf 96216999387271) (lf 140200551833775) (lf 127008828350631) (lf 3293533)) (node (lf 120409073885339) (lf 128106595131529) (lf 140203907735783) (lf 16644177936)) (node (lf 56627600613383) (lf 62127843385361) (lf 1711436585126035516) (lf 126459138850916))) (node (node (lf 10000375941) (lf 12282388631) (lf 17114603743) (lf 3244331)) (node (lf 7674638256168252833928) (lf 1630403) (lf 128108474212521) (lf 3506533)) (node (lf 14966595735) (lf 1053962173398220994) (lf 1657386792662171728) (lf 16644276252)) (node (lf 10994736881380318609442) (lf 132505178546321) (lf 1153061709118554302) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 8254906427) (lf 1585320401457348640) (lf 3309887)) (node (lf 10268876933) (lf 125907840311429) (lf 68727060930661) (lf 3408241)) (node (lf 1319065) (lf 1695823) (lf 1007667) (lf 123157382692916)) (node (lf 15906349229) (lf 1605780) (lf 17249050865) (lf 15906349229))) (node (node (lf 110510650499207) (lf 16980091037) (lf 1603340847750594596) (lf 3195211)) (node (lf 118209782145159) (lf 118210990497927) (lf 139104127590573) (lf 3473789)) (node (lf 29140078370853) (lf 13893165199) (lf 8389615675) (lf 16912924796)) (node (lf 16040452239) (lf 8255135771) (lf 3449251) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 69825498701903) (lf 3211559)) (node (lf 113811198713999) (lf 1548465) (lf 1071983720075411622) (lf 3408225)) (node (lf 1286173) (lf 8560226109437932765320) (lf 140203907735727) (lf 13087473688)) (node (lf 100617059360903) (lf 114912858284177) (lf 1153060609606910140) (lf 16107044971))) (node (node (lf 13221666949) (lf 1499289) (lf 140202699579599) (lf 3178801)) (node (lf 14161191059) (lf 55530505183301) (lf 8855486620552901755048) (lf 3424615)) (node (lf 999903581619568790) (lf 7315529805) (lf 1657386792661942320) (lf 1491107)) (node (lf 1532079) (lf 6107619411) (lf 141304359002361) (lf 1532079))) (node (node (lf 13356032135) (lf 1548349) (lf 123709957996704) (lf 3178821)) (node (lf 6641530511650192507012) (lf 47834058006599) (lf 68727060930605) (lf 3506545)) (node (lf 1843361) (lf 6375989319) (lf 1666398938913718322) (lf 139650057355316)) (node (lf 3288719399) (lf 1540282755446358038) (lf 17248952545) (lf 3288719399))) (node (node (lf 110510650499205) (lf 12819325111) (lf 1062977070778040516) (lf 3342667)) (node (lf 13745439023113) (lf 127007486173319) (lf 9298226494919463764140) (lf 3383707)) (node (lf 55528088969221) (lf 8781650092566125265038) (lf 16980599003) (lf 2031811)) (node (lf 62125695688745) (lf 16846119067) (lf 3244301) (lf 62125695688745)))) (node (node (node (lf 872488965) (lf 6863008549520194945170) (lf 123710025195735) (lf 3375401)) (node (lf 927837190414786694) (lf 2105521) (lf 128108608659625) (lf 3514795)) (node (lf 103914386186389) (lf 647245) (lf 131407143362735) (lf 126454038577176)) (node (lf 1384489) (lf 123709085556937) (lf 2089087) (lf 16644964464))) (node (node (lf 2617319431) (lf 1384601) (lf 9371954918371161194702) (lf 3473717)) (node (lf 15944596496403) (lf 11953940561512599404548) (lf 909419) (lf 3178861)) (node (lf 1318945) (lf 7315496973) (lf 141303419363505) (lf 2031651)) (node (lf 4094042157) (lf 1728659) (lf 141304358969569) (lf 4094042157))) (node (node (lf 40133852209159) (lf 68723570810925) (lf 140752589553824) (lf 3342663)) (node (lf 1252047976952643590) (lf 56629748359175) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 15100813457) (lf 7449731087) (lf 1859795) (lf 14362787926)) (node (lf 7449468967) (lf 122060220809366) (lf 3195139) (lf 7449468967))) (node (node (lf 9887797121270329483268) (lf 17114325175) (lf 1062977070777794724) (lf 3424599)) (node (lf 1261025489527668744) (lf 8486466157489704943750) (lf 62129856897071) (lf 3506559)) (node (lf 125905424130181) (lf 62128917192783) (lf 16846119099) (lf 16644636744)) (node (lf 11216124826914795126800) (lf 68725718605853) (lf 3408153) (lf 11216124826914795126800)))) (node (node (node (lf 9463472261) (lf 1387141674136125460) (lf 140202833862871) (lf 3506473)) (node (lf 7674566190327676371080) (lf 581699) (lf 136904835915977) (lf 3375461)) (node (lf 846763051944411276) (lf 1679555) (lf 1974385) (lf 10940022812)) (node (lf 1333091880732508196) (lf 123709085556881) (lf 1720444884026638398) (lf 1333091880732508196))) (node (node (lf 4765048839) (lf 1531963) (lf 53332689952801) (lf 3277117)) (node (lf 29138736029701) (lf 13490495621) (lf 1958123) (lf 3244399)) (node (lf 1297089471455658000) (lf 15906480325) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 15906250925) (lf 1720516) (lf 141304224751857) (lf 15906250925))) (node (node (lf 22541666230281) (lf 16980091067) (lf 15504023779) (lf 3457353)) (node (lf 118209782145171) (lf 118211393167559) (lf 139104396091597) (lf 3375485)) (node (lf 1368227) (lf 16040730831) (lf 17181909224) (lf 1491051)) (node (lf 12819226791) (lf 1794139) (lf 3293443) (lf 12819226791))) (node (node (lf 112710479093893) (lf 12819325111) (lf 1612345298024710182) (lf 3359067)) (node (lf 10537361555) (lf 12101424440460528091144) (lf 69826438291503) (lf 12214992912)) (node (lf 8412490009117514285188) (lf 62128917192781) (lf 68726792364093) (lf 131956428636256)) (node (lf 11879686289) (lf 68725718491165) (lf 3522841) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf323cfc2d30799 0x1a423d0c2d90816 0x111c3d1c5f90db2 0x1e9e2b1859c8f4b) (w 0x9ce139827b0365 0x115a13dc5450b39 0x1b8c35047a98b7a 0xf4a3d5c6c70d43)) (q (w 0x1eb62fa85ed0ce6 0x1bbc33947af81ea 0x1b823d9c6590f63 0x1ede34787b58dc6) (w 0xfe43dcc4470b02 0x156424547bb89a6 0x1efe279859a8f7b 0xf0426d802f0595))) (q (q (w 0xed42b7858d077e 0x1f0e3d885f48f83 0x15341e747c5879e 0xbc06180128f8f) (w 0xf023e4c3bf0782 0x1f362c687cb8aa6 0x1bb23e7c56d0b19 0x1f4e36f87d18dde)) (q (w 0x1f5620e82df07b5 0x3343ebc2bf0785 0x1f663da86c6819b 0x87a3edc5270b02) (w 0x84408647dd817a 0x16bc3e747df8426 0x1d363a5874d0e9e 0x1e0e2e185cd0f05)))) (q (q (q (w 0x1f8613882790365 0x16423f1c45b08f5 0x1e023f2c56d0b6a 0x170c3ce47e7829e) (w 0x1b74333479d8b72 0x8ec11b87408fd3 0x1fae2b68590846f 0x1bb43f6c6ef0d19)) (q (w 0x11423f8c4490fdf 0x1fce0a784270b7a 0xf5a31ac6d90c69 0x1e6a3fac3b30866) (w 0x1fde3ce87990b6a 0x1ac635886cd0cf1 0x19ca3fcc4a708dd 0x1fee1e687ed8fda))) (q (q (w 0x3f234ac6970d29 0xf6207ec3e70492 0x8e438d424985ca 0x166211bc2370e16) (w 0xf9e1e682e58a8a 0xf6a385c2b9077d 0x1b7430047fd85ce 0x1ffe1d184568c03)) (q (w 0x1aac400c6ef0d89 0x201626d85949007 0x11222f4c5e90c0d 0x1a2c33646078d1a) (w 0x201e0d3831b0c56 0xd4e1a9835707cd 0x18b21abc2e70025 0xf021f3c1a70bc6))))) (q (q (q (q (w 0x9f4099462d8766 0x11a2405c79b1013 0x15c40d9480d8a96 0x20463718632901f) (w 0x1dbe39c876f0025 0xf1a409c2e707b1 0x205e15c88158186 0xd5a140c2810365)) (q (w 0x13142ca4357854e 0x206e37786aa9033 0x1bb2315c62b034d 0x207629788019002) (w 0x4161de810507e1 0xef60a784271011 0x44a404c27b079d 0x6bc10b411387fa))) (q (q (w 0x57c11c8235032a 0x4c01783be903f 0x20861eb83c10156 0x87c31ac6350dc9) (w 0x2f41fe82590b0a 0x209636c86e49047 0x209e11186350b09 0xf1a414c3fd0b09)) (q (w 0xc9c00982b90192 0x20ae3e483b5076e 0x1862416c3b307ad 0x10da417c6330dc6) (w 0x4b41b183ed87da 0xaf423948318266 0x20d6118870c9067 0x208241bc5c30abd)))) (q (q (q (w 0xf02410c3b307d6 0xecc112881f015a 0x16e40d78578903f 0x19da2bcc15f032a) (w 0x20e637986778db2 0x1b6432e483b879a 0xc0c41fc691107b 0x15b42d248418892)) (q (w 0x1bee03186fa9087 0x431386d70bb1 0x11cc0e284ec908b 0x1b6430d484788de) (w 0x16b2424c6c90c37 0x1edc2c2484b8aaa 0x119a427c44b109b 0x10341e648518a86))) (q (q (w 0xfc608183f090a7 0x6ca42ac4e508dd 0x11a2130c26104d2 0x178c2f0426982da) (w 0x178e108855c8bc3 0x1bdc42bc6950885 0x216e156846e90b3 0x67a33dc6970cf5)) (q (w 0x1edc225419f82da 0x1fee3fd844690bb 0x217e3ad84c70ec5 0xc9a430c3830895) (w 0x14fc29c835b09c6 0x213422344e3854e 0x21963f6844690c7 0x6ca433c4850abd)))))) (q (q (q (q (q (w 0x1a5c33048698aea 0x17fa30fc61f0cc3 0x21ae07b85ff8bd6 0x2436c3890891) (w 0xa6a2ecc5db0bb2 0x3da0edc1df03b6 0xcec27741df8f4a 0x4ba2edc5390a7e)) (q (w 0x17c07a47a58202 0x21c6032830090df 0x1882199c3330b01 0xe0c18146218bd6) (w 0x47243ac06510e7 0x17ac31d48778202 0x18ee42281a68bd7 0x112a422c4c50b01))) (q (q (w 0xe0c17e4879907e 0x189e31381a690f7 0xc6a43ec54308c9 0x1b3436546698cd2) (w 0x14c443fc6930d97 0x21e443948818896 0x10b41f848738706 0x14c07b48838ae6)) (q (w 0x18cc37185f6910b 0x2226350865a910f 0x17ec32fc6cd0cbd 0x3dc3d1844a9117) (w 0x223e2738470911b 0x174e2ea85d30001 0x18722eac0ff025d 0x22462fd861d8d9a)))) (q (q (q (w 0x21a2449c13b088d 0x1b642fc44c38986 0x21a6108824c8bf3 0x166244ac56d0b4d) (w 0x8c43ab48978a8e 0x3dc44382209133 0x227602e80f69137 0x1bfc156806105fd)) (q (w 0x227e08a8141078a 0x4d2450c0b50781 0x3441358831113e 0x214c1e983ad04f6) (w 0x179c33986ed0cba 0x112434686910bda 0x1d5c3aa87630706 0x219a2f3c439059a))) (q (q (w 0xb2423946ed8b86 0x228e2e58762913f 0x1602452c06501e9 0x229e26385e50dc2) (w 0x682454c0bf01ed 0x20842bc48ab82da 0x1d8411c881f0aba 0xecc027815f054e)) (q (w 0xbca2bcc6ed090e 0x13c0af82a71056 0x208607f811a903f 0x211c3aa82ad10f5) (w 0x1d84166831d05c2 0x160a43dc6590a3e 0x11bc39184c504b2 0x21ec17982bd1056))))) (q (q (q (q (w 0x13c0af82a70dbe 0x1d843768487090a 0x208c3e48722890f 0x19cc42983ad0a9a) (w 0x1d5c2b182cd054e 0x7ac02980a48ce7 0x4f429883030dfe 0x1d542f38383026e)) (q (w 0xd9c1ad82e106c6 0x160c12c8723103e 0x1b1436f848710be 0x147c33985ed0cb2) (w 0x158c2cb804f02be 0xb3441a86ed0ece 0x15e43ab840d0ec2 0x1ec05144879146))) (q (q (w 0x87c2a385848af3 0x179431986e10bcf 0x121c2dc87688bcb 0xf4c3f68448890f) (w 0x18ce44580f48bdb 0xf1a101c2030145 0x19445546738592 0xedc109855c8dc3)) (q (w 0x30c07f80b28ddb 0x121e24387428f93 0x121a40fc86b0d31 0x8c4242855f046a) (w 0x1ba431c85e6890b 0x121611d8484890f 0x29404e833d0755 0x208e37786168bcf)))) (q (q (q (w 0x46a415c3b70781 0x131c2c0485f8206 0x133c12b858290d7 0xc6c3f4868890f7) (w 0x78404b4415882a 0x166440085288d13 0x228e27d81ef0fd3 0xf1a456c4211059)) (q (w 0x17343c248af855a 0x68a458c867090a 0x16e445848b39092 0xecc1e1486790ce) (w 0x22d62a584669163 0x1940d148b78442 0x22ee2a4847a9173 0xe1c18148bd87a2))) (q (q (w 0x230604580a4917f 0x1662461c4f30b31 0x1b64379481d903a 0x209641286a2918b) (w 0xeec1ec48c78b06 0xecc1ec48c981be 0x233606f876e9197 0x1c02467c3b50219)) (q (w 0x6ca380c06500be 0x16a2468c25d04c6 0xd9428e48d3884e 0x235e444830091ab) (w 0x201a46cc1c30241 0x11fa46dc4fd09fe 0x200c23d48dd8a92 0x117c24548038a52))))))) (q (q (q (q (q (q (w 0x238636c86c891bf 0x115a471c54308f5 0x1b6435148e5872e 0x239e34b86a68d47) (w 0x2072462c8c50d5d 0xe4422a481d8ac6 0x1aae41186aa91d3 0x123a411c4c70b05)) (q (w 0x1b3435248eb859a 0x1976470865c8d4b 0x18c1c383050a62 0x238604581e88d9b) (w 0x46a476c1010499 0x136c2c748ef8202 0x16043ec853091e3 0x23ce15683048fb3))) (q (q (w 0x247ac3870609 0x105c1ed45e18bc2 0x1f662b187d891ef 0x120247cc0630609) (w 0x22c09948fb85a6 0x23fe04280a491fb 0xc0a140c2870501 0x13cc29782878cba)) (q (w 0x116c23e4901870e 0x241627985289207 0x11fa483c0290241 0x169a484c2d308b6) (w 0x239c2fe490b8986 0x10c023809c91cf 0x1abe36c86ae921b 0x1b66132825f0365)))) (q (q (q (w 0x130a487c45f0911 0x24462d585a90a1e 0x1634489c55108e9 0x6cc14185a8922b) (w 0x11c34442838986 0x5860b082168d13 0x146a10bc2a705ed 0x12fc28c42f7897e)) (q (w 0xbd615382f48a33 0xbca155c2ab08c1 0xa9416542f3854e 0x6560af81948597) (w 0x13aa230c4bf0a39 0x12f427644eb897a 0x12f625e84ee89db 0x5f20bfc15d02fd))) (q (q (w 0x5740c0417d82ba 0x12fe25f88d48303 0x135a26cc4b509b1 0x5640c444d7896a) (w 0x5660ac818a8313 0xb720c5c29d056d 0x12dc28142b7853e 0xad614e82b485bb)) (q (w 0x1402277c4b70a09 0x12e422e4501896e 0x6b60d684e288bb 0xd4a192c3250f81) (w 0x7cc36643538826 0x138e25b88da8973 0x2281c5df0001 0x177400045058bae))))) (q (q (q (q (w 0x146e31181a68003 0x69a28ec625034d 0x199418d41a78c52 0x1776333831a8baf) (w 0xc6a2efc66b0635 0x19bc18d46238cda 0xd6633883588637 0xfa2312c67f07d1)) (q (w 0x1a7422e43e98d02 0x117634d845c8c53 0x153a332c6d30a9d 0x1bbc1ac454f8daa) (w 0x1896377862486b3 0x19921f4c6e307d1 0x1a5c2fe46658dc6 0x182632686088bfb))) (q (q (w 0x146a2f8c64d0be1 0x1b6c2eb451b8db6 0x117636d845c8baf 0x1472282c6dd0a09) (w 0x1b742ee451d8dba 0x184636b86108bbb 0x1952326c6d70ca1 0x1b0400046518dae)) (q (w 0x69e36081a68003 0x1a1a2efc6c10bbd 0x1a2c28146558d16 0x188e34586228a07) (w 0x1852324c64b0c91 0xaa400946158c96 0xa9615280128553 0x4a153c2a70025)))) (q (q (q (w 0x1dc4009431f863e 0x199e3a980128c97 0xc9a009c70f0025 0x1cc419340118022) (w 0x1e00383268cd7 0x19aa006c00d064d 0x58c15543278e6a 0xaae0ad862882c7)) (q (w 0x192a0adc15b08b9 0x1cbc333445d8e76 0x4e38480128c53 0x22da192c3210649) (w 0x131423a464b82da 0x19ae0b6846a8ccf 0x19b60b6880d0439 0x19be107820d0c75))) (q (q (w 0x19c6111821f02d6 0x19b640886a10cd9 0x1c00680110edd 0x22d410e467f8f26) (w 0x1bac37285eb0d46 0x1a060b684c70b06 0x13ac343c1c70b21 0xf1c19f85530d17)) (q (w 0x176234bc7cd0782 0xf3c1e983b105aa 0x1a2e345858c8d37 0x1f3c2b683bf067e) (w 0x1b0642485308d3b 0x7cc02f8389034a 0x18dc35284668d9b 0x5b4340821d0a86)))))) (q (q (q (q (q (w 0x1a063408547098e 0x1602369c0d107b1 0x1a843da84670a86 0x1b5e1c183048dab) (w 0x203a36dc8790609 0x1b762ca8591037e 0x18ee0c281870c75 0x6ca371c56d0b51)) (q (w 0xc6a377c1ff03f2 0x164a387c37706fe 0x132429347318aaa 0x1d4e05d80f68e6b) (w 0x15bc21583b907e1 0x1f062ff86d08ee3 0xeee1dd80dd0165 0x1c1a406c0670edd))) (q (q (w 0x203e39c87930dde 0x35e06b80010be5 0x1da22f9c22b0ec9 0x19fa43cc27504fa) (w 0x23405148b78852 0x236e042813291ab 0xc3248bc43307a9 0x10ac33f491985c6)) (q (w 0x3941eb891b8862 0x140a48ec3b30e16 0x13cc23d40b7816e 0x3422e491f88b6) (w 0x29a22ec795000e 0x1b8a490c07900de 0x19c47f49238b6a 0x249613e829a91ff)))) (q (q (q (w 0x112a493c07b0139 0x67407b492986fe 0x1ff607187fc833b 0x204a495c4c708c9) (w 0x159c2c2481381c6 0x248447f876e925b 0x374071876e91ff 0x233607388cc9243)) (q (w 0x24be0e881d30b35 0x7460e881d30b3d 0x24920e9c0b501ed 0x146c31749258b76) (w 0x6e426c41f783ee 0xad42f0865289b3 0x2382498c29d0036 0xa2437148e1850a))) (q (q (w 0x24d60a589249267 0x11ea49bc03d08fd 0x24da49cc34f06aa 0xcac15a49378076) (w 0x24f619784d89277 0x1f8249fc45b08c9 0xf9c35d494189c2 0x166226cc4b509b2)) (q (w 0x16aa25dc4bb096e 0xab445846bb8a0e 0x251603283029287 0x103c224834d0b31) (w 0x13540db8582928f 0x252e1b983029293 0x3da4a6c0310549 0x21444a4494f80ca))))) (q (q (q (q (w 0xecc124485189aa 0x3dc44881a48493 0x250e05a89429293 0x25324a8c543128d) (w 0x82437f415d82ba 0x1afc280494d8ec6 0x254e2b5859a8d7f 0xa6a4aac011054d)) (q (w 0x9f40a189110402 0x1ae426b49578b76 0x1b0c28044d78c46 0xa6c4a085408d73) (w 0x142c0c8848a9283 0x112441f830492b3 0x23fe0a088fe92b7 0xf62466c8cd07ad))) (q (q (w 0xf724aec2e701ce 0x74c458495f8766 0x256c34c82ad0bfe 0x1f442cf41d38892) (w 0x258e2b8859292c3 0x8040fd82731215 0x154c1df490b8b76 0x1604412846492cb)) (q (w 0xa6a412c4d30656 0x25024b3c2090296 0x171c10483a70296 0x25a627885989283) (w 0x28605381250141 0x19fa092c5090cfd 0x1c2a4b5c38d0732 0x15c42c7496d8766)))) (q (q (q (w 0x239e47380f692df 0x5724b8c56310c5 0x1c165415d801a 0x103c204862292e7) (w 0x103c204866892eb 0x1e54008845c92ef 0x1e564b0868c88bb 0x157a369c2cd0da5)) (q (w 0x224407a49618932 0x8040fd81b29123 0x25ee3d1844892f3 0x25fe05a897d81ee) (w 0x17ca4c0c2f107b1 0xb9c4aa4983846a 0xecc066495585be 0x261e0338312930b))) (q (q (w 0x123424481e30329 0x58e2608162832b 0xc4e18980250615 0xbda062c0c50785) (w 0x1fbc2cc44c183ca 0x158c2cc47ef888e 0x262e26f87ce9313 0x26360fe808b0145)) (q (w 0x263e287828b0b4d 0x11824c8c5bf0abd 0x134c232499386be 0xcfc16544d3855e) (w 0x24e649c8448932b 0x24e41a6834908f5 0xb7635e82dc9273 0xa7c14e82fd0ed5)))))))) (q (q (q (q (q (q (q (w 0x29400f80a2932f 0x266621483d4803f 0x219e24488670915 0x120c4cdc36505e9) (w 0x5fe15e817e8907 0x267609e83850891 0x267e27985630fb5 0x1fa627985630fd1)) (q (w 0x16324d0c363042d 0x141c48549a389b6 0x24061698900934b 0xf3a4d3c2d31081) (w 0x22523f6c4470fda 0x1a415449a98b6a 0xf5c1b182f480d3 0xb4423d49ab87b2))) (q (q (w 0x13cc2cf49ad89ea 0x5fe15f817e935f 0x1e7a42ec85d0b0d 0x121424548dd91ba) (w 0x117c23844858912 0x5fe0bf83c69363 0x1f924d9c2d307a5 0x117c24249b584ce)) (q (w 0x3542f049b78926 0x19a418d869b01a6 0xb3c1a983589373 0xd4e3e887b109f2) (w 0x24aa1acc6b108f5 0x200429346b188b6 0x24ae27988c31003 0xefa4ddc2ad077d)))) (q (q (q (w 0x16e42d449bd8766 0x270615e83be937f 0x23d24e1c0611201 0x206c45e49c580c2) (w 0x196418148bd8f62 0x272622d8466938f 0x49e093812b0231 0xfcc20383af0fd9)) (q (w 0x21843db85868257 0x11423dbc3f9099a 0xbc1e049cb8b9a 0x4ec225402f877e) (w 0x273e28785aa939b 0x274606482bf078d 0x5f24e9c4230b55 0x99c2ca49d5838a))) (q (q (w 0x2766289848e93af 0xf0a4edc2670b21 0x10d42d549dd857a 0x9942c7450d8a1a) (w 0x277e273856d0b1f 0x157a4f0c5eb0d51 0xd8c1ec49e3894a 0x16bc37143d987ae)) (q (w 0x279e24f855e93cb 0x27a631b86a508d1 0x157a4f5c4930abd 0x2d431649ed8b6e) (w 0x27c61d983d493df 0x27ce1ea804d07ad 0x27ca4fac33f09d5 0x38c1ee49f78766))))) (q (q (q (q (w 0x27ee26d847093f3 0x11424fec0651081 0x1eac29349ff828a 0x13a40be47ab88ca) (w 0x280e2dc855e9403 0x1f341e3846d0abd 0x169426085a88f9b 0x1696254855e8983)) (q (w 0xf72502c13d10d9 0xfbc08642ed85da 0xe3418a43ef8ae2 0x27ce2a989f2940f) (w 0x114a504c4210ff9 0xaf41e34a0b884e 0x25be26d896e941b 0x277222ac42508a9))) (q (q (w 0x154c2c64a0f876e 0xce419d8a11877e 0x28560a484569427 0x265a50bc15308ad) (w 0x1dac1c1879f0f66 0x172c2af476b8542 0x1692254c4a90f67 0x1f405349978b7e)) (q (w 0x12c250dc3a11433 0xaf44de44b1832e 0x287e1dc83d6943b 0x155c23989d508dd) (w 0x283e0608a0e93ab 0x114a510c2890451 0x17144024a2386e2 0x289e3088158944b)))) (q (q (q (w 0x28820e1c1c302f9 0x11ec0c184f11096 0x1bc186484b88fe 0x28ae0ee84609453) (w 0x704516c03102f9 0x15442388a2f88de 0x75c0c44a318b1a 0x1fba0c4c47b08fe)) (q (w 0x171c2ca4a338ac6 0x9844b14a3584ce 0x4400949638366 0x4e38c8007001a) (w 0x1c661c583970019 0x6ca140c2811129 0x16442c681c70496 0x19be337821e8497))) (q (q (w 0x20a21dcc3b91331 0x1612414c56304b2 0xdb417b499984ae 0xd2415b4a3783ce) (w 0x28ee26384669473 0xf3a46fc19111bd 0x17c07b42e585ca 0x28fe2838894947b)) (q (w 0x29062b1840d0b31 0x3da521c3851081 0x3b41e94a458272 0x1cb41188736948f) (w 0x1cde1d683c08e5b 0x13aa40cc24f1031 0x157a524c3430392 0x154c1e24a4b8b82)))))) (q (q (q (q (q (w 0x293e05a88ae949b 0x115a528c50f0db1 0xcb42014a5386ba 0xd242a2885294ab) (w 0x8444764349928e 0x295e13b89a8928f 0xaaa462c8c51185 0xa8c0ad42ab8546)) (q (w 0xa8e292893c82b7 0x28fa49ec5b513bd 0x82449a49df8b62 0x28fe2d9869c926b) (w 0x2142412c32d1049 0x104c1a94851836a 0x29662d787ea86a7 0x1dba1a9c37506a5))) (q (q (w 0x9a252dc74100d6 0x2ec05b4a5d88b6 0x440ae40b78e5a 0x1c0437d87108177) (w 0x1bee524812082bb 0x193415a47018b2a 0x5d411047118cd2 0x61c02a81a094bf)) (q (w 0xcfe19f8594830f 0xf42530c3a508ad 0x298e16983b101a6 0x11ea4f4c9e90441) (w 0x299622d847b85a6 0x1a3a533c0d3079d 0x29a626388610daa 0x1192535c2d307a1)))) (q (q (q (w 0x29b62a482af0992 0x29be21a842d0cfd 0x267a538c5150b59 0x294c2284a73898e) (w 0x29d61ce845294a7 0x29de0e781d70a5d 0x192a469c27d11a5 0xafc5144a798d42)) (q (w 0x15a420885989453 0x29f632b82b694f7 0x1cb42088413100d 0xe7c1c9800694ff) (w 0x16ce2d989329503 0x111a541c5570789 0x138a542c449065a 0x1cb433844e38e5a))) (q (q (w 0x18ee396863a8ce3 0x22e9c72d0ba5 0x1cb428240018e5a 0x178639685e08a0b) (w 0x140a2ecc72d0bb1 0x1cb431545038e5a 0xf9e39683e68c57 0x146a313c72d0c4d)) (q (w 0x1cb428e451b8e5a 0x69e39681a68a3b 0x35a34dc72d0d35 0x1cb440340d78e5a) (w 0x7de39681f6900f 0x1362498c72d1261 0x1cb44dc44d98e5a 0x19be396866e9373))))) (q (q (q (q (w 0x2954342c5df0d09 0x2956281862a8e5b 0x14ba543c2d708fd 0x10342cf4a898706) (w 0x2a2e2f0831a8b3f 0x482546c1510535 0x88208fc11f0246 0x29444d4412382da)) (q (w 0x7240e3812094a3 0x235e46b8464838f 0x1002058c0b1119d 0x19a2341c5d70d06) (w 0x113a467c40b080e 0x31c1e34a8f8676 0x841864a91857e 0x932549c2bf078e))) (q (q (w 0x23aa126c5510ab2 0x124424548eb8306 0x2a5e0b681a4952b 0xade3348651056d) (w 0x1efa328c2f113f1 0x133c40347bf8ac6 0x215e42b86ce93f3 0x115a54cc5b90b4d)) (q (w 0x1944794a9b82ae 0x29f62f08a7c91e7 0x11ba54ec4c70a51 0x199254fc471145a) (w 0xecc0174aa18762 0x1f4413d879e9547 0x9c08d4aa58f62 0x83c31d4027823a)))) (q (q (q (w 0xb4c46e4aa7841a 0x2aa603281a491bb 0x23763d8881b11b9 0x201a555c3e70d85) (w 0x1aac4814aad89ee 0x8c43b046ab833e 0x240e3d88a6a8ec3 0x624557c5030c25)) (q (w 0x2ace0b282229563 0x11f255ac2cb077d 0x1a8435789c90332 0x1e7c2a4847a956f) (w 0x290437986770d5e 0x10342214ab9881a 0x17d255ec3831577 0x20ec4614abf917a))) (q (q (w 0x1524357847a9077 0x13cc461883b0de6 0x5b410e483b85a6 0x207e40f88609583) (w 0x28ea561c04905e9 0x5f251dc45b02da 0x2e45454ac5805a 0x2b26106821c958f)) (q (w 0x2b2e20784fd0b31 0x2952566c0bf0569 0x10441e64acf90a2 0x11fa568c2d3075e) (w 0x36c3e4447f8c76 0x112a109c3b70426 0x1f261bc83050662 0x113a569c0650609))))))) (q (q (q (q (q (q (w 0xfcc38743a5874a 0x178256ac4470892 0x160a56bc0d301aa 0x201c56cc56704a6) (w 0xfcc1bb880695b7 0x2b7e27d862695bb 0x230a456c0e51159 0xff44494ae18ac6)) (q (w 0x2b8e03a80a69127 0x275a3b0c7610f25 0x32433947938b92 0x2b962a1847c8ce7) (w 0x11f2573c4f31186 0x110a574c1d503b2 0x3540794aeb8706 0x109c2d94aed80aa))) (q (q (w 0x178416d83d08b67 0xd444c44aef95ae 0x562578c413079a 0x2bce0d081a5039e) (w 0x68257ac05f0349 0x9f44914af7807e 0x164c2b0859895f3 0x2bf6293878e95f7)) (q (w 0x18fa57fc1010259 0x24420d3c25b034e 0x189a31fc95704c6 0x6dc1114911944e) (w 0x15a418d495782ce 0x1460428050944f 0x2c062b582410b39 0x7bc0d181d70a55)))) (q (q (q (w 0x1244283890e8a57 0x2c0e1338722921f 0x2c160f881ef0c4d 0x562564c2531591) (w 0xb3c169831b0c2a 0x2c1e133829a8c2b 0x2452584c5470b01 0x136c402824f1566)) (q (w 0xe601c8af69567 0xf4401d80350341 0xa40e140358072 0x9dc491403988ea) (w 0x59c12a82228387 0x117c2838a949247 0x2bde13b85a8952b 0x16616a80590601))) (q (q (w 0x9ca180c4e702f9 0x1d840d942738ec2 0x1f863b087e08367 0x9822edc7610bb5) (w 0x1d8442342618ec2 0x23463b088d0908f 0xa0a36cc7610db1 0x1d8400342838ec2)) (q (w 0x1b763b086dc800f 0x32377c7610ddd 0x1d84008400d8ec2 0x25063b089408023) (w 0x25ca485c7611215 0x1d844bc49738ec2 0x26963b089a492f3 0x92a4aac76112a9))))) (q (q (q (q (w 0x1d84140424b8ec2 0x1c663b087188503 0x2a024b1c76112c5 0x1d8405d4a818ec2) (w 0x1d863b08a508177 0x51e0a3814f0e25 0x1c4e00380110c51 0x1bf60a581430df9)) (q (w 0x1c92528c4f10a7d 0x273a392c143029e 0x24dc0c44b0b8516 0x16142a3821c8313) (w 0x1ec03e84ea926f 0x29c2586c1210b26 0x22c04e4a718516 0xa1413f81b2961f))) (q (q (w 0x2c4e3d887a09623 0xc3a58ac1c10b29 0x15941f44b178676 0x1c4e006871287d3) (w 0x1d6258cc4f70a5d 0x17144744b1b829e 0x2c443d281b2963b 0x2c7e27d85288f4b)) (q (w 0xa6a590c32d05f9 0x36c3b74b2392f2 0x28dc0984b2581c2 0x2ca6285848a964f) (w 0x2cae1c9839f0cfd 0x14f2596c4250cfd 0x4f438345118a22 0x2cc60528706965f)))) (q (q (q (w 0x271e1a982cf138d 0x6ca599c4f311c5 0x21f44354b3589ce 0x163419d8a1490fb) (w 0x24bc58f4a158d16 0x6d60da8528925f 0x17b258fc3a71181 0x2cde205837705b2)) (q (w 0x26fa4fcc4cd13f1 0x40c33f4b3984fa 0x14c41a685289677 0x2cf632f8302869b) (w 0x2344131850f0bb5 0x2d06169891e967f 0x2d0e0998a370b59 0x3c25a2c2d51515))) (q (q (w 0x1c3c2214b47910e 0x1e7c2a183589693 0x112a1acc83b05a6 0x8a25a5c13d0712) (w 0xe7422b4285850a 0x2d3e0a78450969b 0x4625a8c42713fd 0xb645454b538206)) (q (w 0x19742934a8b85b6 0x172420687808cbb 0x4ba5aac57b0fee 0xbcc2474b3b9676) (w 0x1454145889496af 0x180e2ec86028517 0x101420689330f35 0xd6627983589267)))))) (q (q (q (q (q (w 0xb6c45e85f501e1 0x10d43894b5981aa 0x21fc2244b5b885a 0x25a4242487f8a4e) (w 0x1d74249875a92d3 0x23d603188f496bb 0x1d8a5afc38511f1 0x1d6a5b0c75b0942)) (q (w 0x9ca5b1c755094a 0x2d9e2d48b65927a 0x242a275c8e509d5 0xda437145358a6a) (w 0x21ba371c56d0b4e 0x7e436e486f827a 0x4f451e46dd8536 0x4f443687a31217))) (q (q (w 0x8241d38a50947b 0x6943088b0494a3 0x93c1114b6995e6 0x76e0ed8b2896d7) (w 0x1d0a491c9230ce1 0x2ca611a87438462 0x206611188190c95 0x6ca5b6c4e104e5)) (q (w 0x221c07948ed91da 0x25e4284853e96df 0x15bc2b8867f12d6 0xaec516858f0e72) (w 0x117c26d846f08e2 0x1b643f2458f892a 0x24f413989a90a2a 0x79c418493d8e72)))) (q (q (q (w 0xd1e1a3867e9063 0x11ca42dc4c510b5 0x14e2180c46f0602 0x269428389df16da) (w 0xb040bd8472945b 0x2db6025848c82f7 0xaec05d838d0a81 0x11c4237856f12f2)) (q (w 0x136c478896f0aa2 0x145628a89a88177 0x150640d87d115cd 0x1f7a478c49b1459) (w 0x26a6099812d0836 0x1b6413282730a29 0x8a40c888ec8a2b 0x6cc418848c91db))) (q (q (w 0x23b410882250f7a 0x89622f8a9f0b12 0x1f433f838f11fd 0x46c090810301fe) (w 0x2ee25180ba891b 0x88a2c4c7e11645 0x25bc4bc47bd910e 0x215615d88549063)) (q (w 0x142c28483270365 0x15442b78571090a 0x6ca476c4df09c2 0x25642ca896f89c2) (w 0x28b62c885510ae2 0x2b9e24c849b0eed 0x19fa0fec1fd1181 0x46c09081030102))))) (q (q (q (q (w 0x23064a381b28103 0x1faa4a3c6a51391 0x6f42384b238b62 0x15bc2c941bd953e) (w 0x83c106847e88e3 0x2dc616687ae88ff 0x26c25b9cb110265 0x15844b449b18922)) (q (w 0x1b1c29449698aa2 0xbde17b889496eb 0xd630c86750069 0x242a59ac5711669) (w 0x2c444604b778bee 0x1632460c59309ce 0x154454f4b7989ca 0x15407a4b7b8b1a))) (q (q (w 0x1644145826096fb 0x2e0619d868a96ff 0x9842c88b350b29 0xbde37182f6966b) (w 0xa125c0cb810b19 0x64c1794b838322 0x2e16230848b0912 0x223e2738b15111d)) (q (w 0x1b5a540ca81003d 0x13d4556461f8c3e 0xe6c03e8344955b 0x2d5a58ac4e50576) (w 0x2d5e04a809103ce 0x1362469c5bd11a5 0xa7c53e41b98372 0x23b624c88ec89b3)))) (q (q (q (w 0x27e215bc29f056d 0xa7c54549f9896a 0x2a2e25b8aac94fb 0x18fa0f0c1e116ad) (w 0xdd44e3463f84fa 0x185616a8614938f 0x1232556c5bb167d 0x16ec31f448d8282)) (q (w 0x185614f86148c7f 0x2302556c2671559 0x15c44b748c184c2 0x98613085910b2a) (w 0x28524a3c9470c6d 0x1554114496f8ade 0x2cb620d8b2c967f 0x1e924a7c94f0e81))) (q (q (w 0x1423d2cb1111fa 0x2aac27748fd85d2 0x2aae0b5822089df 0x1fea30fc61f0349) (w 0x178432b8a39119e 0x145c43346578bb2 0x2cb4229445d88ba 0x16fc4b04867828a)) (q (w 0x2d5e20d84509473 0x28be22f8a2f1361 0x226a5c3c5510b21 0x2e26032889b82da) (w 0x5b440886a11031 0x1f163e280f09033 0x83c0698b470441 0xec406987c4968f))))))))) (q (q (q (q (q (q (q (q (w 0x1eb63d680f08f8b 0x29e25c5c0d5079d 0x2dd65ba8a799022 0x1cfe3a08a4b0e7d) (w 0x1a2a01bc03702b1 0x154c4dd41598ade 0x714016817e9377 0xaf4419846f0602)) (q (w 0x178c1da867e82ff 0x12240d982e10ae2 0x71442a873911be 0x117c15e846f1066) (w 0xb41e342e1892a 0x117c24a817e8bc7 0x136c5178a2491bf 0xe4c2274a2f8922))) (q (q (w 0x1f4444b8220971b 0x2e3e34c868d0bd6 0x142415c0c31055 0x64c17480e100ce) (w 0x20de24f883680a3 0x2e4607b88190bed 0x1d6c3aa8b9380ca 0x2e5e2e18b958462)) (q (w 0x2c0c1308b8703b5 0x8c43b1872f0e46 0x2e5c09b813b0b86 0x34c1598aae83b7) (w 0x2bb407986d715e6 0x1942fb86190cb6 0x1d540b6881904c3 0x170c11887510eb6)))) (q (q (q (w 0x1d0c23c81db155f 0x8340e781b883b7 0x1a6411088ab0f92 0x204453c861d0cbe) (w 0x25242fb85fb0bfe 0x2e5e0b6806501ee 0x1b8a5ccc2310ec5 0x26ec1344b9b84ee)) (q (w 0x1d0c5578b9884d3 0x11e441b81db0932 0x15ec3c1855e83b7 0x284c0ac87129377) (w 0x8c43ac845714a6 0x15ec3c18b95026e 0x279c4dd84990e86 0x76e2bd81db0f06))) (q (q (w 0x1cf23d1c7a301e1 0x6f446a4aaf8462 0x139c03d8b851326 0x279246ac45f0352) (w 0x1014206876910f2 0x13943894b8592fa 0x16442ca85170ade 0x4ec3918b03166a)) (q (w 0x1d540328383170a 0x170c11887630e5e 0x26ec0bf89b71472 0x2abc0ed845f0926) (w 0x76e28a87e482ff 0x1c1a0bfc17f1069 0x112402f8b8f14a2 0x14fa28ac16d12fa))))) (q (q (q (q (w 0x82436c853f8a16 0x93c51649419282 0x29462fb88110446 0x294448589410e0d) (w 0x23c43cd851506e2 0x24cc39c877715ce 0x1e5c2bd8b9702da 0xc9416181248a2b)) (q (w 0x136c23781bd0a72 0x49622f858f0922 0x1c9c13a8209160d 0x4dc09e813b0e0e) (w 0x1e5c09287890a2a 0x4963a0871b0e96 0x17ac0a58b6b0db9 0x112402f86990e0e))) (q (q (w 0x1e240b6873912fa 0x2942fe8884837b 0xa3c111808b0c72 0x52c36e824f0db2) (w 0x6f41b883890e0e 0x1e240b6873904ea 0x79c25f41bd9266 0x11241b8830f013e)) (q (w 0x5940118029171e 0xb84419830109e2 0x117c3a58495057a 0xe0c4be40298f36) (w 0x52c01441e780ca 0x1c1c0f387770053 0x1d2c0de893d147a 0x147c499871b0e82)))) (q (q (q (w 0x15c44074125824a 0x99c2c8829b037b 0x4f409d872704ea 0x49638d8125026e) (w 0x13ec3078037033d 0x14143108a790a46 0x16c34c868f171e 0x5b44be844900aa)) (q (w 0x132c580825a806f 0x19ec53c866d0dee 0x195c1e683f50cea 0x193c387893b075e) (w 0x174c2f084d90c7a 0x79c2bd805500b6 0x1561bb837f0f8a 0x25242fb852514f1))) (q (q (w 0x5b401b805501ee 0x1f143b687910f12 0x11e40f387770052 0x28f438385b50e96) (w 0x1d045aa857b0fee 0x1d9409285c70f2e 0x23f2014c17f0e36 0x30c592876f0326)) (q (w 0x6f424640378192 0x1561338707161a 0x324061880d006d 0x164a01bc70700aa) (w 0x884262854b04d2 0x98440886a114f2 0x1e240b680370eee 0x1d9438d876d08f2)))))) (q (q (q (q (q (w 0x241a02ac2670f2e 0xaf44198301005a 0x227a0dec45f092a 0x122a12dc2c90bc6) (w 0x1dbc112819311aa 0x117c39c825b164a 0xefa112c82b037a 0x8a42c9855b08da)) (q (w 0x2c943b78193167e 0x15441582250ce6 0x4ec393827504ce 0x28f43838029026e) (w 0x171c5aa85b50f2e 0x1d2c1e48439024a 0x5fc3b287410e36 0x1b6414a853e8053))) (q (q (w 0xe8c3ff849b145a 0x17dc4a740558b92 0x1e2402a87771032 0x1d043a58739145e) (w 0x1f9c53041258b92 0x3dc3bb805f0e0e 0x8963c08741129e 0x1f9c4728b2d08a1)) (q (w 0x892130c7810b92 0x1e22112c7810b92 0x35433842699032 0x23840b384f105ca) (w 0xa3c11181cd0322 0x172436e824f0db2 0x1f443d885f71022 0x245214ac2750bea)))) (q (q (q (w 0x14c41568165098a 0x7cc1c388f51292 0x2c42ae42e180ca 0x4c406d822707de) (w 0x1b64202808b0266 0x1b7414a826704be 0x1db43c887e704ea 0x1e040ed879b0b92)) (q (w 0xb8438382278e72 0x117c2fd86cb0cbe 0x1e042e485f704d2 0x17dc13488df0eee) (w 0x1d2c0928797044a 0x4963c085c90e82 0x1b6428581e103d1 0x9d4114829b0ab2))) (q (q (w 0x694068818303d6 0x17dc30c80f31156 0x1ddc0b680651032 0xf2451780550f12) (w 0x17243a0874b0e72 0xc14292866a80ab 0x141431b82b30d4a 0x34c106860f0442)) (q (w 0x3cc0d28b6915e6 0x17dc30c865b15da 0x1e443c4826902da 0x2e0a112c0650eda) (w 0x1b6406881e11352 0x89c36e80f304ce 0x1e042e487390792 0x89e13a877700ca))))) (q (q (q (q (w 0x219c247835b0cfd 0x13940c881dd0ade 0x1e4c59a829b0b22 0x1c1c09c872704ce) (w 0x172439c8275044e 0x117c13081370f02 0x17243b28479044a 0x1e5c13087770f02)) (q (w 0x1e04092813700aa 0x1c6c3b287410052 0x1f3a014c17f0e96 0x1b6202ac56d0d0e) (w 0xd2422441258116 0xa7c150885282ff 0x89e0c881b2844b 0x482134c1450749))) (q (q (w 0x4ca14ac0790192 0xa86212829f811a 0x19fa170c8ed0b21 0xc062a9856f0e16) (w 0x29321a4cb3d0bf5 0x8e43b2402b8056 0xa6014822d0747 0xe9612882550c55)) (q (w 0x1a6c1d78a6d0cd1 0x1ec42068353079e 0x122e19c82ca87df 0x123639781db0ed1) (w 0x208224dc20d043d 0x30c3b744bf8186 0x115c509801289b3 0x10e40a38b5714a6)))) (q (q (q (w 0x51e4478b7a8027 0xa9228ac517091d 0xb0c193800d0022 0xaa41e245398592) (w 0x3400389730022 0xabc5a2453f864e 0x1afa2c7c3050606 0xf4c172869b06a2)) (q (w 0x18f60b68af28bc7 0x19a41e2837b11e5 0xf3c34d83ad075e 0x1c94511858e8caf) (w 0x1a1e20284110826 0x1c9c13387cb0b21 0x1a6e01480bd016a 0x1afe3d88737079d))) (q (q (w 0x1c961c188af12b5 0xe2404c85f10d31 0x6f401b886d03e6 0x48403a87250eee) (w 0x2d407780ed0286 0x8b43a087810052 0x1b5a01bc79704ce 0x7a203ac065115e)) (q (w 0x64428b81f9011e 0x1bec23889630cfe 0x2c4403a8777037a 0x544090807d00f6) (w 0x17d432c886f0e0e 0x8b43a080370d7e 0x2d543c0879704ce 0x171c3b287390e4e))))))) (q (q (q (q (q (q (w 0x2d405e869b0b92 0x3545be40378052 0xf3c0ec827a80eb 0x1d2a047c5e305ca) (w 0xed41f84099806e 0x262238c56f037b 0x27ac34b45178472 0x18f40c545f18b82)) (q (w 0x174c282864f0c1e 0x1b5c55e82d50662 0x196430b806510ea 0x8c43ac469b8d1a) (w 0xfba37dc5f10d7f 0x1cf43ad86571112 0xd4425d82250462 0xb9427889b707a6))) (q (q (w 0x1bec3e887b1081a 0xfbe118875486a3 0x178a32bc5c313ce 0x9ec0ec865706a2) (w 0x103423c83cf05ca 0x1bec3d882250fa2 0x16445ae896884f7 0x8c439e8b030c7a)) (q (w 0xe0c22486990c42 0x2e6420685c308f2 0x3b4282860f07de 0x89413d80d501de) (w 0x2e405f87b10fa2 0x2f437d85c313ce 0x1a6c39e40ef816a 0x2e6423c82310ea2)))) (q (q (q (w 0x2d437d80ef07de 0x170c4f380b9017e 0x2c0c1708a3481df 0x126411889bb0e46) (w 0x2f404c85c301de 0x23a077c5170052 0x17c2047c7b10fa2 0x1d0c04c42259472)) (q (w 0x15b45bf40ef81de 0x124c22e8b3484f7 0x484380856f0686 0x50c4eb8591170e) (w 0x1cec2bd879d04ce 0x2f439480b5006e 0xdc51c80ef0052 0xb864bd80f4806f))) (q (q (w 0x26d405e871f03b5 0x92a01bc029006e 0x1cac2d889df131e 0x13c443f41db8ada) (w 0xa0c44a8351880a 0x1d3402a824b098a 0x1d3c2b6872b0af6 0x1d24390813b0706)) (q (w 0x1cac0ed828b04f6 0x1d3c2d789e70e8a 0xdc04c82250e8e 0xa601480b501de) (w 0x104402ac3af079d 0x14bc2688ade8133 0x19a4582837b0a62 0x8c4014871a81df))))) (q (q (q (q (w 0x201a014c0290e1a 0x21404f41db87f6 0x9ee15283be844b 0x4419382838552) (w 0x1176006828b800e 0x115c5298325073a 0x5260a485c50ffe 0x12663368a4f0445)) (q (w 0x1622268c3e70d71 0x16442ca857109c2 0x136c51880ba8a2f 0x1c7205dc4a30e72) (w 0x83c49845898476 0xed41df45e38446 0x2c8c13b87608be3 0x2f4391463d8e72))) (q (q (w 0x8f610c823c8caf 0x20443d887c7043d 0x1a6e07885f70bea 0x3dc3838053163d) (w 0x1e2440c85f71216 0x1ae63a082190176 0x3dc2fb88111245 0x1bee09d80bd00ca)) (q (w 0x1c0640c8b770e0d 0x2ec35c87890296 0x1a6c06a86fb0eee 0x86438d80bd0276) (w 0x1c9c12787910eda 0x73412f897904ce 0x8b43a087390db2 0x8b43b240bb845e)))) (q (q (q (w 0xb3c1fa858e8d73 0x2d7c18184450566 0x1d92222c063070a 0x50c28b458f845e) (w 0x1f7c148812c8df7 0x10b451b81e30452 0x1d9406881c30502 0x1c6c05e813b0d36)) (q (w 0x994127827d0e4e 0x1dd20f1c7390db2 0x1c02140c705070a 0x1d043b2827512ce) (w 0x1ce437d8727017a 0x1843bb47018e36 0x129450147058e0e 0x2d644a389228e3b))) (q (q (w 0x1d6c05e813b02da 0x1d4439e875f0e46 0xbdc0e6875d0e1a 0x13144da8597091a) (w 0x8c43f2824f0f9e 0x15b454c84f10476 0xaa406783c4839b 0xc9c0088007001a)) (q (w 0x582246c4e50a72 0x5862ae83c5015a 0x1f3c24682390399 0x10b4371823b136a) (w 0x7363a1827d13ca 0x1f1a38fc54d10a5 0x3da390c5f50f62 0x8c439143498692)))))) (q (q (q (q (q (w 0x1ca6118875a8e4b 0x8340fbc1cf03ed 0x48c4ab81a1088a 0x204430e865f0d32) (w 0x25242fb85fb0bfe 0x1d54206806501ee 0x2d1c3a887690ebe 0x8c40b6813b017a)) (q (w 0x1c9439488350a3e 0x1cba222caaf0b4a 0x99c28b87298462 0x157a222c4450286) (w 0x8ec22245178942 0x1ef407b44458a2e 0x18ce31983028a2f 0x248a395c011019d))) (q (q (w 0xab4335472f95da 0x1cbe05e872e8e6f 0xe7429f80070e55 0x1ffc22b8a53064a) (w 0x1cae0a482670522 0x14f239dc9e10445 0x1d0e1c88b1d06d2 0xf1623a8ac50789)) (q (w 0x97c36c89790a21 0x5bc159846884bf 0x144613386fa82df 0x114a286c27d0a19) (w 0xbc55a44538a66 0xc9c006827a8a67 0x154c06380c11426 0x285434b845712de)))) (q (q (q (w 0x554529427b82aa 0x1bee05580ce82ab 0x14ca0aac15504f5 0x16542c884df0aa6) (w 0xa4422b427b8e56 0x1cae2c88b8109bf 0xefc50984df067d 0x9ec39585530a66)) (q (w 0x1644236896484f7 0x1234508446d8b2a 0xc9c15444df8a72 0x154c5bc800d0a67) (w 0x137c1df882b0ce6 0x11b452544df8a72 0x11561c8845488db 0x28a395c0490265))) (q (q (w 0x2d44ee47458296 0x230c123826c8e8f 0x15141ac4247935e 0x25942c843599076) (w 0x100e34284028e93 0x5b456085e30cd9 0x1a1602d8ad68bc7 0x22a23a6c05b0ea5)) (q (w 0x1ec40bf474f80b6 0x764280417f8fa2 0xf415b45018b32 0x12ca15bc3cd079e) (w 0x59423a847708be 0x14c40d282ad098a 0xbe40f9806311f2 0x111c1fa870e80c7))))) (q (q (q (q (w 0xde418d45998892 0x1d862798a7a8ea7 0x1dd625b8a650f15 0x12d625a84b715f9) (w 0x24242ee81d705b9 0x62a16ec77514ca 0xbf618182fd0032 0x1dd605f80b90bc1)) (q (w 0x1e2e25382bd061d 0x8823c9c4f108f5 0x1d1e105855b0e8e 0x220a3cec2d310e1) (w 0x17240aa47bd876a 0xc54022830a82ab 0x1f9607082288fbf 0x203606a82db07a5))) (q (q (w 0x2ac21d8c3b114cd 0x22f2410c2d314c6 0x227241dc0d505b6 0x183c3098505016e) (w 0x183e0f98af4816f 0x1f92137c26f10d1 0x2d541ac46138326 0x1fdc3bb878d0f2e)) (q (w 0x1f962e185c70af6 0x1faa434c23b0b1d 0x18f44da893303c6 0x2d6a0f1c7e50eca) (w 0x165c43c89bf0462 0x78c0e6898b0ada 0x1e020e6c7e510d2 0x7360e681e38d7e)))) (q (q (q (w 0xd643cb80bb0e01 0x1e243b2879b1266 0x18f620683588177 0x111411887630ed2) (w 0x7343f288690176 0x8c43ae40bb83c6 0x2ee05d878d039b 0x2ee05d83ef0eed)) (q (w 0x2ec0f1cb290e95 0x1ec440d88208177 0x18be28d862e888b 0x4e2e281490025) (w 0x12bc0aa8a4b0e35 0x9ea009c0bb0026 0x1cfa0a4c0bb0b8a 0x2e434341558872))) (q (q (w 0x2064330816f017a 0xd6435686b30d42 0x10e42d9879b1682 0x1d943c8876d00ca) (w 0x157c3c4879708b6 0x52425787e502aa 0x9ea009c0bb0026 0x4c3c681498b82)) (q (w 0x5243bb40138176 0x1d2a009c0bb0026 0x4e05d80130292 0x4e00982350be6) (w 0x4c2f9858f0051 0x2ec11a80288177 0x2ee05d823b0026 0x256424481ad0365)))))))) (q (q (q (q (q (q (q (w 0x169c2a885730aea 0x9dc2dd8507134a 0x1e3c1c184b48293 0x5be118875e82ab) (w 0x4944b341ad8f22 0x272a092c2750266 0x96443144b582a6 0x2e322d9c13b07fa)) (q (w 0xcdc03b45c5884a 0x1a1e06880f280ef 0x138627082650b29 0x2d5a380c41915ed) (w 0x13aa39fc5c9029e 0x16442c687ff04ca 0x8ac01485c90026 0x294c24644eb845a))) (q (q (w 0x13ac11589db0b1a 0x12ca275c5c90e7e 0x8c414785390e86 0x9942c583c5028e) (w 0x8ac2a8822d0e7e 0x51e2a989c10b92 0xa6c38381eb1385 0x1ddc3cb8b110dba)) (q (w 0x139c38d878d0f36 0x51c2ca846d144a 0xa42b685531382 0x51e27585c90456) (w 0x4c1188a530601 0x13ac0a3822b0052 0x1ce2009c5c9045a 0x8c43f341478462)))) (q (q (q (w 0x4e0a380130872 0xecc55180cf0781 0xcfc5298326828f 0x26f40a3826702a6) (w 0x51e2e4800f0e66 0x25744aa88c90549 0x26f4551827b12da 0x1de439f85c90766)) (q (w 0x73c0d242658462 0x73e0b680651156 0x4c115814704c9 0x107426f41478e7e) (w 0x1de41d98aa3119a 0x51c2e4873f0462 0x14f2009c0130456 0x57c113414786ca))) (q (q (w 0x4a0afc45f091e 0xe8c39e4013845e 0x39c06f82a4844f 0x1bc455b86f281bf) (w 0x116c57084f30fd2 0x13c54a422b898e 0x14e41df404f921e 0x18e1c3806284cb)) (q (w 0x11ca180c37f0e69 0x234409043278926 0xe8e545852686cb 0x134c53583e505b9) (w 0xd2c35087b11036 0x3d431985f70bea 0xb4c22d84790f5e 0xd2e2d782f685bb))))) (q (q (q (q (w 0xf1616983830bd9 0x1dba1f2c3311641 0x3c00287090476 0x18d441444b38016) (w 0x13ae1ad82f489a7 0x2c00780050edd 0x2e12c8680800b 0xcfa007c62f03e9)) (q (w 0xad20fac5c304ce 0x22d452f433f8ca6 0x162e0ba88110d42 0x2d42002c7290009) (w 0x10445c5458d8b6e 0x2e42008503075e 0x100632a80bf017a 0x16be2de814f1415))) (q (q (w 0x17b607282750451 0x1192317c0e50f49 0x1414142fb85f6 0x119620f83d48507) (w 0x71c23a81c111b1 0x71e15483be8383 0x201a23dc4f308f5 0x15141e84635925e)) (q (w 0x5f4011830e8ca7 0x211c23781c50676 0x173c1d48a9a861f 0x1b7605c85048cab) (w 0xa2e1cb87190515 0x24da112c0670449 0x1a5a1cbc8110f6a 0x15c22246978f9a)))) (q (q (q (w 0x22440d2405d80ba 0x1c261fc844a888b 0x194170471986f2 0x1ca625087b285c3) (w 0x54405383610139 0x1cce0a1812086c3 0x1cd625084dd08dd 0x208a39fc45b13d1)) (q (w 0x17ac373821d0a8e 0x131c4e486a90d4a 0xc401683c28e87 0xda41ea402d8766) (w 0xec07a43698912 0x2db40ca405780ae 0x2f412c8222832b 0x3161db80c48787))) (q (q (w 0x9ea39fc16d0e7d 0x105c50f427b8b92 0xc9e22f83268b93 0x27f23a5c42b0a71) (w 0x10344b8478f8276 0x255416f80068f67 0x1f3616183c685bf 0x18ca371cb650dc5)) (q (w 0x20b41ea80d1059a 0x1b4c42047e58766 0x1b4e3f2840505c2 0x275a3f2c003019d) (w 0xecc1df802f132a 0xa344e547eb8b86 0x173420f85ab051b 0x27cc24184649033)))))) (q (q (q (q (q (w 0x16a2232c41f0aa6 0x17344f68465051a 0x1f8a146c819083e 0x1b9440d86a305f6) (w 0x110a17dc45b0dbe 0x234414d441f909a 0x120e219863e88cb 0x176a3f1c5cb12c1)) (q (w 0x176e46882630a16 0x20c240cc1f10a61 0x1572410c1fb0db2 0x2ac05683d707d6) (w 0x117c1d983c1015b 0xfae3d1844a87af 0x4ba3d1c0e507b9 0xbca411c0e50286))) (q (q (w 0x16b2027c90f009e 0x171c41042f3964e 0x20c62da8b669043 0x1a2371c5b50dc5) (w 0x824546406980e2 0x1406280859c80e3 0x18ba420c5b11315 0xaf440a462f8282)) (q (w 0x20b405582a6902b 0xeea153c9f113ee 0x2c0413641098212 0x158c2ce898903b2) (w 0x2d321ddc6230c8e 0x243f2459d8b9e 0x1f9616288b08c47 0x21da051c0850145)))) (q (q (q (w 0x21360fc86ef11a2 0x22c2260c5730981 0x16ec35d48698592 0x92c0f288428d77) (w 0x18b2125c56d0b52 0x210e1d9802f054e 0xbb2125c5b10495 0xcf422742ed81c6)) (q (w 0xafc06f82488b63 0xafe05f86dc8493 0x8920bfc40d02fd 0x9c457f42258736) (w 0x4b2138c1410dde 0x84408082290d12 0xe601c83448737 0xf4c1e685490311))) (q (q (w 0x11ba0c4c81b0f62 0xcf401c46898a72 0xefa19ec3430682 0x21b651086dd8ab6) (w 0xa0c02681930a72 0x64c17789d890df 0x1a24500832685df 0xc9e249845f0a72)) (q (w 0x10da344c0bd1489 0x176221bc31d0642 0x2622438c74d00ea 0x4c243bc7a703b2) (w 0x213405348838202 0x22162da8b9a814f 0x1da286c5bb0a19 0x85408440778376))))) (q (q (q (q (w 0x5360a682a08213 0x1c020ddc5c108d9 0x170434b42158ae6 0x11b62e385108543) (w 0x208a1b4c2eb06d1 0x12dc268451184ea 0x1c060a087a489a3 0x213212fc5c704bd)) (q (w 0x2e45a347a582a2 0x1cb6196872c9047 0x178a02ec06500b9 0x12ec1dd45e39022) (w 0x18e0cb80628777 0x15dc468810704dd 0xc6c2088500820f 0x21aa25dca270d86))) (q (q (w 0x9643ee45778ac6 0x89603e82248d87 0x11423eec07b0239 0x2a0c239484d8842) (w 0x8a20bbc1770592 0x764240488981ce 0x96c19341d983aa 0x992240c49308be)) (q (w 0x8c43b3488f8766 0x22761da89c09123 0x5fa457c0b914f9 0x5fe2fa85ff0d32) (w 0xbce2b9810305e5 0x22d62b9842d0b51 0x11ba464c16b0bc1 0x77a466c2bb162e)))) (q (q (q (w 0x1a1407b41df80ca 0x1c3c384468581e2 0x2b5420584070636 0x7241a184bc8e13) (w 0x12f620688768393 0x11f246ac2e9130d 0x252a23ec4f7030a 0xb141e348d9859e)) (q (w 0xe6c0c781b291bf 0x23860708b110452 0x23b620383af0ff5 0x80a02ec05d0d19) (w 0xfb4096420380f6 0x8562de821487db 0x1602478c3fd1399 0xcbe1fc8443065e))) (q (q (w 0x13a479c4cf1031 0xc8c260404f8a1a 0x13061b38ac28647 0x1c42199c3310665) (w 0x15cc2d4401b8036 0x23443d28b0e91eb 0x23f613c88d091f3 0x1bbc0ff87e11105)) (q (w 0x220e21788b683ff 0xada45bcb331185 0xa0a15bc40d15e2 0x1f5a483c0c90186) (w 0x12a45cc47d78192 0xa3e14785da8953 0x176e36188870d11 0xf0a443c4a907dd))))))) (q (q (q (q (q (q (w 0x106c1f844d389a6 0x106e06e882c87e3 0x1ff420d87d70505 0x4141ab441b8766) (w 0x1e5a082c5730852 0x1cdc1e34573910e 0xb8c18547378afe 0x4bc1b5812c8faf)) (q (w 0x1ff61078aa086d7 0x7a20fec1fd0db1 0x9b2043c18f010e 0x234447746d98c82) (w 0x7ee0a181fb12f2 0x15e236cc51d0db1 0x6a44c9846106da 0xc7419084808353))) (q (q (w 0x1bfc0d48a9f09da 0x1bdc3918695140a 0x158c2068a410b66 0xa5c14c87630ed2) (w 0x8e44f585cb0b72 0x1214278876703c6 0x1c320d4c49308be 0x1d640d482978476)) (q (w 0x8d44f585cd0eae 0xbc40ca89808353 0x14e40628326832b 0xda431483d70e26) (w 0x124c11c83b3032a 0xb444f419588be 0x6a4249845f032a 0x4ca016c9eb0b86)))) (q (q (q (w 0x2fc563404d809a 0x19dc38f821c832b 0x290437c86f30bd6 0xa661af83aa8353) (w 0x23d2016c2310059 0x21941e943278832 0xa5425f828286bf 0x7cc360860e86d3)) (q (w 0x1c4c16585f086db 0xdb437f839f052a 0x115c1b88681049e 0x2c391815314a6) (w 0x5b417c84c70b9a 0x1cda1d5c75b03c6 0x1a8436a8a79016a 0xfc43a43d782da))) (q (q (w 0x186432d88ab16d2 0x201a01fc16d00ca 0xf5c01f44819146 0xeac3ac868104a6) (w 0x1d7c23c823503c6 0x1d8c26382390e7a 0xa0a01fc02d0eb6 0x48a11ac9d11056)) (q (w 0x17642f5820f0172 0x14c43358b050d52 0xc441b8805b055a 0xba403388d516d2) (w 0x186436382350066 0x94c1eb86ff0e46 0x5b434086cd04b2 0x1cf43af875108f2))))) (q (q (q (q (w 0x127c016875b098e 0x1d543b182391652 0x17343ac43ab807e 0xfc3aa89e70756) (w 0xfc41b8766807f 0x1c8c09d8b908757 0x22842e187eb0eb2 0xecc4c181e304f6)) (q (w 0x1d5405d80650eae 0x1d6c11c873d0756 0xa5c01f8767005a 0x159420387b8805b) (w 0x103459c8768807f 0x204424c40bb880a 0x19436943ab82da 0xb6118802c890b))) (q (q (w 0x1c53a807f024d 0xb203fc3f1028a 0x101c02a402d8fc6 0x1a843da887c80ab) (w 0x8cc0f14145898e 0xfc646f80068467 0x107e1f98565083d 0x2b6a249c9070c59)) (q (w 0x144c4e9449990f6 0x13b61da83c0893f 0x27c2003c0070a65 0xe1c1b64533880a) (w 0x7c40b48aa88c53 0x5a4424881882d3 0x32e06581e282d3 0x111a003c00d000d)))) (q (q (q (w 0x2dbc09146c18f2a 0x19ac19585308da7 0x108400288428657 0x1b4e03286d28843) (w 0x1c4e05e8b6f0d85 0xc8a0acc32102b1 0x2b82191c02d0832 0x82450c471f90b2)) (q (w 0x3742ea473782a2 0x17560a1827d0866 0xda239ec0c90fc9 0xa7a3abc07d121a) (w 0x29342d64795886a 0x9614c80250fc7 0x20a14ccaaf0e81 0x50c42f8b5304c6))) (q (q (w 0x6d423340838642 0x11427541b58996 0x130403d8579013a 0xb145a9853e80f7) (w 0x50403c88b110d2 0x13ae2b387fc858b 0x176229fc3f311d9 0x35406988cf002e)) (q (w 0x3c407b88930226 0x121c2fb868f0bd2 0x5e1fe80bd0bca 0x45609a81150265) (w 0x4d61bf84cd10b9 0x121e2b283f310c5 0x15e657087d31051 0x13823e9c2891169)))))) (q (q (q (q (q (w 0xdec18244e18b8e 0x86406743338666 0x5f610c817c819f 0x78a0c0c2190301) (w 0x3340f145f38be6 0x1f9610c89d4819b 0x78a3fec98503c5 0x86401b417b82f6)) (q (w 0x58610c8160806f 0x9ea246c2190919 0x86426f427b8432 0xa610c802889bf) (w 0xc3a37dc2190df5 0x3140f1430f8432 0x78e10c833c818b 0x188a01cc2190071))) (q (q (w 0x23ac18142198432 0x59c11141a38346 0x135c0e78806867b 0x186030868889af) (w 0x207a23aca8308e9 0x2fc555462380ca 0x19c514876e8d13 0x207e4f083c29033)) (q (w 0xc7a145c38b0515 0x4bc33f808501fe 0x2c9417987950266 0x2cc2144c0050512) (w 0x25fa179c3710712 0x1c1c040813d00be 0x29bc08082250366 0x4b44688741086a)))) (q (q (q (w 0x21e40c7818d0266 0x23743cd87770eca 0x11c0c187390a82 0x1c1a0c1c1430096) (w 0x1ce41c482f304e2 0x1034405418d8286 0x50c0c68183080a 0x11e021804b008e)) (q (w 0x1d0a025c40d0a81 0x13620c1c25702e6 0x23dc00642f393a2 0x42173c2e70faa) (w 0x25b405587d50b92 0x28243fe82828023 0x2ac01780ce8157 0xb9a008c3b30022))) (q (q (w 0x12cc1df82a501b2 0xecc0758a910182 0x282414140ab92da 0x2ac00880c313a2) (w 0x249a008c3b30782 0x2ae0d58707101e 0xaec26e84a308dd 0x36644c87788183)) (q (w 0x6ae39182590ecd 0xc54152c4a50b1d 0x283c0028069057a 0x31c15287e48577) (w 0x19ba063ca0d057a 0x59c0b5854b08fa 0x2c62152c223043e 0xff42f242e783de))))) (q (q (q (q (w 0xfd40ed431f84b2 0xcec1ad800683b7 0xaf425387f90622 0x1403483b50aae) (w 0x8cc06382bb141e 0xe3c48c40699382 0xedc12d80ce818f 0xaf41df83c70aae)) (q (w 0x32119c4a300d2 0xaa4060806b140e 0x20ac2ab83b50fca 0xaf400283bf0ce6) (w 0x1f5a060c2330946 0x71a119c00d071a 0xaf406080c5000a 0x8cc1cc87de818b))) (q (q (w 0x5ec2ab80cc838f 0xaf40e380c4819b 0x227425180c1019a 0xedc1da80068183) (w 0x158c20687b8800f 0x31c112800c818b 0x199c29440c780ce 0x1c1c30781f302ca)) (q (w 0x1bd431086cb018e 0x1d0427988c30df2 0x125425385630f1a 0x1ea43ef85570f36) (w 0x20ac202876f077e 0x1e5c15e844f13a2 0x1e0444e828b026e 0x1c6c13087990182)))) (q (q (q (w 0x33c2f940c780d2 0x85a0bdc069019b 0xc12d8a93092a 0x17142ab83b702f6) (w 0x4dc15e83bf078e 0x1e0444e828b0022 0x31c39381390e0e 0xc32063c0690e36)) (q (w 0x23fc0ff83631032 0x1a0bdc38f011a 0x5ec1df8235044a 0x4dc15e8005102a) (w 0x4ec393813d0e0e 0x31e034871b018e 0x5ee3d887d105c9 0x1bc03388150505))) (q (q (w 0xc243f283be80cf 0x71e06480cb057a 0x4540f2827d0a31 0xe244be411586de) (w 0x45420284250f02 0x1e5c15e830b092a 0x31c034871b0182 0x1dbc1718093016a)) (q (w 0x1040e380c30192 0x32452d876f032e 0x19c38380530186 0x20ca049c2bd078e) (w 0x30415e8855061e 0x14c43e0890a822b 0x1e6a0e3c1f30712 0x113c3d484050fd2)))))))))) (q (q (q (q (q (q (w 0x13943cc81c70f02 0xc243c68039098a 0x1c6c15e8115092a 0x1dbc0358045016a) (w 0x19c383879703e6 0x30440a80c914b6 0x19e0348a0d0196 0xaf403385f108b9)) (q (w 0x155c4e040678126 0xe92033c14300ce 0x28743bc406b83de 0x1a401080cc8127) (w 0xefa010ca0d00ce 0x8615e8021076e 0x19e20684f31465 0x54c04f88e10ec9))) (q (q (w 0x13a410b82190092 0xe618e803903c6 0x1c1b187e7089d 0x28342ad85570072) (w 0x17cc03480051382 0x129c24a830d0022 0x1e0444e828b062a 0x238a008c2bd0042)) (q (w 0xe62c385850a42 0x1dd200bc135002d 0x1fea065c68500ea 0x21ba066c7b90a8a) (w 0x2b5c3b280150dda 0xb3422f876d0ca6 0xda439341158ac2 0x96409ac7070dfa)))) (q (q (q (w 0x1a342c38b4b049e 0x45433a87b10f6a 0x5a08ac7970f32 0x52c053872704b2) (w 0x1c1c3c8871b0eda 0x160437486951696 0x334205831b022a 0x1db401f80c50f36)) (q (w 0x1c6c3cc87970f22 0x50c1b24017859a 0x2e0c3b2403f94e2 0xfc08f812711a2) (w 0x3160658708807f 0x19f43d885ff0d1a 0xeb401f879b10a6 0x27743a085530ab6))) (q (q (w 0x205414180c902ee 0xba400b83fd0e4e 0xd0c19d84c5059a 0xc741948321119a) (w 0x117c24a884708de 0x1e443b682bd000a 0x3043cb8021018e 0x28743bc85f30f32)) (q (w 0x5e034871b0022 0xfe06587c315dd 0x1c2418d8b130d19 0x3244ee83ad007e) (w 0xff41fc83f30e4e 0x1e6406387910eda 0x28743bc80c10f2e 0x5c3c6871b0022))))) (q (q (q (q (w 0x542f980690e82 0x95c1738a54807f 0xe5c36580751592 0x1a3c34985ff0bd6) (w 0x208c384870f0d32 0x17ec30e8186819b 0x4d208ac0cb0bc2 0xe5c2d9860f049e)) (q (w 0x1a3c2b284070c42 0x45438480cd0d32 0x1db40018015007e 0x3043cb87410f22) (w 0x4441180170f1a 0x1de43cc80690e36 0xfe06385f3143a 0xa0c02387471441))) (q (q (w 0x1a343b288150bd6 0x3443cd87270d32 0x4ac03385b3088e 0x31c1f98565080e) (w 0x1de438d80110f32 0x1e5c2f98069143a 0xfc00b878d0182 0x32c3a780cc808f)) (q (w 0x29c04d81fe819b 0xdc4202881511fe 0x111c39387070dfa 0x1a641e1860f0896) (w 0x17ec2ff88110c3a 0x1db400280cd0bee 0x1e6401080c70f22 0x1c6c0088a1d0ef2)))) (q (q (q (w 0x1e5c3a085f300d2 0x11c00b878d0182 0x95c0f783e6819b 0x187411181a51592) (w 0x17ec05f805b1022 0x208c06585e10bee 0x206c45d83cc822b 0x102c27a82d90f62)) (q (w 0x1c2418d868d023f 0x20541418033022a 0x3341fe83f90e4e 0x1e443b6803f008e) (w 0x1c6c0088799018e 0x17cc0348a1d0ef2 0x1e3406087970e82 0x86c0ce403f802e))) (q (q (w 0xfe426685871102 0x3ea023c70f0636 0x16cc1d882430c06 0x159420383e90b0a) (w 0x47c02383af07e6 0x1ed43d880750196 0x1a64347868d0bfe 0xa54144404782d6)) (q (w 0x96437e87270eca 0x336383879b049e 0x33401c88af0bc9 0x111c5a5837f080a) (w 0x4ac3c680670896 0x1db43c8870915ae 0x11d201cc7b50f2e 0x2b6410f84c5016a)))))) (q (q (q (q (w 0x10ec1e74067841a 0x33623e82e70a92 0x3341f3825300cd 0x1ec440d86cb0072) (w 0x17d42fd88110f6a 0x1c240658ad70bee 0x5940b3816b008e 0x1db415e8741007e)) (q (w 0x1e642f980c70f22 0x1c6c00880c10f2e 0x1de400b878d00d2 0x1e6a00bc6b9143a) (w 0x1f440d389b51602 0x25242fa81ef03e2 0x16c0b585171152 0x1e4408786b90e82))) (q (q (w 0x1e5c05f857b018e 0x1c6c00b85f30182 0xf9c2cc403980d2 0x95412881ef0d32) (w 0x1d3428b89490bfe 0x1db43a0805b02d6 0x1ae438d80bf0f22 0x17cc00880390e4e)) (q (w 0x1a40608797018e 0xfe57c879a8073 0x4401c840d080a 0xb9201cc093002e) (w 0x5a023c40d09e6 0x1ec43e88047007e 0x4406380f10bea 0xdc3c680c10f2e)))) (w 0x5c2f98a1d0ef2 0x11e06880690e36 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,163),(3,14161658060),(5,4612194980714175078429),(6,119860593524871),(7,32038674262801896899411984),(8,136354811420768),(9,16980385975),(11,138555109974217),(13,262470492037476336092465086485),(15,7674638256168252850309),(16,136354811420809),(18,347127895643040239978147344869288372674693),(19,846764701413228677),(20,1139537709519003701),(21,137998642552965),(22,2040039),(23,1720453),(26,15348082927576656674823),(27,9335092916379678318617),(28,136354811420677),(31,139104865730686),(35,9150616506933886246932),(37,124826276857168573766492198),(38,8191250689517230866567),(39,9408924972111030304968),(40,1040442027123286151),(42,1540284404982276118),(43,10330505465492771381255),(44,12101455965657785245703),(46,874016801191287242531287539721),(48,10330505473189151449105),(49,61151141169391593414703951042989858833),(52,15369576601),(53,1000289707807975867736719171613),(56,9445818437715709108369),(58,10330568516987066195975),(59,1207024624592855044),(61,569512871704852527901645709457),(63,42540367064273329611994766937295061125),(64,74961001721437225607209108),(65,986374639990210692),(67,71938096854073946101915783),(71,68623971425745345577507974570825662468),(76,1540300897656692758),(80,7674638251220450508936),(81,7674638256168252833927),(83,62870120085702860753436808),(85,74959784110218773909274640),(86,8338914727846705537171),(88,116010960257179),(91,5984004101564573910334227410468870),(93,9224493533224059527255),(96,16175112393),(98,3925312291963820732886496538083335138504343577),(99,136354811420705),(101,1012719580152844824450391343129),(103,5756068780064155664437),(107,3173137230899041058820),(108,1753174),(111,7932987261437885997188),(119,539068416266718458408634578121970246172713),(126,155039394127890),(130,631415616657173125778357067908),(131,8080516178032094101661),(132,118210050556051),(137,703187724824897537175839735820),(143,15237519568273341603919),(145,11363649242107862130708),(146,5192923329040677841347533092339857),(162,15385147569556373078084),(163,77380144848943670346965168),(164,9408924972660920082594),(166,1013423728363749521),(170,1657456611449118793),(172,1153060608935755995),(173,213861857525859),(174,900803498021822473),(175,71939609694265668510605484),(176,75566202600099326507532341),(177,15436906723),(180,279807093602228168109632856089),(183,2039915),(189,15237582622516214161430),(190,774711505958502453),(191,10367642179909597126688),(192,1026913085091250229),(193,4612194981816908029997),(195,10920936384940078211079),(196,124832438024648248009474088),(197,1459221259950268420),(198,614065715358631298579399712849),(202,2150158270771006118239077379776518),(207,10920927384338698674214),(209,54504352009753514187713982967000145928),(211,37480611392548597035008028),(212,2576175537922622588514282166984740),(213,1135007172124975157),(214,107),(217,102266259734690),(218,111234309995293603084910637),(220,37480832969660160073408558),(221,1139547610292166844),(222,137453853434013),(224,69219341984059482428383380),(225,140204712902839),(227,34156139337704900969791505),(228,138554371768461),(230,16711991398),(231,89464237222577361268318233),(232,1720444882952527919),(233,532343536812187386926017486856),(236,1612345296145604655),(237,2150175606465101724096830399414301),(239,240188780772654411993527296020),(240,8523413693230765957263),(243,279803768797938268057018507284),(250,1139547608681324701),(251,33853833920188962692194320),(253,1085464827848269972),(254,626470505333731004570659856520),(255,67101913865685123478986894),(257,72845455256526777952116878),(265,12282208403),(266,140202833830071),(268,702645114753835061),(274,7564070381717485133959),(275,1490984),(277,38388006967746293205286953),(283,327704),(286,1116992774421545013),(291,115464148474447247455273006),(292,8523364146487838040226),(293,1148557009375445154),(294,1022421581635739802),(303,76473450484232698465853602),(306,125908712833230),(308,1013431975439212689),(311,1126003273486491802),(312,6530877071554545590414),(313,140200551743650),(317,1139536065151434805),(320,8486403073003550941265),(321,9798992004),(322,824256600089084054),(323,1661872247864344584),(324,42374172997506639345862977524197367940),(325,123709689569481),(326,1148554809278390472),(327,5192920853160968421677525428879517),(330,846764701413154949),(331,16711598104),(332,1376296),(335,8191286718314249896081),(336,1139547611030364308),(337,1639378441399312433),(338,487335527000796358573901588477979243216902),(339,999917325649092740),(341,222108194734179),(346,1459208065542299652),(347,4259907860301326860611455543664247617861812296),(351,14499438108649850052614),(354,64987363763650933545902213),(357,1026932878649892996),(366,1405117107302171006416665046932851714827665416),(367,8043748802220925706402),(368,240188780329932554224498057238),(371,13577312601638340780073),(374,999917328870793351),(375,9408879933364500881543),(377,1117003219043786886),(378,1035941177416278150),(379,77380661434356521609183406),(381,115154243088435036375621705),(382,99143871148963304418385990),(384,13577312605488041173069),(393,1044949476249747589),(397,15053020595190753755202),(399,15385147560757058314260),(401,9445881520549575532763),(402,1153060609002791112),(403,1153061707440677054),(405,7464808181607925262507409217552425),(407,114860939934234693262360653),(409,940933566386332928225162371080),(414,11363464594522804396052),(415,1837510434241421316),(419,136354073247823),(420,24181209932196912868524040),(421,77078356174462170967818414),(422,1657386792527716400),(424,72241545478797105679695904),(425,15237582624165011775561),(427,7933005284632488460420),(428,4685981958111276752969),(431,29319919527919614054105110),(432,7637744766371566289032),(436,846764701413154950),(437,932349587209011350),(438,34156139261143708042731537),(461,510088727061914898414886371472),(465,61146779985817524438604509915531132972),(469,1878056573977665577),(472,1540282755445891091),(476,140202431144134),(477,7748194943147316844747545991725117),(478,140202833264782),(481,11363757328497979400217),(482,279805582297442755326731616278),(491,126035128867287808038314025),(492,118211594543254),(498,1477231810236194886),(499,1842030525603495980),(501,29319845686869884097708052),(502,5152286703870634715870868393869454),(503,16711745608),(504,119860593066117),(512,551314261484843848226273820464185927213077),(513,307041169708493860410606764060),(522,311992929939422362203222278210),(525,122060220735645),(527,4612122919274396909628),(528,1843415),(539,1144037465621446861),(546,14508622630536774728990728),(553,77380144862470413355827360),(554,1153054010859184288),(558,14631420108),(560,1144046262788145326),(562,77378263010813479612579997),(566,139104395477149),(568,139103120875677),(573,108203546837467422681391177),(574,13208377720165357707305),(575,487301963791058876397327453678848872620036),(576,11602029745596728857628841806401344117648094756905),(577,1148550410560356509),(578,532377689077271964643064283161),(579,4612122919274396745760),(581,1026935627428962436),(582,626469297182805269615467495477),(585,14429692038),(588,4237311749177297981555786200275051154778791982),(589,1387141674538803220),(591,9445881510652964102334),(596,16711753840),(600,9150634525732254580777),(602,136904298971293),(604,4169450589554852831249),(605,67798375979969928268801065987965812802),(606,14093884498192760496175),(607,103364831715475),(608,126457260597391),(609,1148555905367113890),(616,33854018585804027250196524),(617,38388006895661207014055961),(619,221503727867769223378922877402191958147041980997509145),(623,77380587539281739475255349),(624,16980517037),(625,314470321470415540720478142508),(629,126035128822244115048996883),(630,1794196),(631,311994441502579288907440308268),(640,945896811412547764048678862926),(641,1823994134176776196),(642,1769950938648330244),(646,17114734799),(648,999917327058444442),(650,8523413689382341042342),(651,18135842811238431282331656),(653,1751958533056086060),(654,1769972931565568044),(661,911213333594141958286417928200),(665,14430027871),(666,1148550411768438946),(668,125908712800453),(671,4612122917624860950560),(679,1909593318791725106),(697,16107044936),(699,14020097521898996146268),(700,314474553079777631738687561757),(708,139654687866904),(709,15385071001762416197637),(710,140204444491933),(711,2031769),(716,8276094662233603991441753449431069),(718,132506252320928),(719,14093884489946423287870),(722,140754200436937),(727,17114603728),(728,1013431975707672717),(729,37783433305411991298613273),(745,1751936540138848260),(746,140202162233491),(747,14352044320389790793794),(748,1787965337157812228),(749,37780887443024900887027720),(750,14499618272979467206722),(751,14794766178158820032578),(752,1842008532686258180),(753,1032472520945181810018459394054),(754,15385147558008749203476),(755,4868332964281059952614886513688712),(756,3514653),(757,3547445),(758,118209782366374),(761,2031668),(764,3449113),(766,3514649),(767,3547417),(768,3219739),(771,1855536379099480096),(772,3547421),(775,10920981420936351916049),(776,3252519),(777,1040435979809603719),(778,262470492369517729969126883367),(781,3449129),(782,3481897),(783,279803768023152502811975254024),(784,3547433),(785,279803768724151291762180300820),(786,124826092304153396034289690),(787,1783483730447679532),(788,34156139229618510651138065),(789,1819512527466643500),(790,1761428),(791,67103315912816914985099409),(793,24181209932196912868540424),(794,34897455101275552221723189660698893114725278105644),(797,2150190453584585897409895756611588),(798,4685981958111478079561),(799,1148550411030118557),(804,3350847),(805,107605761626495690282967060),(806,3252549),(808,1040453574143393927),(809,1540298698364862486),(810,16175079569),(811,819740897645371413),(814,1481746407194722384),(815,3481929),(816,3514697),(818,1878068121400131634),(820,14610298737421724516418),(821,13134568224770857803817),(822,15385039458423552778281),(824,51177427936563469212387987541813526534),(825,15369216133),(827,3449175),(829,3514711),(831,136354073264332),(832,4612194980714644938793),(833,262472305979671133941301526556),(835,1261090910469521416),(836,11363433067675876794373),(837,9445872513900076630220),(842,3514721),(843,1153060609539834004),(845,232759023736076107084845989908),(846,9445881522748598812882),(848,3416421),(849,3449189),(850,3481957),(853,33249260523574189116170278),(855,3449191),(856,13134644792563942072388),(861,1148550411634589886),(863,16711942240),(864,38387453493361539474243616),(865,11363757328498918924313),(869,3481969),(870,34156139337704901708029969),(873,250085952787434856848308748308),(874,15385147566807594008612),(875,12101573072442572177416),(876,477416199010238508),(877,29319845686892426971840520),(878,1605811),(880,89464237222577360865640473),(881,1148557008570015906),(887,102266460979345),(893,5756068781163868618805),(896,67102135271651103778979985),(898,1117002668414541833),(901,14094541001),(903,123314603042287727034376258),(904,262470492037476336092465086468),(905,37780887443024900887068680),(908,12987070831176427577376),(910,140204444524745),(911,314474553079777631738687881296),(912,1265563178176503830),(914,16711385116),(916,16712081637),(917,8191250689517230932103),(918,307041169708493862060008423452),(919,419274401176599498545831742355587631128601),(920,139104060145843),(921,103364630315148),(922,9187564042126802657476),(923,8892267504960976068744),(925,1607818055877165076),(926,118211258589317),(927,31133566403653505653219348),(930,936845489248256140),(932,140754468503740),(933,1031446924644434117),(935,10330415394599735599109),(937,1010191112170163810792387452994),(939,61964385023746814371930257),(944,14093884491596093415511),(949,60450460408816211336028227),(951,136349240836228),(952,139102919516317),(954,15089733919008555704326),(961,141303955292256),(965,8449545644995675234440),(967,240188780329932570168020672537),(969,13208945173718406717513),(970,9408771827179080302737),(974,99135717629532080812924953),(975,12618036868861838114889),(976,12618036870511105556559),(977,999917328870719671),(978,797226205023707276),(979,1720444885033271358),(981,34156213174253781957345348),(982,28412966809682178847457300),(983,28412966809682178847457288),(984,3383639),(985,38388006895682650913603616),(986,3416445),(987,37783101264009320020279328),(989,37783433323428041827393568),(990,17114554525),(991,14093884498193834369086),(994,3468379716618840866835),(995,1540282755446104086),(996,106397573627091220791820296),(997,2056340),(998,15369609364),(999,140754603188460),(1000,3383679),(1001,140754602909879),(1004,38388006967749041380261936),(1005,37783433377478385121067088),(1006,6936754982421794078865),(1007,1044949476249731207),(1008,12819202210),(1009,9408911456362131079316),(1011,16644317280),(1013,9335174022963003981981),(1014,29319919527919614859411478),(1015,38387896273767753061204000),(1016,1724931989905735712),(1017,2089185),(1018,17114521750),(1019,17248010364),(1023,1153054010859135136),(1024,1724940787072729168),(1025,34156213174254881468891184),(1026,1153060609002873020),(1027,262470492037476332793191841836),(1028,115465033918152339079282710),(1030,12618036868861837647879),(1031,136351925542928),(1032,3416373),(1033,118211594494087),(1034,125907571548307),(1035,112713432014995),(1037,3383655),(1038,38388006967750141026107440),(1039,13171538247721515458585),(1040,1139543212245262498),(1041,3209972179399069605907),(1042,4612235513113841639501),(1043,37783433282875301464145940),(1045,1286291),(1046,14899929238),(1047,2531625),(1048,9408979025751919280290),(1050,16711352344),(1052,3137879),(1053,15237506057473787895815),(1054,3449161),(1055,2892105),(1056,140204713058509),(1057,14899929250),(1058,1711498158918287452),(1059,76171182117838041390874820),(1061,7261734054629727131314445433454662),(1062,140752589611168),(1063,37783433305410893599178784),(1064,14021128846212858257453),(1067,1661881595122647120),(1069,1044961022798831685),(1070,37782916796576829731733536),(1071,986391683225854100),(1072,12987016787981905764384),(1075,9445849982155896750237),(1076,125908510998661),(1077,14020088513050473963612),(1078,1148525669401280662),(1080,8052809885368284702762095335383058),(1081,34155733486834876428845064),(1082,99136086609449551411879961),(1083,1720444885033271343),(1084,1564798),(1085,14020088513050473570349),(1087,34156213174251582665654304),(1088,34156139337732942207516704),(1089,1148554259388358860),(1090,140204712779959),(1091,16711024712),(1092,7932955736241568268423),(1093,2695449),(1094,29319845686869884097691656),(1095,125908712874190),(1096,16913473660),(1098,1153061709319880894),(1099,1720444884026638387),(1100,16711860310),(1101,250079908047615781915729231880),(1104,1720341),(1105,38387896287284599256899625),(1106,10330505466592283009046),(1107,15385147574504980783196),(1110,15101255863),(1112,14430011540),(1113,1661854653530554376),(1114,140754602909886),(1115,115465624213973144219402310),(1116,10920801280799883444249),(1118,15237506057473788264470),(1119,12101573059248230899720),(1120,76473782494087081736028317),(1121,14093884496544566927454),(1122,13245334269153927553118),(1123,1607853794636169276),(1124,123615100264526885496700934),(1125,14430027926),(1127,119687567288493311217205314),(1128,103915527094429),(1129,17114808545),(1131,32644723813290777401393160),(1132,12101501009351378804744),(1133,8191210140627239051399),(1138,1153045213423935648),(1139,1607802660835196936),(1140,9445818456959444705440),(1144,12987070831176628543513),(1145,13577366650331427348521),(1148,57127722442533372173582472),(1149,13208364209365737611302),(1150,105016045355165),(1151,74961075566961964667256977),(1152,314470925933311835585707646984),(1153,15237474523479968129046),(1154,13577375657532561612848),(1155,10537312390),(1157,10330613552982870097937),(1158,6494006103054195196039),(1160,32040297616812779986280454),(1161,1130533264211607716),(1163,140202162667718),(1165,136354408882380),(1166,136353871896759),(1167,13208440776058035019846),(1168,136353871487108),(1170,1148550408748531872),(1172,12987016787981905797152),(1173,38387896287284599861264464),(1174,1711436584052031547),(1175,115465993148859566883962927),(1177,77380587624830883626475607),(1178,140203907317905),(1180,108211847827261846859669536),(1183,1603340847884836932),(1185,14428971029),(1186,12101424440460527869977),(1188,14508622630536774728974344),(1190,100067437314064),(1192,115465402853036562720612384),(1193,1720444884026376251),(1197,29319919473868721810046984),(1198,968389382095954055),(1199,122060220711062),(1201,9335115446478148223133),(1203,1153054008510218385),(1205,1117025213370474697),(1206,14430085321),(1210,122408425186410819356295234),(1211,119688342092277903713206338),(1212,132503634845858),(1214,29319919473846178935898120),(1220,1720444885033402462),(1222,8892267488468502978700),(1223,1153061709118578863),(1224,139104932995304),(1226,1067478469435760772),(1227,139104932995273),(1228,14020088513049064284205),(1229,1076486768202145926),(1230,12986944728737324933137),(1231,38388006967749042118557776),(1232,1035950524204638342),(1233,1153060609606951141),(1235,255044968012293734397047472136),(1237,8486470663288422318214),(1238,13208377720165357969481),(1239,14093884491596093440062),(1240,1085497268072390820),(1241,12618036868861838041110),(1242,17114833053),(1244,465523892125557326400555437718122614956036),(1246,1761476),(1250,12101573059248096747537),(1251,4685981949314176983048),(1252,1603340847884836900),(1255,9445881516150320775343),(1256,13490167941),(1259,140754468831389),(1261,140754468946077),(1262,125908175888532),(1265,140754200338633),(1271,1761301),(1273,138003609215111),(1274,1080994217999245484),(1276,309519165997544756919495245870),(1277,9335137996365948010660),(1279,140752589668509),(1281,17114800360),(1282,12987016787982039588881),(1291,140752589553821),(1293,72845344589573134576918664),(1294,15369691337),(1301,1144046262788145329),(1307,131957436235919),(1309,107599010140683813456879657),(1310,34155733495824480477544465),(1311,9408979020254294057170),(1312,14093884498193632993367),(1313,29319919442341872734969864),(1315,103366625956788304536084501),(1316,131957302001805),(1318,16845930644),(1321,140752589545632),(1323,140204713033911),(1324,140204713124028),(1326,13134545706772720951337),(1329,12618036865012607426579),(1332,309519165702428384634584989728),(1335,140204377366732),(1336,1148555359436914863),(1337,38388006967746293205270608),(1338,9445818456959444689056),(1339,1657386790648406055),(1340,15385071001762416369684),(1341,1720444884026613847),(1342,262474421489161483201370275844),(1343,2576128491667288936085707345477676),(1344,68010120926460533521105029),(1346,1585320401457225760),(1347,13208332681418627137543),(1348,13577312605487772540976),(1349,279808000370424893023302664236),(1351,1067476821644779680),(1353,114362699792517),(1355,10920927384338698674184),(1356,1148555360645005502),(1358,13577366650333441073200),(1361,1761413),(1362,124826276812127629019258942),(1363,2150190453584401461496005454520324),(1364,10920801280799883427865),(1366,631422266376491896438263136413),(1369,762648444787387580319506276372),(1372,38388006954235494054682697),(1373,12987079838376689066064),(1374,106390158108042179981795401),(1375,10367565622014466637846),(1376,11363649245956354228265),(1380,1387177408666705956),(1381,14093884496543895789647),(1382,97925795618181276881854485),(1383,4237626170582651432904893260144566382616428548),(1384,12618144960200965808201),(1385,12101424440460393652249),(1387,15089828501747556081668),(1388,1711436585125765173),(1390,170159960956085300133604519592278347857964),(1392,14093884498193834369118),(1393,7674638256168252801037),(1394,1612356293946564646),(1395,132506789404744),(1396,1612345298024652847),(1397,12987016787982040137801),(1401,89471357796387604540751878),(1403,1153061709118423223),(1405,115461750888651257893732446),(1409,139100905979932),(1410,14610330271413866733609),(1412,1711436585126035507),(1413,1153061708514443439),(1418,9335083938325132976273),(1421,12215132256),(1426,136351724003460),(1428,2039860),(1429,1117016417277452433),(1430,136354543165644),(1431,1116971878934913049),(1434,9445872502350774812829),(1435,34155954870289456265691158),(1436,140204511797470),(1437,614085362469514625425823998102),(1439,1130507972356915350),(1441,631424986754742959875395158166),(1444,8276094662233603991441755194736706),(1446,1153054010859167904),(1447,17181712606),(1449,986376289861664908),(1451,140752589643936),(1453,140202699489462),(1456,1121524412534620260),(1457,1121524412534521928),(1463,1391626030229389320),(1464,60147527905544420282515464),(1465,67102135271651103980306574),(1466,279807698323486957053413761044),(1472,9445872513900076630225),(1473,1040432131183337622),(1475,140754468757692),(1476,250085952787434856848778534932),(1481,5192923286722776439567065928638484),(1484,16712073328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1437b8a7b0805 0xf3c3f6868d0cf6 0x2cdc20684f302f6 0x19c4da879a80cf) (w 0x2f44ee8727075a 0x1db40688047016a 0x442bd80c70f22 0xdc3c680c10f2e)) (q (w 0x1a438d80170be6 0x3c2023ca1d0ef2 0x1034049c59915ae 0x2f43b281c30f36) (w 0x17cc06387910eda 0x1a438d8039002e 0x1e5c0088a1d0ef2 0x33634685f50182))) (q (q (w 0xa5414180890319 0x2c540a883df08ba 0x112438383770e5a 0x1e6c2068447140a) (w 0x1c9c40a89b504ce 0x1e443b6868d019a 0x442bd8021018e 0x1c6c00b80c10f2e)) (q (w 0x11c50e877900d2 0x117404a88c08113 0x11c40a181330eca 0x2bec2b0826b09ca) (w 0x103427988c30b3e 0x1e5c4da82670f36 0xcdc08840cd8fa2 0x1b2c334852d07f6)))) (q (q (q (w 0x1a4c0e887a10c12 0x1c3c2a280fd0d32 0x29ec4618599048e 0x70c3cd840d09e6) (w 0x17643b286470c0a 0x34c56b85030002 0x63c8876d01aa 0xfc20684f302f5)) (q (w 0x33439380bd0002 0x4401c80c7000a 0xdc3c680c10f2e 0x1a438d80170be6) (w 0x1ec40238a1d0ef2 0x1f3a000c0890fa2 0x16d4442842d091a 0x2ba4136403f936a))) (q (q (w 0x230c2cf85430ad6 0x1e5c3bc879b09e6 0x11e3e8881b080a 0x190c023803f0ec9) (w 0x1ec440683b10bb2 0x30400880390eda 0x5c2f980370f1a 0x28743bc80690e36)) (q (w 0x24a01fc001080a 0x1db44da8727017a 0xe400b85f30f22 0x1e5c01f868d0bea) (w 0x1c6c50e87790182 0x44000840500d2 0xf7c22e4039818e 0x15ec0878b150806))))) (q (q (q (q (w 0x1c06789dc808f 0xd8c0048003008e 0x632003c0691342 0x11c033808d01a2) (w 0x16643878727075e 0x1c3c587410196 0xddc01c879b086e 0x2814224870706e2)) (q (w 0x17d43468447150a 0x1e340008405007e 0x15ec50e8779006e 0x17cc0088439002e) (w 0x1c6c3c880c70042 0x30403487970eda 0x12ec324826c8003 0x99c0a88294800f))) (q (q (w 0x4653b8ae48013 0x1de2010c5ef00ed 0x117201bc7771366 0x178419f403989ca) (w 0x11a423380190992 0xfe462891e8033 0x164c0808a490239 0x32416240478ae2)) (q (w 0x39c0c7828480cf 0x228c1bf8adc80d3 0x158c495858115b2 0xa9431d8a8680ef) (w 0x152c106820f02d6 0x145a044c21f0446 0x166a02dc0bf00b6 0xff42c340939002)))) (q (q (q (w 0x171c19240c784b2 0x39e1208952819b 0xa6a07ec2010395 0x213a088c5bb04e6) (w 0x117208ac3fd0276 0xa6208ec429085e 0x16dc19141278472 0x4d6016834a8257)) (q (w 0x892083c1b1020d 0x3241f841778282 0x6361d0873682f7 0x13ba0c7c56d1061) (w 0x2bc056419d896e 0x6c614e8710815b 0xda200dc29d0035 0x50c0ff41cb8282))) (q (q (w 0x29e0a580a683a3 0x23e20f1c27f0735 0x132c0b441e58296 0x7c60a0875682d3) (w 0xcaa0ffc293051d 0xf5c1d542018992 0x8962558298842f 0xa62102c2050531)) (q (w 0x125c14c4233895a 0x8e624e8298846b 0xa62116c22d0531 0x1cc14c4207840e) (w 0x1b6036829880e7 0x6020bec19702f9 0x65c2574181832e 0x65e0cb823c8483)))))) (q (q (q (q (q (w 0x5f2031c51f00c5 0x7162378473038a 0x2a5c564803b159d 0x1940b686e1039e) (w 0x68442881f68077 0x182c09f41cf834a 0x276a0fbc0bd057e 0x8ec38b423d8ade)) (q (w 0x171c4024243805a 0x1bdc35988b6848f 0xf044ae82f284b7 0xb0c23b42618766) (w 0x1c1445f426b89ba 0x28a139c7770e0e 0x32459240a38f4a 0x84c051828284ff))) (q (q (w 0x85e2638216850b 0x88605c820f0441 0x4164e881050771 0xa3e3fa80e50eb1) (w 0x71214cc2cd0a65 0xecc4d5429d8aae 0x10402288ca854b 0x2a740eb819e8083)) (q (w 0x94c24d419f83de 0x2b24464831a83af 0x149a154c9f9099a 0x62a0cec8f3033a) (w 0x2dbc11142bb8c9a 0xaf414e83be858b 0x5cc233429d894a 0x95c26a88c709aa)))) (q (q (q (w 0xb8e206880c82e7 0x22c20a3c35b028d 0xd741ee42e58a72 0x10a401c87ce85d3) (w 0x1a7201cc6e3031e 0x5f201cc0390766 0xb1c48940318062 0x11720bcc4e902f2)) (q (w 0x29d20bec49f064e 0x54c232418f82a6 0x53e0a7884c858f 0x15341d786891371) (w 0x109422e42f38f3e 0x32403f430996ae 0x15642ab82830452 0x78404a80910aa2))) (q (q (w 0xb1c285819103d2 0x1fe13a80050426 0x1144211841908b9 0x266c1ea409591ca) (w 0x16a42d5855313e6 0xc2e046845c858f 0xb1e13e8433058d 0xfcc1fc857f0745)) (q (w 0xc3e00a81b0861b 0xc460ab86ef1501 0x24a2190c1930505 0x101c20f432387f2) (w 0x29dc488861504a6 0xc9616a82d30706 0x146c0ad84eb0ba5 0x7bc0b5818b0c9e))))) (q (q (q (q (w 0xc9437088b90342 0xb4c1c188f300ca 0x14ac0ce415b85aa 0xb4c0ad84cd15b2) (w 0x19443a8ad311b2 0x9ba0adc7b50706 0x1bbc09488d10aea 0x50c050809f03f2)) (q (w 0x286129892c813f 0x4a603288d905e5 0xbd20cec1510bcd 0xb7a026c4c1009a) (w 0x27440828357102e 0x3244344105800a 0x9be110803a83f3 0xe216fc5bd13fd))) (q (q (w 0x29201cc0050b6a 0x2960a08a1b0616 0x286c052839508b9 0xf7c2ee40a5840e) (w 0x1174218862e840f 0x1427284e70ee2 0x80c2188b7285eb 0x5040728395011a)) (q (w 0x7bc5444141800a 0x254449c430b89f6 0xc9634c86b50df2 0x1412588411105) (w 0x1c141c281d28497 0x2b20e9c7770e0e 0x25b450e845d02c6 0x86406782a507b2)))) (q (q (q (w 0x19fa056c3b30df6 0x21a43c442a58e7a 0xcc02b82830dc2 0x3dc05a80b901ae) (w 0x186c2fc874f114a 0x15e032876d0792 0x35e0b6873b14b9 0x11ba193c4310e95)) (q (w 0x268c2a889fb0062 0x210c19389bc8063 0x18b401780ac8657 0xc219bc02d0766) (w 0xc62df84a109b6 0xcfe1c9839f08b9 0x1faa1a5c8ad0ec9 0xcdc4c884a1132e))) (q (q (w 0x35c2bf88d686b7 0xb43ae8b6108b6 0x1c0c1c2848481af 0xa04242435d8e2a) (w 0xb41ae873f0486 0x57406b428185f2 0x232c166876705f2 0xb2c112818d01c6)) (q (w 0x221c2e582f90abe 0xa0c02082310e52 0xcdc41582ad016a 0xecc4de862d005e) (w 0xea06bc35b0a3e 0x18842f586a10f6a 0x1a6434780bf0172 0xe144ce897d05c2))))))) (q (q (q (q (q (q (w 0x8f4218845c8077 0x26f419b85c303ea 0x21d2071c0051086 0x24a0aec25b0cc2) (w 0x8ac3ad409389e6 0x1d8c3ae82258ece 0x10140168231064e 0x38c00289bd1086)) (q (w 0xcf206bc12701ae 0x26d439140e384ae 0x19447342e18ed2 0x4dc140433d94ba) (w 0x157407e81110416 0x14f428785a311a2 0xd040c687690a6a 0x16944ca82cb0916))) (q (q (w 0x221c0b181810abe 0xb428f87290b96 0x8c402089bd055a 0xcdc415802f0506) (w 0xecc421862d016a 0x141954041800a 0x157c15c824081fb 0x3f43b485b9023a)) (q (w 0x210c4de82310082 0x652020c005005a 0x49a07ec2d105ae 0x1e12020c0d70082) (w 0x10606b8041051e 0xecc495843d0909 0x276c2b089d7098a 0x1e043bb87970706)))) (q (q (q (w 0xbac0c8851481af 0x139433f80d70f1a 0x275c11e8247166a 0x141338b8704c2) (w 0x446002846c81af 0x241c0a8890d0bd9 0x1b343998707101e 0x5b408887971492)) (q (w 0x15542b880d70f12 0x99c4eb89db098a 0xba412f40d78f02 0xb2429c80df028e) (w 0x20844d18ab30ade 0x141d9824709b6 0xb3420287a281bf 0x37c3cb887503ce))) (q (q (w 0x17dc2fd88110cbe 0x43bb806501ee 0x2e4c3bb40df8766 0xbc12480ac823b) (w 0x474017c62d077e 0x4ec05e80df0f12 0x1c6c3c080d70e4e 0x65c00280410766)) (q (w 0x197c3e440ad8082 0x103c2fd86910806 0x79c07b80570812 0x35e032876d0f22) (w 0x1a402180ab12c5 0x72c3988889010a 0x35c09e870705ea 0x15ec13a81430426))))) (q (q (q (q (w 0x1ddc133810f0f2e 0xa0a021c00504c2 0x84c19382e505da 0x2d445888690ee2) (w 0x164a021c3b30086 0x7c40518b3f0676 0x214099891b00fa 0x4f4383880f0396)) (q (w 0x50c109804701ae 0x1e5c2bd827501ca 0x9843bb8267021e 0x39a034c0050086) (w 0x1f4423581a70a46 0x19640f786a10cda 0xab436b861f0cb6 0x5a403480b51162))) (q (q (w 0xe0c021878902da 0x1e44130877700ca 0x65c08787970af6 0x2b42e3871b0f02) (w 0xb3417e40438082 0x17ec3d1864d0cbe 0x79c07b840512ee 0x43bb80650706)) (q (w 0xecc3b6879108c6 0x145c4ba806a80d3 0x4ec03281e71292 0xecc017406b817a) (w 0x1ac3bb402f800a 0x1a43c4816d005e 0x2f409d876d0f22 0xfec3b2871b0e4e)))) (q (q (q (w 0x171c3cb80430e4e 0x10e0208781015a 0x1a60a182790535 0x1ae48388690505) (w 0x62a055c13d03a5 0x8b43b240ad803a 0x10e020804301af 0x10c3cd824b0071)) (q (w 0xa7c33f40398082 0x1dc413a80e51236 0x23f4097404382a2 0x50c06e80ff097e) (w 0x131c3c440df800a 0x124185806b0932 0x1e8c37286c90266 0x1d9402b827501ca))) (q (q (w 0x50c20d877701be 0x1e44202843d081e 0x1c9c1f983f90eda 0x1e642b183b307fa) (w 0x1c6c01c80d70f2e 0x22208ec0410f02 0x15fc26785eb0d5e 0x24ac37c86f301fa)) (q (w 0xfcc1fc8ae102ba 0x4b2044c3830ac6 0x1a404880fd822e 0x123c45884611456) (w 0x64c1788431064e 0x2243c6865108be 0x1e44000806b0eee 0x1e5c2cb83b30eda)))))) (q (q (q (q (q (w 0xff439382130286 0x9c2034c0e504ea 0x1c1c14d81cb010a 0x5b434086cd049e) (w 0x3940348789098e 0xff4393814304ea 0x4743b280050f2e 0x165c2e880d70f32)) (q (w 0x1043c0871b0072 0xdcc3f88aca80d3 0x37c1ab83da80d7 0x792044c00513a2) (w 0x50c14a807900da 0x1c14521406d800a 0x1f72048c7770e0e 0x13208bc26302a2))) (q (q (w 0x1e8c13a865105da 0x40fc82830eca 0x13606f81430766 0x17ac350801504dd) (w 0x198c32d82830c42 0x4cc4a286330092 0x9d407286e5059a 0x1943b280570f46)) (q (w 0x5b41d9876d0f22 0x274449080888093 0x1343c480490eee 0x10ec21e814301be) (w 0x1261fe8727080a 0x28a026c72b0f45 0x140a183a100fa 0x22405587068113)))) (q (q (q (w 0x1d9413a804d1236 0x248400081430766 0xc9c45840ab83f2 0xa0c06180df023b) (w 0xa92055c1f90156 0x1444099810306ce 0x1d9413a80e50f46 0x1320a3c1430766)) (q (w 0x2484141876504ea 0x1c9c0a183b3028e 0x10c40bd414787fa 0x4f401d415d8856) (w 0x1c2c3bb403b80be 0xa0c04487070076 0x1e440a3891b02ba 0x2ac3c483b30eda))) (q (q (w 0x1c9c03480d70092 0x1c6c01c879907fa 0x582024c0410f02 0x15542ac891b0682) (w 0x42405980df0232 0x30c06e821301fe 0xff439381430092 0x1e0401c87990766)) (q (w 0x2b240e740498082 0x204435087b50c3a 0x9ca034c5f70bf6 0x10541aa834f0cba) (w 0x1e441e4841b00da 0x2ae20287970eda 0x256c27882ad0fc5 0x1c1c382813d10fe))))) (q (q (q (q (w 0x10cc13e806d0156 0x1e5c1c180c90f36 0xfe438d89d10eee 0x1e24263804907e6) (w 0xff439381f90f2e 0x1043c080390f32 0xa0c395895e8157 0x9f42ea81431242)) (q (w 0x1e6c05580b38866 0x1e641fe87270092 0x2ae02087810072 0x30e029818d0e09) (w 0x1e641fe84830e4d 0x1e6c05587810072 0x2ae00280410092 0xdb412781cb0e0d))) (q (q (w 0x1e24263816d0d02 0xe059800303f2 0x245a059c7970706 0xecc0598777020a) (w 0x1e641fe87270f32 0x1c9c38d80ab0906 0x1e64024879b07fa 0x1402087810072)) (q (w 0x10600987648073 0x12620b841d111d 0x2ae30e865f0345 0x200a01cc4210071) (w 0x11dc23984c508b2 0xc4c18a82cd0046 0x163c01c40238582 0x201a01cc0390476)))) (q (q (q (w 0x1b2c4d68a8b0022 0x15942b384cf1036 0x217434686930a86 0xe0c43087b7109e) (w 0x463b687910eee 0x1c1c38283851119 0x95c31340b38eee 0x188c3bb40dd84a6)) (q (w 0x37c017876481bf 0xe4393813b017a 0x1e5c06b87810e36 0x37c4a186da805f) (w 0x3fe3bb838300ca 0x17b4142833b0e61 0x1d9402181f100fa 0x72c490808504e2))) (q (q (w 0x4dc09e87070012 0x1c6c01c826701fe 0x2600280d70f02 0x2aa419982bb1609) (w 0x18843da883d14d2 0x1a3c34882530436 0x1b6c42780bf0d32 0x1943c880df10c2)) (q (w 0x19c2021c7770706 0x21d418588f3007a 0x196c36385eb01e6 0x16142f286eb0bee) (w 0xf62b1838300ca 0x14138809b0f49 0x1e2405a811c8137 0x98c340803d0c5e)))))))) (q (q (q (q (q (q (q (w 0x9d404d829b049e 0x4f4383819701ca 0x17442b18043026e 0xe43cd80090f32) (w 0x1e5c06b876d0f22 0x1c6c3c08777005e 0xc3cc4009800a 0x1ddc1c18009136a)) (q (w 0x1e5c06b87810e36 0x9843b24003805e 0xe01780030013 0x52c0cb80e50249) (w 0x17dc18f87990b8e 0x1940ef80f7080a 0x35c01c87770166 0x2f43c0813b0006))) (q (q (w 0x1d92017c0050e36 0xbe393802f123a 0x75c2c0871909ad 0x1ed430e869901c6) (w 0x17dc2fd85ff1022 0x77c07b8409081e 0x65a01ec56300ca 0x246a059c96704ea)) (q (w 0x19c141804d0112 0x84c0a080e504ea 0x1d94026c1430766 0x1a60b6806880cf) (w 0xe422580570d21 0x15e3b282130eee 0x15c1c2804d0e0d 0x1c1a026c7770eca)))) (q (q (q (w 0x24026813d00ce 0x35c38d802f0f02 0x52c0fe40038006 0xa004c0050166) (w 0x140d940038696 0x13600287e0805f 0x234202bc0050985 0x143774067800a)) (q (w 0x37e00289788167 0x2ab2072c0050c7d 0x1438040ff800a 0x4260028148820b) (w 0x29a08cc005054d 0x1413840a7800a 0x49600281fa823b 0x7fa0a0c00503a1))) (q (q (w 0x141424147800a 0x28e00280a28293 0x27a0aec0050621 0x163c0014005800a) (w 0x27e12c81148007 0xb9c0f781851165 0x5860938002822b 0x1a6443a82990885)) (q (w 0xe0c2fd85ff0cbe 0x21d441f844282c7 0x232c41682cd080a 0x1940b186870706) (w 0x16e4163416393de 0x58c5cc4169805a 0xc01c8161106a 0x267a0b1c00307de))))) (q (q (q (q (w 0x13cc263857705f6 0x2a8c02481188303 0x58c1d986bf0782 0x6043c141198006) (w 0x1df43bf87850ef6 0x9042af85cd005a 0x5840b180390232 0x2d3a08cc003005a)) (q (w 0x17342af82410092 0x58c08c8773005a 0xa3c024c00302c2 0xc024828d02c6) (w 0xcda024c0030476 0xc1d988130926 0xb40e640498092 0xc11d80488233))) (q (q (w 0xc3f583368093 0x34403d88ca82c7 0x1a403880f3009a 0x4f412786ff129a) (w 0x147c01e8827026e 0x158c0328751035a 0x22840b684d30e46 0x1da43ad81631122)) (q (w 0xe41d982310e1a 0x147c4438161005a 0x12400184a10b96 0x2a9c30e86e08073) (w 0x2e2415981b70bf6 0xcf428b894901ee 0x157a01ec06502da 0xc02485cb0072)))) (q (q (q (w 0x1d642e5814e8073 0x12400180390462 0x147c254800302d2 0xc11d80030092) (w 0x9cc44580608007 0x1de43c682d30e0e 0x1e0201cc7770006 0xa4020878d0c7a)) (q (w 0x1dba024c0030ef2 0x54042867f0216 0x2b5c099814d025e 0x3ca00ac76d01a2) (w 0xe418d8015157e 0x1e443b680bd07fe 0xc3bc878d05a6 0x19741f240158eee))) (q (q (w 0xd12026c335065a 0xb0c1cf85b1151e 0x1db43418039002a 0x9d402687810f22) (w 0x1d9420283e10fce 0x18f427982d306b2 0x1243cc89c70f1a 0x1ddc03280030ef2)) (q (w 0x3f414d40158e36 0x1c1c1e0880f010a 0x8a451e855b0422 0x64c07082750eea) (w 0x50c3b787650066 0xc6c393882b0ce6 0xfcc1fc83fd0ba2 0x1e443b68439081a)))))) (q (q (q (q (q (w 0x1e6c0248799138e 0x19400187970ef2 0x16201cc71b0eee 0x5ac05685d90cbe) (w 0x3cc162820f0bf6 0x96405e80650e26 0x20bc579404d8c9a 0x35456b816b0786)) (q (w 0x19a418d8611009a 0x16603283f707fe 0x2cb40e58b2511b5 0x93c034c29504ea) (w 0x196c38387b50b06 0xcc419683050972 0x1e6c2b18329066a 0x100415540718eca))) (q (q (w 0x1b6410681d70a9e 0x1bd431b887b0f4e 0x13ec05586e70cf2 0x7cc1c3881d09e2) (w 0x1ee23c856300ca 0x53412e815d1649 0x9d433f8069011a 0x1f405189068157)) (q (w 0x1c1c59580ab0f9a 0xf8c20883df00f6 0x1f9c39380710d06 0x1643c0845f0eca) (w 0x1e6c4e3846308f2 0xc3bc879700ca 0x5401c876d0f22 0x1e5c3cd80490f32)))) (q (q (q (w 0x5638d877701ae 0x10341f983f90901 0x1f40a440398ac6 0x1660a9829500d2) (w 0x18a4034c7071656 0x54c038868307be 0x95c39380390f02 0x2c3b2824f04a6)) (q (w 0x1e240b684c70d02 0x1243cc89c7002a 0x1db43bb80d700ca 0x1e6c3cb871b0f22) (w 0x1eaa00ac0030ef2 0x100c39683350662 0x151433d87a080e3 0x103416c803f04b6))) (q (q (w 0x1f4444b812280f7 0x21c42fb85f51022 0x2f41fd87c50cd2 0x1c620680710276) (w 0x6d4106847d034d 0x199435786cb0bc6 0x1bcc37a82db0d42 0xfd43b0803f0de2)) (q (w 0x1c418c856907c6 0x103422d807b01ae 0x43c084f30f12 0x1e6401480410f1a) (w 0x1e6c38d87910eda 0xfe17c80030ef2 0xba038c57b002d 0x9b43d340a38202))))) (q (q (q (q (w 0x14741348641080a 0x1bc4307819f0e0e 0x5b410b86190d8e 0xe43c0800b0e4e) (w 0x131c340825304ae 0x1e4400187790f36 0x2b3433540398eda 0x1bc432786a114f2)) (q (w 0x104c45189890a36 0x95c01c831709f2 0x1e24263868104a6 0xfc2b180d700e2) (w 0x1c6c3c8801505f2 0xc3bc879b0f2e 0x17640ba8222802b 0x19dc17183b10eea))) (q (q (w 0x103437c86f30bd6 0x18c440d8ae88073 0x151c2b58ac104da 0xe446189af01ae) (w 0x1043c0840d0eda 0x116c00187790f32 0x7bc0ea86aa8073 0x13cc4d780e704da)) (q (w 0xa8c0d2403f881a 0x8844e48abb0032 0x17ac3508695030e 0x1be437886f70c42) (w 0xe406b816d007e 0x175c18d86450d6e 0x1e443b686690bbe 0x43c4807b08b6)))) (q (q (q (w 0x1e6402087810eee 0xc0200cc0030ef2 0x23fa01cc37f10ae 0x11c1b884bf0166) (w 0x1c9c3838abb04ce 0x4dc09d813d0d2a 0x15a43b087ef0dee 0x1e04206879709e6)) (q (w 0xe400c80010082 0x1ddc20680010f12 0x1c6c02080490f02 0xa43c684f3002a) (w 0x1e5c00187790f32 0x1cbc09f40198f36 0x1d9411680cb00c6 0x1e5c3c8876d09f6))) (q (q (w 0xc3bc879b0eee 0x149c11a885a8073 0x18841c38063138a 0x1b2c372883d0dd6) (w 0x2b5a01fc45f0dce 0x4fc1e1804d02d6 0xfc06b80478196 0x1e5c3bc876d0072)) (q (w 0x17fc00187770f1a 0x20f437585eb0c42 0x1e2437386cb0dca 0x177c30686690636) (w 0x1b7c1a987910eda 0x1de43cb879b0eee 0xf2c07940398006 0x12634080d6807f))))))) (q (q (q (q (q (q (w 0xe400c804d8f2e 0x1ba434a8abd0e36 0x1e6c00c85630b0a 0x1de43bb8797002a) (w 0x7dc07a40398006 0x23cc16a83cb0ce2 0x8b40328063128a 0x1e443b6892f0eca)) (q (w 0x1e5c1bd84cd0ac6 0xc3bc879b0eee 0x8d4156884680e3 0x1bac3108063138a) (w 0x1b9c36586e5107a 0x57c3b2407b88be 0x1c9c31581c1047e 0xac405a80bd0a06))) (q (q (w 0xb3416a8671055a 0x35c4a288f315a6 0xec403d870702ae 0x24bc293807109e2) (w 0x17fc2bd87910eda 0x1ec437585eb0c42 0x1b9441e86df0fa2 0x2af43c086e70d96)) (q (w 0x158c2c286e90d2a 0xca400187790f36 0x1ddc3cb837b099a 0x35a038c78908be) (w 0x133403882af0cd6 0x1a8c38d878d0072 0x642b185850dca 0x1ddc3cb80150f36)))) (q (q (q (w 0x69405683048073 0x1b443648621107a 0x16438340718a5e 0x1c41b8838700b3) (w 0x35c03281ef0eca 0x19a43c084fb0c9a 0x1db4209840d14fe 0x1e5c3cd87790f22)) (q (w 0x11a038c0030eee 0x17fc2f583870706 0x7bc30686f9103a 0x177c18d84fb10ee) (w 0x1944e388070cd2 0x1e443b6807101ae 0x1ddc3cb879b0ef2 0x95c129824f0006))) (q (q (w 0x6438d82590e4e 0x1b2c31a40478072 0x1b7c37387d106a6 0x1db402384c710d6) (w 0x1e5c00a87790f22 0xc3bb879b0ac6 0x6401c825704a6 0x123c0548320808f)) (q (w 0x1c1c27885d9052a 0x1d9416682d50562 0x251456980630fb6 0x1e443b680d701de) (w 0xdec18b8253049e 0x1b9441e86eb0c42 0x1e040a986e70d96 0x16043748695157a))))) (q (q (q (q (w 0x1e5c3cd8563099a 0x1c9c00187790eee 0x1c6c3c6845f04b2 0x3a038c019002a) (w 0x1f6449789c50cd6 0x1b2c0388789055e 0x1b9c3e8883d0d46 0xdec2c086df0dca)) (q (w 0x543c88047099a 0x1ddc3cd85630f2e 0xe412b82530e36 0x1243c4400f8032) (w 0x37201cc57b002e 0x67c05f82b50c9a 0x1d94116864b0cd6 0x17ac35186cb0072))) (q (q (w 0x1bac37286e70c42 0x5c3c484c710d6 0x158c2bd871b0f22 0x1e5c00a82f90f36) (w 0x1343c440398032 0x11e00c857b002e 0x2fc2a480350bb1 0x192c2338221160a)) (q (w 0x94c06b816d0402 0x1db400b8789008e 0xc3bc871b0f22 0x1bac2f587b50af6) (w 0x1b9c36586e50d46 0x3c01c84cd0b02 0x643cd85630f2e 0x5c41e1400f802a)))) (q (q (q (w 0x1904300850501f6 0x91406a826d0db2 0x2641d887a710ee 0x17ac3d887d10c4a) (w 0x1e443b686eb0dbe 0x1de41d784110ac6 0x21dc36c40358006 0xe620887d10f4e)) (q (w 0x1e041ef806300d1 0x196434686c5157a 0x1d9411680390c2e 0x1e2412782590e4e) (w 0x15dc05085851332 0x1c6c3c88777006a 0x642b18797002a 0xc3bc800f0f36))) (q (q (w 0x1e2401a886a808f 0x11c2b1857b002e 0x6400a871b001e 0x2412007c7970f36) (w 0x8b4154821d0332 0x1efc2a581d90eca 0x1b2c531847b11f6 0x1ec440d87d11076)) (q (w 0x1bac36f86e70bd6 0x158c3c8876d0b0a 0x104c20882d309e6 0xc3bc877706b2) (w 0x24041b88058806b 0x8b4032811503de 0x24a023c63d0f02 0x201c36c89f906f6)))))) (q (q (q (q (q (w 0x11c38d40498ac6 0x1d9402480030ef2 0x96412982570e4e 0x10442098035049e) (w 0x1e443b6877706b2 0xd638d80030ef2 0x2724412801d0361 0x131c22d8a730d62)) (q (w 0x15ec3c880170f12 0x2b8420982f90ac6 0x1b7c37287d10d46 0x1e2200ec0030ef2) (w 0x74023c577002e 0x6400780350af6 0x763cb879b002a 0x1d8437887b5008d))) (q (q (w 0x1de40078035003a 0x642bd80150006 0x295a007c7970f36 0x13143b281c306a2) (w 0x26d4393813b0f9e 0x1ddc02087810706 0x165c3cb87990fee 0x1b7200ac71b001e)) (q (w 0xa0c17786130a72 0x117c33987bd0426 0x1c9c11686810f12 0x3c13b879707fa) (w 0x763f987808033 0x6600780150032 0x6742d08045091d 0x4cc3ca85590536)))) (q (q (q (w 0x2c940c98613023a 0x9dc14a81cb010a 0x86c0e340358286 0x8b401a87070d9a) (w 0x1c6c00787970872 0x964393857f049e 0xb3c1ba8286808b 0x1940f58683069a)) (q (w 0x8b40a9829b0652 0x1143c085bd02fa 0x93c12c857f0e4e 0x1db43b282770032) (w 0x1ddc3cb87790f22 0x1e3400a871b0006 0x241c5264019801e 0x16bc2aa83390c26))) (q (q (w 0x16f413b817d11a6 0xfdc3c087270eca 0x1e3400a801907e6 0xd0433f4019801e) (w 0x16b403385130242 0x9f41e387cb14e2 0x21d2022c1430f7a 0x196c1168065007e)) (q (w 0xc3bc85e50bee 0x2f40228726807f 0x1e5c3c0803f016a 0x1014007871b0eee) (w 0x154c1328788807f 0x127c1168af70d02 0x1e5c01f85bd042a 0x101400782770f1a))))) (q (q (q (q (w 0x10c2be8880807f 0xd4383813d03e6 0x1e5c3c08383045a 0x93c38d8777001e) (w 0x1c9c16f82590e4e 0x1e34202803f04b2 0x56c1164035801e 0x1a4c310883d0d96)) (q (w 0x110c34c868f0d22 0x1de43c8876d0706 0x165c3cb871b0006 0x3c3bb801d001e) (w 0x6400a8765006a 0xff409d80108033 0x274012801e8023 0x1e418e808d0282))) (q (q (w 0x9dc144817b0192 0x8b2012c7bd0286 0x197c2ff8693018a 0x1c1c139813d0cc6) (w 0x11e43c8876d004a 0x10143cb877705a6 0xd600187790f02 0x8b2008c2590021)) (q (w 0xdc33c865f10ea 0x1de43c0877705a6 0x4f4048403f8f2e 0xce443640438e0e) (w 0x1f41418149121a 0x10d4537809b02f6 0x1ef401f802501a2 0x54423c800f0426)))) (q (q (q (w 0x1de416987810086 0xd438d80030eee 0x1c6c3c080110e4e 0x432008c00f0f2e) (w 0x1f9c1de813101b6 0x16a42ba82150872 0x28dc4ff85bd04ee 0x16f413b84790b56)) (q (w 0x3c00a80190022 0x5400884270eca 0x4600787650032 0x52c102807315c5) (w 0x182438380cb0226 0xdc41c4870f0bfe 0x4ec063885d0dd6 0x1e443b680bd04b2))) (q (q (w 0x72a00ac0030ef2 0x1b34393870700a2 0x5b4340824f0016 0x5c3c484c7045a) (w 0xa43cc80110e36 0xc3bc87650f1a 0x66007801d0f2e 0x7602b81790389)) (q (w 0x1e042de87e70129 0xe243a28706804b 0x13141a1813b10fe 0x10142788a3703ba) (w 0x1a2c5c087270f02 0x295c17b87cf0002 0x15b44da80410386 0x165c3cb87990fee))))))))) (q (q (q (q (q (q (q (q (w 0x6c4358403584ee 0x3c42fb86a10b16 0x159c24c403f898e 0x1a9427b8a8b0dce) (w 0x116c263893f0f56 0x1864363819e808b 0x47c40386a1008f 0x28ec340869f04a6)) (q (w 0x1e443b68183045a 0x1de42bd80170f12 0x1e5c1fc83f30006 0x6423c8765006a) (w 0x9438d800f0022 0xa2200bc00f0022 0x10fc3838045061e 0x1e443b6803f027a))) (q (q (w 0x102c203840508f2 0x1e5c00187790306 0x1bc03c80a6807f 0x4f43838289071e) (w 0xca41bf867f07d6 0x101423c82f9007e 0x131c00a87270286 0xc3bc8797080e)) (q (w 0x1d40368706807f 0x17dc1c4843f0506 0x17640a280450066 0x1e443b688cf0036) (w 0x1de40c1840b080e 0x2e405f87970006 0x1a3c10d86d48037 0xdfc263832310ba)))) (q (q (q (w 0x1bc03c80048067 0x1c1c144838f0f2a 0xca433f8033027a 0x9dc17c803f0036) (w 0x84c0a1840508f2 0x131c00a87270f7a 0x1e5c20380010f12 0x229a002c0030ef2)) (q (w 0x212c5a186ad0ac2 0x116c23c80d10796 0x1c9c0a18005080a 0x5c13b8407002a) (w 0x11e43b28035098e 0x43c4800f0032 0xc3bc871b0022 0x1545a440058f2e))) (q (q (w 0x1ec434a804707ce 0x1a7c35386a104a6 0x8b40c18a3b0d02 0x43c487910eda) (w 0x6e3cb80030ef2 0x96409d84870029 0x1e540bb800c802b 0x1b3412787070396)) (q (w 0x9dc116816d0d02 0x3440008789098e 0x5439387bd0286 0x11e401a84c70036) (w 0x143cb80010f12 0x3c00c8765002e 0x4401280110e36 0xddc3034001801e))))) (q (q (q (q (w 0x15344814005823e 0x1eb43bc400d8bea 0x210433f400f8006 0x3c206879b0a1a) (w 0x1c9c06680bd0276 0x1de402081110f02 0x3e000871b0006 0x9b405282070c81)) (q (w 0x3cc0eb805300ca 0xdac04380a28023 0x80c00f8b250ede 0x8b200ac395011a) (w 0x2d41e382ad0f3a 0x2b2c38387650022 0xcbc4ce84bd0f4e 0x197c34686f70286))) (q (q (w 0x1c9c2ff85eb0f6a 0x19d433c87b10cf6 0x103401b85b30cfa 0x1c6c00087910eda) (w 0xb4c00787990ac6 0x1ddc00187790f1a 0xc741c888668023 0x2d4c01581bc802f)) (q (w 0xe74596867f0106 0x1c4c00680f28033 0x1de405e822d00ca 0x3638d80030eee) (w 0x2b44181837d09c5 0x22f432f81d701c6 0x17d42fd88110f62 0x19416980f30bee)))) (q (q (q (w 0x7e2e784568037 0x1c1c00d80b50032 0xc3bb87790eda 0x5c3cc878d0e36) (w 0x6600085cf0e4e 0x8b400c83a9003d 0x1e043f38765001a 0x3c3cc80010022)) (q (w 0xc3bc878d05a6 0x1b7a006c79b0eee 0x13c42b08585117a 0xd7c20285ab0b52) (w 0x4ec1fe82590b76 0x1ddc001877905a6 0x4638d800104fa 0x2cba00cc39d0b5d))) (q (q (w 0x10143b787af0112 0x84c07280c302f6 0x643c080110e4e 0x14343b287d30cfe) (w 0x3c3cc800d0b76 0x43bc878d05a6 0x3638d80030eee 0xcbc40484bd000d)) (q (w 0x1ec43e8869903ae 0x17d42ff88110f6a 0x8b403280f30bee 0x158c23c851f059e) (w 0x1941164007881a 0xf4c33e85ff01e6 0x43c8876d000e 0xa43cc871b0eee)))))) (q (q (q (q (q (w 0xc3bc879b081a 0x140441c8098800f 0xafc3ba86bd0636 0x1342007c2cf05aa) (w 0x11041b989990142 0x26241e382ad05fe 0xf4c33d86f7097a 0x8b403288a5001e)) (q (w 0x17d432c868d065e 0x2d405f808f0dbe 0x1e6c2b1840d000e 0x428f87910eda) (w 0x1e6423c871b0eee 0x1d9400187790052 0x1c840794007801a 0x1941e080b50da6))) (q (q (w 0x1e2411c84050aa6 0x141c08486bb0b4e 0x9d400385bb009e 0x1ddc00087790eca) (w 0x1e006871b0006 0x117c4d884530911 0x10143c482cd0922 0x1f1c0b2816d07a2)) (q (w 0x1c6c36183c30a9a 0x1de401487990002 0x1ec42fb88110006 0x9fc0f1400f8bea) (w 0x82406f8125002e 0x462e7800300fe 0x1c9c05e800f01e5 0x1d9411680650022)))) (q (q (q (w 0x1c3c087e70b9e 0x1c6c3bb8001001a 0x1e741568ab2800f 0x17ec3c488110cbe) (w 0x4ec07b803d0bee 0x171c0888727017a 0x1de400087910eda 0x35c38d80650006)) (q (w 0x4a2006c7770f1a 0x20443d8865f119e 0x17dc2fa85fb0bb2 0xd2407b816b06f2) (w 0xb4c12c813b0a2e 0xfb4082400f80ca 0x5403382630116 0x10c278820912ce))) (q (q (w 0x9d43cd840d1572 0x1ddc3bc82d30872 0x4f41a440198286 0x1dbc0448707070a) (w 0x143445a817b0cfe 0x3c39382130032 0x9d400087910eda 0x194001877905a6)) (q (w 0x3fa007c7770e36 0x4943e6829b0962 0x6428688b50cfe 0x2f439381430426) (w 0x438d800f016a 0x3e3c6800304ea 0x197c34c832f0251 0x17fc40887b50f62))))) (q (q (q (q (w 0x662fb85f50bf6 0x5ec33f80890edd 0x22c083802e8037 0x6c0818117025a) (w 0x52c10980150037 0x10c27887270412 0x158c2068ab90b66 0x1e6400785bb0f36)) (q (w 0x1e3416980d7001a 0x35406887770002 0x1c3b2827501a6 0x3600187790e36) (w 0x5b43cd804f0f11 0xff409d85170f66 0x1e6400080bd04b2 0x19400187790052))) (q (q (w 0x782007c71b0eee 0x6445c181e90ab2 0x9d414d80670a16 0xdac0f1401f8286) (w 0x9d410480df0202 0x4f44be40258286 0x142400a402b870a 0x84c0a182750036)) (q (w 0xd1c2804015804a 0x1f443e686bd09da 0x1e2434680b5057e 0x103401d899d0056) (w 0x1e443b6879b0ac6 0x428f80030ef2 0x1c1c2dd871b00ca 0x1c9c012801f002a)))) (q (q (q (w 0xa43cc822d001e 0x1ddc000800d08f2 0x1c3b280d501a2 0x3600187790e36) (w 0x5ac0b3881b08fd 0x176c28b85f50a96 0x2f4032813900c2 0x1954383400f84b2)) (q (w 0x1e443b68727001e 0x1043cc80010e36 0xc3bc878d05a6 0x63c59d40158eee) (w 0x1674596401b8b9e 0x173c00a80170036 0x115400040158002 0x4cc1358b2c802f))) (q (q (w 0x2e0c3c480970922 0x82c0b2816d0c26 0x1c1c09c85db0a2e 0x96438d80bd0002) (w 0x4439380170caa 0x1e641168065002a 0x1e043f380410b9e 0x3443bb8001001a)) (q (w 0x1c6c003876504ea 0x362e787fe800f 0x32008c3a711fd 0x29e2006c7810fce) (w 0xe040f682510372 0x25f44a485170bee 0x2f40b6805f1216 0x14c28b40158276))))))) (q (q (q (q (q (q (w 0xe9c4b38009049e 0x1c1c49980148013 0x428f87990012 0x5b4001877904ea) (w 0x2638d813b017a 0x272443880210225 0x1a942fe85e900be 0x18dc31c851700b6)) (q (w 0x208c05e83c304b2 0x2200ac16d0276 0x1db400a87990b8e 0x438d80030ef2) (w 0x35c3c68765000e 0x1c1c1d3853c8013 0x272448584f1098a 0x1f4435285fd1482))) (q (q (w 0x88c31886370c72 0xc3bc871b0002 0x13f418d401782da 0x29f43d781a915ae) (w 0x4f402f87bb090e 0x6e206856302da 0x6c008c0110e0d 0x93c00b80bf0172)) (q (w 0x1c6c3c8876d0536 0xc3bc81430002 0x940688444802f 0x824383813d00be) (w 0x17c28b401f83d6 0x293438380b5027a 0x169c4b582b911fe 0x273c28788b514de)))) (q (q (q (w 0x5c12780670f36 0x1c6c13a801f0536 0x50c060878902da 0x408887990426) (w 0x7b401c8806802f 0x25242fa817f04a6 0x17c09e890b0a2e 0xe419283ba803f)) (q (w 0x68430b86210fa2 0x2fc00d82530c76 0x17c41187bb003e 0x5cc206816d027a) (w 0x23fa00dc45b0ac6 0x6c38383a70412 0x1e6400b85bb0f36 0x2439381110426))) (q (q (w 0x1e443b680c10f12 0x1d9400380010e36 0x35c00187790f1a 0x4040138b248013) (w 0x51c14d80df004a 0x50c17c8ae704ea 0xe415b40178182 0x95c2a687b10fa2)) (q (w 0x145c44d85f504a6 0x1eec02f816d1216 0x6e2068563027a 0x14242858081005d) (w 0x25ac08081c90a76 0x2b9c42f811b0242 0x6c05a80c105f2 0x8b40a184790f22))))) (q (q (q (q (w 0x5c14980c10f12 0x158c20685b30e4e 0xa43cc81090f36 0x2b9c00187790e36) (w 0x1d94004800705f2 0x1c9c10980110002 0x1e6c2b1840d0b66 0x1c17c8ae70212)) (q (w 0xa43cc80010eca 0xc3bc871b0012 0x4f402f8b708023 0x404126848901a2) (w 0x37c29b80250e0e 0x5c14980110412 0x10342d9872704ea 0x2b9c084879b0ac6))) (q (q (w 0x1c6c014879905f2 0x2411680030ef2 0x3400080070eca 0x1d941178001000e) (w 0x1e09289248003 0x732004c02d0eb9 0xc44c802d0c7a 0xfbc0008b990002)) (q (w 0x411887690002 0x461188000801b 0x36000800d0d7d 0x5e439854300b9) (w 0x1a340c485ff016d 0x1e3c06980d50d32 0x2ec16983c50892 0x15b4016870d0eba)))) (q (q (q (w 0x22643b183830ea2 0x3411880030002 0x4ec41a400d8002 0x43928001001a) (w 0x411d800107de 0x362006c0010d7e 0x5c04f401b8006 0xb4c1c1813b11e2)) (q (w 0x1d743b3829707fa 0xb43a8801b0ec6 0x36008800d0002 0x3400bc7250001) (w 0x340088754801b 0x3435f8000801b 0x7e2068768801b 0x88a010c16b00b5))) (q (q (w 0x17ac02580f70336 0x166434c868d0bfe 0x2f434d802115ae 0x158426288a2804b) (w 0x9e0ed85910b2a 0x1a3436c81d50095 0x95401384470d82 0x14012824f04a2)) (q (w 0x1d7c3a885c3044e 0x4016875d09e6 0x2002c7690ece 0x7c0028025852e) (w 0x3417c85730036 0x1409d8296800b 0x86407440058002 0xa4434b83b7025a)))))) (q (q (q (q (q (w 0x28dc52c870b0162 0x4d444a8b5b035e 0x1d9c2b688791672 0x165c01680030b72) (w 0x157a00fc0eb0002 0x8ec38a40278466 0x400f82968053 0x16008800d000a)) (q (w 0xff412c87b30ed1 0xae2068578803f 0x49c0058b631405 0x7e17c8573003e) (w 0xa638e86810051 0x14006801f0001 0xa4000401f8036 0x15cc0158589046e))) (q (q (w 0x400f813b0486 0x96400d800d05f2 0x312002c011000a 0x14392400d8d2a) (w 0x1600086bf0002 0x137c1ac812b0ed1 0xa442288a53080a 0x9ec3aa875d0376)) (q (w 0x6c3c180eb005a 0x400284391122 0xcfc22b401f8ec6 0x3c58d86ff16ae) (w 0x1d543ae82d30b9a 0x6c3a884390ebe 0x7c0938001005a 0x411880050002)))) (q (q (q (w 0x3e0008231004a 0x13cc26281f316e9 0x1d745b185950dfe 0xb43b4829102ae) (w 0x2bc51f80130b82 0x8644d08a93019e 0xa2c22b844d01f2 0x2d4252823302b2)) (q (w 0xb42b982a10abe 0x22442e0800305f2 0x4e00780050002 0x400fc5cd004d) (w 0x278c0058786804b 0x157a005c02d0b9a 0x28ea013c2f916c6 0x1734013816d103e))) (q (q (w 0x401282970016 0x3c00882f90ae6 0x1600b8013000a 0x2005c1270001) (w 0x18f4170400f8232 0x43c11887550eb2 0xc44c80051122 0x1bfa008c00f0002)) (q (w 0x6fc1b08759038e 0x27d405a8a4908ba 0xa7426281f5060e 0x16543a486970abe) (w 0x170c11e89d10462 0x2244000800504ce 0x20d4000800b0022 0x45cc80010476))))) (q (q (q (q (w 0x4e4e8829c8023 0x8c458181bb04f5 0xa2c50b40179122 0x49c00b801302b2) (w 0x22442e08005021e 0x1762008c0010022 0x2c24329868901aa 0x28431389f90b02)) (q (w 0x4e20380c5087a 0x4c00bc2310ea1 0x2bac1fc82f28027 0x55447980130ed6) (w 0x47c367869314c6 0x17fc2f587b50f62 0x196c32c86610cbe 0x19443a81150cc6))) (q (q (w 0x4e1f782d30706 0xaa433882d9148d 0x3141f9844105ce 0x160c2c283b1101a) (w 0x19dc365869510f6 0x1bdc2ff85eb0f6a 0x1be437886f30dea 0x3a012c56315c2)) (q (w 0x6c00880010026 0x1a3c062400f8016 0x280c3b440138bee 0xa611882f916c6) (w 0xae0098217081a 0xaa006c5fd0019 0x2b84014402b802e 0x4c00682170dee)))) (q (q (q (w 0x3600b802b0232 0x88458486890a05 0x17ac37381870c56 0x1a941298619008e) (w 0x1a0410b81830d52 0x4e263816d1476 0x464206843d0052 0x4008801b001a)) (q (w 0x20543ef82828057 0x2d8c1128023057a 0x149411884f305f2 0x1dc2bf871f06e2) (w 0x9437882570f6a 0x4642bd8ae10456 0x1b1c220830c8047 0x85c0c1801304a6))) (q (q (w 0xac01180290d02 0x6c007800d0232 0x400280110016 0x1afc000801702de) (w 0x32c3a9400d8002 0x3e03289a70a7e 0x34009cb990001 0x411d8001106a)) (q (w 0xd6420284b4801b 0x16343b440178232 0x22641f780170462 0x400680050006) (w 0x400f800c8007 0x8ac3b440178006 0x8c404a8027080a 0x4640a985cd13fe)))))))) (q (q (q (w 0x3400180170022 0xe0098001000a 0x2002c40f00d5 0x138401840098012) (w 0x1d44001803d0eb6 0x36005875f0002 0x2400681110cad 0x3a006c0030ece)) (q (w 0xb4c002875f0032 0x2c00685630012 0x1600d840d0ea2 0x3609d81110e45) (w 0xdc422088450a79 0x19e43da865f128a 0x11042c2400f8cea 0x17ac32f86eb128a))) (w 0x8c21f0c6e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031669),(1,1966133),(2,55010810702349649261625369),(3,9408924948466899329172),(4,12214648885),(5,434216),(6,9335137968869297365017),(7,31333796173738393043426502327538061129603661176857),(8,1393962648821591602439065392576090312536170516),(10,20771276772421694232978857711550832665),(13,704565),(14,42374233824928107588526312884099522601),(16,2213848002167532888069),(30,17614360282425264705092823679706013716),(51,12685000861),(93,9224493533224059527255),(110,14610384314609596538926),(114,140203907596445),(148,255944746921214765512029718413402192626781014425149465),(213,1135007172124975157),(366,1405117107302171006416665046932851714827665416),(369,103367843513969610435272711),(388,1153045214631919776),(558,14631420108),(646,17114734799),(668,125908712800453),(748,1787965337157812228),(757,3547445),(761,2031668),(816,3514697),(829,3514711),(836,11363433067675876794373),(876,477416199010238508),(922,9187564042126802657476),(969,13208945173718406717513),(975,12618036868861838114889),(983,28412966809682178847457288),(997,2056340),(1050,16711352344),(1056,140204713058509),(1084,1564798),(1091,16711024712),(1114,140754602909886),(1127,119687567288493311217205314),(1140,9445818456959444705440),(1178,140203907317905),(1190,100067437314064),(1222,8892267488468502978700),(1223,1153061709118578863),(1329,12618036865012607426579),(1356,1148555360645005502),(1362,124826276812127629019258942),(1372,38388006954235494054682697),(1413,1153061708514443439),(1421,12215132256),(1428,2039860),(1446,1153054010859167904),(1451,140752589643936),(1456,1121524412534620260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x176455286310d11 0x94c12b80dd0db2 0xf4c2a680ed0022 0x3c171879f14c6) (w 0x253427884ff0b96 0x241698ab90ebe 0x4f400687670ac6 0xc28f8001000a)) (q (w 0x6c20687510016 0xc28f8001110e 0xc24474845c800b 0x1d6458d8b4d16ae) (w 0x4001800d8b96 0x21043b34005800a 0x2c2c2a8801c801f 0x1d6c20280bb0a72))) (q (q (w 0x147c16e87af16c2 0x3c16980650ea2 0x21e42e588b508ba 0x2c00287690a1a) (w 0x4600080030036 0x3942ec81ab0041 0x1d7c3a88405119e 0x19c3e5898e8027)) (q (w 0x2d43918143000e 0x1d443ad803d002a 0x22d422e800f0ebe 0x1da428688790b96) (w 0xc00d800b000a 0x19ec09440078002 0x1ad435985eb0cc2 0x11643c98a98802b)))) (q (q (q (w 0x14e439a40178aa2 0x5400b800708ba 0x4406980d50026 0x15ec194875f0ea2) (w 0x172c45a845d001e 0x143b4850d10f2 0x4001801b0016 0xe844c68066800f)) (q (w 0x1bfc391893500fa 0x1c09b813d0276 0x172c28688b508ba 0x4004876910f2) (w 0x400680050006 0xc28f88870006 0x20d400082310002 0x6000823b0002))) (w 0x459440038be6 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h110 h122 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1223 96),(R Z2351 u42 42),Z3443⟩,⟨Z293,Z1592,(R (R Z2619 u52 52) u59 59),Z3735⟩,⟨(R u79 Z647 79),(R (R Z1842 u44 44) u52 52),Z2829,Z3906⟩,⟨Z933,Z2026,(R (R Z3179 u58 58) u64 64),(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1312 u28 28) u58 58),(R u79 Z2415 79),Z3515⟩,⟨Z402,(R u37 (R u1 Z1677 1) 37),Z2684,Z3776⟩,⟨(R Z723 u110 110),(R u101 Z1891 101),Z2862,Z3944⟩,⟨(R (R Z1013 u28 28) u52 52),Z2053,Z3245,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),Z2450,Z3608⟩,⟨(R u106 Z489 106),Z1754,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R u79 Z805 79),(R u101 Z1938 101),Z2911,(R Z4031 u60 60)⟩,⟨(R u85 Z1107 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3302,(R u85 Z1107 85)⟩⟩,⟨⟨Z159,Z1536,Z2537,Z3658⟩,⟨(R u79 Z555 79),Z1797,Z2794,Z3874⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1988 101),Z3105,(R Z4060 u27 27)⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),Z3327,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1228 96),Z2385,Z3458⟩,⟨Z333,(R u79 Z1598 79),(R Z2641 u123 123),Z3752⟩,⟨(R u79 Z656 79),Z1863,Z2838,Z3921⟩,⟨(R Z957 u27 27),Z2031,Z3186,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1393 u123 123),Z2420,Z3522⟩,⟨Z406,(R u101 (R u65 Z1703 65) 101),Z2690,Z3783⟩,⟨(R u79 Z761 79),Z1905,(R (R Z2881 u52 52) u64 64),Z3960⟩,⟨(R u85 Z1060 85),Z2057,(R Z3260 u123 123),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1467 21),(R (R Z2460 u44 44) u64 64),Z3612⟩,⟨(R u106 Z503 106),(R u106 Z1758 106),Z2765,Z3828⟩,⟨(R u79 Z810 79),(R u37 Z1959 37),(R u57 Z2926 57),Z4046⟩,⟨(R u85 Z1112 85),Z2170,(R u96 Z3306 96),(R u85 Z1112 85)⟩⟩,⟨⟨Z176,Z1546,(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨Z562,Z1801,Z2798,Z3878⟩,⟨Z896,(R u101 Z1998 101),(R u57 Z3117 57),(R Z4064 u27 27)⟩,⟨Z1180,Z2299,Z3337,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1274 121),Z2394,Z3501⟩,⟨(R u79 Z343 79),(R u96 (R u92 Z1644 92) 96),Z2674,Z3760⟩,⟨Z693,(R Z1868 u108 108),Z2842,Z3928⟩,⟨Z980,Z2045,(R (R Z3207 u110 110) u122 122),(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u92 Z1427 92) 96),(R u79 Z2426 79),Z3563⟩,⟨(R u65 Z450 65),Z1725,Z2697,Z3789⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),(R (R Z2885 u52 52) u64 64),Z3992⟩,⟨(R u85 Z1069 85),(R u57 Z2080 57),Z3292,(R u85 Z1069 85)⟩⟩,⟨⟨Z139,Z1506,(R (R Z2484 u108 108) u110 110),Z3635⟩,⟨Z512,Z1771,Z2769,Z3832⟩,⟨(R u96 Z817 96),(R u37 Z1970 37),(R u121 Z2939 121),(R Z4051 u27 27)⟩,⟨(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),Z3311,(R u21 Z1131 21)⟩⟩,⟨⟨Z182,(R u96 (R u79 Z1582 79) 96),(R Z2589 u122 122),Z3680⟩,⟨(R (R Z588 u28 28) u44 44),Z1811,Z2806,Z3882⟩,⟨Z900,Z2011,(R u121 Z3138 121),Z4102⟩,⟨Z1195,(R Z2325 u110 110),Z3399,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,Z2411,Z3509⟩,⟨Z379,(R u96 (R u92 Z1651 92) 96),Z2678,Z3764⟩,⟨(R Z719 u110 110),(R u37 Z1875 37),Z2854,Z3935⟩,⟨Z990,Z2049,(R (R Z3232 u59 59) u64 64),(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u92 Z1438 92) 96),Z2435,Z3569⟩,⟨Z462,(R u106 Z1749 106),(R u37 (R u21 Z2719 21) 37),Z3816⟩,⟨Z788,(R u101 Z1932 101),Z2907,(R Z4012 u60 60)⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),(R u96 Z3297 96),(R u21 Z1080 21)⟩⟩,⟨⟨Z151,Z1519,Z2488,Z3652⟩,⟨Z547,Z1782,Z2777,Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),Z1983,(R u121 Z2943 121),(R Z4056 u27 27)⟩,⟨(R u21 Z1144 21),(R (R Z2220 u108 108) u123 123),Z3321,(R u21 Z1144 21)⟩⟩,⟨⟨Z284,(R u96 (R u79 Z1587 79) 96),Z2594,Z3721⟩,⟨(R u92 Z603 92),Z1818,Z2814,Z3886⟩,⟨Z928,Z2022,Z3155,(R Z4130 u60 60)⟩,⟨(R u96 Z1216 96),Z2343,Z3434,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1224,(R Z2354 u42 42),Z3445⟩,⟨(R Z296 u69 69),(R u79 Z1595 79),Z2626,Z3742⟩,⟨(R u79 Z648 79),(R (R Z1843 u44 44) u52 52),Z2830,Z3910⟩,⟨Z936,Z2028,(R (R Z3180 u58 58) u64 64),Z4139⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1314 u28 28) u58 58),Z2416,Z3517⟩,⟨Z403,(R u37 (R u1 Z1678 1) 37),Z2685,Z3778⟩,⟨(R u79 Z754 79),(R u101 Z1895 101),Z2863,(R Z3945 u27 27)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2054,Z3251,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1455 21),(R (R Z2456 u44 44) u64 64),Z3609⟩,⟨(R u106 Z492 106),(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨(R u96 (R u79 Z806 79) 96),(R u101 Z1941 101),(R u57 Z2923 57),(R Z4034 u27 27)⟩,⟨(R u85 Z1108 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u96 Z3303 96),(R u85 Z1108 85)⟩⟩,⟨⟨Z160,(R u96 Z1540 96),Z2541,Z3660⟩,⟨(R u79 Z556 79),Z1798,Z2795,Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),(R u57 Z3106 57),(R Z4061 u27 27)⟩,⟨(R u85 Z1168 85),(R u37 Z2281 37),Z3328,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,Z2387,Z3470⟩,⟨(R u79 Z334 79),(R u79 Z1599 79),(R Z2642 u123 123),Z3756⟩,⟨(R u79 Z657 79),(R Z1865 u108 108),Z2839,Z3922⟩,⟨(R Z962 u27 27),Z2042,Z3193,Z4148⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R u92 Z1421 92) 96),(R u79 Z2421 79),Z3524⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1704 65) 101),Z2691,Z3784⟩,⟨(R u79 Z763 79),(R u37 Z1906 37),(R Z2882 u52 52),Z3984⟩,⟨(R u85 Z1062 85),Z2058,(R Z3262 u123 123),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨(R u106 Z504 106),Z1761,Z2766,Z3829⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1960 37),(R u57 Z2927 57),(R Z4047 u60 60)⟩,⟨Z1128,Z2188,(R u96 Z3308 96),Z1128⟩⟩,⟨⟨Z177,Z1553,(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨Z565,Z1808,Z2802,Z3879⟩,⟨Z897,(R u101 Z1999 101),(R u57 Z3118 57),Z4079⟩,⟨Z1182,(R u101 Z2316 101),Z3339,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1277 121),Z2399,Z3505⟩,⟨(R u79 Z344 79),(R u96 (R u92 Z1645 92) 96),Z2675,Z3761⟩,⟨Z697,(R Z1869 u108 108),Z2849,Z3931⟩,⟨Z982,Z2046,(R (R Z3209 u110 110) u122 122),(R Z4157 u60 60)⟩⟩,⟨⟨Z88,(R u96 (R u92 Z1432 92) 96),(R u79 Z2427 79),Z3564⟩,⟨Z455,Z1728,Z2698,Z3791⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),Z2888,Z3998⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2093 106) 121),Z3293,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,Z1507,(R Z2485 u110 110),Z3641⟩,⟨Z516,Z1773,Z2770,Z3835⟩,⟨(R u96 Z819 96),(R u37 Z1971 37),(R u121 Z2940 121),(R Z4052 u27 27)⟩,⟨(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3317,(R u21 Z1133 21)⟩⟩,⟨⟨Z186,(R u96 Z1583 96),(R Z2591 u122 122),Z3716⟩,⟨(R (R Z589 u28 28) u44 44),Z1813,Z2811,Z3883⟩,⟨Z901,Z2016,(R u121 Z3143 121),Z4105⟩,⟨Z1201,Z2332,Z3427,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,(R u79 Z2412 79),Z3510⟩,⟨Z382,(R u96 Z1656 96),Z2679,Z3765⟩,⟨(R Z720 u110 110),(R u37 (R Z1888 u5 5) 37),Z2855,(R Z3937 u60 60)⟩,⟨Z992,Z2050,(R (R Z3233 u59 59) u64 64),(R Z4166 u60 60)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1439 92) 96),Z2437,Z3570⟩,⟨Z470,Z1750,(R u37 (R u21 Z2720 21) 37),Z3817⟩,⟨Z790,(R u101 Z1934 101),Z2908,Z4016⟩,⟨(R u21 Z1086 21),(R u121 Z2106 121),(R u96 Z3299 96),(R u21 Z1086 21)⟩⟩,⟨⟨Z155,(R Z1524 u32 32),(R u57 Z2490 57),Z3653⟩,⟨(R u79 Z550 79),Z1785,Z2790,Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),(R u121 Z2944 121),(R Z4057 u27 27)⟩,⟨(R u85 Z1156 85),(R (R Z2221 u108 108) u123 123),Z3322,(R u85 Z1156 85)⟩⟩,⟨⟨Z287,(R u96 Z1588 96),(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨(R (R Z639 u5 5) u15 15),Z1819,Z2815,Z3895⟩,⟨Z929,Z2023,Z3158,Z4133⟩,⟨(R u96 Z1217 96),Z2344,Z3436,(R u96 Z1217 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1225 96),Z2382,Z3446⟩,⟨(R u79 Z331 79),(R u79 Z1596 79),Z2630,Z3746⟩,⟨Z651,(R (R Z1844 u44 44) u52 52),Z2832,Z3911⟩,⟨Z943,Z2029,(R (R Z3181 u58 58) u64 64),Z4140⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1369 92),(R u79 Z2417 79),Z3519⟩,⟨Z404,(R u101 (R u65 Z1692 65) 101),Z2687,Z3780⟩,⟨(R u79 Z755 79),(R u101 Z1898 101),Z2875,Z3952⟩,⟨(R (R Z1015 u28 28) u52 52),Z2055,(R Z3258 u123 123),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),(R Z2457 u44 44),Z3610⟩,⟨(R u106 Z495 106),(R u106 Z1756 106),Z2753,Z3826⟩,⟨(R u79 Z807 79),(R Z1957 u110 110),(R u57 Z2924 57),Z4038⟩,⟨(R u85 Z1109 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3304,(R u85 Z1109 85)⟩⟩,⟨⟨Z161,(R u96 Z1541 96),(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨(R u79 Z557 79),Z1799,Z2796,Z3876⟩,⟨Z883,(R u101 Z1996 101),(R u57 Z3111 57),(R (R Z4062 u27 27) u60 60)⟩,⟨(R u85 Z1170 85),(R u37 Z2287 37),Z3331,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),Z2388,Z3472⟩,⟨(R u79 Z335 79),(R u96 (R u92 Z1638 92) 96),(R Z2644 u123 123),Z3758⟩,⟨(R Z669 u69 69),(R Z1866 u108 108),Z2840,(R Z3924 u27 27)⟩,⟨Z970,Z2043,(R (R Z3205 u110 110) u122 122),(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u92 Z1425 92) 96),(R u79 Z2424 79),Z3525⟩,⟨(R u65 Z440 65),Z1712,Z2693,Z3786⟩,⟨(R u79 Z771 79),(R u37 Z1907 37),(R Z2883 u64 64),(R Z3985 u27 27)⟩,⟨(R u85 Z1064 85),Z2064,(R Z3263 u123 123),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1496,(R (R Z2482 u108 108) u110 110),Z3620⟩,⟨(R u106 Z505 106),Z1765,Z2767,Z3830⟩,⟨(R u79 Z812 79),(R u37 Z1961 37),(R u57 Z2928 57),Z4048⟩,⟨Z1129,(R (R Z2191 u44 44) u59 59),(R u96 Z3309 96),Z1129⟩⟩,⟨⟨Z179,(R (R (R Z1574 u15 15) u27 27) u32 32),Z2579,Z3668⟩,⟨Z566,Z1809,Z2803,Z3880⟩,⟨Z898,(R u101 Z2000 101),(R u121 Z3132 121),(R Z4097 u60 60)⟩,⟨Z1188,(R u101 Z2317 101),Z3341,Z1188⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1280 121),(R Z2408 u15 15),Z3506⟩,⟨(R u79 Z346 79),(R u96 Z1646 96),Z2676,Z3762⟩,⟨Z698,(R Z1870 u108 108),Z2850,Z3932⟩,⟨Z983,Z2047,(R (R Z3210 u110 110) u122 122),Z4161⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1433 92) 96),(R u79 Z2428 79),Z3566⟩,⟨Z459,(R Z1734 u42 42),(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨(R u79 Z776 79),(R u37 Z1913 37),Z2892,Z4008⟩,⟨(R u21 Z1077 21),(R u121 (R u106 Z2096 106) 121),(R u96 Z3294 96),(R u21 Z1077 21)⟩⟩,⟨⟨Z149,Z1517,(R Z2486 u108 108),Z3645⟩,⟨Z521,Z1774,Z2771,Z3839⟩,⟨(R u96 Z822 96),(R u37 Z1972 37),(R u121 Z2941 121),(R Z4053 u27 27)⟩,⟨(R u21 Z1140 21),(R (R Z2217 u108 108) u123 123),Z3318,(R u21 Z1140 21)⟩⟩,⟨⟨Z247,(R u96 (R u79 Z1585 79) 96),(R Z2592 u122 122),Z3718⟩,⟨(R (R Z590 u28 28) u44 44),Z1814,Z2812,Z3884⟩,⟨Z903,Z2017,(R u121 Z3144 121),Z4107⟩,⟨(R Z1203 u32 32),Z2333,Z3432,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1310 u28 28) u58 58),Z2413,Z3512⟩,⟨Z400,(R u37 (R u1 Z1666 1) 37),Z2680,Z3773⟩,⟨(R Z721 u110 110),(R u101 Z1889 101),Z2856,Z3939⟩,⟨Z1001,Z2051,(R (R Z3234 u59 59) u64 64),Z4167⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1444 92),Z2439,Z3598⟩,⟨Z471,(R u106 Z1752 106),(R u101 (R u85 Z2736 85) 101),Z3820⟩,⟨Z795,(R u101 Z1935 101),Z2909,(R Z4018 u27 27)⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),(R u96 Z3300 96),(R u85 Z1103 85)⟩⟩,⟨⟨Z156,(R u96 Z1529 96),Z2511,Z3654⟩,⟨(R u79 Z551 79),Z1788,Z2791,Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4058 u27 27)⟩,⟨(R u85 Z1159 85),(R Z2222 u123 123),Z3323,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,(R u96 (R u79 Z1589 79) 96),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1839 u44 44) u52 52),Z2823,Z3896⟩,⟨Z930,Z2024,Z3167,Z4134⟩,⟨Z1218,Z2345,Z3437,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1227,Z2383,Z3456⟩,⟨Z332,Z1597,Z2636,Z3747⟩,⟨Z654,Z1860,Z2837,(R Z3915 u60 60)⟩,⟨Z946,Z2030,(R (R Z3184 u58 58) u64 64),Z4141⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1370 92),(R u79 Z2418 79),Z3521⟩,⟨Z405,(R u101 (R u65 Z1698 65) 101),Z2689,Z3782⟩,⟨(R u79 Z757 79),(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u52 52) u64 64),(R Z3958 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2056,(R Z3259 u123 123),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1462 21),(R (R Z2458 u44 44) u64 64),Z3611⟩,⟨(R u106 Z500 106),Z1757,Z2764,Z3827⟩,⟨(R u96 (R u79 Z809 79) 96),Z1958,(R u57 Z2925 57),Z4041⟩,⟨(R u85 Z1111 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u96 Z3305 96),(R u85 Z1111 85)⟩⟩,⟨⟨Z174,(R u96 Z1542 96),(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨Z558,Z1800,Z2797,Z3877⟩,⟨Z894,(R u101 Z1997 101),(R u57 Z3112 57),(R Z4063 u27 27)⟩,⟨(R u85 Z1171 85),(R u37 Z2296 37),Z3333,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2390,Z3500⟩,⟨Z336,(R u96 (R u92 Z1643 92) 96),(R Z2646 u123 123),Z3759⟩,⟨Z671,Z1867,Z2841,Z3927⟩,⟨Z979,Z2044,(R Z3206 u122 122),Z4154⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u92 Z1426 92) 96),Z2425,Z3545⟩,⟨(R u65 Z441 65),Z1724,Z2696,Z3787⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64),(R Z3986 u27 27)⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),Z3291,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R (R Z2483 u108 108) u110 110),Z3632⟩,⟨Z506,Z1770,Z2768,Z3831⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4049⟩,⟨(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),(R u96 Z3310 96),(R u21 Z1130 21)⟩⟩,⟨⟨Z180,(R u96 Z1580 96),(R Z2588 u122 122),Z3670⟩,⟨Z567,Z1810,Z2804,Z3881⟩,⟨Z899,Z2009,(R u121 Z3137 121),(R Z4098 u60 60)⟩,⟨Z1189,(R u101 Z2322 101),Z3375,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1282,Z2409,Z3508⟩,⟨(R Z349 u69 69),(R u96 (R u92 Z1650 92) 96),Z2677,Z3763⟩,⟨Z703,(R u37 Z1873 37),Z2851,Z3933⟩,⟨Z989,Z2048,Z3211,(R Z4162 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u92 Z1437 92) 96),Z2429,Z3568⟩,⟨Z460,(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨Z777,(R u37 Z1915 37),Z2894,(R Z4011 u60 60)⟩,⟨(R u21 Z1078 21),(R u121 (R u106 Z2100 106) 121),Z3296,(R u21 Z1078 21)⟩⟩,⟨⟨Z150,Z1518,(R (R Z2487 u108 108) u110 110),Z3651⟩,⟨(R (R Z538 u15 15) u27 27),Z1775,Z2776,Z3854⟩,⟨(R u96 Z823 96),(R u37 Z1974 37),(R u121 Z2942 121),(R Z4055 u27 27)⟩,⟨(R u21 Z1142 21),(R (R Z2219 u108 108) u123 123),Z3319,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1586 96),(R Z2593 u122 122),Z3719⟩,⟨(R (R Z591 u28 28) u44 44),Z1817,Z2813,Z3885⟩,⟨Z925,Z2019,(R u121 Z3150 121),(R Z4111 u60 60)⟩,⟨(R Z1206 u32 32),Z2339,Z3433,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1311 u28 28) u58 58),Z2414,Z3514⟩,⟨Z401,(R u37 (R u1 Z1672 1) 37),Z2681,Z3775⟩,⟨(R Z722 u110 110),(R u101 Z1890 101),Z2859,Z3942⟩,⟨(R (R Z1011 u28 28) u52 52),Z2052,(R (R Z3236 u59 59) u64 64),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),Z1447,Z2444,Z3602⟩,⟨Z473,(R u106 Z1753 106),(R u101 (R u85 Z2742 85) 101),Z3821⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 Z1937 101),Z2910,Z4025⟩,⟨(R u85 Z1106 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3301,(R u85 Z1106 85)⟩⟩,⟨⟨Z158,(R u96 Z1530 96),(R u121 Z2516 121),Z3656⟩,⟨Z554,Z1796,Z2793,Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4059 u27 27)⟩,⟨(R u85 Z1166 85),Z2276,Z3325,(R u85 Z1166 85)⟩⟩,⟨⟨Z291,(R u79 Z1591 79),(R (R Z2618 u52 52) u59 59),Z3733⟩,⟨(R u79 Z645 79),(R Z1840 u44 44),Z2824,(R Z3902 u27 27)⟩,⟨Z932,Z2025,Z3178,Z4137⟩,⟨(R u96 Z1222 96),Z2349,Z3439,(R u96 Z1222 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
