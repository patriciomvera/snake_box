import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2738947 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125357748158536) (lf 286725) (lf 286725)) (lf 16040468655) (lf 52232641470487) (lf 1153060609606910172)) (node (lf 9887797121270329483268) (lf 9076653869361651925142) (lf 17114587351) (lf 3309863)) (node (lf 12550627475) (lf 1613893) (lf 8855486620552901755048) (lf 1245219)) (node (lf 100616656707719) (lf 3984911095072614285324) (lf 62129789829200) (lf 100066832859176))) (node (node (node (lf 1409359877) (lf 139652339056726) (lf 1409359877) (lf 1409359877)) (lf 7583703085) (lf 15101255833) (lf 140204578824383)) (node (lf 6493974569610265067656) (lf 516155) (lf 6913040483) (lf 3195211)) (node (lf 2214830097) (lf 56630687899719) (lf 62129722662957) (lf 16912679036)) (node (lf 97318121824421) (lf 7449862223) (lf 1007699) (lf 13087703092))) (node (node (node (lf 1543577607) (lf 15435915366) (lf 1543577607) (lf 1543577607)) (lf 3959873587) (lf 4501428942933745877018) (lf 1157564758855909600)) (node (lf 1243022085866012676) (lf 8389042205) (lf 61029808136231) (lf 3309933)) (node (lf 29139809902597) (lf 44535120453701) (lf 8855504637150434525356) (lf 16107044892)) (node (lf 385069) (lf 53331750395977) (lf 1126035161941164210) (lf 123157516910646))) (node (node (node (lf 40134925950983) (lf 139654083887216) (lf 40134925950983) (lf 40134925950983)) (lf 101167217803412) (lf 1135030266232520908) (lf 3326217)) (node (lf 12282175639) (lf 17114325167) (lf 128108608659657) (lf 98965710602256)) (node (lf 6641602578041397330052) (lf 1794253) (lf 132507192058031) (lf 14362632278)) (node (lf 892973) (lf 8855446076609906966728) (lf 8523833435) (lf 15302418532)))) (node (node (node (node (lf 548883) (lf 131954818023496) (lf 548883) (lf 548883)) (lf 12819226767) (lf 51682885648406) (lf 140754468831452)) (node (lf 112161729912964) (lf 101717107974313) (lf 53332690051153) (lf 3260715)) (node (lf 2214830093) (lf 11953940561512599404548) (lf 1925227) (lf 12215058486)) (node (lf 127005338427527) (lf 15906480325) (lf 62129655382064) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 15772418144) (lf 4630683653) (lf 4630683653)) (lf 97318524493969) (lf 1843353) (lf 9445881521099197104318)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 59380406698052) (lf 3342667)) (node (lf 15100813457) (lf 56630687883271) (lf 68726792429645) (lf 11274616860)) (node (lf 101716705222821) (lf 16040730831) (lf 679987) (lf 125356405981236))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 14967070875) (lf 3195139)) (node (lf 99516071190661) (lf 8523341883) (lf 60480052314150) (lf 3285391)) (node (lf 55528894275589) (lf 43985364631560) (lf 62129856897103) (lf 11274616867)) (node (lf 1433773) (lf 62128917192777) (lf 17114783975) (lf 15772074038))) (node (node (lf 9740205138888510980100) (lf 34638307581975) (lf 53332690001999) (lf 3293461)) (node (lf 12282159251) (lf 4228259873) (lf 132506789404841) (lf 109960827043856)) (node (lf 56628003282983) (lf 1925327) (lf 140203773452495) (lf 15302156388)) (node (lf 11611185293) (lf 1761491) (lf 16980599003) (lf 1925187)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 14430036119) (lf 69827176546398)) (node (lf 13892722831) (lf 136901614297257) (lf 436900847076114464) (lf 3277117)) (node (lf 3394345040695296950284) (lf 125907571875973) (lf 1007723) (lf 14362542166)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 141303419314385) (lf 11275165736))) (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (lf 132503030833321) (lf 15101141145) (lf 141304359002353)) (node (lf 10134659219) (lf 483357) (lf 130307766132901) (lf 3277149)) (node (lf 811043) (lf 127008023109831) (lf 132507057823949) (lf 1597468)) (node (lf 101716705222793) (lf 16040845519) (lf 2023635) (lf 131953475846196))) (node (node (node (lf 13355786375) (lf 16643981419) (lf 13355786375) (lf 13355786375)) (lf 29140413874196) (lf 53332555816989) (lf 3293443)) (node (lf 1237015) (lf 69823216705591) (lf 9076870068535266394310) (lf 3187075)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 69826438291535) (lf 12214255651)) (node (lf 1925295) (lf 101553310987325458780586000) (lf 16577781943) (lf 139650191573046))) (node (node (lf 92919001325703) (lf 34088551759894) (lf 69825364418639) (lf 3277079)) (node (lf 14429905047) (lf 565315) (lf 132506789388489) (lf 126453501706256)) (node (lf 56628540203047) (lf 1679437) (lf 8855513644349823500462) (lf 16107044899)) (node (lf 3288719399) (lf 1810643) (lf 16846119099) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 15772336214) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 1761481) (lf 141304358985919)) (node (lf 927837190414786694) (lf 136901614280857) (lf 17248821457) (lf 3342661)) (node (lf 999903581619568782) (lf 8412634141899923931268) (lf 2056427) (lf 1245291)) (node (lf 26391030841380) (lf 7449747535) (lf 8892402629997261095088) (lf 138549740404776))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (lf 1080961229026328744) (lf 1794139) (lf 141304358904033)) (node (lf 7748434236364146507923) (lf 1024053) (lf 1044961022799544484) (lf 3293535)) (node (lf 1859747) (lf 8486466157489772093634) (lf 139104127590605) (lf 15301640220)) (node (lf 8560081976655523119240) (lf 53331750412361) (lf 2056371) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 17046683755) (lf 13355901063) (lf 13355901063)) (lf 101167217918116) (lf 12839492372788972978204) (lf 3178761)) (node (lf 1252047976952643590) (lf 17114325179) (lf 9076870068535266164902) (lf 9663905808)) (node (lf 125905424130181) (lf 745539) (lf 110621361578709332567638062) (lf 1597603)) (node (lf 1417261) (lf 132505178595473) (lf 1153058410315186360) (lf 14362894422))) (node (node (lf 92919001391241) (lf 101717107859607) (lf 17114603743) (lf 3195173)) (node (lf 12416393353) (lf 1614019) (lf 136905372803273) (lf 136349106503696)) (node (lf 88859811120685952352403462) (lf 5436448781) (lf 62129856946257) (lf 16912769148)) (node (lf 7449468967) (lf 1810581) (lf 68727664902236) (lf 17046683715))))) (node (node (node (node (node (lf 548869) (lf 126457259802696) (lf 548869) (lf 548869)) (lf 12819226791) (lf 47834326425623) (lf 140754468946156)) (node (lf 95117487743109) (lf 9076626847213796245654) (lf 17114587343) (lf 3326247)) (node (lf 14698373275) (lf 55530505183301) (lf 9150634525732254580904) (lf 1335448)) (node (lf 127005875314855) (lf 15906513101) (lf 62129789829168) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 3288670225) (lf 14430052505) (lf 9445881521099734106334)) (node (lf 7674566190327676371080) (lf 483379) (lf 15504023779) (lf 3244363)) (node (lf 6509830173) (lf 47833655336967) (lf 68727060930637) (lf 17046896766)) (node (lf 101716168335525) (lf 7449731087) (lf 1007667) (lf 109963242962996))) (node (node (node (lf 2617319431) (lf 15772467302) (lf 2617319431) (lf 2617319431)) (lf 3691405331) (lf 14832853203) (lf 1157563659344281824)) (node (lf 99516071190675) (lf 11658900732827557789724) (lf 60480052543558) (lf 3342701)) (node (lf 55528894308389) (lf 44535120453641) (lf 9298240007368015970476) (lf 16643981340)) (node (lf 385059) (lf 62127843418185) (lf 17114800375) (lf 125356540198966))) (node (node (node (lf 40134925950981) (lf 138555109113976) (lf 40134925950981) (lf 40134925950981)) (lf 1499191) (lf 1826911) (lf 3293453)) (node (lf 14429659287) (lf 1144019321196298414) (lf 128108608659625) (lf 100065222246416)) (node (lf 8412490009117514285188) (lf 1925325) (lf 140203907735759) (lf 15033172003)) (node (lf 11879686309) (lf 1728595) (lf 8523833403) (lf 15435874371)))) (node (node (node (node (lf 9518817198302440767492) (lf 136352864600136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 47834259308566) (lf 2089087)) (node (lf 1171471) (lf 101717107974297) (lf 53332689952801) (lf 3309867)) (node (lf 6241394717) (lf 125907840344261) (lf 893035) (lf 1245251)) (node (lf 127005875298439) (lf 13758931085) (lf 132507192107241) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 2040009) (lf 9445881518900173848766)) (node (lf 1204243) (lf 16845856923) (lf 59380406698020) (lf 3178833)) (node (lf 303139) (lf 98531217785703672605851654) (lf 110016824881924623630434348) (lf 12080021532)) (node (lf 128104984289445) (lf 14966972615) (lf 67076786634802) (lf 126455917625396))) (node (node (node (lf 4765048839) (lf 139653412798566) (lf 4765048839) (lf 4765048839)) (lf 12550856883) (lf 16846119067) (lf 3219847)) (node (lf 10268876933) (lf 4228309039) (lf 128108608413863) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 43985364615176) (lf 62129856897071) (lf 11275624488)) (node (lf 1532077) (lf 53331750363153) (lf 17114783959) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 34088551858214) (lf 69825498701911) (lf 3326229)) (node (lf 118209782145171) (lf 401441) (lf 136904835915945) (lf 117657408552976)) (node (lf 30239321546759) (lf 1794243) (lf 140203773452463) (lf 15435874339)) (node (lf 15906218149) (lf 1794259) (lf 16980598971) (lf 1925315)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 3288719401) (lf 122609976533143) (lf 69827176546366)) (node (lf 11745222791) (lf 136901614297241) (lf 53332622835744) (lf 3350935)) (node (lf 855771900466610318) (lf 15369609413) (lf 1941739) (lf 15033630816)) (node (lf 8486322024707295297670) (lf 1695823) (lf 141303419314353) (lf 15771959336))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 132503030833297) (lf 16711950489) (lf 141304359002337)) (node (lf 10403094675) (lf 1024059) (lf 130307497435301) (lf 3293533)) (node (lf 1351843) (lf 118211393151111) (lf 132507057823917) (lf 13422362652)) (node (lf 128105521225897) (lf 16040714383) (lf 2023603) (lf 136351522422836))) (node (node (node (lf 11208351879) (lf 16644923512) (lf 11208351879) (lf 11208351879)) (lf 101716973740197) (lf 68725987057741) (lf 3318163)) (node (lf 47832446984211) (lf 69823216672815) (lf 9076870068535266394278) (lf 3219847)) (node (lf 125905692598437) (lf 647245) (lf 69826438291503) (lf 12215148598)) (node (lf 1532067) (lf 101553901283135817486237712) (lf 16577650871) (lf 13422362691))) (node (node (lf 110512261111943) (lf 279253416822489110) (lf 12913288357932669026382) (lf 3293463)) (node (lf 118209782145159) (lf 581699) (lf 132506789388457) (lf 9664552976)) (node (lf 56628540137479) (lf 5436448837) (lf 9372026984762365821102) (lf 16107462768)) (node (lf 4228259887) (lf 1728661) (lf 9372081034554964132026) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (lf 3288703017) (lf 2040023) (lf 141304358887615)) (node (lf 1187857) (lf 136901614182553) (lf 17248821409) (lf 3227975)) (node (lf 999903581619536014) (lf 1630279) (lf 1941613) (lf 1925272)) (node (lf 22542538801160) (lf 6375989319) (lf 9445818464107209818288) (lf 139649252048936))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 1080961229026328720) (lf 6376104027) (lf 141304224751857)) (node (lf 1220629) (lf 368669) (lf 1062975421309026468) (lf 3318163)) (node (lf 1351717) (lf 7896134315035445444742) (lf 139104127590573) (lf 15435874332)) (node (lf 8560118005452542083208) (lf 62127843434569) (lf 1859795) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 17047576702) (lf 13356032135) (lf 13356032135)) (lf 101167217918100) (lf 16980353243) (lf 3211529)) (node (lf 10268893331) (lf 12819292335) (lf 9076870067985174806694) (lf 9663963152)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 13422362659)) (node (lf 401453) (lf 132505178579089) (lf 2056315) (lf 15033172035))) (node (node (lf 110511187435657) (lf 105015642841255) (lf 17114587355) (lf 3227941)) (node (lf 6789122479188201341064) (lf 1630403) (lf 136905372803241) (lf 138548129792016)) (node (lf 100617059377319) (lf 6241755205) (lf 62129856946225) (lf 17046683683)) (node (lf 7449600047) (lf 14832672917) (lf 141304224768237) (lf 17047249022))))) (node (node (node (node (node (lf 155655) (lf 13422649416) (lf 155655) (lf 155655)) (lf 11745419407) (lf 52232641372183) (lf 140754468946140)) (node (lf 112709673787525) (lf 9076653869361651826838) (lf 9371954918371161194702) (lf 3195179)) (node (lf 119859250946194) (lf 55530236715013) (lf 9150666052579047833768) (lf 11275534376)) (node (lf 127004935774343) (lf 14027432077) (lf 508967238280806448) (lf 13087604776))) (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 7583703081) (lf 1843401) (lf 9445881521099734106302)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 8634112179769926238370) (lf 3260747)) (node (lf 6509830161) (lf 56629748359175) (lf 68727060930605) (lf 286748)) (node (lf 101716705222823) (lf 4058707078566841466894) (lf 811091) (lf 117659824472116))) (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 12282405043) (lf 16846135515) (lf 3162371)) (node (lf 10268876947) (lf 1564735) (lf 60480052543526) (lf 3211631)) (node (lf 55528088969221) (lf 43985364631620) (lf 1957999) (lf 16912449564)) (node (lf 483375) (lf 62128917192781) (lf 16712130791) (lf 126456051843126))) (node (node (node (lf 40134926016521) (lf 139654620758136) (lf 40134926016521) (lf 40134926016521)) (lf 34638307680279) (lf 53332690034775) (lf 3326221)) (node (lf 100615582834823) (lf 516145) (lf 136905372803303) (lf 9664225296)) (node (lf 1368103) (lf 1695939) (lf 140203907735727) (lf 15033720928)) (node (lf 11879686285) (lf 6107619411) (lf 114248139091603012690067514) (lf 15436636262)))) (node (node (node (node (lf 1106053) (lf 138551887888456) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 51682885550102) (lf 69827243663455)) (node (lf 9731956871) (lf 136901614297269) (lf 53332622934096) (lf 3326251)) (node (lf 6241361941) (lf 15369576645) (lf 909419) (lf 1597592)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 132507192074417) (lf 125355600674856))) (node (node (node (lf 2508919334607006007301) (lf 136354475212896) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 132503030849681) (lf 1646745) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 1126004372998078618) (lf 55531914428452) (lf 3178845)) (node (lf 319523) (lf 127007486189767) (lf 110016824868412175078228012) (lf 12214255644)) (node (lf 101716168319113) (lf 16040714439) (lf 2056439) (lf 12080472116))) (node (node (node (lf 10134560903) (lf 16107044971) (lf 10134560903) (lf 10134560903)) (lf 12282388627) (lf 1810525) (lf 3227907)) (node (lf 12147957909) (lf 8523341879) (lf 127008828350631) (lf 3342703)) (node (lf 88255274414894044026257412) (lf 13490512069) (lf 69826572574799) (lf 12080021539)) (node (lf 1925293) (lf 62127843385361) (lf 17114783927) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 34088551858198) (lf 69825498701903) (lf 3211543)) (node (lf 12282159239) (lf 4161142816) (lf 128108608430249) (lf 123154966773776)) (node (lf 56628540153895) (lf 1925339) (lf 131407143362735) (lf 15436374118)) (node (lf 15906218125) (lf 1728659) (lf 17114816731) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 9076798001593970114710) (lf 69827176415294)) (node (lf 13892706439) (lf 101716973658265) (lf 53332488618016) (lf 3178821)) (node (lf 999887088542466190) (lf 13758931077) (lf 1958123) (lf 15302066276)) (node (lf 1384489) (lf 5436465223) (lf 9445818464107210014928) (lf 131952670539816))) (node (node (node (lf 11074117765) (lf 15301697636) (lf 11074117765) (lf 11074117765)) (lf 132503030800529) (lf 16711753881) (lf 141304358969585)) (node (lf 14161191059) (lf 434221) (lf 1062977070778040516) (lf 3211615)) (node (lf 1368227) (lf 127007486173319) (lf 139104396091597) (lf 14362001436)) (node (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 2056419) (lf 138550545711156))) (node (node (node (lf 13355835527) (lf 16912449643) (lf 13355835527) (lf 13355835527)) (lf 99517816152213) (lf 53332555702301) (lf 3326211)) (node (lf 47832446984199) (lf 12819325111) (lf 8781695141208057757862) (lf 3277179)) (node (lf 99517145063557) (lf 630851) (lf 110621361578709332567834670) (lf 548899)) (node (lf 1925307) (lf 132505178595529) (lf 2039929) (lf 13423370312))) (node (node (lf 84122371432581) (lf 105015777091751) (lf 12913288357382577635406) (lf 3293467)) (node (lf 12416393367) (lf 680003) (lf 136904835899561) (lf 15771762704)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 9372022478413690945710) (lf 16644333688)) (node (lf 7449485359) (lf 14161584277) (lf 2072701) (lf 16912449603)))) (node (node (node (node (lf 873787397950718084) (lf 136353804124246) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672361) (lf 1761433) (lf 141304358756543)) (node (lf 2951695242168969035784) (lf 833265998702641304) (lf 9445746397716005126304) (lf 3293511)) (node (lf 999903581216882830) (lf 47834058006599) (lf 68727060930661) (lf 16107372656)) (node (lf 26391030841352) (lf 7449731143) (lf 9445818464106941382832) (lf 100067638165556))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 6241869907) (lf 141304224686305)) (node (lf 29139004465171) (lf 1024045) (lf 1892455) (lf 3178861)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 130307497500845) (lf 876572)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 1859763) (lf 109963377180726))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828761849185206420) (lf 16980386013) (lf 3227913)) (node (lf 100615582834835) (lf 140200551833775) (lf 132506789404901) (lf 10939924496)) (node (lf 125906229502117) (lf 1695949) (lf 140203907735783) (lf 13423108168)) (node (lf 7315267629) (lf 132505178546321) (lf 8523849851) (lf 15033983072))) (node (node (lf 110512261177481) (lf 7010591510958326464662) (lf 140202699579599) (lf 3211559)) (node (lf 1269787) (lf 1728707) (lf 132506789159081) (lf 139647641436176)) (node (lf 96218610196615) (lf 7315497029) (lf 62129856716849) (lf 17046986878)) (node (lf 11879702695) (lf 120960373522580) (lf 141304224768221) (lf 117661166649416))))) (node (node (node (node (node (lf 286727) (lf 15772221512) (lf 286727) (lf 286727)) (lf 16040452263) (lf 51682885648454) (lf 139105000063196)) (node (lf 112711552868493) (lf 9076653868811560468630) (lf 1843297) (lf 3244331)) (node (lf 2214830107) (lf 11953832472922519257092) (lf 9150666052578913616040) (lf 12080840756)) (node (lf 127005875364007) (lf 14832738501) (lf 62129789599792) (lf 109962437656616))) (node (node (node (lf 2483200005) (lf 15033262176) (lf 2483200005) (lf 2483200005)) (lf 7583703057) (lf 2040033) (lf 9445881521099733975230)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 1876069) (lf 3293515)) (node (lf 10805780625) (lf 56630687948871) (lf 62129722466349) (lf 1335324)) (node (lf 128104984289447) (lf 14027448519) (lf 811059) (lf 123157382692916))) (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 14832853147) (lf 3187075)) (node (lf 12147925139) (lf 4228341815) (lf 56631426072614) (lf 3244399)) (node (lf 55528894341157) (lf 40136872591368) (lf 69826572574823) (lf 17046683676)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 16712130743) (lf 12214689846))) (node (node (node (lf 9740061023700435124228) (lf 139654889193596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 30239992635415) (lf 69825498701915) (lf 3178773)) (node (lf 118209782161559) (lf 516129) (lf 132506789404873) (lf 13087408144)) (node (lf 30239724216359) (lf 1794255) (lf 132507191861423) (lf 15301640227)) (node (lf 15906250925) (lf 5839151123) (lf 17114833147) (lf 876611)))) (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 14967038151) (lf 69826438225983)) (node (lf 11745239183) (lf 101717107875993) (lf 53332622934048) (lf 3178813)) (node (lf 6241361933) (lf 13490495621) (lf 876643) (lf 13423018056)) (node (lf 8486322024707362447522) (lf 14832738445) (lf 141303419347177) (lf 126455112319016))) (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 2039961) (lf 141304359002361)) (node (lf 3422740499) (lf 483381) (lf 59380406452260) (lf 3195229)) (node (lf 417827) (lf 127007083520135) (lf 139104396091621) (lf 548892)) (node (lf 128105521160357) (lf 13893165199) (lf 2023651) (lf 15772057652))) (node (node (node (lf 11208302727) (lf 16108052592) (lf 11208302727) (lf 11208302727)) (lf 1482805) (lf 68725987057755) (lf 3252619)) (node (lf 12147925125) (lf 8523341871) (lf 131407143297191) (lf 3252619)) (node (lf 99517413531813) (lf 13490512009) (lf 69826572574767) (lf 12080930868)) (node (lf 1532079) (lf 62128917192721) (lf 16577781975) (lf 138550679928886))) (node (node (lf 110510650499207) (lf 30239925518358) (lf 69825364451415) (lf 3227927)) (node (lf 14429642887) (lf 1597507) (lf 136905372803301) (lf 125353990062096)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 140203773255855) (lf 1925283)) (node (lf 1433647) (lf 14698602707) (lf 17114816699) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 14362173526) (lf 1597575) (lf 1597575)) (lf 3288719377) (lf 1843415) (lf 69826371108926)) (node (lf 13892968591) (lf 136901614280873) (lf 17248821471) (lf 3227973)) (node (lf 999903581619568790) (lf 15369543813) (lf 1925347) (lf 15436284006)) (node (lf 26940786663461) (lf 6376005711) (lf 9445818464107210014896) (lf 136350717116456))) (node (node (node (lf 13221601413) (lf 15772450916) (lf 13221601413) (lf 13221601413)) (lf 797232803100295312) (lf 1117015867253129368) (lf 141304358969569)) (node (lf 14161207443) (lf 434205) (lf 1062977070778040484) (lf 3244383)) (node (lf 1466531) (lf 127008023044231) (lf 139104396091565) (lf 15033171996)) (node (lf 8560118009301034123428) (lf 1712209) (lf 2056403) (lf 139650057355316))) (node (node (node (lf 11208417415) (lf 16913358972) (lf 11208417415) (lf 11208417415)) (lf 101716973625493) (lf 68725987057693) (lf 3350935)) (node (lf 1252030384766599174) (lf 140200551866551) (lf 9076843046387410583718) (lf 10201726992)) (node (lf 125906229469349) (lf 745551) (lf 110620845065368920025317422) (lf 1335363)) (node (lf 1053944579064430754) (lf 114912858284177) (lf 17249018041) (lf 14362001475))) (node (node (lf 92919001325701) (lf 105015777091735) (lf 140202833862863) (lf 3326235)) (node (lf 12416458905) (lf 811075) (lf 128108474212521) (lf 131951059927056)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 1974385) (lf 16912449571)) (node (lf 4228243495) (lf 1810629) (lf 8389501021) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 3288702993) (lf 16711950551) (lf 140204578824415)) (node (lf 114910844559503) (lf 1116994424628641944) (lf 1859683) (lf 3162443)) (node (lf 1318945) (lf 56630151028807) (lf 62129722662989) (lf 16644243576)) (node (lf 26391030824968) (lf 5302181903) (lf 1007715) (lf 12080144436))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 8255152219) (lf 1157564759124345056)) (node (lf 1243008891726479364) (lf 1024029) (lf 61029808365639) (lf 3260781)) (node (lf 55528357437477) (lf 1646665) (lf 139104127393965) (lf 1925148)) (node (lf 8560118009301034107016) (lf 53331750412305) (lf 1728691) (lf 117659958689846))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 99517749035156) (lf 16980353229) (lf 3293449)) (node (lf 10268893319) (lf 17114325175) (lf 136904835916005) (lf 92368640737296)) (node (lf 125906229436549) (lf 1679555) (lf 132507192058063) (lf 14362001443)) (node (lf 368677) (lf 132506252353681) (lf 8389615707) (lf 15301640259))) (node (node (lf 110512261243017) (lf 9076653869361651925158) (lf 14967038159) (lf 3227943)) (node (lf 1270064576834265106) (lf 1859779) (lf 136904835670185) (lf 1245212)) (node (lf 127005338443943) (lf 7315628109) (lf 62129722499121) (lf 98967321215016)) (node (lf 12819243183) (lf 1761367) (lf 141304224653533) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101a2f2c5110bc9 0x35400548698642 0xadc3a1486b81a6 0x9f42d9828490db) (w 0xa16122828084fb 0x1852437c5dd0c29 0xc8420648718b42 0x16cc2de84d290e7)) (q (w 0x21de2a3861290eb 0x97c0ab814f0a81 0x21e62df83f50712 0x102243dc5a304d9) (w 0x8fc136487d8b52 0x22062f3860090ff 0x6b612f81ad04b5 0x220e06d80df0039))) (q (q (w 0x2216126824b0209 0x130a443c5ad0c01 0x10b440548898942 0x10ac387488b885e) (w 0x1e8a445c88b0e3e 0x1b4c350488d885a 0x1afe36486be911f 0x18cc448c5e70c09)) (q (w 0x225617081d69127 0x10a444bc42d0ffd 0x226e16f827c9133 0x22762e682df0501) (w 0x184244fc7090e46 0x228e20388a18b42 0x75a452c5e70c05 0x4cc0a78157106e)))) (q (q (q (w 0x22a621687bc914f 0x35a455c2cd0c29 0x33439548ad8cda 0x22c62d9825a915f) (w 0x942459c66d01b1 0x146c30348b5847e 0x3343d148b7889a 0x124623184909173)) (q (w 0x1eca45dc0cd0f39 0x14bc30448bd819a 0x194e3298672917f 0x1ec2339c0cd0f6d) (w 0x1aec35348c1819a 0x230e0e3835b0d16 0x96a462c1810505 0x72463c0c70492))) (q (q (w 0xe8c45148c9818e 0x1134302439f873e 0x195c34643a38222 0x1734140468d838e) (w 0x233643884069197 0x12b2467c18104f9 0xb1417648d18b4e 0x19be367866e91a7)) (q (w 0x1e7246ac24504b5 0x1e0246bc77f051e 0x235e46b82950516 0x1ca446cc28f0e59) (w 0x1dd43f9801c91b7 0x237623584928fe7 0x237e0c185d109b1 0x75a470c17b04f9))))) (q (q (q (q (w 0x18bc2ec48e385ae 0x4d40dd48e58b86 0x146c30448e78266 0x23ae2f0861491d3) (w 0x16c62d885bf0505 0x71a476c5cd0505 0x1174449468b8d16 0x23c62a3861691df)) (q (w 0x220a479c8710811 0x220e07187610fb2 0x7247ac5d30505 0x1fec3e880e501ba) (w 0x232606788c891ef 0x23e6383828d0e11 0x23e414982990f39 0x23e616682ec8533))) (q (q (w 0x12e247dc2cd04d5 0x17c42e048fd861a 0x2406162826a91ff 0x124a481c46b080d) (w 0x241e23589058792 0x223c36249098246 0xc041a2490b86b6 0x243e2d188aa921b)) (q (w 0x244e235891191f6 0x124a48ac2b70dfd 0x245414c4917824a 0x9aa48cc1651226) (w 0xa5c383891b847e 0x9d41018709031a 0x2464391862b058a 0x24660b281350b8a)))) (q (q (q (w 0x124a48ec5e70c45 0x246248fc11b023e 0x19436b45d78bae 0x2486367864c9233) (w 0x150a491c00b0d0e 0x249625a84b903d6 0x1c22493c5f30b81 0x24a60b281831226)) (q (w 0x582495c1430331 0x12d425c853b0072 0x2324383892b0e2a 0x1622496c70505f6) (w 0x24c625a892f8a36 0x4ec0a182610e0d 0x24b449881990e2a 0x132c02d8165026a))) (q (q (w 0x15dc305863f099a 0x24343828225090e 0x175c2ec83c91252 0x1c3c17d833b0756) (w 0xc6c02d84cf0856 0x106c38884cb0b8a 0x24b618d83449253 0x123c07e811f0231)) (q (w 0xd6c22783e50882 0x155c362864b0d42 0x21bc30882c5059e 0x1774235870b0e32) (w 0x248649086a28233 0x24b408cc3c10231 0xb3c2ab492d8e22 0x24c62ee886f0c22)))))) (q (q (q (q (q (w 0x221614088850239 0x221413d82d5124d 0x1c0438d886b0e12 0x1c82442c0d10e16) (w 0x941a441198232 0x192c3628930924f 0x1c641f188850c92 0x101c20687210c16)) (q (w 0xc6c4968119124e 0x466390871108d6 0x1c3a325c4530919 0xebc1c983670232) (w 0x16c17d833b0756 0x12f4494871d0c76 0xcec1d585d70bb2 0x10ac20d871105f6))) (q (q (w 0x171402d84cf099a 0x16e431641198996 0x21ac384889f05be 0x344391870b0e02) (w 0x170430c828090d7 0x240448f4885849a 0x7c00e88850e12 0x1a8c327864d10d6)) (q (w 0x344200864b06b6 0xf8c391870b0e32 0x9ca325c3e50b52 0x1c240b2862d058a) (w 0x247e22b8494913f 0x46c08f89278dfe 0xf8c442889f0c32 0x41408e48858b52)))) (q (q (q (w 0x18662f78619023b 0xb1413d82730e11 0x221430c862d0b82 0x9ce2d483e302ca) (w 0x249213dc16504dd 0x14742c44619862e 0x1864074801c910b 0x1c1411288850e2a)) (q (w 0x9cc13d87090306 0x4d417d85a90c96 0x133c265805b02ca 0x1c8c388871b099a) (w 0x9ce38e83c90e42 0x132c18d890d1249 0x1c741e4871b099a 0x21ac490835a899b))) (q (q (w 0x1c64203840b08ca 0xd1418183050e16 0x91412e46198792 0x21ae11285888c97) (w 0x9cc26686190e29 0x1c8c31786350e3a 0xeac2eb85d90232 0xd741b38393075e)) (q (w 0x1c3c20d87110676 0x171418d82fb0856 0x46626784cb00b6 0x12d2139c11f014d) (w 0x50c25643af8a72 0x45415282e2899b 0x195c32a45d78236 0x2e612480b88c33))))) (q (q (q (q (w 0x170232ac2bf0dfd 0x92c0eb46578496 0x2436166891a913f 0x24862ce81e70b29) (w 0x632492c40f0c55 0x75a494c1fd034a 0x8940ce492d8bde 0x24ce1e483489263)) (q (w 0x2a49ac3cf0925 0x2022326c64f0c9a 0x23fa327c8010a3a 0x1a3436643ef87de) (w 0x24de10882ec91ff 0x4d40c3889f0501 0x24ee12282589273 0x24e412582a70b81))) (q (q (w 0x24e60c3813503ae 0x71a49ec17f03ad 0xf241a249239246 0x1a1e34381c6927f) (w 0x12a24a0c5a704d5 0x1a8c1ad49438b3e 0x2516112892a8d47 0x97a4a3c03904b5)) (q (w 0xa3449d4949847a 0x253614682849297 0x18524a7c53b096d 0x254e47d89518b46) (w 0x191632386450015 0x24b2323c0d10819 0x11ec316492d8a32 0x118c24749558bda)))) (q (q (q (w 0x25662f3862492af 0x9c2494c1351251 0xb2447f495b858a 0x184430a81fb0aae) (w 0x25762d4826e91ff 0xc5c25c495f8816 0x258e16f862c92c3 0x191a4b2c46b0919)) (q (w 0x113424a49678636 0x25ae235848e92d3 0x18b24b6c3cb0925 0xf2c48b495792ae) (w 0x1e24235879a922f 0xfb412685c092df 0x25ce16c862c92e3 0x29a08cc42f0231))) (q (q (w 0x1d4044497580f2 0x25de09380a7014a 0x170221ac4350675 0x102a154c2ab0552) (w 0x223c35a42ab81a2 0x25ca447c47506b6 0x81404c49738bde 0x10d61d5843492f3)) (q (w 0x18aa4bac23512e9 0x10d617d8925086a 0x632219c4331061 0x80c2ec82930536) (w 0x16c09a8433086a 0x46421387128867 0x24962138830886b 0x133c08c84330869))))))) (q (q (q (q (q (q (w 0x1762219c5c50996 0x146c2c14435851a 0x249608c892492f7 0x18dc4bec42f0e25) (w 0x10ce08c8433124a 0x18de12885a70955 0x249620585a50985 0x18424bfc08f014d)) (q (w 0x128c26b49818a8e 0x75a4c1c5c509be 0x251c4a549858ad6 0x12842624947848a) (w 0x91c0b18258930f 0x16c14149898396 0x4ec130498b80b2 0x263e1d68572931b))) (q (q (w 0x26462a885531185 0x23224c9c5a5098d 0x128c26948c985f6 0x265e0b684c8932b) (w 0x213a4ccc0cd04b9 0x180a27cc80709f2 0x1774308499b8a36 0x5940688282933b)) (q (w 0x2686066825a933f 0x18224d1c9930815 0xc0425649a588ba 0xc40198260934f) (w 0x26ae29786029353 0x9624d6c05109ad 0x172426b49af8b7a 0x26ce2de825c9363)))) (q (q (q (w 0x134a30cc6190015 0x1941a549b58b92 0x26e60c58282936f 0x238a4ddc3210991) (w 0x57c12e48e385ba 0x1894103827e937b 0xb762e685e705ba 0x26fe0b282c504f9)) (q (w 0x1bda4e0c5470b05 0x16224e1c2250446 0x128426349c5879a 0x8e24e4c321138f) (w 0x2441da49cb83c6 0x273e02b827e939b 0x2746298830b0969 0x184a4e9c4a309a1))) (q (q (w 0xafc39649d58bba 0x914070889c93af 0x75c16c862693b3 0x16b431549db925a) (w 0x7a40b146298c52 0x14c4bc41e9806a 0x7a609981e88c57 0x17ca0c7c135031d)) (q (w 0x14542ba45f38a32 0xcf617d833c8aeb 0xce22b8c5150ae1 0xbfc252433985f6) (w 0xcee17d833a894b 0x63218cc2f90631 0x4d40c9418d826a 0x64609a81908327))))) (q (q (q (q (w 0x15022b9c5150ae5 0x144c2a145418a26 0x58e09981628a87 0x25320b0c13302c1) (w 0x171c21a494d8b8e 0x25e614589d8886b 0x14b24c7c515131d 0x142c295452d8a16)) (q (w 0x5d609681748a57 0x5da0bcc12d02f1 0xbc41844177825a 0xcae179832a8613) (w 0xc1a2acc50d0ab1 0x14342ad430785e2 0x155628685548ab7 0x52a2abc50d0aad))) (q (q (w 0x4ac0a6414b8256 0x23de3be88f6829b 0x26224a3c28d128d 0x144c43c498983a6) (w 0xe7e238839e90f3 0x24e24c8c50d1321 0x194400549398ba2 0x2e324800a8ca3)) (q (w 0x71a324c685038d 0x1a7c1ad41c78d12 0x1a26350835a8d0b 0xd6a34fc6a506b5) (w 0x1aa41ad46a18d4e 0x179636a85e486b7 0x19e2342c6d10d09 0x1b4c35746798da6)))) (q (q (q (w 0x2e369800a8d4b 0x1a22324c6d30c91 0x1b3c32e46898da6 0x19ee367867a8cbb) (w 0x1a5a33fc6cf0cfd 0x1b3c34d46978d9e 0x71e36481c68d37 0x197a34fc6c90d3d)) (q (w 0x1aec331465f8d76 0x19a635d86688cc7 0x1a7233ac6bb0ce9 0x1aec359469d8d76) (w 0x1aa635d86b88d4f 0x1a82328c6bb0ca1 0x1a4c33b46a18d76 0x1a0e34986828cef))) (q (q (w 0x19aa330c6930cc1 0x1a4c332466b8d26 0x1a4e3f5801c8ccb 0x721b2c3650039) (w 0xbe400e42fd85fa 0xbbe177801c85f3 0x7217dc2fb0039 0xd7c00e42ff85fe)) (q (w 0xdae1b5801c86bf 0x72357c7850039 0x1f5400e46b38fc2 0x1aee3fb801c8d73) (w 0x72364c7fb0039 0x1f6400e46cf8fde 0x1b4e3dd801c8da3 0x7236ac7e50039)))))) (q (q (q (q (q (w 0x1f7400e470d8e1a 0x1e863d0801c8f0b 0x72373c6e70039 0x6c1b7401d8e62) (w 0x1cc63ac836e8037 0xdba008c01106dd 0x1dbc3984017802e 0x1a4e3b7869286df)) (q (w 0xbba252c1390949 0x4e417f42ef8eae 0x1abe3a586ae85ff 0x1ae2359c7690d65) (w 0x1de435d46b98eba 0x1b263be86c88d77 0x1b42367c7730d9d 0x1d4c36946d18ec2))) (q (q (w 0x1b563b686d48da7 0x1e12386c7030e19 0x1d3c3d047318eca 0x1b7636e86e68eb3) (w 0x18da00ec7270039 0x50c25746378286 0xadc15c87448dcf 0x5c00d87f28f0b)) (q (w 0x135a3d0c8530022 0x1f560c187bb8ba2 0x96a3ecc15704c1 0x238c46547dd8b72) (w 0x89c28e89c48fc3 0x7741be88c28fcb 0x1fae25584ad0a16 0x10341f383230c99)))) (q (q (q (w 0x55412e47ef8812 0xbf23fdc2450fef 0x134a2d8c5b10302 0xc041fe48538306) (w 0x136c2a286129197 0x2824ecc5b50bb6 0x962104c1ff0412 0x262412389dd8072)) (q (w 0x12ac2cf85f89313 0x27861e4834a93bf 0xe344f1c1eb0a81 0x16cc301860504b2) (w 0x5bc49149e58b5a 0x179c31349e782d2 0x27ae2a2858293d3 0x7ac0b149ed8a36))) (q (q (w 0x16e412c825b0072 0x96a4f7c6090c0a 0x13124c4c2471312 0x27c6250854702da) (w 0xd6a475c46711d5 0x11024f9c3bd078a 0x16e430344418bc2 0x27de28f858093eb)) (q (w 0x16224fcc16d130d 0x160a45bc495116e 0x6624fdc50b0a1a 0x14b24fec12d0256) (w 0x9b2360c6a10d82 0x119c24749ff8486 0x280e0bc81989403 0x28162e5848113d1))))) (q (q (q (q (w 0x12a4503c51b1149 0xbc417b87df0ff2 0x16a62d4826c9413 0x1812505c05f033d) (w 0x2440524a0d8bd6 0xb0c0e38690941f 0x28062288a008d23 0x131a508c38b0111)) (q (w 0xe343024a1382da 0x12842a384c2942b 0x28662d1826a942f 0x216c00880170d91) (w 0x142c28685809437 0x4c42558766943b 0x14742544a1f8256 0x7cc0fa86129443))) (q (q (w 0x97c122829e9447 0x1af42954a2584c2 0x7741bb8a278d0a 0x142c5134a298a16) (w 0x7c450c8a22944f 0xa42574a1983e6 0x1aae34286aa9447 0x186434c43d387a6)) (q (w 0x28ae1788029060e 0x27a2516c6311239 0x4ec4a44a2f85be 0x28c628784aa9293) (w 0x28ce2f185570c25 0x131a51ac5a7098d 0x7c44c34a378092 0x12842554a3983ea)))) (q (q (q (w 0xe6c1d084c29477 0x28de0238a36947b 0x288a51fc373060d 0xee43514a23828a) (w 0xdec1bf84ae9483 0x29162dc86049487 0x14343084a4784be 0x178c30a45118a22)) (q (w 0x169c2544a498592 0x29361bf84a89497 0x18b2527c4a1146d 0xfa41fe4a518902) (w 0x124c1cc861094a7 0x142c5184a5588da 0x6c00b86b29463 0x157432146b38022))) (q (q (w 0xa1a52bc6270c5a 0xb1430a4a598316 0x297609d84ae94b7 0x166a52fc6c70aad) (w 0x2ec5124a618466 0x178e2f1861294c7 0x2292532c5631239 0x15145304a678a6e)) (q (w 0x2441ec80a494c3 0x29ae318889094d3 0x155a536c165050d 0x5142564a6f8d9a) (w 0x84c10d868a94e3 0x15840c384d294e7 0x299e3188a6694eb 0x6c00880170da1)))))))) (q (q (q (q (q (q (q (w 0xb2c1764a779032 0x29ee52488c294f3 0x1e82487c90f04d9 0xddc2fc4a7d88be) (w 0x2a062a2861094ff 0x21ba541c5eb0c05 0x251c0b14a85859a 0x180a0b1c28d1276)) (q (w 0x123a4a3c1d70a6e 0x115c2474a87889a 0x2a2e00883189513 0x2a3623684670d41) (w 0x23ea547c21314f1 0xee42494a918b46 0x2a5621d84749527 0x286e42d801b1435))) (q (q (w 0x124a54bc62f1149 0xeb43164a9988c6 0x2a761d383e09537 0x96254fc3c70929) (w 0x1b3a550c1370266 0x2a8e427801b002e 0x243a2efc5df0bf1 0x81c0c6490f859a)) (q (w 0x1292552c4d709a2 0x277412d44a58a2e 0x2a9e0b6819893bb 0x17ca50aca15152d) (w 0x117c4404aa9888a 0xb8431248818a6a 0x7ac4a54aab8aca 0x18bc2f381630c06)))) (q (q (q (w 0x28c04789ca82c7 0xafc39a4aad8152 0xfee1fd825e955f 0x12a251cca3905d9) (w 0x5da294c3030a52 0xe2418c4ab18cfe 0x2ad61cd83449567 0x9aa51eca3d0925)) (q (w 0x130a55bc2cb02e2 0x28f455cc399072a 0xbc417b84a8947b 0x2af636285589577) (w 0xbcc17883450fa5 0x29c01780a4957f 0x2b0e1f485c09583 0x182c268843309a5))) (q (q (w 0x104c19d44338b86 0x5da209c0590756 0x12cc1fe4ac581aa 0x29c0178088958f) (w 0x34413e4ac9814a 0x2b362b886249597 0x2562567c51d0b05 0x146c4e24ad18b9a)) (q (w 0x14bc3004ad3844e 0x26e62e889b895ab 0x12a24d6c04f1359 0x133c0c84ad78a36) (w 0x130a56cc05b040e 0x181a18fc549063e 0xfac1fe4adb8a76 0x264e4c9886895bb))))) (q (q (q (q (w 0x12da56fc54512e5 0x1762570c53302ba 0x13942ec4ae38b8a 0x4642694ae58b8a) (w 0x128c25b411989a2 0x2ba627785d895cf 0x2bae26f84a30969 0x63404781fd0141)) (q (w 0x3a407686ae95db 0x171c4e7894c95df 0x18ec574494d848a 0x137c2518118939f) (w 0x137c2ec41198b8a 0xe7c1d24af18b8a 0x273a1cfc54d063a 0x2882443c52f110e))) (q (q (w 0x4bc13549cf8942 0x128c2e04a21825a 0x2ce05982ee95e7 0x2ca57ac5650c51) (w 0xbcc49f40b38196 0x10b4385493f85e2 0x1f7a57bc93f0fa6 0xbc428d852f0952)) (q (w 0x48c3974af985ee 0x1fb457c860695f7 0x111c2258afd95ee 0x2aec3ef4aff8fea) (w 0x2c0e214870a9603 0x127631e83df0939 0x2bfc582cb030fb5 0x2c1e15f872e95ff)))) (q (q (q (w 0x2bdc3f64aff95fe 0xaaa57bc6290c62 0x71a155c2f505e6 0x9942d585e50576) (w 0x1d5417a82f30816 0xb2c1ac82f70fce 0x13420e3c2c7059a 0x71c3974265865a)) (q (w 0x18c43f641c7960e 0x17962f38afc86b3 0x204060c0c10221 0x29cc11186630cd2) (w 0x2400187e70eaa 0x924082400386aa 0x1e0c14a825b048e 0xadc158879f0006))) (q (q (w 0x76c2f2844d0e5e 0xe05980fd05da 0x188a004c2950fb1 0x240a059c5c90aba) (w 0x1fe207ec2f505e6 0x2bec0e380fd0006 0x1fd2001c7b915fe 0xe0018111960e)) (q (w 0x2aec3c180090fbd 0x181c3f6851b044a 0x1f5a0e3c5e714d6 0x10a43ed8003083a) (w 0xd560d084d28007 0xbbe00d801105dd 0x179617b82f31425 0x188e2b184830c51)))))) (q (q (q (q (q (w 0x3ea001c0030e15 0x1fe2331c12700f2 0x17943c1466981fa 0x88c17645e58fc6) (w 0x1f9e07784148eab 0x2bee17a82f3080d 0x2a1257ec30d0969 0xa9444a4aff88d6)) (q (w 0x28c08d80a703ca 0x17c3728127011a 0x2afc1a383b70796 0xbc43f4875705e6) (w 0x105244ac4630fa6 0x112c08243338666 0x22542034abf8bd6 0xbd417980fd0ff2))) (q (q (w 0x10743eb842d01be 0x6bc12f40038006 0xc38541af84b6 0x225609082ec8007) (w 0x1792001c0031609 0xbba2f2c4dd09e6 0x14bc54142ef802e 0xbbe3f482ee9507)) (q (w 0x9b2582c4a30971 0x161a583c23f059a 0x161a1e6c227079a 0x5b44894b09844a) (w 0x1cbe15b872e9227 0x1ee2585c5670b2d 0x107438545e58bca 0x1fe431888a48f73)))) (q (q (q (w 0x1f7c25489030a36 0xbc417a82f30bca 0x179658187db05ee 0xedc31885630b29) (w 0x2be448183450ff2 0x1f6c17882f505e6 0x17963f685e51606 0x179457cc42d0fa5)) (q (w 0x24fc57c45e58e16 0x1f6c3dc87d70bca 0x116c177870b1606 0x1e7a2f2c11108be) (w 0xf3c2c24af98572 0x29ac0e3851b0fda 0x33457b85450c0e 0x179c3858b030fb6))) (q (q (w 0x49c37285e50222 0xe3858003022e 0x181c28d853b1601 0xc17082d903ae) (w 0x1d5c179840708c6 0x1e7c2f282f50fd2 0xaac08885e70e5e 0xe58187db0cd2)) (q (w 0xe00187b90fad 0x181a088c1830375 0xb7c14341c7925e 0x161631e88be8557) (w 0x18022f2c5d3050d 0x19a62f3852f0c62 0xa0a372c63b0bb1 0xa2c57c472f8306))))) (q (q (q (q (w 0x22bc46a47578006 0xc15c82bf0f3e 0x24fc1ac47578eae 0x1fe42e682df13d2) (w 0xbcc203890308c6 0x1f5c3e9800305ea 0x10a420e842d0fb6 0x9721acc7570fea)) (q (w 0x25623abc1570186 0x29923dcc5cd0a8a 0xd64385447788ee 0x1c2e2e6896286b3) (w 0x192a155c5cd0555 0x9623ebc28902ae 0x6f2497c157048e 0x9fa49fc17f0456))) (q (q (w 0x17242684a658ba2 0x13542e7833a95ef 0x174432b4af989a6 0xb4416988c28caf) (w 0xb4e01d816085a3 0x130c26381f902e9 0x2c0e25187d49603 0x1c321ebc3d71399)) (q (w 0x1c6c00880170036 0x79c0f680a4939b 0xfb406380b8961b 0xb5456d81d6961f) (w 0xa940824b1185b6 0x2b464718ad0854b 0x2a8e42780111545 0x6d2589c0e104f9)))) (q (q (q (w 0x452017c035005e 0x14f425d42a5854a 0x2c0e2718b02962b 0xece10683b30ae1) (w 0x23ca2b8c3950655 0x27f2479c2cd08d6 0x2c663b88b17844a 0x4c40968321098d)) (q (w 0xa2c12289a09637 0x1fde06787f6963b 0x1c02462c0f31189 0xa2446a4b1f963a) (w 0x2c8e21687009643 0xa0a592c1231511 0x10a438040f181e2 0xa2406487fa964f))) (q (q (w 0x269e4d383fc8ff7 0x1fde14482450fed 0x1b1a4cac1871329 0x22842044b298d36) (w 0x4bc096826e9657 0x2cbe1628a20965b 0x1d42598c15d129d 0x1d445108b1f059a)) (q (w 0x17244ac4b33963e 0x19840344b358aba 0x27f42ac82230d9a 0x131426383270336) (w 0x1c000812d1636 0x60e181310256 0xf7424981250db5 0x14bc50f4007876e))))))) (q (q (q (q (q (q (w 0x13f400385950a36 0x2c6c2a284050eb6 0x4c409684c5098e 0x28143af80010e92) (w 0x1dec2bb8b270ec6 0x2c7c3a8826f058a 0x1d44510812f025a 0x2cbc59a4001963e)) (q (w 0x1d443bd80010ed6 0x658c8b33163e 0x4c40958a070955 0x22003cb330ef6) (w 0x1d9c0008749019a 0x22da000c701000e 0x1e11383cf024a 0x2cb406880cd0cc5))) (q (q (w 0x1c36d8b170e92 0x18c43b88b1f0ea2 0x2c9c3b180010bce 0xa54380412b8e02) (w 0x1dc458b87490256 0x1dea000c0010c62 0x18a2000c0011666 0x1762095c54508c6)) (q (w 0x11ac30841318c6a 0xf2c48f41c38bba 0x49433186db0e4a 0x34414a86630db6) (w 0x1d44000877704de 0x6097812d163e 0x43a482e513f9 0x1d445108701019a)))) (q (q (q (w 0x2c8c3ad4001963e 0xa5433140018002 0x42148762825b 0x242c2ac40018e02) (w 0x134c1d6833a825f 0x1c0618683fc8db7 0x1c923a4c6db0fa9 0x16dc1fe4725856e)) (q (w 0x4392874c8ea3 0x1c96114897e8003 0x240a3a6c37508b1 0x1d6e52a83950b42) (w 0x25323afc5d11329 0x18c459a4763851a 0x1dae2e28af28ecf 0x23123b8c63b110d))) (q (q (w 0x13a449f47778ba6 0x1d5e14a87568ef7 0x28522bfc57f1451 0x142c36048878bce) (w 0x23162d689d88d83 0x295a1cfc471073d 0x16bc26c490b8b92 0x9243ab44d589aa)) (q (w 0x1d5e317888689b3 0x13321cfc3bb073d 0x16dc56344cd8942 0x221e3028609148e) (w 0x248a48cc9190e1d 0x7cc15080ad146e 0x246c137819904a2 0x247e000816d047e))))) (q (q (q (q (w 0x5b448f81db0331 0x247c0108250923f 0x66c1318003047e 0x14340a184a102da) (w 0x1a5c183491f93f2 0x52412843078d46 0x24fe319891c9247 0x17662e382910bb1)) (q (w 0x27224a6c3890c11 0x1734517499582da 0xa84151826a93b3 0x7cc4a084c48547) (w 0xc8426141f383ea 0x232a4fec4a11283 0x2816203834507c6 0x1702359c8370d65))) (q (q (w 0x182250ac5e70b9a 0x10c0ba4a1f8a6e 0x28a606682609443 0x1ad634486b508e5) (w 0x12a2517c3210815 0x295e2d283030a3e 0xd36464834d07f9 0x2bce069824304dd)) (q (w 0x17258bc1f90ab5 0x15ac31643398672 0x2c6e06f80fa9633 0x172426d85151309) (w 0x2c7e317891c930b 0x7c60f881f90b0d 0x16042c381dd0d81 0xdf429088c29647)))) (q (q (q (w 0x2c9e00084ad0956 0x2cb62f0846f0c21 0x230a43dc87b0c25 0x2cbe000846f08e2) (w 0x123a2ddc5bb07f9 0x23fa599c49306ea 0x44c848ff8002 0x279e00089e69323)) (q (w 0x19123f5c0010fd5 0x400546458002 0x186600086188017 0x1942326c0010c99) (w 0x434546518002 0x1a36000868c8d17 0x1922343c0010d0d 0x43f746498002))) (q (q (w 0x29ee0008a7a8fdf 0x29ca461c0011185 0x43484a738002 0x28ae0008a2a8d23) (w 0x2072000c00105a1 0x1c42168c71f083a 0x2cde20d8b35885e 0x10bc38e4b3985a2)) (q (w 0x2cf634f86b09677 0x19343634b3f8e9a 0x240c1ce83230aae 0x87c4614b4190d2) (w 0x1c842e386e4843f 0x21d41414b438e12 0x60c27184d2968b 0xf2c37d4b478946)))))) (q (q (q (q (q (w 0x78c2cc4b49901a 0x191432c4b4b83d6 0x1a1c33f81748cb3 0x2c7e2e18b1e969b) (w 0x1cc25a7c3c90b0d 0x20a400d8011002e 0x2d4e30c835a96a3 0x2d561dc831d0689)) (q (w 0x25325abc45b1399 0x50c1284387870e 0x6f401981b6929b 0x24f609a893c836f) (w 0x2d66238831d080d 0x24ea456c00b1159 0x11943514b5b8512 0x7d42ab4b5d88d2))) (q (q (w 0x1f840bd889e96bf 0xa2c4de417b84fa 0x1744397489f8192 0x2d860c184da8e5f) (w 0x2d8e28985190c05 0xcea5a3c5d1168d 0x17444294b6580a2 0x2d9e26e84d290a7)) (q (w 0xd521f9c3f30b81 0xd5628b85150356 0x1454269805b09a1 0x262c26d4b698a2e) (w 0x2dae28b85150316 0x1a6e351869b0655 0x9aa3f3c3370fcd 0x215a5b6c23f02da)))) (q (q (q (w 0x144c57e4b6f96c6 0x5b40ce4afd8a2e 0xddc35583d096e3 0x161c596846b08e2) (w 0x14242a389c11656 0xc841a243d18fd2 0x2dce04480a28d57 0x136c4b3c967050d)) (q (w 0x24ec3d74b758ba2 0x12dc16984b496ef 0x2dee0d084b696f3 0x10225bec3170975) (w 0x3243494b7f81a6 0x15408e4b818186 0x4725c1c01300b2 0x2e16009805700a6))) (q (q (w 0x8e2082c0c30209 0x7440e684e709da 0x2e2615f873e970f 0xbb4231811f0bad) (w 0xb34542805700a6 0x13542e887c9031a 0x215c108851709a2 0x165431c885b0c7a)) (q (w 0x8e428a851307be 0x15e0e881cd046e 0x2e2e02c80550bad 0xcec218c4310e35) (w 0x7442e885cf1716 0x109419d4b8d86d2 0x1c6a5c7c36907fe 0x2da45c788190842))))) (q (q (q (q (w 0x15c24b849b171a 0x14541ef85950c72 0x73411b82390a26 0x107438d405783a2) (w 0x2e36216871a892f 0x125c5c7c3690676 0x118c4b14b6996d2 0x2e3a4b1c5150a32)) (q (w 0x173c17184851706 0x7545b485c90ba2 0x15c0e8836d06d2 0x6342428b8496d3) (w 0x2bdc2e885cf05c6 0x75428a84d109aa 0x15c28b836d06d2 0xdb45c1405783a2))) (q (q (w 0x2e0e0e881d505c6 0x266202bcb6900ad 0x2dba4ccc2450516 0x2e2442b4b698572) (w 0x2d8e2c98b631713 0x7440e6823900ae 0x2e3e091873e80af 0x172431682c5126d)) (q (w 0x20a45c785150a32 0x162428e8b6e9723 0x20dc42786410792 0x84427584e309d2) (w 0x1f225b7c82900ae 0x2dbc269818311f2 0x20642e78419100e 0x2e3c5c8885b08d6)))) (q (q (q (w 0x15c10885170a2a 0x2e3c48248f99052 0x15c274884f11f2 0x23e64148b87100e) (w 0x74441b88a7096d 0x229e28b851303aa 0x214e28b851510a5 0xb345b7cb8f05d9)) (q (w 0x23e442d88530f92 0x23e602b88290422 0x18b45c8c2c516dd 0x146441488f90b92) (w 0x2e2247cc2110a2a 0x23e428a85c9127e 0x2e5611e82589727 0x6845c9885b11f6))) (q (q (w 0x68602b8165034a 0x47c5c5843115f1 0x172442d82cd05da 0x14540d084d309aa) (w 0x84428b836903a2 0x1cfa0d0c26311f2 0x172431641a5856e 0x146416282cd10b6)) (q (w 0x6943d744318a2a 0xbea0d0c1a115f3 0x324061893f1706 0x1cfc15f871b10ae) (w 0x136c0d287af04c2 0x145c3b7851506aa 0x6cc0d3826311f2 0x2be2061c0570342))))))))) (q (q (q (q (q (q (q (q (w 0x6ac1aac5b304b2 0x15c0d081b30186 0x68620b88f88187 0x2dac47cc24515f1) (w 0x2e1c0d981a10676 0x17440c1885309b6 0xda428a80c30f92 0x2da2061c0570a2e)) (q (w 0x1ebc30a885b0c3a 0x1cbc13e8245058a 0x686061846300ae 0x11e409383e116e5) (w 0x1f24455885b0e36 0x8ec20385a10342 0x7440e684e90366 0x118c02b836906c6))) (q (q (w 0x3406184130636 0x206402a805100b6 0xb344664051866e 0x134c3e485c910b6) (w 0xcdc40c805110a6 0x15c28b851500b6 0x14618d80c308c6 0x2c9c33e81df0c91)) (q (w 0x153c2cf85e102ee 0x185c45580470a9a 0xb344a9890f1492 0x65425e87e90a12) (w 0x138c41b80c308c6 0x68602b84e9109e 0xcea1b1c91110b5 0x30c1b48051081e)))) (q (q (q (w 0x14542e88b6080a3 0x68442d43e18a2e 0x14540e684d5130a 0x1f2428b81d50ede) (w 0xd8a0d0c05707c2 0x6840b281a715ee 0x145c28a83e10f92 0x15e061846300ae)) (q (w 0x14602b8b8d00a1 0x230a02bc2b51699 0xddc0f08ab9156e 0x178c2d1859f0bc2) (w 0x151c43b89c10b0e 0x210c10887e90a12 0x1cfa061c2cd00a2 0x213c11a86f50242))) (q (q (w 0x84416682ed0186 0x130c20283d08187 0x21dc30b859f1282 0x1bd411a884f0a8e) (w 0x68602888430422 0xf421b1c28f1625 0x151c10889250642 0x26821e8c0511086)) (q (w 0x6a412f43e1852a 0xf8438d41a984b6 0x103e57c85b307c3 0x104e1668a5110b5) (w 0x36c2d1c1550d25 0x1dbe20282708c3b 0xfcc5904853938e 0xfce28b8519048a))))) (q (q (q (q (w 0x4ec0dd82950e35 0x124c41449118f5e 0x216c316846308f2 0x146416282cd05ce) (w 0x9540dd44798a2a 0x34438d829501f6 0x844176826d023e 0xfcc3e483e1047a)) (q (w 0x95620781a50f5e 0x118c18d83e5080d 0x2ae431683510d42 0x11e4345885b076e) (w 0x95416282c7059a 0x12ac180837d03c2 0x145428c8911095a 0x2adc25087e90a12))) (q (q (w 0xfcc3e483e1047a 0x1ebc0288843114e 0x24fe40c840f034a 0x6c44d480730d25) (w 0x1ebc1f08249127e 0x1c438d4073834a 0x24fe0d889a90d26 0x15e43248ab91579)) (q (w 0xb1c166847903c2 0x24fc48882550956 0x2adc03988071282 0x1f241f0823d0492) (w 0x103c284881907e6 0x6943d788a70942 0x104a039c0511086 0x95628a8519058a)))) (q (q (q (w 0xf860ef81e10955 0x48c38d84211051 0x84412a82ed0e7e 0x1ddc2d181ba87e7) (w 0xa0c0758289048a 0xfcc3e48289048a 0x1cc0d287af081e 0x104e12280f087e7)) (q (w 0x48437a80790e35 0x1f2412a82ed0e7e 0x1cc1f981b10826 0x84420781a50f5e) (w 0xb342e5885a80e7 0x10bc38d41b184aa 0xfce0fd88c284ab 0x2062207c87110d1))) (q (q (w 0x10a438d44138836 0x28d447d44219052 0xf9c4f3447982da 0x1fa42848903138e) (w 0x3b447987c88b47 0x1bc046805d01a2 0x261c2a9868680df 0x1a4c05589e70c9a)) (q (w 0x168c18d806f0652 0x1284256813f028a 0x142457e830f106e 0x7440e682370fd2) (w 0x210c3c9846b1492 0xc04210807300a2 0xd4403d871a80df 0x73411c823707ba)))))) (q (q (q (q (q (w 0x2064037807303a2 0x21c4162811c80df 0x1644818013011a 0x11ac037831b067a) (w 0xda40ea8819090a 0x7440e6823706da 0x121c02880730c16 0x108c38d406f8842)) (q (w 0x2be2037c06f023b 0x174c47c82830516 0x22ca187c71b01c6 0x18403182430016) (w 0xb345b8827111f6 0xffc18787c902da 0x1e4c03788070fd2 0x84403980511086))) (q (q (w 0x1ebc0a0819e861f 0x1c6c456828b00c6 0xb1413e87c90fd2 0x21c40688a370f92) (w 0x103423c85a507ce 0x2064235832110d2 0x10840378807061e 0x1e4c02888430422)) (q (w 0x23e4143406f80e6 0x173438d82df01c2 0x16520a0c06f10b6 0x144c28a83df0c72) (w 0x20644e48836861f 0x145c28985cb096e 0x2c19088b2867b 0x9ac2d38243098e)))) (q (q (q (w 0x210c3f482c504e2 0x264a1efc7c900a2 0x120440c45a38642 0xf7c31684630b46) (w 0x4ec0308063067a 0x1f240b68199033a 0x84428a85190282 0x216c02888430f26)) (q (w 0x2dba0a0c07300de 0x1a219ec2110362 0x3544d146398cb2 0x2bcc31c86598652) (w 0x26c3f4833d1032 0xcf601180511086 0x18b42318b250e7d 0xcf43e485cd05be))) (q (q (w 0x84428c8199033a 0xf742ca863110ae 0x50440385150a26 0x216c18788290f26) (w 0x1cc11b823900de 0x1eba187c1d1039a 0x38413e828b0572 0x5b43e482df0e36)) (q (w 0x16543188857061e 0x14540a0880707ba 0x1e4c02888430a26 0x8dc11c806f10b6) (w 0x1be0e881cd00e6 0x2dc4030806307bd 0x84416f87c902da 0x168a039c0511086))))) (q (q (q (q (w 0x20643e4814182da 0x18a42e585cd08c6 0x1cc28a85190c4a 0x662039c0511086) (w 0x1f240b68b71067a 0x8dc10885cd061f 0x14442181d1039a 0xb7c187433d832a)) (q (w 0x8dc039833d0c4a 0x145428c81cd032a 0x144421821103a2 0xc3e1088b9080e7) (w 0x146418783550c49 0x1e4c0d981ab0a2a 0x9fa039c06f00e6 0x24dc16285cd11f2))) (q (q (w 0x74411c81b3171e 0x1bc0398593039a 0x18b42e18436861f 0x1f240d8890508c6) (w 0x121c28a8519061e 0x201c5c78937058a 0x1bc0398593109e 0xadc51487ae8363)) (q (w 0x74411c81b30356 0x1bc0398593039a 0x255a0d8c1b10e7e 0x181c12c844d0b66) (w 0x13fc32182b70f5e 0x24dc162873f0362 0x8e40d581b3171e 0x73424380730b26)))) (q (q (q (w 0x144c0e885150a32 0x1c6a039c42100de 0x21c448141b18526 0x1f2413e82c508d6) (w 0x1cc42d83211226 0x11ac32380511086 0x210c039885b0642 0x13e4213882900a2)) (q (w 0x7440e682390aee 0x1f240d8879300de 0x210c21388291226 0x1e4c039885b00a2) (w 0x2d3c41441b18826 0x13fc4038211083e 0x6c427d884f0a8e 0x210c039885b00de))) (q (q (w 0x2504403430f80a2 0x13d441b84a109fe 0x6c427d884f0a8e 0x210c039885b00de) (w 0xc3c40c41b180a2 0x30c42d41b18362 0x4ec5ca40c380e6 0x23ec5b681990f5e)) (q (w 0x1cc42d82cd0422 0x210c061879302da 0x2d8c11c40c380a2 0x7440e680c30366) (w 0x91456140c380de 0x26ac42b82b90f5e 0x145c28c811d0a06 0x30c3e485d300a2))))))) (q (q (q (q (q (q (w 0x7440e682390b26 0x3c208ec1b100de 0x1bc08e81b311f2 0x30e06187c90ba6) (w 0x1c6a078c9a10e35 0x2da208ec0f10516 0x1bc08e87af0b26 0xf441628aca823b)) (q (w 0x8e404d81b30342 0x73408e884f0476 0x1cc42d806f03a2 0x206208ec0c31032) (w 0x26c11c80c30342 0x216c0e681d10476 0x3c43d741a180e6 0x3c603781b3034a))) (q (q (w 0xb3423c876f12a5 0x3c43c981b182da 0x144421811d0f92 0x30c40c807310b6) (w 0x9145b487ae81e3 0x8e42c981b10f92 0x1bc0e881cd0f26 0x1cc42d80511086)) (q (w 0x47607880c31032 0x14a43e48b2f1509 0x1ebc42b82450566 0x154c5b483e10c06) (w 0x201c41b84a113fa 0x14642c984fd09e6 0x210c3f485130a12 0x3c4061881900a2)))) (q (q (q (w 0x1cc42d806f023a 0xf4456587c881e3 0x68404d82c5059a 0x734078884f0476) (w 0x2064039885b03a2 0x1bc08e81b30186 0x18b448087c880df 0x59428a851912c6)) (q (w 0x2dea039c46300de 0x17340c7809b834e 0x131c41b85a700e6 0x144c0e885a31392) (w 0xc8403781650a2e 0x26a039c0511086 0x26e03785170a26 0x201c24b80731031))) (q (q (w 0x4ec13a8b7680e7 0x664029811b034a 0x8dc0c8818f0252 0x34423188290f26) (w 0x28bc20389030136 0x272426388370b4a 0x8440e881cd0642 0x1cc42d806f02ca)) (q (w 0x1460288843100e 0x144029c4971031 0x1a343664051971a 0x1ce0a18a3a80df) (w 0x285a04dc225154d 0xf244b240c38642 0x51418284ac81e3 0x148428f88c2823b))))) (q (q (q (q (w 0xe601c8160831f 0x10220b0c44f0919 0x154430841a181a2 0x86c0cf41a788da) (w 0xca44e341b3827e 0xdec24a416f82de 0x12520e6c3c10696 0x8ee1e08303149a)) (q (w 0x5ae343816b0c99 0x1a1a13ac2c50c51 0x16419d430f8a9e 0x161c0ee8580867b) (w 0xd56181834483bb 0xf1424a84550e7d 0xf7e324867c87a3 0x5da209c3971569))) (q (q (w 0xb2434543df87be 0x4b40c8441f859e 0x17445c2862b1702 0x744142827d0236) (w 0xa2c1b6836903aa 0x19320c8c71b01c2 0x6640ce80d50046 0x7e4138828595e6)) (q (w 0x1a24362855716be 0x125e3f485090d46 0x4b407d80710131 0x1c6c14a836903a2) (w 0xdb42eb8117020a 0x7440ea82e30e36 0x416066871a8133 0x1464542860310ad)))) (q (q (q (w 0x49c0c841178a26 0x24d417686f5058a 0x1f245c784210e36 0x121c1128641022e) (w 0x15dc12a842110b6 0xdb41b48487090a 0x108442d846b07fe 0x124c09286f4822f)) (q (w 0x75621083b707ba 0x17445b58b8104b5 0xb1443888691086 0xda424384850322) (w 0x216c23583ff06da 0x91438d828b0842 0x124c1e586f48323 0x201c0c8811f024e))) (q (q (w 0x216c235871b171a 0x2e3c59941918842 0x23ac481839d092e 0x6c416688710c2e) (w 0x216c23581910f92 0x45e3c981170842 0x1bd20eac1d50b31 0xe7459982ed043e)) (q (w 0x7e4481811f024e 0x21c430b88eb0132 0x243c16680d112a6 0x142452481910f92) (w 0x121c242871b0fd2 0x11ac1ff836d06d2 0x2be408b842110b6 0x45e5c784208133)))))) (q (q (q (q (q (w 0x151c4c0859f0989 0x145427e81d48323 0x2be20eac0510a26 0x87e04c871b12f2) (w 0x230c42181df154d 0x123c23184650862 0x181c45b844d077a 0xb1c165811707a2)) (q (w 0x1fa428985090a32 0x894210821f0f92 0x956210822516de 0x1cfc171c1230929) (w 0x166c30083b7089a 0x95442783698c62 0x14428985150a32 0x66212ac4210132))) (q (q (w 0x9545c4436d9292 0x119446143d18f26 0x4b430e826087bb 0xedc053808d1702) (w 0x45c303844d092a 0x1bd414a812700f2 0x146412a80070f26 0x1ebc38d80510a26)) (q (w 0x9564278b890842 0x144c28a851906d1 0x64a1b4c42100a2 0x5540df81b509d2) (w 0x4b406d80df0d26 0xa5402881d100f2 0xf2c40340518e36 0x64e210849303aa)))) (q (q (q (w 0x29e20e8c453153d 0xacc15e868d042e 0x11a423281d106b6 0x45c02886f50326) (w 0xf441b48857020a 0x10843f4850904aa 0x1ebc10f87c90132 0x26606a864c80a3)) (q (w 0x2fe3228667017d 0x142082c1730cb1 0x7ec2624051834a 0x144029411783ee) (w 0x14e092875480a3 0x161a0b9ca6d0331 0x18620c9c3a1072e 0x12c0cd41a581aa))) (q (q (w 0x85e2ed861083ab 0x1604426421f8c0e 0xda62f3874684ab 0x1ef21cbc1df033d) (w 0x25e43e043d192f2 0x10c614588ec8843 0x1f2a242c22513f5 0x26fc478449792f2)) (q (w 0x62c26b41918322 0x291c28d8a5c89f3 0x9c0cf44ff8c12 0xa2c3e740278042) (w 0x91421845098e42 0x18dc0f0852a8863 0x176046805c8a27 0x13742ae84a315ed))))) (q (q (q (q (w 0x87410a86868a2b 0x1ed433487b08a2f 0x20aa28cc7b70f52 0x26aa295c6330c62) (w 0x1140ea45d78bce 0x11c020819a83ab 0x102a0eac1d50816 0x15745b3460181a6)) (q (w 0xd1a30ec5c90946 0x22da315c32300c2 0x10843894647844a 0x19662da84b48843) (w 0x27fa333c4dd0969 0x940cd469381a6 0x66e57986190056 0x75a333c4a30ccd))) (q (q (w 0x14449c41d780a2 0x1c6e02888e28deb 0x1f8239fc05113b5 0x144008475580a2) (w 0x5e02880168023 0x251a00dc0510035 0x144545476f80a2 0x1e4e0288b108eef)) (q (w 0x24f23d7c05115a1 0x1440bd47c980a2 0x16240fa855a80a3 0x77c501417b8b02) (w 0xd6405688ac83bf 0x156c10a858883eb 0x36c35d42158b02 0x1e9c21088308fc3)))) (q (q (q (w 0x1fa6076827c8843 0x1f04122828b04b5 0x2066165868a900f 0x1b4a414c98d13bd) (w 0x1aea41bc0110036 0x5c36a48438036 0x214a36ac0110036 0x27e40b6854504ea)) (q (w 0x20a628e882884eb 0x384028c2df00a1 0x22742dc8626909f 0x214e2e680e105be) (w 0x1abe008801b0d5d 0x2bd242bcaab0e7d 0x22c442b485b85c2 0x75a42bc5e714ce))) (q (q (w 0xa9408d48a785c2 0x2c02152c0df012a 0x138c58248b3946e 0x4400b884291c7) (w 0xabc15a868a9087 0x23b615f8728855f 0x102a47cc63110ad 0x215c41549018646)) (q (w 0x4dc099825c90af 0xecc08d485790ae 0x244631885d68767 0x24de2e482e11631) (w 0x240249cc5450c51 0x49c36c490181aa 0x24fe0ab88e2927b 0x75a467c0e5119d)))))))) (q (q (q (q (q (q (q (w 0x2d6a4a3c22b0462 0xb540eb494982ae 0x2c0c425495785b6 0x6c00b801c92c7) (w 0x120c56649658022 0x226c42985b90306 0x214e2e682df113a 0x22763d387d71045)) (q (w 0x1b724c6c13b0955 0x1e403b86ef09b2 0x120c5a846dd80e2 0x215c440899388f6) (w 0x1aba42bc52b1056 0x5c41b46af802e 0x268e122872e906f 0x26fe165821905d9))) (q (q (w 0x276e39785bd0fa9 0x7dc0bb49df89da 0x1fa24f3caf30d26 0x251c0de47e98302) (w 0x27fe0388b1a93f7 0x280e0be80710369 0x28a607480ed0e61 0x184a51ac0e90e19)) (q (w 0x1041a34a478a9e 0xd8a526c3230816 0x53c4ab4a5192ae 0x167c43b4a5d96b6) (w 0x227644e87c094db 0x1cbc1a7824b13f5 0xd3e27e818313be 0x1db227ec54f0b05)))) (q (q (q (w 0x276a2a7c1370e5e 0x14bc32c49db89d2 0x75a32ccad509e6 0xdd41a249df83d6) (w 0x3b407487f286eb 0x13ac36d84d693f7 0x29e64c784d28db7 0xd3c542cb650379)) (q (w 0x263c1d681d70462 0x13ac43a87d50416 0xa0c12585bd04fa 0x7c328434f8b8e) (w 0x2a7e2758ae29517 0x134a553c153129d 0x11ec3d04aab8ac2 0x2ae631e8ad4956b))) (q (q (w 0x2b0e29784f3096d 0x27d24a7c94f03ad 0x253a565c2590a36 0x6fc0fe892f135e) (w 0x36c36941bb8376 0x1dc03886ba8da7 0x1d5c2a08a96925f 0x184c2a284d2929f)) (q (w 0x55c47381ba935f 0x91c0a781d68377 0x160a473c25b04c2 0x18b2566c5890732) (w 0x1c417f456f8ade 0x13cc0dd8ac300ee 0x2ad203bc15709b2 0x251c5424ab58906))))) (q (q (q (q (w 0x276c1258875075a 0x1b3a4edc1830e5e 0x86427e46cf80e2 0x27ae4f584d289fb) (w 0x13523f0c0df0fc1 0x60c36d4a858a8a 0x1b4e06f86d28db7 0x21d2568c97303ad)) (q (w 0x60c397827d0c36 0x262e4c582fa95c7 0x214a57ac4eb15c5 0x214e14780510392) (w 0x1b6a16dc2db050d 0x37414146db8b8e 0x2be633f8b5c95ef 0xca6194832716a5))) (q (q (w 0x6d2542c31b1509 0x1e45288153045e 0x94415a814a845f 0x94633c865a8297) (w 0x206233cc33b09b5 0xb844ac4819858e 0x24d24acc5c90ad6 0x3844294935824a)) (q (w 0x11ec241883690a7 0x4cc561877295fb 0x182428d86e68ee7 0x75c2b689cc9587) (w 0x102406881909603 0x26de1e589b68323 0x179c31283b113d1 0x23a64748636960b)))) (q (q (q (w 0x1672588c55f09a9 0x57c25c4b138abe 0x15ac26943118622 0x29e653c84d69633) (w 0x1ae258dc5410c0d 0x1ae600d8011002e 0x2c62588c32d1621 0x2c662e481d70f92)) (q (w 0x2c4a185c30b075d 0x157c50d43af87aa 0xb640eb4b138aba 0x25fe116897e964f) (w 0x9925a2c5d11689 0x15943d742658abe 0x162e2c587ae96a7 0x12da5afc12500d1))) (q (q (w 0x2a125b0cb7903c6 0x14dc2c54a8582ca 0x229e16c88a68b17 0x2b9a1a3c919068d) (w 0x85c3024ae789ba 0x2d8e23189d8842f 0x230a1dfc3bf0925 0x1ae25b3c39303de)) (q (w 0x1aba5b4c47b0906 0x11ec36a4b6b88f6 0xb6e0c382da96df 0xaba5b9c3c30689) (w 0x15ac3af4b778432 0x2dee2b4870a96f3 0xb7c07083b30e15 0xb6e2e882da8767)))))) (q (q (q (q (q (w 0x25c049820d0cf1 0xde01b8a10841b 0x233a44fc245113d 0xa244d148cf851e) (w 0x1b4e07086d29347 0x11da508c4e71621 0x4e43b944778c66 0x1dce2e88a748c67)) (q (w 0x18e2132c4e704c9 0xd64456463986b2 0x213e147884e915b 0x1da53ac29115e9) (w 0x2a844734077852a 0x162e2c7858a91cf 0xa922c7c2f30d35 0xa3c11742a58026))) (q (q (w 0x63e285818e845f 0x832194c2f30651 0x5c40f94205840a 0x83600289e683e7) (w 0x23fa34dc4e913b5 0xd9c15248ff8a22 0x276e16c876e854b 0x279e2f3876905c2)) (q (w 0xcf2550c1650b45 0x2d1c581869b075a 0x14602c8050867b 0xebc49083d7046d) (w 0x2ca42ab4237865a 0x25644ed87669243 0xab23b3c6310bce 0x26244ef41038206)))) (q (q (q (w 0xa2c16e8259114a 0x1be037855a855b 0x28441d781fd0319 0x91415642dd89ce) (w 0xebe09186fe855b 0x260e19781891305 0x15ba4efc3c90e81 0x10ca2b7c48305c2)) (q (w 0x10ce25184df0ad2 0x1a320ffc1ff0c51 0x185a508c2210432 0x11ac4818953150a) (w 0x1bdc4e18894950b 0x2a161668a84912b 0xa062d785bd0501 0x151414382c50c2d))) (q (q (w 0x34426b84d50b7a 0x174448184090636 0xa3c34d4af588d6 0x102402488ac9623) (w 0x2ca62358a851206 0xa06070828f0501 0x1fee13187fb11ed 0x26d247bca0d03ad)) (q (w 0x4d409c877d0aba 0x28362da8604936b 0x1d1a5c0c1b311fd 0x107c1764b83856e) (w 0x15c421e8406970b 0x5e221ec69d0d42 0xadc39941798086 0x116c22f86ae8ae3))))) (q (q (q (q (w 0x1abe5b188608d3b 0x1eda5b1c2b70e59 0x124a5c3c2df056e 0xe741f94b898eb6) (w 0x103459583e510e2 0x11ac5248b330812 0x2e2e0c381d687e7 0x2e3628d8579043d)) (q (w 0x2e3e22d845f1399 0x20c25c8cb4f0e1d 0xbb25c9c63d0c62 0x2e5620f8b7796ee) (w 0x23f25cbc0910235 0x12ea47ec4a309c2 0x1c1a5ccc5390626 0x153c1a74b9b922a))) (q (q (w 0x60c25e829114ea 0x1b6c02c87d4869f 0x116c53e454f89d6 0x60c2e887488db7) (w 0x29d61e185808e93 0x259622d845f12c9 0x566251815912c1 0x151426a887512cd)) (q (w 0x16844388611058a 0x259e2e8846b15ea 0xbfe17f82fb0fa9 0x9dc4ab81510221) (w 0x44607680e905fe 0x54615882bb0d15 0x147c18183c30701 0x11bc1f2844084ef)))) (q (q (q (w 0xd6c28f8a748703 0xc144684441965a 0xaba0a4c1491246 0x10f2345cb950382) (w 0x1a2e235868b077a 0x1c3a468c0ed05b5 0x48436b4923884a 0x1b402e4a75893a)) (q (w 0x224e449872280bb 0x1c320e3c2eb038d 0x16f45324a7d81da 0xc6c2a282c509b6) (w 0x10242068b2b10e2 0x13a45424af58ba2 0xb34235864110e2 0x12c2064b958c16))) (q (q (w 0x2432025c0d504de 0x18125cecb07158a 0x118c58f8569171e 0x26ba5c7c62f0bce) (w 0x26be2d685b50bb6 0x134c1d680170675 0xff43e4831309ae 0x16b42db85eb0bd2)) (q (w 0x2dd25cfc4e30946 0x16d42dc85db1502 0x228a52dc5db14b6 0x2c0c5a3831b0a8a) (w 0x4a6094849c9147 0x2bd224ec223033d 0x6c17c4a8181a2 0xc5c189836f002e))))))) (q (q (q (q (q (q (w 0x6c17e83fc95eb 0xdbc00b80110eee 0x2d1e0c189668eef 0x3a417f4ba189d2) (w 0x1fbc1ce8a5e85ff 0xbe23f7c40d1656 0x1a541844a5f862e 0x296e0c38a5a9747)) (q (w 0x2cac20481fb10e1 0x2d1c39b47ef8fde 0xd3c2ec4b478e5a 0xaec5c2434f89d6) (w 0x25ea5d2c225170b 0xb84107497b83f6 0x2c7a5d3c229011e 0x15143854b1f8906))) (q (q (w 0x2eae1f284089753 0x2e76343867f1739 0x2fa53ac11f14e9 0x149c18740bf86b2) (w 0x145c1e185890b0e 0xf9c5bf430f8d46 0x124c5008a408a2f 0xf9c20445879666)) (q (w 0x230a0fac0bf03ea 0x48c2494a4188aa 0xf245c786ff16ff 0x2eb615b8736971f) (w 0x2bd25d7cb9b0852 0x26bc4628507066a 0x10a45cd4bb18bd2 0x2ebe5d787a71767)))) (q (q (q (w 0x28a5dac2b70039 0x2eb43d34bb7811a 0x2eee16d81d69773 0x18242dc85eb0a6e) (w 0x1a345374bbd8c0a 0x2efe0c1836294df 0x14ec2dc85eb1775 0x1cca5ddc6090c0a)) (q (w 0x11340788bc1885a 0x2f0e39380e11776 0x136c27383ab0675 0x5409a8139136a) (w 0x1bc41e58802802b 0xf8c2d289a69007 0x18a451f8490934f 0x27240cd85450d32))) (q (q (w 0x514254810513f2 0x98c001816d1476 0xfec25d44918942 0xb6616c862287f7) (w 0x29ac42d86db03ae 0x1dd44408a67156a 0x2ad61f585c08d33 0x4e609b813906de)) (q (w 0x273258fc563163d 0x224422d8b1f085e 0x5944e44b1f9102 0x266c0394bc584fe) (w 0x1dc41fb84b480e7 0x17a457a47718a5e 0x135a32ccad50cb2 0x2c7c391427b84f6))))) (q (q (q (q (w 0x34559499b885e 0x2b5650f89569567 0x1c8a58fc45d0c09 0x1d9c4124bc78852) (w 0x24725e4c765132a 0x2f2444b491d8906 0x299c2b187af0f82 0x2d443c588230eca)) (q (w 0x1c4c4408a6b08b6 0x2f26241885a912f 0x166c5e5c3d90dd9 0x23da2cdc2110446) (w 0x1c0c3848b5396a6 0x117450f84290e46 0x2f3e22e8a6a979b 0x173423b813916a5))) (q (q (w 0x22042f3845d143e 0x34416d884a88ef 0x65e0cb87ea96a7 0xc84206899f1391) (w 0x267e1f288688fd7 0x2f46066829510ad 0x1cdc5e882b70f4d 0x2d425e8c8310aee)) (q (w 0x75a5e9c45b08be 0x17ac55389471616 0x251e279852f0b6a 0x2c2e38b89fd0e1d) (w 0x2f5622e84291125 0x1b1a5e3cbcf178d 0x251c32c4bcf8cfe 0x62419a84da8cb3)))) (q (q (q (w 0x24640cf49478ada 0xdbc17e49199386 0xc0c1f08a2686df 0x12840a184cd1476) (w 0x133650f88f687c3 0xb7419680950769 0x188c5e48b26812b 0x181429b869d05bb)) (q (w 0x179c039874b114a 0x168c162812a80e7 0xc840b68b6d132e 0x1ce03988010f1a) (w 0xed60a18a071475 0x1e0416f87b913f9 0x1aca1dac3b50f0e 0x1f0c4ec848308f6))) (q (q (w 0x1ce4408073076a 0x25921dac2b70e75 0x2cc2418891056e 0x1cc29bc5e7076a) (w 0x1a24232899e80e7 0x28f411d85590d8a 0x27f40b887290246 0xc3c387911392)) (q (w 0x276a3c6c4a104c6 0x15143dcc62910b6 0x26544fc875d16d2 0x179c30585770f1a) (w 0x120c5b7478d9102 0x1dbc16c86d4940f 0x281c535885b08b6 0xb6644085e70eda)))))) (q (q (q (q (q (w 0x2cc2ae80150ecd 0x1e3400ac2d90b92 0x1b562f3860b07fe 0x188c359845b14d5) (w 0x1ace44086d513ce 0x179c3d78afd0f71 0xb5c08146d594ce 0x1dbc35c87bd0496)) (q (w 0x15142b2856313fa 0x4e2081c5e70daa 0x1d4c2e689d90906 0x1acc44085e70206) (w 0x182c1ff8015112e 0xab421b40158bce 0x543b487c30f52 0xffc03988970d66))) (q (q (w 0x9a443840158baa 0x25bc2d1887310d2 0x1e2c1ff87870f36 0x15441f04073923e) (w 0x40e43489fd07ca 0x240c1ce81f914dd 0x243452488710c2e 0x2e0c2358511059a)) (q (w 0x46a039c073056a 0x286c4ab81130892 0xf64119809f07b6 0x1c8c37e80e1024e) (w 0x1654108819f00ca 0x28ec2a2851b0b2e 0x203c3e8814313fa 0x15a04fc79b0efa)))) (q (q (q (w 0x27f44398553149e 0x292428887871392 0x15c081857080af 0x140c04f846b01fa) (w 0x15dc2ea85f5097a 0x27e15b872880af 0x185c0cc81f91185 0xf0417382eb11d6)) (q (w 0x2594246848f0726 0x2d8c0708bbd089a 0x2e6c15a85110e4e 0x11ac524824f076a) (w 0x1ccc07e82b70286 0x15c5c1809f056e 0x2eb400a857700e6 0x1ce15b873880af))) (q (q (w 0x18c016405780ae 0x2b22081c145060a 0x4e60e48113845a 0x167c0fc811d1681) (w 0x145c438861712a6 0x92e23582cd1156 0x161c43481f91561 0x354438861712a6)) (q (w 0x1ca448782cd0246 0xffc3c8879b12de 0xed60f7815085af 0xf863508a1f11ee) (w 0x2ccc1dc844d08a2 0x11260918493091e 0xf04281c4550929 0x15c610982ec8acb))))) (q (q (q (q (w 0x1a842c3ca8f02a1 0x112423484650aca 0x21643be87470246 0xd642bb82d70496) (w 0xe74599858e8497 0x21c430b81231206 0xb3439980d511d6 0x203c0d8846b121e)) (q (w 0x92e12588050f0e 0x28043508a731709 0x2ccc1dc872b0b1f 0x11ac52487ad0926) (w 0x48c39545978f3e 0x165e3bf87b70b2e 0x123c1dc844d07c1 0x48c50085650926))) (q (q (w 0x1e6c4b7872907c3 0xffc3c1874b0f22 0x1f4458e87228d67 0x10de58e84368d73) (w 0x124c1dc858f0e5a 0xd642ea83ff1666 0x2c7439646d588d6 0x48c3b6c6ff0ecf)) (q (w 0x11ac2888a490daa 0x92c2cb86b30d72 0x163a125c01500ae 0x2ccc2cbc4930eb6) (w 0x11ac52487330246 0x1f4c4028787101e 0x6ca125c0150496 0x1b14005864900c6)))) (q (q (q (w 0x254c5ac81f90aae 0x145c06a88710c2e 0x29244ca890f059a 0x1276032849c8367) (w 0x1ace3e08b1d0e25 0x1e2c41387db0366 0x59c1b688fa8dab 0x67a1b6ca7302a2)) (q (w 0x18c257834b0afe 0xc0c3158651028a 0x714519457f8d42 0x3342bf86cb06da) (w 0x265416686930e26 0x11bc23888270fb6 0x1cdc36a86b306db 0x1e2c3ff87a71062))) (q (q (w 0x542bb85f50496 0xf8439c405780ae 0x1f7c400883f08d6 0x15c41188350ed2) (w 0x11345614015802a 0x2b4599848f1456 0x2ec4d3840903aa 0x50c247844d11d2)) (q (w 0x2b6216870480af 0x92e5c18537123e 0xb7c4ec862316d5 0xf863cd87811102) (w 0x1cb2238c8910e8d 0x1d1c241874713b2 0xadc238853792ca 0x276a125c0150496)))))))))) (q (q (q (q (w 0x15fe2f386231792 0x1e6c2bf869d14d5 0x10b437f46238e96 0x1dbe21687228ed3) (w 0x9d416c478d94d6 0x9d62f384630166 0x1ee6393857f12c9 0x113413a848f0246)) (q (w 0x225e350815084eb 0x9c437e82cb078e 0x151418d840507ae 0xd640b689f9138e) (w 0x1194231839310b2 0x212c5898094878f 0x123c24a8463078e 0x1d1c50d812307aa))) (q (q (w 0x113422d845f04ea 0x25613186230f1a 0x27643a9857f106d 0x14dc091848f08c6) (w 0x2204448844d08b6 0x22245a9840c84eb 0x114444b8399072a 0x2164249848f1666)) (q (w 0xf1e0f781230ff2 0x7bc3fc8859112d 0x212c273877287ab 0xddc254849f0942) (w 0xf5422a849506e6 0x48c1e3846908ca 0x14c08b8150878f 0x12a21eac6a107a6)))) (q (q (q (w 0x12841ea837306ee 0x139c589823687ab 0x11941db83d51096 0x125450d846308d2) (w 0x113422d845f091e 0x1d1c09183c7099a 0x1df43e887b7048a 0xf8413a88590ff2)) (q (w 0xcfc2bb824b012a 0x24841954095802a 0x240c26081f9073a 0x21c430b895104d6) (w 0x11ac47982cd01aa 0x92e0918728846f 0x2542013c02703e9 0x10c013894d05ce))) (q (q (w 0x15c175892b033e 0x11ac04f8143056e 0x15e2bb833f046e 0x2ccc3ad858f0ed1) (w 0x292428880fd0926 0x1caa04fc0ad08d6 0x15c04f81230eda 0xcfc2bb8095046e)) (q (w 0x10b438a4057802a 0x15e02b8015012b 0x5404fc42d0e25 0xb3c2b8401580ae) (w 0xaf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,1491011),(3,1139548152262303761),(4,1031423831812808852),(5,1769950938648330244),(8,119860593524869),(10,633901773564562913443273711703),(11,119860593524871),(13,119860593524883),(14,80273342496796),(19,232759023514692665150198161414),(23,6789194545579405975685),(27,13221855373),(28,810742502202318997),(37,423386197420032007),(40,631409570884295840426261495943),(41,53330475032593),(43,69822142816288),(46,7305671852795540676743),(55,311994441502579288907440308268),(57,15301640245),(59,9335137994713458876569),(74,15302467684),(76,119989097627488584571437060),(77,508963386433019940),(79,15034032224),(89,9445881521099398504670),(92,7748447747163028619411),(95,126112335646474244),(96,5598172847292305924209603529244676),(97,4685981958111746515017),(120,4685981954812607651913),(126,69825498636355),(129,3726571088203458117637),(130,56630687752199),(136,574474000741979680196495859848),(137,596749970605233059795488088206),(139,56631426015279),(140,1121527164602982497),(142,454917443333464069),(148,9335137992517187502225),(149,1153061705090981983),(150,6678482547142590365841),(151,2555860942180513008015369606545454),(152,9408961009155191931064),(156,72845455396146612939137166),(160,3800452665382795665449),(164,454903698095767557),(165,88255274419400942389723140),(166,10773348927599370608644),(168,222108462727197),(172,1044962122512277637),(176,563003286044237904),(177,77078356174455570743861416),(181,17613609726801645310645872814238875652),(183,463926292795170823),(185,609123930057148844314129145892),(186,10846928735012546469894),(187,10847144907794660253702),(188,10847144912193109417993),(189,110621361583211282659147854),(198,819750800968704134),(199,279807395833728110513388732462),(200,455617247499249268558897274962),(201,62128782958640),(203,16783491345778504319194499166585036839),(205,1012661248817965633038679588870),(208,83019436843090),(210,123615875086332472095555588),(211,572024229798355023),(212,815249400968585364),(214,815249400431542409),(215,1049438230926401684),(216,572013783363805225),(217,21103766325434965643261046000951156777),(219,8560118009301034123397),(221,76473118411300978417803400),(225,572025879535558743),(227,9335178522157738754081),(230,436891499951816712),(232,563003284902903825),(234,391858250309730311),(235,102266259734690),(238,62129789599789),(239,727939572700668332719173083142),(244,125355601207437),(248,62127776063527),(249,56628540219439),(255,9445881514501053227183),(258,74357461319992925010387087),(260,7047444454062500708488),(262,10847144930335655264275),(266,906210194089666827543739220009),(267,9445872497399817945182),(271,9335115471763895337054),(279,69217755442468105311428753),(283,4685977451212644614199),(285,3726683708984293662752),(293,92365486620705),(296,2400521),(298,1080924390957080656),(306,9076883578784056991945),(313,7674638247921714266145),(315,4169419074803425943564),(317,609136625549358428167443202070),(318,855785096552431766),(320,1022421581300048025),(322,982950687764386498554651525143),(332,136901613240372),(337,3959873574),(338,999912927468396679),(340,1108009767241474203),(341,1148518522240155798),(342,5192928284427833802651850625007769),(343,222108462784558),(360,16643981398),(361,887308094182588581),(363,628924318420457197677931061288),(364,9445881522748665938022),(365,1040432131183337622),(366,9445881516149313994914),(369,53332488618013),(375,119860593524803),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,574474000446768720773330813060),(387,262470492037476336092465086468),(388,1459221259950268420),(389,9335097462319832735945),(391,65799361937179488204363274760380432425),(392,8560320698774204096645),(396,1026932878649892996),(399,508963389319012425),(404,262474421489161483201370275844),(409,74357129229057803783684231),(412,4665484109443757495728421985124487),(413,963883583378350214),(414,4888632711997101698080451721502882),(419,60451899439488349652942889),(422,66498668616648501276983430),(423,9187518997881305768086),(426,454907547997511750),(428,67),(429,15053020595190753755202),(431,923326993851793540),(433,855784545857093785),(434,932334193106534532),(436,139105066270748),(437,986377388634980484),(438,20463041312957155577897270790603624812702165442589),(439,65894242622850078675615876),(442,418877101442646084),(448,572007736318550042),(451,140754468577477),(459,26391299301384),(463,572019280922140745),(465,633901773895721494031167029260),(471,10201341985),(473,631424986754742959874925396121),(474,222113093730333),(479,436900846203306001),(486,62129789542417),(488,9408740297033415983158),(489,2271892346101135253292025345753104),(494,17614238573116594006839822205619388460),(495,262474118076930293647676858374),(503,9076816018191838306482),(505,314468810091766577251578282006),(509,71335072983983904251068580),(519,4685936917166730846270),(521,52232104517700),(527,1819524075560099884),(528,1008875592206434356),(536,9408663735840623763606),(537,1148554809681158351),(538,1153058409375260853),(539,9150593984537636036789),(542,4516045199375589387113056489969447148821430278),(544,67793203930858071529938000827497652290),(548,42540427911483096147933414038725738525),(568,1153060607592742940),(571,9445881522748665897143),(572,572013782222954537),(578,7584178217),(584,2854842504997534774524427991686109974837403680),(587,9408920441018511130678),(590,40134926172177),(594,15436906723),(614,9445872508950931685538),(618,1071984270166769830),(620,1031423831812808851),(636,74357498236005667501957255),(638,69826572550191),(639,77380587498728997971075140),(641,436893149487693853),(644,1135008823070654518),(648,8523702366),(649,901257829432690471489281269780),(650,1148550411634647238),(651,51682885427219),(652,66497561474192870334038068),(660,563005485335814217),(661,1157565308946219104),(662,13429788191944442740780),(667,9445872497949506191388),(672,1080994217999302828),(673,1135039063399170220),(679,616563963369094323335022846103),(682,13503584177088541540398),(683,13503521126143398363182),(684,13503584177088541343790),(685,13503584176538181550126),(690,436891499951816733),(695,1148555360443424943),(697,1144046262788145326),(698,1144045712428351662),(703,9445881522748665749666),(706,1139543212245655772),(707,14905446623357140467741),(709,77078356138431724882682018),(711,21103644608687471038461502757770887197),(715,172881056634407380153248737620303773171741),(717,5192893617573557321016346937794601),(721,463922444504735782),(724,45633893752854),(728,522466313918402277334697787524),(733,124809335308436),(747,1153061709319905509),(748,1153058409375260841),(751,68726725247067),(753,69826370846779),(754,7932955736241568268438),(761,1144052860663316666),(768,391858252256043027),(780,1842008532686258180),(782,1148550411634647206),(788,1153061708313116862),(789,391853304319385607),(793,1139536611148849264),(795,486444288650321940),(796,2656412220204165152772),(802,1751936540138848260),(803,76473781971622239651831840),(804,1769972931565568044),(805,828762948898160788),(806,1787965337157812228),(807,8855464086055177527368),(808,1823994134176776196),(809,3318039),(810,1245309),(811,9224412492627606724791),(812,633901773933556344464889684130),(814,3252489),(815,3318025),(816,3350793),(817,6789163011584847675537),(818,3350797),(819,1085497268072390852),(820,1148557009375502556),(821,3350805),(823,3252503),(825,1143998427991883828),(826,3318043),(827,3350811),(828,4990062091780815740251610734182534),(829,3252517),(831,3252519),(833,3350823),(834,14352044320389790793794),(835,1783483730447679532),(836,14499618272979467206722),(837,95043005503196627701738913892455723149975436912754694),(838,1842030525603495980),(840,37480611379034499618013212),(841,47832917008403),(843,3252549),(844,9445881522749135790200),(845,4888632707463113293633383715586198),(846,1139532215585407016),(847,14794766178158820032578),(848,14942340130748496445506),(849,14610298737421724516418),(850,3219805),(851,3318109),(852,3318111),(853,463918595744276548),(855,77380587588802088553807967),(857,123157449801782),(858,311992929976338370547801489474),(860,139650124464182),(861,1134987379439861884),(863,3285357),(864,307042076661112988414421516332),(868,1143994578694602878),(871,72541784865505680842326128),(872,963850593599782998),(873,84122774044726),(874,37222055414102146120839457838906138697),(877,1139547059999326328),(878,6678482547141717557264),(882,9335174032860353724600),(883,486444289657053225),(890,571996610207115187458072174742),(896,1031445275041407124),(901,1148555359906676919),(902,83572682702980),(909,1148522920622260386),(914,7674633757517434462344),(919,8523224525002509721750),(920,1008886589873487968),(927,77380661402821424854696098),(932,574474002033391393988452622470),(934,12839492372788973019164),(936,138003474841748),(938,77075810226508334890238102),(939,140204713124045),(940,810728206269186100),(941,4685909891720273322016),(943,8781695141208258961583),(945,1121500773102297223),(947,99516070412316),(948,1646620),(949,9224493560170953719986),(951,17047298174),(952,76473745654669071571763384),(953,8892375605650314944687),(955,68916889267324277317238932),(957,8892371076208741654664),(962,2064437),(969,76473782494107423842164898),(976,1117012568181407864),(983,77380661434355418943291554),(988,9445881522748665864220),(989,8560329705973257527462),(996,1040433780048076967),(1002,8560329705973257527465),(1003,1031424932129874068),(1004,1031425481885687956),(1006,138001058799764),(1008,1134991228871409788),(1010,563012082606874641),(1011,9076838537839242788999),(1012,855785096552456327),(1013,4989928379747691696418005302566985),(1015,2576143349063638848935083852873732),(1017,1116972980930379896),(1019,100617462030469),(1021,76773541869104381845233790),(1025,8486403073003550941265),(1027,8264956580677005606966),(1036,1819512527802261548),(1044,55617266090229096805867612),(1057,1135026966690889852),(1063,9408663730893022838937),(1065,77380661375778386278105241),(1067,631425892858604672362904158304),(1069,1153061708514443439),(1076,463922444504809545),(1077,62129655382057),(1078,16643981365),(1079,69827377741886),(1080,69825297276990),(1081,463922444504735766),(1082,1071984270166614182),(1083,572024230469492798),(1084,8855504624503970242729),(1085,572017629976780822),(1086,51682885394454),(1087,34088551882774),(1088,1153061709319905485),(1089,84122774044758),(1090,563012082606932016),(1091,9445872502353861976212),(1092,60480052568134),(1093,983112),(1094,98966314745908),(1095,311992929939422362203222278210),(1096,140754603188444),(1097,1139534415548055678),(1098,8855085735303738368029),(1099,32039854985043497655320605),(1100,10268442696),(1101,1148519072331514006),(1102,67706081564503874487107636),(1103,1031424932129742981),(1104,69826371108947),(1105,69823915515782242878865495),(1106,140754603188460),(1107,140200551743650),(1108,100065826373686),(1109,69827176415287),(1110,243207025469734916),(1111,84122639171612),(1112,135802035544212),(1113,88859848212345678522023959),(1114,30240126828564),(1115,76473781971622239651889184),(1116,900804048113434676),(1117,819739254820618292),(1118,1116976830227611700),(1119,1153060609002873052),(1120,1080948033208582196),(1121,262470492037476332793191841836),(1122,9261305965378909757502),(1123,12349513875),(1124,896315842521899142),(1125,120960373129285),(1126,572008835561603134),(1127,855784545856987271),(1128,1040432131183337607),(1129,12818186272),(1130,101167352160404),(1131,833250047327371304),(1132,833258850064187420),(1133,833250047327272988),(1134,572010484829126688),(1135,8781695141206178586793),(1136,7010591510958125162646),(1137,1040457421158686884),(1138,1148557009912398008),(1139,828761848916811924),(1141,69825498669118),(1142,11275313192),(1143,17114833121),(1144,572019281996005438),(1145,572010484828921878),(1146,7932928714643804045462),(1147,9445872497402972569762),(1148,631425893485965109306351435924),(1149,69822679760934),(1150,127008962584740),(1151,38387896282777701094899756),(1152,391858252457369607),(1153,572010484829143110),(1154,508960090515644448),(1155,4685981954812271992864),(1156,4685981954812271992861),(1157,631425591586668718407550746814),(1158,69822679785510),(1159,69825297047574),(1160,140204713058533),(1161,4685936918815998140457),(1162,1245237),(1163,53332622778385),(1164,8855337958878606598180),(1165,34088551882790),(1166,9445881522749001547983),(1169,15100739656),(1170,495452589698629654),(1171,684615869347266592),(1172,833265998501306502),(1173,454892702644117542),(1174,1148555905367113890),(1175,9297920205609078169724),(1176,62125158744072),(1177,508960089106333704),(1178,62128917299217),(1179,1148555359436914863),(1180,1153061707239112815),(1181,101167352160420),(1182,88520953921552),(1183,1040457421158785193),(1184,495452590436966473),(1185,67627213692996),(1186,508962286787174438),(1187,9076838540037728886919),(1188,125906363785385),(1189,136901480063140),(1191,9408979025202901713068),(1192,69825297104947),(1193,572008833883758630),(1194,1148553160883396798),(1195,105015642783906),(1196,1153061709319823535),(1197,105007051751446),(1198,45633423851542),(1199,391851654179504150),(1200,1044961022799282309),(1201,76775239046128054444212326),(1202,139103053660188),(1203,70126220757660545743331415),(1204,121502545084448),(1205,572010485164728352),(1206,436900845800652817),(1207,9371909852130196578344),(1208,1126035161940942995),(1209,1148553160883421371),(1210,72845455238512379174199438),(1211,62871669684270893267820686),(1212,140200014946457),(1213,1067415238322028591),(1214,16711942240),(1215,8892267488468502978696),(1216,572024230469492830),(1217,9187519006128850985095),(1218,631419243840446821342454792354),(1219,60480052568102),(1220,1026923531727184040),(1221,609126650177158998776142250116),(1222,90716957876322),(1223,1144046262788087982),(1224,314470321470415540720478142508),(1225,1148541065248735328),(1226,3800484190580187258921),(1227,495452588557656105),(1228,100617461989529),(1229,1153060609539842174),(1230,69827377872990),(1231,463922444773285961),(1232,101167217918105),(1233,1040432131384615062),(1234,140754468831457),(1236,101167217582213),(1237,1153060609606951141),(1238,9076843046387410083975),(1239,9261310487120478986302),(1240,9408884439714182512806),(1241,1022418282630906004),(1242,1085495069048594558),(1243,436889300593090577),(1244,8523224525002509566087),(1245,495452589698654246),(1246,8449437547608159715461),(1247,62126098341920),(1248,572019282331623472),(1249,131951059410985),(1250,508966136420106257),(1252,463926292795432998),(1253,1080961229026295973),(1254,119860593524888),(1255,563012082741321796),(1256,8892375604550803497161),(1257,9076870068535266418886),(1258,69827377872958),(1259,12214837302),(1260,1153061709319749815),(1262,101167217918085),(1263,1080917242319282204),(1264,508960089106317320),(1265,1080994217999302821),(1266,77380587620358628872487093),(1268,9445881522749001416894),(1269,609136625549358410579149946928),(1270,131407545245744),(1271,77380587534779237883355304),(1272,4685981958111746252841),(1273,123314603042287727034376258),(1274,139104060407987),(1275,508967237811044429),(1277,1116993323036344440),(1278,495452590638293065),(1279,6789163015433339699335),(1280,572010485097168925),(1281,55617081744409742328144007),(1282,66496380738436621734060102),(1284,1153060608129613891),(1285,75319768064036),(1286,140754468757724),(1287,7674777876553801015436),(1288,1842034377115516977),(1289,463924642386993193),(1290,9408979012556504359090),(1291,572019281996062790),(1292,69822679752751),(1293,1144034165945630846),(1294,7584178256),(1295,1153060609002799277),(1296,10846928735012546469897),(1297,486444287844851717),(1298,9150400304462475493524),(1299,307042983687519092713074475052),(1300,1008906931979452512),(1302,9408979023553701462238),(1303,463918595878494230),(1304,7181475876),(1306,824242304827048068),(1307,56631425687559),(1308,463926291117498400),(1309,59380540940324),(1310,463924644199129120),(1311,1459210814321369092),(1312,17614238568165740544017971682778382365),(1313,55531578957860),(1314,140754468700339),(1315,572024230469156911),(1316,8523595835),(1317,59380406452275),(1318,391858252457476103),(1320,6752283043033477562521),(1321,120960709066900),(1322,572024229395554336),(1323,508962288800735305),(1324,74357461157846294518218887),(1325,75868618400834982125486167),(1326,860288146289795234),(1327,1031432627436011654),(1328,77380144848943668064821359),(1329,9150400304462475493397),(1330,8523251547150365376678),(1331,140204713058477),(1332,8892262985418631422092),(1333,140204713058524),(1334,572019281996046398),(1335,277332120402588641210264829996),(1336,454917442997919749),(1337,1819512527466668073),(1338,626470505961068953749787254813),(1339,981902380337037398),(1340,628947897750361596845895303334),(1341,2576128491365168170659189658861612),(1342,824242304827146372),(1343,563017029805285453),(1344,571983915489803971482922762327),(1345,1153060609002873019),(1346,70126220505421030774947895),(1347,121502545199136),(1348,563003286043754525),(1349,1824030971037630470),(1350,122408425186410819356295234),(1352,69827243204646),(1353,436900846203641888),(1354,12913288357382778961998),(1355,140204713124076),(1356,122602056712224),(1357,77078245480477032680317118),(1358,8855446076609772716231),(1359,1153058409308160169),(1360,752157768928649289),(1361,1080983771162443888),(1362,609136625549358428175966994566),(1363,9335097462319832473769),(1364,1144052860663341242),(1365,74357830281905344559308966),(1366,594274089198451683344251977864),(1367,14362320982),(1369,1067478469435760775),(1370,1126035161941237938),(1371,56628540227631),(1372,9335178533710396661980),(1373,7248584771),(1374,14462814868921438027822),(1375,139105066508434),(1376,7674638256168252850309),(1378,727939573918184966781059522583),(1379,8744788136213368578196),(1380,62871669684270893737582734),(1381,9335043394382272430189),(1382,62129655373872),(1383,563012083211083824),(1384,77078097870495643770126498),(1385,130299711791121),(1386,77380587593326033508950178),(1387,130298906689604),(1388,131404995559591),(1389,1139548160047939757),(1390,120960977502356),(1391,1148553159809392751),(1392,8892375604550803300525),(1393,636378257774015576790543966358),(1394,1153058409979633848),(1395,1085497268072390820),(1396,9445854497302611009720),(1397,1121526065091354820),(1398,450660955346235410771977764998),(1399,824251100920053800),(1400,1153058409308528824),(1401,47832447107091),(1402,125908712800453),(1403,74355727132375418844422291),(1404,89162190343223924555874370),(1405,6308945987),(1407,572025878663061559),(1408,591805162288193768964094181528),(1409,1040457421293019305),(1410,9445881522749001294014),(1411,69822679785494),(1412,62129789599785),(1413,8486403077402134356055),(1414,8744693534779314937998),(1415,99516138307731),(1416,4888632707463113289122087036985494),(1417,8892407130847169839230),(1418,8449626711987856973988),(1419,13503584176538181550119),(1420,631419546256495266526410383522),(1421,76473782543651419736080556),(1422,12282405017),(1423,140754468946145),(1424,100617462030484),(1425,2515298598550835422096582739853378),(1426,68725987065885),(1428,574473998380409084108372852740),(1429,572017632124526614),(1430,69826371084375),(1431,2576128491667288936085707345477676),(1432,9335097462319832539309),(1433,53332622811168),(1434,16711860310),(1435,2039894),(1436,983126),(1437,16712073328),(1438,12876304794493026664514),(1439,2515281262251981717995589676318748),(1441,75264524646590472950612022),(1442,71939646596753318401589398),(1443,574474001959401715571764936732),(1444,9298059812248247607377),(1445,8892402627796626940069),(1446,262460819745340580137078677510),(1447,508967237542551600),(1448,1008926177124515936),(1450,436896997912944708),(1451,1139532215585702040),(1452,572004986935435337),(1453,100617462030500),(1454,119687567288493311217205314),(1455,79792683087193140900184068),(1456,71335183677961894102442152),(1458,963883583378350217),(1459,512560070679870683213390626860),(1464,463901001410486280),(1465,508949093990056004),(1466,4827785482278566801817606686490711),(1467,14905478176593488027680),(1468,9408884439714383716527),(1469,9408965504507206820023),(1470,1062975421308764293),(1471,53332622835741),(1472,2576168110887034316544274585690120),(1473,17046683701),(1475,860288146222333981),(1476,4685909895568966672416),(1477,8523233532201361793186),(1478,76472675230037009901535313),(1479,631425893781153529285600616521),(1480,7379382238756970700848),(1481,1157564208629399648),(1482,5213193356221695832838812788777015),(1483,8191286718314249896081),(1484,1139536614974398628),(1485,1474712),(1486,21103644621069590850277109424516857896),(1487,42041926823505998320409206280252891284),(1488,72846303851795110653861975),(1489,1747451636101980164),(1490,122106193763037303632298013),(1491,9408911430521795690641),(1492,1148555358832615535),(1493,51683154124822),(1494,15033172021),(1495,1474656),(1496,2821385952321448669247605760115924944408272958),(1497,1843380),(1498,80273342496821),(1499,7674566190327542120583),(1500,15033860192),(1501,633901773195632533370693763222),(1503,1040435979809530009),(1504,10268246044),(1505,348491185248211334846506276081252319289372),(1506,4989943235330579381096770515427401),(1507,139104395993214),(1509,8892339564757392293904),(1510,9445872508951266836534),(1511,3006759),(1512,76473450430168058836271200),(1513,1139533865859792992),(1514,16980385918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738947,get4 s2738947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c0eb8a610c21 0x2e0a056c9ab1506 0x2b20fac52f114a 0x259436c80910272) (w 0x47c09181250e4e 0x11ac246848f076e 0x117c226852f03ea 0x1ee43a340ad917e)) (q (w 0x13c440741f58246 0xedc46185950782 0xac4247849508ca 0x159c3fc88590576) (w 0xe4c0ae81d703de 0x1d1c50d87b707f6 0x22942da85b90efa 0x14bc0fa89ab1506))) (q (q (w 0x22fc22f845b089a 0x4e40eb4275815a 0xfec1ec809102ba 0x1cac39389650db2) (w 0x25ac08f8123024a 0x26ac54185b50b72 0x113422f80ad04ea 0x2b600a852f117e)) (q (w 0x75a09cc5d70029 0x28a4143422d845a 0x9d616282cd0f82 0x48437683d90225) (w 0x25c13a82ed023e 0x159c2cd819902ca 0x4ec0af815d03ae 0x1cdc5d687a707f6)))) (q (q (q (w 0x16d42dc845f17a6 0x26ac54188bf0b5a 0x1d943c581391062 0x5600a852f015a) (w 0x186451f80bd13bd 0x2d741ad81d50d2e 0x12ac51183730b4a 0x50c31b86e71462)) (q (w 0x2f02056c46508d2 0x163c3a040bd8792 0xbb410c81508227 0xf143c086a11032) (w 0x123c24a89d908ca 0xe4c0ec81230906 0x113434e85410e52 0x179c4528605071a))) (q (q (w 0x4e63ca87910f06 0x10f41f280491205 0x7641f9841f1186 0x1e045ba818703ae) (w 0x22ac16285450f1e 0x17ac30a86111302 0x283427e85b90bb6 0x11345c6875b0c0a)) (q (w 0x123c2498b33120a 0x29243c8874b0f06 0x1e6c4b7824b03ab 0x4e61ff87950272) (w 0x189c24885c91089 0x3fc53183a284eb 0x29433a8379024e 0xac404881511186))))) (q (q (q (q (w 0xbb444a86930426 0x1f2c3d88275058a 0x119435783b7015a 0x7ac0f6839308c6) (w 0x12543a081d903ce 0x116c2a08aa3091e 0x181428d838d089a 0x20e443085e7114a)) (q (w 0x4e42ea87ed109a 0x1d1c2288896814b 0x179c2c187f903f6 0xef430486050a36) (w 0x123c2498b33089a 0x2b611282ed090a 0x7ec35081510e8d 0x21ac2c187f9078a))) (q (q (w 0x1824302851b0bce 0x1e7213ac225090a 0x1e7c4ec86a11032 0x229435c432b8f6e) (w 0x20640fd85830a36 0x89450486a11186 0x11941e282b70656 0xcae242846308d2)) (q (w 0x230c1bcc1fb0b05 0xaec195439d8d82 0x27b4314432b8542 0x12541958747114a) (w 0x11a42328275089a 0xbb416280ad08c6 0x29609c80a5044a 0x150404883b71619)))) (q (q (q (w 0xe3436c896510d6 0x179c45286050a36 0x48c09287410e8e 0x29609c80a5023e) (w 0x2ccc5d28a010d41 0x1a4434081de815b 0x1024024868b087a 0x2cfc0efc3e51206)) (q (w 0x44c4828981015a 0x176c30a88ab05ca 0x2ccc226875b0c0a 0x17d402b848f0926) (w 0x292428880fd0272 0x185209cc0a508d6 0x11ac30285db05ce 0xb963b4873284eb))) (q (q (w 0x9d4195c44d01e2 0x29409c81230e82 0x168443440a5802a 0x48c3a041399302) (w 0x270c048897684eb 0x10b440443a38422 0x230c1eac3c1078f 0xbb415d82b10596)) (q (w 0x48c42687ed0746 0x1c741db83930e82 0x123c23286af0f96 0x113429d8795092a) (w 0x229429c845b1546 0x179c30287410246 0x1fb408943a390c2 0x1d6c5998a49109a)))))) (q (q (q (q (q (w 0xe8c3ca846b0926 0x5413a8015014a 0x8e410081fe8227 0x2b24093870483ff) (w 0x24424a83b703fe 0x1b7c39481230906 0x14ec29c844d0d3a 0x179c4528605000e)) (q (w 0x4ac24742398f36 0x181428d844d0b06 0xe72095c5e7114a 0x12542348465078a) (w 0x19cc443844d091e 0x17d415b82bb0f6e 0x4ac1508485094e 0x1d1c1ac8225058a))) (q (q (w 0x1c8c11282c50256 0x89417682c50256 0x21ac1db8ac88257 0x120c28d853b03fe) (w 0x1b643a38091114a 0x494238845f12ca 0x8e4095811f0246 0x4ae08980a5002a)) (q (w 0x756125846b03a9 0x2b459f89c103bd 0xb3422683bd171a 0xbb42478b330926) (w 0x8942fa8057120a 0x11ac2888a4901fa 0x22a45e1873a815b 0x21ac45583c90dfe)))) (q (q (q (w 0x85c28d85db0a8e 0x48c23586090c0a 0x2b4091832b015a 0x294089812b03aa) (w 0x2b606683fc814b 0x1bb207ec0a51759 0x44e08f8121141e 0x279412f80cd053d)) (q (w 0xb1458285b30b9a 0x21ac1db811305da 0x79c0f581ed044a 0x20ac3c585d50a82) (w 0x22941c6851b002a 0x179c302873717a6 0x532095c0a50f4e 0x1a1c0cc867b0046))) (q (q (w 0x5362a5816d16e2 0x53441285c91239 0x1ebc3e082bb0562 0x1d9441385830a8a) (w 0x4ac253853b044a 0x54415878b01fa 0x1cdc5e988a50a36 0x29441885e70c0a)) (q (w 0x134c19685068257 0x5362da85ad09b6 0x1cc44a389c11049 0x31c06788f716a2) (w 0x14ec29c85ad0bd2 0x181450688870a36 0x13fa0eac7650c12 0xa7c59780cd06e6))))) (q (q (q (q (w 0x18142ed82631156 0x1f04145871283bf 0xac427e886b03be 0x18244f7851b0576) (w 0x4ac41387db0baa 0x1cdc00a878b1056 0x29441180fd0f4e 0x7b41db811283bf)) (q (w 0x146c2a0886b03ce 0x5940a641ff9056 0x184c09d85450332 0x180c2dc85db04be) (w 0x209438980cd03fe 0x89416689f105da 0x1cdc411878b1056 0x77c22f8bd30d66))) (q (q (w 0x4ac2ea80fd0f4e 0x22620a6c0a5002a 0x41c1c088c30786 0x1f6c17682bb0562) (w 0x13f44358393104e 0x146c1668713044a 0x85e066880683bf 0x46a0efc1df0d65)) (q (w 0x1bb4104809701b6 0x48402f846306ca 0x67c4558947023e 0x1d940d8882505da) (w 0x5ca04bc713059a 0x25c3e089571452 0x5740af81d70112 0x176c2f583fb0276)))) (q (q (q (w 0x180c2d685b50b72 0x113422f8bd303be 0x1d9407e87a703aa 0x5441582250256) (w 0x1cdc0a680a50f16 0x100c5954015814a 0x25e2a38a170322 0x1a840a88219116d)) (q (w 0x15942348465014b 0x10b43c383c9120a 0x1e5409187910f06 0x1e6c2f3863101fb) (w 0x8da095c487002a 0x536305878305ae 0xadc3c08b1d0efd 0x182c3208577029a))) (q (q (w 0x121c00a85d50256 0x5444bd86068257 0x5ce1e28502829b 0x23fa095c12b0e09) (w 0x4ac3944191856a 0x75659e84588257 0x10b440741df9486 0x2bcc53883288413)) (q (w 0x5bc0b684c70336 0x1ac07d42398942 0x2bec28b81a48497 0x69443e804a834b) (w 0x12e28b8afb0c32 0x6961e284550919 0x222213ac1450331 0x40a150c549064e))))))) (q (q (q (q (q (q (w 0x123c025810d021e 0x2c743e841038246 0xadc3db8103021b 0x1144599835b0412) (w 0x21641ac8123091e 0xc9c1dc8208864f 0x165a193c1230926 0x2ccc28883299492)) (q (w 0x18c4193432b8246 0xd641958487002a 0x40c24b43278256 0x11441ad82b70f62) (w 0x2ccc4268359091e 0xf1a081c3c70246 0xc9c32081030772 0x4ac24380150baa))) (q (q (w 0x230a081c1230926 0xbb42f3860712f6 0xef432082bb0562 0x40c2bb8225090a) (w 0x123c249844d08a2 0x542ea81231666 0x40e1ac812b090e 0x24ac0cf8043004d)) (q (w 0x1caa013c1430a26 0x29cc01381438ece 0xf4c3a38a490366 0x123c24686bd024a) (w 0x17d40ea86850d42 0x15dc08183590256 0xc9e24380150c62 0x2e02196c6310e8d)))) (q (q (q (w 0x124c17288690686 0xcb42f088eb05ce 0x5419383e5080e 0x15dc081812b090e) (w 0xe8e2888858864f 0x4fc2cf84a111fd 0x290c1bd84a9027f 0x4fc25743d386fe)) (q (w 0x12341bb83730952 0x4ac193832d07a6 0x18c41d185770206 0x22ba09fc487002a) (w 0xc740d98a05004e 0x29cc172835306b2 0x116435886a70d7e 0x4ac2fa848d089a))) (q (q (w 0xd5c1a983a30aee 0x5431887471492 0x9e09f8103090e 0xe541cc88a11205) (w 0x18c409f8747004e 0x9e0818487002a 0x124c2f381c70e81 0x213209fc48d089a)) (q (w 0x2f43a041b3890a 0x1754320813f017b 0x40c0138487002a 0x1a842c3810c804f) (w 0x48c1ac84550207 0x48c081410d90b2 0xd6415b87b710b2 0x40c1e082088207))))) (q (q (q (q (w 0x18c43db810d092a 0x11a42358487002a 0xadc091802708ca 0x125c3d841038256) (w 0x1a842c38647021b 0x48c1ac849508aa 0x1a8209fc5e70366 0x48c086858707aa)) (q (w 0xb960d98359056e 0x20400280ff0181 0x6640ce814500d2 0xaec158815103ee) (w 0x19dc330866b0cca 0xf144f982ed0d42 0xb9411283c9079e 0x19040d9813f0912))) (q (q (w 0x175409182b70206 0xd640958487002a 0x16013846508d2 0xaba034c46b0659) (w 0xb0a040c94503e2 0xd6c11c855b038a 0x1a2436286850d1e 0x21ac29080810286)) (q (w 0x17d435087411612 0x1194234846b06b2 0x9c00280690366 0x2060958487002a) (w 0x2043a0851f10d5 0x4ac013800500d2 0x2f2040c487002a 0x121c00a800500d2)))) (q (q (q (w 0x1c8a002c0270102 0x1c8a013cafb0656 0x54318802708d6 0x9e002812b090e) (w 0xef417686a10299 0x1134228871d044a 0x2bec599848f0926 0x2732040c1b30246)) (q (w 0x2f6384871716f6 0x2f2060c3e70815 0x146c303845b08be 0x7dc0fd89870b06) (w 0x118c35088c30b0e 0xaec176846508d2 0x179c09182250562 0x1f8c2b482ee817b))) (q (q (w 0x181c444845b08be 0x2aec385851b0af2 0x22dc05e82f30006 0x6cc091871d044a) (w 0x2062f3808108c6 0x190404081730e39 0x542ea8123004e 0x9e002812b090e)) (q (w 0x1601380050dfd 0xca2013c46b0e8d 0x4ac040c12308d6 0x18c441f87df106a) (w 0x1ce40028487002a 0x48c59940bd800a 0x20fc05e873908d6 0x1424380150c62)))))) (q (q (q (q (q (w 0xf2404a8800817b 0x19042f38123116e 0x89424380150baa 0x2f409580051072) (w 0x1662002c0050e72 0x128c5b0821f0a8a 0x155a04ac52f09ba 0x1684438861103f6)) (q (w 0xd140318308817b 0x1b0207fc3c91266 0xc8410a855b0382 0x1a2434a86c501fe) (w 0xf24591850d0d0a 0x277c24940ff86b2 0x4ec50583508207 0x4fe18688fd09c2))) (q (q (w 0x14ec2c08adf03ad 0x179c49b85c90a36 0x130c0b485588287 0x21a419085a30b4a) (w 0x5a609d8ae6829b 0x1a842c382b70219 0x19a43ca81c1909a 0x24142b28359000a)) (q (w 0x124c1dc848f08a2 0x1694459840c838b 0x2520f8c8690642 0x1e040f8878f163a) (w 0x2561ac82d70f36 0x2d2c30385e91625 0x12d458e82d30626 0x212c26e84a315ce)))) (q (q (q (w 0x2042c3814d0fa2 0x1a8434086cb012a 0x71432083a30a5e 0x241422883b70772) (w 0x542ea848f0926 0x15941ac8005090e 0x19a42f380fc812b 0x3fc0e040fd800a)) (q (w 0x129c2fa866901fa 0x11ac2b28359000a 0x3f604a846508d2 0x1f4458e82b70a31) (w 0x21642bb86a10b0e 0x119407e864112de 0x17d404a846b08d2 0x121c00a85d507fe))) (q (q (w 0x15941ac8005094e 0x2e1c070811a812b 0x49c2c384970f96 0x2a8c37b86a10122) (w 0xd643188795109a 0xbb4109815081fb 0x1f44070811b058a 0x1a8404881270b0e)) (q (w 0x25bc42c8a1b0dfa 0x118c235846501fa 0x123c1e483cb0772 0x113422d845f092a) (w 0x541ff8565012a 0x123a04ac359090e 0xde207ec46508a2 0xaec158868d0d82))))) (q (q (q (q (w 0x8944f983bd05da 0x203a0a6cb330926 0x53440480810c62 0x201407e85f51666) (w 0x1e8c2c383d08383 0x20240b982b70d42 0x11ac234880f0c62 0x2543c388050382)) (q (w 0x142538487002a 0x25621680fd06b2 0x121c00a86310e81 0x86c1cb41c1812a) (w 0xd0c394874711fe 0xf9421f840710d2 0xd642fa83b9167e 0x123c1d18b33012a))) (q (q (w 0x70404a87330926 0x9e04a81c1004e 0x9c04a89050e65 0xdfc43587288383) (w 0x7542868b22838b 0x17d41e48495038a 0x11a4232873306b2 0x1425380270382)) (q (w 0x1c8a013c42d012a 0x18c41d187050102 0x5457d8b330e3a 0x1c8a040c027090e) (w 0x20438e846b0c62 0x2060138487002a 0x2bec38281b30299 0x2562bb80fd0bea)))) (q (q (q (w 0x130c56c813f0fc5 0x91406885450556 0x1f4c3cf840b0e16 0xbcc00182f505ee) (w 0xac445b83b7073a 0xadc07f82ed0576 0x11a438281b3044a 0x182c2f3809508c6)) (q (w 0x2042bb81730c82 0x542ea85f501fa 0x9c00284a7090e 0x20401386fe8103) (w 0xf9c0308644804f 0x1ab42038349004a 0x75422c831d16aa 0x259c0c5801c8103))) (q (q (w 0x2ca439683170156 0x128c2018a85096a 0x1d1c39d87ef09ba 0x18c04ac32106b2) (w 0x2041bd83450696 0xd6409185f5091a 0x14297812b004e 0x121c00a86310746)) (q (w 0x1cec0b4819e8103 0x35a09fc3210686 0xf9c05e88ab146e 0x101c20685a10b4a) (w 0x1d1c5248a73027e 0x1a7c33886cb0746 0x2041dc83c10d42 0x4ac01383590246)))))))) (q (q (q (q (q (q (q (w 0x18c41d180050a5e 0x67a040c487002a 0x23fc03182e9027a 0x48c3a380950c2a) (w 0xf94434840706ae 0x2043a385e10a5e 0x4ac0138123000a 0x1ccc24380150c62)) (q (w 0x1d0421680270246 0x71a040c0270246 0x2561e4848d089a 0x254095c1231781) (w 0x17542bb86410bce 0x9c0408487002a 0x20601381230dfe 0x136c316816512b5))) (q (q (w 0xc8439d84a30b92 0xd14396831b080a 0x3fc2a2837d0e16 0x1ca43a08b0910d6) (w 0x11a42358463094e 0x19042f385f508ca 0x48c040848b00d2 0x542ea8005004e)) (q (w 0x9c0918bc1090e 0x1601381230dfe 0xf944a0850d025d 0x168c43481710b4a) (w 0x14840008614804f 0x8c25684af0b3e 0xd6c025830513c2 0x14441cf80f108a2)))) (q (q (q (w 0x2e844194001834a 0xadc238404b8f86 0x1332034c48f089a 0xb642748959136a) (w 0x25609387248103 0x1df437e84cd00f2 0xee41e580270102 0x2ccc2bb8359000a)) (q (w 0x123c2268493076e 0x9c5358208804f 0x239a013c48f089a 0x1edc3398081852a) (w 0x49c3928747056e 0x141e586fd00f2 0x9c3188493076e 0x9e01386310412))) (q (q (w 0x1b64078c09112e9 0xedc1e5812312ca 0x14448844d091a 0x1d1a07fc027023e) (w 0x18c407f412f8246 0x4ba07fc027025e 0x7d4535413d8c62 0x3fc09e8209027f)) (q (w 0x17844554027804e 0x3fe1ac85f503aa 0xad430b81f91739 0x1444524890d059a) (w 0x5dc5e78556827b 0x3540fc886916b2 0x243c4a9861710e2 0x15dc0028195059a))))) (q (q (q (q (w 0x9c11b814d804e 0x194c06b40278aee 0x21cc02383e70d02 0x5a62d1886903e2) (w 0xf9433e86a50e99 0x1b220b8c86903e2 0x198c04680cb018a 0xa3c070812712ea)) (q (w 0x1a431887d10dfa 0x1424983b70796 0x14dc4484069804e 0x48c09781a58c62) (w 0x1a601380690383 0x1edc33987fb0259 0x22440e2c7d10dfa 0x7120fac44d0796))) (q (q (w 0x123c1e581f50c62 0x18c409f41c58926 0x1403481c5025e 0x17840c84069804e) (w 0xadc59f8171027f 0x2e24249848f1666 0x7162888577032a 0xf9433f81a70d45)) (q (w 0x144443481f10b42 0x18545138942834f 0x101c1a082e7056a 0x1a2424686c5017a) (w 0x14441ac813f03aa 0x104456413f8246 0x10341a4830507ce 0xee418e8b5516b2)))) (q (q (q (w 0x6540d3804b027e 0x4fe1ac81c50aee 0x12a40a3859f11fd 0xd14190804b1486) (w 0xf04246837f06f6 0x12e2bb813f06a6 0x1e7437188bb0259 0x1bc4066812c827f)) (q (w 0x34409f8ba10f56 0x1a2436280bd0812 0x14442bb83591402 0x200a05ecb331712) (w 0x344331813f1742 0x22bc59f83e50812 0x2ccc1e581a7017a 0xd645c48493091e))) (q (q (w 0x65446b8511067e 0x4fc5d086f0817b 0x4fe0ca88d70cc6 0x344369801f0fdd) (w 0x5a42bb8359027e 0x2f40918125115e 0x6542fa80690096 0x11c200fc027000a)) (q (w 0x123c3a3844d0c62 0x12e01381c1056e 0x10b440783d10f45 0x12e00f80270096) (w 0x23fa034c653055d 0x2bc15a85ab097e 0xb3c024806901ae 0x23ac5968409080e)))))) (q (q (q (q (q (w 0xadc0ea83e50bc2 0x2e24288857706b2 0x239a034cb33091e 0x223406680bd876a) (w 0x14441ac8a010d42 0x65446b8b331712 0x9c00f85f500d2 0x238206bc04b000a)) (q (w 0x1024162872d01a2 0x1cac1f288eb11ce 0x235c06b88af03aa 0x2e242478b3300d2) (w 0xd6400281950bea 0x4ac0258511004e 0x2304040401f803e 0xadc3a040278f62))) (q (q (w 0x49c39280270097 0x24141e586f700f2 0x124c1db801f000a 0x35e15b8bc080d3) (w 0x1c94040413f80d2 0x10b437487a300f2 0x5a64df8150828f 0x3343d681a78d42)) (q (w 0xf1c1de83cf028e 0x2f20e0c3b706b2 0x1bcc06682950d42 0xf1c1de83cf0dc2) (w 0x1407e81c1024e 0x2f6599849306b2 0x1d041e7893d028d 0x1a409f80bd115e)))) (q (q (q (w 0x124c1db801f000a 0x51e0708662827f 0x10b43de86e9051e 0x704066888c8383) (w 0x2f041e383cf056e 0x14249813f00d2 0xda40e34069803e 0x11340028195027a)) (q (w 0xbc044413d891a 0x1e405080a7070a 0x724047822902fe 0xa5447386d90e76) (w 0x2814190813d0e56 0xf24246844d023e 0x1400f81230e82 0xaba017c069024a))) (q (q (w 0x52409e8651156e 0x1ce439e823f007e 0x32c06288af176a 0x1d041e4802f0176) (w 0x7c1ac85170246 0x2364002401f80d2 0x1cb40a386d8805f 0x1401781250143)) (q (w 0xc6c4668746805f 0x39402e889b058a 0x236c36c8181119e 0x32c062801d0e5a) (w 0x7c0918125005e 0x7e0348005032a 0x7e00f812b00d1 0x25d439280910ae9))))) (q (q (q (q (w 0xbe2cc812700f2 0x1b843db8235172a 0x1dc33488bf056e 0x121c2ea84f30a5e) (w 0x1c9415b802680bb 0x17437b8079024e 0x24141db83cb089a 0x7c0028493091e)) (q (w 0x3fc3a3405d8246 0x2ccc02e86690746 0x113424983b9003e 0x1744828741091e) (w 0x3fe334874680d3 0x158c11a86310b39 0x259436c874707b2 0x182207fc4f301fe))) (q (q (w 0x16242f3851b0c82 0x123422682eb038e 0x121c2ea87410792 0x176034805d029a) (w 0x1e414a84e30375 0x1a636c872b0e76 0xcf43d5413d8642 0x4fe0ca88d70f3a)) (q (w 0xd6c34181f1056e 0x113422886690746 0x124c2478b330772 0xcfc1ac819507fe) (w 0x48c2bb863300ee 0x51e02e801f000a 0x1d24553805110c1 0x128c27188a31606)))) (q (q (q (w 0xd6c34181f1108a 0x1f2c319884d051e 0x2ccc48283b908a2 0x6541ff8493091e) (w 0x51c091833f06b2 0x14602e801f000a 0x51e3e88b111095 0x10fc20480d10322)) (q (w 0x19a41d181d507ca 0xee40b8844d027e 0x17d4249848f1666 0xcfc1ac819507fe) (w 0x4fe2bb863300ee 0x2d1c1178aa10e75 0x13cc243872d0db2 0x49407f85770c66))) (q (q (w 0x17400f8005027e 0x258c3e840ff80a2 0x3140c0801c827f 0x1b64050822f0196) (w 0x654396872711b6 0x3fc0818125003b 0x7c002805d00a2 0x19a411b880e80a3)) (q (w 0xadc05e405d8aee 0x123c226842d00ba 0x2f040918051003e 0xadc45c405d80a2) (w 0x2f6110868c8143 0x2843eb82b70f45 0x14402e842d0f7a 0x10b43998005003e))))))) (q (q (q (q (q (q (w 0x8d4017401f80a2 0x1460698098805f 0x7c2358a6b1705 0x14344fe884080bb) (w 0x259449e80f08133 0xedc1e582b70db2 0x1402e844d092a 0xb2c16383de80bb)) (q (w 0x2934202887f04de 0xc0c2d284a1068a 0xad415b81d50476 0x125411f846508d2) (w 0x140ca85f500e6 0x952039c01f06b2 0x1cc050c50b0a1a 0xf24025407380ba))) (q (q (w 0x17602e80730097 0x2af2039c0cd0101 0x27f44e4868903f2 0x1cc3d440818132) (w 0xf0442d82d90102 0x2cc535844d092a 0x15dc1ac85e70c62 0x7bc2b2889680e7)) (q (w 0x19cc14a88e70e8e 0x1cc062c8590f6e 0x11ac2318359000a 0x17400f846508d2) (w 0x21142b2808080e7 0xd6401389370e82 0x159405240cb8bce 0x197c40c40a58792)))) (q (q (q (w 0x1014110806704da 0x169c1a285891202 0xc0c1bf8a570046 0x77c0ea81cd0476) (w 0x11a41ac85f5014a 0x28741e4849508ca 0x65406583c9000e 0x174039846b08c6)) (q (w 0x1400f846908ca 0x29439c40cb8bce 0x179c06588351072 0x7c232846906b2) (w 0x1402e80c500e6 0x1194234846b06b2 0x24445c1405d803e 0x1ce02e801f08d6))) (q (q (w 0xd241a280250611 0xc8458b826e818b 0x1b1459180c5080a 0x11ac5ae86890d2e) (w 0x32e1e4846508d2 0x59425184e31361 0x1014190826f108a 0x7541bd83450636)) (q (w 0x1194234884d056e 0x1922069c495047e 0x156c43f86c5058e 0x86411084050642) (w 0xdec2c08589068a 0x11a423580cb06fe 0x34c50e80cb847e 0x17d402584a7092a))))) (q (q (q (q (w 0x7c02e807306b2 0x32c24a404b800a 0x12c42c88610792 0x11ac1ac85f500e6) (w 0x12e02e84a7003e 0x1ce03b89110f6d 0x32e3d888c10011 0x7541bd813d0689)) (q (w 0x179c1ac85f5014a 0x32c0038a1d092a 0x11ac02e804b00e6 0x1400f846908ca) (w 0x1b7404a40cb8bce 0xf2c3d880270dee 0x292013c3b70792 0xa5412e87470b72))) (q (q (w 0x1edc339886102ae 0x1cc01380cb10b2 0x1402e84a70096 0x1194234846b06b2) (w 0x15943964027803e 0x27643e187c50102 0x179c2bb86310166 0x8ec57c8a208097)) (q (w 0x2724250854b0692 0x1761e4832113fa 0x15140c189fd1089 0x20e416f870b06c6) (w 0x49c1d940738f96 0x26402e87c50de2 0x75204ac46306b2 0x2ea43964099856e)))) (q (q (q (w 0x179c2b2851f0b02 0xd642fa80990792 0x7c232846908c6 0xf2450e8495004e) (w 0xd8c0c183b28133 0x1f0c37782df024e 0x12c03980070132 0x11ac2318359000a)) (q (w 0x9c00f846508d2 0x22ec473404b8bce 0x18c44ec885b0f3a 0x252039c19511ae) (w 0xd8c2a28183079a 0x1e743d482df0e16 0x2560868463032a 0x1f1c49b805d0f89))) (q (q (w 0x3344bc88e70f86 0x235c2f38359012a 0x12c039810d032a 0x1400f8463004e) (w 0x204250823a8097 0xffc2bb869b028e 0xa3c3be833f06b2 0x291439740738fa2)) (q (w 0x17424a884b089a 0x1cc43086410792 0x1f4441f828f01c2 0x121c2ea804b10b2) (w 0x11ac1ac8005032a 0x9c00f846508d2 0x31434b8b5c8097 0x297a02ec34506f6)))))) (q (q (q (q (q (w 0x233c14084bb12e2 0xb7c2e681530a76 0x179c31987cb109e 0x15142b28b2280e7) (w 0x1724268872d012b 0x17d43e284a309c6 0x2661e484a706b2 0x26438580950039)) (q (w 0x287402e831b0642 0xd642fa8007092a 0x179c253846508d2 0x118c48880730792) (w 0x14013804b003e 0x17602e849480e7 0xedc1e5802f0df9 0xcf40a3832100ba))) (q (q (w 0xcfc1ac84f30a5e 0xa3c3be8859094e 0xffc23587d101c2 0xc6c190813e805f) (w 0x1741e48860812b 0x21642538359005e 0x12c039846b012a 0x9e00f8005004e)) (q (w 0xbe19083550101 0x302025c1230e75 0xc0c5ae864d00a2 0xc840828345060a) (w 0x15144fb868880bb 0xb140bb862d0cfa 0xc8c137826d03ee 0x1ce50e8463080a)))) (q (q (q (w 0x18c4059802f05b1 0x12b2017c5e70aee 0x169c182834b0046 0x83419180730c9a) (w 0x10c4ae40738cfe 0xc1403380511202 0x197403983450692 0x147c0bd407386b2)) (q (w 0x172403986c716ba 0x1d0450e805d0e76 0x118c1ac8195005e 0x122c232846908d6) (w 0x494002801f0bce 0x48c39c80270246 0xf9c300402f804e 0xc8408280bf00bb))) (q (q (w 0x196c02e800a80e7 0x101413d405d80ce 0x9440a540958636 0xd24012807300ce) (w 0x8fc1908105068a 0x18c4059804a80e7 0x50c3a0404b8bce 0xc0447184b50266)) (q (w 0x138c2e48095068a 0x1cc025873b0946 0x65411f8123024a 0x9c2458463000a) (w 0x12e01784a7003e 0xd141a4802500b9 0x1761ac8321020a 0x12c091812500d2))))) (q (q (q (q (w 0x122c0028195005e 0x9a017c01f004e 0x7c235802f025e 0x152c33f8a20805f) (w 0xc0c4fe89c916ba 0xecc1a283490f86 0x118c1ac84bd0642 0x1cb416f8bbe8097)) (q (w 0x1d0450e804b0e76 0x47c2358195034a 0x7409185e70916 0x7c0028123024a) (w 0x11ac097802f004e 0x35c00ec027003e 0x22e414a88f8804f 0xbe216875d0f46))) (q (q (w 0x1ccc0f78173112d 0x1e8c45c829511ce 0x12e1ac88051012 0x12a034c173034d) (w 0x118c002802f085a 0x7400f846508d2 0x82400e812b004e 0x7600e801f08d6)) (q (w 0x3f4034401f922a 0x9e37f82630006 0x1134535871d077a 0x7438c8493091e) (w 0x29ac2bf8b56805f 0x12e38186311102 0x11a402580270e39 0xebc00e8719005e)))) (q (q (q (w 0x438e4027803a 0x13a438787150dfe 0x1c5c54284ed09c6 0x21c430b84070982) (w 0x1c8c23582cd12a6 0x98c0138003000a 0x13dc0dd4001803a 0xf8c0d085b0804f)) (q (w 0x142528971142a 0x1c242e685e70e06 0x2992017c001003a 0xbc0a781830e36) (w 0xa24381894916b6 0x1c2412280050fee 0x1c32017c001003a 0x23840c088e7018e))) (q (q (w 0x12e3fb828904fa 0xa2402587e91469 0xaec4c8404b8fee 0xb1447586171666) (w 0x1bfc1ac8a490096 0x1c8c0008709000a 0x7400f8707005e 0x1cc5d0871680e7)) (q (w 0x438480050e3a 0x7c383802f0e46 0x25c38a4073803a 0x24d436b807d004e) (w 0x9e14481390e1e 0x1c5c4d181831501 0xbc3918073004e 0x1400f87070512))))))))) (q (q (q (q (q (q (q (q (w 0x7e000801d0e12 0xb7c025801d1735 0x1400f846b0e46 0xebc000801d0e12) (w 0x942574001803a 0x1b3c0dd40058046 0x7638e829509b2 0x2c6412388790b81)) (q (w 0x2e4a00fc5e70b92 0x1f043ff832108f2 0x441280150f16 0x1c5c4ca8714804f) (w 0xbe38787050e12 0x2e4a013c0270852 0x543c587c10362 0x1094039c001104a))) (q (q (w 0x18f44d24027804e 0x9e013852f00e6 0x22b2039c0011759 0x1f6434887307ce) (w 0x10da04ac0011771 0x25e04a85d507fe 0x25a04cc65102a1 0x25e0138001013e)) (q (w 0x25c052c4290e09 0xbb41588196817f 0x118c237860f14ea 0x7bc2a8811d00fa) (w 0x12840b78b0b1392 0x1c545e686ff099a 0xd64381870f0e2e 0x10a431e845d04c6)))) (q (q (q (w 0x161405f8097004e 0x25c212809708ba 0x21a4231870a804f 0x15141228a1507c6) (w 0x208c4ca89fd0f82 0x1f62f38825094a 0x46c21c809115e9 0x11cc06882c508c6)) (q (w 0x9ac43484b9024e 0x4ec37686b704de 0x19342d385a5093e 0x6642a4806500c6) (w 0x2dc40828af3098e 0xc843ed816d132e 0x43898421044a 0x182c04a807d049e))) (q (q (w 0x1e2c41587ff0c82 0x14140008825002a 0x224a03ec5d5004e 0x1c5438e870f0186) (w 0x1f422e80270852 0x2fe214870e812f 0x1b02060c4290e39 0x2c24596837703c2)) (q (w 0x2f542a3839f1382 0xd6405280c1044a 0x25c05f84a70bea 0x1f2013c07d004e) (w 0x9e01387170852 0x1c8a03ec001013e 0x3b414340978ce6 0x9c212807c813f))))) (q (q (q (q (w 0x183420085aa804f 0x1f625089fd081e 0x1f2052c5a9145d 0x1f64e480a504ce) (w 0x59452887c1059a 0x239c0e488991392 0x1cc3d380cd052a 0x208c5e880010eca)) (q (w 0x15f402e40c58002 0x150445240cb844e 0x239c0e4889108be 0x1cc3d380cd052a) (w 0x40138713018a 0x35e202887a81a7 0x151c50b82cd0c2e 0x31441580d31062))) (q (q (w 0x441180270e26 0x1f043b2885281a7 0x30c44c40f18002 0x20ac06980f11062) (w 0x208c0138713018a 0x295c35a40c38002 0x9a44398a2f07ca 0x48409686ec81a7)) (q (w 0x34c05282ed01a2 0x6544fe89c90196 0xa84389882706b2 0x1e9c06687371132) (w 0x182c411882b00e6 0x438980c50c82 0x118c43940a58baa 0x173413e862d01a2)))) (q (q (q (w 0x27242a2816505be 0x179c41187ff13fa 0x1f04147842d0002 0x17540618641014a) (w 0x9c0008713018a 0x285c06b88f0814b 0x101426140c38a8e 0x10a405240c58b3e)) (q (w 0xb3403e89228197 0x224a03ec715178e 0x1c8a069c45d059a 0x1c7406988ef0186) (w 0x294065871500fa 0x30e067870c80fb 0x2e6c3818ad50095 0x10a4384863d08ba))) (q (q (w 0x12e03e80a5004e 0x29422e80cb1125 0x151c2128b0a80fb 0x1f421487150e3a) (w 0x239a025c0a50096 0x28a439888e1018e 0x297414487f70fd2 0x196455c407d8eca)) (q (w 0x2962bb863308ba 0x1ca065c3170e61 0x9a426440d397aa 0x18f405240d7924a) (w 0x21dc06288f0814b 0x3c62148072818b 0x151c16680c5160d 0x1a2429389c0818b)))))) (q (q (q (q (q (w 0x5d45a6867d0442 0xe7c49284c9008e 0xb242a38b2d0642 0x25042cf8877059e) (w 0x151c06284250e1e 0x29407887190e3a 0x12c013819500e6 0x280a062c0d306b2)) (q (w 0xc5c31687310402 0x2f4c5a883fd08f6 0x2502069c2e10ade 0x3c62a382cd14da) (w 0x16e42df80d31062 0x227412e88e70b66 0x1ffc41589b31732 0x1dc0ab80cd052a))) (q (q (w 0x1c4c3d384d9085a 0x9c02580c5094e 0x34e21480778002 0x1c74078845d1125) (w 0x3c44a4870881e3 0x34c38384250e1e 0x9c0628077014a 0x1f43e040278096)) (q (w 0x421488248097 0xcea013c0270e2e 0x16ec26884d300b6 0x120c23d87770712) (w 0x2d9426840778b92 0x97c05481ff0b7a 0x79c0f6853f05da 0x18b40eb82c503d6)))) (q (q (q (w 0x49c03b893712e6 0x27141db85450dda 0x181c28d886b0b06 0x17242f3876507fe) (w 0x20c42958225004e 0x175428380cd0f16 0x43ff80151726 0x7a44e5811280ef)) (q (w 0x21d426a825f153a 0xbb408f82a5031a 0x120c2b7862d058a 0x1dc22f8bd30ad2) (w 0x141c13180270b92 0x33429582250baa 0x2e4c2f380730f4e 0x4418878b002a))) (q (q (w 0x1ce0008737085a 0x1c4c0398bad0841 0x45d740738002 0x208c1b686d480ef) (w 0x15dc2fa88990f16 0x175400a860b0c82 0x1cdc000807300ee 0x2c7403b40738002)) (q (w 0x1c4c00080730f82 0x6ac10740738002 0x96c2de8875040a 0x5fc17682c504c2) (w 0x4845d386ec80fb 0x83c04786ec818b 0x1f2047c211044e 0x215c170808f085a))))) (q (q (q (q (w 0x239c0bf856b018a 0x41ff80cd052a 0x1cc38980270b92 0x1f60008831012a) (w 0x23e47d8ac504d9 0x96c343823d0cfe 0xb3415882ed03b6 0x36c0aa8730818b)) (q (w 0x1e40968229036a 0x47c09089ff0dda 0x239c0f7817f018a 0x9c25e80cd052a) (w 0x1c4c0ca8001104e 0x1cc03e804b0002 0x439b80950002 0x97a039cbb30097))) (q (q (w 0x12a03ec60713c6 0xa7c4f740958852 0x25422e85d504c6 0x316039804b0c7a) (w 0x34e025863d1799 0xc6c1808129068d 0x296c26d83fd08c6 0x174422e85b50b6e)) (q (w 0x181438781870ac2 0x133401380950e0a 0x1c24025845d0c7a 0x1c0c04a80c501a6) (w 0x251c4e640d3812a 0x182450685e90a6a 0x1c0c38684cd0c0a 0xb6a078c5d10c7a)))) (q (q (q (w 0x3c438440ff95de 0x34c06380cf018a 0x254039845d004e 0x16dc46540c58096) (w 0x2ab2069c60509fe 0x7a448c819f00be 0x126424d8a250276 0x1c5438e822501a6)) (q (w 0x1cc22e85d50e0a 0x3c6062804b012a 0x66c03181450059 0x230c1ad864d02ce) (w 0x4241c08277061e 0xaec158810b020e 0x894166869305da 0x146c27e88c2805b))) (q (q (w 0x424303838104ee 0x764158810b020e 0xb144ab82ed135e 0x9140c580ed050e) (w 0xfc01687090ba2 0x1c3437f8225073e 0x1c0c38c870f0e3a 0x175428387050e2a)) (q (w 0x2ec06380cf17aa 0x9c1ac80c501e2 0x12c04a807308ba 0x2560c5809e805b) (w 0xb602584250059 0x27e0e981cf0999 0x2c7a05dc0ed1345 0x1c0c47b40c58c7a))))))) (q (q (q (q (q (q (w 0x16b42da8aab0852 0x27c3e484e9018a 0x9c31e845d143e 0x12a04fc02d0096) (w 0x117406940c597aa 0x69a069c4290e2a 0x273408a8371023e 0x15419a846308de)) (q (w 0x231455f88ab00b2 0x61430285db0bd2 0x34c06380cf0e1a 0xb422e8027059a) (w 0xe7c37f871906b2 0x12c214871d0e1e 0x156062809f00e6 0x1fdc59080c714f9))) (q (q (w 0x10a402a87091346 0xb4039804b004e 0xe0c1c880a880ab 0x21d403e8607035a) (w 0xb34047407d935e 0x169c4c6825e811f 0x11042bd808f047a 0xac4324868d0cfa)) (q (w 0x26fc17681db0dfe 0xd640ca8027097a 0x1c741cf87150e32 0xb34214870f013e) (w 0x12c039802d018a 0x160c2f180bc81a7 0x6a205ec4fd0882 0x2f42a2807d10ea)))) (q (q (q (w 0x1f64d786070a36 0xac41e183811185 0x162408581070576 0x2a2c34040f189fa) (w 0x23c26d82fb01aa 0x8f42de824904da 0xb3434984bd0b66 0x13f405e85451566)) (q (w 0xff44fa82cd0a36 0x12c22e80270b7e 0xd64016819500e6 0x2b4c36b40bd818a) (w 0x6bc4d7807d0c0e 0xd6422e8027017a 0xe7c38a87190e06 0x10a4387809f0e3a))) (q (q (w 0x1cc01680c5059a 0x1f6069811f0096 0x239c11e81a304bd 0x1f40b2817f11f6) (w 0x3140168073004e 0x23c2bd8a4a80fb 0x194433e8441060a 0x76c0a886490d1a)) (q (w 0x1a4c4df82ed0562 0x291a05ec39f059a 0xe04303818f0bb6 0x42c08382b10a36) (w 0x9ca069c2cd01e2 0x23406982110932 0x2f409086d700da 0x1c3437f839f007e))))) (q (q (q (q (w 0x1c5438c870f0e3a 0x1f406680c7019e 0x12c22e8027097a 0x27c016819500e6) (w 0x15602a80c506b2 0x12c2148b210e11 0x1b602a802d00e6 0x33c38480bb0e19)) (q (w 0x15403680cd018e 0x10940168073004e 0x2b1c303402d8096 0x97a025c5b90b7e) (w 0x2bb202ac6070966 0x96c0eb818901f2 0x181c2dc85eb135e 0x1d9411186ed024e))) (q (q (w 0x262036cb930f16 0x6640cf816700c6 0xdc315806d00e7 0x12d4349813b0602) (w 0x14bc1668b31096e 0xb42518b9309ba 0x5441387db004e 0x98c000878b00ee)) (q (w 0x264c49b8ad0806f 0x14e429d85830a8a 0x179c2e486070a36 0xdc4158641044a) (w 0x1d9401680270baa 0x43ff878b002a 0x403b82170e6e 0x88c5e58598806f)))) (q (q (q (w 0xc0431580730422 0xb3425a813b0d26 0x2e4c26e855f15ce 0x1b641387db0946) (w 0x12ec15282490195 0xbb40ae811f07f6 0x18b44b982c503ae 0x17242b489930ade)) (q (w 0x1b44158641044a 0x2f4c2ff85fd0e6e 0x175410b803708be 0x1d94013802d0946) (w 0x1ffc3c58077002a 0x5600087130002 0x1dc00a80cd0e25 0x1c439840158002))) (q (q (w 0x1c4c14a84d90376 0x54271815900ee 0x56013802d0002 0xde512804b04b5) (w 0x1e4c5d885fb0975 0xa7c01b404b858a 0x10a422e85d504c6 0xde01680151766)) (q (w 0x3fa036c15f16f9 0x1c3203bc781048a 0x296417e407d91a2 0xb5432b8aef12e2) (w 0x174412281d70bd6 0xb4251878100ee 0x2ac03e4077804e 0x7bc0bc867d0016)))))) (q (q (q (q (q (w 0x27aa03ec709097a 0x17ac303851b0962 0x1840b2807d03ae 0x9140cf819900c6) (w 0x1c7438482250ba2 0x11742c280270946 0x57c03b83590276 0x1865d9802d02ba)) (q (w 0x10a42ea8037144a 0x3c201bc0151766 0x1cc176813b1596 0x1c7401f8225073e) (w 0x1c140d9870d0dfe 0x16145ea82cd0d26 0x17541318003053e 0x31c016842908ba))) (q (q (w 0x545d98037019e 0x2eec025828680e7 0x1744122818b01da 0x175438480610e1a) (w 0x2f5406780c70946 0x10a401b80730b0a 0xb422e80271766 0x542148703002a)) (q (w 0xde00a84290e1e 0x6e2025cbb30029 0x75c4d688750402 0x92412382f90f92) (w 0x2e7c02a40618b66 0x18400a845d07fe 0x2a9c0258157127e 0x128c01b84e302b2)))) (q (q (q (w 0x2cba02ac027005a 0x2544138840516e6 0x192433e808f02ee 0xb3427e82bb0562) (w 0x1c6400e80970dfe 0x12f401f824f032a 0x1c2449f830109c6 0x31c17c89490006)) (q (w 0x564052801f00aa 0x12dc28d893f154e 0x10a427184a302ae 0xb400a80370096) (w 0x542148703004e 0x5600a84290e1e 0x4389401d885a 0x600a8425003a))) (q (q (w 0x1eca00ac1230e85 0x76217800110da 0x1c7a00fc46b0271 0x7448a40278002) (w 0x1c8c00f871c805b 0xde38f862f0c76 0x7600e802d0e0d 0xb63cb842f0e09)) (q (w 0x1f3201fc0010d31 0xfc4328913163a 0x74016882d0e3e 0x171c3f5404b8002) (w 0x244c14c8709048a 0x1c4c38a899b08d6 0x4016804b085e 0x1f32025c01d049e))))) (q (q (q (q (w 0x21941568055932a 0x20ec3ba8123120e 0x43a1885d0f2e 0x186000882d0e3e) (w 0x7421a842f005d 0x7402580610a02 0x1f3458e871e805f 0x20b43cb88651226)) (q (w 0xbc00e863b0c62 0x25e438f404b8002 0x20ec3cb864100aa 0x12c000802f003a) (w 0x10bc01b8712803b 0x76000802f003a 0x4423842f0e2d 0x10bc387401d803a))) (q (q (w 0x74000880b005f 0xde214871e803b 0x742138001003a 0x12e2358448803b) (w 0x1d0c3ba88510fe2 0x401f88650002 0x1d0a01fc0011016 0x2a644f440559212)) (q (w 0x400a88d30b92 0x5402a8864802b 0x442e83c9044a 0x202c416801d007e) (w 0x22da00ac0010f2e 0x179c11283c90246 0x20b43a1800110ca 0x190201fc0010f2e)))) (q (q (q (w 0x442e803f0c16 0xfe00a80011016 0x2804350805702a1 0x48c46e83b90782) (w 0x202c42887f10e86 0x18c400088650f2e 0x44168015007e 0x1c6402586fe802b)) (q (w 0x10d4001863b0e06 0x1c3c31d84e51736 0x10bc389801d085e 0x5431d899b002a) (w 0x1c745c78722807f 0x7401f80150e1e 0x10bc00a401d8e26 0x242437f401d803a))) (q (q (w 0x74217870f0e3a 0x544be8015007e 0x438f8427002b 0x28200ac0150852) (w 0x160a00ec84d0792 0x1434261403f844a 0x162c2a0404b8a1e 0x2a5c3ab84b103d6)) (q (w 0x201202ac4351296 0x107438c401d803a 0x14342624061902e 0x157c4e940738a1e) (w 0x1f6011819880ef 0x632047c16702d5 0x25e26984d100b6 0x128c26d81351715)))))))) (q (q (w 0x276087809c8133 0x27e236854d0c2d 0x28612289fb050d 0x182430385e70c81) (w 0x145402d861c814b 0x2ee227835a8157 0x2f634686c30a59 0x1e92062c4df0971)) (w 0xcb8002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,1491011),(2,59380405968901),(3,1139548152262303761),(4,1031423831812808852),(5,1769950938648330244),(8,119860593524869),(10,1139536063473451095),(11,119860593524871),(13,119860593524883),(14,131954817982561),(15,4685981958111478079561),(19,139104865157207),(22,11275272232),(23,16711745608),(27,16644841592),(28,810742502202318997),(31,62129789829161),(37,7181492294),(40,14647106643980540108804),(41,53330475032593),(42,77380661434361466257318050),(43,69822142816288),(46,31133049948873632766033936),(48,876630),(52,2292174757820739149429401725435933),(54,1062975421308903557),(55,311994441502579288907440308268),(57,7181492262),(59,74357830281905344760897734),(62,216195324652363781),(64,313080715180081920597080500675855549800514),(71,2150098843603716459575852614696964),(74,9076838520244908998791),(75,609138438975003871658447847592),(76,609138438938101360918879723692),(77,508963386433019940),(78,28110477001282298086301704),(79,572019281593229374),(80,614092615434041922302591926392),(82,9335169525961855860956),(85,1148550411634647175),(86,990907379897245849),(89,9445881521099398504670),(92,7748447747163028619411),(93,1010196854899879905402200621122),(94,307042076882518952194490089516),(95,15101132872),(96,16107970672),(97,815235105438187654),(98,9187519006130528878756),(101,1139528365549494324),(107,4058747614811174461495),(126,436899197472735261),(130,56630687752199),(136,574474000741979680196495859848),(139,56631426015279),(140,1121527164602982497),(150,6678482547142590365841),(152,9408961009155191931064),(160,3800452665382795665449),(168,222108462727197),(176,563003286044237904),(177,77078356174455570743861416),(180,14905478176593018093597),(185,508960089374457885),(198,819750800968704134),(201,62128782958640),(211,2292174755704676234238832385720349),(219,8560118009301034123397),(225,572025879535558743),(230,436891499951816712),(232,563003284902903825),(234,307041169708493860410606764060),(235,102266259734690),(238,62129789599789),(249,56628540219439),(258,74357461319992925010387087),(278,8892168410377017901201),(293,55616491349509745386070151),(306,9076883578784056991945),(314,454889953395261445),(318,855785096552431766),(322,982950687764386498554651525143),(332,136901613240372),(336,508963389520404559),(337,3959873574),(340,1108009767241474203),(360,16643981398),(366,9445881516149313994914),(369,53332488618013),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,574474000446768720773330813060),(387,262470492037476336092465086468),(389,9335097462319832735945),(392,8560320698774204096645),(396,1026932878649892996),(399,508963389319012425),(409,74357129229057803783684231),(412,4665484109443757495728421985124487),(413,963883583378350214),(422,66498668616648501276983430),(423,9187518997881305768086),(428,67),(429,15053020595190753755202),(431,923326993851793540),(434,932334193106534532),(437,986377388634980484),(439,65894242622850078675615876),(442,418877101442646084),(451,140754468577477),(471,10201341985),(479,436900846203306001),(494,17614238573116594006839822205619388460),(503,9076816018191838306482),(519,4685936917166730846270),(521,52232104517700),(536,9408663735840623763606),(537,1148554809681158351),(538,1153058409375260853),(571,9445881522748665897143),(572,572013782222954537),(578,7584178217),(590,40134926172177),(594,15436906723),(618,1071984270166769830),(636,74357498236005667501957255),(644,1135008823070654518),(650,1148550411634647238),(651,51682885427219),(660,563005485335814217),(673,1135039063399170220),(679,616563963369094323335022846103),(682,13503584177088541540398),(684,13503584177088541343790),(685,13503584176538181550126),(690,436891499951816733),(695,1148555360443424943),(697,1144046262788145326),(707,14905446623357140467741),(721,463922444504735782),(733,124809335308436),(748,1153058409375260841),(751,68726725247067),(754,7932955736241568268438),(761,1144052860663316666),(782,1148550411634647206),(788,1153061708313116862),(796,2656412220204165152772),(804,1769972931565568044),(805,828762948898160788),(806,1787965337157812228),(807,8855464086055177527368),(808,1823994134176776196),(810,1245309),(815,3318025),(816,3350793),(819,1085497268072390852),(823,3252503),(828,4990062091780815740251610734182534),(834,14352044320389790793794),(835,1783483730447679532),(838,1842030525603495980),(840,37480611379034499618013212),(848,14942340130748496445506),(849,14610298737421724516418),(851,3318109),(852,3318111),(853,463918595744276548),(861,1134987379439861884),(872,963850593599782998),(877,1139547059999326328),(882,9335174032860353724600),(890,571996610207115187458072174742),(896,1031445275041407124),(902,83572682702980),(909,1148522920622260386),(919,8523224525002509721750),(920,1008886589873487968),(927,77380661402821424854696098),(936,138003474841748),(938,77075810226508334890238102),(939,140204713124045),(940,810728206269186100),(943,8781695141208258961583),(945,1121500773102297223),(949,9224493560170953719986),(951,17047298174),(952,76473745654669071571763384),(953,8892375605650314944687),(957,8892371076208741654664),(962,2064437),(976,1117012568181407864),(989,8560329705973257527462),(1002,8560329705973257527465),(1003,1031424932129874068),(1004,1031425481885687956),(1006,138001058799764),(1008,1134991228871409788),(1010,563012082606874641),(1011,9076838537839242788999),(1017,1116972980930379896),(1036,1819512527802261548),(1044,55617266090229096805867612),(1057,1135026966690889852),(1077,62129655382057),(1078,16643981365),(1079,69827377741886),(1082,1071984270166614182),(1087,34088551882774),(1088,1153061709319905485),(1089,84122774044758),(1090,563012082606932016),(1092,60480052568134),(1093,983112),(1095,311992929939422362203222278210),(1096,140754603188444),(1103,1031424932129742981),(1107,140200551743650),(1109,69827176415287),(1111,84122639171612),(1112,135802035544212),(1114,30240126828564),(1115,76473781971622239651889184),(1118,1116976830227611700),(1121,262470492037476332793191841836),(1123,12349513875),(1124,896315842521899142),(1130,101167352160404),(1134,572010484829126688),(1135,8781695141206178586793),(1138,1148557009912398008),(1139,828761848916811924),(1141,69825498669118),(1142,11275313192),(1145,572010484828921878),(1146,7932928714643804045462),(1148,631425893485965109306351435924),(1149,69822679760934),(1150,127008962584740),(1152,391858252457369607),(1154,508960090515644448),(1155,4685981954812271992864),(1157,631425591586668718407550746814),(1160,140204713058533),(1161,4685936918815998140457),(1162,1245237),(1163,53332622778385),(1165,34088551882790),(1171,684615869347266592),(1172,833265998501306502),(1174,1148555905367113890),(1175,9297920205609078169724),(1176,62125158744072),(1179,1148555359436914863),(1180,1153061707239112815),(1181,101167352160420),(1182,88520953921552),(1191,9408979025202901713068),(1194,1148553160883396798),(1195,105015642783906),(1199,391851654179504150),(1200,1044961022799282309),(1204,121502545084448),(1206,436900845800652817),(1208,1126035161940942995),(1209,1148553160883421371),(1212,140200014946457),(1214,16711942240),(1215,8892267488468502978696),(1217,9187519006128850985095),(1218,631419243840446821342454792354),(1220,1026923531727184040),(1221,609126650177158998776142250116),(1223,1144046262788087982),(1226,3800484190580187258921),(1228,100617461989529),(1230,69827377872990),(1231,463922444773285961),(1232,101167217918105),(1236,101167217582213),(1239,9261310487120478986302),(1243,436889300593090577),(1244,8523224525002509566087),(1245,495452589698654246),(1246,8449437547608159715461),(1247,62126098341920),(1254,119860593524888),(1255,563012082741321796),(1256,8892375604550803497161),(1258,69827377872958),(1259,12214837302),(1262,101167217918085),(1264,508960089106317320),(1273,123314603042287727034376258),(1280,572010485097168925),(1282,66496380738436621734060102),(1288,1842034377115516977),(1289,463924642386993193),(1292,69822679752751),(1298,9150400304462475493524),(1302,9408979023553701462238),(1308,463926291117498400),(1309,59380540940324),(1310,463924644199129120),(1312,17614238568165740544017971682778382365),(1321,120960709066900),(1322,572024229395554336),(1330,8523251547150365376678),(1331,140204713058477),(1332,8892262985418631422092),(1333,140204713058524),(1335,277332120402588641210264829996),(1339,981902380337037398),(1340,628947897750361596845895303334),(1341,2576128491365168170659189658861612),(1343,563017029805285453),(1347,121502545199136),(1348,563003286043754525),(1350,122408425186410819356295234),(1352,69827243204646),(1353,436900846203641888),(1354,12913288357382778961998),(1357,77078245480477032680317118),(1359,1153058409308160169),(1362,609136625549358428175966994566),(1364,1144052860663341242),(1365,74357830281905344559308966),(1367,14362320982),(1370,1126035161941237938),(1376,7674638256168252850309),(1382,62129655373872),(1383,563012083211083824),(1387,130298906689604),(1389,1139548160047939757),(1390,120960977502356),(1392,8892375604550803300525),(1393,636378257774015576790543966358),(1394,1153058409979633848),(1396,9445854497302611009720),(1397,1121526065091354820),(1398,450660955346235410771977764998),(1400,1153058409308528824),(1401,47832447107091),(1402,125908712800453),(1403,74355727132375418844422291),(1407,572025878663061559),(1408,591805162288193768964094181528),(1415,99516138307731),(1418,8449626711987856973988),(1419,13503584176538181550119),(1421,76473782543651419736080556),(1422,12282405017),(1426,68725987065885),(1432,9335097462319832539309),(1434,16711860310),(1435,2039894),(1436,983126),(1437,16712073328),(1441,75264524646590472950612022),(1442,71939646596753318401589398),(1444,9298059812248247607377),(1447,508967237542551600),(1450,436896997912944708),(1454,119687567288493311217205314),(1455,79792683087193140900184068),(1459,512560070679870683213390626860),(1464,463901001410486280),(1467,14905478176593488027680),(1468,9408884439714383716527),(1471,53332622835741),(1480,7379382238756970700848),(1483,8191286718314249896081),(1485,1474712),(1489,1747451636101980164),(1493,51683154124822),(1498,80273342496821),(1499,7674566190327542120583),(1506,4989943235330579381096770515427401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2738947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e381842f0ee9 0xafc3a788af04bd 0x35609981370572 0x1de2078c37b06e9) (w 0x10743b0800101aa 0x3fe1128ace81ab 0x34e06980d50e05 0x177a06ac31d0819)) (q (w 0x10744e64103889e 0x34c1b5836506be 0x13441038572820f 0x10bc386410989ae) (w 0xf24232848c8217 0xff42148460821b 0xbe45da8759019a 0x1fcc000870d05fa))) (q (q (w 0xd940838a770216 0x42e069836b06be 0xcc42e0844b0035 0x57c512410f8946) (w 0xfb415441138fae 0x255c050411d961e 0x57c3f9818b0eea 0x47e2f68ab48143)) (q (w 0x4a606e80e50da1 0x45e25081171471 0x2194095c42f0e45 0x4ce23486a0825f) (w 0x2d3a03bc33100ed 0xf640514135844a 0x14c425a41378122 0x4f620e87228273)))) (q (q (q (w 0x208400082bf10cd 0x4be3a3812f027a 0xb8a062c4a30189 0x10bc383413d88ae) (w 0x23e120808e827f 0x24a20a1c21d0b11 0x16e26884d300b6 0xcea03bc5cf00ed)) (q (w 0x28b20a2c5150156 0x51e2b1847d0b96 0x2eda03bc4dd00ed 0x18c4440414980d6) (w 0x5362c880a88297 0x174c12680eb0505 0x5660ed82ec82a7 0xcca0b3c31714a5))) (q (q (w 0xb3402940ef81de 0x5be105857282d7 0x2a6a040c4bd0101 0x1d120b8c33b0756) (w 0xcbc27c41758246 0x99442141778ba2 0xff41c68543088a 0x31c4b884b502ba)) (q (w 0x174418688fd07da 0x128c0bb83110d76 0x9e405c417989c2 0xa1a05cc24504b6) (w 0x61c3af817b8416 0x274419d41858ba2 0xeb44c780eb0036 0x4c3dd84d3050e))))) (q (q (q (q (w 0x170449682a70be2 0x1744251824507da 0x6260e581cf0032 0xaa40c480c70171) (w 0x2e625185d107da 0x75c0ae80c704bd 0x2e400c8245030e 0x12dc299816e8313)) (q (w 0x17040eb82570c42 0x2d40c282870506 0x2e400c82450162 0x62426987bb075a) (w 0x97a058c5d10946 0x17a400d40b582ba 0x2aa41a6418f8616 0x2dc19d85c1031e))) (q (q (w 0x75c5bc818501d6 0x134c1d680b1016a 0x6405c81890f76 0x91425185d10026) (w 0x2bd409c80168027 0xa1c15385c107d6 0x914267833b00b2 0x128c3b98ae103ae)) (q (w 0x662af85d101a6 0xbf437a828b0e19 0x2c60c584a302be 0x2de25c896105f1) (w 0x2c413c89a10e19 0x135c0c580b702be 0x2b8412280130032 0x662e880d30946)))) (q (q (q (w 0x62c17d815f016d 0x4c25184d309a2 0x42a058c5d101a6 0x4e605b80b982be) (w 0x57405a83f50971 0x263c310871b0b82 0x1eec02c8185050e 0x91425181390316)) (q (w 0x2c42e880d30026 0x10940e187308273 0x1b4425a852f02f2 0x5dc188830d025e) (w 0x151409c80190aba 0x6600984a30162 0x4c05b815f020d 0x1c0a009c4a30032))) (q (q (w 0x4e00c8013083a 0x4c2e8833709f1 0x17ca009c4a30032 0xa9c29e85390e36) (w 0x2bdc4c5401986c2 0x2c6122889f0516 0xa1c02c80e905f5 0x9140af815d12ae)) (q (w 0x2de32a872080b3 0x132c05881398002 0x1c7c2e8801301a6 0x132c2e880b109be) (w 0x2c4388801301a6 0x4c06984cb0ba2 0x16602c84ba8163 0x1b4222838d0021)))))) (q (q (q (q (q (w 0x6402c416782ce 0x2c3c2f2810f0626 0x17040b382fb01d6 0xcdc19883e91192) (w 0x128c2e884cb0162 0x6600980d3048a 0xff422f84810be5 0x16622583e90626)) (q (w 0x112c02c847f0035 0x3ac587811d082a 0x9141f485c10032 0x97a02cc5d10946) (w 0x187c0b740b182be 0x105426d85e50762 0x43e2e880f30316 0x162058c0cf0161))) (q (q (w 0x43c0588107018e 0x128c2e883e90b82 0x6400984dd048a 0x2640c3817a80b3) (w 0x34c12285d103ae 0x47405a80b18032 0x128c2e880c7048a 0x17bc4c2410781d2)) (q (w 0x47612280b4821f 0xff408980ed05f1 0x41c06980b11552 0x174425182450b82) (w 0xd920b3c01309be 0x97c143815f01da 0x59c0e782a70ae6 0x137406984db021e)))) (q (q (q (w 0x170408380190026 0x43e2e884a3048a 0x43c0c580b904bd 0xa2c1228107023a) (w 0x29dc22f83fc8173 0x2640eb856d15ea 0x17a42f580b50002 0x16400c80d30172)) (q (w 0x174425182450b82 0x474050825e8133 0x41c00984df0132 0x91412d85d1048a) (w 0x57c07682fc8133 0x34c12280b104be 0x252050c099020e 0x24c438e40958ba2))) (q (q (w 0x174414381650e0a 0x57c1c8803d00be 0x25417e806d09c6 0x34c04c8107048a) (w 0x4c18984a309ba 0x2e60ae8b14816b 0x43e2b9871b0129 0x9142e8818b09b6)) (q (w 0x6400984dd01a6 0x2e405081cf06ba 0x1c72050c4a30626 0x136c2a28705007e) (w 0x146c4ab80b504f2 0xbf444f806d137a 0x9142e880990142 0x4c26e80d309c6))))) (q (q (q (q (w 0xc4c05c81070032 0x73c087403f8946 0x2c204cc0d3048a 0x62c26d809901da) (w 0x174401f80cf06be 0x6400984dd01a6 0xc4c05c835d020e 0x47c00b403f8946)) (q (w 0xb1404a40998ad2 0x1c8c000872113aa 0x4c26f871f0e22 0x136c04c854500b2) (w 0x91401f80190316 0x26e200cc5d10946 0x91400c828b01ca 0x33c44f81128033))) (q (q (w 0x4c26f80190216 0x2bd425a4013820e 0xfe06380c28033 0x10e022804312bd) (w 0x2672022c0df0495 0x4a202cc86f03f6 0x33401f409581ce 0x2663188476807f)) (q (w 0x2f202ac62f00a9 0x143453740a18a16 0x2d6069871a8163 0x16d449681fd09a5) (w 0x4408540b98b92 0x210c4b48adc817b 0x10a41db83db105e 0x1bec09380a914d2)))) (q (q (q (w 0x844112822310be 0x16f40b889848187 0x22c44c488670b72 0xbb447982c51342) (w 0x664417816d1092 0x49c5768429085a 0x4ec131800d0ef2 0x57c40f80c302b6)) (q (w 0x3243cc803b006a 0x194216880c8077 0x38c01d4065833e 0x32409380fb01a2) (w 0x1bec11180648077 0x1ed409d87990076 0x10a40ba882e8077 0x32412782610076))) (q (q (w 0x11540d3403b9352 0x241424a846908ca 0x1f3a032c1230792 0x2154417806511aa) (w 0x203442f82950fea 0x982061c42d0852 0x32614a87e102aa 0x204424877b11cd)) (q (w 0x1154249846b08d2 0x20bc5a4849508a2 0x20342bb87f50852 0x10b406187d9107a) (w 0x4b437d8121052a 0x24ba061c7450192 0x30e14a80c3118e 0x2d24111809d0929))))))) (q (q (q (q (q (q (w 0x1e6435d806b0df6 0x1d1406188c70246 0x104021405f80be 0x1c041a680388083) (w 0x10e214882e8073 0x124c21d84550265 0x3f4461409d892a 0xac404e82130772)) (q (w 0xaec2c3856505da 0x2154064c7450246 0x107440f85090fea 0x1e64216880d0086) (w 0x86c5b840e3852a 0x1b14005864900c6 0x18a432185770ab2 0x168c57985450742))) (q (q (w 0xc840b6810501ae 0x219c2e4884901af 0xb1416682cb058e 0x121c3fa885501c6) (w 0x10c284841d103e 0xa543cc842d101a 0x121c06b40e7885e 0xb1c16582cd058a)) (q (w 0x26dc04886fa81af 0x3b61b883031086 0x145c328826904e9 0xf9423289010812) (w 0xee418e83a4820f 0x3b408388c308d2 0x157404b84dd107a 0x1e643fa885f0aaa)))) (q (q (q (w 0x1b34424808b10ce 0x24e2045c8550d1a 0x22c2bb8b4f0c86 0x17b42da82c70596) (w 0x242c49681d91032 0x219c16284871092 0x22e42a8779059a 0x2442ae818d0cf1)) (q (w 0x89437d885f011a 0x16d4102808b0446 0x219c06b88491216 0x215416282cd0236) (w 0x203440f84870fea 0x215407380c90f32 0x3dc07a828b0fea 0x10c20e881f0a12))) (q (q (w 0xa543cc842d101a 0x1144461408b885e 0x27415d848f0772 0xdc43a281230b0e) (w 0x219c241847b1086 0x38c16682cb058e 0xa543cc808b08c6 0x10c3fa88550a12)) (q (w 0x107440f842d101a 0x2740938b488117 0x1f8402f858701f6 0x30c09187990076) (w 0x3343fa88550e8a 0x22c20e881f085a 0x2c743e7403b8086 0x49c022403b8076))))) (q (q (q (q (w 0x11612288f48087 0x27ca02cc46b00b1 0x8b202fc51d0206 0x169c509408b8466) (w 0x21bc1628bc4812f 0x30e2f38642813b 0x107406582bf0f69 0x1c1c395813f0f66)) (q (w 0x114c53f848c8193 0x94015819e8197 0x35e2928142804b 0x38e1de84690919) (w 0xb340b68a910c25 0x128c26e8ae081cf 0x3d600087fc81db 0x23a07bc7dd0191))) (q (q (w 0xb0437f408f8486 0x43e000885c820f 0x42a089c00110bd 0x322075c0f301d6) (w 0xec390411b963a 0x47e0008814823b 0x204a090c0011021 0x10bc38441298002)) (q (w 0x4ce2178720825b 0x2e6a09fc54f069d 0x4e096842f0026 0x1daa0a1c42712f9) (w 0x4fa0aec5f10886 0x4fe2de87d50822 0x1714571861b04fe 0x13ac2ec81830522)))) (q (q (q (w 0x9fc09f827c82cb 0x13ac0c182910b8a 0xfe40f18b1a827f 0x18fc5cd88e704b2) (w 0xd742ec8291084e 0x1f542de85b502de 0x59409f820b131e 0x59e27580130856)) (q (w 0x6dc0de804d05fd 0x1cbc0c180d302ce 0x82c4c787d50b7a 0x13ac2158165027e) (w 0x16f439780e10522 0x594105898f0faa 0x10ac09f84eb0522 0xc412d8b9a809b))) (q (q (w 0x34c07481111316 0xa44215813f01c2 0x2d1443a85c509d6 0xa440c1804d11be) (w 0xc6217870909d6 0x2cda026c2bd0d19 0x4c0188785002a 0x241c39140e18856)) (q (w 0x10bc1d7842b0e1e 0x2c7432a40e9966e 0x3240748163023a 0x4b4018801301c2) (w 0x4e213897d1676 0x2e6a018cb250e59 0x2b9414984e5086a 0x4ca070c12d0026)))))) (q (q (q (q (q (w 0x3a600980e10c76 0x11ac592842f0dfd 0x4ac0748143166e 0x4e00980e10c6a) (w 0x2a22070c4651755 0x4aa074c6ff075e 0x47431783af11ba 0x106c38883c90caa)) (q (w 0x1c4c54f842b0e1e 0x11ac0744111884e 0x18d4372812b023a 0x2a7c2e281110e3a) (w 0x1c4c275841b0e22 0x2e6a074cb9b084e 0x3a2088c29b052e 0x9c2074c111085e))) (q (q (w 0x98c001826d011e 0xf2409e86fe811f 0x4b61128b908223 0x1952099c1270291) (w 0x2c3c064413d885e 0x33606680c8827f 0x1d5c123815d1399 0xa74598860503ae)) (q (w 0x179c31788e50ad6 0x128c26f81190866 0x98c21787150e42 0x34c0a180e90026) (w 0xfdc0624149827a 0xa741f8876b04a6 0x4c0748af104c6 0x57609e87210c0a)))) (q (q (q (w 0x5742f485eb1601 0x2cc40a1811901a6 0x4c1318af1053a 0x137c09e872101d2) (w 0xe1c575415d8946 0x4f4390815d0a72 0xd8429c801882bb 0x1c8426f84a306ba)) (q (w 0x116c3034163827a 0xc3409641658bd2 0x4642a280e90e0a 0x57431d871d0286) (w 0xe20b3c13d0e42 0x4d4387898307d6 0x17141b385730212 0x1c7426f84a301a6))) (q (q (w 0x151407487050c76 0x17fc06281430232 0x59c575853b02ba 0x4b201cc13d0e42) (w 0x29e4552804f06a2 0x27342b683ad0752 0x1c740b181670072 0x4642a2815d0c76)) (q (w 0x1c5439084a309be 0x50c13185c50e0a 0x4c0a4813d01d2 0x5459c4013885e) (w 0x3a42ea842f0e42 0x10ac00984a7027a 0x46008836e8027 0x22201cc8ed0f31))))) (q (q (q (q (w 0x13e05380a303ca 0x6e00d80170179 0x42044c46502c1 0x117c00d4011802e) (w 0x1a145d1401788b6 0x2f614b80c88147 0x1c12062c08b1581 0x277406440e9883a)) (q (w 0x46612480c88213 0x2152096c44f091d 0x56c06441358002 0x50e0a780c8827b) (w 0x3220a4c25d0191 0x97c064414f851a 0x57613080c882b7 0x322063c0c70191))) (q (q (w 0xa5406440cf819e 0x5560aa80c882c3 0x3220b1c2890191 0x91406441678516) (w 0x5d612380c882df 0x3220abc1570191 0x24ec064415f82be 0x5e646a80c882ef)) (q (w 0x3220bdc9790191 0x1d8c064418584b6 0x2600480c8830f 0x3220c4c64b0191) (w 0x20a4064418b8862 0x64647c80c8831f 0x3220cbc8b10191 0x154064406d80da)))) (q (q (q (w 0x6664d080c880ab 0x322056c0ad0191 0xfc064419b918e 0x11602280c8807f) (w 0x32201dc03b0191 0x474064419f9332 0x32607680c8823b 0x172431680c30c51)) (q (w 0x17bc0ba85c08187 0x136159804c81db 0x25e0b6809704d5 0x20720d0c1230e69) (w 0x127437541a3966e 0x1b4421680430ffa 0x5740cd813b02be 0x243c4415f819a))) (q (q (w 0x362004c0cd02be 0x23ec13880490486 0x2c4337816d012e 0x2902024c2cd0d0e) (w 0xfac00840b188a2 0xafc39b401187da 0x696000872082bf 0x6a60008aff0e41)) (q (w 0x229a0d5c42d0e21 0x41c39041ad81a6 0x6be21680b6820f 0x193424981d116b9) (w 0x6ce216871e8363 0x4b201cc0010071 0x3a43c4412d88ce 0x1602016c02d0072)))))))) (q (q (q (q (q (q (q (w 0x11c43f40398776 0x28640a840479236 0x167c56b860681d3 0x9c38841b58bb6) (w 0x52013c4270852 0x222a00ac07900f6 0x49c5cb40798baa 0x49e0df802c80f7)) (q (w 0xb20abc1570059 0xebc389407180e2 0x105c09c8710836f 0x6ee00087348373) (w 0x6e608d81b9036d 0x6e438f8427036d 0x43df41b98236 0x29540968a7a837f))) (q (q (w 0x1be286806e825b 0xc1a007c00f0189 0x4c06140c585e2 0x70627d802c8187) (w 0xb20e2c2310059 0x13d401641438286 0x726279802c838f 0xb20e5c4e90059)) (q (w 0x1fc01641cf8456 0x5560aa802c80ff 0xb20b1c1630059 0x5fc016417d82fa) (w 0x60e0c1802c82ff 0xb20c0c1810059 0x2f4016416182c2 0xb60de802c817b)))) (q (q (q (w 0x14020c6c1950319 0x55c25c4195832a 0x74e101818c837b 0x4c20dec1c90379) (w 0x15ac06141318b86 0x4c42041c985c2 0x152401c41db90a2 0x39406e810a8073)) (q (w 0x37c06d810a81bb 0x3960aa819e81b7 0x622093c1c5024d 0xae408d418982ae) (w 0x4840af882e833f 0x10bc41683ff0243 0x10bc090882c82bf 0xac01488b48243))) (q (q (w 0x16342c986248053 0x55c0b0815c838b 0x7040984157819a 0x1dc0b280188263) (w 0x59629784a309ba 0x2aaa0efc41d0e25 0x5da0f0c1cb02fe 0x5540a441e38286)) (q (w 0x604079804483cb 0x58c0f140f382c6 0x79e508835a83c7 0x284461839b1111) (w 0x15142c081dd06fe 0xb1416382cb0c5a 0x10ec23182630006 0x7760b080088143))))) (q (q (q (q (w 0x278401180211169 0x42407540218052 0x5bc0b181e30eaa 0x49e0a181268053) (w 0x6a07ec12301f9 0x48438941e988f6 0x73c0bf802c83d7 0x11a4249402d8396)) (q (w 0x3f40b981a7077a 0x5d41f740fd8246 0x21ac1be8b5c82ff 0x19341e481410d56) (w 0x2dc457980230c72 0x8940b681050136 0x4941e781b0839f 0x2dc40e78af30046))) (q (q (w 0x8940b681050136 0x1f603e819c8047 0x74a04dc2690509 0xefa082c61d0156) (w 0x26c07086a108d2 0xacc16588190d0e 0xaf4111805303a2 0x73422c4053824a)) (q (w 0xadc32f86a700ce 0x1c5c050804716ee 0x179c00380210bea 0xf2424a89050876) (w 0x7438e81b70b96 0x1074384870f0e26 0x11e20e87088043 0x1a4407884c10545)))) (q (q (q (w 0xe42c0806903aa 0xbb410c80a50a36 0x113421d80a102b2 0x17d42ea8905092a) (w 0x840db83c90bce 0x1c7400e80030b96 0x8620e87090e2e 0x1c840db83c9124d)) (q (w 0x8620e871d0042 0x1c3a01cc1f302a1 0x10640ef841d0042 0x19e20e89148043) (w 0x8601080d30052 0x51c535845b0035 0x107408340298296 0x58c0f240698052))) (q (q (w 0x8204dc0eb02de 0x104c4474021882e 0x12540b983010876 0x6dc37f8a53120a) (w 0x1c641e487e7007e 0x5c389870f0e3a 0x172c30583ff083a 0x19c010841907d2)) (q (w 0x107432a40a18006 0x284075c11d01c3 0x50c0ad40a180ce 0x8f407788a7007e) (w 0x105416280d104da 0x2842b483310186 0xfa42e5841d0e12 0x28606980670042)))))) (q (q (q (q (q (w 0x26a077c2bf0e65 0x54c022810b019e 0x1160c1816301e6 0x19c02284170141) (w 0x3ac03480218042 0x1c72010c0210052 0x6dc45b4045883a 0x107438e83c9044a)) (q (w 0x84033811d0bce 0x84014811c8043 0x1074387402180ce 0x77c07084190042) (w 0x1c3a010c481082e 0x25b437c40298832 0x241442e40679016 0x51c36d8a6a80d3))) (q (q (w 0x28606981d68137 0x1cfa070c0d31259 0x34c0c840eb81a6 0x41e069895681e3) (w 0x2e202ac0d300a9 0x34c04540b981a6 0x34e06982dc8117 0x72446181d901d5)) (q (w 0x1724243846308d2 0x13e048804e81d7 0x23a043c0870151 0xdc416405180a2) (w 0x2ba42d78770806f 0x21b42178914811f 0x11942348080828f 0x47e08f884882a7)))) (q (q (q (w 0x4320acc1bb0e89 0x843e8410d889e 0x70c41341738f7e 0x843a341918a1a) (w 0x204401088308363 0x205c01088588377 0x6c60d887348387 0x1a820dfc1bf0f9d)) (q (w 0x15945008a8d1526 0x105c38941cd8246 0x20fc0108812839f 0x206c010886083a7) (w 0x4d609a881683ab 0x203a0ebc08d0215 0x2ea0ecc7fd0042 0x10a409040bb88a6))) (q (q (w 0x796214815e8243 0x20820f6c2bf0361 0x5640a341f1883a 0xae448a82b7083a) (w 0x56654a8494828f 0x19b410d807d0015 0x90405780d90092 0x154c47d8271064a)) (q (w 0x39c2a8816d08f2 0x1ea005c2cd06b2 0x6405084630406 0x17a42f589af1156) (w 0x220c1fb86070bb6 0x128c064866700da 0x1bac005811f09ba 0x6fc09a82cd02d6))))) (q (q (q (q (w 0x59c29781210aee 0x77421680f50012 0x51c20e803b0002 0x6448888208033) (w 0x51c20e803b0002 0xb340d082ec8033 0x10ec0c984748093 0x161c48284950d52)) (q (w 0xf2402487350246 0x440d822501ea 0x6fc00c81210093 0x4d40ee800902ce) (w 0x1074216803b0002 0x51c0ab4009828e 0x1b60918a868033 0x114415d82b116cd))) (q (q (w 0x123c3d080a108aa 0x1b430385e90bd6 0x199c18987430246 0x11ac1ac88470192) (w 0x6448981db0a5e 0x46c3e6407b828e 0x1ee0a3842f00f6 0x21741e48b7f0e85)) (q (w 0x1ec235842d1016 0x2444432407b885e 0x2c203ec07b085e 0x48c24a82bb0562) (w 0x2d3c2a4854b0e86 0xf24112885106b2 0x2174216880b0032 0x15a400840af80fa)))) (q (q (q (w 0x6b405080c301da 0x7240528adb0a72 0x179c243806908c6 0x25a40a385c90946) (w 0x2bc42387430246 0x202c42e88650792 0x68c03e807b085a 0x10740048121085e)) (q (w 0x5fa004c1470076 0x6f457a80a1028e 0x128c064807703c2 0x1c82008c1470b9e) (w 0xe4176403b8012 0x1bfc16681b7039a 0x105c00887130e2e 0x84391871906b2))) (q (q (w 0x438884190e1e 0x6dc2b281a68023 0x1c4c04f88eb0dfe 0xb3438e871906b2) (w 0x438880210e46 0xe60008711082e 0x1c4420c870f0022 0x46004803b0002)) (q (w 0x58c079803f0311 0x2438880110e12 0x460a3803b0002 0x1c5a014c0090051) (w 0x42bb81650016 0xe401087230e32 0x1bfc0e681508017 0xd640dc80570073))))))) (q (q (q (q (q (q (w 0x1c2401087230e32 0xa401d81470016 0x240e780090022 0xec00080090e22) (w 0x461ff8b390017 0xa600580090e3d 0x71c05e863b011d 0x7c03c4069828e)) (q (w 0x7ac39180690e3a 0x2f40e3842711ca 0x1a60a380130e2e 0x23c0f589130531) (w 0x1c5c31d84ef084e 0x1a60a380690026 0x7e38b801f1115 0x2c034871d0026))) (q (q (w 0x109c0f58009166a 0x1a6008803b0052 0xf2424a844d1121 0xebc488871d1116) (w 0x7ac03487230c5e 0x109c008800b0012 0x1954004c03b0052 0x4657f80088017)) (q (w 0x2aba014c4290ca9 0x79201dc009083a 0x46005803b0022 0x2201dc42d01dd) (w 0xec004406983da 0x156402686cc80ef 0x26ec23480970596 0x5b40a0832100e6)))) (q (q (q (w 0x13602680ba80e7 0x7bc2cc851b0bf2 0x5c40c685db0172 0x17242ae8393074e) (w 0x145430e80ab020a 0x13740648003028a 0x1cec3a3873d028e 0x10b413182bf00e6)) (q (w 0x15dc004806907fe 0x18c40c805080f7 0x2d544f086a30d42 0x2812028c2630006) (w 0x11a4071831d089a 0x148c02880250146 0xf2408680d710d6 0x129c15f8741044a))) (q (q (w 0x7406682630006 0x1a4216807700f6 0x51c00480110032 0x46008806903ca) (w 0x2400cc2bf0e85 0x522008c00b0022 0x760a38119018e 0x275a031c1470235)) (q (w 0x2a004c0090022 0x1d02004c00900c6 0x10bc0054011857e 0x51c09e40098012) (w 0x1a60a381488017 0x57203bc14702b5 0x51c067407b828e 0x23e0a3811880fb))))) (q (q (q (q (w 0x5d204bc14702dd 0x51c45e409f828e 0x2ae0a38176814b 0xa62057c14702f1) (w 0x51c0bd40b1828e 0x2ee0a381848173 0x61a061c14701ed 0x51c08440c7828e)) (q (w 0x33e0a3813e8193 0x63a06cc1470315 0x51c07840e7828e 0x3be0a3819681db) (w 0x66202ac14700a9 0x51c05640f1828e 0x3de0a3819a815b 0x47201fc147007d))) (q (q (w 0x51c0664105828e 0x4260a38166819b 0x2f208cc147029d 0x51c0b040bd828e) (w 0x4760a381548237 0x58a08fc1470371 0x51c0a1413d828e 0x5060a381e2827f)) (q (w 0x3ca093c147024d 0x51c07240f3828e 0x1de09d807681cb 0x20b2047c08f0215) (w 0x4ee389815f0376 0x3a60e680e905d9 0x1c6416686ff075e 0xc20e84190e1e)))) (q (q (q (w 0x48c0744047808e 0x10b43fe8735059a 0x11c3df8711102e 0x77c40840478006) (w 0x3240854047808e 0xfc05740c981ee 0x1c3a074c13d01e6 0x15c1ac84190072)) (q (w 0x184074811f00c6 0x1f408e80688073 0xe601c804680af 0x41c13e81810191) (w 0x18609e80970282 0x11c01c80630e21 0xe403187128073 0x47403d4039808e))) (q (q (w 0x11e07b810b00fa 0x1a608d81a90e3d 0xb34216840f1015 0x1c7c01c846b0002) (w 0x1f601c81050002 0x1f4079caff0071 0x28404f80f080fb 0x3de0e5802d024e)) (q (w 0x3dc00a807f00cd 0x43a188470246 0xe4034807d08d6 0x414000871f0012) (w 0xe4082810f0072 0x4082401581e6 0x39406e806080cf 0xe4033871f0f9a)))))) (q (q (q (q (q (w 0x2bc3964061802a 0x46c2358b25019a 0x5401c80610caa 0x4f40c08046802b) (w 0x222c207871680c3 0x4c235842f059a 0x19e00a80390baa 0x2f40e0842f1685)) (q (w 0x1a600a80671676 0x1f60048b250e71 0x2c94399809d0e75 0xc404b85c700fa) (w 0x2f4009846b0856 0xb14207407d8072 0x1f400a407f978a 0x1da00ac06700d2))) (q (q (w 0x146c05684ab0b7e 0x167c0da86070602 0x1d0c03688ab0bb6 0x4052883b08d6) (w 0x1f32033c0090072 0x438f806700c6 0x4b2033c039020a 0x17740658059057a)) (q (w 0x47c018405988d6 0x11ac57f819100b2 0xc603383590072 0x1c2404b85c700fd) (w 0x1c5438b89130162 0x11ac215802f085e 0xc400980150072 0x69438f40158012)))) (q (q (q (w 0x1660df87cc805f 0x1ea033c11310b9 0x4a441e4069827e 0x1f0a036c0091076) (w 0x1de0048715033e 0x1754009842f003d 0x5601880150072 0x5401c83ff03d5)) (q (w 0x206a00fc429002b 0x4843884031808a 0x5401cc487082e 0x11400f8138808b) (w 0x11400f871e808b 0x32200ac015084e 0x7e08c8097018e 0x11605e811b0e3d))) (q (q (w 0x8403682bf0e71 0x54004883b107e 0x1c44010872280db 0x5408d804500fb) (w 0x217404d886480ff 0x7a204dc0150346 0x2084076814b0906 0x27600a841d019a)) (q (w 0x56203ec01500f9 0x7641e48905063e 0x48c0b486a9085a 0x10a404e813b03aa) (w 0x5cc0e181b100fa 0x5403f806d0942 0x15bc19c409d85a2 0x4fc050809302fa))))) (q (q (q (q (w 0x1ec06f8071013e 0x46c02380f101de 0x29443280c3085a 0xffc01780010236) (w 0x5408284bd013a 0x34c00b8a6a80f7 0x31200bc63114ce 0x7b403d409386e6)) (q (w 0xf7204ecb39002a 0x744026848f057a 0x12841598117147a 0x54c4cf404d824a) (w 0x1741dc83c90102 0x12c2508529009a 0x1bfa025c0150642 0x12e15f804b0076))) (q (q (w 0xc02580290275 0x54036809d00f6 0x136214813a8097 0x12e03d804b13ad) (w 0x15c410809501b1 0x4f404b80e900c2 0x414000807d002a 0x42c061897080bb)) (q (w 0x334057403f807e 0x17602e813d0caa 0x173401f40618096 0x2d409f80aa807f) (w 0x15c01f818104fe 0x21942e6813d012e 0x12f4252804b00c2 0x1f201fc009002a)))) (q (q (q (w 0x1d1a025c01503e2 0x540008867057e 0x10c023404b8096 0x5c0ea80070dd6) (w 0x1fc2f380270276 0x12c0108711019a 0x7b440f4007802a 0x540258021000e)) (q (w 0x10e00081ae800f 0x24f407d4061800e 0x15c23180db122e 0x49c050809f12e6) (w 0x1724066811b005a 0x11a02bc55d0396 0x352023c11b00e2 0x8640f380d101d6))) (q (q (w 0x24f4442845301f6 0xf2408680e70566 0x15c3a086430fca 0x1ccc39c873d008e) (w 0xc01f84870e76 0x1840038001020a 0x2402580cd0236 0xafc37f8015009a)) (q (w 0x1e0038001020a 0x118c592404b85a2 0xb409380a112e6 0x172400b8863008e) (w 0x15740e5871f008a 0x1d0c01f884710ca 0x6ca016c015000e 0x21440324045800e))))))))) (q (q (q (q (q (q (w 0x1d0c00187cd008f 0x217402580451016 0x1c01b8007005a 0x2992016c05d000f) (w 0x2194423818305be 0x1c04b813d005a 0x10bc003c015007e 0xde00a8723005b)) (q (w 0x2f40988069129d 0x18bc30283f90012 0xb405b80070bce 0x1dbc4074007806e) (w 0x8404d402d802a 0x5c40d403787fe 0xfc00b8066807f 0x1e40168105006e))) (q (q (w 0xb401d8654805b 0x460088066805b 0x4ba00fc2df003d 0x2abc0824037802a) (w 0x42a01dc021002e 0x3e403a806b003a 0x1ac04780ba803b 0x16a01fc0f900ea)) (q (w 0x29c3a885bb038a 0x334099808d0716 0x1161ed855d0b92 0xff4045838b0151) (w 0x42c1f680cf0202 0x33406d80fb008a 0x404067404587b6 0x4cc054810b0116)))) (q (q (q (w 0x6c1ed8045071e 0x36c2ae85c912aa 0x8cc1ed8086808b 0x33c0eb81148097) (w 0x6c23d8add088e 0x1140d6804b0632 0x11600480db019a 0x1141ae83d9009d)) (q (w 0xf200ec01d008b 0x135201ec315010a 0x22c0c68083029a 0x25cc49b80b3035a) (w 0x6c23d85ed12aa 0x342ae85c90676 0x25cc007401b800e 0x6c1ec84830122))) (q (q (w 0x33400e8075007a 0x112007c55d0b92 0x135200ec0cd007e 0x2a40c680e1038a) (w 0xcec00d83db12fe 0x6b4006855d0b92 0xd40058137000e 0x24f4007801d0066)) (q (w 0x1cf439d80530db2 0xcfc01080730dfe 0xec0008105057e 0xdc1ac85d50276) (w 0x1cb400a8007005a 0xec0008105057e 0x10bc00c400b806e 0x41432a8017020a))))) (q (q (q (q (w 0x2e01b800b002e 0x3605c813900f9 0x3405c801f0e3d 0x42005c0370016) (w 0x3600580310baa 0x1c74006842f10b9 0xa4082400b8016 0x3e01c8001001b)) (q (w 0x1c7c00989950e2d 0x3c21487150e12 0x1c005802d0072 0x264006400f8012) (w 0x304005800f006e 0x108c391400b8016 0x3f43a3400d802a 0x2c42c800d1042))) (q (q (w 0x203c41887d1002a 0x762006c0150006 0x3e00a80210356 0x674020800516bd) (w 0x1b2c2ad8b17137e 0xf1402f86a10cc2 0x221407f8103159a 0x8c02188010c9e)) (q (w 0x41400182250aee 0x4ec00784850002 0x2400a80070baa 0x408282bf0e5a) (w 0x222c006800b001e 0x3d4216807c800b 0x3601b80210002 0x2214081802b0125)))) (q (q (q (w 0xa8428e89cf1476 0x18c242871500fa 0x2c112800d020a 0x1f2006c0070012) (w 0x414000800f80c6 0x2b340fd806e8023 0xbb428e82b30b06 0x340088077057a)) (q (w 0x2c11285d50276 0x54002811f04c6 0x2fc002c88b000e 0x122002c005084a) (w 0x1c8c3e88865083a 0xcfc005857710b2 0x54003813b000a 0x240e9883a801b))) (q (q (w 0x4d40244011802a 0x41416880070042 0x5cc3e640178aee 0x1a00bc015002e) (w 0x11c3a14019932a 0x5c1ff800100b2 0xcfc005813b001a 0x540828003000a)) (q (w 0xe00a812a8003 0x2c438a80190e2d 0x106c472842f0346 0x4c2ea81950006) (w 0x2c2bb81050002 0x1c0048005067e 0x33408480ba8003 0xe04b800f0e3e)))))) (q (q (q (w 0x15400180b9005d 0x60008105006e 0xf2411288850021 0xe00a80070276) (w 0x942fb80e30145 0x16243e1852300a2 0x22424280d7110a 0x1400583c9044a)) (q (w 0xd640018009000e 0x14005813b0002 0x221403b4003802a 0x1400583c9044a) (w 0x4ec0018263000e 0x1c4a001c0150002 0x14001842f0222 0x9a000c00b0002))) (w 0x40148105082e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h28 h30 h32 h44 h52 h58 h59 h64 h78 h79 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2738947 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4106,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1159 85),Z2183,(R Z3205 u122 122)⟩,⟨(R Z270 u5 5),Z1390,(R u79 Z2427 79),Z3505⟩,⟨(R u79 Z656 79),Z1712,Z2696,(R Z3920 u12 12)⟩,⟨Z970,(R Z1931 u166 166),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1197 32),(R u108 Z2256 108),Z3252⟩,⟨Z400,(R u30 (R u21 Z1449 21) 30),(R u57 Z2490 57),Z3663⟩,⟨(R u32 Z791 32),Z1773,Z2766,(R Z3938 u12 12)⟩,⟨Z1016,(R u37 Z1972 37),(R u57 Z2924 57),Z4037⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1248 57),(R Z2299 u173 173),(R Z3315 u96 96)⟩,⟨(R (R Z483 u12 12) u42 42),(R u30 Z1519 30),Z2613,Z3816⟩,⟨Z897,Z1819,Z2802,(R Z3957 u78 78)⟩,⟨(R u21 Z1044 21),Z2022,(R (R u121 Z2945 121) u122 122),Z4056⟩⟩,⟨⟨⟨Z151,Z4164,Z151,Z151⟩,(R (R Z1340 u94 94) u122 122),(R Z2379 u78 78),Z3359⟩,⟨(R u79 Z544 79),(R u79 Z1599 79),Z2676,Z3901⟩,⟨Z930,(R u101 Z1891 101),Z2839,Z3998⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2058,(R u57 Z3117 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4110,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z298 u69 69) u78 78),Z1422,Z2437,Z3522⟩,⟨(R u30 Z685 30),(R Z1737 u42 42),Z2700,(R Z3924 u12 12)⟩,⟨Z981,(R u101 Z1937 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1214,(R u108 (R u106 Z2262 106) 108),Z3261⟩,⟨Z405,(R u85 Z1490 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3670⟩,⟨(R u79 Z812 79),Z1785,Z2770,(R Z3943 u78 78)⟩,⟨Z1026,(R u101 Z1987 101),(R u57 Z2928 57),Z4042⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3319⟩,⟨Z499,(R u32 Z1557 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩,⟨Z903,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2812,Z3981⟩,⟨(R u85 Z1060 85),Z2028,(R u121 Z3036 121),Z4060⟩⟩,⟨⟨(R Z163 u12 12),Z1358,Z2387,Z3418⟩,⟨(R u79 Z550 79),(R u32 Z1614 32),Z2680,Z3906⟩,⟨Z943,(R u101 Z1896 101),Z2849,Z4002⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3137 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u108 Z2205 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),Z1429,(R (R Z2459 u64 64) u176 176),Z3602⟩,⟨(R Z693 u142 142),Z1754,(R u37 (R u21 Z2720 21) 37),(R Z3930 u12 12)⟩,⟨Z985,(R u101 Z1941 101),Z2902,Z4028⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1221,(R u108 Z2267 108),Z3292⟩,⟨(R u65 Z434 65),(R u32 (R u30 Z1503 30) 32),Z2580,Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,Z2791,(R Z3948 u78 78)⟩,⟨Z1032,(R u101 Z1998 101),(R u121 Z2937 121),Z4046⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2333,Z3325⟩,⟨Z512,Z1566,Z2641,Z3866⟩,⟨Z921,Z1867,Z2823,Z3985⟩,⟨(R u85 Z1068 85),Z2033,(R u121 Z3040 121),Z4064⟩⟩,⟨⟨Z175,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3427⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1666 1) 37),Z2685,Z3911⟩,⟨Z954,Z1905,Z2855,Z4009⟩,⟨(R u21 Z1130 21),(R u108 (R u106 Z2144 106) 108),(R u121 Z3150 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1191 32),(R u108 (R u106 Z2251 106) 108),Z3241⟩,⟨(R Z349 u69 69),Z1436,(R u108 Z2478 108),Z3641⟩,⟨(R u79 Z774 79),Z1761,(R u101 (R u85 Z2746 85) 101),(R Z3934 u12 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2908,Z4032⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1230 u96 96),Z2276,Z3298⟩,⟨Z455,(R u32 (R u30 Z1513 30) 32),(R Z2591 u122 122),Z3755⟩,⟨(R u85 (R u65 Z875 65) 85),Z1812,Z2796,(R Z3953 u78 78)⟩,⟨Z1038,Z2016,(R u121 Z2941 121),Z4051⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1336 u94 94) u122 122),(R Z2354 u42 42),Z3351⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1595 79),Z2645,(R Z3896 u78 78)⟩,⟨Z925,(R u37 Z1882 37),Z2830,Z3992⟩,⟨Z1076,Z2047,(R Z3100 u122 122),Z4084⟩⟩,⟨⟨Z184,Z1375,(R u79 Z2418 79),Z3489⟩,⟨(R u108 Z611 108),(R u101 (R u65 Z1692 65) 101),Z2690,Z3915⟩,⟨Z962,(R u37 Z1909 37),Z2862,Z4014⟩,⟨(R u21 Z1142 21),(R u108 (R u106 Z2156 106) 108),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4107,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1166 85),Z2185,(R (R Z3206 u94 94) u122 122)⟩,⟨Z285,Z1391,(R u79 Z2428 79),Z3506⟩,⟨(R u79 Z660 79),Z1724,Z2697,(R Z3921 u12 12)⟩,⟨Z971,(R u101 Z1934 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4020⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1199 32),(R u108 Z2258 108),Z3258⟩,⟨Z401,(R u30 (R u21 Z1452 21) 30),(R u121 Z2516 121),Z3665⟩,⟨(R u32 Z793 32),Z1774,Z2767,(R Z3939 u12 12)⟩,⟨Z1017,(R u37 Z1974 37),(R u57 Z2925 57),Z4038⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1251 57),(R u101 Z2307 101),(R Z3316 u96 96)⟩,⟨Z488,(R u30 Z1525 30),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩,⟨Z898,Z1825,Z2803,(R Z3958 u78 78)⟩,⟨(R u21 Z1049 21),Z2023,(R u121 Z3026 121),Z4057⟩⟩,⟨⟨⟨Z157,Z4165,Z157,Z157⟩,Z1341,Z2382,Z3378⟩,⟨(R u79 Z545 79),(R Z1601 u96 96),Z2677,Z3902⟩,⟨Z932,(R u101 Z1892 101),Z2840,Z3999⟩,⟨(R u85 Z1103 85),Z2064,(R u57 Z3118 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4111,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨Z300,Z1423,Z2444,Z3524⟩,⟨(R u30 Z687 30),Z1750,(R u37 (R u21 Z2710 21) 37),(R Z3926 u12 12)⟩,⟨Z982,(R u101 Z1938 101),Z2886,Z4025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4137,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R u108 (R u106 Z2263 106) 108),Z3262⟩,⟨Z406,(R u85 Z1493 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z2777,(R Z3944 u78 78)⟩,⟨Z1028,(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1274 121),(R u101 Z2322 101),Z3320⟩,⟨(R u106 Z500 106),(R u32 Z1558 32),Z2630,Z3824⟩,⟨Z906,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2813,Z3982⟩,⟨(R u85 Z1062 85),Z2029,(R u121 Z3037 121),Z4061⟩⟩,⟨⟨Z172,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3420⟩,⟨Z554,(R u32 (R u30 Z1620 30) 32),Z2682,Z3908⟩,⟨Z944,(R u101 Z1898 101),Z2850,Z4003⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3138 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1187 32),Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z343 79),Z1430,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u79 Z771 79),(R u106 Z1755 106),(R u101 (R u85 Z2736 85) 101),(R Z3931 u12 12)⟩,⟨Z988,Z1958,Z2903,Z4029⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1224,(R u108 Z2268 108),Z3293⟩,⟨(R u65 Z437 65),(R u32 (R u30 Z1504 30) 32),Z2586,Z3747⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2792,(R Z3949 u78 78)⟩,⟨Z1033,(R u101 Z2000 101),(R u121 Z2938 121),Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1316,Z2343,Z3326⟩,⟨Z528,Z1571,Z2642,Z3868⟩,⟨Z922,(R u37 Z1873 37),Z2824,Z3986⟩,⟨(R u85 Z1069 85),Z2034,(R u121 Z3041 121),Z4079⟩⟩,⟨⟨Z177,(R (R Z1367 u59 59) u155 155),(R Z2406 u15 15),Z3428⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),Z2686,Z3912⟩,⟨Z956,(R u37 Z1906 37),Z2856,Z4010⟩,⟨(R u21 Z1131 21),(R u108 (R u106 Z2147 106) 108),Z3155,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1193 32),(R u108 (R u106 Z2252 106) 108),Z3246⟩,⟨Z353,Z1440,(R u108 Z2480 108),Z3645⟩,⟨(R u79 Z775 79),Z1765,Z2753,(R Z3935 u12 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2909,Z4033⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1232 u96 96),(R u37 Z2278 37),Z3301⟩,⟨Z459,(R u32 (R u30 Z1514 30) 32),(R Z2592 u122 122),Z3756⟩,⟨Z883,Z1813,Z2797,(R Z3954 u78 78)⟩,⟨Z1039,Z2017,(R u121 Z2942 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1337 u94 94) u122 122),(R u106 Z2361 106),Z3352⟩,⟨(R u79 Z539 79),(R u79 Z1596 79),Z2646,Z3898⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),Z2832,Z3993⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2053,Z3105,Z4085⟩⟩,⟨⟨Z185,Z1378,(R u79 Z2424 79),Z3491⟩,⟨Z612,(R u101 (R u65 Z1698 65) 101),Z2691,Z3916⟩,⟨Z967,(R u37 Z1910 37),Z2863,Z4015⟩,⟨(R u21 Z1144 21),(R u106 Z2161 106),Z3186,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4108,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1167 85),Z2188,(R (R Z3207 u94 94) u122 122)⟩,⟨Z286,Z1392,Z2429,Z3519⟩,⟨(R (R Z669 u69 69) u78 78),Z1728,Z2698,(R Z3922 u12 12)⟩,⟨Z972,(R u101 Z1935 101),(R (R Z2883 u64 64) u184 184),Z4021⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1200 32),(R u108 (R u106 Z2260 106) 108),Z3259⟩,⟨Z403,(R u85 Z1487 85),Z2537,Z3666⟩,⟨(R u32 Z797 32),Z1775,Z2768,(R Z3941 u78 78)⟩,⟨Z1020,(R Z1983 u167 167),(R u57 Z2926 57),Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3317⟩,⟨(R u106 Z489 106),Z1553,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨Z899,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2806,(R Z3959 u78 78)⟩,⟨(R u21 Z1050 21),Z2025,(R u121 Z3027 121),Z4058⟩⟩,⟨⟨⟨Z160,Z4166,Z160,Z160⟩,Z1353,Z2383,Z3380⟩,⟨Z546,(R u32 (R u30 Z1608 30) 32),Z2678,Z3904⟩,⟨Z936,(R u101 Z1894 101),Z2841,Z4000⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),Z3129,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨(R u79 Z331 79),Z1424,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u30 Z690 30),(R u106 Z1752 106),(R u37 (R u21 Z2716 21) 37),(R Z3927 u12 12)⟩,⟨Z983,(R u101 Z1939 101),Z2892,Z4026⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4138,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1218,(R u108 (R u106 Z2264 106) 108),Z3263⟩,⟨(R u1 Z408 1),(R Z1496 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,Z2778,(R Z3945 u78 78)⟩,⟨Z1029,(R u101 Z1996 101),(R u121 Z2935 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4154,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1277 121),Z2329,Z3321⟩,⟨(R u106 Z501 106),(R u32 Z1560 32),Z2636,Z3825⟩,⟨Z908,(R u108 Z1846 108),Z2814,Z3983⟩,⟨(R u85 Z1064 85),Z2030,(R u121 Z3038 121),Z4062⟩⟩,⟨⟨Z173,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3424⟩,⟨(R u79 Z555 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2683,Z3909⟩,⟨Z945,(R u101 Z1901 101),Z2851,Z4004⟩,⟨(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3143 121),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z344 79),Z1434,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u79 Z772 79),(R u106 Z1756 106),(R u101 (R u85 Z2742 85) 101),(R Z3932 u12 12)⟩,⟨Z989,(R u37 Z1959 37),Z2906,Z4030⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1227,(R u108 Z2269 108),Z3295⟩,⟨(R u65 Z441 65),(R u32 (R u30 Z1511 30) 32),(R Z2588 u122 122),Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2793,(R Z3951 u78 78)⟩,⟨Z1036,Z2009,(R u121 Z2939 121),Z4048⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1322,Z2344,Z3327⟩,⟨Z532,(R u79 Z1591 79),Z2643,Z3870⟩,⟨Z923,(R u37 Z1874 37),Z2828,Z3989⟩,⟨(R u85 Z1073 85),Z2043,Z3052,Z4080⟩⟩,⟨⟨Z178,Z1372,(R Z2408 u15 15),Z3447⟩,⟨(R u108 Z601 108),(R u37 (R u1 Z1677 1) 37),Z2688,Z3913⟩,⟨Z957,(R u37 Z1907 37),Z2858,Z4012⟩,⟨(R u21 Z1133 21),(R u106 Z2152 106),Z3158,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1195,(R u108 (R u106 Z2253 106) 108),Z3247⟩,⟨(R Z379 u136 136),(R Z1441 u96 96),Z2485,Z3649⟩,⟨(R u79 Z776 79),Z1770,Z2764,(R Z3936 u12 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2910,Z4034⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,Z1235,(R u37 Z2281 37),Z3304⟩,⟨Z465,(R u32 (R u30 Z1515 30) 32),Z2594,Z3810⟩,⟨Z895,Z1817,Z2798,(R Z3955 u78 78)⟩,⟨Z1040,Z2019,(R u121 Z2943 121),Z4053⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,(R Z1338 u122 122),(R u106 Z2367 106),Z3353⟩,⟨Z541,Z1597,Z2674,Z3899⟩,⟨Z927,(R u101 Z1889 101),Z2837,Z3994⟩,⟨(R u21 Z1080 21),Z2056,(R u57 Z3106 57),Z4086⟩⟩,⟨⟨Z186,Z1388,Z2425,Z3500⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),Z2692,Z3917⟩,⟨Z968,(R u37 Z1911 37),Z2869,Z4016⟩,⟨(R u85 Z1156 85),(R (R u106 Z2168 106) u122 122),Z3187,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4109,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨Z289,Z1393,Z2435,Z3521⟩,⟨(R u30 Z674 30),(R Z1734 u42 42),Z2699,(R Z3923 u12 12)⟩,⟨Z980,(R u101 Z1936 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4022⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4135,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1202 32),(R u108 (R u106 Z2261 106) 108),Z3260⟩,⟨Z404,(R u85 Z1488 85),Z2541,Z3668⟩,⟨(R u79 Z808 79),Z1782,Z2769,(R Z3942 u78 78)⟩,⟨Z1022,(R u101 Z1985 101),(R u57 Z2927 57),Z4041⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3318⟩,⟨(R u106 Z495 106),(R u32 Z1554 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨Z901,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2811,(R Z3960 u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,(R u121 Z3029 121),Z4059⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4167,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1355,Z2385,Z3412⟩,⟨Z548,(R u32 (R u30 Z1609 30) 32),Z2679,Z3905⟩,⟨Z941,(R u101 Z1895 101),Z2842,Z4001⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3132 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,(R u108 Z2201 108),Z3231⟩,⟨(R u79 Z334 79),Z1428,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u30 Z691 30),(R u106 Z1753 106),(R u37 (R u21 Z2719 21) 37),(R Z3928 u12 12)⟩,⟨Z984,(R u101 Z1940 101),Z2896,Z4027⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,(R u108 (R u106 Z2265 106) 108),Z3291⟩,⟨(R u1 Z420 1),(R u32 (R u30 Z1501 30) 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3743⟩,⟨(R u21 (R u1 Z847 1) 21),Z1801,Z2790,(R Z3947 u78 78)⟩,⟨Z1030,(R u101 Z1997 101),(R u121 Z2936 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1288,Z2332,Z3322⟩,⟨(R u106 Z505 106),(R u32 Z1562 32),Z2639,Z3854⟩,⟨Z920,(R u108 Z1853 108),Z2815,Z3984⟩,⟨(R u85 Z1066 85),Z2031,(R u121 Z3039 121),Z4063⟩⟩,⟨⟨Z174,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3425⟩,⟨(R u79 Z556 79),Z1659,Z2684,Z3910⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2852,Z4008⟩,⟨Z1129,(R u121 Z2102 121),(R u121 Z3144 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1190 32),(R u108 (R u106 Z2250 106) 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),Z1435,(R u108 Z2467 108),Z3635⟩,⟨(R u79 Z773 79),(R u106 Z1758 106),(R u101 (R u85 Z2745 85) 101),(R Z3933 u12 12)⟩,⟨Z990,(R u37 Z1960 37),Z2907,Z4031⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1229 u96 96),(R u108 Z2274 108),Z3296⟩,⟨(R u65 Z447 65),(R u32 (R u30 Z1512 30) 32),(R Z2589 u122 122),Z3753⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2794,(R Z3952 u78 78)⟩,⟨Z1037,Z2011,(R u121 Z2940 121),Z4049⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1328,Z2345,Z3328⟩,⟨(R (R Z533 u12 12) u15 15),Z1592,Z2644,(R Z3895 u12 12)⟩,⟨Z924,(R u37 Z1879 37),Z2829,Z3991⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2044,(R u108 Z3097 108),Z4083⟩⟩,⟨⟨Z181,Z1373,Z2416,Z3449⟩,⟨(R u108 Z610 108),(R u37 (R u1 Z1678 1) 37),Z2689,Z3914⟩,⟨Z959,(R u37 Z1908 37),Z2859,Z4013⟩,⟨(R u21 Z1140 21),(R u108 (R u106 Z2154 106) 108),(R u30 Z3178 30),Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R u32 Z1196 32),(R u108 Z2255 108),Z3251⟩,⟨Z389,(R Z1445 u96 96),Z2488,Z3661⟩,⟨Z777,Z1771,Z2765,(R Z3937 u12 12)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u57 Z2923 57),Z4036⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u57 Z1239 57),(R u37 Z2284 37),(R Z3314 u96 96)⟩,⟨(R (R Z481 u12 12) u42 42),(R u32 (R u30 Z1516 30) 32),Z2606,Z3814⟩,⟨Z896,Z1818,Z2799,(R Z3956 u78 78)⟩,⟨Z1041,Z2020,(R u121 Z2944 121),Z4055⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R (R Z1339 u94 94) u122 122),(R u106 Z2372 106),Z3357⟩,⟨(R u79 Z543 79),(R u79 Z1598 79),Z2675,Z3900⟩,⟨Z929,(R u101 Z1890 101),Z2838,Z3997⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2057,(R u57 Z3111 57),Z4087⟩⟩,⟨⟨Z187,Z1389,(R u79 Z2426 79),Z3501⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),Z2693,(R (R Z3918 u12 12) u78 78)⟩,⟨Z969,(R u37 Z1913 37),Z2875,Z4017⟩,⟨(R u85 Z1157 85),Z2170,Z3198,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
