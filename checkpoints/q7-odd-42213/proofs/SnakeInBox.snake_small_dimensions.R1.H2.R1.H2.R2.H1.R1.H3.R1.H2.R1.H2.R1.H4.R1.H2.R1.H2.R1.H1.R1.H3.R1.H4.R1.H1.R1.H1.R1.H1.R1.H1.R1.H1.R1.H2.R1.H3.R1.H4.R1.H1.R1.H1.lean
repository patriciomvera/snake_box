import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (lf 16040583343) (lf 9003002017000365523092) (lf 16443416757)) (node (lf 44533509529617) (lf 4228341811) (lf 15101305045) (lf 17249067261)) (node (lf 12684845197) (lf 9445602264933595545776) (lf 55531981545509) (lf 3244337)) (node (lf 56627600613383) (lf 13758931085) (lf 15906480301) (lf 117657408552976))) (node (node (lf 13221568645) (lf 11879702673) (lf 8191327264458147414166) (lf 9445854497302006923448)) (node (lf 5570224147) (lf 68723570810925) (lf 12913153249393756520526) (lf 17249018049)) (node (lf 855771900466610318) (lf 125907840311429) (lf 61029808365607) (lf 3178821)) (node (lf 468400752277356552) (lf 14966989007) (lf 140203773452495) (lf 105565196386356))) (node (node (lf 9597689991) (lf 102266662445202) (lf 8255152219) (lf 68727732019293)) (node (lf 46732801122309) (lf 12685058221) (lf 14967038159) (lf 3178773)) (node (lf 15100813457) (lf 117661570228358) (lf 66527500755045) (lf 3178845)) (node (lf 1532079) (lf 123709085573265) (lf 1007715) (lf 2064508))) (node (node (lf 335881) (lf 9002857885867424759956) (lf 68725987057749) (lf 2089087)) (node (lf 117657878806662) (lf 17114325167) (lf 123709890961569) (lf 3227941)) (node (lf 99517413531813) (lf 1794253) (lf 136904835915945) (lf 3244397)) (node (lf 15906218125) (lf 14698602707) (lf 2056419) (lf 139652204838996)))) (node (node (node (node (lf 1106053) (lf 139654620758136) (lf 1106053) (lf 1106053)) (lf 35737416622121) (lf 52232641470487) (lf 17114783975)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 139103053717709) (lf 141304358969569)) (node (lf 990879889287708812) (lf 9445602263833815416992) (lf 468429893160960036) (lf 3162419)) (node (lf 96218610196615) (lf 1695823) (lf 1135037413527748780) (lf 139647641436176))) (node (node (lf 11074183301) (lf 106114751766673) (lf 9076798001593970114710) (lf 8389615707)) (node (lf 10403111059) (lf 106115557187765) (lf 140202833862875) (lf 3162371)) (node (lf 999903581619536014) (lf 125358554259588) (lf 495453140528414758) (lf 3162443)) (node (lf 97318121824393) (lf 13893165199) (lf 16040960209) (lf 125356405981236))) (node (node (lf 11208417415) (lf 33538661720085) (lf 4501428942933745877018) (lf 68727664902204)) (node (lf 117110136283283) (lf 9298023808194401697964) (lf 1843297) (lf 3326229)) (node (lf 15101075617) (lf 4765294601) (lf 66527500754985) (lf 3342685)) (node (lf 4094042157) (lf 15101206673) (lf 811059) (lf 123158187999296))) (node (node (lf 1155085) (lf 106115288703145) (lf 12839492374438441861204) (lf 69827176546398)) (node (lf 2214764553) (lf 35738356162593) (lf 9445746397716005191840) (lf 3211559)) (node (lf 125905424130181) (lf 5436448837) (lf 16712016041) (lf 3211631)) (node (lf 4228259887) (lf 51132995510293) (lf 1859763) (lf 136353804124246)))) (node (node (node (lf 1409359877) (lf 35737416605713) (lf 51682885648406) (lf 136905775325369)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 1826911) (lf 141304358772929)) (node (lf 990895282853150860) (lf 6778691653) (lf 9003074085041039229124) (lf 3178813)) (node (lf 95668787273862) (lf 6375989319) (lf 1648378493358686254) (lf 116559507521576))) (node (node (lf 1105927) (lf 11879653521) (lf 136904298930389) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 15101321431) (lf 3252619)) (node (lf 6509830161) (lf 6912925767) (lf 127008828350631) (lf 3293515)) (node (lf 8560118009301034123400) (lf 1712209) (lf 17248919729) (lf 139650057355316))) (node (node (lf 1122313) (lf 32988905898004) (lf 14967070875) (lf 141304224768189)) (node (lf 117110136283269) (lf 1432179870104240174) (lf 53332555735073) (lf 3326231)) (node (lf 29139809902597) (lf 57179302821896) (lf 7047258153) (lf 3293535)) (node (lf 7315234853) (lf 6107603027) (lf 2056437) (lf 138551351017536))) (node (node (lf 13758505101) (lf 105565532881064) (lf 123709890978005) (lf 140204578693311)) (node (lf 2147647496) (lf 35738289143840) (lf 1859683) (lf 3162411)) (node (lf 125906229436549) (lf 7315497029) (lf 68726792429613) (lf 3342703)) (node (lf 7449468967) (lf 50583239688212) (lf 16712114405) (lf 126458870415456)))) (node (node (node (lf 4630683653) (lf 106114751783081) (lf 122610110881991) (lf 9445854497302812360920)) (node (lf 3422724115) (lf 68723570860085) (lf 69825498701911) (lf 17249050849)) (node (lf 12819062935) (lf 55531042021381) (lf 9003074083391570215076) (lf 3211583)) (node (lf 26940786647049) (lf 6375989263) (lf 16040911023) (lf 126455112319016))) (node (node (lf 1543626759) (lf 3557187603) (lf 136354476007636) (lf 17114816699)) (node (lf 46732801122323) (lf 139101174472885) (lf 140202699612375) (lf 3326211)) (node (lf 1319057) (lf 56630687883271) (lf 8781695141208057757862) (lf 3293521)) (node (lf 483375) (lf 53331750395921) (lf 1071986469257216176) (lf 1835104))) (node (node (lf 2751537157) (lf 103916265447589) (lf 53332555817045) (lf 9445872513900345000124)) (node (lf 5838659591) (lf 12953575599) (lf 53332488618016) (lf 3211553)) (node (lf 55528894275589) (lf 745549) (lf 136904835916005) (lf 3342691)) (node (lf 12684992677) (lf 12470404365078758055954) (lf 2056439) (lf 125358553464916))) (node (node (lf 9731956871) (lf 1531963) (lf 14832853205) (lf 9445881521099197104318)) (node (lf 1532059) (lf 106115691389105) (lf 15436906723) (lf 3309867)) (node (lf 1026919682631049348) (lf 14832771277) (lf 15906676941) (lf 98965710602256)) (node (lf 16040468655) (lf 9003002018649834406084) (lf 16980549845) (lf 126459138850916))))) (node (node (node (node (node (lf 155653) (lf 138553901154406) (lf 155653) (lf 155653)) (lf 16040452239) (lf 9003002018649834291348) (lf 17114800375)) (node (lf 2951623176328392572936) (lf 4501284810151336230938) (lf 139103322218701) (lf 141304359002337)) (node (lf 14832607387) (lf 9445602264933595545760) (lf 59930162274341) (lf 3260721)) (node (lf 56628003266567) (lf 15906611405) (lf 139104127590573) (lf 125353990062096))) (node (node (lf 10000375941) (lf 106114751766697) (lf 9076798002144061571222) (lf 9445854496202495295672)) (node (lf 10134659219) (lf 11658630518499585720364) (lf 12913288357932669026382) (lf 141303956119745)) (node (lf 999887088542466190) (lf 125908377182341) (lf 56631493189671) (lf 3227973)) (node (lf 97318121824421) (lf 16040730831) (lf 140203773452463) (lf 116560312827956))) (node (node (lf 11208302727) (lf 1482805) (lf 6376087635) (lf 68727731888189)) (node (lf 10182981059645083369476) (lf 139100905971885) (lf 17114587351) (lf 3195157)) (node (lf 15101075617) (lf 126457663250566) (lf 7047274597) (lf 3195229)) (node (lf 12483674284) (lf 14027448465) (lf 1007699) (lf 2080894))) (node (node (lf 92918464454791) (lf 9002839869819446395028) (lf 68725987057741) (lf 69827243663423)) (node (lf 2214780949) (lf 1144019871287689390) (lf 123709622460577) (lf 3309861)) (node (lf 125905692598437) (lf 1794255) (lf 16712016101) (lf 3309933)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 2056403) (lf 123159664394326)))) (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (lf 26941189333009) (lf 47834326425623) (lf 17114783959)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 14832804045) (lf 141304358969537)) (node (lf 990895282853200020) (lf 1613893) (lf 486445941139210276) (lf 3195187)) (node (lf 127005338443943) (lf 5436465223) (lf 1957999) (lf 98967321215016))) (node (node (lf 13221666949) (lf 12953460909) (lf 123709622509781) (lf 8389615675)) (node (lf 12013723795) (lf 12953559227) (lf 15101321435) (lf 3187075)) (node (lf 999903581216882830) (lf 1630279) (lf 468430992672604198) (lf 3195211)) (node (lf 101716168335497) (lf 16040845519) (lf 16040960177) (lf 126455917625396))) (node (node (lf 13355901063) (lf 32988906012708) (lf 14967087323) (lf 68727664771132)) (node (lf 12147925125) (lf 1564735) (lf 53332690051153) (lf 3162391)) (node (lf 1351717) (lf 5436399625) (lf 7047274537) (lf 3211615)) (node (lf 3288702989) (lf 1008921229322190992) (lf 679987) (lf 125357211287616))) (node (node (lf 1207006484530044932) (lf 136902151184565) (lf 12839492374438441861196) (lf 69827176546366)) (node (lf 2147663892) (lf 35738221944865) (lf 9445746397716005126304) (lf 3227943)) (node (lf 99517413499013) (lf 6241787981) (lf 1117020816129425576) (lf 3244399)) (node (lf 7449485359) (lf 50583239802948) (lf 1728691) (lf 138552827412566)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 47834259308566) (lf 141303956283577)) (node (lf 7674638256168252833928) (lf 1548349) (lf 53332690034775) (lf 17249050873)) (node (lf 12819112091) (lf 5704818693) (lf 9003074085041039229092) (lf 3244349)) (node (lf 126455515504774) (lf 7449731143) (lf 1648386740299874350) (lf 117659019165736))) (node (node (lf 1543577607) (lf 12953460881) (lf 123159866687700) (lf 16980599003)) (node (lf 1220629) (lf 16980091067) (lf 140202833862863) (lf 3260675)) (node (lf 6510092321) (lf 5839052807) (lf 131407143297191) (lf 3342667)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 15906513073) (lf 1572928))) (node (node (lf 2751537159) (lf 103916265447603) (lf 16846119067) (lf 139104127525053)) (node (lf 954862087049461892) (lf 1432213954964701230) (lf 53332622934096) (lf 3162395)) (node (lf 55528894308389) (lf 57179973926920) (lf 8121032745) (lf 3318163)) (node (lf 7315365933) (lf 5704933395) (lf 2007267) (lf 139650862661696))) (node (node (lf 11610988677) (lf 136352328261812) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 155035032051730) (lf 35738289045536) (lf 6913040483) (lf 3195179)) (node (lf 810742502202318980) (lf 7315628109) (lf 1639370194458083372) (lf 3252619)) (node (lf 7449600047) (lf 121510599237829) (lf 16712114389) (lf 136354475212896)))) (node (node (node (lf 4630814725) (lf 11879702697) (lf 119311441649815) (lf 9445854497302812360888)) (node (lf 5570207763) (lf 35738221977645) (lf 69825498701903) (lf 17249050817)) (node (lf 14966546583) (lf 11953940565911115702276) (lf 9003074085041038983332) (lf 3244351)) (node (lf 468400752277372964) (lf 7449731087) (lf 17114718415) (lf 136350717116456))) (node (node (lf 2617434119) (lf 1378133375302656018) (lf 1794139) (lf 16846119099)) (node (lf 3556941829) (lf 12953559213) (lf 14967070935) (lf 3350935)) (node (lf 1581217) (lf 127008023109831) (lf 9076843046387410583718) (lf 3342673)) (node (lf 163831125229612) (lf 6510223377) (lf 1153052362329948336) (lf 1867876))) (node (node (lf 73733) (lf 101716973625493) (lf 68725987057755) (lf 9445872513899808129212)) (node (lf 1252047976952643590) (lf 140200686117039) (lf 123710025212065) (lf 3326241)) (node (lf 10773132750418941878276) (lf 745551) (lf 128108608659625) (lf 3211625)) (node (lf 11611185293) (lf 14430150867) (lf 2023651) (lf 126458065109076))) (node (node (lf 11745239183) (lf 4228358203) (lf 16980353243) (lf 9445881518900173848766)) (node (lf 1794203) (lf 106115557171377) (lf 1876069) (lf 3326251)) (node (lf 1368103) (lf 15906513101) (lf 15906676909) (lf 1179664)) (node (lf 12819226791) (lf 8117540287063797563540) (lf 16980549813) (lf 136354743648356))))) (node (node (node (node (node (lf 155655) (lf 139653412798566) (lf 155655) (lf 155655)) (lf 8781505959783715618958) (lf 1761367) (lf 16712130791)) (node (lf 2951695233922430500872) (lf 12819341499) (lf 15101305037) (lf 141304359002305)) (node (lf 12684894357) (lf 9445602264933595480224) (lf 486445941139456068) (lf 3309873)) (node (lf 1324083581899038726) (lf 15906480269) (lf 130307497500845) (lf 136349106503696))) (node (node (lf 11074117765) (lf 97318390276241) (lf 9076770979996205891734) (lf 2056315)) (node (lf 10403094675) (lf 11658900736126696767532) (lf 12913288357382577635406) (lf 17248821441)) (node (lf 999903581619568790) (lf 116561924366468) (lf 61029808136231) (lf 3293509)) (node (lf 101716168335525) (lf 14966972615) (lf 1144045712428351662) (lf 117659824472116))) (node (node (lf 13355786375) (lf 33538661834789) (lf 8255168603) (lf 68726792364093)) (node (lf 12147925139) (lf 16980091061) (lf 17114587343) (lf 3277077)) (node (lf 12953329809) (lf 5436399685) (lf 57731273498665) (lf 3277149)) (node (lf 1417261) (lf 15101206733) (lf 1007667) (lf 116561118134336))) (node (node (lf 92918464454789) (lf 9002857884217955877012) (lf 68725718556749) (lf 69827243532351)) (node (lf 1543675913) (lf 1581121) (lf 9445746397716005191888) (lf 3326245)) (node (lf 99517145063557) (lf 14631420108) (lf 15638241449) (lf 3342701)) (node (lf 1433647) (lf 1744981) (lf 2056371) (lf 125358687682646)))) (node (node (node (lf 1204359) (lf 35737416605737) (lf 52232641372183) (lf 16577781975)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 16980353237) (lf 17249067233)) (node (lf 990895282853200012) (lf 5704884293) (lf 130307766132933) (lf 3227955)) (node (lf 127004935774343) (lf 6376005711) (lf 69826438291535) (lf 1376296))) (node (node (lf 13221798021) (lf 11879686289) (lf 136903762043093) (lf 8523833435)) (node (lf 12013756563) (lf 139101174472891) (lf 123710025162959) (lf 3195139)) (node (lf 1318945) (lf 5839118407) (lf 495453140528185382) (lf 3244363)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 15906709713) (lf 136351522422836))) (node (node (lf 13356032135) (lf 32988906012692) (lf 16846135515) (lf 563017030879117372)) (node (lf 14295408773) (lf 69823350956091) (lf 53332690051105) (lf 3277079)) (node (lf 29140078370853) (lf 5436383241) (lf 8121032805) (lf 3244383)) (node (lf 7315267629) (lf 1728595) (lf 67076786634802) (lf 126456722931776))) (node (node (lf 9731940485) (lf 136901614280873) (lf 12839492372788973043788) (lf 69827176415294)) (node (lf 1476558856) (lf 292768064666468384) (lf 9445746397715736690848) (lf 3309863)) (node (lf 125906229502117) (lf 7315529805) (lf 1941613) (lf 3285391)) (node (lf 4228243495) (lf 50583239802900) (lf 9224480056518695862450) (lf 139652339056726)))) (node (node (node (lf 4630585349) (lf 11215841098488869093392) (lf 51682885550102) (lf 141303956054201)) (node (lf 1204243) (lf 35738222026805) (lf 69825498701915) (lf 141304224751841)) (node (lf 14966595739) (lf 6778560517) (lf 8707908163813707907236) (lf 3277117)) (node (lf 1384489) (lf 5302181903) (lf 17114718439) (lf 123156577386536))) (node (node (lf 2617319431) (lf 1466419) (lf 136354006221012) (lf 16980598971)) (node (lf 3556941843) (lf 106115557138605) (lf 15101321423) (lf 3293443)) (node (lf 53330676293649) (lf 6912794631) (lf 9076870068535266394310) (lf 3178833)) (node (lf 385069) (lf 53331750412305) (lf 1153052362330144976) (lf 1736788))) (node (node (lf 73735) (lf 101716973740197) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 1237015) (lf 12953575611) (lf 53332622934048) (lf 3195163)) (node (lf 55528088969221) (lf 57179973910536) (lf 13282196222757368004648) (lf 3195235)) (node (lf 11879686309) (lf 6107619411) (lf 2007251) (lf 117661971955796))) (node (node (lf 13758734477) (lf 136351858458792) (lf 15101305051) (lf 9445881521099734106302)) (node (lf 155037179535378) (lf 35738154827808) (lf 194620404039779) (lf 3244331)) (node (lf 1026915284316102788) (lf 3984911095072614285324) (lf 1639378441399271468) (lf 3187075)) (node (lf 11879702695) (lf 119311307415701) (lf 16712114357) (lf 138553498501216)))) (node (node (node (lf 10000343173) (lf 106114751783057) (lf 122609976533143) (lf 9445854497302812229816)) (node (lf 1812127763) (lf 68723839311925) (lf 69825364451415) (lf 141304224555201)) (node (lf 12819062927) (lf 125908377247941) (lf 1892455) (lf 3277119)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 17114718383) (lf 139649252048936))) (node (node (lf 4764917767) (lf 12550840499) (lf 6376104027) (lf 1144052860663316666)) (node (lf 5704425477) (lf 139101174472877) (lf 17114587355) (lf 3178765)) (node (lf 1843361) (lf 118211393151111) (lf 9076870068535266164902) (lf 3162451)) (node (lf 1433773) (lf 12396644407632502292496) (lf 1153052362061512880) (lf 1884262))) (node (node (lf 2751602697) (lf 6936804533563976614036) (lf 68725718605909) (lf 9335178535360133824700)) (node (lf 14429642899) (lf 17114341567) (lf 123710025179345) (lf 3178789)) (node (lf 10773348923201055662084) (lf 181425459019852) (lf 16712016103) (lf 3178861)) (node (lf 15906218149) (lf 14698586323) (lf 2023635) (lf 136353669906516))) (node (node (lf 13892722831) (lf 4094124083) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 14698373275) (lf 141300197728441) (lf 59930162520133) (lf 3178801)) (node (lf 25841275035655) (lf 14832738501) (lf 16980484301) (lf 105562780467216)) (node (lf 11745419407) (lf 9003002018649834406036) (lf 16443547861) (lf 138553766936676))))) (node (node (node (node (node (lf 141838207991812) (lf 138555109113976) (lf 141838207991812) (lf 141838207991812)) (lf 1450033) (lf 52232641470535) (lf 16712130775)) (node (lf 2951695242168969035784) (lf 12685107355) (lf 16980386013) (lf 17249067257)) (node (lf 846764701211852940) (lf 9445602264933327044768) (lf 486445941139456036) (lf 3326257)) (node (lf 1324114368627269638) (lf 8707854109071898083468) (lf 139104127393965) (lf 138548129792016))) (node (node (lf 13221601413) (lf 11879686313) (lf 9076798002144061472918) (lf 8523849851)) (node (lf 12013707411) (lf 11658900734477227950124) (lf 123710025195735) (lf 9482770506747171569856)) (node (lf 999903581619568782) (lf 125358017388676) (lf 495453140528414790) (lf 3342661)) (node (lf 101716705222823) (lf 16040714439) (lf 17248936173) (lf 123157382692916))) (node (node (lf 13355835527) (lf 29140480991253) (lf 6376087579) (lf 68727664902236)) (node (lf 14295408787) (lf 16980091053) (lf 9371954918371161194702) (lf 3293461)) (node (lf 15100813457) (lf 7047012421) (lf 8121032807) (lf 3293533)) (node (lf 3288703013) (lf 14027432081) (lf 811091) (lf 117660629778496))) (node (node (lf 92368171745412) (lf 9002857885867424645268) (lf 12839366271999406669900) (lf 69826438225983)) (node (lf 2214780937) (lf 35738356260897) (lf 8302034753247350751392) (lf 3162407)) (node (lf 125906229469349) (lf 1679437) (lf 136904835899561) (lf 3162479)) (node (lf 3288719399) (lf 51132995624981) (lf 1859795) (lf 126458199326806)))) (node (node (node (lf 9798992004) (lf 26941055115281) (lf 51682885648454) (lf 2039929)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 16980353229) (lf 17249067201)) (node (lf 990895282450497676) (lf 6778626117) (lf 130307497435301) (lf 3309875)) (node (lf 127005338427527) (lf 7449747535) (lf 69826438291503) (lf 105564391079976))) (node (node (lf 7231862348606289805445) (lf 12953460905) (lf 136904298930391) (lf 8523833403)) (node (lf 14161240211) (lf 12685107381) (lf 140202833862871) (lf 3227907)) (node (lf 4362346513) (lf 6912860231) (lf 128108608413863) (lf 3260747)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 17248919761) (lf 138550545711156))) (node (node (lf 7305658333200028598407) (lf 29140413874196) (lf 16846151899) (lf 68726725247036)) (node (lf 14295670933) (lf 69823350956079) (lf 53332689952801) (lf 3293463)) (node (lf 55528357437477) (lf 57179973926980) (lf 66527500738601) (lf 3277151)) (node (lf 4094009381) (lf 5839167571) (lf 2023669) (lf 136352327729216))) (node (node (lf 11611021453) (lf 136902151184553) (lf 12839492374438441812044) (lf 69826371108926)) (node (lf 2147663880) (lf 35738289143856) (lf 9445746396616225063072) (lf 3326247)) (node (lf 125905692565637) (lf 6241755205) (lf 68726792429645) (lf 3309935)) (node (lf 3154436111) (lf 46734747664404) (lf 16980582645) (lf 125359358771296)))) (node (node (node (lf 2483200005) (lf 11215908654132681342992) (lf 119311441748167) (lf 136904835801273)) (node (lf 1543675923) (lf 68723839311931) (lf 53332690001999) (lf 141304224751809)) (node (lf 12819112087) (lf 55531042086981) (lf 9003056068993060733092) (lf 3326269)) (node (lf 26940786663461) (lf 7449862223) (lf 16040911055) (lf 125355600674856))) (node (node (lf 4764803079) (lf 3959857203) (lf 136354476007638) (lf 17114816731)) (node (lf 5704425491) (lf 12953559221) (lf 17114603743) (lf 3318163)) (node (lf 1297089473536073744) (lf 56630687948871) (lf 9076870068535266394278) (lf 3211601)) (node (lf 483373) (lf 6510223437) (lf 1153052362330144944) (lf 1753174))) (node (node (lf 2751537159) (lf 103915996995749) (lf 1810525) (lf 9445872513900345131196)) (node (lf 5838659603) (lf 140200686117051) (lf 53332622835744) (lf 3244315)) (node (lf 55528894341157) (lf 647245) (lf 15638257893) (lf 3309923)) (node (lf 15906250925) (lf 5839151123) (lf 2007219) (lf 123159530176596))) (node (node (lf 918828891648401540) (lf 136352328261800) (lf 139103053766869) (lf 9445881521099733975230)) (node (lf 1269907) (lf 106115691421881) (lf 15504023779) (lf 3260715)) (node (lf 1026919682362613892) (lf 14027432133) (lf 16980484325) (lf 3219847)) (node (lf 12819243183) (lf 121510330671253) (lf 16980549861) (lf 139653010145376)))) (node (node (node (lf 11074084997) (lf 12953460911) (lf 9076798002144061571270) (lf 9187586568371679461560)) (node (lf 3422740499) (lf 68723839311917) (lf 69825364418639) (lf 17249018081)) (node (lf 14966841495) (lf 117111747289221) (lf 61029808365639) (lf 3350935)) (node (lf 468400752277372936) (lf 14027448519) (lf 16040714415) (lf 1474612))) (node (node (lf 4765048839) (lf 12148170899) (lf 6241869907) (lf 2072701)) (node (lf 5704687637) (lf 16980123837) (lf 140202699579599) (lf 3260685)) (node (lf 12953329809) (lf 127008023044231) (lf 1908841) (lf 3277139)) (node (lf 1532077) (lf 15101206735) (lf 1153051262549885104) (lf 2031736))) (node (node (lf 139273) (lf 9002857885867424759972) (lf 53332555767885) (lf 9445872510601273245884)) (node (lf 14429642887) (lf 17114325179) (lf 123709890961617) (lf 3195173)) (node (lf 10773348927599370608644) (lf 1695949) (lf 15638257833) (lf 3195245)) (node (lf 15906349229) (lf 14295916691) (lf 2023603) (lf 138552693194836))) (node (node (lf 13892968591) (lf 8254890043) (lf 139103322218709) (lf 141304359002361)) (node (lf 14698373275) (lf 7121298999747529801888) (lf 59930162520101) (lf 3211569)) (node (lf 56628003282983) (lf 15906480325) (lf 16980484269) (lf 116557896908816)) (node (lf 16040452263) (lf 9002984002601856041108) (lf 16443547829) (lf 139653278580836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1972406c331081d 0x175c133480f891a 0x5ac160825d84ba 0x59412e48118196) (w 0x189c33648138196 0x205e1e78410902b 0x206632385c307d5 0xb5e16b82db0385)) (q (w 0x196a16dc5c30cd9 0x93232dc65f0ba2 0xcc420a465f817e 0x207623184d49037) (w 0x207e1c0837d021d 0x145628a85d30a35 0x146e2ef85e90a6d 0xff42bb802b064d))) (q (q (w 0x17e4319865507f2 0x17c077482187ba 0x209625583649047 0x172c2084827896a) (w 0x20ae063800e9053 0x20b61fc83fd0056 0xfee20185d507f5 0x1954201c5e307f9)) (q (w 0x18c432a482f8bf2 0xfb2419c5f91063 0x182c2114835879e 0x10842ee8426906f) (w 0x17bc33f88308843 0x1f7c2bb87d8884f 0x1a5c34a87c89063 0x1fd435187d09073)))) (q (q (q (w 0x176432a46a39072 0xb5416c81c29077 0x20f6279852685ab 0x20fe31886850cb1) (w 0x1882420c3cf081d 0x1caa310c6230b9e 0x18c432c46238eee 0xae42fd883e9087)) (q (w 0x211e2f98618908b 0x1422424c2e10385 0x12c4211484b8b8e 0x213e2e18668909b) (w 0x18c432b4851881e 0x2156341884290a7 0x1d2c36ac7770da9 0x21662ef826090af))) (q (q (w 0xc2242dc2230385 0x15dc32d485d845e 0x1ade35b86ce90bf 0x1b3e2eb85e50cad) (w 0x21862f785f90fb9 0x1cc2431c22f0b6d 0x6ec1ae86f90ea6 0x219e2ce81c290cb)) (q (w 0x3a434c23f04c1 0xe6c428486b8192 0x8bc180439b872a 0x6ec35d86fa90a3) (w 0x21b61ed83fc8df7 0x1962437c5c90a11 0x70a438c2c50bf6 0xb2c17948738c6a))))) (q (q (q (q (w 0x12342fc83fc90eb 0x11e4245836490ef 0x1b4635d86d090f3 0x196a43dc1d50385) (w 0x21fe247887d8afa 0x196a440c26d0c35 0xf3c1f748838ada 0x221e316866c910b)) (q (w 0x1392444c63308a9 0x11ec1b2488b8906 0x223e2e583ee911b 0x21c237cc6f90375) (w 0xdfc2da4891890e 0x15fc11385be9127 0x225e16d8410912b 0x9ac0c881c10481))) (q (q (w 0x21e4416489984de 0x226e0a98250905b 0x16e2435c0d110d5 0x189c325489d8b12) (w 0x131a450c29d113f 0x4841d2845188a2 0x18ec2f644c78252 0x22962e2864a9147)) (q (w 0x103a453c5cb0499 0x1a4c30c48a98932 0xd7431187689157 0x20b2457c591115b) (w 0x1a8413848b187b6 0x22d634386189167 0x19ca45bc13509ad 0x7d42de48b98c62)))) (q (q (q (w 0x22f63b986ae9177 0x70a45fc0070dea 0x1cb2460c2b10586 0x22f61ae8007117a) (w 0x141a461c56d0c91 0xc441f548c58b82 0x3ec23d8454918f 0xacc16381c29193)) (q (w 0x2236247888c8567 0xb8a465c1530a11 0xb8e09481230516 0x6ca35cc6bb0d71) (w 0x9b40b385130b62 0x1aee05983f08b63 0x8f42f6828904bd 0x23360d982270386))) (q (q (w 0x1412467c56d0c8d 0x234e1f588d18b8e 0x23562f684530c79 0x70a434c0c510d1) (w 0x18cc31a83650b0e 0x2234159865b0cb2 0x235e09d83048b0f 0x16f246cc56d0b6d)) (q (w 0x236432348db8762 0x192a46ec62711b3 0x154428448df853a 0x4cc26a48e182a6) (w 0x9b413787a111c7 0x239624884610c36 0x124419588410f49 0x181447285f50986)))))) (q (q (q (q (q (w 0x1340fd81910a5e 0x210618887ca8f4b 0x11841f683cf0f6d 0x1e963d284c3017e) (w 0xfb2472c5790a21 0xa4c18248e7817e 0x186420c843291d3 0x18143d286750ba2)) (q (w 0xf94299852f0992 0xe7c2c083648f4b 0x69c475c5bd0b6e 0x644477c1c311db) (w 0x18dc31c81fb0c36 0x1e94339867b0ba2 0x14cc297804d0c0a 0x16f40eb85b48f4b))) (q (q (w 0x174420c867291e3 0x1862479c61b0c42 0x19ec33a84190ba2 0x17cc216861891eb) (w 0x16d4478858891ef 0x70c476861a91f3 0x1340c885d10c6e 0x23ee1d2834091db)) (q (w 0xb7c47688fd8ce6 0x23b6202804d03f6 0x7d447fc1a70321 0x23ee47d867a9203) (w 0x1814202804d11da 0x1f52476c5330a5e 0x240e30d88f30be6 0x17cc33984c30fa9)))) (q (q (q (w 0x18e447749058ba2 0x7ec33981910c6e 0x23be02688f50832 0x7d4483c6390385) (w 0xe942de88f10ce6 0x18644778341073e 0x1e944768903120a 0x14cc297804d0c0a)) (q (w 0x23b614e82f48f4b 0xe7c45d88ff0b79 0x14bc299804d0682 0x23be1cf85bc9177) (w 0x16da47fc1f50321 0x4cc47682071186 0x23dc3da4903853a 0x14bc30288bb120b))) (q (q (w 0x14cc29789029177 0xaec16a49038c4e 0x4ec18483071213 0xb5415583029217) (w 0x4ec48582230386 0x354077490d8316 0x24462a8819c921f 0x1e44489c15300c2)) (q (w 0x240c3e2817b121a 0x17d43d185f10fb2 0x14bc302861b0be6 0x22ec30d85f30fc2) (w 0x1e463d2852f0c0a 0x1e7a3d1c31107e1 0xec426c48bb8bea 0x243631386469207))))) (q (q (q (q (w 0x9b40d388dd0f61 0x14bc30288bb0c36 0x144a46ec4610a66 0x17d44404915919e) (w 0x245e2e183ec9103 0x2466313846111bd 0xc0a48dc7a30f75 0x1abc003491d8276)) (q (w 0x218c3d946af8d62 0x189c48c86470ada 0x1f0c23085330a5e 0x17c448a46b191ba) (w 0x218e0a581530ffe 0x2fc46ec5cb07d9 0x247e2f885109233 0x2fc48c8863049d))) (q (q (w 0x14c4297879d122e 0x2fc3d286b108c2 0x7d446c48638f22 0x14cc297804d0322) (w 0x245e3d187ca91b3 0x218c230862711b1 0x218e3c887a50d62 0xc1246cc8dd049d)) (q (w 0x1e8a46ec1fb03ea 0x2c248cc0bf08c2 0x17b4007863d08a6 0x70412a825b02e2) (w 0x18f4229812a9243 0x5cc00588990bda 0x7f40fd892104e2 0x18fc0c881bd0382)))) (q (q (q (w 0x3c2229c5f10c36 0xdec2c448998266 0x7d4491c5b70b7a 0x249e2a88350924b) (w 0x18fc0c881bd1249 0x249e0308926924b 0x191c2b684530a25 0xc2c40c44538c4e)) (q (w 0x24a628985170ada 0x114c3d881911242 0x492229c4610c7e 0x106c229492181f2) (w 0x186421984170832 0xf9429884c90c0a 0x1e443588863124a 0x13429785330f4a))) (q (q (w 0x14bc02689250be2 0x1e943c886b10a66 0x2496188835088a7 0x1ea4495c0610aa2) (w 0x186c2fa85f10f16 0x14bc302832b08a6 0x218c3d287910d62 0x1ac602e80ee88a7)) (q (w 0x16e40b883770649 0x1e46323856d0a26 0x1e4431388cf0a21 0x11841f2862704e2) (w 0xf84451479185ca 0x184c47f87908f4b 0x1e4619589268c27 0x1eea431c6fb0ee1))))))) (q (q (q (q (q (q (w 0x3aa3c8c78d0f22 0xc443dd48a381aa 0x134309879111ff 0x114c29885330a5e) (w 0x1e46136879e8c27 0x118431388df0c26 0x24b61b886468c27 0x247a497c9030b71)) (q (w 0x1840cf4931919e 0x1e7a49ac5511267 0x24de313846111be 0x68e0d181a91199) (w 0x984409823f001d 0x11840d1892e8353 0x24ba0d1c1330316 0x105c0d1819103ea))) (q (q (w 0x181449b85f50c3e 0x14c4299852f009a 0x70a0d1c13308c2 0x233c0d148cd8316) (w 0x68e23086270c26 0xfc2309c6a10f41 0x24de309892f817e 0x24c249cc0f90219)) (q (w 0x24da498c4610c4e 0x24c6498830b08c2 0x245a45fc8bf0375 0x118405f89178d42) (w 0x14c429789310c26 0xc92309c4530346 0x145c010893186fe 0x17d40b385b10a26)))) (q (q (q (w 0x18f40e081908b63 0xf8c11f83610bda 0x144c016800f064a 0x24de2f8804d123e) (w 0x24ee3138461119d 0x24ec2898167126d 0x14bc30286610c26 0x17c431f83e50a62)) (q (w 0x59c34389369277 0x191a49bc5f10a26 0xf8c11f85ed0c4a 0x17c40268171001e) (w 0xeec26c493d8ada 0x2340998789127f 0x1a8434385af0fa6 0x9c0c881fd03ea))) (q (q (w 0x145c1bf83250042 0x13449b85b1127a 0x9322d7c5f10c7e 0xa7405f85b18b8a) (w 0x1a1c3e948df91be 0x24f623088df126f 0x24f44a0c6870f61 0x181449d85af0d42)) (q (w 0x11841f285310a5e 0x1a8449b45af88a6 0x118412188df0c26 0x1bd40dd493788a6) (w 0xfb42e186468deb 0x24f62e085049277 0x118434387a30ffd 0x251603083509287))))) (q (q (q (q (w 0xd7248bc461122d 0xaa40e1472d8e5a 0x250c0d189168553 0x1e3a48bc5af08a6) (w 0x21043e5832b124e 0xabc0e149438d42 0x9b40d489478582 0x17d44a181a98316)) (q (w 0x114c02681a30c26 0x68e48b80b30b5e 0x184e2fa804d0351 0x250e1f585c30c95) (w 0x1a1c3ff892b0f39 0x2504059832b0c26 0x16bc49b89170346 0xc4449741a388a6))) (q (q (w 0x1a1c349880a8b5f 0x245e07d84548c27 0x144a497c637097a 0x223c12749378aee) (w 0x25260ec82609283 0x161a4a5c0bf049d 0x16f24a6c5ef0d26 0x62c4a6494f8d26)) (q (w 0x2b4120494d8676 0x90603781e2815b 0x144a4a8c13309ad 0xc2c1f749538b06) (w 0x9ac056812a92ab 0x2566349861a92af 0x256220bc4171155 0x255a4adc5ef0c0a)))) (q (q (q (w 0x6440fd81fd0382 0x223432c41fd809a 0x17b40fe827104a6 0x16dc2be83650c66) (w 0x181420c841b0c2a 0x7d42f7833b0a66 0x25344ad804d0322 0x19b20fec52f0a62)) (q (w 0x7f445544198b8a 0x105c2f7852f0c0a 0x7f629786050bde 0x1a20bc45f07d5) (w 0x3c220dc6ab0d52 0x7f43e046a9817e 0x251c13041a38346 0x1aae4aa851683fb))) (q (q (w 0x11844a6c0bf1069 0x256e34387c292af 0x1edc1e7832b1152 0x25760d187c108a6) (w 0x18c433a495f8d26 0x258e219861892c3 0x18144ae85ef12be 0x13241f281a30a5e)) (q (w 0x25761e784128347 0x241647789050681 0x18140d18533009a 0x218a4afc1f50a5e) (w 0x19b40f98591059a 0x1340c849658cd2 0x1340d3890492cf 0x181430d81a30a66)))))) (q (q (q (q (q (w 0x257c0c885ef0a5e 0x54c4884905809a 0x241634989049223 0x13443585f50351) (w 0x18f4343867a8353 0xd8c48285330c0a 0x257e0268341074a 0x22744b4c3230a2d)) (q (w 0x17b41ef896b801e 0x1814129825912be 0x17d429885330a5e 0x7ec0e081bd120a) (w 0xd041cf835f03ea 0x8fc4b54253809a 0xd7c435826312bf 0x25ae2fa8341073e))) (q (q (w 0x3c4b6c1711139 0xd7c2f683df12df 0x95c2fa8341073e 0x6f40fa825312d6) (w 0x14bc2998531120a 0x18f212bc605009a 0x94c30d82570d0e 0x24142fa852f0c0a)) (q (w 0x1341a083630382 0xcec21688b084a7 0x17d4026825304af 0x1342fa825684a7) (w 0x14bc30a88ee84af 0x185602683410a66 0x98412e823f12dd 0x9544af48b18bea)))) (q (q (q (w 0xffc28785b884ab 0x25b4007817507be 0x22c430a825504ca 0x17d429885330a5e) (w 0x6f448281a910d6 0xe7c1af825303ea 0x94e02682570682 0x64212ac06101dd)) (q (w 0x6a602681a904a6 0x1ed2129c49909a9 0x6a60d481a38346 0x230a12bc0bb01e1) (w 0x4ec17f4615853a 0x17cc026882c90d7 0x108a416c3db085a 0xcec41648b18922))) (q (q (w 0x3dc085482d8346 0x257e026834091df 0x3e431e80ad0bd9 0xd8c1d483a50256) (w 0xf3406a82cb12be 0x12644548415102a 0x198441687c10f6e 0x241429886050656)) (q (w 0x2b60d185f30352 0x9320d1c06f011d 0x1dd436941a9914a 0x2b6056895a8a63) (w 0x135a31ec0730221 0xeec45b46d38776 0x229603080f0905b 0x1e7245bc1390f11))))) (q (q (q (q (w 0x22a23c9c7930932 0xb7c33e495b87aa 0x2b422987c092d7 0x23dc1a040ad920a) (w 0x241634987de88a7 0xd4a4b6c0fb0215 0x1184325496f80a2 0x25ce1ed842292e3)) (q (w 0xa36147828d0bd9 0xa3e1ae86230e95 0xa1c16444a5894a 0x188e31c896a8593) (w 0x193a154c2b50551 0x23d447d496b8ada 0x23d6026819103f6 0x23ee31b88eb120d))) (q (q (w 0x62c47d84b70ce5 0x1814297890111ea 0x2b43dc804d0a66 0x23cc2e888fc91eb) (w 0x13430288f50c36 0x14be3e185330a5e 0x1fda299c14b04a1 0x23ce29780ad0d3e)) (q (w 0x23ca47ac3db07fd 0x141a297c52f0d0e 0x23ee12788f38b92 0x23f62de837b0b6d) (w 0x25d62f9842d0c3d 0x25de20985c70a4d 0x14624bcc5630c35 0x75412f497b8bd2)))) (q (q (q (w 0x25f60eb86570bca 0x18724bfc21f060d 0x186a4c0c5f30862 0x18142ae89838d3e) (w 0xf84253841e930b 0xaac15d81c2930f 0x262e25b86769313 0xfba4c6c22b0611)) (q (w 0x5d412f498f9082 0x21920dfc1bf047a 0x14aa4c8c58d0b1e 0x1a7c31049938b8e) (w 0x263615a898c932b 0xb524cbc5630f75 0x266618183090456 0x13b24cdc4b109d9))) (q (q (w 0x13ba4cec3bf095a 0xb2c40a499f890a 0x268e2f8861e9343 0xb524d2c6050ab2) (w 0x269e18183090452 0x9824d4c07b0409 0x3e414849ab8bca 0x25ce21589728523)) (q (w 0x26b600e801f04b9 0x195a4d7c0f90215 0xcc420949b18aee 0x26d634e88909367) (w 0x8f443dc1f710f5 0x99e184826104ce 0x25fa4dbc5e10ce9 0x17a412f497f85ae)))))))) (q (q (q (q (q (q (q (w 0x165433949b98ba6 0x174c2f482629377 0x1ae635c8006937b 0x13dc2ab860d0a75) (w 0x27062798528937f 0x20da4a4c94904c5 0x1a643e84837895e 0x27161e480929387)) (q (w 0x14aa4e3c0250221 0x272e19889c989e6 0xc1a4e6c9070ce9 0x25724e7c14305aa) (w 0x11fc1fe49d18662 0xaf415681c293a7 0x275e27b853493ab 0x241a4ecc6270cd5))) (q (q (w 0x276e33d86770b3a 0x18242ca86231092 0x277e2f0851893bb 0xb7c33b49e18caa) (w 0xc0a4f1c9070386 0x19ea133c2b904ce 0x1ff233cc6790bb2 0x76c0ba467b8622)) (q (w 0x181c47b49e5804a 0x25d6303897491ef 0x25a24a9c5f712a5 0x150c4e549698bfa) (w 0x27862fb89e09397 0x269a4bec2c312f9 0x127c1cd49a7827e 0x1ad635a80068737)))) (q (q (q (w 0x1a356c6ad000d 0x1bc40dd40078d66 0x1bc637981ba8d67 0x8ea0ddc6f70375) (w 0x1c2c11d46f38e1a 0x1c2e387823a8def 0xd7211dc7090475 0x1cac1ae47098e52)) (q (w 0x1c3e397835c8e1b 0xd72394c73106b9 0x1cfc1ec435d8e66 0xf6639e83d88e57) (w 0x13d2397c75909e9 0x1d5c27a47318eaa 0x1b2e3ba86ca89eb 0x1d9a373c7750dcd))) (q (q (w 0x1dd435947338eea 0x8ee3ba823a8d67 0xf62384c7750e11 0x1ddc36143d98eea) (w 0x1b7e3bb86de8d87 0x1d7a39ec7770e85 0x1ddc356473f8eee 0x1bc63bb86f08d5b)) (q (w 0x1c3237bc7770ded 0x1ddc398470d8eee 0x1b863b986e08e63 0x1c8a375c7730dd5) (w 0x1dcc37947238ee6 0x1afe3b686be8de7 0x1a381c76d0e05 0x1db40dd40078eda))))) (q (q (q (q (w 0x1c3e3b6870e8377 0x1c92363c7530d8d 0x1d4c39c47258ea6 0x1d0e3a987468e73) (w 0x1ad23a3c7530ea1 0x1d4c39446b58ea6 0x1b9638f86e48e53 0x1b22377c71f0ddd)) (q (w 0x1c7c38b46c98e3e 0x1b6e38f86da8e2f 0x25f2383c71f0e0d 0xd84410471f8bf6) (w 0x1d4e2e4824e8ea3 0xd923aac15311f5 0x54c28547578b36 0x54c437824a8eb3))) (q (q (w 0x8e411b88be8ebf 0x94412681510ecf 0x15e41e285b48edb 0x1dd60ef86588ee7) (w 0x14240e6837110c9 0xcc43d547778a0e 0x157c2ca85b69043 0x25f619986ae91f7)) (q (w 0x279e208841507ae 0x13924f4c54d0f75 0x15343fe49eb877e 0x27be185840093db) (w 0x97a4f8c58b0cd5 0x6fc11e89f38052 0x1c7c0fb81c3037f 0x99e13383090606)))) (q (q (q (w 0x22f238fc9e50221 0x14224fac3d307a2 0x2cc2e3825d0296 0x9324fbc3f107d6) (w 0x75c439488f911e 0x18720ebc65b0cb2 0x21ce30385f3085a 0x27e60bf8181117d)) (q (w 0x99a4fdc6310ced 0x5d2133c2b90bf6 0x97c130802903ba 0x27f632d86590bca) (w 0x6fe11e81bf04c1 0x8a6114821d0385 0x221a4ffc2cb05fd 0x198c2e64887892a))) (q (q (w 0x27604e80f49403 0x18d4501c23d0521 0x115c3128658940b 0x135a503c4d30cda) (w 0xf844644a098cce 0x2c2464c6330976 0x3dc11f83e301ba 0x8a43bd40b1818a)) (q (w 0x282e00386cc818b 0x2dc01d8a0d81b6 0x3c4077819f017a 0x28460a2877a941f) (w 0xfaa27ec4fd0b99 0x28140624a1388b2 0x28160968131060a 0x285622c849509a9)))))) (q (q (q (q (q (w 0x220a50bc60b13f5 0x14042e64a1988ae 0x287616e87c29437 0x99250fc45709a9) (w 0x1962510c0b30296 0x6ec38a4a238c6a 0x285a512c2a70e2b 0x289e34284c305ba)) (q (w 0xc9a514c1390ef9 0x17941bf8265005a 0x33c32c865b0802 0x28ae1ed85fb091a) (w 0x1234516c0cf07f9 0x3441fe4a2f8bf6 0x130425d83649463 0x28d606a84229467))) (q (q (w 0x28de030831106a9 0x27ea51cc6850609 0x115c1f64a3b8d0a 0x28fe16e8304947b) (w 0x290603c806f0111 0x28e650e8a390f85 0xa8a521c46109b1 0x291e3598a458e22)) (q (w 0x29261c08027064d 0x180406781110802 0x1be413d866a9497 0x192a526c729094a) (w 0x182c33e4a4f8c56 0x37406f800e94a3 0x7a40f5866a94a7 0x7a40f5866e94ab)))) (q (q (q (w 0x2966342885294af 0x16ea4f8c62513e1 0x285a52dc66b0b16 0x1a6c52c857f05ae) (w 0x297605980f094b3 0x67252fc27704b9 0x298602980ef0076 0x298e347813b147d)) (q (w 0x85c2ba873f0dfd 0x234a532c1cd06da 0x295c5328a678622 0x28e426781310266) (w 0xae40968207146e 0xb1413b89f69473 0x4cc0ca8a391082 0x1d742ba4a398f82))) (q (q (w 0x7341b68a658e12 0x29ae1e888c694d3 0x136426a838d14d2 0xc1251cca3914ce) (w 0x1ed2533c57f05aa 0x29a615c869b1456 0xf6c24682c51495 0x4cc0968a690f8a)) (q (w 0x29b60e68a6494d3 0x19a251fc68f147d 0x17042798a6f8b22 0x85c0db81c70eee) (w 0x29c638686ff0ed2 0x85c539c6b30df9 0x29de00c850a94eb 0x28e651c8a690f81))))) (q (q (q (q (w 0x15fc32b89f10b75 0x1a6c18282cb05aa 0x1cd6384873493e3 0x30a534c1cd0ae9) (w 0x22e253cc41b0d82 0x18342ca8a7b8d02 0x3c253ec7bd0f86 0x28444f84a7f8032)) (q (w 0xec410382b90bf6 0x29643e149f18776 0xae42fd849114b3 0x27c626a84d913e2) (w 0x298406d86d106b9 0xd7416686fa9503 0xa4c3d9820905e2 0x2a040a581c714be))) (q (q (w 0x3c407780b3012e 0xe340ca8061076e 0x140c4934a81892a 0x1b2c06d8a61007a) (w 0x25c0e685750eba 0x2a0e03080ef01e2 0x142c06d83151415 0x3bc078809714c2)) (q (w 0x1bcc37a4a0b80c2 0x286c4934a858502 0xbc45428a0d007a 0x52c0aa8a5f0526) (w 0x129422184451416 0x2a0c3d98209041a 0x3c407780b3012e 0x6541218061076e)))) (q (q (q (w 0x13544f88a81071a 0x19aa4f8ca3909b2 0x27c43e04a1b8b22 0x85c383835c93e3) (w 0x191c52a81c90ade 0x189c44f84950936 0xadc51f87c29473 0x4cc09687b31503)) (q (w 0x4cc0988a391507 0xa5c4324a85840e 0x227c0e48a551472 0x15bc24a84d9071a) (w 0x164251cc6270c8e 0xf452684ff0a56 0x2dc06d8a610076 0x28e402e80f101de))) (q (q (w 0x1b3444f81c914aa 0x1254394876f0e1e 0xe3431386470ade 0x4061476f89b2) (w 0x1b043668a4d81b6 0x3bc04b87090e1e 0x90c51c805d01e2 0x15bc24a84d9071a)) (q (w 0x1b363b786270c8e 0x15c43b7c1c90c9d 0xe3453584a49473 0xc5c4694a6b89b2) (w 0x29ae5358a878ade 0x2932544c297149d 0x18407880ef012e 0x1bf436186cb149b))))))) (q (q (q (q (q (q (w 0x1b0e51c82170dfe 0x140c506803d124d 0x3bc0ce809702aa 0x18a4323806101e2) (w 0x28fa365c38d094a 0x1b2c26c4a8b827e 0xda449e86468d97 0x79c365493d8ade)) (q (w 0x136449e82430d86 0x1c9438246c3950a 0x1b1c35b8a4c8d97 0x1b0c1048a890df2) (w 0x1b0e5428a390486 0x1b0a363c4ff0b99 0x13643668a6b0776 0x29d2361c9f1150a))) (q (q (w 0x227c40a8a5704f6 0x1c161038a828d9b 0x2a0a526c14b14bd 0x135409981310d9a) (w 0x81c4f88a390d86 0x1b3653e87c08d87 0x27024f8c03d0a55 0x3c251cc1eb03ce)) (q (w 0x141a535c059017a 0xe5c2934a7d89e6 0x29fa546c391150b 0xec4f84a7f80b2) (w 0x2a3e2ca85bc93e3 0x29da548c4f30a09 0x12fc1b24a7782aa 0x214c52c844b0706)))) (q (q (q (w 0x1f0c2fd82b9107e 0x1eca52cc7c10f66 0x2a563e08a938d36 0x142a54bc37314c9) (w 0x11b254cc36f06e6 0x1c3c3578745016e 0xb443354a9b8e5a 0x10fc04d83d8953b)) (q (w 0xb1452f409b87ce 0x281c1658a04953f 0x1f043d985fb0572 0x1b0c26684d1152a) (w 0x281e2bf82d4940b 0xae45088a670cb5 0x115c10387c10f66 0x28340a58a609423))) (q (q (w 0x15b42f28a7704ca 0x196c32c80b3012e 0x17ec15c80ef01e2 0x28443e087b300ba) (w 0x179432c4a1188ae 0x28443614a6784ca 0x29b2502ca05152a 0xf41a94a1186e6)) (q (w 0x3bc0788097141a 0x132c099819902aa 0xb343b48a1a9543 0x29f42e088650e1a) (w 0x2a8450dca990a0e 0x1b0c21e849b1422 0x2a86502820d0412 0x29a4551c6fb0ec9))))) (q (q (q (q (w 0x2a9e22c80c2954b 0x2a9c554c3b310c9 0xbc416681bb0d8a 0x2cc04b8a5f0526) (w 0x6640aa80ef01e2 0xb940ca82430296 0x135c1b5820d0412 0xb344434aa78266)) (q (w 0x2592508caa51422 0x28442838a7d0b82 0x170455285069423 0xe3c3378669059a) (w 0x135c553836b1422 0x82409986c31542 0x19b2502ca05041a 0x1f4a508c2cd0c5e))) (q (q (w 0x202a550c6810d36 0x296455087d10d1e 0x2a861b9850494b3 0x2962533c5fb14cd) (w 0x13cc4f84a59940a 0x2aae1628a66954f 0x1b32556c3db0801 0x283455387c30986)) (q (w 0x3bc078809702aa 0x296450281330332 0x29a453e81868d9b 0x1ae435687650dd2) (w 0x1840ce80f1012e 0x82412a8a9914c2 0x1b9c0c34a058266 0x142453484f30eba)))) (q (q (q (w 0x16453f819d0a16 0x1b345308a99140a 0x296410481330d86 0x26c05080ec8d9b) (w 0x192427f85cd07b2 0x1bf453a828104f6 0x4c42668217102a 0x189c52a845b08c2)) (q (w 0xed4537409b838e 0x1ac10b80830996 0x1b1439986bf0e06 0x30c01c8aa70d82) (w 0x3bc078809714f2 0x71c0cc81550136 0x189c52a846308c2 0x26e03083528073))) (q (q (w 0x13343348a710726 0x116c231813109a2 0x36a1dac62714aa 0x13cc0c386ed0d6e) (w 0x29e453f83d98a12 0x3bc27fc0f1012e 0x29843138a55033a 0x1b162b8850a8d7f)) (q (w 0x126c26b838f0cd1 0x15c40e486488dcf 0x85c02e86be8e07 0xed437387090dfa) (w 0x118c23082430072 0x189c3818a5508b6 0x30c38486c08073 0x55407780f1012e)))))) (q (q (q (q (q (w 0xb3417843b58332 0x286c43286450d7f 0xe409986e7076a 0x116c23184610486) (w 0xe6313870314aa 0x18041ed80cf13dd 0x1c1601c8704876b 0x1f0a363c6410d8d)) (q (w 0xecc1a947338986 0x1b0401e8709140b 0x3c404b80c314f2 0x118c121870501de) (w 0x5540cc846108b6 0x1c1604b8a788d83 0x67250dc02d001d 0xc02c8a7f07b2))) (q (q (w 0x296638288a487b3 0x2984230824307b2 0x82409982550266 0xf6636186cd0d82) (w 0x1c0252cc24314b1 0x7340c382170dd6 0x142428581e709e6 0x296402c8a7f033a)) (q (w 0x82c27f819c8e03 0x954121870100ba 0x13fe1038a8314c2 0x1c0a380c3bb06a9) (w 0x13fa381c571118a 0x118401c86c107b2 0x5d201cc6c30d9a 0x288407843d98afe)))) (q (q (q (w 0x1eea27fc05314c2 0x7343b740398072 0x1c6437382d28d83 0xbcc13d88650de2) (w 0x165433e46c385ea 0x1dbe0f689328d9b 0xbd414f82f30d86 0xbd4231845b0c86)) (q (w 0xbd413d8a248c87 0x74c50546c385e6 0x1b0e17a86c3029e 0x23160aa80590341) (w 0x190c361876f05e5 0x1a0432c46438486 0x190a361c5fb0c62 0xec38246438072))) (q (q (w 0x1dbe0cf80ef01e2 0x1dba505c14b0341 0xe412188c500c2 0x6840598a4c8edf) (w 0x1f44162806101e2 0x28862308039032a 0xadc54a8a670f81 0x18407880b31416)) (q (w 0x190c01c8a2108ae 0xd52321c76f08c2 0x4cc3e28061076a 0xf6c0678400876b) (w 0xd5418587b51417 0x288622b84d100c2 0x46c07680b30215 0xadc212841f01aa))))) (q (q (q (q (w 0x173c2ea86010872 0x1841a9832b1442 0x4b422b84c9076a 0x297a08dc64309a2) (w 0x28dc08d43b58e3e 0x142a08dc64309a2 0x28d407746438296 0xda41b688d28e3f)) (q (w 0xfac01d89f49443 0x28841d980ef033e 0xc4407880bd06aa 0x46c01c876f00c2) (w 0x28d6119877a8edf 0x2936098812d1502 0x14942c8827b10c5 0xecc334866d03e6))) (q (q (w 0x140c1a88355099e 0x293444f86270c8e 0x1840d0814f033e 0x29363b5859090c7) (w 0x28841d9803f1179 0x28dc1a883d107a6 0xc44030819f07d6 0x1ed454a8a2a94b3)) (q (w 0x18bc3354a2b8f82 0x29be2cd88b894c3 0xb0c538c57f10a5 0x4cc3d942c38bf6) (w 0x3a53fc76f14f3 0xf0c0474a8181ba 0xcec1d74a8380fa 0x130403e83c30b2e)))) (q (q (q (w 0x29644318a2a955f 0x4cc53f88c5056e 0xe601c811b0ede 0x46e1b4836d1031) (w 0x4ec4ed822b0609 0x15ca3b7c68f05ba 0x1642431c7290ec6 0xe43dd4a2b8ee2)) (q (w 0x18a432540398aa6 0xd4401e8a0c94b3 0x1afe14b86be94ff 0x2ac6104820d0df1) (w 0xbca54fc0cf153d 0xb143614ab3859e 0xe601c87b6956b 0xd9255bc6810585))) (q (q (w 0x17ac5254ab9898a 0x2aee08889e504ca 0xb4a01cc0390f7d 0xedc26c471d8e3a) (w 0x2afe0308354957b 0x10a2560c5e10cf9 0x1d042364ac387b6 0x29ac54d4ac58e12)) (q (w 0x219227fc4ff01e2 0xf441f54ac79422 0x2b2e31a865c9593 0x2b3634782d713b5) (w 0x8ac10f82d71399 0xc541a849cd8d1e 0x2b462798508959f 0xb540e1821f11ad))))))))) (q (q (q (q (q (q (q (q (w 0x196c32c857f0c6a 0x2b4e1b6864691af 0xc1256ac90f0851 0x108256bc233027e) (w 0x7fc0e14ad98656 0x178431a853b0a6a 0x2b6e32d86590afe 0xc9a56ec06d011d)) (q (w 0x2b7e1fe83ff06fa 0x22a570c00b0192 0x22e03e83c30272 0x278a571c6350cad) (w 0xb0c50b88b90402 0x2b962cc853c942f 0x70c460857f0cad 0x2ba6185835095cf))) (q (q (w 0x181c1ed842d0e3d 0x1b160a786c48e3f 0xedc3628a1510c9 0x3a362c3550766) (w 0x106049808f0082 0x27940b581d50272 0xec41dd82650ef6 0x179407883550166)) (q (w 0x2c44ed86770582 0x1b162a886c495d7 0x13fa51bc551146d 0x23a27fc4d508b2) (w 0x8b40378107023a 0xec41dd877b0272 0x278c07883550166 0x1a1c57582e1128e)))) (q (q (q (w 0x283a08ec6070bea 0x118454486c50412 0x154434987c10d8b 0x1b162a886c4941f) (w 0x28dc26583b309fd 0x115c22f88710bca 0x24d227fc2c50aa2 0x1ef40478181040e)) (q (w 0x123c1b28aaf00fa 0xc4007806d0222 0x3ba247c1391192 0xeec3bd848f141a) (w 0x2cc05b80bd0762 0x1f0416280f106aa 0x2c408e87c30d8a 0x154438f87b511fe))) (q (q (w 0xe403081950f76 0x287c1fc411d8f66 0x33c1be83fc891f 0x12ec260848f06ca) (w 0x12442fa83db085a 0x1f0427f84d4891f 0x23fc3998a0f0d8a 0x1eec3d9848f0f6a)) (q (w 0xe42fa811d0922 0x178429b411d80c2 0x157434385950ce6 0x19cc2f08534891f) (w 0x123c2ca80ad09ff 0x276a247c6870aba 0x125439446c585c2 0x1254396471f8936))))) (q (q (q (q (w 0xecc26b49358936 0x284e1e88a12941f 0xff250fc45f1579 0x23da55ec3db085a) (w 0x118426a4aeb8d0e 0x1a4c162887e95db 0x2bc6260836495df 0x1362579c3a70cf9)) (q (w 0x87c0e143b98772 0x6fc4858af58456 0x17d43508195056e 0x47601c811d04d6) (w 0x10a2161c2c305ad 0x1f0257bc0d50656 0xa4c4a14af988c2 0x1a8453c49f793ee))) (q (q (w 0x266257dc11d0072 0x29e4135812d056e 0xe601c811d15f6 0x14ec29a81ff0321) (w 0x7fe06483fe823b 0x3a4f9c9f304c1 0x189c3344a7987c6 0x70c16f867495f7)) (q (w 0x2bf61168221120e 0x20ca57fc59b11f1 0x1eda580c57d0912 0x1ec04740398072) (w 0xb8433a408f8442 0x33c0fe4b038b3a 0x2bf657e85bc83fb 0x99245ac6031169)))) (q (q (q (w 0xf6412f43f787ee 0x17642ef865713e6 0x2c1602f870087b3 0xecc1a7839109ad) (w 0x2c2602a80ee960f 0x1412585c29f05e9 0xc9a586c30f0ade 0xcbc1a74b0f86fe)) (q (w 0x2c4e54684d69623 0x206258ac7250ec5 0x149a40cc56f062e 0x2c4c58bc38f0716) (w 0x2c663b485929627 0x107a108c21105e9 0x2f41f84b1b8972 0x14bc29b4b1d8632))) (q (q (w 0x180c33085350a5f 0x2c8614e8648963f 0xd02591c3a70685 0x107602583a5083a) (w 0xffa592c1310da5 0x1a6432a4b278be6 0x2cae248840e9653 0x1952596c47f07f5)) (q (w 0x18cc597c5f70aee 0x18242ca89cc9663 0x2cce1988924939b 0x187259ac5790a29) (w 0x15b42824b378d26 0x2cee2bf865a9673 0x48259ec68512c1 0x1a5c30e4b3f80f6)))))) (q (q (q (q (q (w 0x17bc59b4b418bde 0xb5c1814b378c0e 0x1e625a2c98d1687 0x1a6c3c74b478a8e) (w 0x2d264de85168f1f 0x144a4c9c9931019 0x186a5a5c57b02da 0x157430d4b4d8c0a)) (q (w 0x2b429b4b4f8c0a 0x13dc2894b518a6a 0x2d56343897896a7 0x247a5abc3cf1019) (w 0x10925acc55909ee 0x1a4c4bc4b5b87b6 0x180c2f88b5496bb 0xafc246883e96ab))) (q (q (w 0x156427b8b5096bf 0x7445324b618c0a 0x35c06c86b896c7 0x1cb41ae89e716cb) (w 0xe6e1cd839c96cf 0x2d721cec5f112f1 0x20ee2f885771076 0x26224bcc6e10e59)) (q (w 0xb74181867903f2 0x27ea0fcc90b0276 0xc442844b698c06 0x21b6215886c96d7) (w 0x13525b6c47f0cb5 0xbd25b7c45b0926 0xfb2360c29f0d82 0xfba5b8c43d0886)))) (q (q (q (w 0xac1fe4b73817e 0x2dde2f98b7587f2 0x974130823f1435 0x2de609980ea9437) (w 0x139250dca1b0801 0x167433c4b7b8d3e 0x19e4101812896fb 0x25ee4bd82648407)) (q (w 0x1a645bfc3c909d5 0x1b3630486cc9703 0x19e24ddc6091375 0x26c25c1c59b0966) (w 0x154c1a84b858bee 0x2e263068424970f 0x9725c5c2bf0cb5 0x10025c6c16704d2))) (q (q (w 0x12dc33c4b8f8a1e 0x166c26286789723 0x203e2fc880e9727 0x3c25cac6311605) (w 0x1a544484b9780be 0x108c1d284249733 0x181c21684229737 0x2136217884c973b)) (q (w 0x18625b4c67f16d1 0x10c44e94b9f8c0a 0x157430c4ba18bde 0x2e7a5d2c6051747) (w 0x158c30c4b9f8ab2 0x20de06f8836974f 0x2ea620f804b0845 0x2eae06f833d0841))))) (q (q (q (q (w 0x181c1ed842d1751 0x17bc30388aa975b 0x2ebe43f83249157 0x18625d8c0df0851) (w 0x2ece303842f0d3e 0x12421784250baa 0x2ed6303833f0a76 0x5ca5dbc3c509dd)) (q (w 0x181424745858b0a 0x2ee609e84e8891f 0x174c58fc595163d 0x2ef612c85129777) (w 0xc9a5dfc5d91731 0x8525e0c5770afa 0xcf421446fd8dfa 0x17642f18ba8867b))) (q (q (w 0x2e3615b8b8c9787 0x2b8a5e2c05d01e1 0x7dc2dd4ae38aee 0x22262538888978f) (w 0x11525afc5f916bd 0x13b25e4c4a90c6e 0x178c32a4bcb8d1a 0x17e41bb837b07f2)) (q (w 0x2f3e1f08ba8979b 0x187a5e8c47508a9 0xa741254bd38ac2 0x2f5e23088de97ab) (w 0x2f661e380710125 0x2f6e2fa826b0c35 0x2e125eec2c510bd 0x2e525efc631058a)))) (q (q (q (w 0x2f863058b958d02 0x145250bc681142d 0x167c2db4be38296 0x2f9e2cd85bc97cb) (w 0xfaa5f4c343083d 0x17c45ae4beb88c2 0x2fb61f0842296bb 0x217a5f7c57b0a29)) (q (w 0x1a0432a4bf18d32 0x2fce2fb86310aee 0x18725fac1f10b25 0x25625fbc5ef0cfe) (w 0x2eec30d49598bde 0x11fc2fc83f89777 0x2fee34f898097f3 0x19725fec55d12b1))) (q (q (w 0x12cc5374bff88ae 0x30062bd851294df 0xbc2601c3f50a2d 0xefc57f4c05853a) (w 0x280a57fc68d06be 0x70c483894705be 0x301e11682211407 0x1084211833f14f1)) (q (w 0x86442d4a798c1a 0x166410d85b690b7 0x6c2604c65b0566 0x14d2605c18b0436) (w 0x18341a04c0d8c12 0xd72607c5370a72 0x211a608c373087a 0xb40b948478862))))))) (q (q (q (q (q (q (w 0x144c48f81d91827 0x15dc42f86550bc2 0x7c40c24c158d26 0x135a60bc5270a56) (w 0x196a60cc35301ce 0x2b2a60dc2bf0d36 0x250a565c1c30566 0xf844444c1d88c2)) (q (w 0xa140e1488988e6 0x77e32c865503be 0x192400b86b91821 0x307e125864b049a) (w 0x2c6a3b3c7670499 0x192a58dc60b07c2 0x7443274c218542 0x205a611c2a10496))) (q (q (w 0x2cc4524c258932 0x30a62b68506984f 0xfaa615c457119d 0x213c2084c2d97fe) (w 0x30be2be8852909f 0xc92618c5eb04c5 0x18244b04c3382e2 0xdc41a74c358b2a)) (q (w 0x30e6387872a986f 0x10a261dc6870c35 0x187a61ec67d0bc6 0x12643344c3f8ad2) (w 0x118441a4c418c4e 0x31162b986489887 0x2b92623c6090ced 0xe7c6074ae58316)))) (q (q (q (w 0x25fc1544c0f8a72 0xd024bfcb45131a 0x312629b8b45874e 0x220a625c46107d9) (w 0x123432c48838526 0x178c2004c4d8526 0x31362fc8c4c989f 0x13ba628c59d13a9)) (q (w 0x18b42e64c538742 0x11b61b5846c98ab 0x22a262bc49911c5 0x3166373838b0b86) (w 0x2eee343855d1775 0x2c7a62dc13305e9 0xa4c50c4b1f8aba 0x25be195896e9433))) (q (q (w 0x16dc2df83a30b49 0x317601683248747 0x317e2be83c50b7d 0x274a630c2bf1709) (w 0x274e1ed85f90856 0x2922631c2bf10fd 0x17cc55e4a498bfa 0x2e761ed8b9c957b)) (q (w 0x2fda61ac6811869 0x18245dd4bf78c06 0x318e34d8c629777 0x2722505c6011415) (w 0x15044e049c98a82 0x319e2a08aa698cb 0x2d42545c2331515 0xde45e64b518c0a))))) (q (q (q (q (w 0x2136303884c979b 0x20ea571c5f715c5 0x1804518483b8d26 0x2f7e3408bde9463) (w 0x2b92605c55f1815 0x11dc3a84ae58abe 0x31a62a08a7c8ea3 0x2062570c60115c1)) (q (w 0x18040fe481988ca 0xf662e783d883fb 0xb0a4fec5fb13f9 0x180450d42c38d1e) (w 0x30562f88c149437 0x1c0a573c5fb15cd 0x157c6044703838e 0x14e42ed853c9813))) (q (q (w 0x14f61ef8ae08a73 0x2882543c465150d 0x158c60a4a2186d6 0x24f61b5893c95c3) (w 0x285a08dc4650235 0x153c3fc4a178c16 0xe040864c158a92 0x117c1ae4c6b86fa)) (q (w 0x13cc4654c6d88b2 0x31be2438bdc9197 0x196c53385e3171d 0x33c162848d0cb2) (w 0x10040168b0e971f 0x21c4533865b0bc6 0x17e424680cf058a 0x2d1e2a98b4698e3)))) (q (q (q (w 0x1d62639c5411195 0x15343af88c71432 0x31d63b585929433 0x231a63bc159049d) (w 0x14c0ce4c79879e 0x1a0c45c4c7b8302 0x2dfe3468b7e98fb 0x31fe2bf822d0b7d)) (q (w 0x44251eca3d0ca9 0x21c24f2c9e5027a 0x2562438c63308f6 0xdfc32d4c818ad2) (w 0x236e2c588da9907 0x144c642c37d18b9 0x321e2bb883b0a22 0xcc41eb80d70825))) (q (q (w 0x322e21a84e89913 0x13cc646c3310a4d 0xd3c1e689ee991f 0x1a146234c91881e) (w 0xd40c24c478c62 0x325606b84109927 0x103c06b83371179 0x1d2c2514c97902e)) (q (w 0x24b41f54c998e1a 0x71c0af4c9b88ca 0x327e2d1867c993b 0x22e2629cc5309d1) (w 0x12142754ca18cfe 0x10ac5fc4ca3878a 0x262e16e898a97f3 0x1caa652c0bf0ea9)))))) (q (q (q (q (q (w 0xa7c325472b8886 0x8460978210994f 0x2c25880dd14f1 0x18b424e86689953) (w 0x127424f88649957 0x32be2a6834e995b 0x100232fc2370cbd 0x1352658c5d30bce)) (q (w 0x1ef2659c4d706d6 0x32de3dd8cb58a82 0x32e6236870f0e89 0x27c435a86ed0309) (w 0x1abc3b54cbb812e 0x22a41c983330b22 0x1bac0c24cbd901a 0x180c6504cbf8dea))) (q (q (w 0x2dae2798b6a9943 0x330630186051009 0x45608781150221 0x93a641c37d1905) (w 0x314459e4cc382a6 0x6c400f81ac98a3 0x6c64668538803f 0x3316384874108cd)) (q (w 0x331e24f832d081d 0x92a0ddc1bb0e39 0xcfc29d471d82ae 0x1cb2664c60d031a) (w 0x1642665c4970926 0xc3445e4ccd83d6 0x93c2e488e0999f 0x334624c881491c3)))) (q (q (q (w 0x14da669c0450681 0x13429a4cd58aae 0xcfc5d84cd78a6e 0x173c2ef89f29763) (w 0x1a2c301867493e7 0x336630486748d17 0xc9266dc6fb1455 0x304c2884cdd8056)) (q (w 0x182459e4cdf8a26 0x12c02382e2967b 0x338e2a9893299c3 0xbca672c48109d5) (w 0x10bc1a04ce78266 0x2fe61ed8bf899d3 0x11fc2fc83db16e9 0x73c0e9850699d7))) (q (q (w 0x33be14e82ee99db 0x1882678c2db1019 0x8e44fc4cf38d26 0xa741284cf5846e) (w 0x33e618888ca99ef 0x191a4c9c3311325 0x97a67dc62908ba 0x68267ec5cf0bbe)) (q (w 0xa7460e4cff80c2 0x340e31386489a03 0x305c682c6b50dd9 0x342622d89909a0f) (w 0x26a685c1530495 0x171c6464d0d8762 0x2fc4474d0f901a 0x17b411a824a9a23))))) (q (q (q (q (w 0x344e0238342846b 0x2fc68ac31107dd 0x346605d8c769a2f 0x239a68dc0b51179) (w 0x8dc1254d1d88c2 0x34862c686689a3f 0x643824d238936 0x2fc188888e9a4b)) (q (w 0x12c421584e69a4f 0x1c0e38188be9a53 0x56a695c4811a51 0x11745644d2d8dc6) (w 0x103a698c3111a5f 0x34ce19883d5093a 0x227a69ac2391419 0x8340d04d37998a))) (q (q (w 0x1cd41de4d39829e 0x35c05b80ec8e6b 0x55418c85089a77 0x60419c89c88633) (w 0xd541b784d89a7b 0x1ab437f4d3f876e 0x350610a805b00aa 0x197a6a1c2cd14c1)) (q (w 0x7b40cf4d458532 0x18a421e86469a8f 0x205c07188349a93 0x18ac14c86489a97) (w 0x30160998c049a9b 0x1be26a7c30f069d 0x326a6a8c2cf059a 0x17042944c9b879e)))) (q (q (q (w 0xee623183b89aa7 0x35560f681f30a51 0x23860a9831111c1 0x212e46383111095) (w 0x1e8c2e382490a11 0x3640764d57918e 0xfc0cf4d5980a6 0x6c0d04d5b806e)) (q (w 0x357e34189fa9abb 0x7b413d81cf0df1 0xbd40cf81a10d6a 0x38c07280d905e6) (w 0x1ae419c84129ac3 0xcc4ae4d6396ca 0x35960c08339033e 0x1c2c140827d05dd))) (q (q (w 0xfac60885049acf 0xe44222872d062e 0xf3c6b088170826 0x359c2e680b7017a) (w 0xf3c6b186b50d5e 0x13cc6b280b7017a 0xc5c55083ea8a0b 0x27241c985929543)) (q (w 0x29a463481971382 0x304651c87650ee2 0x1be41ae849d1421 0x31a40cb89c10b1a) (w 0x1ad43b28c1114d2 0x34f4104820d1ac6 0x13cc55080b7017a 0xe5c4e04a69879e)))))))) (q (q (q (q (q (q (q (w 0x14243968c97032e 0x1be454483e908ba 0x13cc104820d079e 0x2dc05e86af0d6a) (w 0x13cc69e8aa114d2 0x121c5554197879e 0x11042e64a698d32 0x325c19b8a849557)) (q (w 0x30461c98afa950b 0x1cb264bc49f081e 0x2a161e786af150a 0x1d16387874508d5) (w 0x22e26b2c1410f11 0x11aa6b3c5950c12 0xf3c68a4d6986b6 0x35b625b8b7e9ad7))) (q (q (w 0x141612185051ad5 0x1412599c0611665 0x104a0cbcd6b032e 0x14165b286b91ab6) (w 0x6e40f682a705d9 0x39469c819f030e 0x117421e881701c6 0x1ab41ae87130dd2)) (q (w 0x249c199832d0d5e 0x28dc18888c71442 0x2f412183cf0a0a 0x117452c41b9816e) (w 0x1ae439d83bc854f 0x28844938333065a 0x2dc05e8a370622 0x2a6a0dcc1b90426)))) (q (q (q (w 0x231c1998a21087a 0xe4405e83cf146e 0x35ac0cb81b88e27 0xe2c22c872c832f) (w 0x135c2078cb309aa 0x288426c41b9879e 0x6e424b8ccb18da 0x4cc06c8b650d5e)) (q (w 0x2f40cb813304aa 0xd720cbcd6b016e 0x19220dcc6b91a62 0x65c3c6473b8ae2) (w 0x1c4c51081b8832f 0x2dc05e8391146e 0x296636187d28e27 0x17ec52c883f0f85))) (q (q (w 0x295c6a34a59858a 0x135c31782d101ce 0x11ac52c86690cde 0x1c2a073c63f08ae) (w 0x79c0c34a578502 0x39a52cc19d0342 0x117c22c838b0726 0x205c1e7840f18da)) (q (w 0x26d43dc88c70e92 0xb141328a5f0bca 0x2cc0cb860f0bf6 0x52c1e7871916ca) (w 0x2f435686e914b2 0x2ccc6b580e501ae 0x1f0a073c81701b2 0x1ecc15b877b1516))))) (q (q (q (q (w 0xe4c1ca808315f6 0x2a1c0dc806b0716 0x29640a780e70f82 0x1ab420d86e90d7a) (w 0x35ac05e80e301ca 0x103c06b80d91666 0x39e0cb83cf102e 0x13341ae86db026d)) (q (w 0x104c075805d0722 0x2dc454280d71a76 0x34f4073819707da 0xf3c2798aa10632) (w 0x1ee431889b48373 0x1f421cac7b30f86 0x1740d04b33854e 0x140c10380c500bb))) (q (q (w 0x5243268691060a 0x1f043e187b9056e 0x9e41ca8b33143a 0xfac2e6870b04fa) (w 0x124c21e8445093a 0x6e405b8a850d6a 0x13cc69e83191542 0x39c0cb8243079e)) (q (w 0x3ac5b28c6c8373 0xf3c1f684cd092e 0x1ae402980ec84f3 0xb2c4ec431996ca) (w 0x124c24e8394950b 0x104c01f819c872b 0x2962550c0d900a6 0x1ab420986e901ca)))) (q (q (q (w 0x2f41e78aa10e26 0x8ec5224713816e 0x140432685cd04fa 0x10f422283eb0a06) (w 0x9ec36386488477 0x1be42c88a6114ae 0x14060a7862714aa 0x19da522c1970f65)) (q (w 0x126450e87c30d0a 0x177c2f289b50f72 0x12442fd82c504ca 0x1da4280846a936b) (w 0x1c3439485050e82 0x127424f835d0e12 0x1c4c05b80bd079e 0xfac281890c8a03))) (q (q (w 0x2a1c38983cf0a02 0xc1404180c48a03 0x494348806b01f2 0x1f0c15b86bd0292) (w 0x38c072841b0f72 0x104c50e80d501b2 0x32641c8838d0732 0x2a1c05e84910a02)) (q (w 0x52c4da87c10476 0x2dc389814f0166 0x20e1e782431ad6 0x193c323862b0545) (w 0xd742818717018b 0x20c230849707d6 0x26d43e08a870476 0x1c4c0a5814f148a)))))) (q (q (q (q (q (w 0x6e46b580b3016e 0x65c12183cf01ce 0x121c64540838f1a 0x311a073c1490d3a) (w 0x1d04235414f85ba 0x57c0db870a832f 0x1b8c2208a590b9a 0x1841968b670dd2)) (q (w 0x2d9435686b50e5e 0xdbc20780d901ae 0x8ee34c8c6e8373 0xa8e3dd8bdf0f85) (w 0xe6619883130371 0x1d74280c62b1889 0x1c4e22e870910ca 0xfba38bc62b0c91))) (q (q (w 0x103c12183ed0732 0x61a1ccc817079e 0x32740af819f036a 0xb4c176418794b2) (w 0x57c0db81b5039e 0xcc40dc42d3993a 0x1a443dc41b9881e 0x287415b83050f86)) (q (w 0x1b8c198818685db 0x39435686b50dd2 0x35c06c8399017a 0x90c1e78817081e) (w 0xe341ae43998106 0x29162068b650136 0xa8c599c49f0e11 0x133431f846b0e82)))) (q (q (q (w 0x311e29085cc988b 0x65a637c27d14c2 0xa0a0cbc7090e26 0x1d7429886b3013a) (w 0x17242e086490ae6 0x65c1cb85270f82 0x1ecc175820d05d2 0x79c266840d188a)) (q (w 0x5400d81a1033a 0x2dc41b78a4514d6 0xf3c1f6808307de 0xa8c3e0409d8732) (w 0x8342b986f10e2e 0x1c3424f87b305d6 0x27452c86e90e7e 0x6840ce81e714d6))) (q (q (w 0xdbc52280150036 0xe645b88d5907da 0x2761e783ef0106 0x11ac3e18b330e81) (w 0x14c622b863f108a 0x9ec13e8c4713b1 0x83c3138865032e 0x1d3c52c81370946)) (q (w 0xd7438786ef0db6 0x6740f384cd079e 0x1f04176849f0342 0x81c266812d0a62) (w 0x29ac04e82e50342 0x20c52280150036 0xdbc6ac839916e2 0x2761e783ed07de))))) (q (q (q (q (w 0x27604e806101d9 0x2ac410682970a01 0x332c23587b31ac2 0x106c3a087630d5e) (w 0x36405e80b70d6a 0x31bc1784197887a 0x2ac40ce82cd0c5e 0x128c3d98d61193a)) (q (w 0x65c1ab845f041f 0x1d2c0718399087a 0x1ad43718187079e 0x39405b86ad0dd2) (w 0x20c06c809d017a 0x84c1de41978486 0x26c3d982d30342 0x2914665835b093a))) (q (q (w 0x1cdc38c86af081a 0x36435686b50dc6 0x38c107427d8486 0x1ad437181870e96) (w 0x36407286ad0dd2 0xd641b484d90486 0x65c1f5827d06ae 0x2f41cc8083079e)) (q (w 0x27407280e3016e 0x1a40438a34832f 0x4ec1768111040e 0xd741c6849f056e) (w 0x1932034c457087a 0x6840af81d1039e 0x1f0409d82ed040e 0x2914222849d072a)))) (q (q (q (w 0xb941218ccb00d2 0xb54103830480d3 0x5b409d869d0342 0x26d43dd87b90296) (w 0xfaa043c2b70f82 0x21c232890d06e2 0xd641ab83cf0946 0xfac1b484d8810f)) (q (w 0x1a41ab808718da 0x1abc3a586e3032e 0xf3c35686b50d72 0x2f405983990106) (w 0x39407180d9016e 0x32745504069813a 0x21e37285050d72 0x1ad437486e3030d))) (q (q (w 0x18419883330d5a 0xf3c05e80b70826 0x90c041809d00d2 0x67464e819e80d3) (w 0x27615b8a8a8107 0x3b2034c0690f19 0x3c20c3c4130692 0x9e42668197802a)) (q (w 0x83e1e783ef07da 0xf3c13cc18707dd 0xb4e322825084fb 0x2ac449981ed05dd) (w 0x8dc12286f90f66 0x1d2423584410b9a 0x53435a84f50632 0x1ab4374833114b2))))))) (q (q (q (q (q (q (w 0x103c06c80d70692 0xfbc1f681b906de 0x2d9a176c3cf102e 0x35ac19682ed08ba) (w 0xfb41f7836f081e 0x1c5415242ed879e 0x94411b81c9054b 0x1e7a18cc7a11296)) (q (w 0x79c18c82eb04a2 0x1e9c6b687788633 0xbac40a82510f62 0xc643d9812f05d2) (w 0x29ac0ce81a1025a 0x115c17680150036 0xba61e783ed07de 0xba4176c0bf0f3d))) (q (q (w 0x74c2ba42e980d2 0x1e7c652815304a2 0xdbc40b8b650eca 0xc661e783ed07de) (w 0x82c0cf81ef0109 0x11042e682370df2 0x534235806b026e 0xcc41a284f514b2)) (q (w 0xc640dc834901e2 0x2d943a486b505ca 0x1af435686e90db2 0x36420780d70836) (w 0xfb41f7836f102e 0xcb45b3406b879e 0xfbc1b7806b08ba 0xbb41e7840f07da)))) (q (q (q (w 0x2f418983ee80d7 0xf3c174806b010b 0x29140c3406b80d2 0xfb41f7836f16e2) (w 0x1c2a035c06b079e 0xaec4ed41878d6a 0x4f464541b98ede 0xd72174c3e503df)) (q (w 0x127424f86271936 0x1ac03482ec8633 0x1ac1e7808480d7 0x21618b841680d7) (w 0xd6e5b2832d06b9 0x8dc0e481e70549 0x252c128819d0342 0x3c4099835b0036))) (q (q (w 0x116422f84610692 0x1e7c05f83ed07de 0xd6e1e78817081e 0x287451d80c50f5d) (w 0x4cc1f587a10a06 0x71c0778609099a 0x14140298aa10f56 0x1abc3888b651ac6)) (q (w 0xf3c665870906ba 0x1ec424984970922 0x83c05b80bd0932 0x2161e7808506b6) (w 0xc0a062c13309b1 0x4ec15f868504ea 0x2a2c3bc439585ba 0x193c26c82930262))))) (q (q (q (q (w 0x3143d083950f5e 0x31b41f5836906e2 0x2dc042808706ba 0xf3c3d8820f017a) (w 0xd6c2498499092e 0x21603580690c1e 0x214043c0bf041d 0x1a6034806b06b6)) (q (w 0x1ae14d815704a1 0x345a042c0690f19 0xa7c39d435b879e 0x168c1708960872b) (w 0x1a3464543998c12 0x57e0af819a888b 0x66e189832d1179 0x357222fc27f0b99))) (q (q (w 0x15b432144a3802a 0x682280c65b14ce 0x2242008c011002e 0x141631887b90d06) (w 0x942298c6e914b1 0xd722bac14d0536 0x19bc33683930c5a 0x19360e681a08c87)) (q (w 0x19bc31683930e89 0xc4450c46bd8cda 0x13e03c804e8db3 0x1c2e317827b0cd9) (w 0x1c3e2ca84f71819 0xcb438447118aae 0x11ae1b7846b0e82 0x1eca389c72909e9)))) (q (q (q (w 0x11743964715857e 0xa6468f473788ca 0xd5e1ab8d688e77 0x278239fcc610f51) (w 0x1d2e14987418a66 0x1d3e2bb8bf10d32 0x1d2e2bb874b10bd 0x66e18683330335)) (q (w 0x1dbe34c869b0f91 0x3362448c2390d71 0xdc42b9494b8b2a 0x33524dac64f12c3) (w 0x278630484f70b2a 0x1ee250cc5e10a21 0x155c2884a458d32 0x53c3d54b3389ee))) (q (q (w 0x15ca0a7c7a10f62 0x7b44ec4c4583a6 0x190427e4c4783e2 0x190615b830289fb) (w 0x2e02630c5c50c91 0x2e043bd4c6f8282 0x1a60ca80689703 0x2dc18b8d6306b9)) (q (w 0xf3c58e83ed07d6 0x28a609d8a28993b 0x4c4420809d0ef5 0x2d94209803701de) (w 0xc5c396835d0d5e 0x2c741f683eb016e 0x124c24b84fb079e 0x1a444bf409d8f86)))))) (q (q (q (q (q (w 0x19024bfc13d04d2 0x9a43488a1d0276 0x2143e187b90f66 0xbb41f6409d813a) (w 0x1ec204ec09d079e 0x26344e7464191ce 0xb5a4c6c6a5045e 0x32961838309056a)) (q (w 0x86411182a91685 0xaec16b42a9994a 0x2d0e11783070612 0x59c2b285ff1691) (w 0x1a3c09d82a89693 0x2d22154c08504d2 0x2fac621830b0166 0xf3c154880b0ffe))) (q (q (w 0xaa60428269013a 0x25fc0598b8d0fdd 0x2e343ff497f810a 0x2744bf8b498166) (w 0xf3c1f682a9010a 0x298c2ce8988813b 0xb74347822f0cf2 0xf3c32080850922)) (q (w 0x58c600409d813a 0x58c5f742a98aca 0xcc1a9497f8aca 0x27604e87b2971b) (w 0x247650e87151239 0x32740a74beb8d0a 0x2fc0428beb04d2 0xf3c24b849307da)))) (q (q (q (w 0x7e20a7c491013a 0x39c3d341f98d0a 0x9a40fc4beb87ca 0x183c2028beb03f3) (w 0x20d405f80850922 0xbfa0a7c09d029e 0x8f409d82d510b6 0x2cc12e826102c2)) (q (w 0x39a5f5c20f04d2 0xae45f587f707ca 0x10140a786410bf6 0x274248860f079e) (w 0x7e439f40e7810a 0x18c40428491017e 0x39c1e783ed0d0a 0x2d241f6409d813a))) (q (q (w 0x214073809d0c82 0xb0c428409d879e 0x1eca073c6850572 0xb845be409d813a) (w 0x21620fcc8c1029f 0x219c33e42c38b9e 0x1be233ec5e5047a 0x305a342ca890d82)) (q (w 0x1b4017473f93e2 0x2146281815c805f 0x1a1417a81e905e1 0x219e14e864e90b3) (w 0x104a5a4c79f0f82 0x2d9407786b9006e 0x2df61e78133016e 0x64249849706ba))))) (q (q (q (q (w 0x92a5f5c3cf07d6 0xda40624bef8b8a 0x20d41e783eb17d6 0xd4a5f5c09d018b) (w 0xe441c6841301ca 0x20d45f583cf1932 0x59c2ff897a9803 0x15b41498c790f76)) (q (w 0x2cc6008d49054e 0xf3c1f5830b106a 0xf3c1f5830d010a 0x156c3de497b8f82) (w 0xe441cb85150a4e 0x52c2818c990f76 0xa9c2e285c10496 0x2d2414e856d0c96))) (q (q (w 0x2fac034878d0f3e 0x2744bd83eb0616 0xdc45a44beb879e 0x2744bd83eb17d6) (w 0xa6c37c4b49879e 0x2fc3d74beb852a 0xf3c4bd83ed1692 0x25ee05f87a68f5f)) (q (w 0x192a5a4c7650ae5 0x32762818c0197de 0x329641e8bf51391 0x145266ac69909d5) (w 0x1eba66cc5650aee 0x1f0c04e80c50a0a 0x80e17082029a3f 0x1244307840505d1)))) (q (q (q (w 0x3144bd84870d06 0x27468f83ed0c82 0x327a04ec7af079e 0x3a062c60905c2) (w 0x3e407b81c300e6 0x2df2174c1110216 0x21143d98641817a 0x31b423084570f82)) (q (w 0x1b0a3d7c09d092e 0x83a0fcc68103f2 0x4f4222420f8f5e 0x124430787b9088b) (w 0x27422b840507ca 0xf94222420f841e 0x2d0a222c60f080a 0x1ec04446c38d22))) (q (q (w 0x83e107879e8f5f 0x111622b84910889 0x211610d82270385 0x21e3dc8087041d) (w 0x70a107c2b305d1 0x42c0378b4381f2 0x21a5bec2b30222 0x572043c09d088a)) (q (w 0x106c28181d10dba 0x9442e2801b0c92 0x36406b8d11049a 0x1eca04ec069017e) (w 0x305a222c78d0d86 0x21c3e146c389e6 0x327e13487b2810f 0x1f0268fcd4b09a9)))))))))) (q (q (q (q (w 0x1e7c2308457156a 0x327c3cf4ab59a3e 0x2d940cb83ee993f 0x2ad20cbc3cf0c82) (w 0x8bc1824641810e 0xfbc0cd840e956b 0x116440b80bf01ae 0x190404383cf129a)) (q (w 0x347e37486c28c83 0x2ae269dc3a70ce5 0x5242224ab9897a 0x190403487b90f66) (w 0x1f02222c085193e 0x1a343dc45058a0a 0x9740b089e29a8f 0x79414984b70586))) (q (q (w 0x2146a5868510b2 0x103c01e86b50166 0x25c1e783eb0032 0x11146a38817106a) (w 0x141404386410f72 0x12dc0f746858c82 0xf940f7c68d080a 0x351e22b88598c1e)) (q (w 0x1e7c32086850f72 0x66c31484488d0b 0x2f435786d701e6 0xf41f683eb1512) (w 0x205c06b83cf081e 0x352c22b81ee9a97 0x1ee4282860f07ca 0x21c307868504e6)))) (q (w 0x21e22282e50c82 0x21d20f7c3b106a9 0xa7404e4445840e 0x141632087b8813b) (w 0xfb2320c29b0e39 0x141405f83cf1a8e 0x65c6364087810e 0xcbc13309aa))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(8,468400752277233669),(15,8560118009301034123397),(23,7231862348606625349765),(28,1026920227353051177),(32,62870636594530877306929284),(39,7305658333200229924999),(46,468400752277356561),(52,544992735355641897),(53,454899300049461268),(65,722988418703555085364703068164),(66,756671264831758421),(67,9408406997672353521749),(69,113809185407112),(71,936844940499099788),(77,57179973926953),(78,309521583664703038490090577943),(86,1121523314164293729),(88,14429888659),(98,1148555359436914863),(115,9408978994412817653929),(138,1004423675800354956),(141,68725181653069),(142,74357498236005667501834374),(167,140754602934447),(175,5922721126019523290836145675747332),(195,2140056527769685770244),(203,29319919505400516942766103),(205,3320805793169309999122),(209,7674638263316085088398),(212,563000534983155732),(216,71939646596761015184359593),(220,9445881518899099869374),(221,567488191557648428),(223,73752887558569537844977832),(235,77380587606836832189685934),(239,77380587633871626241040558),(247,114905944981512),(252,1148557008100360373),(254,959367887847833774),(255,73752444949314404689027219),(257,9445881505701805949078),(263,9335043388883304874118),(264,35738154803217),(276,106115355779217),(282,619044377583625474082601345060),(285,139103590686901),(288,8707709976289488437393),(297,572010485164728352),(298,2751725590),(299,29139205685253),(302,846777897163456660),(307,633901773084789919550507647136),(316,391859902328520724),(318,47834460241940),(326,9076897086833086128283),(327,192970331111500),(328,1126004373065261234),(337,139100368650340),(338,4575080794195117850668),(339,68725584339004),(340,1099004218327802025),(345,16980091054),(353,1112492474403037332),(356,9298023808193998979227),(361,4612176961917619044372),(362,12953575596),(363,140200686117036),(365,69825297276990),(369,76774980764684476340158606),(372,8117414164830398611590),(374,12080291861),(396,15053115190025522962517),(414,74357129229057803783684231),(427,1567320846489067599),(429,55531176370229),(430,224306412503116),(458,563017030409134125),(460,1153061709319823535),(461,38387453479846891496267846),(462,1153058410315161784),(465,77380624464302782478155950),(474,5030602148861532873849428419805332),(476,563003284902903825),(492,633901773785923822537653264552),(507,604181540181999570305777287332),(509,990910679573102740),(513,9261364524272049627284),(523,436895898602676292),(524,69825297104947),(525,213856219611140),(526,14966907031),(528,999917878962077846),(531,1148557009912430812),(546,105015239254048),(552,9371954918370892693659),(553,633900564823228747904940826758),(559,441397847553171506),(565,37480242601799905857560645),(566,12839492372788973043793),(583,1148554809681100897),(593,468412297619251205),(594,4649007398023202455628),(611,628941247698974383220416757902),(634,222108194734179),(638,37782953708079925550424114),(639,633902378211985201893505482950),(640,5192923322692562900758818080989252),(650,1062977070777794724),(653,1071984270166614182),(663,616568497283720817802066059390),(664,118478567704390695104086022),(665,90713736257556),(668,1071984270166769830),(670,1026939476591943827),(698,292763115857453076),(706,71637304344289428509073540),(707,1153060609204011182),(727,55531511914549),(728,67623992074260),(777,141303955308668),(778,1067421839351357493),(784,1153058409375531192),(785,1148553160883421371),(798,8117414164280642797701),(800,454899300049502253),(801,15053115172981817532478),(806,4021858607171692167176),(813,1153060608667254972),(815,46733271195701),(828,1153061708313116862),(829,1135032458745126981),(830,77078097798420458015973548),(837,9408965514403885097150),(849,1157562001754161216),(852,46732801212424),(853,604184865318429912083324354580),(854,216055242866692),(855,218254266122244),(856,22542136033297),(857,213858904293420),(858,222652312633348),(859,3318039),(860,224851335888900),(861,81919790981188),(862,314474250221092894978391728190),(863,572025876515348512),(864,563000535318634528),(865,88859885128368867581952006),(866,9445881518899099721900),(867,37782953708079925550268453),(868,3350805),(869,2662705),(870,1148555359436914878),(871,1153060608666992819),(872,3350807),(873,53332622442513),(874,3219739),(876,633901769136772302178475221033),(877,3350817),(879,3219749),(880,3252517),(882,3350821),(883,572024229395554336),(885,3252519),(887,3350823),(888,216057927548972),(889,1787960941393371154),(890,217707194990636),(891,1769946542883889170),(892,222105241501740),(893,224854020571180),(894,14314894102872073764880),(896,468427692124020744),(897,2535558722512147150374194114510852),(898,3099287204209620992004),(899,3350833),(900,213861052039244),(901,69825297096763),(902,216060075294796),(903,1148545463832322246),(904,140203236565190),(905,3763586205431351590988),(906,16980090944),(907,68726724984891),(911,1824027674583752780),(913,3252549),(914,3318085),(916,222657145061452),(917,14757823148216879308818),(918,217709342736460),(919,224307217989731),(920,216060880781411),(921,14967038078),(922,3542180230654153293840),(923,1783494178157273166),(924,3318097),(925,68723436593188),(926,3219805),(927,88859885128367218314510359),(928,5192923327529778987898149756379156),(929,3318109),(930,4575224926977527496780),(931,3318111),(933,77380587539282838314983444),(935,76473007712841929865994260),(936,1153060607526371541),(937,54429382639636),(938,3984965149811403989012),(939,140203773345996),(940,3984965149812410720297),(943,3837377668281373466665),(947,18135842856281024290144260),(950,18135842856281025699545094),(951,141304223498304),(953,9445804950009323200717),(954,77380587633871627382128813),(955,2109620692289712716710386317246500),(967,1157564203729944616),(968,136901614182452),(969,9371909852130196578344),(977,55531511914516),(978,74357940935341591244529842),(983,6494042131851214160008),(1030,56631157776466),(1031,1139548160517644476),(1032,101167217877125),(1033,846777897163497605),(1034,69827377741886),(1035,51682885672982),(1036,68726255427661),(1037,56631157776406),(1038,563003286044123168),(1039,923346238124015764),(1040,1035926876180766772),(1041,2147663889),(1042,123710025089228),(1043,15101321420),(1044,51682885394454),(1045,117107988676740),(1046,53332622712849),(1047,77380587570808037050065044),(1048,1067469668241670228),(1049,9445881522748330311893),(1050,50583374045204),(1051,9408852906269715611783),(1052,1157564209166024768),(1053,1139547610292125880),(1054,495453140528439366),(1055,9408979022452780179644),(1056,1026926273861558336),(1057,9445881522748867182780),(1058,12483698857),(1059,9445854497302006997205),(1060,140200551858348),(1061,468429892758446116),(1062,1121520016703504534),(1063,572017632124526614),(1064,88255606532848564664836100),(1065,9445881522748867313852),(1066,9408979022453115945148),(1067,2875675),(1068,9408852908462429626453),(1069,106115355779241),(1070,9445602263833815359648),(1071,1153060608197492924),(1072,139104663568468),(1073,4021840617514677665836),(1074,3320765255823988736044),(1075,563009333223759925),(1076,1098981675520925843),(1077,869299194305118384),(1078,9003024538847128756372),(1079,468429891147554852),(1080,140754468692149),(1081,1153058408234655928),(1083,1139529467276443796),(1084,14832804046),(1085,105015844151461),(1086,1153060607593390268),(1087,140754468577468),(1088,9445854497302006636713),(1089,1153060607592603709),(1090,47834460618772),(1091,69825498669118),(1092,1139534415481462938),(1093,77380587521269540660576461),(1094,16980353230),(1095,382843355748802580),(1096,1842001388075270148),(1097,9445804950007913750725),(1098,9445872504002324045993),(1099,572008835561537558),(1100,53330676187144),(1101,454896551270359060),(1102,623993719446414914264226988204),(1103,69827377725500),(1104,572025878327337013),(1105,10133700628),(1106,2751725588),(1107,45633759518740),(1108,572010484829143110),(1109,1139547610493419735),(1110,201766424133708),(1111,4095636601008770613294),(1112,9076770979996205498463),(1113,1157562005848490152),(1114,1148554810553598168),(1115,139648782286864),(1116,9445881522749001547998),(1117,16712114228),(1118,3320765255821304053764),(1119,2140029502323630850052),(1120,139100905971886),(1121,130300517498940),(1122,468429889805295621),(1123,55531511914578),(1124,16980336855),(1125,3837386693623106936873),(1126,1040433780048076967),(1127,130300517498972),(1128,486445941139333188),(1129,3984965149814021595204),(1130,5152356035465265054677792481231003),(1131,9445872510600199282876),(1132,414377898519330836),(1133,1153049059767738449),(1134,9445602263833211363488),(1135,563000536660975669),(1136,454910295165706260),(1137,53332622934081),(1138,9003056068993060806852),(1139,50583239802933),(1140,9445602264932790042685),(1141,77380034150470326601253037),(1142,562985691106377760),(1143,990895282853150867),(1144,1153052362061512877),(1145,486445941139071012),(1146,9002984003701568995476),(1147,1153058409375523029),(1148,77380550686333686760734924),(1149,9445881513402145570985),(1150,1153052362061488304),(1151,15301517381),(1152,101716705206406),(1153,114905475416096),(1154,1157562007659970644),(1155,140204578291884),(1156,12953575613),(1157,140750441873584),(1158,69827377856604),(1159,10133700616),(1160,454892702174330888),(1161,55528894308390),(1162,604184865318429912086009036892),(1163,1126021967399051474),(1164,563005485268770869),(1165,125350500278292),(1166,9445872482560236306496),(1167,9187541525778134745284),(1168,999903583431557270),(1169,77380550686333686760472748),(1170,468429892288561160),(1171,55530035380265),(1172,604184865318429912086008791125),(1173,55531042029609),(1174,563017029805252677),(1175,140202498285778),(1176,130306356584580),(1177,57177826205734),(1178,1783495277937418316),(1179,9335151507164830122148),(1180,990895284665188492),(1181,563009333223923732),(1182,563007134804615245),(1183,53332488224785),(1184,382843355278901268),(1185,563000536661000252),(1186,57179302821929),(1187,12685058222),(1188,9002839869819446468756),(1189,1153061709118496958),(1190,50583374045237),(1191,9335174028461703037104),(1192,53332622835777),(1193,9335097462319832473764),(1194,108307600261140),(1195,563003285574426677),(1196,1139547611433074872),(1197,572010485097619526),(1198,47834460635158),(1199,117661570228391),(1200,1639370194458026028),(1201,633900564823282801547037819092),(1202,38387896237737305700835372),(1203,109413085282471),(1204,8560320698775009263749),(1205,130300517253180),(1206,990912327162527892),(1207,109410601730128),(1208,563017030140862524),(1209,9076811516241478590614),(1210,1121523864994226360),(1211,4058752127208035762198),(1212,161084493905996),(1213,1008905279020638229),(1214,1787976885586771972),(1215,125907236135081),(1216,9445854497301537136824),(1217,9187586568371679535288),(1218,1121530463137833144),(1219,9076811514592278274246),(1220,12953559214),(1221,9445881521099733999809),(1222,8301904129064598577312),(1223,8412580035474758303764),(1224,38387490413869084560539692),(1225,468430992404308006),(1226,1121523865665339576),(1227,16712015972),(1228,1153027620096901280),(1229,9445746394417134698656),(1230,9445746394417134690464),(1231,9445746394416664912032),(1232,105011884302430),(1233,9187586561774408368312),(1234,1121523316177961144),(1235,1153027620096901265),(1236,8781505959783715618961),(1237,9261364506677715837076),(1238,846777897163235461),(1239,990895284665188500),(1240,9445872513900345073852),(1241,56630687973398),(1242,110016861721360227189096492),(1243,9445881518900173889726),(1244,1022420481855627428),(1245,1153061709118496990),(1246,1022418282630906004),(1247,1040457422433992870),(1248,495453140528439334),(1249,1157548812178260032),(1250,8301827554674377588872),(1251,8117414159882596286597),(1252,544992186539229222),(1253,56631627538470),(1254,140203236270257),(1255,9445746381770670342316),(1256,56630687997974),(1257,1139534415213011092),(1258,139101174472878),(1259,9076870068535266418886),(1260,69827377872958),(1261,9445881518899099844780),(1262,1153061707843354796),(1263,9261364533069014925476),(1264,140203236565158),(1265,9445881518899099713708),(1266,68917073743762315646640276),(1267,1787980734951243780),(1268,15301812329),(1269,9445746397716005191887),(1270,1135032458745421929),(1271,9003002017000365129797),(1272,468430992672219143),(1273,1112492474403037317),(1274,3136320334185749331972),(1275,455616642962511951453179519044),(1276,31131979875570177766735876),(1277,9445881522749001416894),(1278,633901773084911518939671339176),(1279,7121289990348714803263),(1280,4685972948162437439538),(1281,140199880671404),(1282,468427692862652424),(1283,139104127295679),(1284,4685972947612547407904),(1285,990910129817288885),(1286,387322213545590788),(1287,53332622827552),(1288,69825297129531),(1289,53332421550148),(1290,572010485097603104),(1291,1148557008100319413),(1292,9261364533069216522436),(1293,544758000333941088814342766726),(1294,12953575550),(1295,53332018831392),(1296,468429892288651341),(1297,9445872510600199241915),(1298,4575067281746565644332),(1299,140204712845505),(1300,10805051408),(1301,1837529677708247086),(1302,9003002018649834406069),(1303,1139529467276443829),(1304,8117540287063797440645),(1305,14967038156),(1306,12953460752),(1307,55531042111529),(1308,468430992873758767),(1309,9408979023552426025150),(1310,633901773896676370955582980116),(1311,1148524020469465248),(1312,6494033124651959386247),(1313,563003285440167968),(1314,17249050720),(1315,2361457992901419450412),(1316,134704470204557),(1317,68916889244808477129744544),(1318,1783486482179801134),(1319,68725651243067),(1320,9408965508355497582782),(1321,14429642884),(1322,69827176046639),(1323,1819488887564034066),(1324,88859885123832280323784710),(1325,77379960255384546129690686),(1326,9999482888),(1327,74960485212607560323203220),(1328,69826370846779),(1329,140200686092464),(1330,4575283472122610548780),(1331,77380587498732848476881044),(1332,1139534412930908308),(1333,46731995906053),(1334,4575283472122610548785),(1335,9445881522749001441487),(1336,9445881522748866920621),(1337,167679415926828),(1338,2361444477154332344336),(1339,3984965149810598518789),(1340,8523395679932774531204),(1341,1148557009711120606),(1342,486445941273698340),(1343,31435244456218456838176772),(1344,118207634522244),(1345,932341890627543180),(1346,105011884302446),(1347,563007134804648013),(1348,68725651284027),(1349,140200686092433),(1350,468430992672809039),(1351,9445881511203122577584),(1352,486445941273698372),(1353,17249050688),(1354,17247993920),(1355,4575283473772683313196),(1356,468429892825489444),(1357,307037240588845604124800106500),(1358,96114288681857373589422126),(1359,76473708635058141132030116),(1360,3837314625581896466439),(1361,200664764760108),(1362,37480722140567033904218156),(1363,468430992873545735),(1364,29319771904421380357472300),(1365,441403896880578610),(1366,9003002018100078477460),(1367,127008023109777),(1368,1819489987478298665),(1369,571992890025566240),(1370,9445602264933595422880),(1371,140204712566957),(1372,17114587340),(1373,4949472510447700955404735215829140),(1374,1121517267924459668),(1375,57179973910569),(1376,9408947493957323702462),(1377,9076798001594171441302),(1378,4575211414528975290444),(1379,314465183056012789434441646124),(1380,50583642480708),(1381,9335151509363248971948),(1382,1148553159809441964),(1383,468429891281420293),(1384,468430992873914404),(1385,563017029805285453),(1386,74357129229057803178737672),(1387,1153027620231151761),(1388,999917878961684551),(1389,5192923330552646993319381700231356),(1390,7674638256168252850309),(1391,73752887684684622807072900),(1392,9335174023513095176360),(1393,1153060608197230779),(1394,1108012515215138985),(1395,9445872513896452366510),(1396,108308875231240),(1397,1148554809748152533),(1398,563003286044188704),(1399,139104932700341),(1400,122610177990860),(1401,77078245480477032680317118),(1402,12953534641),(1403,9076798001593969074199),(1404,138544975421525),(1405,69827377872990),(1406,77380661402830224840327313),(1407,9408974512256620175567),(1408,1153061709319676109),(1409,1153061709118619823),(1410,57181114761233),(1411,468427692862636064),(1412,2147663879),(1413,562985690770808864),(1414,563007134804754509),(1415,130307430326404),(1416,468430991464718404),(1417,3837386691975785865248),(1418,2990405),(1419,468430992672694351),(1420,1765480330611507246),(1421,1148538315999994054),(1422,55531511914501),(1423,140204444541154),(1424,563017030878896181),(1425,131407076188294),(1426,6510329873),(1427,9187451443338951557268),(1428,9335178535360133865692),(1429,122601385640006),(1430,9335065929974743072916),(1431,1153060609606852828),(1432,1153060608197492955),(1433,1099008066954502340),(1434,1044961021390258340),(1435,1139547609419669688),(1436,1067410293070250052),(1437,1153060607593250989),(1438,9408979019154983493822),(1439,7010550965915685666961),(1440,9335174032858675683512),(1441,11678351515),(1442,131406002446470),(1443,126455112474729),(1444,1837528578062385196),(1445,9003056068993060610221),(1446,9445854496202495418552),(1447,1153058410180960440),(1448,9187550532977523703905),(1449,9003074085041173471396),(1450,140204444524728),(1451,56631157776469),(1452,1121526065091354820),(1453,9076770979996407218326),(1454,1139547611433050296),(1455,140204712829121),(1456,1121527164602982497),(1457,4575283472122610548773),(1458,224855966539780),(1459,3468393257657849970692),(1460,1148557009912316094),(1461,468430992874053668),(1462,9445872506202488479932),(1463,563003285842878496),(1464,52232909922324),(1465,46734747664437),(1466,9003002018649834406021),(1467,9187469459386929922181),(1468,53330676203540),(1469,9187491980684071469264),(1470,9335043388883304874129),(1471,9408852909568585629841),(1472,9335065933273747423248),(1473,1153061707440578750),(1474,1153060609606852796),(1475,544974042382540808),(1476,8523368657784919343254),(1477,1153060608667254977),(1478,468418346409451527),(1479,9445872510600803426485),(1480,1153061708313141438),(1481,140754602811582),(1482,140204713099439),(1483,2147647505),(1484,1139548161390158005),(1485,9076770979996205965462),(1486,1121518367436087446),(1487,9445854496202428293336),(1488,9335174021313602404500),(1489,9445854497302812352728),(1490,1153058410180960472),(1491,9445854497302812336344),(1492,9076798002144061571207),(1493,999917878962151559),(1494,1121518367436087431),(1495,9445872493006469693572),(1496,9076838537839242788999),(1497,1121530463204942039),(1498,75264192600716641195188359),(1499,9445746396616225038496),(1500,1153045214564942040),(1501,140204444541112),(1502,604186074354943536045479108789),(1503,1139547611500126389),(1504,139104127328388),(1505,1130525566757953671),(1506,22542136016913),(1507,9445804952206936891567),(1508,9408852908469007302810),(1509,9408852909568317587616),(1510,9445872495206566863053),(1511,9076798003793396162695),(1512,9224385468831423414426),(1513,75264709168100248393285801),(1514,562985691106394148),(1515,563003285440045109),(1516,923334691372802184),(1517,9445854497302006735029),(1518,1153060608197492917),(1519,140204712960181),(1520,140204712845487),(1521,1062977070777794597),(1522,9445795942808591663279),(1523,9445881511201579065520),(1524,609136020754362200886062203014),(1525,1819489987679658030),(1526,9076798003793396162710),(1527,67623992074276),(1528,1139536614907412668),(1529,140204712960220),(1530,1648386740299874343),(1531,1148557009912266936),(1532,1139534415213011140),(1533,1121531562246709432),(1534,1139547611433066680),(1535,9335178535360133562461),(1536,563000534983155748),(1537,604184865318429941228973097109),(1538,563003284097843253),(1539,140199880695953),(1540,9445872506202891190441),(1541,1040432680737775752),(1542,9408911461862038323398),(1543,71939646596776409890603142),(1544,572025878461669447),(1545,887308094182588581),(1546,1035953266741813289),(1547,88859885128367218314510342),(1548,3837359668177857462295),(1549,139104060408001),(1550,563003285440069692),(1551,2535603286540910613948541442342918),(1552,563017029805056045),(1553,563000534513369133),(1554,572010484829167638),(1555,9999556640),(1556,1067410293070250020),(1557,130306959974522),(1558,626473226745202394264494555204),(1559,9445881522748867059900),(1560,9002961468658854166676),(1561,8449563661043385147557),(1562,140204712976574),(1563,490949539357368390),(1564,27204004159657838140555282),(1565,9408961009155393257656),(1566,631423777755100336306609701014),(1567,9187586568370605457577),(1568,572025879535558743),(1569,563003285574426644),(1570,1639370194458083389),(1571,69827377356839),(1572,609136625549358436973200851078),(1573,563003285440184340),(1574,1153060609606721597),(1575,9261364524271848161428),(1576,9408979023550479843517),(1577,9445746396616225054880),(1578,572011034853392434),(1579,572010485164728385),(1580,4685909891720273322016),(1581,53330676514864),(1582,116561924366501),(1583,9445872504003465158832),(1584,68726724984883),(1585,16980222145),(1586,544996034964398118),(1587,544992186538844167),(1588,544994935452770340),(1589,923346238124064922),(1590,1837521980522930254),(1591,1139534415682830481),(1592,1153060608130326709),(1593,4464575992129231691817),(1594,1783494729120989230),(1595,454892702778163205),(1596,55531511930965),(1597,468430988847120391),(1598,9408979023553500029150),(1599,9445872504002324045969),(1600,1139547611432681641),(1601,1153060606586691772),(1602,121510263562405),(1603,626472924513729498758143180984),(1604,6912925715),(1605,633900261816965561004399952032),(1606,495453140528414807),(1607,495453140528439383),(1608,4949452701289053749914950640992326),(1609,1324083581899038729),(1610,51682885648403),(1611,572025877991931983),(1612,4649011904371877331020),(1613,563017029469773901),(1614,37782953708079374922121269),(1615,101716167491636),(1616,1148557009912447198),(1617,1153045214564819104),(1618,906210194384796718875747663942),(1619,563017029805154349),(1620,1040455223477985427),(1621,69826371084375),(1622,38386900045993434027507756),(1623,544991085618315332),(1624,1022438075987951764),(1625,53332622811168),(1626,126451958227045),(1627,126459139006569),(1628,37480131907821365780660300),(1629,2109625644048246373605766527623172),(1630,2576140871672403003661194046357508),(1631,2140029502325107515398),(1632,136905774579814),(1633,454892702778335252),(1634,3542193746401240399948),(1635,69824827506767),(1636,8560329705974398263431),(1637,1783478785128718412),(1638,1648378493358686257),(1639,27203967239140392348729348),(1640,572025878663061566),(1641,117661570228361),(1642,9335065933273747816608),(1643,9076870068535266394247),(1644,1139536612960837796),(1645,4095636594410358423596),(1646,116561924366485),(1647,604186074354943536044875022504),(1648,76774980796219570276008071),(1649,66523675041830),(1650,9445746397715535364256),(1651,53330676531248),(1652,9187491977934352736390),(1653,9335065929974877429893),(1654,468429893160902701),(1655,562985691710398512),(1656,572013783833829438),(1657,1139547610493419704),(1658,31131795439656287464644612),(1659,562985691106279444),(1660,3837386693624247787561),(1661,68726725238869),(1662,1112492474403037348),(1663,57177826205732),(1664,4612122914325050957877),(1665,69827377856572),(1666,162179173105668),(1667,257522661627091286292695138308),(1668,2576175538225075449395465706487852),(1669,454896551270432809),(1670,114905944997929),(1671,495453140528382039),(1672,46733808074805),(1673,126457663250575),(1674,55531042127892),(1675,55531042127925),(1676,55528894382085),(1677,27203708975707365268570116),(1678,563003285440184373),(1679,118478567708927282362253318),(1680,572024229798330447),(1681,572024229798355023),(1682,3099363781346339233798),(1683,55531041947701),(1684,8302025743299115614368),(1685,1013428127954239648),(1686,14905203422929881440260),(1687,68725584339012),(1688,68726255476821),(1689,69825901322327),(1690,3173078699497383575556),(1691,314474552452529779289507856444),(1692,3837377666631099293704),(1693,77380661420849020725223623),(1694,4464575992130506661895),(1695,468427692728123400),(1696,14811038588914363713847305),(1697,69826370871355),(1698,68725181472821),(1700,68726725271643),(1702,68726724976693),(1703,468429891953074246),(1704,1819524072808636460),(1705,554003234286264358),(1706,468430992672546863),(1707,31435797966661147397955637),(1708,47831507435527),(1711,9408979023552627589310),(1713,15089900570890291265540),(1714,1144038011215790096),(1715,1153061709319823582),(1717,55531176370196),(1718,1148541614802862225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd72043c0870f85 0x28546598b650716 0x126407180bd09ae 0x22a424c88170a0b) (w 0x2d9a342c3cf010e 0xdbc24c8cc70626 0x1a141f6845907de 0x1ee2342c087079e)) (q (w 0x1a1409d8085131a 0x230a342c79f0f66 0x327c342471d8526 0x50c3dc4685810a) (w 0x173428f84f490eb 0x1c2c38b828109fa 0x273a140c6270cd2 0x13d615e82ad10b6))) (q (q (w 0x1ee227ec313199d 0x1ae238bc0870932 0x9e442dc0b7017a 0xf3c20983190666) (w 0xf041b24279810e 0x3ec1aa805f0ef6 0x139c085836706d6 0x121c162835d07d6)) (q (w 0x2dc42d819b027a 0x127c24e8491079e 0x101421a8333010e 0x1f0413e83e50c1e) (w 0xbd2273c3cf0826 0x9e427348c3838e 0x13f41f742798e2e 0xf3c18c885b09cf)))) (q (q (q (w 0x35c043849f093a 0x2914280431981b2 0x59c53445018f82 0x13f43e085010f76) (w 0x14063e08487058a 0x14024c6c36f0e89 0x21406b80d90632 0x21c24f849d0932)) (q (w 0x9f2042c2790e2e 0x12643a280b30632 0x127c24e883506de 0x21c1e780b307de) (w 0xcc1a84085810a 0x164213cc3330826 0xdac1aa431983e6 0xd7405e8b648a03))) (q (q (w 0xfac3138c9b08ba 0x21c40b83cf07de 0xec452284ee8b23 0x1f04072813d06aa) (w 0x183c20284350f72 0xfac22b83ef07ca 0x205c0cb8591079e 0x65e04383cf198e)) (q (w 0x2d940c3872f18a9 0x35c18983110336 0xf45088331032e 0x21440b83cf081e) (w 0x2163cf80870d0a 0x2140c3c3cf16e5 0x62c0c6820e832f 0x16462d48538841f))))) (q (q (q (q (w 0xbba342c1d10495 0x13aa38bc66b199a 0x273e34c8835877e 0xbba4e1c6a51385) (w 0x8bc4854a6994aa 0x74400d885096e7 0x214614e864904a2 0x2743d986a51915)) (q (w 0xdbc3a2813d04fa 0x1ee417688e708ae 0x183c1e7840507ca 0x126424880850486) (w 0x65c043849f093a 0x3043578736813b 0x9f61f783eb0172 0x1c64140885105a1))) (q (q (w 0x1cdc38687290dc2 0x189c64d83e908ba 0x2bec1c9827d03e6 0x9f61e7840f007a) (w 0x1c2c05c80c1117d 0x9f444f83ed1842 0x103c57d803d03e6 0xf3c3138815102e)) (q (w 0x274042808700d2 0x15dc2fb8a1880d3 0x32aa13ecb2f0aca 0x11ac1678b651456) (w 0xcc4189836f0d7a 0xf3c2078087198e 0xa06264809d102e 0x17340f9823705a1)))) (q (q (q (w 0x32ac321872f0e36 0xcc45b286af0c5a 0xf3c18983110336 0x21c14080d901ae) (w 0x205c034819706de 0x2741e78085081e 0x1ee422c819a80d3 0x205c06b840f00d2)) (q (w 0x253404e83cf032e 0x73c0ae4069810a 0x21e1b5834e810b 0x14ea04ecaf50609) (w 0x103a0cbc5611892 0x66e1e788170a0a 0x291a140c433187d 0xfa60f9836b83a6))) (q (q (w 0x41a235c46104a5 0x15845a6410780e6 0x190e0b189528a0b 0xd9235ec5990a6d) (w 0x1cbe1df871b88ea 0x1d1627684e91946 0x273a40bc135127d 0x167c2dd4851896a)) (q (w 0x194e46086530436 0x2902473c4bd06c9 0x1a64597493f80c6 0x15dc2b2851292a7) (w 0x290603487be9457 0x27da4cac5691329 0x124440649f788c2 0x31263578cca948f)))))) (q (q (q (q (q (w 0x1fba5b5cb6b0f79 0x15a44404c559152 0x260a64fca410d3e 0x327c14049838ad2) (w 0x29042fa840507ca 0x33366b587ba8503 0xa042ef82630166 0x2daa140ca410bea)) (q (w 0xa045b5c6050296 0x327e3dd8a41193e 0x29042fa8b6b187d 0x101464f84330502) (w 0x33ca140c7bb07ca 0x2f4a5b5c4330ad2 0xb144d54bd38c0a 0x26ae2fa80b31732))) (q (q (w 0x17d413185df1305 0xac4984b9982ce 0x260a015c5170a26 0x17d45cc802b0bb6) (w 0x24c61f281670ace 0x176c2ef802b04c5 0x187c49884329733 0xa042b381671732)) (q (w 0x29042fa840507ca 0x24c63028c808503 0x30fe301867f1101 0x97411e81610385) (w 0x24fa64fc94704c2 0x118463c4225844a 0x31e60048178927f 0x333e23a848506c9)))) (q (q (q (w 0x231a140c2810f3d 0x4bc4114cf388ae 0xa0413687be9a8f 0x1a2430c428180d2) (w 0x5a419246898c06 0x178448f851306ee 0x352e2f885670caa 0x1e7a362c6c513c5)) (q (w 0xefc32942818502 0x59c5cc88808ca7 0x13dc5154d5b8ace 0x17d41368d5a9abb) (w 0xaec2ce89229ab7 0x13dc58f4d619312 0x70c46686bc9ad3 0x35c62f086351adf))) (q (q (w 0x35ce239848306c9 0x1d32534c2cf14d1 0x1a7c520474d8d5e 0x1f041408bd70f72) (w 0x1fcc35287ce9aeb 0x1a843e44d7780d2 0x35de6ba8d770d3e 0x35e6232845d10c9)) (q (w 0x201a4d1c5671345 0x1a414083cf1a3a 0x2a8c2b94d7b9aee 0x11844a682809547) (w 0x1a846bb8d750fa2 0xf14192494d9af6 0x35de1e283649aeb 0x13bc2748c530956))))) (q (q (q (q (w 0x237c22b813d086a 0x35ee1f284050502 0x35f62e785db0d55 0x25340348d7b0fe5) (w 0x2f5c03487cf100e 0x1a440382810f9e 0xd946678bb69af7 0x50c3a284ab096a)) (q (w 0x1d161f28405086a 0xa043a289570fe5 0x1a4403894d00d2 0x14cc6be47459af6) (w 0x349c3dd85f11306 0x2fc2b483cf053a 0x14ce14087450f66 0x103c06c849f09cd))) (q (q (w 0xf3c19889b31912 0x139e22e8281017e 0x14ec670832b1655 0x15a420286bd032e) (w 0x13dc35581a50c0a 0x1eec2f884e70f7a 0xf3c14e88df1a4e 0x1ecc14080bf0ad2)) (q (w 0x139e3e187450a66 0x1eea299c32b0e1d 0x14cc3de46ab9a4e 0x104e1e789b30826) (w 0x278c4bf830b1a21 0x1aac20980d50406 0x1d143018569096e 0xa0414e8281129a)))) (q (q (q (w 0x80e09e84e70f66 0x1f02209c67b07dd 0x12dc5dc42038406 0x14ce07d810889cf) (w 0x1aae2b385f10c35 0xa04387cbd70f71 0x34743e449578406 0x80c14083cf12ae)) (q (w 0x2eec3e142038f82 0x10cc31049578f7a 0x65e30281969307 0x80c4a6826f16e5) (w 0x1a6c3e742038e8a 0x253641687848e8b 0x934127829b02b9 0xfbc4c683ec9657))) (q (q (w 0x2dce35a8d50931b 0x28aa5ddc57f0385 0x33862fb89530bc2 0xd4a68ec21903ad) (w 0x1a4c5204d7b8776 0xacc56d4d7d8406 0x2fc1404adb95ca 0x14145ab87bc9aff)) (q (w 0x23fc22b874e9b03 0x1ee41f783ed0616 0x35fc10183cf1b07 0x17bc6c04d858502) (w 0x15dc51e4d818932 0x18641ad85d90f76 0x10141f285690866 0x35f42f78281079e))))))) (q (q (q (q (q (q (w 0x13241018a411afe 0xce44bb42039b0a 0x359c3e1428181b2 0x12dc3dc4a3d8f7a) (w 0x196251eca3d0f86 0x2fdc3e14a418566 0x10141f28d810866 0x9bc3d94bf78992)) (q (w 0x21725fbcbf71acf 0x2fdc3dc814309ea 0x13d66b387b31afa 0x2e8a0ebc1f703ad) (w 0xe7c27541f78866 0x11c1a0485d874a 0x2d365a687bc9747 0x2fde2ae85630ff1))) (q (q (w 0x176438a89b10f75 0x54c28349b18bde 0xeac4fd4d6789e6 0xf624fdc6310cea) (w 0x13844fe43d9970a 0x2d74133c2b904ce 0x27f65a2811c89c3 0x1ac25a2c1311789)) (q (w 0xf940fb46b18262 0x132434b85ef080a 0x10141f2896283ef 0x132434b85ef12c7) (w 0x2f1467c8996978b 0x7dc27a87bd0f1a 0x9ac219861c83ef 0x132420283e50f3e)))) (q (q (q (w 0x7de0fb86970bde 0x31725e2cd150f75 0x2b845ac85130906 0x33326bec4f70aee) (w 0x10cc6be8d7f817e 0x90c2f7840507ca 0x17bc2ae86190aba 0x127427e4d818d2e)) (q (w 0xd445ab8d85893e 0x1844d980d901ae 0x36041e787bd0662 0x9ac5a04d818f1a) (w 0x1af25a0c7a70866 0x156413348dd91ba 0x1e7c1358bdb0c3a 0x1872133c6970bde))) (q (q (w 0x2d043cf826b09c2 0x1a5c2f7840507ca 0x7de27a81f71b02 0x247c28982bd1825) (w 0x13863dd8577170a 0xf3c05f8d151361 0xf624d8c1f70d2e 0x1a5c3cf826b0572)) (q (w 0x26c40fb84f50bb2 0x115c38a883e83ef 0x17bc1e787c307da 0xd921ecc0bf03ee) (w 0x9ac48e44f58896 0xf640fb86970f3e 0xf66135879e83ef 0x1d5612888830ea9))))) (q (q (q (q (w 0x258a0fbc1f70f65 0x15fc16b48838992 0xa4614881c2923b 0x7dc29f85ef1105) (w 0x99c3d548838d26 0x35f43dd42678f4e 0x17bc1f287b90f7a 0x2f6c133835b0a7e)) (q (w 0x220c41c861b04de 0x99e0fb853f0bde 0x9bc133854b0f19 0x17bc44188390c36) (w 0x99e3d981f70a7e 0x1ef21adc5ef190d 0x7dc2a182670c0a 0x17642f784e09073))) (q (q (w 0x9bc13586970bb6 0xd6c3dd44e18a7e 0x14fc27085db07ca 0x7de0fb82671072) (w 0x1eca133c1d902e5 0xe0c27a41f783ee 0xc9415e8c8289c3 0x1444289802d1826)) (q (w 0x13dc2fb85770aae 0x30d448e85b689eb 0x14ea41cc9cd0b2a 0x5c45d7453b8092) (w 0x1e542a787ee9107 0x24de2fb8936923b 0x14da4b1c5a31679 0x153c3c545a38b46)))) (q (q (q (w 0x59c6ae49b18f52 0xae444149cd8bfe 0x15dc27a85130a22 0x2d1c3cb85f709ee) (w 0x2ebc28844f58a7e 0x13dc515857702d2 0x152c67c48838bee 0xaf416b8962967b)) (q (w 0x9a4073496393aa 0x27616a809c81cf 0x1efa5a0cd1d0609 0x16644ea41f783ee) (w 0x1ef42bb88830b6e 0x14fc1f2822f0f76 0x154c27a854700d2 0x7dc1f280690a9a))) (q (q (w 0x2b8c57a41f78d36 0x70c46685a289eb 0x15f42df45a38c12 0x23362a680689107) (w 0x1eca5d7c5470f99 0x11ec32c41f783ee 0x2d442cc81c29827 0x321e2bf85e10c6a)) (q (w 0x33e60fb82e504e1 0x66a68ec2df0385 0x3f422a4d5d8932 0x36062ea85d11afb) (w 0x29f26b3c5451acd 0x9c430d4a7d8a8a 0x362611c824e9b0f 0x144a6c5c1d50b7d)))))) (q (q (q (q (q (w 0x176c5c28cdf03b2 0x1a4c2bb85f70bb2 0x362c2894d8d8ac6 0x7542894d8b99be) (w 0xb344c841d599be 0x24426c7c66d0cd2 0xb7c4244d9182f6 0x364e59c85b69093)) (q (w 0x31726bfcd7f0f3d 0x178448f85131906 0x15dc34985ef170a 0x33e430d4c838ac6) (w 0x1a4c6c685ef0ac6 0x2d4a67cc7bf1afe 0x12d42724b538aae 0x36563948d509b1b))) (q (q (w 0x2292029c05301dd 0x8dc4324d978266 0x15e02b819e9b33 0x2e7a675c42b19d5) (w 0x1a0c5374b9f8be2 0x232e2a288ca94df 0x262a5c7c5ff171d 0x1a6462f498b8d22)) (q (w 0x35b60a08d6c98bf 0x28aa695c13d1a55 0x130c50b4a2b8bee 0x2a960e68aa4942f) (w 0x321a41cc68f1071 0x177c33e4c878aba 0x2e662e78b988cfb 0x6e21adc56306b5)))) (q (q (q (w 0x1a6432941b985ba 0x35863478d608ca7 0x2c3a56dc55f15b5 0x10042878a1b0012) (w 0x9842f2865d0bd6 0x33c12e85fb091a 0x2ddc193450f858a 0xfe41bf86210a1a)) (q (w 0x11fc32a84310bba 0x1a542f789810bb2 0x14365c78c7086ff 0x89250dc543191d) (w 0x1a3c0dc42258272 0x2e3e15f8d608373 0xd6a5fec60517f9 0x2b9a1adcb5d0bb6))) (q (q (w 0x22643dc4c7185be 0x9645a94c8f83ee 0x2ff45e285771906 0xd426b0c5ef07ca) (w 0xcc42a5823b11fe 0xf3c6478d610f7a 0xf3c62a4c8f80c2 0x33e4647878c98ab)) (q (w 0x196c31a8bba991f 0x366e1598d618cb2 0x2efe34a8bbf1101 0x28f610185431479) (w 0x36765378d7317e5 0x132451e8d9f8f76 0x80c29f86190866 0xf943e186030cfe))))) (q (q (q (q (w 0x19fe64785ef080a 0x10ca51ec12f172d 0x86c2df4da18d2a 0x1a4c2bb8d9b1a96) (w 0xf9424c88e308ae 0x1eec6c181f70bde 0x238e6b583cf0f3e 0x238c6a5c53f0405)) (q (w 0x320233fcc8f0cfe 0x238e10185431982 0x356c5cc8da10c3d 0x187e13685ef02ce) (w 0x1fe2471c8e30ffd 0x3152498c26d1262 0x238c6b589310662 0x9b41f284050c3e))) (q (q (w 0x19fc5df8d4b187e 0x187e3df8c8f1a96 0x115c1858a190cb9 0x238e42486788cff) (w 0x18c41cc8c711869 0x54412749318d02 0x1f0c63682529433 0x7dc09980bd16ca)) (q (w 0x30944d98804977f 0xd941c48ba5177e 0xf3c3498aef10e2 0x10141f284330bde) (w 0x2bbe30f8cf90f72 0x202424c819b0c3d 0x280a0cdcaef0fe6 0x33e455b8603172a)))) (q (q (q (w 0xac40df4aef8336 0x77412e41bf8bf6 0x17ec46081c310a6 0x27cc0df89fb05c2) (w 0x21c40ba827706ca 0x297c3408ab710fe 0x33e40fb82e5058a 0x2bbc0cd861f0166)) (q (w 0x66e0cd8cf917be 0x121c16289e514cd 0x7de09e84ea837f 0x66a170c3c109d5) (w 0x6fa1e0ccf90476 0x66c30f80b30d32 0x187a0cdc3c119f2 0x1a4c5d241bf85da))) (q (q (w 0xf942028b6a8783 0x21c60cd81bf04da 0x6fc13689ab0c3d 0x66e3df819b10e2) (w 0x30543cb85410f31 0x221433f83ec837f 0x66c034853f079e 0x1e542a487f08c3f)) (q (w 0x154c2a687968cff 0x16c617385b090e3 0x26ae2bb85f71859 0x279623984ab09d1) (w 0x66c03485530f19 0xc2c16289aa93e7 0x2d4c0ec8cde9357 0x23ac2d141d989ee)))))))) (q (q (q (q (q (q (q (w 0xb7c60684bd108a 0x1a0461a85951376 0x14fc3e185a38c62 0x27ee4f9819b00d2) (w 0x21140e1857f11f5 0x1a0461a8b9505be 0x27ec2ed89f30f86 0x66c65a806891f7)) (q (w 0x27ec2a387f893f7 0x23ee0cd806911f6 0x23360cd88cd0f75 0x15dc288830b030d) (w 0x1a429f84f70bee 0x61e466879f0336 0x1a642bb84871811 0x81c48185be93f7))) (q (q (w 0x52c66c490385ea 0xfbc149830b04a2 0x17dc4f983cf0c3e 0x187e46680bf0aee) (w 0x61c30f85470f55 0x1fba0c3c19b00d2 0x35743dc419b8a9a 0x22a230fc8fb199a)) (q (w 0x4cc44280f10692 0x17844d548fb879e 0x187c0b38a2b19b2 0x187e0c389f3079e) (w 0x16646058cd30361 0x194c1b241b18382 0x11cc24185e1170a 0x23340b38ce11456)))) (q (q (q (w 0x27cc0c3861f0d32 0x17842e98658830f 0x187e69c89648383 0x2ff2329c1530ea9) (w 0xb943df875584e2 0x26ae3738964919b 0x1ac12881590ecd 0x28ae06c841093e7)) (q (w 0x314c5e689e506c9 0x11fc09684ef89de 0x15dc0ec8bf093cb 0x12241b24a678aae) (w 0x70446e4aef88ee 0x1a5c38a848d1b36 0x1814452812d0f66 0x15740c388610f6a))) (q (q (w 0x211c3dc41c1919a 0x18fc35186050f6a 0x7060e0878c8d47 0x20fa430c48d1715) (w 0x16642de483f92c6 0x237601483fa919b 0x9420e0c1c10f7d 0x1f0a0ccc2f50332)) (q (w 0xbcc167848d1086 0xa4c14a8ab117d6 0x1640cc80d70d6a 0x17e46ac80f101d6) (w 0x6660c3879f0f6a 0x17e431887751065 0x6660cc878c8eeb 0xecc1a5895b16cd))))) (q (q (q (q (w 0x1c544d3483380b6 0x9d45a288438ef6 0x183c0cc87b30f1a 0x87c18241998382) (w 0x210a4b1c2bf1b36 0x4cc09887b304ea 0x6660e0860f0332 0x2a52421c8a50f19)) (q (w 0x18fc0cc88430266 0x210e1048ab28333 0x4425a2c15114b1 0x1eea5b5c06d019a) (w 0x17e42a9865314ce 0x29143c6879f08fe 0x7040cc87b50f72 0xe840484199830e))) (q (q (w 0xc220e0c07d0252 0x5e20ebc30303ae 0x7e0d6801f03ba 0x141a0bccc870cb1) (w 0x17840ef4309954a 0x2efe5f589f29717 0x2f3616782e713e5 0x56463b831510dd)) (q (w 0x2f7e1bb832690df 0x28ec244c4891571 0x1f0c50e8609107e 0x12ac62f8364907f) (w 0x5045c088510462 0x1ed423f8a3d0ef6 0x542844a3b830e 0x1ecc2af8a3a9703)))) (q (q (q (w 0x135c65988329477 0x20ce09980f10932 0x2c0c4dd84891715 0x182434085a3186a) (w 0x1ee441987c30c62 0x1ed42fc87b31476 0x168e0cc855f030e 0xd9431987150cb1)) (q (w 0x21d4117885118be 0x17e4264869d08fe 0xb942af81870f6a 0x20fe2fc883e9067) (w 0x12344308a0712c5 0x1ed42fc812d0d36 0x27545114a07830e 0x16f444a85990386))) (q (q (w 0xec422b8a95045e 0x126450384d709aa 0xb9441987b9107e 0x1ed42fc855f0b46) (w 0x6660cc81870c7e 0x23ba2d1c2370499 0x230c1284833818e 0x9bc282483f8536)) (q (w 0x17e42468a408a0b 0x230e0c58d9a912b 0x16a40d78cd30a71 0x157c27589cf0b66) (w 0xd944228c5e8b53 0x18d431985370b2e 0x16ce2af85d90bc2 0x273c2d48c790681)))))) (q (q (q (q (q (w 0x20942af84eb0b22 0x1964163813d10a2 0x11fc2d986550afa 0x230c4fd84050bf2) (w 0xb1e3dc85f908fe 0x141a2c8c63306c9 0x54c12585c90a9e 0xa4c2b687bb0f1a)) (q (w 0x21442c886590caa 0x11fc2fc813d1946 0x141e23f85f914ce 0x1d7a2c8c31d06c9) (w 0x178c20087bb0616 0x15f443f86550526 0x12ac3c6855306ca 0x141c23f85f9096a))) (q (q (w 0x11fc53381990166 0xb1c3dc87bf0bf2 0x7a163c1870f6a 0x366c46185770436) (w 0x17e4139848d1812 0x4cc178401f8abe 0x15dc3ac87ba84e7 0x20bc2a9830b0ada)) (q (w 0x12343c6843707f6 0x7c3df84c9080a 0x1ed416381990166 0xe4c526401f830e) (w 0xb1e20a884f13ce 0x1972283ca45003d 0x1af429b82b30b4e 0x83a2d4c5e30bce)))) (q (q (q (w 0x17742d4877b0272 0x132421b8877164a 0x83e24685f90abe 0x1ed424c80b3080a) (w 0xb3c65e45a9830e 0xf54412ccab110e 0x2a6a477c3b316ce 0xc2c1e68279104a)) (q (w 0xfec1fe85530766 0x2ec0598405086e 0x315c26b84c9016a 0x4cc24c8cb30f7e) (w 0x17e43d9878d091a 0x23ba13cc5a90c7e 0x9e43da45a98932 0x6640c3801f0a0e))) (q (q (w 0x75e0a481d6803f 0x1ee438a8275091a 0x196446185b284f3 0xb943dc8715091a) (w 0x1ab429845078bf2 0x16ce09e89ce8a63 0x7c172850704f1 0x10dc43b42798bf2)) (q (w 0xafc24686590bc6 0x10142fc82790992 0x1ed400f81990166 0x3a41aa4279830e) (w 0x2096390831a8a0f 0x7e00f869b04f1 0x14a13cc36906a1 0x364584405381b2))))) (q (q (q (q (w 0x10440f982da90ef 0x1e7a163c2c7109e 0xf7448b401f803e 0x75a427c48d0c66) (w 0x114a0ebc2bf0d3a 0x32c41cf83270012 0x1af42be8577129e 0x302456d85990436)) (q (w 0x123434988c31b36 0x15840cc86050166 0x61c3da801f0bde 0xc9e1858b388333) (w 0x6660cc8755003d 0x126469f85a909ad 0x2962229c0bb016a 0x306a2b0c1530aa2))) (q (q (w 0x1a8c38a848d02f2 0x66417286970aba 0x1ed400f85ef030e 0xb34558401f830e) (w 0x22520bcc2f505e2 0x1f0a0ccc6310732 0x1a040cc401f803e 0x7e0c387b5003e)) (q (w 0x77a0ccc4c51941 0x30d44dd8b030912 0xe6630486310d02 0x122624e83d50821) (w 0x2df2351c2d912c5 0x23cc68547558272 0x19543f7856d02a6 0x2cc4f74895965e)))) (q (q (q (w 0x230e2fc86530ebe 0x196c31a857f0139 0x17dc5a9409d8cb2 0x23ce0a98c6891df) (w 0x7662bb855703b1 0x235e2fc848d11ad 0x235a4a7c5c7081d 0x114409448d7857e)) (q (w 0x70603d81c10242 0x11460a985510341 0x1ec21fbc3f70a31 0x2e4a4f7cb5f0a1a) (w 0xb7e573836505be 0x31424fdc05f0f09 0x1aaa16bc2bd05ae 0x2e4c47346ab84de))) (q (q (w 0x18c42fc81df16d2 0x239e3018b951602 0x239a0ccc59b0331 0x2c3c1fc48e7891a) (w 0x18442fc865516ee 0x1642308c5d90bba 0x9f6597827d0c66 0x165c1f98b310b21)) (q (w 0xf042bb8b6116b2 0x17c6bd43f38bf2 0x1fbc47987f0940f 0x23ce3d387f30f2a) (w 0x17e446185e31129 0x10041858758912b 0x196c3acc5e30ada 0x2cc44a82930cb2))))))) (q (q (q (q (q (q (w 0x13ba44ac5f90ca6 0x30a459444ef88fe 0x230c68585e30b92 0x230e0a9847f0bf2) (w 0xa4c5b687590cb1 0x17e432980b31186 0x236c04d475988fe 0x15ac3d588211436)) (q (w 0x1eb44d887a90f16 0x1004059874a9187 0x12a44dd44018bf2 0x100418589448e97) (w 0x13140a748db8662 0x288e23f8bdc9363 0x2e4a51dc9d51ac1 0x2f940e14a4185ba))) (q (q (w 0x178431a8643108a 0x1a8a526c5650aee 0x17e423f8a3b0286 0x20bc2be83648d47) (w 0x53c0e14a3b8ea2 0xf742548bc9050e 0x11fc3ba85f910aa 0x245a143cb0106ca)) (q (w 0x11fc31983dd0956 0x162c50d88048eeb 0x211462f85bb0abe 0x15f41e28b290c6a) (w 0xa1c3ff877506ca 0x1f32143c47f0bf2 0x16ec2af858b1436 0x2ca431a884518be)))) (q (q (q (w 0x1dd41b2857d078a 0x1dd63e5847f0bf2 0x16ce23f84b50b65 0x2ef213eca4d04f9) (w 0x20ec42f8ae10bc2 0x20ee2b18577165e 0x11fc41783271659 0x16b46c68364864f)) (q (w 0x16b63a8847f0afa 0xc9c2d6810516d9 0x184430c84f309de 0x17e4218837f08fe) (w 0xc9c3ac8798864f 0xc9e2fc84310782 0xf341df8a4709c9 0x10c423f8ba11476))) (q (q (w 0x13be1df8d8c89cb 0x27940308a5d09c9 0x184430c8bf709cb 0x10c42fc837f08fe) (w 0x33b453245ad8f2e 0x232c6858c69061e 0x1846279854d02a6 0x20340f88a8d18e9)) (q (w 0x643578a1b1396 0x342c12885cb0132 0x14343d340998526 0x1d465af87b28c33) (w 0x1e9e5c989b11a39 0x31a42b6809910a5 0x19840a98d3d18e6 0x14745a3878d09e6))))) (q (q (q (q (w 0x313204cc5f90f76 0x2a8435a482f8c62 0x8dc11c80191562 0x342c3af82510b96) (w 0xbbc3c6854f02a6 0x1ef461a82cb105e 0x2663dd87510132 0x1d4633c814f18e1)) (q (w 0x7e40a7847705bd 0x2c0431887ab1572 0x2ae43a842df8732 0x162c50d43998c62) (w 0x2c043cf83998732 0x2642fc82df0132 0x163430840998f76 0x203450d85cb07aa))) (q (q (w 0x30641db870c85bf 0x1cfc1ea858d0dd2 0xcc440d880d1436 0x1504202879d0f26) (w 0x21843e9475189e6 0x20bc24c82de905f 0x54c634856d0c7e 0x7c3cc47518ea2)) (q (w 0x211600f8804905f 0x90c46b801f0f99 0x224430847518ea2 0xdc418a849d06ba) (w 0x23cc6398d3d05be 0x1fdc00f83890fe2 0x1e5448e889515de 0x264307863f0ea2)))) (q (q (q (w 0x2b5c3c146118486 0xb6c16582bf164a 0x1fe23a8c499101a 0x1f2c3ff8751003e) (w 0x90c04c86110fde 0x15b468685b48c23 0xcc450d8c690b16 0x1d462a0879d02a6)) (q (w 0x172c429c641197d 0x20342c78aa710ab 0x15044e58a1b1036 0x1d4424c82df1422) (w 0x183c31f851d0ad6 0xb7c121884485bf 0x1d46121882e8ad7 0x194c099806108a5))) (q (q (w 0x15ac3a8854f091a 0xb7e308809905be 0x1e5448e848d1129 0x1f4a16fc7bb05be) (w 0x8cc3bc445393de 0x1e8400f88c3164a 0x114c24c860f0a1a 0x1862119c09905be)) (q (w 0x2592119c23305be 0xf543168453901a 0x14469c8ac70ad7 0x794110807b0122) (w 0x115c3bc81391b36 0x32cc1d883b30776 0x12642a684d709aa 0x17e43c587b10266)))))) (q (q (q (q (q (w 0x26416f82330a1a 0x1ea204cc2df0c32 0x26616f80990a1a 0x31a2119c4f31625) (w 0xbd44f98aa5048e 0x15dc43087b285bf 0xcc44a246118132 0x16ea3d0c8050ea3)) (q (w 0x135c17a83b1040e 0x20be334858b0266 0x2d1c3c687a10932 0x90c0ec84010616) (w 0x178c2bb8bf30bf2 0x217c1498b2f0c4a 0x2fcc5ee87b08803 0x18942bb882e8f43))) (q (q (w 0x126442f8293165e 0x184424684010f42 0x19fc46d44018132 0x17e412181d90fe2) (w 0x2cbc2f184010f2a 0x123420086190132 0x1004246885e8803 0x15ac39440998132)) (q (w 0x135c6598d5118b2 0x126417a820d05e2 0x13243c780988803 0x184634087928ad7) (w 0xf54316829b08a5 0xd161a2850a88a7 0x114c51281cf03a6 0x4cc26b8c591422)))) (q (q (q (w 0xf544548887059e 0x2ec65e46198f2e 0xd1233fc0d713e6 0xb140678a5f0296) (w 0xbd4552867f0f16 0x2844172860f0c32 0xf444382cf1956 0x32e41ea84111152)) (q (w 0x4cc65984d718b2 0x61c3ce856b18ae 0x26434087930c7e 0x15343cb84050992) (w 0x2a6456243458f2e 0x132454980988ad7 0x19fe02c8b648c33 0x142a3c7c05904ad))) (q (q (w 0xc540aa88c514da 0x316426b479596ce 0x20341a5861e8f43 0xd745b282548c3f) (w 0x153c31f8794905f 0x187c3e14795868a 0x17230fc40f0a9e 0x110430f405d8426)) (q (w 0x1e544a883d509aa 0x186426480990d02 0x283c30c8133068a 0x33c16283b48c3f) (w 0x4cc30f43b5891a 0x4cc659461f8c32 0x187e30c861f0f2b 0x23140788a6d14ed))))) (q (q (q (q (w 0x1662a7882f00b2 0x52c0a98a9f0f61 0xdb41b4850a8f63 0x1643d8856b09b2) (w 0x126424b84930266 0x61c31f86810c3e 0xb9426480990c1e 0x1661a2854f0c32)) (q (w 0x25922b5c4990f41 0x16a44068011041a 0x4cc26b856b114a 0x4624c841101ae) (w 0x4cc2b584530801 0x1743c144018932 0xed452f81390296 0x10043d480cf058a))) (q (q (w 0x61c31f84d5158a 0x15ac24c82e50c1e 0x26434087ff0266 0x1641a286190992) (w 0x1ffc24c879510e2 0x186426480990d02 0xc64334405980b2 0x171c39f841480bb)) (q (w 0x2b1218cc80d0662 0x135c0c3863f0766 0x443e143459966 0x178c40740119966) (w 0x42200c2c5145e 0x13541a283d50882 0x132404c878d0d02 0x101430840118c32)))) (q (q (q (w 0x26600884c90132 0x2cc2068ae907f5 0x10dc03088a501de 0x1234264860f080a) (w 0x186409980110132 0x10dc200801e8023 0x15dc3078405168e 0x4600880590992)) (q (w 0x11b202cc3b706b9 0xc641ea86e90e7a 0x348c3964099901a 0xc642e183d50dd6) (w 0x7c458c4345901a 0x100650d89cb0e1a 0x2e1422b82931205 0x15dc3188bf30d02))) (q (q (w 0xd3c00a831a8883 0x1594220445386a6 0x114c3918cca8883 0x11b626c834f06de) (w 0x15ae1988d4f0801 0x16a605d80b50d71 0x18462e384070a4d 0x32321a2ccb30689)) (q (w 0x5645c046198b16 0x65404c415984ae 0x61c26a84d70022 0x7c3de80998c7e) (w 0x4c3a9873e8c3f 0x3ac078840d16ca 0x2d46b1473d8dde 0x14aa39ec73d0176))))))))) (q (q (q (q (q (q (q (q (w 0x171c203861117ea 0x1c341ae87690e7a 0xcc42b5846c8e7b 0x61c24984970932) (w 0x65439e83b70c3e 0x124c24b84990022 0x7c3de879f0c3e 0x1f0c07387b288db)) (q (w 0x11041cc87ba81cf 0x126407386811602 0x1f0c04c801108da 0x83a04cc0990932) (w 0x183c202850d019e 0x2643de846d0022 0x126449887c281cf 0x26423687bd01ce))) (q (q (w 0xb5454a8b408133 0x2dac419800f044a 0x1ecc38a877b091a 0x4b400885f90c7e) (w 0x26604c81310266 0x39e1bd83770a21 0x1ef4107c5470131 0x27343dd4225803e)) (q (w 0x4410787bd0a9a 0x1eea008c2250132 0x1a643cf878d0eb2 0x2660df80110f72) (w 0x14320dfc0110f71 0x2640df820f8d32 0x1ef446d879e8133 0x178c5a386990f1a)))) (q (q (q (w 0x2642fc85771652 0x1a6451181bf08fe 0xed204cc099037e 0x50427542258272) (w 0xe661ee892e86f7 0x443b785b30ee9 0x1dbc46b87c8876b 0x1dbc35184418022)) (q (w 0xed404c40118022 0x206a008c0110882 0x1ab21daca1b0cce 0x6142e686e90472) (w 0xed2220cd550cca 0x11b627983310e7e 0x19a419c85c510a5 0xb3c16689c1107a))) (q (q (w 0x103c63388548927 0x1aa2b5c525082a 0xce42208cbf0176 0x199c4e0883d0c22) (w 0x1ae16782cd09e6 0x190463380d7117d 0x284420c88970b1e 0x106620c8d190cde)) (q (w 0x6fc34c85b3050d 0x19045b942878132 0x1046208882907ae 0x1424634837105bd) (w 0x2fac5df815701c6 0x102c35a85cd1aa2 0x14ac19c841101ae 0x13cc24986630ad6))))) (q (q (q (q (w 0x2f320abc2cf059a 0x55c00081590176 0x3ba035c4f300d6 0x4bc02f8a3d1976) (w 0x173420480ea82af 0x1ddc31282450492 0x28e414982950cb2 0x56627982f305e2)) (q (w 0x13ac1e2884f06c9 0x12740ac812d139e 0x17e420c8491093e 0x18fc035869908fe) (w 0x11b46338d0480d7 0x2b3a0accc89076a 0xcc40ac824580b6 0x641a84159832a))) (q (q (w 0x17c51e815705bf 0x163c2488c6f0ef2 0x208450d8cf11396 0x11fc34c850d09e6) (w 0xa1c0ca806b02b2 0x1eec04c8011037e 0xce420a4011996e 0xf5c64a406b81b2)) (q (w 0xcc46448d0682af 0x11fc13e895282b3 0x26400881bf0d32 0x257c29b40118f7a) (w 0x9f665880998a6a 0x6fc107801f0021 0x5c419185188023 0x83e3498744837f)))) (q (q (q (w 0xa1e47380110f7d 0x4410788d70f65 0xed653982148673 0x1e742a181330689) (w 0x10143cc87970f26 0xedc4ad872c868b 0x60426b86af0766 0x272c24c80b50176)) (q (w 0xcc43dd87c31b2e 0x1bb42b044098266 0x2ec16380d90d6a 0x365c24c8061016a) (w 0xd1420487f9100a 0xa1e19c82870f72 0xa1c00886930f7d 0x150c19342878f3e))) (q (q (w 0x1a64008879b0f2e 0x443ac87fa8673 0x16b21a2c54b0d32 0xd142a586990eb2) (w 0xc9a19cc2870672 0x1fe43cc86950aa2 0xa1c00883391002 0x1a5421884e4864f)) (q (w 0xc9c3d687ab0f16 0x1434143c011050e 0xeec1128784864f 0x202424c813309ae) (w 0xa1c34986810fe6 0x44193820f05ca 0x89434c8326844b 0xa1e286801f044b)))))) (q (q (q (q (q (w 0x894193c243003d 0x2aec09c894c8673 0x17e424680cf058a 0x4440484990022) (w 0x1a0410783390f5a 0xce600887f3050e 0xce4349850d003d 0x1a641434225844a)) (q (w 0x10bc3444225844a 0xce605f8d96850f 0x149a1a2c0a11419 0x10ac20f44098a92) (w 0x165c4eb440b87b6 0x10662ea841e8823 0xfb2220c0bf1149 0x124e149846d914e))) (q (q (w 0x1ee21f9c69307e5 0xe344a744e58d3e 0x11541b24509962e 0x14dc4b3853488ab) (w 0xc442a18a908a4f 0x15ae2398bb88ac3 0xd4a2d6cba90685 0x322a2d9c0ef15ee)) (q (w 0x11cc307813d1192 0x16c69a4473909e 0x3ac078824d0066 0x187e15e8b3a8c23) (w 0x682239c4ab08e5 0x54c030891103ce 0x19061d385ba8343 0x23420ebc48703ad)))) (q (q (q (w 0xa4c32d83ef0ada 0x8c03b46599a22 0x1d02011c10d0216 0x196c1498d110616) (w 0x182c63e46638aee 0x15ae253856a8ccb 0xe6220cc5cf0831 0xcec606439988f2)) (q (w 0x83458545a18b42 0xa5c65646898266 0x12bc6af4695853e 0x156429a46a38c16) (w 0x278238ac60509ee 0x35c239ec711009a 0x26f44b4473f8abe 0x116c1ae474182e2))) (q (q (w 0xcc00a89f48e8b 0x3ac07883f107da 0xd401b852a8ea7 0x21b23accc6701de) (w 0x1ed23b7c601019e 0x1f1a3bac7b7030e 0x1264678477980d2 0x1e4e2ac85168f17)) (q (w 0x1e565a8858b1881 0x14523cbc0bb049d 0x9340a585c50c2a 0x1f5a30ac29d04a2) (w 0x23ba3ccc1870022 0x10f4207479b8aee 0xdbc043479d87aa 0x1e861b98cc4810f))))) (q (q (q (q (w 0x1992147c28f0941 0x115c3274665895e 0x1ea6185850307f6 0x2e123d5cb171621) (w 0x21923d6c6310d02 0xeb461e47b18722 0x4a6094860b0752 0x2e605c83d307d9)) (q (w 0x21321d6c2930351 0xe7c1a148218baa 0x20be05f88e09053 0x25ca422c2cb1809) (w 0xde4274484d895e 0x11c623884e8909f 0x28aa3b7c4810edd 0x119c35a83d5093a))) (q (q (w 0x1d0c05d80bf016a 0x214e42e834088cf 0x215605b80bd0d69 0x103a42ec42d164d) (w 0x2ea2436c3d51a92 0x2d43564871894e 0x179432882608d5b 0x1540ac46518bf6)) (q (w 0x35412a415980b6 0xedc23184d8910f 0x104619d84109123 0x2372046c0790119) (w 0x152c3a84895805a 0x225e2b188e48ea3 0x2172453c4970829 0xa442e48c387b6)))) (q (q (q (w 0x164242ec3db005a 0x29e4212844b074a 0x107a212c60d07b6 0xeae30685350756) (w 0x236e02a803b01dd 0x47246ec0610b65 0x18040ff411d8a76 0x11f623e8bb683ff)) (q (w 0x14ee0e981cd05e9 0x16f20ffc3df03fd 0x154c67f43df981e 0x424164811091cb) (w 0x23be1b4831a8593 0x1e4a479c3bf16f5 0xff23c9c5f109ee 0x71c128490388f2))) (q (q (w 0x14bc38a49118392 0x2a3a297c4f71982 0x46c26c49178d1a 0xde41b2411b88c2) (w 0xd921d0c44b0742 0x2a0c2d2444b8786 0x220e1e388828b4b 0x218248eca5314f1)) (q (w 0x12341fc8b75161e 0x218634b842d07b6 0xd92497c2bf1905 0x15ac4ce8d73176e) (w 0x25361df8d76928b 0x2516217813d1289 0x2d42183c13f060d 0xc124a7c603136e))))))) (q (q (q (q (q (q (w 0x130c0dc49519312 0x256e3508ba692a7 0x256a4afc58b15f5 0x1664491495b8be2) (w 0x2622491c9890576 0x242c09d8999043e 0x214a4d8c6a112cf 0x13dc38a8537009a)) (q (w 0x240238ac6050ab2 0x13629a8537009a 0x254a146c28d11a9 0x275427a45358c16) (w 0x113c2f644f5843e 0x29e05180a70846 0x113421280ab0bd9 0xf6c05383fd07fe))) (q (q (w 0x29e27b860d0bfa 0x2cca055c60d0821 0x10462c883ff8af2 0x109658d8bcf0685) (w 0x113602d80550d5d 0x113e388873d0681 0x107a429c68f1375 0x2356303842d07b6)) (q (w 0x29ea27ac69b09e9 0x36045dd49538c16 0xd9423d8d9b0cb6 0x254a23dc2b310fe) (w 0x105a4a9c59b097e 0x155c0554417861a 0x17602e866c8157 0xecc3348393069d)))) (q (q (q (w 0xecc26943938936 0xfa457d49b78936 0x205444f827b0c8e 0x27d41f543e98c4e) (w 0x182c56643eb817a 0x273619f8b889383 0x3a1f4c13307d1 0x28e5d68b9d0146)) (q (w 0x27324ebc31d1465 0x73c28549e581be 0x27be6aa866a8a17 0x14ca1f4c3e909a9) (w 0x724179453388f2 0x208e09888229447 0x24e2512c08f1311 0x87610e82291312))) (q (q (w 0x24e62fe83231559 0x22e2515c6811601 0x18c433b81df0402 0x2ddc0518abc83bf) (w 0x77a051c3db085a 0x22fa0efc5f90d02 0x8062798a390eb2 0x190e27b855b0c85)) (q (w 0x22fe01383810649 0x1422356c0bb0d59 0x2c54477438b8716 0x6c0e8850312c2) (w 0xd7c1cf889c8a13 0x7f410d8ae50362 0x15a44ba8b510bd2 0x2bca0d8c60504da))))) (q (q (q (q (w 0x11a20fec341074a 0x2d2a1a0c46f06b2 0x1845c344698bfe 0x17f42c8851088df) (w 0x1f740c387e8913b 0x22742c28792945f 0x16162ac84f70b22 0x7ac1cb843d115d)) (q (w 0xdcc177866d0cd6 0xa7444f86271642 0x7a41b688649473 0x2a2417a82f10c9e) (w 0x9ec1b5464f8d82 0x2ccc642879a86d7 0xdcc45646c18aee 0x189c44f86490e2e))) (q (q (w 0xe5c313864b087a 0x14ba38bc9d9102a 0xf241bd452f8ab2 0x22b60a38b7e86f7) (w 0x2aa2426c60b1099 0x32cc26a84d708b6 0x21541e98d149477 0x16c36e86e30836)) (q (w 0xfac1f843d380aa 0xbbc0e6864887d7 0xc541a74a47853e 0xc56394838f0ae6) (w 0x21c486836d186d 0xe3c5c686ae810f 0xf541eb8865062a 0x1d9457d8415081e)))) (q (q (q (w 0x1be437d86f5195a 0x20540f98afa862b 0x49e07c8126869f 0x29021e0c5ef0781) (w 0x1474297440f8d1e 0x29062e98b8a8a5f 0x6fa526c48718dd 0x3443a041bf8bfe)) (q (w 0x29663408a708e83 0x225a438c3e110e1 0x17dc0ec48978be2 0x20ee2f8883a83b3) (w 0x249246bc69b11ad 0x131409449258a9a 0x1cfe2ec873e8253 0x229a1d5c33b0755))) (q (q (w 0x17cc43048a7865a 0x5160a2821c90c3 0x362210ec5ff07ed 0x1a6c4b143f7816a) (w 0x566030815892c7 0x19623acc5410eb1 0x15041004659817e 0x29762a388028403)) (q (w 0x7da52fc5470f79 0x1d2a0fbc4750956 0x8423a5c68d0c6e 0x224c47c4a65853e) (w 0x241c0fa85369127 0x23c20fac6090bc2 0x14fc2ca874b129a 0x64c0d74a678d1a)))))) (q (q (q (q (q (w 0xf1419280090042 0x15ec4bf81630b7e 0x299c5a38cb7044e 0x64e346853f037a) (w 0x64c25b868d11c5 0x2122471c06907ca 0x25fe03483e50326 0x70c07f84751791)) (q (w 0x238c2cd83650b3a 0x64c4bf89db0bba 0x1a3403484b707ca 0x3fc242885881ff) (w 0x64e38985cc81ff 0x25740c9809f09f9 0x22141f6834708ba 0x1a42a68c9b079e))) (q (q (w 0xd7424e805c813f 0x216c04f43478ee2 0x3644ae409f868e 0x147404f43338666) (w 0x189c64d83cf192e 0x1f0407f87c30666 0x27e0348a5f030e 0x192a07fc6a117b5)) (q (w 0xe1a199c629087a 0x1f1a1a3c0750b02 0x13f63e787c5013e 0x1a6c2bb89df1709) (w 0x1a645b646298bee 0x21662b18bb28e27 0x213e258884f1335 0x216e0c380110fb5)))) (q (q (q (w 0x23ca442c3bf06c9 0x12b44f548e3895a 0x25764e7836491e7 0x2bea1c8c3911821) (w 0x14b21c7c38f071a 0xd420f9c1ed03e6 0x11c24bfc35311de 0xde427644718956)) (q (w 0x16b420c499b89d2 0x273e41787fc8b5b 0x253a4edc0fb17a1 0x19da4a7c6870b2a) (w 0x8124efc637097a 0x155c0c78539008e 0x63e3478a8e808f 0x2a42102c48d1415))) (q (q (w 0xdcc4fa49eb8a82 0x299e18883f11a2a 0x29b622e84650e69 0x19fe075867f01e1) (w 0x7860f083850b11 0xe162b88ced1a05 0xd4a538c499069d 0x1dac386844d04f2)) (q (w 0x209a13cc5930ed2 0xcb4493459388fa 0xc3c49e8354904f 0x28161968a04927b) (w 0x267a539c31f07f5 0x1744339499f827a 0x21662f8885894ef 0x22d22d6c5d50b59))))) (q (q (q (q (w 0x2b1a2eac5f10ac6 0x113407748b5941e 0x29ee43b86b894f3 0x33ea547c497141d) (w 0x2a463b2835d0ae6 0x192a549c53b1a05 0xdae313890d06d6 0x26a54cc5fd16a5)) (q (w 0x1e84681409b8aa6 0x22fc0f147a1913e 0x175e2eb865c9537 0x136234ac6951a6d) (w 0x254c577464f8c9e 0x7ac2964a9f83be 0x2a960f982f303ce 0x2a9e2318ad309a5))) (q (q (w 0x2662554c4390841 0x130c23d4999857e 0x11ee340895317c2 0x2a7a558c40f089d) (w 0x76442f4a9f8c16 0x18ec1548d6e83b3 0x2a12154c4f70ba2 0x27d41f74a858b16)) (q (w 0x2aee1d48d129573 0x1e7a41ac4b31069 0xdbc49642b98572 0x13dc2ab8468925b) (w 0x26a62cc89a8959f 0x18044dc8c0304b9 0x222e34c888a9373 0x5164c481450f5d)))) (q (q (q (w 0x26223d7c47912d9 0x40609c8101167e 0x25b61e3857d070d 0x1f02569c30b1195) (w 0x2b6e05f81871886 0xb5416c857b0745 0xbec49143a385f2 0x16ae2d581d485f7)) (q (w 0x2652297c5950a5d 0x12ac4ed492384de 0x265614c8a4e8957 0x276e0a4848109d1) (w 0x23622c4c3830b11 0x27c3f04a4f817e 0xc2c5f14ae18fda 0x27c3ed4ae58ada))) (q (q (w 0xf444314ae78fce 0x54c1f683f1125a 0x24ec32588d903a6 0x17f455648d98c4e) (w 0xb4638c82d095d3 0x340c579c1d104a1 0x26244d74af78542 0x87e09d821f15ea)) (q (w 0x1f8a42dc85b0fcd 0x118c6844b018f32 0xb4637882d09613 0x33dc3d94b0b902a) (w 0xa40b9879f04de 0x1e4c0ee814b04b6 0xfd605983f516b2 0x694069800d032d)))))))) (q (q (q (q (q (q (q (w 0x13dc2f8802b0052 0x149a0cbc3f50ab2 0x34c0de800d13fa 0x13dc302802902e6) (w 0x17c40cb802b0ab2 0x361fa855909ee 0x3412d89550f25 0x1ed40598405079e)) (q (w 0x4b4635400d87ea 0x77448f832501e2 0x1e340b9826700c2 0x2f5c05287b304de) (w 0x96c014879f01a6 0x1edc217802b0f72 0x2cc1fa87b5001a 0x362ac84f70be2))) (q (q (w 0x52c15483dd0469 0x165c3da8513113a 0xa745a88bd70b4e 0x1a4c34f87c10f72) (w 0x9b4137879f0f66 0x156427b85f10c0a 0x1f0a014c9a5173e 0x2d442c586871882)) (q (w 0x2e7c2ac84f70f72 0x2e7c34f87c10f6e 0xcfc08e89cc814b 0x16440ff858481a7) (w 0xeac00780a706ca 0x156401483db01a6 0x25a2053c60509ee 0x156427b80a710ba)))) (q (q (q (w 0x169c5a887b8814f 0x34e2ac84f70d3e 0x15645cf85f10a26 0x34c66f419789ee) (w 0x17c40cb817102de 0xa45cf855909ee 0x13dc5a884e481a7 0x24720b7cb9f0ab2)) (q (w 0x9c412d8259022a 0x144c45f832506fa 0x5bc35085a7123e 0x17c405280a701a6) (w 0x26945cf855909ee 0xa65cf86930052 0x1aac5ed86c103b1 0x15642f886050d2e))) (q (q (w 0x1b0459740a587e6 0x18146c386430e7e 0xfcc05285590be2 0x1b0441d40a58d26) (w 0xfcc05286931102 0x2962ac85f10c0a 0x1ee4218842f0ee9 0x26ba052c029014a)) (q (w 0x1c542cc81c3128e 0x11a4006869f027a 0x15642f8898504e2 0x10bc05287c109ee) (w 0x16f2053c0290f72 0xdf4619404d809a 0x29c615891f0a26 0xa4218855904e2))))) (q (q (q (q (w 0x189c2f887b9130a 0x1f0427b8b1f0f86 0x165c38d40a7814a 0x137c6c5804d0706) (w 0x52408540d389ee 0x70c1b282ab01fa 0x35d207ec57b0af2 0x247c28985bf005a)) (q (w 0x165c2cc85ab01fa 0x13dc5ed80d3001a 0x1f04218869f130a 0x17c42ac8029014a) (w 0x138c026400d8c0a 0x2f6c069800d0e2a 0x181434f8985014e 0x10bc2ac84f70be2))) (q (q (w 0x257a006c0290f72 0x4f43868715093e 0x115c232845d0eb6 0x1ecc10188df0aaa) (w 0x220435587c30f3e 0x340ca869f163e 0x10c421787b50f6e 0x181428e860f0f72)) (q (w 0xa42ac84f709f6 0x1eca006c0a50f82 0x2204355879f17ae 0x2943e085590c0a) (w 0x34043cf404d801a 0x247c289830b02ce 0x17c435085a70f66 0x345a880a50f82)))) (q (q (q (w 0x1ed4026855909ee 0x29e05d8d1a809b 0x1edc620852f0f85 0xa402680d3885a) (w 0x2d442c580a50f82 0x1362ac84f7001a 0x342ac84f70f29 0x2943e08d690f86)) (q (w 0xddc35085be81fb 0x247c0ea802d064a 0x24543d988cf0be2 0x10b43da846117ae) (w 0x1f0c31380fd0f6e 0xa42f8879f1ad2 0x13dc00680a50f82 0x3fa07ec04d0ab2))) (q (q (w 0x45607e85590c0a 0x2cc15780f9103d 0x1e941b283ff01e2 0x166423481c3047a) (w 0x4543d981330b2e 0x2d442f8860500c2 0x1e342ac84f7001a 0x1f0a026c0fd009a)) (q (w 0x1ecc0998b1f04a6 0x1343db84f7001a 0x3f42ac860501fe 0x118406987b4809b) (w 0x2943e08029009a 0x13dc0068b510b16 0x2fac0bc400d8ab2 0x365a014c6b51086)))))) (q (q (q (q (q (w 0xc841b2404d8166 0x34e2e28b20814b 0x29ea07ec3a719d1 0x2f1208ac0bb016a) (w 0x23fc468816f85da 0xa7c37d41798f76 0x34e069824c832f 0x6963e5882f0f89)) (q (w 0xd7408ac1150cfd 0x135c659845b0766 0x229c39641d589aa 0x76605a80e5089a) (w 0x1f5a01cc0390f3d 0xefc47c41ff905e 0x1a7c07e8ce906be 0x80e5d980e081fb))) (q (q (w 0x8d6004800b0bea 0x24005855d0405 0x966417879e8407 0x343dd87b5046a) (w 0x18142ae869f108e 0x80e2f7820284b7 0xa740d484571771 0x10bc25889230f66)) (q (w 0x8d43cf80e105da 0x80c3e0878d0f6a 0x157434f884704b6 0x2e004800b0c0a) (w 0x80e3ff882f0fc1 0x16f429c80491201 0x115211ac4dd083a 0x16f447e83bf09be)))) (q (q (q (w 0x12400789010152 0x12e02580fc8093 0x12611a80490a71 0x9bc13582590f19) (w 0xd1c08f82908153 0xd941e28ca3090a 0x4f46bf89470956 0x12c02485970b32)) (q (w 0x179c5a78ba50652 0x2c2f085d30bd2 0x1dd43da87b7001a 0x18142ae869f108e) (w 0x9b408e40498f72 0x345d2804b1afe 0x157434f88470f6a 0x17d46bf404b8c0a))) (q (q (w 0x211c3da800d0096 0x12e302855d0d3e 0x12c4c285f502dd 0x211c3da83cf001a) (w 0x124302855d0d3e 0x1a7c42387b70eea 0x12630287b90aba 0x2ecc2e98bb51501)) (q (w 0x1ee42ae800b0092 0x1264108bb28017 0x1243da8d7f0f6d 0x1574005869f108e) (w 0x2e00686050f72 0x1c404789470221 0x115c27584b506ca 0x1dec1e481f7118e))))) (q (q (q (q (w 0x12605983cf025e 0x1abc46388270e6d 0xf3c09e804900a6 0x1eec6b580bd016e) (w 0x1e343db87750f82 0x2f6c4408bb30f66 0x3447f800b0bea 0x157434f88470f6a)) (q (w 0x1ed2005c6050f72 0x20bc01c4049927e 0x1eec024804b8f76 0x12600587b5001a) (w 0x255c4a78a1d04e1 0x6542ae851d0f86 0x14e207ec00b0486 0x22a4030832b1b22))) (q (q (w 0x3f400687bb0aba 0x2c620858b0016 0x22cc47b411d81fa 0x47408fc7b712ea) (w 0x1240ca855d0486 0x116c3738ac6823b 0x315c4218395103a 0x5be09986270932)) (q (w 0xec458188f11405 0x19c42ca813309ae 0x123c11ac94f0922 0xe43dd816f0f86) (w 0x1e7c07f87b3001a 0x2c302855d023a 0x1f0c0b787b284b3 0xe407f82590d0e)))) (q (q (q (w 0x1574302811d0f3e 0x47600687bb0016 0x1264421881d1169 0x1a1c11a416f872a) (w 0x4cc0b787c3091e 0xe407f83d50f66 0x2c2ae86050f3e 0x4742e1800d0f76)) (q (w 0x283c05d88bc82df 0x184078881d10ee 0x1dec4d08ad6846b 0x1ecc35082350262) (w 0x12641258293053a 0x2c07e83d707aa 0x1eec0a9811d0b96 0x157408f816f001a))) (q (q (w 0x5bc1218049032a 0x1e7c48c87b48093 0x1a8428280ff0be6 0x343dd855d0c0a) (w 0x3f600580490f1a 0xa7417882cf13e5 0x1ad46a88c04823b 0x21dc08e80bb016a)) (q (w 0x1edc08ec3950266 0x189c5eb87b512ea 0x17a435d8260823f 0x204c434800f1992) (w 0x1184188864b0526 0x17d431389750f6a 0x1ecc4ab811f0f3e 0x1eec024878d01fa))))))) (q (q (q (q (q (w 0x14742ae800b001a 0x6f42cc81b082df 0x5bc21980cf193e 0x47c3cf85f517a6) (w 0x13242ae851d12ae 0x1e3400687bb0c7e 0x3f43d9800b0092 0x1f0c422894e823f)) (q (w 0x1eec2ae811d02df 0x9b43cf800b001a 0x1ecc024878d023e 0x189c0b7411d81fa) (w 0x1e7c005855d023a 0x1243c6811f04da 0x2b7a08ec0fd0f66 0x5be1ed89e51056))) (q (q (w 0x2b41188065035d 0x12441dd88d50ef6 0x217422b84d509b2 0x10b41ed816f16ea) (w 0x1ed42f9811d0f6e 0x47c136879f17ae 0x1e3407e87b30266 0x34005855d0092)) (q (w 0x894136801e8093 0x256400684050eea 0x1243e086050aba 0x7c46487b6803f) (w 0x1dea056c0490f82 0x1dea07ec231147a 0x3f4441811d972e 0x10a208fcaf10266)))) (q (q (q (w 0xcec5a885e71146 0x2b408f81330b2e 0x12c3c6826d05da 0x343dd80a90f66) (w 0x7c3db842d0f6a 0x1a4c30289590782 0x157400580490f82 0xde42cc8d9a823f)) (q (w 0x15f407e85bf11fa 0xbb4056811f06ca 0x12c3d9878d04da 0x1edc21687b50152) (w 0x1a4c4ac83c1003e 0x1eec02487c10bde 0x2c2ae800d0c0a 0x259419683148017))) (q (q (w 0x7e43c8b74801b 0xfe2024cbd70071 0x12e2f983db085a 0x29ca00fc01f15bd) (w 0x43a054c36510f2 0x122c03a81110226 0x2b6261891c80eb 0x2b1207ec3dd1205)) (q (w 0x30c2087c4d7087a 0x44e51880d1112a 0x1eda08fc397051d 0x1e7a0b7c7c1030e) (w 0x16c12b41b1928e 0x15f44648364844b 0x95e3848824846b 0x96615086850c91))))) (q (q (q (q (w 0x174420c8d3b0b59 0x12c43f2425b895e 0xf8c06e842284cf 0x9b6303898684d7) (w 0xa461f084bb1af9 0x1e7a154ca170f3d 0xddc2df42ab856e 0x10bc12d8286856f)) (q (w 0xd92143c6030016 0x16441fc42ed933a 0x16ec31288ce862b 0x2ec07643218ce6) (w 0x1744627432580b6 0x14cc15d80768653 0x1de1b0813b0f5e 0x68c04480451051))) (q (q (w 0x3542044cabb00de 0xf1c04942bb9526 0xc7c29983648127 0x4e443c806d155a) (w 0xd7e3b7879e868f 0x222a067c0cf0f3d 0x2f1c33a4361878a 0x130c36243838b3a)) (q (w 0xf0614e81a88757 0xf5e1b184b90849 0x3ba11fc23f0f3d 0xd720ecc0eb03b2) (w 0x366412643dd951e 0xbc417a81e9107e 0xfce22d84d487c7 0x2e4a1facc890899)))) (w 0x17f420843f98d0e 0x104634d861e87ff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,2040039),(6,11602063208964857975671800951727438177526618636332),(8,139102516093015),(15,73752887684684622807548052),(17,66498447197157976790220944),(20,314456416978594864539795243012),(21,73753035317191154599231637),(23,7231862348606625349765),(28,1026874047126208553),(32,62870636594530877306929284),(35,71939609694261269792940167),(36,68913383840948738905874473),(37,1121517267924459716),(38,81920126361641),(39,7305658333200229924999),(41,47831507533831),(43,468400752277372935),(44,1837521980321570894),(46,13503588686185123004494),(52,66527433515093),(53,56631157776391),(58,7859236318339858276500),(59,8080633277118218895492),(65,722988418703555085364703068164),(66,10773348932546904498180),(67,572025879132741702),(68,8486398587000874860689),(69,113809185407112),(70,7674638247921580048519),(71,936844940499099788),(73,7563957791725995524232),(76,74357719601440902302318798),(77,66525822763049),(78,77380587606836832525320352),(79,123703179010133),(81,1121518367771648213),(82,1031444175261311109),(83,3320765255823652986886),(84,8043753310768690528389),(85,127008962699471),(86,1148544913069760644),(88,14429888659),(92,50583239565331),(98,1148555359436914863),(103,14295408692),(105,4612172442925298786324),(115,9003056068993060839629),(126,1098998720098902164),(127,1121531562716307637),(128,7121299000295003660429),(131,6936754982421592703109),(135,307038449625372706996845379616),(137,73752592536779441709686917),(138,1842020079907446816),(141,563003285440143392),(142,9663938580),(143,4095609582160590848076),(147,999903583431557262),(148,9408807865323961450646),(162,66498041373285356730941576),(167,140754602934447),(171,6308945939),(172,468430992672743433),(175,5922721126019523290836145675747332),(183,14362312789),(188,1026919678335582293),(195,16979255381),(199,9408884439712974512304),(201,302088200883787143912926838834),(203,15089999637986056552494),(204,140204713124047),(205,1026943868463816800),(208,468429890140889129),(209,7674638263316085088398),(210,8412670166289969750057),(212,563000534983155732),(216,12685000756),(220,140204243140801),(221,567488191557648428),(223,8707894651364685815941),(224,42207532655818064223487422742362464392),(234,37782510954693658648322080),(235,1139544861244399800),(236,29319771931442977786036246),(239,9408979023552426246357),(240,138554371768461),(247,114905944981512),(249,468430990793498671),(250,77078282337941882249027756),(251,140752589643984),(252,1148557008100360373),(254,77078245480472634096861318),(255,8265096163674661756969),(256,2454426608217461897916756739112964),(257,9371972926716181389353),(258,1139528917520515253),(263,141304223694912),(264,35738154803217),(270,4787215711312250152694669966196900),(271,120959232516244),(274,3557031941),(276,106115355779217),(281,3837386693625053306912),(282,139104127475918),(285,139103590686901),(287,12013690932),(288,8707709976289488437393),(290,57181383213061),(297,572010485164728352),(298,2751725590),(299,30226466282644251840389124),(300,563017027187785773),(301,633902378212016725990982746327),(302,846777897163456660),(307,1026944425064693846),(309,1108007568621101203),(310,9187491979034535583942),(313,53330676531260),(316,311994441428738269417878962194),(318,40878588658345834001383438801733976212),(320,495453140528324615),(323,9445881520549038661847),(326,628949711360505988119847649435),(327,3542202753600629358668),(328,1126020867820282043),(337,139100368650340),(338,4575080794195117850668),(339,68725584339004),(340,140204712845364),(341,12953559092),(345,16980091054),(347,9445795942808457617584),(348,139101174472756),(349,122106193817057960648998944),(353,1112492474403037332),(355,4685932413567103057924),(356,623988277804270929959900577932),(360,288265014660677676),(361,4612176961917619044372),(362,12953575596),(363,1148557009710751933),(365,69825297276990),(367,468412845562855429),(368,77379554490089513927573649),(369,76774980764684476340158606),(372,8117414164830398611590),(374,77379554472072916932067488),(381,633901471001080129458791751865),(387,9445602264933327044753),(388,2515276312909971341079932716826660),(394,604183958291987807583545737422),(396,10847153946333620658216),(400,5192928282312582728862953171296348),(402,3556950021),(403,139103723774005),(404,1130524467044843668),(409,68725852823612),(412,436895897461628969),(414,74357129229057803783684231),(416,1567320846489067604),(418,387355199229968388),(419,73752408055824055025148037),(423,69827377741871),(427,1567320846489067599),(429,1139547610292060344),(430,224306412503116),(431,123709488275508),(432,1139534415682797773),(437,38388006873149258003284014),(445,1153045214564941969),(447,1139547610023633080),(449,77380661420849021664755887),(450,4686036001857030864941),(453,468430991934496847),(455,69827377635407),(456,69827377619015),(457,4686022491057880162372),(458,563017030409134125),(460,17114554581),(461,38387453479846891496267846),(462,1153058410315161784),(464,14967087313),(465,633902075463985433723507564729),(469,1153061708849930412),(470,851249055224209428),(474,2140043014223769698320),(476,563003284902903825),(480,563000535318700052),(489,161085232160777),(491,9408947489558740271319),(492,136902151184436),(494,15052980062794711400480),(495,633897239760711477156027613318),(497,222852783929048800919285923860),(500,4686035998008270356532),(501,3394583758416938303494),(505,563003286044237856),(506,218259971039241),(507,3557064723),(508,140204444344510),(509,990910679573102740),(511,8523427206229543993549),(512,38084963802053049397657676),(513,9261364524272049627284),(516,4464607518428148318249),(517,9076811516241478590662),(519,17114456257),(520,139102986444973),(521,9298185902040080334868),(523,53332018872397),(525,213856219611140),(528,999917878962077846),(531,1148557009912430812),(544,46732801286176),(546,105015239254048),(549,119860794851473),(550,26642366473),(551,1148544913942167758),(552,454892702644117512),(553,97926828761958442332684358),(559,441397847553171506),(563,1002769818758124531896023425045),(564,1044961022799421613),(565,4686035998007800537120),(566,414377898989232148),(567,66525151658025),(568,9445746396066469290144),(569,1153060607929049209),(573,17114833111),(574,9445746394417000456352),(580,69825095983126),(585,851230912812589076),(593,468412297619251205),(594,4649007398023202455628),(597,137454054760658),(611,628941247698974383220416757902),(624,130307094978766),(627,1153061707440685272),(631,1153045214430691535),(634,139103590424753),(638,9150598488138068787264),(639,633902378211985201893505482950),(640,468425493705162760),(643,468418346275315733),(644,490938544308133925),(645,3984965149812410785837),(646,140754468642997),(647,139102516609205),(650,1062977070777794724),(653,1071984270166614182),(664,257522357292554423749882986500),(666,17114521793),(668,1071984270166769830),(669,59927746158624),(670,1026939476591943827),(688,59380540940373),(693,9445872500154771898583),(698,292763115857453076),(707,1153060609204011182),(708,1135037413527888044),(712,1031444175731146949),(713,9445746398265492545696),(720,9408884439714182652111),(721,32989308690452),(722,628945781760990156851004973196),(724,224853684822022),(727,55531511914549),(728,4538191810746502094868),(729,609133602644441471966393925640),(746,140204444524760),(747,9335178530961013309619),(776,387342556859727892),(777,141303955308668),(778,70126147029208501911461908),(780,1076417492459208791),(784,1153058409375531192),(785,1148553160883421371),(788,9335083933376794034340),(798,8117414164280642797701),(800,9445795929614452318384),(806,4021858607171692167176),(807,309514329667076999896604573728),(808,9482766002593493065876),(809,633901772789241148365995319316),(812,633901772789241148368143024181),(813,1153060608667254972),(815,46733271195701),(817,77380587539282830865899540),(818,1148557009174143191),(828,1153061708313116862),(829,1135032458745126981),(830,9408839381174900383916),(836,563003284097703977),(837,9408965514403885097150),(842,172884213530617436511974058655058735145006),(849,1148557008301646014),(852,46732801212424),(854,216057591799814),(855,218254266122244),(856,53329065590801),(857,213858904293420),(858,222652312633348),(859,3318039),(860,224851335888900),(861,81919790981188),(862,9076843046387410395302),(863,572025876515348512),(864,9335151506615074267348),(865,88859885128368867581952006),(867,37782953708079925550268453),(868,3350805),(869,2662705),(870,1148555359436914878),(871,1153060608666992819),(872,3350807),(873,53332622442513),(874,3219739),(876,633901769136772302178475221033),(877,3350817),(879,3219749),(880,3252517),(882,3350821),(883,572024229395554336),(885,3252519),(887,3350823),(888,216057927548972),(889,1787960941393371154),(890,217707194990636),(891,1769946542883889170),(892,222105241501740),(893,224854020571180),(894,14314894102872073764880),(896,468427692124020744),(897,2535558722512147150374194114510852),(898,3099287204209620992004),(899,3350833),(900,213861052039244),(901,69825297096763),(902,216060075294796),(903,1008875041712513077),(904,140203236565190),(905,1139540463198052540),(907,4686036000755103023164),(910,130304812490874),(911,1824027674583752780),(913,3252549),(914,3318085),(916,222657145061452),(917,14757823148216879308818),(918,217709342736460),(919,123709890896076),(920,216060880781411),(921,14967038078),(922,3542180230654153293840),(924,3318097),(925,68723436593188),(926,140203236565127),(928,8560320691626237665413),(929,3318109),(930,15053106167432971141196),(931,3318111),(933,140203236532443),(934,192965498683396),(935,76473007712841929865994260),(936,56630687858729),(937,3394583758416938008596),(938,1139531663681945745),(939,140203773345996),(940,4464575992131244785671),(943,3837377668281373466665),(947,18135842856281024290144260),(950,18135842856281025699545094),(953,9445804950009323200717),(954,16980295892),(955,2109620692289712716710386317246500),(956,7896071221203576725568),(965,572013784035156030),(967,29139809861637),(968,136901614182452),(971,29140413874181),(972,1139533859148005463),(973,139103724937380),(974,51133398310982),(976,38388006891177951573426236),(977,55531511914516),(979,140754602811564),(980,534854477731978009061391564837),(981,468430992672677956),(982,140204712960188),(984,28715308972093318854197292),(1030,56631157776466),(1031,1139548160517644476),(1032,101167217877125),(1034,69827377741886),(1035,53332488495121),(1036,68726255427661),(1037,56631157776406),(1038,563003286044123168),(1041,6509740049),(1046,53332622712849),(1047,55531041890345),(1048,1067469668241670228),(1049,990909028627644563),(1050,9445881507354093674656),(1051,9408852906269715611783),(1052,1148557008771539137),(1054,495453140528439366),(1055,292763115857379348),(1056,1026926273861558336),(1058,860256254814593077),(1059,9445854497302006997205),(1060,17114325164),(1061,468429892758446116),(1062,1148541614467752086),(1063,9445746394417134674080),(1064,1139534415548506272),(1065,1148555359436914881),(1066,222656809050118),(1067,2875675),(1068,136904567431383),(1069,1139537163924217958),(1071,1153060608197492924),(1072,9335174022963004088513),(1073,4021840617514677665836),(1074,3320765255823988736044),(1075,563009333223759925),(1076,1098981675520925843),(1077,869299194305118384),(1078,563009333156831302),(1079,468429890140667909),(1080,9076811514592278274183),(1081,1153058408234655928),(1082,12953329760),(1083,5838733319),(1084,14832804046),(1085,105015844151461),(1086,1153060607593390268),(1087,140754468577468),(1089,9445872504002122743953),(1090,123709689569484),(1091,10133774368),(1092,1139534415481462938),(1094,16980353230),(1095,382843355748802580),(1096,68725986926624),(1097,77380550686333686760734917),(1099,1121522216464916676),(1100,53330676187144),(1101,454896551270359060),(1103,69827377725500),(1104,572025878327337013),(1106,2751725588),(1109,1139547610493419735),(1110,1148541614937571473),(1111,4095636601008770613294),(1112,9076770979996205498463),(1115,139648782286864),(1116,9445881522749001547998),(1117,16712114228),(1119,14228693133),(1120,139100905971886),(1121,1121514519011033236),(1122,468429889805295621),(1124,16980336855),(1125,463926291520200745),(1126,9445777927860393476271),(1127,130300517498972),(1129,3984965149814021595204),(1131,16980287681),(1132,314474552304933305401481699348),(1133,2617507847),(1134,609133602644441471966393999392),(1135,563000536660975669),(1136,454910295165706260),(1137,9187491979584291397839),(1138,66523675041828),(1139,1153061709319971029),(1140,9445602264932790042685),(1141,77380034150470326601253037),(1142,562985691106377760),(1143,11953940565911451246596),(1144,1153052362061512877),(1145,9445746396616225120463),(1146,9002984003701568995476),(1147,1153058409375523029),(1149,4685909891720541642772),(1150,1153052362061488304),(1151,15301517381),(1154,1157562007659970644),(1155,140204578291884),(1156,12953575613),(1157,140750441873584),(1158,69827377856604),(1159,10133700616),(1160,29140346839060),(1161,55528894308390),(1163,9408884439714115485872),(1165,125350500278292),(1167,9187541525778134745284),(1168,999903583431557270),(1170,544991085953859592),(1171,55530035380265),(1172,604184865318429912086008791125),(1173,55531042029609),(1174,68727664648261),(1175,1139547610292060353),(1176,140204712976565),(1177,57177826205734),(1178,1783495277937418316),(1179,1139538264443338916),(1180,8449599695888791535749),(1181,563009333223923732),(1182,563007134804582408),(1184,382843355278901268),(1185,563000536661000252),(1186,1153060609539711191),(1188,9002839869819446468756),(1189,1153061709118496958),(1190,15101280465),(1192,9445602264932790157472),(1193,140204712845519),(1196,1139547611433074872),(1197,1121531562515169473),(1198,76472860125378542785101984),(1200,1639370194458026028),(1201,9335151500565344141472),(1202,38387896237737305700835372),(1203,17181450424),(1204,8560320698775009263749),(1205,130300517253180),(1206,9335043405928150999180),(1207,109410601730128),(1208,563017030140862524),(1209,9076811516241478590614),(1210,1121523864994226360),(1211,4058752127208035762198),(1212,161084493905996),(1213,1008905279020638229),(1214,1787976885586771972),(1215,97926828761958441661038596),(1216,9445854497301537136824),(1217,77380439978843247753199800),(1220,12953559214),(1221,1148555360443572417),(1222,37480242588286357860892692),(1223,8412580035474758303764),(1224,38387490413869084560539692),(1225,468430992404308006),(1226,68725651234869),(1227,16712015972),(1228,1153060605781278880),(1229,9445746397715736666272),(1230,9445746394417134690464),(1231,1153045214162190541),(1233,9187586560124268249257),(1235,1153027620096901265),(1236,8523251542751781896337),(1237,314473645979557527896218501152),(1238,846777897163235461),(1240,16711688376),(1241,56630687973398),(1242,110016861721360227189096492),(1243,69825498677327),(1244,574473397238435683150463410340),(1245,1153061709118496990),(1246,1022418282630906004),(1247,1040457422433992870),(1248,1148539965200146604),(1249,141302344679488),(1250,8301827554674377588872),(1251,8117414159882596286597),(1252,544992186539229222),(1253,56631627538470),(1255,9298185902040080097321),(1256,56630687997974),(1257,1139534415213011092),(1258,139101174472878),(1259,1031446924644491461),(1260,69827377872958),(1261,9445746397715736731841),(1262,1153061707843354796),(1263,1153061708849963198),(1264,140203236565158),(1265,9445881518899099713708),(1267,1787980734951243780),(1268,15301812329),(1269,544994935452770372),(1270,1135032458745421929),(1271,38387896273771601955930159),(1272,468430992672219143),(1273,30527775292244086690578438),(1274,3136320334185749331972),(1275,455616642962511951453515063364),(1276,31131979875570177766735876),(1277,136349106503689),(1279,7121289990348714803263),(1280,4685972948162437439538),(1281,140199880671404),(1282,468427693399597064),(1283,57181114777617),(1284,4685972947612547407904),(1285,990910129817288885),(1286,387322213545590788),(1288,69825297129531),(1289,53332421550148),(1290,572010485097603104),(1292,238718270792957957),(1293,60480052568151),(1294,12953575550),(1295,53332018831392),(1296,468429892288651341),(1297,292768064733552672),(1298,7674714833305843409036),(1299,140204712845505),(1300,10805051408),(1301,140204712829133),(1302,9003002018649834406069),(1303,1139547059529613432),(1305,14967038156),(1306,12953460752),(1307,55531042111529),(1308,4686036000755103023157),(1309,37782510954677715259981856),(1310,4362240017),(1311,1148524020469465248),(1312,9445872501254350430382),(1313,563003285440167968),(1314,17249050720),(1315,563017027993190445),(1316,134704470204557),(1317,68916889244808477129744544),(1318,139103322226833),(1319,50583239565348),(1320,9408965508355497582782),(1321,14429642884),(1322,69827176046639),(1323,1819488887564034066),(1324,1148557009576493229),(1325,77379960255384546129690686),(1326,1135033558257049705),(1327,15436030057),(1328,69826370846779),(1329,140200686092464),(1330,68723839180817),(1331,32946955209650384962371588),(1332,572024227247915055),(1333,46731995906053),(1334,37782474056700813969571856),(1335,1148557009711014095),(1336,572025878663061551),(1338,2361444477154332344336),(1339,9445881518900643741918),(1340,218255205777426),(1342,486445391383175204),(1343,31435244456218456838176772),(1345,932341890627543180),(1346,131404458352765),(1347,563007134804648013),(1348,68725651284027),(1349,140200686092433),(1350,468430992672809039),(1351,53332153065504),(1352,123315045737117300424278060),(1354,17247993920),(1355,4575283473772683313196),(1356,1062976521022120100),(1357,71334445664062866655125668),(1358,96114288681857373589422126),(1359,1148557008100319445),(1360,3837314625581896466439),(1361,4021840609816753848364),(1362,3837386676580475330592),(1363,563017030140936269),(1364,74961665957369359715844246),(1365,441403896880578610),(1366,9003002018100078477460),(1367,127008023109777),(1368,1148544913942167745),(1369,571992890025566240),(1370,9445602264933595422880),(1371,140204712566957),(1372,25692551701197325070286852),(1374,1121517267924459668),(1375,57179973910569),(1376,9408947493957323702462),(1377,9076798001594171441302),(1378,4575211414528975290444),(1380,50583642480708),(1381,9335151509363248971948),(1382,1148553159809441964),(1383,127008962420909),(1384,468430992873914404),(1385,887265758219247657),(1386,74357129229057803178737672),(1387,1153027620231151761),(1388,999917878961684551),(1389,53332153114677),(1390,7674638256168252850309),(1391,73752887684684622807072900),(1392,9371959417022582866041),(1393,1153060608197230779),(1394,1044961014946766885),(1395,8486515701484524347494),(1396,8449599695888791928980),(1397,1148554809748152533),(1398,563003286044188704),(1399,139103053717710),(1400,122610177990860),(1401,490925348289355796),(1402,12953534641),(1403,572025875709927444),(1404,138544975421525),(1405,69827377872990),(1406,77380661402830224840327313),(1407,9408974512256620175567),(1408,1139533865389334624),(1409,1153061709118619823),(1410,57181114761233),(1411,468427692862636064),(1412,314474553005990655443782287404),(1413,38388006882156456922431532),(1414,563007134804754509),(1415,130307430326404),(1422,55531511914501),(1424,563017030878896181),(1425,131407076188294),(1426,6510329873),(1428,9335178535360133865692),(1429,722987208486467894123423760388),(1431,1153060609606852828),(1433,1099008066954502340),(1434,1044961021390258340),(1435,1139547609419669688),(1438,463926292661051433),(1441,11678351515),(1442,727940178934488086356751859717),(1444,1837528578062385196),(1446,9445854496202495033446),(1450,140204444524728),(1451,56631157776469),(1453,9076770979996407218326),(1454,1139547611433050296),(1457,4575283472122610548773),(1458,224855966539780),(1459,3468393257657849970692),(1461,8117526762517664243845),(1463,563003285842878496),(1464,52232909922324),(1468,53330676203540),(1473,1153061707440578750),(1474,1153060609606852796),(1479,9408884438062700404912),(1480,1153061708313141438),(1482,140204713099439),(1483,2147647505),(1484,74659729681894428019957924),(1485,9076770979996205965462),(1489,117661570228367),(1493,999917878962151559),(1494,1121518367436087431),(1495,1035933475532513344),(1496,9076838537839242788999),(1497,1121530463204942039),(1504,139104127328388),(1505,1130525566757953671),(1509,9408852909568317587616),(1514,562985691106394148),(1515,563003285440045109),(1516,923334691372802184),(1519,125358352932996),(1520,140204712845487),(1523,9445881511201579065520),(1524,609136020754362200886062203014),(1525,1819489987679658030),(1526,9076798003793396162710),(1527,67623992074276),(1529,140204712960220),(1531,136904834859108),(1532,1139534415213011140),(1533,1121531562246709432),(1535,9335178535360133562461),(1536,563000534983155748),(1538,563003284097843253),(1539,140199880695953),(1545,9445872513900344991932),(1547,88859885128367218314510342),(1549,139104060408001),(1550,563003285440069692),(1551,2535603286540910613948541442342918),(1552,563017029805056045),(1553,563000534513369133),(1555,9999556640),(1559,9445881522748867059900),(1562,140204712976574),(1564,27204004159657838140555282),(1565,9408961009155393257656),(1568,572025879535558743),(1570,1639370194458083389),(1571,69827377356839),(1572,29319956398883712532529156),(1573,563003285440184340),(1581,53330676514864),(1582,116561924366501),(1583,1139538264174731440),(1584,68726724984883),(1585,16980222145),(1586,544996034964398118),(1587,544992186538844167),(1597,468430988847120391),(1599,9445872504002324045969),(1601,1139547610292060348),(1604,6912925715),(1606,495453140528414807),(1608,4949452701289053749914950640992326),(1609,1324083581899038729),(1612,4649011904371877331020),(1613,563017029469773901),(1614,37782953708079374922121269),(1617,1153045214564819104),(1618,906210194384796718875747663942),(1619,563017029805154349),(1620,1040455223477985427),(1622,38386900045993434027507756),(1623,544991085618315332),(1625,53332622811168),(1627,126459139006569),(1631,2140029502325107515398),(1633,454892702778335252),(1634,3542193746401240399948),(1635,69824827506767),(1637,1783478785128718412),(1639,15101305038),(1640,572025878663061566),(1642,9335065933273747816608),(1643,9076870068535266394247),(1645,4095636594410358423596),(1646,116561924366485),(1649,66523675041830),(1650,9445746397715535364256),(1651,53330676531248),(1653,1139534415213011077),(1655,562985691710398512),(1656,572013783833829438),(1657,121502813560914),(1658,31131795439656287464644612),(1661,68726725238869),(1662,1112492474403037348),(1663,57177826205732),(1665,69827377856572),(1669,454896551270432809),(1671,495453140528382039),(1672,46733808074805),(1675,55531042127925),(1679,118478567708927282362253318),(1680,572024229798330447),(1681,572024229798355023),(1682,3099363781346339233798),(1683,55531041947701),(1684,8302025743299115614368),(1685,123709488275664),(1686,14905203422929881440260),(1687,68725584339012),(1688,68726255476821),(1689,69825901322327),(1694,4464575992130506661895),(1695,468427692728123400),(1696,14811038588914363713847305),(1697,69826370871355),(1698,68725181472821),(1699,4362256401),(1700,68726725271643),(1702,68726724976693),(1704,1819524072808636460),(1705,554003234286264358),(1706,468430992672546863),(1707,31435797966661147397955637),(1708,47831507435527),(1710,572010484829167637),(1713,15089900570890291265540),(1714,1144038011215790096),(1715,486445391383273513),(1718,140202833838225),(1721,139103322218702),(1723,123709689569486),(1724,37782363340203724858834988),(1725,468427692258238472),(1730,38386900045998382567800838),(1735,314473646016437503046470606892),(1737,633897239760463712101279219780),(1738,38386715538020300755558444),(1741,1153060609204125870),(1742,1148557009711046881),(1743,1148557009711013988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd459081c717dd 0xaca20cc29b0a76 0xd9443f8071011e 0xf2434c885103ee) (w 0x1e7a20ec4870282 0x5ac3cf42c18582 0x5860b0879e82d7 0x1e7a12fc25f0f3d)) (q (w 0x20443cf426384c6 0x986130879e8847 0x1e7a15ac2b50f3d 0x9743cf426584ca) (w 0x32e065879e84bb 0x1e7a064c0c90f3d 0x17ec3cf40d181a2 0x10f6300879e884b))) (q (q (w 0x1e7a22ac5ff0f3d 0x5943cf426984d2 0x8f611e879e82cb 0x1e7a157c2af0f3d) (w 0x59c3cf42b18562 0x5b60b6879e82cf 0x9d20b8c1710f3d 0x90c13842758486)) (q (w 0x5ce121817284e3 0x1e7a0bbc24302ed 0x26b43cf42c5858a 0x123e4a4879e890b) (w 0x1e7a26ec8c10f3d 0x2c43cf44df937a 0x138e55b879e8163 0x1e7a272ca0b0f3d)))) (q (q (q (w 0x14f43cf45059496 0x149e603879e8a3b 0x1e7a11dc23b0f3d 0x33f43cf450d8a1a) (w 0xa8e151879e8a5f 0x1e7a299c24312f5 0x7e43cf453d8cfa 0x1556501879e83f3)) (q (w 0x1e7a161c2c30f3d 0x21a43cf45599732 0x143e287879e8abb 0x1e7a2c2c9310f3d) (w 0x6fc3cf421d843a 0x165e3a0879e837f 0x1e7a164c2430591 0x11a43cf45ab8ca2))) (q (q (w 0x816102879e88d3 0x1e7a07fc0ff0f3d 0x2b3c3cf45ad9372 0x5e612181788ba7) (w 0x1e7a121c9f70f3d 0x28b43cf41138226 0x5400989408beb 0x1f7400587da8027)) (q (w 0x9d60ca82748bf7 0x189c335811f1029 0xe3c1c88352823f 0x18065b8828e8bff) (w 0x1452302c14d04a1 0x187e2bc85bf06ee 0x1f9a321c0bb1431 0x17b2328c5fb030e))))) (q (q (q (q (w 0x9922f6c639047a 0xc52338c23d055e 0xc5621583db0bfa 0x2b0a26fc4df0a2d) (w 0xa5c0cb467d8c16 0x12a423a88ac832f 0x12a609e8ca288eb 0x182c31b84b90ce5)) (q (w 0x179466e82648973 0x217c5c2862906fa 0xdf622a82b90d36 0x1c4c6758bc117f1) (w 0x1abc659872c8c53 0x1dd233fc0bb01c6 0x1a5e20286858022 0x1aae3e488d70fad))) (q (q (w 0x1f0234bc6970f81 0x338c3c64187830e 0x21d44ea8ab48d8b 0x1f0436287b90d3a) (w 0xb3c0f481ed0f66 0x98a34ec2cb03ca 0x1932362c5cf0bbe 0xdcc2b9464d829a)) (q (w 0xa743258b210e27 0x1c6e38f8a3a8e2b 0x266239bc6e710c9 0x54c389473f8d36) (w 0x1c4e0db873b1a9a 0x2c023a0c9f51a2d 0x5b428a475b88fe 0x176c560476f8af6)))) (q (q (q (w 0x1e564b585148f27 0xbc2069c29d01a5 0x11f41b242bb8576 0xffe1ff836488fb) (w 0x9923cfc68d1705 0x9920b5c2c102d6 0x1b454147a582da 0x1afc39b45278a4e)) (q (w 0xbd4231845b039a 0x227c590813314d2 0xfca0e6c627053a 0xa542d14737892a) (w 0x2fc1698a4e8f5f 0xc2c0a5894085a7 0x1f6e05f85110a26 0x10bc13688710685))) (q (q (w 0x288c178426d8c0e 0x2a8c1cb8d428fcf 0x79c6a9481190c6 0xd8c13641e794aa) (w 0x163c4ec426d8016 0xf44186897886c7 0xfb41f8801b02ba 0x2d22409c0bf149e)) (q (w 0x105c433815d0dca 0x13ec4b885c31802 0x3061e080c1053a 0x25c406085c51845) (w 0xb1464140c1853a 0xfc41b48752882f 0x1aee35d8264903f 0xa744338c9d1839)))))) (q (q (q (q (q (w 0xacc52c482188c2 0x20963058be10756 0x34b2285c1d30a15 0x28f463380bd10aa) (w 0xf4c0ad48279a8e 0xf4e32283f082b7 0x21f202bc55300ad 0x12d417044838906)) (q (w 0x12d6529842885c3 0x2492322c3110cb1 0x1dfa01ac035007e 0x182c1d5441d883a) (w 0xa63c780288757 0x1e340328063001d 0xd1e06683469053 0x1cb439a872308a5))) (q (q (w 0x163424f839a88a7 0x7447a439b871e 0x20ae22b8320803b 0x1ed241dc4611275) (w 0x27c3db484395f2 0x1ee442ec7b510ab 0xd940528b3490d3 0x21c61f084aa814b)) (q (w 0xa243ec45708d9 0x1a4c286487f98f6 0x8a611483069103 0x2aca183c85106c9) (w 0xd7415d819714aa 0x4d41dc87370e52 0x6cc3c641358c4e 0xaee155825c8367)))) (q (q (q (w 0x1e32117c22f0f19 0x268c3c6416782ce 0x127c1c78c908e6f 0x15a62b4878c90a3) (w 0x12fc2d085e110a5 0x19d422288fc897f 0x9ee13d8a60888b 0x23841f38d570ebd)) (q (w 0x78a1f3c6d90622 0xe5c66d422b8456 0x15bc49689ea8ceb 0x222e11681e28db3) (w 0x120a196c32d10a1 0x1a143db44838d32 0xcce19983f28d0b 0x135a428ca670ac1))) (q (q (w 0x18ec1484895869a 0x18ee2608baa8523 0x20d2328c85b0ca1 0x11ac0c348358d1a) (w 0x2a606680a888d7 0xf5a2fac43d0be9 0x10f408943d78c16 0x5060a082e08227)) (q (w 0x682170cc9b030d 0x17dc36041a18aa2 0x11e2cc80468d83 0x40226fc45509bd) (w 0x182c12d41019212 0x79e0f581e684b7 0x29b20f5c5411949 0x189c534485b88c2))))) (q (q (q (q (w 0x51609f8144913b 0x24f219bc3370735 0xbf417d439b8a9a 0x4e05e801285f7) (w 0x1e3217ec4f30eb1 0x89c3c642238446 0x5860b0878c844f 0x1e3210cc2190f19)) (q (w 0x15943c645678ace 0x156e2ad878c8acb 0x1e322afc55f0f19 0x9a43c6426f84de) (w 0x8c6118878c84d3 0x1e3210dc21b0f19 0x1943c641a7834e 0x18e031878c80cb))) (q (q (w 0x1e320b2c1650f19 0x62c3c641898312 0x6360c6878c8317 0x1e320b1c1630f19) (w 0x6ac3c6416982d2 0x1d663c8878c8357 0x1e320d6c1ad0f19 0x6540c841af835e)) (q (w 0x5d60ca81748323 0x5da0b9c19502e5 0x65413b4177832a 0x19e0ca806684ef) (w 0x340a0cac19504e1 0x145a138c2a10c9a 0x5ca3c6c45502ce 0x77628b851103ba)))) (q (q (q (w 0x21aa28bc58f13dd 0x7ec0c8479185aa 0x15841e98d2683f7 0x3442435c0bf0622) (w 0x2fc169850307a6 0x1cec01d870285a7 0x54c48981a108a2 0x12c44ed43d380c2)) (q (w 0x1c0e67a8bd488a3 0xed2451c6031875 0x358c3b843b594aa 0xcc420081eb07aa) (w 0x51c4e241eb9912 0x21420a3c06d0462 0x10f41324771865e 0x229e550853090a3))) (q (q (w 0x5aa049c2310125 0x5ae2f285d10196 0x212408c82c1020d 0x11b2083c0cb022e) (w 0xafc6094119817e 0x9a418042bf8c66 0x22a62c6883c8603 0x22b6113821b0385)) (q (w 0x219a459c20f10bd 0x9b41b2486788c2 0x10bc34f899b133a 0x22f621788e2916b) (w 0x23062bc831d0a29 0x5ca463c72712fd 0x14641c381db004a 0xaee06782ba804b))))))) (q (q (q (q (q (q (w 0x961e285790049 0x101419380110ca1 0x93400b815c864f 0x1bc414c82370e76) (w 0xec29840178dbe 0x21bc076823919ea 0x244c03081531986 0xdc01e80ec870f)) (q (w 0x122c18e83fa806f 0x13dc0b48968863b 0xc8c47a41698ab6 0x14c60ca85688a33) (w 0x72328c8ab166e 0xa642d1401d8042 0x1b7e391831a8b47 0x228a391c56912b1))) (q (q (w 0xb3c1b148a38ad2 0x1405a876686c7 0x2bec6aa87b091a3 0x13cc4c8866b107a) (w 0x126403547b18c4e 0x20f62a387f080d7 0xb5a320c39f0c81 0xb7418042d78c16)) (q (w 0x13741bc838291ab 0x18c42be8c2f0caa 0x16741594379884a 0x254c4468bf28707) (w 0xd0c33e8aa889bb 0x2b443d58b628687 0x6ca318c4f30ac2 0x62402181c302c2)))) (q (q (q (w 0x157c0c586bc8cab 0x109415c865691c7 0x1eec47f86588caf 0x24dc62f8c5c8cb3) (w 0xa242f088ad0a22 0x17dc2bb885f165e 0x13c46c942898aca 0x157c2cc88e30436)) (q (w 0x198e05f866291f3 0xf443d5850b152d 0x13cc693856107e2 0x198c3e58841131e) (w 0x142e2a3863f017e 0x5ca2b0c6630cb1 0x89c2df402d805a 0x16ca0b9c5650af6))) (q (q (w 0x1e1c1f0805f025e 0xec41e283c906ca 0x56c1aa43e1877e 0x7443188a21157e) (w 0x212c4698b1d1592 0x14520adc7fd0cf6 0x2fa21aac56502ce 0x198e30584af106e)) (q (w 0xfac01a83351391 0x1f2c2798a870f56 0x29da01ac5471082 0xe2c0f543eb8b9e) (w 0x564586824506a6 0x56627985470662 0x9162c8857906a9 0x7d22bcc5570ee5))))) (q (q (q (q (w 0x173e2ca891711e2 0x198a3b9c9cf0fbd 0x10ac2058679074e 0x1eea1d3c4af07b6) (w 0x198e3da87bd10d6 0x8aa3d5c1491945 0xc2c45f888f0526 0x15940b1857b0a2a)) (q (w 0x20de3da80bf0cc6 0x6b2425c14912a1 0x23f444246558caa 0x1d2c2af822f031e) (w 0x11c417648858b2a 0x10ac22842ed909e 0xbb621582ec88a3 0x172c1ea864316cd))) (q (q (w 0x11c1ef4471901a 0x13dc2af85990316 0x58c2bd8a98808f 0x8bc023884a87bf) (w 0x160c0b18512808f 0x172459545838bee 0x1de63bc87c4909f 0x234e3da80690f6d)) (q (w 0x178c5e18b23083d 0x107e30586770cf2 0x1eec47f8a130c61 0x18fc3de888d17e6) (w 0x30441087ba8bc7 0x1d82060c8430f82 0xd5233cc15d0dc2 0x178a410c56d0616)))) (q (q (q (w 0xf5c1b2836712a6 0x183c21c868512a6 0xde61bc83648bc7 0x1eea060c5e30181) (w 0x34c46978cfb1042 0xe3408d8069094a 0x198423084d909aa 0x2942410c7c10266)) (q (w 0x17841d588490b4e 0x130c3c683550ede 0x30441043558aca 0x2aaa060ca5f0bc6) (w 0x2b646bd443f887e 0x208c02f849101aa 0x8cc00b45a7964a 0x7a410a86ff0e1a))) (q (q (w 0x301447684190666 0x102119c133053a 0x2a0c1b280a5078e 0x15940b38355117e) (w 0x3043da40418462 0xd9421c83d6814b 0x1f2c509863106ce 0x18fc4a984dd1082)) (q (w 0x1f342a387790c1e 0xfc2060c0a50f8a 0x178e527883b15ca 0x1023c6c461017e) (w 0x169c3be80b11452 0xf5c01a85650f1a 0x3043e884610872 0x1f143e685470ef2)))))) (q (q (q (q (q (w 0xd63dc860f014a 0x1a0c2438d9d0cb1 0x35ca020c60b0f82 0x10401a40a594de) (w 0x297405282888083 0x182c01a868d196e 0x27c3db8041014b 0x35cc32d4041806a)) (q (w 0x30634689530afe 0xd940e1828b1111 0x254c24180c10b3a 0x1f04060c6a30cca) (w 0x159430a43d78526 0x2fc68886630616 0x1c52020c041053a 0xaa43e0457f8cf2))) (q (q (w 0x1e7c4ef83648b3b 0x209c3c345a78d1a 0x19ec22b8ad11ada 0xf840b9815b0ffa) (w 0xeac0e2860b095e 0x29415488030d1a 0xd92020c041006a 0xefc5f340a580fa)) (q (w 0x15940b3861f06ca 0x18dc438415b8d1a 0x166c415883487c3 0x12a41f08365077e) (w 0x182c257868d027a 0x187e1d582270c2b 0x10602080350d1a 0x12a4273872f09d9)))) (q (q (q (w 0x10d425b868d027a 0xd43078041086b 0x19941c180c08083 0xe0c30f87de8707) (w 0x10602080350d1a 0x10d21c1c1f1197d 0x10601a860f0082 0x254c1548d730a15)) (q (w 0x1f1430784fd0d1a 0x10d430f87d0886b 0x1a3402084fd0f9a 0x107a01ac60f006a) (w 0x10e4020c2dd0986 0x107e01a868f0c1e 0x1f02060c2d70181 0x30425789c1106e))) (q (q (w 0x2352060c035083e 0xd41178691056a 0x107c25789c10182 0x297c0344035806a) (w 0xd63da80350f6e 0x3062d18aa301a5 0x6ec315857f0e75 0x8541dc80c10176)) (q (w 0xbc40f480170dfe 0xa74099841918b6 0xc2c2f486ba802f 0x30622a85150a26) (w 0xc2c3ca42d78ada 0x210c2f143b99286 0xa4c16b441f8f82 0x10d63608bf285af))))) (q (q (q (q (w 0x1ee447f88431285 0x1c3c3e044e78c7e 0x142e01a843509db 0x1f0434087331171) (w 0x178e2ca86090cc2 0x142c2f1829d09cd 0x262273c7b3006a 0x16dc1e184e11482)) (q (w 0x20b43c082310b7a 0x1f94188854d11f2 0x30d445c84350922 0x61c3e087e30d02) (w 0xd42af85950c12 0x142c0cd409997ae 0x139c04c87e300d2 0x1f2456d87c68133))) (q (q (w 0x35da04cc4e70132 0x26ec2f085cf0b42 0x66e3a5868d095e 0xd42af809910aa) (w 0x12e425f83648133 0x214a25fc5950d1e 0x191c26986250922 0xec42b687c108c2)) (q (w 0x1ee40c785b71072 0x8bc34785950abe 0x22120c7c099006a 0x2640c784d38d22) (w 0x11544944099806a 0x98a0c7c4f702ce 0x238c01581c3047a 0x13dc2e9816708aa)))) (q (q (q (w 0x8f412f44e18abe 0x63e2ad818e89cf 0x31227fc60909fd 0x31630488e30bc2) (w 0x10845f6833b06c9 0x78c3668581020e 0x584113807302d6 0x3142aa80ad0362)) (q (w 0x26430784390986 0x1f02039c0350c12 0x2b601a80990b0a 0x63c083c9e911a5) (w 0x1cc23080350132 0x12fa039c7b9015a 0x1a3c2ca855f11fa 0x37c02740ad845e))) (q (q (w 0x13e19f818d00c6 0x63e3468a6f06f1 0x27840ad81a709c1 0x4320adc74b0c12) (w 0x183c27e8445025a 0x78414582850d1a 0x16d445685891296 0xf1447e88f10b9e)) (q (w 0x63c0ad8aff06ca 0x157c3a5868d0336 0x26401a86090b2a 0xd403984d300e6) (w 0x22b447540358f6a 0x12dc31189dd09fe 0x1d2c2af85950c12 0x60402b40738d1a)))))))) (q (q (q (q (q (q (q (w 0x2664f88a0c80af 0x43614c862b12e1 0x56e06589c704c9 0x63e22a82c10f49) (w 0x1ee20d3c5530069 0x1f020f0c0350672 0xe462d82930f5a 0x1fd20f1c035030e)) (q (w 0x7840f187e30552 0x289c3e041e1830e 0x7840f1c7b70f66 0x1ee45eb81e1830e) (w 0x7b4372815e850b 0x46c1c681bb1522 0x290c57684fb053e 0x12462d813314d6))) (q (q (w 0xd433084611512 0x154c0f08285080a 0x154c469415f806a 0x1ee40af81e1806a) (w 0x1ecc39981b882bf 0x57c0dcc60b0cc2 0xdc4551415f83c2 0x11844da8c1c83c3)) (q (w 0xa16254836483db 0x182c25786770c6e 0x57c145c79f0d1a 0x57c04f87b70596) (w 0x57c67387b882bf 0x7ea154c5350f66 0x1eda0fdc9e10e7a 0x78a154c0690552)))) (q (q (q (w 0x6e43db41e380d2 0x192c0e986468583 0x57c1eb82ee83a7 0xaa426488690552) (w 0x19dc31b836486e3 0x12bc305868d0f3e 0x9dc43d825e86f3 0x115c2f286390642)) (q (w 0x166c41a867307d6 0xde41f08365077e 0xbbc09682931946 0xd4346860f05e6) (w 0x33bc257860b05ca 0x21a40af82a906e2 0x1eda0afc2a90992 0x97e15480690516))) (q (q (w 0x198450e815f0f65 0x57e01a855304be 0x307212fc1fb0f75 0xa74086886703c2) (w 0x13ec3dc84dd0f82 0xa2e220803483c3 0x57c104820d03c1 0xa8c3e041e1806a)) (q (w 0x7860f084fb0cc2 0x46c26c83b31521 0x1bec3ae81ed05d6 0x46e2308a890d66) (w 0x82410681e10f72 0x6e427d815f006a 0x1ef459e87ba8373 0x8dc18b830883c3))))) (q (q (q (q (w 0x54c685875f0b92 0xe40f0803483db 0x6e403480350f72 0x12603480488373) (w 0xd42a981b911a5 0x6e421a87c08373 0xf1c1f387828547 0x12e41b2857d0b76)) (q (w 0x81c01a868112a6 0xa2a154c59502be 0xaa43fe81ed05d6 0x82415181b90426) (w 0xd401c815f006a 0x1ee40b782a300d2 0x13ec02441b983c6 0xb04104820d0236))) (q (q (w 0x1a401a815f0372 0x12601a85530f72 0x1243058d9f0f81 0x46e024809f0f6e) (w 0xd427d81e10b39 0x19943e040358236 0x234c02480350b2a 0x81c30a4035834e)) (q (w 0x2174024803502be 0xd9201ac7b50092 0x1654346874b0af2 0x46e06f833c8093) (w 0xcac1a5890f0cf9 0x69e02f8d4082bf 0x4240dcc0f7001d 0x122c038806300ca)))) (q (q (q (w 0x69a0f0c23117b2 0x2c1c2d9801511a2 0x2c1411940158766 0x224439d8d4d0a06) (w 0x1ef452f81bb002e 0x23b460281e90832 0x78e33087c10266 0x7b601a8a9f0f72)) (q (w 0xd52104ca9f0069 0x8243e042138646 0x59c2b281ae8413 0x1c140af82de835f) (w 0xf9407780f10b66 0x8ce01a83db0c16 0x3c028808d0ef5 0xc7c4568233160a))) (q (q (w 0xbf418583770702 0x13e43dd84e50bda 0x182c1b282450916 0xe643de843d07b6) (w 0x149a046c0b1006a 0x8cc02f877b0272 0x3c10987bb05fa 0x297c058808d0236)) (q (w 0xd41ed860b0f7a 0x2363dc81ed0266 0x13620f6c44d06a1 0x2343e4410f821e) (w 0x28a403880928427 0x11450380938efa 0x37c1b284290656 0xe641ed860b0236)))))) (q (q (q (q (q (w 0xe241b24245806a 0x14402f84a50126 0x13642d984d708b6 0x24a145c891080a) (w 0xd0c1b28a5300ca 0x212409440938efa 0x1f456e81a314a6 0x1df451482310126)) (q (w 0x242094c3b10776 0x166c03e83af12de 0x1df404982310786 0x4a4145812d0262) (w 0x2343e88399048a 0xf6c30586610c1e 0x14d401a8a9f0426 0x1c2441686fc80fb))) (q (q (w 0x22440f48015094a 0x4cc6028c5b0666 0x198420287b3053a 0x82401a83db0c16) (w 0x188c0e181c5015a 0x1f406285950c16 0x238c48340158f72 0x24e2ca86cd0f26)) (q (w 0x1b342d0807506c9 0x3c428816b0bd2 0x2ec405883990362 0x584067860b07b6) (w 0x157c06286230386 0x182c00a807d0b2a 0x26241204015806a 0x16dc460859b0796)))) (q (q (q (w 0x32dc2bd816302e6 0x1a3c11780350a7e 0x1d63058acd037a 0x2a7c03a81e3175d) (w 0x1d601a8015107a 0x1f600a808d175d 0x9a402082b50b59 0x59c03e868f159a)) (q (w 0x182c01a8075196e 0x27a2020c0150a7e 0x182c31181c307be 0x10400a80c50b2a) (w 0x33449c4015806a 0x6dc4318d4c8083 0x1f608b83a680eb 0xbb403e855f0335))) (q (q (w 0x182c00a868d109a 0x17f428c4015806a 0x1cb41e986de80fb 0xccc05a83b308de) (w 0x1e3c46e815f1122 0xa740998255114a 0xd41ed83e50c16 0x14d43d980150aa6)) (q (w 0x1c9a046c7b90412 0x44bf80c30d92 0x954119809702be 0x1ecc09988a511ba) (w 0xd41ed83e50c16 0x101401c84fb00c2 0x23429a80150aa6 0xec45e5408d8f72))))) (q (q (q (q (w 0x184077809b025a 0x213406a842b002a 0x182c046840b0656 0x16445744015806a) (w 0x562618014811b 0x1b84226808507ed 0x4c24d89350e82 0xd3455c401380aa)) (q (w 0x242042c4d70766 0x23244054091814a 0xe241d983651486 0xfbc2528894815b) (w 0x2b43a989f508b2 0x1e24118813917b2 0x287c05f8015080a 0x15402f805b00a2))) (q (q (w 0x10140098610815b 0x21405f80f1143e 0x3c402d8055015a 0x4e3da80bf143e) (w 0x21609c8bd90121 0x2461188bd90896 0x11b43d181cf1025 0x1582056c9b7149e)) (q (w 0x115c23087c1152a 0x1f0c05680130266 0x4e3da80bf002a 0x2b633485b10cdd) (w 0x58c11588bf0a29 0x238c56540c38af6 0x1b042fb85770b06 0x297c3e0860d09ee)))) (q (q (q (w 0x2b2a062c53f13d2 0x18fc20f40cd8b06 0x4c29f89e9018a 0xa92009c7b5017e) (w 0x543e140c584f6 0x210c4db88d8822f 0x4b43d9873f0f82 0x2fc13a88a50672)) (q (w 0x4a608b80130c1e 0x163419785c10811 0xc6c1c9415f9a46 0x1d8c0a888630e4a) (w 0xa64389873b1a16 0x189c0db82371a9a 0x109a0b5c45b08c6 0x36a0b9c953046a))) (q (q (w 0x4e4048419b93e2 0x3c43bd80510123 0x4cc4648051947a 0x3320e7c0bf0347) (w 0x3362af857709ee 0xd920f1c5e50bad 0x16dc2f0859f01ce 0x27ec56a40e78b7e)) (q (w 0x28cc1b28aaf0676 0x8261b3860d1192 0x1ed2109c6d30f09 0x73c349856911ee) (w 0x15a445541cf8f7e 0x8c646d852a8457 0x186a119c55b0a25 0x14211ac5f10ace))))))) (q (q (q (q (q (q (w 0x2af405981330976 0x11843da42418146 0x1efc22b8241048b 0x58c54d85148483) (w 0x1f020b1c2270af6 0x2af20e7c1cf0482 0x90622b8245009a 0x1efa122c0b510fd)) (q (w 0x1d52120c1cf0482 0x1c41e380b3011e 0x4cc10980f10272 0x1244519827b80c2) (w 0x115c0e78241100e 0xa8e30681de8517 0x84c557827b06c9 0x2b1213dc8c90266))) (q (q (w 0x9ec24a849b0412 0x200414582a31012 0xf9409981cf08ae 0x826120880707b6) (w 0xacc56581771115 0xf1c4b6808f13ae 0x4e41a380710afa 0x124410984c11466)) (q (w 0x201c2fc813308ae 0x77a0bbc1cf0482 0x90440384570c16 0xebc022806683bf) (w 0x1fc1e1859f010a 0x1d5404689390442 0x232c3fd40459192 0x17e455680450616)))) (q (q (q (w 0x4cc22b8213009a 0x9041048177100e 0xdbc55f4045839e 0x1254265849b158a) (w 0x5dc0ef8809008a 0xf9412081cf0a96 0x15dc3ed40458412 0x1f72026c4f70aae)) (q (w 0x1160e780450672 0x2cc29f865317ed 0x19e3498abd11ee 0x178449b802d123d) (w 0x1fe45fb8577165e 0x366c0de80bf11c2 0x17bc34980670bf6 0x9040e784571006))) (q (q (w 0xa2033c0450016 0x5cc3f0402991b6 0x65443940858fbe 0x2163098085011b) (w 0x54c2a581330489 0x21622b82e5010a 0x178449b802d0a21 0x1f644188563165e)) (q (w 0x17bc6cd81bd010a 0x2cc55e87df120a 0x2b4c025402d88ae 0x1a4c32940858fbe) (w 0x1140168457010a 0x19c0e785450482 0x28c4eb804a805b 0x19e22b87df0ffa))))) (q (q (q (q (w 0x654216835b0fb1 0x90402280670ca2 0xb601682e5039e 0xb2022c5631155) (w 0x1fba016c1cf0672 0x2164133406793ae 0x2cc44d840500ce 0xa74051804b157a)) (q (w 0xd941e2899e80cf 0x21645e869f04da 0x5de3eb8173885e 0x2ecc3dc406780ce) (w 0x19c0bb85690be6 0x20bc3f740678f82 0x73e0ca8b5482ef 0x1ee20efc3130afd))) (q (q (w 0x115c042402d805a 0xbb2016c02d085e 0x274c3148699020a 0x4f4254895c810b) (w 0x1efa082c6990962 0x1a34142402d805a 0xd92104c13d106a 0x1a641b0856b11e6)) (q (w 0x17ec6b388308427 0x194460d88610ada 0x158c115863f08ae 0x318c51942219156) (w 0x8ac11083e5034a 0x8864558563005a 0x265a120c131172d 0x15a400587bd1196)))) (q (q (q (w 0xc2c3d986a111ee 0xb43da84570096 0x1f2423087d08097 0x15a41378620848b) (w 0x11840bb426d8d42 0x9144ad826d0ee6 0xb4110804b07ca 0xafc578404b8c0e)) (q (w 0xb410785ef18c6 0x210a0bbc02d0f66 0x12c0bb87b9085a 0x5de13789b08097) (w 0x39e597857701cd 0x104409d82d512c5 0x115c01687b30bde 0xb442187b8805b))) (q (q (w 0xb622b804b0146 0x29a025c2a10c09 0xc12051c32f066a 0x39a053c13b05b2) (w 0x6c18d40e78c66 0x20cc48481248443 0x49609d80dd01ee 0x18345d88169001d)) (q (w 0x18f416a424587b6 0x4ec4b382fb060a 0x1b4032814484db 0x4220a2c13b16d6) (w 0x31c07b88330202 0x18345d840c78276 0xb601687be81ef 0x40618d82210f2d)))))) (q (q (q (q (q (w 0x42625384ad0629 0x11c48480c305a9 0xb40b987be808f 0x31c007402d88ae) (w 0x8e5a180228187 0x218a0b9ca75033d 0xfc432383d1061a 0x1a94228422187da)) (q (w 0x11fc084821284df 0x1a6414441098856 0xc0a109c487010a 0x242c09d822305aa) (w 0x5fc0f3819e8447 0x9ac03e800e82ff 0x18ec007426b975a 0x1f5c29987a284f7))) (q (q (w 0x1f8446f87d2850b 0x202c5eb87e08517 0x1efc0bb87b28547 0xa1614287ee82ef) (w 0xb5406a808916b5 0x1dec51a8ad701da 0x94409681310526 0x2260a98061114a)) (q (w 0x35404586b10ef5 0x230c5cd801d004e 0x224059801f15be 0xf6c21685f30f76) (w 0x1a840bb86070016 0x1ed200ec7bf0ac6 0x2263dd8027905e 0x1efc0bb8563003a)))) (q (q (q (w 0x2b5c1d687c0803b 0x4c43bd83a3125e 0xe743da80bf114a 0x23dc04486a10016) (w 0x5dc303802d003a 0x114200ec7bf0d42 0x1fba045c7b90d42 0x22c04441ff83fe)) (q (w 0x21643dc408b8ac6 0x1a8447b80890553 0x5dc3df801d0116 0x6544ba401d8f66) (w 0x23604681a48117 0x2320d2c5350039 0x7434381a5039e 0x9aa00ec7bf02ee))) (q (q (w 0x13540d484910166 0x10b430387c1053a 0x22843e0408d8266 0x8ac04687f7034b) (w 0x1ed2046c859085a 0x23464182930232 0xa7444f828a8233 0x23417281190f82)) (q (w 0x46646f87c0811b 0x2342b182e50115 0x181c0ca8b5c8117 0x1f7a0e7c08d05ca) (w 0x73c15188a10672 0x320a046c08b011a 0x46442c87d70926 0x22c04687d70a66))))) (q (q (q (q (w 0x6943e1408b90b2 0x1ed2046c42d0456 0x22c04687bb0b5e 0x46627687b4811b) (w 0x1efc21682e50ca1 0xb40d241cf803a 0x2e6a0e7c01d039e 0x2294059801f110e)) (q (w 0x181c1ed842d0be6 0xb43df808d0116 0x22200fc01d0266 0x7c016808d0116) (w 0x1ee200fc7bf003a 0x19a115c19517f6 0x2141f287bf0902 0x7c00e81cf0fee))) (q (q (w 0x22c4a281fe80cf 0x80c0d28693011a 0x234045801f00ce 0x7e00e802d0f7e) (w 0xb94575853110e5 0x132408c40678d0e 0x7c34388248117 0x19c04587bf0bde)) (q (w 0x22e3df801d003e 0x15a41428687050d 0x1872046c2a900ce 0x7fc217825b032a) (w 0x19c04582a9011a 0xb94303800b005a 0x1efc00f8687003a 0x7e09b8114803b)))) (q (q (q (w 0x332a016c40d01d9 0x100a033c4cd14f2 0x17f4119408b8ba2 0x16a444c408d89ee) (w 0x125c665835d089a 0x3a08cc13316de 0x5a413641a580ca 0xd920b4c55f045e)) (q (w 0x262417f407780ee 0x233442541cf8276 0x8945b241ff8d4a 0x348c231835d03b2) (w 0x766099862704a6 0x24208cc8910231 0x16a445242039052 0x135c69983b706ba))) (q (q (w 0x4cc547849910ee 0x12041cc82088467 0x9440e881de8413 0xa74069888f1a4e) (w 0x77e4578afa83a3 0x96e26383a91745 0x28fc2078879043d 0x2bd417c892084d7)) (q (w 0xa1600587bc84db 0x135c5b7811500b1 0xa1e00e87b680b3 0xa2e05f862703a1) (w 0xa8e240859309d1 0x161a154c431027a 0x180c2f78199172a 0x19403181b88333))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c16581c10242 0x3543bd813900f6 0x4cc00e80eb0482 0x1efc00587bd0cc2) (w 0x86c0bb82870f72 0x4862a1899280f7 0x4843dd80e7165d 0x1ec35686e9030a)) (q (w 0x12346cd81e50436 0x2c3de856910ee 0x1efc2f981770266 0x1ee14387b90932) (w 0x1f0403d88e70f85 0x76203dc7bf0f6a 0xa1c073c49907e6 0x1efc099800b0f7a))) (q (q (w 0x36408c412182ee 0x4660998b7901ae 0xd941948581056d 0x278c1fc867710f2) (w 0x21141cc8603029e 0x278c11381190166 0x15a41438491029e 0x4843e1860302ee)) (q (w 0x4cc02841198f7e 0x1442d483dc80a3 0x135443b84630732 0x4843e18b6f0232) (w 0x1ee43da813300f6 0x11f2028c28702ee 0x120409e84ab09de 0x211c03dc5d90bba)))) (q (q (q (w 0x1ed43df84310ad2 0x1c3c0c3405180a2 0x61a08cc28702ee 0x1440bb82870516) (w 0x2fc6b6811c8243 0x61c14e80bf10fa 0x5dc02887c30232 0x1d5a08ec121050e)) (q (w 0xf2423a8afd1946 0x4b4097877b096e 0x4843e18603023a 0x5dc3df85690232) (w 0x2fc0e8405180a2 0x47614287be8233 0x1a7c3e080e70f71 0x1efc14380510d26))) (q (q (w 0x1ee2073c11d02ee 0x1a7c0bb80e70266 0x1a1c3e187bf00a2 0x1ed2028c7bf00a2) (w 0x61c3e087b311ae 0x348c02c40e7850e 0x1440738627023a 0x1dd202cc2870932)) (q (w 0x33c2073c7b311ae 0x93414c82a105a2 0x203420a85cb01c6 0x4741988c410b1e) (w 0x7402c80e70f82 0xa8a02cc2870932 0x1aa43da40e78862 0x18443a80e70243))))) (q (q (q (q (w 0x1efc35080510f72 0x6e609680e682ef 0x356406b8d851019 0xf3c05f89d10ea2) (w 0x1a840bb81b90f6a 0x14408e87b30f72 0x16602c87bf050e 0x1ed20bbc2330f79)) (q (w 0x1ee40c387c106fe 0x10c403d8980830f 0x2c0bb87b90d3e 0x14402c82e5032a) (w 0x18409087bf050e 0x941b2407b80a2 0xc2c22b85db0282 0x6a42f8839d03ee))) (q (q (w 0x2241e480bf0ea2 0x4bc0dc877b0f6a 0x1a7c0c3829d00f6 0x2c0bb811d0f72) (w 0xb940ca82870f7e 0x22a012c05100b2 0x26245c78b030c2e 0x4ec43c826b043e)) (q (w 0x1a8430188a50166 0x14401287c3081e 0x186434540598f7e 0x225a03dc5e109e2) (w 0x26c2090c3650b22 0x152c03d812100b2 0x2874350860313be 0x14401287c3081e)))) (q (q (q (w 0x289202cc7bf050e 0x1dec5458071078e 0x222038c12d0262 0x1c402c84330baa) (w 0x180c20789df06ca 0x1ecc3e18a1d0d42 0x1efc00e84c9023a 0x39a00ec02500a2)) (q (w 0x16635087b910ea 0x262c2d385e1112d 0x2243a8830b143a 0x1ee43e1860300b2) (w 0x1efc00e811d0f66 0x760288025050e 0x6643e086890e05 0x54c45289cb0176))) (q (q (w 0x1f0c3438b550f76 0x943df8133023a 0x741728195050e 0x8ac044405980a2) (w 0x1643e1860316aa 0x1efc00e82e5032a 0xaa200ec02500a2 0x16942db40258d3e)) (q (w 0x6f4116857b00de 0x16624f8d2080a3 0x14aa037cb65118d 0xfc4bf407183e2) (w 0x1ee043871e807f 0x39e19a805506a5 0xab415e82d50451 0xfc0ce411d934e)))))) (q (q (q (q (q (w 0x1be412487250d6a 0x742a989950c96 0x208c2068a06807f 0x75405a8c488283) (w 0x1e3c452889100a6 0xc06d832480a7 0x61e30687bc82ef 0x11bc06a832b16b5)) (q (w 0x2fe4059830b01da 0x1834030842b13a6 0x15402d8766832b 0x5dc0ae419981e2) (w 0x1edc4e987b482ef 0x1bac5a286ae8353 0x2b84008880a8373 0x25f41a841bd880a))) (q (q (w 0x1eea0e0c2570e5a 0x932046c7bd011a 0x39403741d198c2 0x205433a89d880df) (w 0x5f460f40e585a2 0x23940cf8249048e 0x154c1a78a55093e 0x189c05a8061003a)) (q (w 0xdcc233876282fb 0xfc0728d4d0e26 0x189c05a80bb00c2 0x32b4163403f82fa) (w 0x54c1e9839b0e76 0x154c0be8271007e 0x2d405d8061003a 0x35c0dc8760807f)))) (q (q (q (w 0x3b41c383730ae6 0x35641e0857501a6 0x34e030801d0aa6 0x264443281f313b1) (w 0xcdc699808715ee 0x742d183310a8e 0x265461187b081af 0x358c66281c10b96)) (q (w 0x1cb41ae80bb07ea 0xcdc699808701ae 0x7464483310a8e 0x11dc2258c7e82fb) (w 0x4fc56b809d05aa 0x26a204ec69b0bf2 0x4744ea82f70316 0x8bc34d8883013a))) (q (q (w 0x7841b2409d8abe 0x4c3ea411d9192 0x1eca09fc01d0fae 0x9043bd809d0346) (w 0x47204ec01d0026 0x2c143bd8139155e 0x2cc2468aad0616 0x1ef400985f9013a)) (q (w 0x743dc87b70f82 0x121c4648104813b 0x115c360891a820b 0x2143da80bf0ac2) (w 0x1edc3e087bd148a 0x1eda04ec09d0992 0x68e00e811d822e 0x1e0a0dcca7f01dd))))) (q (q (q (q (w 0x10743228267149a 0x238c06641c18d32 0x17e44f484f7091a 0x2743de860d003a) (w 0x70c14883fe819b 0x13dc1ef88e310f2 0x3344f681d58156 0x2743de860d003a)) (q (w 0x17dc02640cd8f6e 0x7663fa87ef009b 0x4c3f5804d0fc9 0x1534066813f03b2) (w 0x13604e87bd003a 0x2ca42df86351159 0x33ac0848b0f17be 0x17e434c8bf908fe))) (q (q (w 0x912066c53f0f6e 0x27b421584b11952 0x33600e80cd0fd6 0x27a434c86c10511) (w 0x13406687c1003a 0x1faa026c09d0f7a 0x1f0204ec80b002a 0x7402680cd864e)) (q (w 0xa60998028809b 0x11bc0bd832b137d 0x2ccc0a5830b033a 0x154c2fb85770f36) (w 0x235c3d9410980c2 0x244c0a983f70052 0x1343dc80890f76 0x1ef400e804d0212)))) (q (q (q (w 0x42404440298f6e 0xa43db801d032a 0x45c3e0804d0f7a 0xb1a014c7b7003a) (w 0x172c453404d864a 0xa4066801c8113 0x336092800e8053 0x1b1a084c60d03a9)) (q (w 0xccc05a81179872 0x168c39d8d4d132a 0x189c3738299046e 0xa842b88d02824b) (w 0x2540a2800e832b 0x13c5578a0d10f2 0x3c4437877b0066 0x1eec4f4824101d6))) (q (q (w 0x1edc00e80130212 0x1dac49a805c8067 0x21e4557877a812b 0xc401e82e9140e) (w 0x25422686af01de 0xcc05980bb016a 0x49407281e51312 0xf9431388910dce)) (q (w 0x27a40e687b30276 0x4c08487bb032a 0x31a019c01d0f6e 0x21e40a2800f01ba) (w 0x4c43bd804f155e 0x4c0e687b30066 0x743de87b70f72 0x3dc06640338052))))))) (q (q (q (q (q (q (w 0x21e402081dd13ae 0x2ac27b85570bfa 0x1cec072403d87b6 0x18413881530342) (w 0x1ed204ac01d0aa6 0x2543dd803d0252 0x1ef43db81cd0f66 0x1ee400e80330052)) (q (w 0x2954623819e8067 0x4340b5403d8c4e 0x9c40e680e5132a 0x742a98061007a) (w 0x15b454c87d6818f 0x1cec6a6865f0296 0x25407287ef0532 0x154c030803d04e2))) (q (q (w 0x25606387f1003a 0x5e2066c26f0f65 0xb540b187bb05a6 0x3940f2884b1312) (w 0x8bc35287bd0abe 0x2fc2d18af70f66 0x27a206ec0290f6a 0x1a9422880dd008e)) (q (w 0x1ef42af801d0f66 0x3546a3877a808f 0x12c469589730792 0x37408c87b481bb) (w 0x61c0148627008e 0x16f454281fe808f 0x11c3db40f78d4a 0xdc1a840478066)))) (q (q (q (w 0x140c226854d13e6 0x94437a8aa30472 0xdcc44e8af7049a 0xa7444f86271642) (w 0x1a944b34037803a 0x1ed46a280e4821b 0x1edc01e8271019a 0x742a980330052)) (q (w 0x9a066c04700c2 0xdcc1668aa301ba 0x28e43db8187113e 0x189c066829d1642) (w 0x18401e82710066 0x7401480470aa6 0x11e40a280c2804f 0x62c0e781ab0122))) (q (q (w 0x35412d8539031a 0x1342c5877b0596 0x4ec3da8b25102a 0x2b6c24c8c41045e) (w 0x1ef43dc87b30abe 0x9c20286610052 0x2bdc2d180e48067 0xefc1e28076808f)) (q (w 0x120407b81690792 0x1a942af863f0166 0xb41a9404d845e 0x1dec1ef89e900be) (w 0x1eac1bd83b10046 0x124424080f71312 0x13402381e5069e 0x157c352822f0286))))) (q (q (q (q (w 0x13243de88690f66 0x101400e80290066 0xfc0234023804e 0x154c030803d00d2) (w 0x8c04a84c9003a 0x1ee2011c0270052 0x331c3d0402d839a 0x96407185cb0912)) (q (w 0xdc2338d510832 0x227c1b98a39059a 0xce3138b21053a 0xb6145802d0992) (w 0x154c06380690065 0x740138023005a 0x9e0d180238052 0xb63f180150fed))) (q (q (w 0x8bc5588b8f14c5 0x10143de855f0f66 0xce01187c3004e 0x2d45b2806713cd) (w 0xd74327872d0176 0x2dbc547889107c6 0xf614e87f10266 0x2d9c0d3840706a1)) (q (w 0x2cc05a87a90d8e 0x1cec6a68995044a 0x15340dd82370b46 0x1064448801703d2) (w 0x301462d8b6f151e 0x1ee400e829d0266 0x183c21b87c3006a 0x10140118029003a)))) (q (q (q (w 0x82200bc033004e 0x20145738033896e 0x8c3e1403f803a 0x8c00b803f00e6) (w 0x259a00bc027080a 0x183c13a87b30d1e 0x5c01187c3003a 0x101401f803c808f)) (q (w 0xfe0998052807b 0x1360a980891a15 0x1a342ca825f1721 0xfc3dc804d0f86) (w 0x34c05d80b5007a 0x154c0308047053a 0xa40118027002e 0x235c3e04017803a))) (q (q (w 0x8c00988d28047 0x1ecc00e80170a8e 0x121c2b040138f72 0x5c2a380850f6a) (w 0x1edc3e089c3003a 0x39c0bb40138026 0x1c7c48683b70ade 0x1b844ec88151612)) (q (w 0x1be437a82d10d6e 0x7457b85a30a8e 0xa4405281268047 0x15ec48681c308ae) (w 0x17f446085130ada 0xb2c24887bb0aca 0x276457d84f109e6 0x8c0f2858f0a2e)))))) (q (q (q (q (q (w 0x1dec31385470296 0x3b2011c01d0482 0x1bd435b844d0336 0x93c2e485170df2) (w 0x9e00e854707ee 0x28a401380230f6d 0x2bdc2d182410c4e 0x882011c013002e)) (q (w 0x8c09f886b08c2 0x5c57b86271a46 0xcd403d40238026 0x1be416886b5102a) (w 0x24b428340278a8e 0x28a014c3b71122 0x276457d81f3092a 0x151c31380290b1e))) (q (q (w 0x45c03a403d803a 0x1cec6a6899508b6 0x95c0f6403f846e 0x308422d80a30e5a) (w 0x2ec05f8d23032a 0x151c3138029016a 0xf401f8027003a 0x2d405d80bf1a46)) (q (w 0x742a386270052 0x5c0098023004f 0x253452d40238f72 0x128421d8d490ada) (w 0x276440a87470b1a 0x132431382d10df2 0x93409d88e88053 0x27641658d550b92)))) (q (q (q (w 0x168c35280290b1e 0x8bc00e854715ee 0x2fc22887b48053 0x8c3db86a50052) (w 0x68c3d98013002e 0x31945008ce68027 0x1bfc595821509e6 0x1bd43788cbf0dc2)) (q (w 0xb3c6734023803a 0x284011402983ce 0x66450682950472 0x15441f80eb147a) (w 0xa409980f100b6 0x27c2011c01d0a8e 0x36c0008c67109e 0x742a3844d01da))) (q (q (w 0x18a420e403d8dc2 0x1dc401fc7c10f72 0x234459582930d86 0xf400180050472) (w 0x1bd435b86e10dd6 0x5c51e85470df2 0xfa001c01d0026 0x18b41498a8d131a)) (q (w 0x19ac17785c10b86 0x163c0f3869d0cde 0x5c0118a3d0a8e 0x8c001801d0026) (w 0x1edc00b80130f5e 0x1604287c08007 0x70201ec41d0f81 0xc2c22b87c10e9e))))) (q (q (q (q (w 0x1401e8d1107da 0x172c0098a3d0f72 0x7400b8547049a 0x8c001829b0f6e) (w 0xc6a001c0170026 0x34fc0dc82010e4a 0x9cc0d382cd1aa2 0x2d405d80bf18b6)) (q (w 0x742a380290266 0xcd417e897e800b 0x1bd439286b5089a 0x1414a8beb0047) (w 0x4cc05a80bb017e 0x1600e85470052 0x305c294834b1411 0x15435686e9030a))) (q (q (w 0x3ba01fc01d0a8e 0x92c2e4803f0132 0xa6c3f38c5b038e 0x4cc05a80bb000a) (w 0x1600e85470052 0x1ad4014c33512fd 0x69c100803f8e4a 0xbd434e82cd1aa2)) (q (w 0x3d2023c54705e2 0x28443178283088e 0x1bfc36a86f1046e 0xef2026c2ef042a) (w 0xd444bf830f1152 0x1ce435a833501ce 0x79c02640538e4a 0x3a40298d5105de)))) (q (q (q (w 0x742a38047025e 0x11e05a80bb017e 0x8e2a380230df1 0x8c0f3869d05e5) (w 0x1282033c01d0a8e 0x354c54681830e9a 0x19bc33585c10c5a 0xb9c0298beb0b1e)) (q (w 0xa54033812f01d2 0x2fc00e8547008e 0x11e00280b50176 0x199c1ba84490145) (w 0x3cc29483490696 0x3bc1a08c93182e 0x28343a486e90dae 0x151c2d486ad0d5e))) (q (q (w 0x2d405d80bf003a 0x19c19a823080cf 0x92c2e285c90b96 0xbd429d81c70396) (w 0x6d40db85470fce 0xf2033c01d0536 0xf63e087b9010a 0x1a6423981e1060d)) (q (w 0x1f8c3c087d50eb6 0x1f04033812d007a 0x74023829b0422 0xc00280bf0166) (w 0xda001c0170026 0x1afc01140058b46 0x14c6a8403786c6 0xdc09780e9009a)))))))) (q (q (q (q (q (q (w 0xa7414583630a8e 0x73400280b50176 0x29241fe4037803a 0x1ed41ed842b07f6) (w 0x2cc17287b90592 0x71420c87b7025a 0xa2c31f81cd006e 0x1414e889f08ae)) (q (w 0x68c00b80130006 0x163cc87f48007 0x4e3da80110f81 0x742a3806901ae) (w 0x206c2c6867e806f 0x151c24c806b1a1e 0xf600e8d331912 0xf40be80130039))) (q (q (w 0x742a38069006e 0xde34287c08027 0x25fa01ec0110839 0x1b8c20d872500aa) (w 0xec1c140478dba 0x172c646852b1366 0x151c0ae824f0b92 0x14aa01dc01d0662)) (q (w 0xa842e48c8d0706 0xd4400d8251049e 0xcc42a3800100b6 0x742000c01d0b46) (w 0x11c01d82a115e6 0xcc42d181590002 0x74644854700d2 0x4c00e8405006e)))) (q (q (q (w 0xe5c03882788003 0x26cc4bb85c707aa 0x322419885471036 0x1ab468f401b803a) (w 0x2ec00d80d900de 0x1a419880130002 0x5c001801d0a8e 0x79c48882a48003)) (q (w 0x190c67f8251046e 0x2294099854702a2 0x147c22f4003803a 0x534009c0c5054a) (w 0x8e41fb80a1049a 0x5fc0768003141a 0x2294099854700c2 0x2762001c335003a))) (q (q (w 0x29d4168819f0a4a 0x5fc00185a30096 0x4cc120854700c2 0x932001c01d114a) (w 0x27c453a85c90e16 0xde00e854700ae 0xdc3b6870b0549 0x5344888cfe806f)) (q (w 0xdc2d18b0a8077 0x4cc001809b099e 0xec07688a50482 0x742a3806102fe) (w 0xde31684a08007 0x8dc32183450025 0xcd43b680ed054a 0x151c030817f0076))))) (q (q (q (q (w 0xdc3354013803a 0x1d1c4998525015a 0x4c5f582e705d6 0x229419a832f0eda) (w 0x151c030817f0076 0x27c2009c003003a 0xde3b6824d0b92 0x148409b8081033d)) (q (w 0x110c39385cd0db6 0x190c300828f11de 0x163411b827f0e16 0xe1c45280c5054a) (w 0xec0bf80370006 0xda42a3806101da 0x74009846f0136 0xef41ab80b8808f))) (q (q (w 0x15c25186af12fe 0x1bd439287390e86 0x28f43d78beb05d6 0x26c2378369008e) (w 0xc1c388a50026 0x3b401d817f006e 0x4e00e854700c2 0x12841ac8aa31a91)) (q (w 0x19b433587470b1a 0xa6431386f905a2 0xc01b8013053a 0x184076817f070e) (w 0x47400e85470076 0xe0008017003a 0xbf408086cb042d 0x28340dc83bb00ae)))) (q (q (q (w 0x8c69f8237021e 0x151c030817f04aa 0x5ca009c01d02be 0x1cac2e6402393f2) (w 0x67c29285230cd2 0x1ab400386ff042e 0x18bc11b80bf066a 0x2ec05a817f0046)) (q (w 0x1e00e854700c2 0x106c383821700ad 0x342c4bf87210e4e 0x1c04d84cf0e16) (w 0x4c0988023046e 0x2d405d80bf004e 0x742a3806102fe 0x1be4489803e800f))) (q (q (w 0x18400e854713f2 0x4e05a80bb017e 0x2cc3e081a90d55 0xa2003c007017e) (w 0x1d743b1841b0e4a 0xa644ca8d0b0e26 0x2fc0098237000e 0x1840bf80b50176)) (q (w 0x2a72003c01d0a8e 0x1c642e2897f0a4a 0x16a4356824b0e4e 0x31ec0ce8a7d0392) (w 0x6dc0a6864d19fe 0x5fc05d80bf000e 0x1e00e854700c2 0x111c250885701e9)))))) (q (q (q (q (q (w 0x350c13982830b1a 0x8dc50882cd0c5e 0x83467f4023852a 0x1c0118013029a) (w 0x18400e854702fe 0xc00e811d016a 0x1ed2001c001002e 0x4b409789c319ca)) (q (w 0x5f439a8115000a 0x1a4699849906ba 0xda423884910762 0x151c04d838b0ea2) (w 0x7a002c01d0662 0x168c55186db0416 0x2584284876519fe 0x74034869710da))) (q (q (w 0x1f7a003c03b06d2 0xf40de868d19ca 0x1c51e83c10f72 0x133c1c38c990f3a) (w 0x1a4452803b025a 0xda423884910762 0x151c04d838b0ea2 0x1e00e80050662)) (q (w 0x1c05d81eb00dd 0xe2c1b480050036 0xcc43a880690136 0x5c2a380010006) (w 0x15340064001803a 0xdcc3138aa3195a 0x340c44f889d059a 0xd43f040038e2e)))) (q (q (q (w 0x1e2318744800b 0x32ba006c5cf1375 0x32009c391071e 0x1a3402483bf0966) (w 0xe944248092801b 0x1824388844f07be 0x286c6998990802f 0x4162880e8037)) (q (w 0x3bc00c806e803b 0x1843a888a50662 0xaac10f83048033 0x7200fc0010902) (w 0x15dc2b289370bc2 0x8e00087c102ce 0x86c0c48063035d 0x9dc28740278002))) (q (q (w 0xde000860f0053 0x401b869b0a19 0x7201bc7c10046 0x1cda00ec48d0116) (w 0x1f201dc0010eb2 0xa43e0403d81a2 0x112011c0010046 0x8e3e08023085a)) (q (w 0x167c2dd83a10969 0x6fc10e816d0386 0x2bbc2ec85e10c82 0x22cc57186570d9e) (w 0xf6c2bb820f09ea 0xdc00082b905ca 0x72011c0230f82 0x10dc2bb8001019e))))) (q (q (q (q (w 0xdc40380230992 0x7411d87f2803b 0x760008037100e 0x8e00082b115c5) (w 0x74014c0011101 0x1d6411a401d8f82 0x19c40e140378002 0x1a94067801e807f)) (q (w 0x65c003401f8002 0x16e42b686490c8e 0x64431281f503ca 0x16541c4839f03fa) (w 0x278439e81fb0c12 0x155c2e9844f0e22 0x9a415d40458002 0xc8c032802e808f))) (q (q (w 0x1440e18027001e 0x33c05886710272 0x42b2816708aa 0x8fc0648262805f) (w 0x208c69282408093 0x11a025c001160a 0x17a423440478002 0xf6000803c809b)) (q (w 0x1402024c0010091 0x2afa028ccc5125a 0x74c431836d125a 0x14e2a98627121a) (w 0xc6202ac2cb003d 0x116c37788af0a8e 0x13545478a71000e 0x189c24c8c41154e)))) (q (q (w 0x21c35f886480af 0xcc455283371a66 0x1dec084802e80b7 0x1a9c09986e7026a) (w 0x1ee431f80470f66 0x1edc313866102ce 0xbe000801d023a 0x1bb429682810309)) (q (w 0x2a945b7872904f2 0x5c3de83311912 0x15c3e18891080a 0x743dc87b30266) (w 0x115407e83650712 0x59c02380cf063a 0x678002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,314474553374921027818908778540),(2,116556689252436),(3,1837537373954220110),(5,2040039),(6,1148545463832322273),(8,139102516093015),(9,4686036011202879545412),(10,17114521721),(11,9408879935014238330920),(12,31435871789667339840331808),(13,38387195256955056685531180),(14,15369674876),(15,1013427027100287136),(17,140754468774075),(18,16711950549),(19,1031420531667165224),(20,16980582613),(21,73753035317191154599231637),(22,1008875593884500054),(23,74961850433816190446649384),(25,17114603733),(26,17114497145),(27,1153058410315161640),(28,1026874047126208553),(29,1121531562515169320),(30,1031443076353794181),(31,9002794828874430709812),(32,1031445275377049733),(34,631419243951199309838611390505),(35,117110941712424),(36,1098995419416133779),(37,468427693197762566),(38,1044961019645239348),(39,1040449721154461736),(40,2535603289261657939507241579823112),(41,314474553374912023370110976041),(42,1013427027100041279),(43,38388007003771790749401120),(44,572024229798273103),(45,314474552747736232912411263008),(46,13503588686185123004494),(49,79723788034088),(50,79723788017704),(51,567044245808555358228172169256),(52,66527433515093),(65,722988418703555085364703068164),(67,572025879132741702),(70,8707822559678337679400),(71,936844940499099788),(72,119856499327016),(77,66525822763049),(78,1134976383652405334),(79,123703179010133),(83,1153027620096835759),(84,981903480318443653),(85,127008962699471),(88,14429610036),(96,584377824689692690899568074804),(101,10000310324),(103,14295408692),(126,1098998720098902164),(127,1121531562716307508),(130,16980386007),(131,125358688600185),(134,15101075640),(137,8117540287062052216884),(141,9076798001593970188423),(142,8456708182),(143,38388006891177951707627582),(144,9187509997281469964494),(154,4686035998007196393489),(160,468427693936533521),(163,1013389639879270440),(167,140754602934447),(171,6308945939),(172,4649142523055594840151),(173,73752592410659409078820916),(176,95118829191208),(178,90718635196456),(179,125905154768936),(182,125905692565556),(183,14362312789),(184,125905155432500),(186,1026915284114505769),(195,16577650790),(197,127005338427432),(199,1031422182813761588),(200,95668719894569),(201,302088200883787143912926838834),(203,1842040971433844782),(210,657605269384118312),(214,8560118009300832780328),(216,12685000756),(217,8560118009300698333224),(233,68727664771117),(235,1139544861244399800),(239,314474552673908725871066841134),(241,1139540462862303411),(247,114905944981512),(252,1148557008100360244),(257,119856566509608),(258,1139528917520515124),(265,1139536614907371560),(268,106114751782952),(269,11879702568),(273,1153027620096901160),(279,12953460776),(285,139103590686772),(286,12550823988),(288,6509723665),(289,455599717226260582550557196340),(297,572010485164728352),(298,2751725590),(302,846777896022474804),(304,9002857885867223187508),(305,9002839868169239298100),(306,9002857882567748780084),(308,106115287646248),(309,9408798850427991097492),(310,8191223665171828572310),(315,136352328261673),(317,972895730904744068),(318,40878588658345834001383438801733976212),(326,628949711360505988119847649435),(327,3542202753600629358668),(339,68725584339004),(341,12953559092),(343,12685107252),(348,139101174472756),(351,1153060609204117697),(353,1112492474402766900),(354,16980090932),(362,12953575596),(363,574473395282612384192801513524),(365,69825297276990),(368,67076048461901),(369,76774980764684476340158606),(374,1153045214095122592),(382,544992186538917895),(384,77378373754336014173110312),(396,10847153946333620658216),(398,1031443076219510932),(406,4949452701289053853514785641652303),(411,572025879065714767),(430,224306412503116),(431,123709488275508),(433,572025879065534511),(437,38388006873149258003284014),(446,9335083942172886859828),(450,4686036001857030864941),(458,563017030409134125),(460,17114554581),(469,140754602877100),(474,38387896039554180803002384),(476,70126146885093315647807548),(492,136902151184436),(495,1040457422299570216),(500,4686035998008270356532),(512,38084963802053049397657676),(519,17114456257),(521,9298185902040080334868),(523,1139547610292060212),(529,101166680678452),(530,16980549684),(542,16443416628),(543,53882311630898),(553,2109618215805171263175116624281616),(554,16443547700),(564,1044961022799355956),(565,572010484829167648),(573,17114833111),(577,139103322087612),(578,846777894210412596),(583,9002839868169843277876),(596,140752589668557),(597,137454054760658),(623,70126147029240944149037108),(625,140204712501300),(627,9002857887516893413428),(634,139103590424753),(642,68916889244808477129572404),(647,139102516609076),(653,1071984270166614182),(654,1026939476591665204),(663,1112492474402897972),(670,9408839381174766108724),(682,140199410892852),(684,74659729681894428019818548),(686,1098981675520647220),(687,15638257704),(690,15638241320),(691,136904835899432),(692,16712015912),(715,8560320691626237272116),(725,9482766002593492795444),(726,574473397238435683150463270964),(745,127008962355252),(746,140204444524760),(762,990910679573217332),(765,116556286443604),(767,572025879132758024),(768,29017724939481407440912404),(784,1153058409375531192),(792,307040565614568480763785347140),(810,574460400068223070638363279400),(824,1098981124422664244),(826,4095636603756207259692),(836,563003284097703977),(842,172884213530617436511974058655058735145006),(843,8322490455),(858,222652312633348),(860,224851335888900),(862,9076843046387410395302),(863,572025876515348512),(866,1112490274037334068),(872,3350807),(876,4612235524109293625421),(882,3350821),(883,572024229395554336),(887,3350823),(889,1787960941393371154),(890,217707194990636),(891,1769946542883889170),(892,222105241501740),(896,468427692124020744),(902,216060075294796),(907,4686036000755103023164),(909,8214690364031415881901383115702304),(910,130304812490874),(913,1139547611432681512),(916,222657145061452),(920,216060880781411),(933,140203236532443),(936,56630687858729),(940,136901613223976),(951,1044961020786090036),(954,16980295892),(955,2109620692289712716710386317246500),(968,869298094524989612),(976,38388006891177951573426236),(979,140754602811564),(1030,56631157776466),(1032,2576135920818977133846715372519468),(1034,69827377741886),(1035,53332488495121),(1036,68726255427661),(1038,563003286044123168),(1039,3394583760066339667988),(1057,138552692973661),(1060,17114325164),(1064,7859159749997756579892),(1068,136904567431383),(1069,4612104899927413997584),(1071,1153060608197492924),(1074,3320765255823988736044),(1076,117661972242528),(1084,14832804046),(1094,16980353230),(1096,68725986926624),(1097,77380550686333686760734917),(1105,1148554810553204776),(1106,2751725588),(1110,12483698728),(1111,4095636601008770613294),(1112,9076770979996205498463),(1114,1121520017173307552),(1115,139648782286864),(1117,16712114228),(1122,468429889805295621),(1124,16980336855),(1127,130300517498972),(1129,117661972242536),(1137,1108012517094187048),(1146,9002984003701568995476),(1149,4685909891720541642772),(1151,15301517381),(1158,69827377856604),(1171,55530035380265),(1173,55531042029609),(1177,57177826205734),(1179,1139538264443338916),(1190,15101280465),(1202,38387896237737305700835372),(1210,1121523864994226360),(1217,77380439978843247753199800),(1237,314473645979557527896218501152),(1240,16711688376),(1247,1040457422433992870),(1249,141302344679488),(1257,1139534415213011092),(1260,69827377872958),(1268,15301812329),(1279,7121289990348714803263),(1282,468427693399597064),(1286,387322213545590788),(1288,69825297129531),(1290,572010485097603104),(1295,53332018831392),(1301,140204712829133),(1303,1139547059529613432),(1307,55531042111529),(1310,4362240017),(1315,563017027993190445),(1323,1819488887564034066),(1327,15436030057),(1330,68723839180817),(1336,572025878663061551),(1347,563007134804648013),(1348,68725651284027),(1351,53332153065504),(1352,123315045737117300424278060),(1361,4021840609816753848364),(1363,563017030140936269),(1375,57179973910569),(1388,999917878961684551),(1391,73752887684684622807072900),(1396,8449599695888791928980),(1399,139103053717710),(1405,69827377872990),(1407,9408974512256620175567),(1409,1153061709118619823),(1410,57181114761233),(1414,563007134804754509),(1426,6510329873),(1446,9445854496202495033446),(1451,56631157776469),(1463,563003285842878496),(1519,125358352932996),(1532,1139534415213011140),(1535,9335178535360133562461),(1555,9999556640),(1568,572025879535558743),(1570,1639370194458083389),(1573,563003285440184340),(1604,6912925715),(1619,563017029805154349),(1622,38386900045993434027507756),(1634,3542193746401240399948),(1639,15101305038),(1640,572025878663061566),(1642,9335065933273747816608),(1643,9076870068535266394247),(1646,116561924366485),(1653,1139534415213011077),(1657,121502813560914),(1665,69827377856572),(1681,572024229798355023),(1684,8302025743299115614368),(1688,68726255476821),(1689,69825901322327),(1694,4464575992130506661895),(1704,1819524072808636460),(1708,47831507435527),(1710,572010484829167637),(1714,1144038011215790096),(1724,37782363340203724858834988),(1735,314473646016437503046470606892),(1738,38386715538020300755558444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f0c033801714bd 0x11c3d9813300ae 0x1ee400e840502ce 0xbc20284370002) (w 0x3c01880da802f 0x115c00380410da2 0x43db80b1003a 0xfa424a8052805f)) (q (w 0x42a980610bfe 0x95404b802e8083 0x154c03085ff114a 0x7427d811d0082) (w 0xbc2688abe805f 0x10422b8ae90616 0x7408e87b709f6 0x5c00080cf0aa6))) (q (q (w 0x20340c9402f8f72 0xff439483cd14ae 0x2a9c22b845b019e 0x126466883e902ae) (w 0x7422a84fb0c4e 0x643de40578002 0x103c3d98133008a 0x7420283e509f6)) (q (w 0xe6418e83650aa6 0x281402b87c3019e 0x154c202843700c2 0x43dc802f002e) (w 0x41af87b6802f 0xa7c3d04019802e 0x2142017cd3300b6 0x62c2cc82930a36)))) (q (q (q (w 0xf7c2b681c31a06 0x7427d87bd011a 0x59c06784550ce2 0x114a022c0010aca) (w 0xcc40178087025e 0xf9427d80451a66 0x59c02387b3003a 0x132422a832d0002)) (q (w 0x424080cf003a 0x15e01987c2805f 0x1143e1402f805e 0x14fc2a38a5f001a) (w 0x3600b8019005e 0x189c030805100a5 0x1cc437b843e805f 0x1744b2876903a6))) (q (q (w 0x34cc24e81571422 0x1f0c313832d005e 0xf9422a84fb0066 0x1204067801d0992) (w 0x15440a40458002 0x13ec196802f093a 0x7426483e508aa 0x1ecc0a48481019e)) (q (w 0x5c02b8001008a 0x342a98019001a 0x4067818e801b 0x3600687be802f) (w 0x17d4058827b10f1 0x10b401e800107b6 0x33c3624019801a 0x340b387590076))))) (q (q (q (q (w 0x13400b402f8002 0x5e000800d0ac6 0x1e9c58185e10241 0x1a1c1cc80170aaa) (w 0x16fa00bc001001a 0x1dbc116830b03de 0x1eda01ec0010af6 0xf644d840198032)) (q (w 0xabc10d8654808b 0xbc2d680010362 0x11540b38049001e 0x343ac85670b2e) (w 0x180c00b402f8002 0xbc43448d50802f 0x163c394835d032e 0x31046918b6f1122))) (q (q (w 0x1ee2024c6270266 0x2c3de8049004a 0x13400b87c2809b 0x340178019003a) (w 0x3402287b2802f 0x302006c001002e 0x5e000845517fe 0x41dc82d71219)) (q (w 0x11a42f4818e8033 0x178400b401d8002 0x59c2bb8937058a 0x210c00bc0010aca) (w 0x1f02017c00d0f6a 0x4740178019002e 0x15940b3800d0f6a 0x357447d40178002)))) (q (q (q (w 0xd43da87c3005f 0x197461385aa808b 0x210c162857710be 0x4006845508ae) (w 0x285402987c0809b 0x14609984d50936 0x78c007811b1119 0xb0c13081710bd6)) (q (w 0x1442bb82c504ba 0x126c40f80b30162 0x13426a84d90922 0x9dc3da811d0f6e) (w 0xb9422a84fb002e 0x400680450266 0x5b405381c2802f 0xdf427a869b0046))) (q (q (w 0x121400740238572 0x10c00082ab0aba 0x9a411781ad0366 0x422a81670aca) (w 0x1f0442180410087 0x1ecc01a87c309f6 0x1ecc011800d002e 0x5e0008017001a)) (q (w 0xa4c00088cf0181 0x5e00b87be8047 0x1063238c450c95 0x11600082af09cd) (w 0x3c065802109bd 0x11445686550366 0x40b384550162 0x3420b87c08043)))))) (q (q (q (q (q (w 0x10ca022c001002e 0x1d642ac803b0042 0x181c4c1402182ce 0x41ec80ff0d42) (w 0x5c2b180208077 0x86000800d0992 0x2f40248a0d04a9 0x13609988a5016e)) (q (w 0x1b40478171007d 0x205c1d8877b0272 0x134018800f09b2 0x1edc05980b1003a) (w 0x158c22a8049114a 0x1ef4099863f1086 0x343da80170016 0x1c043bd40318002))) (q (q (w 0xeac3b7803d0616 0x1f0c2ea86870866 0x84030854b0062 0x11401d87bd0f66) (w 0x2c264800d0ac6 0x98a00bc001002e 0x421140218002 0xee00082608063)) (q (w 0x99201ec00107b1 0x412e403f8002 0x13600080ce808b 0x1092028c0011175) (w 0x421e40558002 0x16e000845480af 0xae2033c0010479 0x4162406b8002)))) (q (q (q (w 0x1be00081b080db 0x2c2038c001091d 0x437940738002 0x1de00084e280eb) (w 0x147203dc0010a09 0x4155407d8002 0xe600080388103 0x14ba042c0010475)) (q (w 0x404140878002 0x226000853c8107 0x1552045c00103f1 0x42ac408d8002) (w 0x24e000835e811f 0x81204ac00106d5 0x42e940978002 0x28600085f48133))) (q (q (w 0x90a051c0010a1d 0x408940a58002 0x2b60008670814f 0x1d62058c0010edd) (w 0x40b340b58002 0x2ee00082688173 0x58205fc00102c9 0x418040c18002)) (q (w 0x31600088508187 0x67a000c00102b5 0x2041828061040e 0x2042063c6a50292) (w 0x2a440cb8d03054e 0xa5c14f86748193 0x32e38b881513b2 0x335c06581e50321))))) (q (q (q (q (w 0x32e4ec858b0a6e 0x42c00780af0519 0x70c03780670002 0x16c4df86bd067e) (w 0x18342ab809909ee 0xac38e803e8003 0x16c2ed85df0a26 0x2b40e1403f801a)) (q (w 0xda015c8e30056 0x3434f80b5011e 0x23201bc5650172 0x337400e406f829e) (w 0x34254806f0162 0x2ec086401d896e 0x117401182a680df 0x117414781de8047))) (q (q (w 0x17fc432408f88ca 0xb8a02fc05f14ca 0x9e01380df00f2 0x9c0078065028d) (w 0x1cc166805f0ef6 0xd8c08f84b1027a 0x8c33084050a8e 0xb9400c84650c4e)) (q (w 0x159405c88590f7e 0x5c3dc82130f82 0xaa00cc00d0f6a 0x643de84f70132) (w 0x84c3e08627007e 0x3402d80b90aca 0x1ee200cc0170f72 0x14a011c017010a)))) (q (q (q (w 0x2052013c35908ca 0xae3138a470192 0x216c49985250135 0xa3c02f820d15f6) (w 0x1842ff845d1af2 0x329c551403f8a92 0xb3401f80538c8e 0x1842ff80270056)) (q (w 0x101427d854906c6 0x6401187c10c4e 0x5c3dc88590f7e 0x14a015c00d0f6a) (w 0x9c16682cf011e 0x1842a985ff0196 0x1ef40c384f70aae 0x8c3e086270056))) (q (q (w 0x1efc20284fb0032 0x1ed400b87b910b2 0x10c3d94019801a 0x2143e040238032) (w 0x20a015c0170f72 0xfe37286b90302 0x1d941ae845d0081 0x2f405b803e8083)) (q (w 0xb2c1368304807f 0x35440a84b1021a 0x1a9420280ed0c02 0x10e3dc81490102) (w 0x5ec0558ccf0001 0x2f401f80830f7a 0x1ecc0a480430166 0x9c02086e50c7e))))))) (q (q (q (q (q (q (w 0x189c2a980610bfe 0x6401186610056 0x5c3dc88590f7e 0x627d800d0f6a) (w 0xc340208c890d71 0x1646ac87510626 0xb8402040198c4e 0x1842a58019007e)) (q (w 0x2c3de862700b2 0x8e040803a8033 0x1f043df8019006d 0x43ba87b710d2) (w 0x1ee400687b509f6 0x158c00e4001802e 0x1f0c01a868d0f7e 0x5c00687b90002))) (q (q (w 0xf3445882da8003 0x1600287dc801b 0x18c09180fb0121 0x5e09c80df00f2) (w 0xbcc167871b1aa1 0xe543738135076a 0x6631388910d7e 0xc2c09c8b050ef5)) (q (w 0x1234036809700f6 0x643e0800107b6 0x4cc01c87bb13d2 0x1edc3da87bf0002) (w 0x9e246807a803b 0x9a00ec01d0f65 0x1ee2013c00100da 0x206408f401d803a)))) (q (q (q (w 0x694048402b9a62 0x1f043de88c9009e 0x287c00c877b0c62 0x1cc47f89e9160a) (w 0xe40998a150f76 0x1efc00e87b90002 0x3040e140198f66 0x6600c87b6803b)) (q (w 0x86401bc0810f21 0x30401d80670386 0x2ec02680470102 0x10600c803f80ae) (w 0x1ac05d869b0445 0x6402087df0087 0x5c120877e8083 0x3c33680b30922))) (q (q (w 0x30401882cb008a 0x4ec039803705fe 0xfc11780bb0102 0x5e00c80410c4e) (w 0x8e02b804d0045 0x6400b803f0fad 0x5e3dc80010072 0x37c0068c4b0825)) (q (w 0x114043800f0166 0xbfc06080310596 0x4ec039822f006e 0xf9421c80bb0102) (w 0x6400b80430002 0x8bc4ff802a801b 0x2ec3f780810276 0x343fa8019002e))))) (q (q (q (q (w 0x3600c80430002 0x343dc80010071 0x150c052400d8f6e 0x5e00087ba801f) (w 0x1ed43de88ff001d 0x2c4ba80170f82 0x40068569016a 0x1c8a007c7b90f6e)) (q (w 0x2d400787b70c0e 0x1ee40008039001a 0x3e01e89b0801b 0xb341c28aa70035) (w 0x12642a084f3102a 0x1a5c3df40198c4e 0x26aa01bc00d0037 0x1eec0998019072a))) (q (q (w 0x431384990f66 0x663df8037001a 0x6405a80a30f81 0x34202816f0f6a) (w 0x1c3778318807b 0x12643de85431a46 0x2c00b82530c4e 0x6400687b30266)) (q (w 0xbc3ec4007807a 0x1c40ba402f8002 0x6401487c0807b 0x3402487bc8053) (w 0xa400c800b000e 0x5bc3da40078f66 0x116c6c74029880a 0xe5423585fb09aa)))) (q (q (q (w 0x1264099802f103a 0xa4313860f001a 0xa60038019001a 0xa43e28b570f99) (w 0x126400c800b000e 0x17ac56f4007801a 0x13401180bf0033 0x405d8057008e)) (q (w 0x1c2028023886e 0x76c0624029801a 0xcb440688ae805f 0x15c02680a1079a) (w 0x115c22d84370aa6 0x29c440a8aa7012a 0xb9424c84051882 0x1c01b80290c4e))) (q (q (w 0x41a014c7bf001a 0xa43df8001080a 0x1e003800f001a 0x23142e683d50eed) (w 0x3635a807502aa 0x1882003c0070f71 0x1a007c0b50ad2 0x4143e0402980de)) (q (w 0x24c3da4037800e 0x4c6ca403f800e 0x132447f802b1a62 0x20643138395000e) (w 0xdc00b803f0002 0x1c03787b2806f 0x136c56c8926807f 0x35447a83fd0616)))))) (q (q (q (q (q (w 0x4b445280ef0166 0x15c1ed842b05da 0x1ecc35287b500c2 0x5c01b8007007e) (w 0x1f0402a81d6807f 0xd92020c7b30176 0x121c15f8cd5095a 0x1ac24180550292)) (q (w 0x1ecc51b83b10f82 0xdc00389c30082 0x1eca020c03f002e 0xa60148037806e) (w 0x2bec02e8525018d 0x1da4015828f0596 0x34c400989270e1a 0x2a1c01b80290622))) (q (q (w 0x132401f80410c4e 0x5c2a68017000e 0xb542f5802e8027 0x20400f811100f6) (w 0x40a18481009a 0x4e00987b6803f 0x1efc014c13d1169 0x1edc00980070962)) (q (w 0x34cc34a8d8e8027 0x27c26486d906c6 0x189c1ca8013000e 0x238c00e402b802e) (w 0x17ac2f380f9018a 0xa4c03d810b0bba 0xcb401580030f7a 0x1c026813d0902)))) (q (q (q (w 0x5c31383950026 0x234c00ec00100ae 0x1ecc00984050d2e 0x44f4402b8176) (w 0x4a015c02b005f 0xbc00e80378d2e 0x1c20284c910d2 0x1c08687b30026)) (q (w 0x3200ec7bf0056 0x1b6419b8cad02ae 0x189c00b854f09e6 0x3637c86f50026) (w 0x2844544849d1989 0xd8c36c8337001a 0x1c04f84c91a7a 0x4c00b8627072a))) (q (q (w 0xec2f5807a801b 0x120402680030526 0x189c1ca8007027a 0x402b80170026) (w 0x21a41728277001a 0x1c20284c9006e 0x1eca001c013003a 0xc4348007003e)) (q (w 0x4c20280070992 0xf401040038f7e 0x2d5c3da400d8002 0x760288013169a) (w 0x12ac4a68cf309d5 0x1c34f8017027a 0x12443da8013079e 0x17640078431003a))))) (q (q (q (q (w 0x14405a861b0bba 0x1c001869f0ad2 0x1c0128002801f 0x1ef447f8750800f) (w 0x2c00980070f6a 0xe000800f0006 0x22da003c47b1011 0xc1f280270096)) (q (w 0xf6c2a0813305fa 0x3594694400f802a 0x2fe40598bdf147a 0xb423f89d319d6) (w 0x40018015001e 0xd9425e808a801f 0x1a0403b87a715de 0x3c3f680139456))) (q (q (w 0x6c001809d0006 0xd43e1400f802e 0x201a007c003001e 0xc00787e9000e) (w 0x28bc0098808800f 0x201c0038003080a 0xc08e4007801e 0x1a00dc7bf001f)) (q (w 0xc00d801702b2 0xc3e140078f7e 0x1dec0a08b248037 0x10dc03e80fd0406) (w 0x1344f480570992 0x224c13e401d8002 0x1d2c4a68aff0902 0x165400e87b90d1a)))) (q (q (q (w 0x182400880150abe 0x3c0008035009a 0x1efc00d80070f7a 0x144451801a800f) (w 0x1e003800f816a 0x1a3c04082dd0185 0x1eca008c7cf045e 0x54011801d800e)) (q (w 0x1c00884c90036 0x1600180050036 0x1400e806f0f71 0xf9401a8010800b) (w 0x3c00d8007000a 0x13409d826a800b 0x6400640078102 0x36002800100ae))) (q (q (w 0xec03f81030255 0x13144248089011a 0x29c054803101c2 0x13407e800d0012) (w 0x9dc000807d00ae 0x1002004c005086e 0x13cc5478b0d16de 0x1f043dd87bd0aa2)) (q (w 0x4cc20280090016 0x1400982e50072 0x6c3dc80010006 0x6c00387b28013) (w 0x1ed2003c7b50012 0x1e003801b0066 0x1a408e400987ca 0xc40487ff0a9e)))))))) (q (w 0xe0008005000e 0x2400180350f7d 0x101401c87b88007 0xa2000c001000a) (w 0xc00d8001095e 0xcc449540018f6e 0x1c0028001002e 0x1800b0f7a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4151,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),Z2168,(R u121 Z2982 121)⟩,⟨Z373,(R u21 Z1458 21),(R u78 Z2368 78),(R u120 Z3292 120)⟩,⟨(R u78 Z705 78),Z1654,Z2551,Z3547⟩,⟨Z946,(R u101 Z1938 101),(R u120 Z2795 120),Z3908⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1218 120),Z2218,Z3103⟩,⟨(R u1 Z421 1),Z1518,(R Z2404 u15 15),(R u120 Z3308 120)⟩,⟨(R u79 Z771 79),Z1757,Z2607,Z3632⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),Z2849,Z4035⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1282 u81 81) u91 91),(R u37 Z2284 37),Z3166⟩,⟨Z479,(R u78 Z1543 78),(R u79 Z2426 79),Z3412⟩,⟨(R u79 Z812 79),(R (R Z1813 u97 97) u100 100),Z2649,Z3742⟩,⟨(R u85 Z1066 85),Z2046,(R u57 Z2923 57),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1337,Z2341,Z3211⟩,⟨(R (R Z562 u76 76) u91 91),(R u79 Z1599 79),Z2474,Z3491⟩,⟨Z920,(R u101 Z1891 101),Z2682,Z3813⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u121 Z2939 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4166,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,Z2183,(R u121 Z3036 121)⟩,⟨Z400,(R u85 Z1482 85),Z2372,Z3296⟩,⟨(R u78 Z719 78),Z1658,(R (R Z2565 u58 58) u178 178),Z3553⟩,⟨Z968,Z1958,(R Z2804 u117 117),Z3917⟩⟩,⟨⟨(R u65 Z69 65),Z1222,Z2222,(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),Z1527,Z2411,Z3317⟩,⟨(R u79 Z775 79),(R (R Z1762 u97 97) u100 100),(R (R Z2616 u59 59) u179 179),Z3661⟩,⟨Z1021,(R u101 Z1997 101),(R u120 Z2888 120),Z4042⟩⟩,⟨⟨(R u65 Z128 65),Z1305,(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,Z1548,Z2435,Z3420⟩,⟨(R u78 Z819 78),(R u36 Z1822 36),Z2656,Z3749⟩,⟨(R u21 Z1078 21),(R u120 Z2057 120),(R u57 Z2927 57),Z4070⟩⟩,⟨⟨Z247,Z1431,(R Z2352 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z576 12),Z1614,Z2484,Z3500⟩,⟨Z925,(R u37 Z1906 37),(R u120 Z2691 120),Z3820⟩,⟨(R u21 Z1131 21),Z2135,(R u121 Z2943 121),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1196,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3088⟩,⟨Z404,Z1496,Z2382,Z3300⟩,⟨(R u78 Z723 78),(R u36 Z1726 36),Z2588,Z3598⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1969 37),(R (R Z2829 u53 53) u56 56),Z4023⟩⟩,⟨⟨Z88,(R u120 Z1227 120),Z2261,(R u121 Z3132 121)⟩,⟨Z455,Z1533,(R u79 Z2415 79),Z3322⟩,⟨(R u12 Z795 12),(R u36 Z1773 36),Z2636,Z3668⟩,⟨Z1040,Z2011,(R u120 Z2900 120),Z4049⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3188⟩,⟨Z505,(R (R Z1574 u15 15) u27 27),Z2450,Z3430⟩,⟨Z897,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u36 Z2663 36),Z3755⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u121 Z2931 121),Z4077⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1441 u76 76) u91 91),Z2356,Z3253⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3517⟩,⟨Z929,(R u37 Z1911 37),Z2771,Z3825⟩,⟨(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2974 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1213,Z2201,Z3099⟩,⟨(R u1 Z414 1),Z1507,Z2388,(R u120 Z3304 120)⟩,⟨(R u79 Z762 79),Z1732,Z2592,Z3608⟩,⟨Z1001,(R u37 Z1973 37),(R u120 Z2839 120),Z4027⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1245 57),(R (R Z2275 u76 76) u100 100),(R u121 Z3144 121)⟩,⟨Z469,Z1539,Z2420,Z3327⟩,⟨(R u79 (R u78 Z805 78) 79),Z1785,Z2643,Z3694⟩,⟨(R u21 Z1050 21),Z2026,(R u120 Z2908 120),(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨(R u12 Z155 12),Z1325,Z2330,Z3207⟩,⟨(R u12 Z521 12),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3470⟩,⟨Z903,(R u37 Z1875 37),Z2675,Z3774⟩,⟨(R u85 Z1107 85),(R Z2086 u33 33),(R u121 Z2935 121),Z4116⟩⟩,⟨⟨(R u79 Z331 79),Z1447,(R u78 Z2362 78),Z3261⟩,⟨(R u79 (R u78 Z647 78) 79),Z1637,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3524⟩,⟨(R Z934 u81 81),(R u101 Z1933 101),(R u120 Z2791 120),Z3901⟩,⟨(R u85 Z1159 85),Z2164,(R u121 Z2978 121),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4152,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2169,(R u121 Z3026 121)⟩,⟨(R Z375 u136 136),(R Z1470 u157 157),Z2369,Z3293⟩,⟨(R u78 Z707 78),Z1655,Z2560,Z3548⟩,⟨Z955,(R u101 Z1939 101),Z2797,Z3910⟩⟩,⟨⟨(R u65 Z66 65),Z1219,Z2219,Z3104⟩,⟨(R u65 Z434 65),(R Z1521 u14 14),(R Z2406 u15 15),Z3309⟩,⟨(R u79 Z772 79),Z1758,Z2610,Z3635⟩,⟨Z1016,(R u101 Z1987 101),Z2850,Z4039⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u37 Z2287 37),Z3168⟩,⟨(R Z484 u14 14),Z1544,(R u79 Z2427 79),Z3413⟩,⟨(R u79 Z813 79),(R (R Z1814 u97 97) u100 100),(R u36 Z2650 36),Z3743⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2047 120),(R u57 Z2924 57),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨Z173,Z1338,Z2343,Z3226⟩,⟨(R u12 Z566 12),(R Z1601 u91 91),Z2479,Z3495⟩,⟨Z922,(R u101 Z1895 101),(R u120 Z2684 120),Z3816⟩,⟨Z1128,(R u121 Z2106 121),(R u121 Z2940 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4167,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1188,Z2185,(R u121 Z3037 121)⟩,⟨Z401,(R u85 Z1487 85),(R u78 Z2373 78),Z3297⟩,⟨(R u78 Z720 78),Z1712,(R (R Z2567 u58 58) u178 178),Z3555⟩,⟨Z969,(R u37 Z1959 37),Z2806,Z4017⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1223 120),Z2250,(R u57 Z3112 57)⟩,⟨(R u65 Z446 65),(R u78 Z1529 78),(R u79 Z2412 79),Z3318⟩,⟨(R u79 Z776 79),Z1765,(R (R Z2618 u59 59) u179 179),Z3663⟩,⟨Z1023,(R u101 Z1998 101),(R u120 Z2889 120),Z4043⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),Z1553,Z2437,Z3422⟩,⟨Z883,(R u36 Z1825 36),(R u36 Z2657 36),Z3752⟩,⟨(R u21 Z1079 21),(R Z2059 u100 100),(R u57 Z2928 57),Z4071⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1433,(R Z2353 u14 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1620,Z2485,Z3501⟩,⟨Z926,(R u37 Z1907 37),(R Z2697 u100 100),Z3821⟩,⟨(R u21 Z1133 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3091⟩,⟨Z405,Z1500,Z2383,(R u120 Z3301 120)⟩,⟨(R u79 Z753 79),(R u36 Z1727 36),Z2589,Z3601⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1970 37),(R (R Z2830 u53 53) u56 56),Z4024⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1228 120),(R (R Z2271 u76 76) u100 100),(R u121 Z3137 121)⟩,⟨Z459,(R u78 Z1536 78),Z2416,Z3323⟩,⟨(R u12 Z796 12),(R u36 Z1774 36),Z2639,Z3670⟩,⟨Z1041,(R u36 Z2016 36),(R u120 Z2901 120),(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨(R u12 Z149 12),Z1315,(R u101 Z2322 101),Z3204⟩,⟨(R Z509 u76 76),(R (R Z1579 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3441⟩,⟨Z898,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2667 36),Z3756⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z2932 121),Z4078⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1443 u76 76) u91 91),Z2358,Z3258⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3519⟩,⟨(R Z930 u81 81),(R u37 Z1913 37),(R (R Z2776 u53 53) u56 56),Z3854⟩,⟨(R u21 Z1144 21),Z2154,(R u121 Z2975 121),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1215 120),Z2205,Z3100⟩,⟨(R u1 Z415 1),Z1511,Z2390,(R u120 Z3305 120)⟩,⟨(R u79 Z763 79),(R Z1737 u33 33),Z2593,Z3609⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),(R u120 Z2840 120),Z4031⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1256 u17 17) u27 27),Z2276,(R u121 Z3150 121)⟩,⟨(R u12 Z473 12),(R u78 Z1540 78),(R u79 Z2421 79),Z3328⟩,⟨(R u79 (R u78 Z806 78) 79),Z1808,Z2644,Z3696⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2029 36),(R u120 Z2909 120),(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1328,Z2332,Z3208⟩,⟨(R (R Z538 u15 15) u27 27),Z1588,Z2465,Z3475⟩,⟨(R Z904 u17 17),(R u37 Z1879 37),Z2677,Z3794⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R u121 Z2936 121),Z4117⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1449 21),(R u78 Z2365 78),Z3262⟩,⟨(R u79 (R u78 Z648 78) 79),Z1643,Z2541,Z3525⟩,⟨Z936,(R u101 Z1934 101),(R u120 Z2792 120),(R (R Z3902 u27 27) u91 91)⟩,⟨(R u85 Z1166 85),Z2165,(R u121 Z2979 121),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4153,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1180,Z2170,(R u121 Z3027 121)⟩,⟨(R Z376 u136 136),(R u85 Z1475 85),(R u78 Z2370 78),Z3294⟩,⟨(R u78 Z709 78),Z1656,(R (R Z2562 u58 58) u178 178),Z3550⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1941 101),Z2798,Z3915⟩⟩,⟨⟨(R u65 Z67 65),Z1220,Z2220,Z3105⟩,⟨(R u65 Z437 65),(R Z1524 u14 14),(R Z2408 u15 15),(R u120 Z3310 120)⟩,⟨(R u79 Z773 79),(R (R Z1760 u97 97) u100 100),Z2613,Z3639⟩,⟨Z1017,(R u101 Z1995 101),(R Z2858 u117 117),Z4040⟩⟩,⟨⟨(R u65 Z118 65),Z1293,(R u37 Z2290 37),Z3178⟩,⟨(R u78 Z491 78),(R u78 Z1545 78),(R u79 Z2428 79),Z3417⟩,⟨(R u78 Z817 78),(R u36 Z1819 36),Z2651,Z3746⟩,⟨Z1076,(R u120 Z2051 120),(R u57 Z2925 57),Z4068⟩⟩,⟨⟨Z179,Z1339,Z2346,Z3227⟩,⟨(R u12 Z567 12),Z1606,Z2482,Z3496⟩,⟨Z923,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2686 120),Z3817⟩,⟨Z1129,Z2117,(R u121 Z2941 121),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1193,Z2188,(R u121 Z3039 121)⟩,⟨Z402,(R u85 Z1490 85),(R u78 Z2374 78),(R u120 Z3298 120)⟩,⟨(R u78 Z721 78),(R u36 Z1723 36),Z2579,Z3557⟩,⟨Z972,(R u37 Z1960 37),Z2823,(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1224 120),Z2252,(R u57 Z3117 57)⟩,⟨(R u65 Z449 65),Z1530,Z2413,Z3319⟩,⟨Z777,(R u36 Z1770 36),(R (R Z2619 u59 59) u179 179),Z3665⟩,⟨Z1037,(R u101 Z2000 101),(R u120 Z2897 120),Z4047⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z503 78),Z1557,Z2439,Z3427⟩,⟨Z894,(R u36 Z1831 36),(R u36 Z2661 36),Z3753⟩,⟨(R u21 Z1080 21),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4072⟩⟩,⟨⟨(R u78 Z284 78),Z1435,(R Z2354 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1627 u28 28) u160 160),Z2486,Z3505⟩,⟨Z927,(R u37 Z1908 37),Z2753,Z3823⟩,⟨(R u21 Z1140 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1205 u56 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3097⟩,⟨Z406,Z1501,Z2385,Z3302⟩,⟨(R u79 Z754 79),(R u36 Z1728 36),Z2590,Z3602⟩,⟨Z989,(R u37 Z1971 37),(R u120 Z2837 120),Z4025⟩⟩,⟨⟨(R u1 Z91 1),Z1235,(R (R Z2273 u76 76) u100 100),(R u121 Z3138 121)⟩,⟨(R u12 Z462 12),Z1537,(R u79 Z2417 79),Z3325⟩,⟨Z797,(R u36 Z1775 36),Z2641,Z3689⟩,⟨(R u21 Z1044 21),Z2020,(R u120 Z2906 120),(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1316,Z2325,Z3205⟩,⟨Z512,(R u79 Z1582 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3443⟩,⟨Z899,(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2669 u56 56),Z3767⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z2933 121),Z4114⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1444 u76 76) u91 91),(R u78 Z2359 78),Z3259⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3521⟩,⟨(R Z932 u81 81),(R Z1931 u166 166),(R (R Z2777 u53 53) u56 56),Z3866⟩,⟨(R u85 Z1156 85),Z2158,(R u121 Z2976 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1216,Z2214,Z3101⟩,⟨(R u1 Z417 1),Z1513,Z2394,Z3306⟩,⟨(R u79 Z764 79),Z1755,Z2594,Z3610⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),(R u120 Z2841 120),Z4033⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),(R u37 Z2278 37),(R Z3155 u117 117)⟩,⟨(R u12 Z474 12),Z1541,(R u79 Z2424 79),Z3372⟩,⟨(R u79 (R u78 Z807 78) 79),Z1809,Z2645,Z3697⟩,⟨(R u85 Z1060 85),(R Z2035 u56 56),(R u120 Z2910 120),(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u12 Z158 12),Z1335,Z2335,Z3209⟩,⟨(R u79 Z551 79),(R u79 Z1589 79),Z2466,Z3488⟩,⟨(R Z906 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2678 120),Z3810⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z2937 121),Z4121⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1452 21),Z2366,Z3263⟩,⟨(R u78 Z654 78),Z1645,Z2547,Z3545⟩,⟨Z942,(R u101 Z1936 101),(R u120 Z2793 120),Z3903⟩,⟨(R u85 Z1167 85),Z2166,(R u121 Z2980 121),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4165,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1182,Z2181,(R u121 Z3028 121)⟩,⟨(R Z379 u136 136),(R u85 Z1481 85),(R u78 Z2371 78),(R u120 Z3295 120)⟩,⟨(R u78 Z718 78),Z1657,(R (R Z2563 u58 58) u178 178),Z3551⟩,⟨(R (R Z962 u17 17) u27 27),Z1957,Z2799,Z3916⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1221 120),Z2221,(R u57 Z3106 57)⟩,⟨(R u65 Z440 65),(R Z1525 u14 14),Z2409,Z3313⟩,⟨(R u79 Z774 79),(R (R Z1761 u97 97) u100 100),(R (R Z2615 u59 59) u179 179),Z3641⟩,⟨Z1020,(R u101 Z1996 101),(R u120 Z2887 120),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1296,(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R u78 Z1546 78),Z2429,Z3418⟩,⟨(R u78 Z818 78),(R u36 Z1821 36),(R u36 Z2655 36),Z3747⟩,⟨(R u21 Z1077 21),(R u120 Z2053 120),(R u57 Z2926 57),Z4069⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1340,(R Z2351 u14 14),Z3231⟩,⟨(R u12 Z570 12),Z1609,Z2483,Z3498⟩,⟨Z924,Z1905,Z2688,Z3818⟩,⟨(R u21 Z1130 21),Z2124,(R u121 Z2942 121),Z4126⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1194,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨Z403,(R u85 Z1493 85),(R u78 Z2375 78),(R u120 Z3299 120)⟩,⟨(R u78 Z722 78),(R u36 Z1724 36),Z2586,Z3560⟩,⟨Z981,(R u37 Z1961 37),Z2824,Z4019⟩⟩,⟨⟨Z87,(R u120 Z1226 120),Z2255,(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),(R u78 Z1532 78),Z2414,Z3321⟩,⟨(R u12 Z794 12),(R u36 Z1771 36),Z2630,Z3666⟩,⟨Z1038,Z2009,(R u120 Z2899 120),Z4048⟩⟩,⟨⟨Z139,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2316 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),Z1562,Z2444,Z3428⟩,⟨Z896,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2662,Z3754⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u121 Z2930 121),Z4076⟩⟩,⟨⟨(R u78 Z287 78),Z1438,(R Z2355 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2487,Z3506⟩,⟨Z928,(R u37 Z1910 37),Z2770,Z3824⟩,⟨(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2973 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1206 u56 56),Z2198,Z3098⟩,⟨(R u1 Z408 1),Z1504,Z2387,Z3303⟩,⟨(R u79 Z756 79),Z1729,Z2591,Z3604⟩,⟨Z990,(R u37 Z1972 37),(R u120 Z2838 120),Z4026⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),(R (R Z2274 u76 76) u100 100),(R u121 Z3143 121)⟩,⟨(R u12 Z463 12),(R u78 Z1538 78),(R u79 Z2418 79),Z3326⟩,⟨(R (R Z801 u14 14) u15 15),Z1782,Z2642,Z3690⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),(R u120 Z2907 120),(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨(R u36 Z151 36),Z1319,Z2329,Z3206⟩,⟨(R u12 Z516 12),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3445⟩,⟨Z901,(R u37 Z1873 37),(R u120 Z2674 120),Z3773⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z2934 121),Z4115⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1445 u76 76) u91 91),Z2361,Z3260⟩,⟨(R u79 (R u78 Z645 78) 79),Z1633,(R u121 Z2516 121),Z3522⟩,⟨(R Z933 u81 81),(R u101 Z1932 101),(R u120 Z2790 120),Z3868⟩,⟨(R u85 Z1157 85),Z2161,(R u121 Z2977 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1217 120),Z2217,Z3102⟩,⟨(R u1 Z420 1),Z1515,Z2399,(R u120 Z3307 120)⟩,⟨(R u79 Z769 79),Z1756,Z2606,Z3613⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),(R u120 Z2842 120),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),(R u37 Z2281 37),Z3158⟩,⟨(R u12 Z475 12),(R u78 Z1542 78),Z2425,Z3376⟩,⟨(R u79 Z811 79),Z1811,Z2647,Z3703⟩,⟨(R u85 Z1062 85),(R u120 Z2045 120),(R u120 Z2911 120),(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1336,Z2340,Z3210⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),Z2472,Z3489⟩,⟨(R Z908 u17 17),(R u101 Z1889 101),(R u120 Z2680 120),Z3811⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R u121 Z2938 121),Z4122⟩⟩,⟨⟨(R u79 Z346 79),(R u21 Z1456 21),Z2367,Z3291⟩,⟨(R u79 Z660 79),Z1653,Z2548,Z3546⟩,⟨Z943,(R u101 Z1937 101),(R u120 Z2794 120),Z3907⟩,⟨(R u85 Z1168 85),Z2167,(R u121 Z2981 121),Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
