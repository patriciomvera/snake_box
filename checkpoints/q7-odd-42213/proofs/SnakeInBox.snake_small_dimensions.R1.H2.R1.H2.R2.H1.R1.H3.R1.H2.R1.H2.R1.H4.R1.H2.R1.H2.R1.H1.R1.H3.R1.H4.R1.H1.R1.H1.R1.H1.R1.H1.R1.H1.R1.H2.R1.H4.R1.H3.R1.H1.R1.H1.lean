import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094042157) (lf 123709085573321) (lf 572024230268092478)) (node (lf 112710479093893) (lf 32988906012708) (lf 16711885013) (lf 3244337)) (node (lf 1252047976952643590) (lf 11732417495893935570990) (lf 9445746397715736690848) (lf 139648446742556)) (node (lf 1297089473536073744) (lf 40136939708425) (lf 17248936145) (lf 1297089473536073744))) (node (node (lf 11074117765) (lf 15906218125) (lf 6107603027) (lf 3187075)) (node (lf 2951695242168969052172) (lf 12819292339) (lf 53332555816989) (lf 3342663)) (node (lf 118209782145159) (lf 35738289143856) (lf 9003056068993060733092) (lf 1490998)) (node (lf 29140078370853) (lf 745551) (lf 2023669) (lf 29140078370853))) (node (node (lf 13355786375) (lf 12819226767) (lf 46734747664404) (lf 3178773)) (node (lf 12013707411) (lf 4228341787) (lf 12913288357932669026382) (lf 3318163)) (node (lf 18143888236565) (lf 117111747322053) (lf 1908965) (lf 1753174)) (node (lf 125906229436549) (lf 15906480325) (lf 16712114405) (lf 125906229436549))) (node (node (lf 11342520455) (lf 11879686289) (lf 9076798002144061571222) (lf 3195173)) (node (lf 117108525670547) (lf 11658630518499585654812) (lf 17114587351) (lf 3187075)) (node (lf 12819062927) (lf 47834058006599) (lf 15906480301) (lf 12819062927)) (node (lf 22542605918217) (lf 14966972615) (lf 9445854497302812360920) (lf 22542605918217)))) (node (node (node (lf 1106053) (lf 3020201997) (lf 14027448465) (lf 9445881521099197104318)) (node (lf 918828892453707908) (lf 12685058213) (lf 16711885001) (lf 3326269)) (node (lf 14429642899) (lf 12819325111) (lf 1876195) (lf 117659019165736)) (node (lf 15100813469) (lf 468414498119122952) (lf 1153052362330144976) (lf 15100813469))) (node (node (lf 13221798021) (lf 7449485359) (lf 14430150867) (lf 3252619)) (node (lf 6493974569610265067656) (lf 1499305) (lf 53332555702301) (lf 3260747)) (node (lf 1777825) (lf 9445602264933595480224) (lf 16040648871) (lf 125357211287616)) (node (lf 55528088969221) (lf 14631420108) (lf 2007219) (lf 55528088969221))) (node (node (lf 13355901063) (lf 26941189333009) (lf 1098997070630109332) (lf 3293463)) (node (lf 46731190509587) (lf 12819341499) (lf 15101321435) (lf 3309923)) (node (lf 51131384602653) (lf 117111478853765) (lf 2040041) (lf 139653010145376)) (node (lf 30239724216359) (lf 5436465223) (lf 16443547829) (lf 30239724216359))) (node (node (lf 11342520453) (lf 1466419) (lf 119311441764553) (lf 3162407)) (node (lf 14295474325) (lf 103916399665309) (lf 53332690051153) (lf 3342715)) (node (lf 999887088542466190) (lf 1468220762757849094) (lf 69826438094895) (lf 999887088542466190)) (node (lf 468400752277372936) (lf 14966972559) (lf 8255135803) (lf 468400752277372936)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 15101206733) (lf 17249067233)) (node (lf 11745239183) (lf 1499191) (lf 8255152219) (lf 3227973)) (node (lf 12282159239) (lf 17114325167) (lf 486445941139456068) (lf 109963242962996)) (node (lf 15100813457) (lf 8560262142083443769540) (lf 1153051262549885104) (lf 15100813457))) (node (node (lf 2617319431) (lf 4228243471) (lf 14430134419) (lf 3326211)) (node (lf 7674638256168252850312) (lf 2039989) (lf 1826911) (lf 3342673)) (node (lf 1270064576834273307) (lf 55531042054213) (lf 1108013066850189478) (lf 1638472)) (node (lf 10773348927599370608644) (lf 6241755205) (lf 2023603) (lf 10773348927599370608644))) (node (node (lf 22541129293831) (lf 11215908654132681342992) (lf 1761367) (lf 3277083)) (node (lf 46732801187861) (lf 1548349) (lf 140202833862863) (lf 3309933)) (node (lf 2213753419977885646860) (lf 125907840311429) (lf 15638012073) (lf 2080894)) (node (lf 1324087980348203014) (lf 7449731143) (lf 16712130775) (lf 1324087980348203014))) (node (node (lf 13490266249) (lf 3959873587) (lf 15101272279) (lf 3326247)) (node (lf 117108525670533) (lf 1564735) (lf 53332622934096) (lf 139647641436176)) (node (lf 1318945) (lf 118210990497927) (lf 2089199) (lf 1318945)) (node (lf 385069) (lf 53331750412361) (lf 16846119099) (lf 385069)))) (node (node (node (lf 4630683653) (lf 11611185293) (lf 14027399313) (lf 17249018049)) (node (lf 13892968591) (lf 34088551858214) (lf 16846151899) (lf 3162439)) (node (lf 14429642899) (lf 35738356260897) (lf 128108474179749) (lf 139650057355316)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 811091) (lf 123705863938193))) (node (node (lf 4765048839) (lf 12819243183) (lf 46734814781461) (lf 3178765)) (node (lf 1812127763) (lf 1116998272919437480) (lf 69825498701911) (lf 3293533)) (node (lf 14698127515) (lf 55531042021381) (lf 66527500738633) (lf 1736788)) (node (lf 125905424130181) (lf 6241755149) (lf 1859795) (lf 125905424130181))) (node (node (lf 9740205138888510980100) (lf 11879702673) (lf 47834259308566) (lf 3211553)) (node (lf 10537312403) (lf 35738221977645) (lf 14967070935) (lf 3285391)) (node (lf 720662262378037388) (lf 1026932878649892996) (lf 15638012073) (lf 720662262378037388)) (node (lf 12282355879) (lf 4058707078566841466894) (lf 2023639) (lf 12282355879))) (node (node (lf 112709673787525) (lf 12282388627) (lf 123709622493385) (lf 3260715)) (node (lf 1237015) (lf 69823350956087) (lf 53332488618016) (lf 105563585773596)) (node (lf 53330676293649) (lf 963883583378350214) (lf 17114718383) (lf 53330676293649)) (node (lf 1433773) (lf 53331750363153) (lf 69827176546366) (lf 1433773))))) (node (node (node (node (lf 155653) (lf 3288702989) (lf 14027448521) (lf 9445881521099734106334)) (node (lf 112711552966797) (lf 32988906012692) (lf 136904298930377) (lf 3178813)) (node (lf 1252047979033059334) (lf 140200686117051) (lf 1153045214162190496) (lf 100066832859176)) (node (lf 1319069) (lf 44535120453641) (lf 17248919785) (lf 1319069))) (node (node (lf 13221601413) (lf 1433647) (lf 5704933395) (lf 3195139)) (node (lf 2951695242168969052168) (lf 9076653868811560468630) (lf 51133398294557) (lf 3162443)) (node (lf 1237129) (lf 35738289143840) (lf 9003074083391570215076) (lf 109964048269376)) (node (lf 55528357437477) (lf 181425459019852) (lf 2056437) (lf 55528357437477))) (node (node (lf 11208351879) (lf 16040452239) (lf 50583239688212) (lf 3326229)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 12913288357382577635406) (lf 3342687)) (node (lf 51131384569883) (lf 125907840344261) (lf 16712016101) (lf 139652339056726)) (node (lf 810742502202318980) (lf 13758931085) (lf 16712114389) (lf 810742502202318980))) (node (node (lf 13490004103) (lf 12953460905) (lf 9076770979996205891734) (lf 3227941)) (node (lf 117110136283283) (lf 11658617006051033448476) (lf 17114587343) (lf 3219847)) (node (lf 14966546575) (lf 43435608825863) (lf 130307497500845) (lf 14966546575)) (node (lf 26940786663433) (lf 16040714439) (lf 2056315) (lf 26940786663433)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 123709085556937) (lf 9445881518900173848766)) (node (lf 1171471) (lf 16443220149) (lf 9150593986187843240136) (lf 3211583)) (node (lf 1237127) (lf 17114325179) (lf 1876069) (lf 125355600674856)) (node (lf 1319057) (lf 468418346611163144) (lf 1153052362330144944) (lf 1319057))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 14698586323) (lf 3260675)) (node (lf 7674566190327676371080) (lf 2039991) (lf 51132995575837) (lf 3293515)) (node (lf 1777801) (lf 1613893) (lf 1108016365787955398) (lf 1572928)) (node (lf 55528894341157) (lf 1679437) (lf 2056439) (lf 55528894341157))) (node (node (lf 13356032135) (lf 35737416605737) (lf 9002984002601856041108) (lf 3326231)) (node (lf 46732801122323) (lf 12685107355) (lf 123710025162959) (lf 3342691)) (node (lf 51129237020685) (lf 125907571875973) (lf 1908937) (lf 1867876)) (node (lf 25841275035655) (lf 6376005711) (lf 16443416757) (lf 25841275035655))) (node (node (lf 13490004101) (lf 3691421747) (lf 136903762043093) (lf 3211559)) (node (lf 12147925125) (lf 106115557073053) (lf 53332690051105) (lf 85771570872336)) (node (lf 999903581619568790) (lf 118211393167559) (lf 201219084509262) (lf 999903581619568790)) (node (lf 468400752277356552) (lf 16040714383) (lf 1702429936633724986) (lf 468400752277356552)))) (node (node (node (lf 4630585349) (lf 11879686285) (lf 123709085556881) (lf 17249067201)) (node (lf 13892722831) (lf 34638307680279) (lf 6376087635) (lf 3260741)) (node (lf 14429642887) (lf 9371810785588751548590) (lf 486445941139456036) (lf 123157382692916)) (node (lf 15101075617) (lf 7969930299079227113608) (lf 1007715) (lf 15101075617))) (node (node (lf 4764803079) (lf 7449600047) (lf 14698569875) (lf 3350935)) (node (lf 7674638256168252833928) (lf 1581225) (lf 53332690034775) (lf 3178845)) (node (lf 1270064576834265106) (lf 46734143692805) (lf 1108016365787725990) (lf 139651399532616)) (node (lf 95119098552453) (lf 7315497029) (lf 2056419) (lf 95119098552453))) (node (node (lf 40134925950983) (lf 97318524493969) (lf 52232641372183) (lf 3293467)) (node (lf 46732801122309) (lf 35738222026805) (lf 15101321423) (lf 3342701)) (node (lf 3394471143134332141580) (lf 125908377182341) (lf 15638241481) (lf 3394471143134332141580)) (node (lf 11745435815) (lf 5302181903) (lf 2089207) (lf 11745435815))) (node (node (lf 7379454313395251101828) (lf 3691405331) (lf 136903762043081) (lf 3162411)) (node (lf 117110136348821) (lf 35738356244535) (lf 436900847076114464) (lf 92369446043676)) (node (lf 35736342732817) (lf 13490512007) (lf 1958095) (lf 35736342732817)) (node (lf 483373) (lf 53331750412305) (lf 2089087) (lf 483373)))) (node (node (node (lf 4630814725) (lf 15906218149) (lf 15101206673) (lf 17248821441)) (node (lf 927837190414786694) (lf 34088551858198) (lf 14967070875) (lf 3211591)) (node (lf 118209782145171) (lf 35738356162593) (lf 9003074085041039229124) (lf 105565330604086)) (node (lf 15100813457) (lf 8560262142083443753096) (lf 811059) (lf 15100813457))) (node (node (lf 9597689991) (lf 12819226791) (lf 51132995510293) (lf 3244301)) (node (lf 3422740499) (lf 4228358203) (lf 69825498701903) (lf 3342685)) (node (lf 12550627475) (lf 11953868503918762827780) (lf 66527500738601) (lf 139652204838996)) (node (lf 99517413499013) (lf 14027432133) (lf 1859763) (lf 99517413499013))) (node (node (lf 9740205152082650513412) (lf 97318390276241) (lf 51682885550102) (lf 3244321)) (node (lf 12147925139) (lf 35738221977629) (lf 17114587355) (lf 3309935)) (node (lf 846764701413228692) (lf 1026937276696404100) (lf 200118431744044) (lf 846764701413228692)) (node (lf 819750800968704134) (lf 14027448519) (lf 2023607) (lf 819750800968704134))) (node (node (lf 95118293082253) (lf 12550824083) (lf 15101272277) (lf 3309867)) (node (lf 47832446984211) (lf 69823350956079) (lf 1013431976446263456) (lf 116558702215196)) (node (lf 1297071879269613584) (lf 1646665) (lf 17114718415) (lf 1297071879269613584)) (node (lf 12483674284) (lf 12396644407632502292552) (lf 69827176415294) (lf 12483674284))))) (node (node (node (node (lf 155655) (lf 7315267629) (lf 15101206735) (lf 9445881521099734106302)) (node (lf 774704907479523460) (lf 29140413874196) (lf 15101272265) (lf 3244349)) (node (lf 1237139) (lf 140200686117039) (lf 1859683) (lf 105564391079976)) (node (lf 10805813393) (lf 44535120437257) (lf 17248886993) (lf 10805813393))) (node (node (lf 11074183301) (lf 3288719399) (lf 6107619411) (lf 3219847)) (node (lf 2951695242168969035784) (lf 1499317) (lf 53332555767885) (lf 3195211)) (node (lf 1777815) (lf 35738289045536) (lf 9003074085041038983332) (lf 117660629778496)) (node (lf 29139809902597) (lf 1695949) (lf 2007267) (lf 29139809902597))) (node (node (lf 13355835527) (lf 1450033) (lf 1098997070630109380) (lf 3211543)) (node (lf 1220629) (lf 8254873627) (lf 123710025195735) (lf 3162467)) (node (lf 33537319477269) (lf 112713432342661) (lf 15638241481) (lf 125359358771296)) (node (lf 1026915284316102788) (lf 1062963875027648652) (lf 16712114357) (lf 1026915284316102788))) (node (node (lf 9731907717) (lf 11879653521) (lf 9076798002144061472918) (lf 3309861)) (node (lf 10537312389) (lf 11658630518499183001628) (lf 9371954918371161194702) (lf 3277179)) (node (lf 14966841499) (lf 47833655336967) (lf 130307430383788) (lf 14966841499)) (node (lf 468400752277372964) (lf 13893165199) (lf 8523833435) (lf 468400752277372964)))) (node (node (node (lf 9798992004) (lf 4094009357) (lf 14027432137) (lf 9408965512754617893054)) (node (lf 1216014783430647814) (lf 12148056213) (lf 1794139) (lf 3350935)) (node (lf 1499287) (lf 12819292335) (lf 55531981545509) (lf 1376296)) (node (lf 1581217) (lf 468418346611146760) (lf 1071986469257216176) (lf 1581217))) (node (node (lf 1105927) (lf 3154436111) (lf 14295916691) (lf 3293443)) (node (lf 7674638247921714299016) (lf 1581237) (lf 12839366271999406604316) (lf 3342667)) (node (lf 972865490509791368) (lf 46734412161093) (lf 1108016365787955366) (lf 123158724870216)) (node (lf 55528894275589) (lf 5436448837) (lf 2023651) (lf 55528894275589))) (node (node (lf 7305658333200028598407) (lf 26941055115281) (lf 1098995421161226388) (lf 3162395)) (node (lf 29139004465157) (lf 12819325083) (lf 140202833862871) (lf 3178861)) (node (lf 51131384569877) (lf 125908377247941) (lf 1908905) (lf 139653278580836)) (node (lf 30239321546759) (lf 7449747535) (lf 17114800375) (lf 30239321546759))) (node (node (lf 11342585993) (lf 3959857203) (lf 14564384981) (lf 3227943)) (node (lf 14295408773) (lf 103915996946589) (lf 53332689952801) (lf 116557896908816)) (node (lf 999903581619536014) (lf 13893181639) (lf 201219084509230) (lf 999903581619536014)) (node (lf 11879653543) (lf 8781650092566125265038) (lf 17114816731) (lf 11879653543)))) (node (node (node (lf 4630618117) (lf 15906250925) (lf 14027432081) (lf 141304358772929)) (node (lf 11745222791) (lf 30239992635415) (lf 8255168603) (lf 3293509)) (node (lf 14429905047) (lf 1581121) (lf 468429893160960036) (lf 125356405981236)) (node (lf 10805813393) (lf 8560226109437932765320) (lf 1007699) (lf 10805813393))) (node (node (lf 2617434119) (lf 4058562945784431820814) (lf 1744981) (lf 3178761)) (node (lf 1543675923) (lf 2040001) (lf 69825498701915) (lf 3244381)) (node (lf 10537361555) (lf 55530236715013) (lf 1108016365385072806) (lf 117661971955796)) (node (lf 125905692598437) (lf 5167947789) (lf 2056403) (lf 125905692598437))) (node (node (lf 40134926016521) (lf 11879702697) (lf 51682885648454) (lf 3326235)) (node (lf 10182836931262867980292) (lf 35738222026781) (lf 17114603743) (lf 3211631)) (node (lf 103914386186381) (lf 1026937276964864197) (lf 15638241449) (lf 103914386186381)) (node (lf 12282306727) (lf 6375989263) (lf 17114783959) (lf 12282306727))) (node (node (lf 9887797121271134789636) (lf 12550840499) (lf 14564384969) (lf 3195179)) (node (lf 117110136283269) (lf 69823350956091) (lf 53332622934048) (lf 98966515908636)) (node (lf 53328528777233) (lf 14430101703) (lf 1958063) (lf 53328528777233)) (node (lf 483375) (lf 53331750395977) (lf 69827243532351) (lf 483375)))) (node (node (node (lf 11074084997) (lf 12684992653) (lf 1728595) (lf 1157564758855778496)) (node (lf 2951623176328392572936) (lf 30239925518358) (lf 1126021967331868826) (lf 3227975)) (node (lf 14429642887) (lf 35738221944865) (lf 9003074085041039229092) (lf 116560447045686)) (node (lf 15101075617) (lf 647245) (lf 679987) (lf 15101075617))) (node (node (lf 10134560903) (lf 11745419407) (lf 50583239802948) (lf 3211535)) (node (lf 3025491222364862709779) (lf 4094124083) (lf 69825364451415) (lf 3211615)) (node (lf 981886983818403986) (lf 11953940561512800755716) (lf 57731139051561) (lf 125358687682646)) (node (lf 125906229502117) (lf 15906513101) (lf 1728691) (lf 125906229502117))) (node (node (lf 9731907719) (lf 11879686313) (lf 9076798002144061571270) (lf 3277089)) (node (lf 14295408787) (lf 35738221912093) (lf 140202699579599) (lf 3342703)) (node (lf 846764701413228684) (lf 1026937276964839556) (lf 15906676941) (lf 846764701413228684)) (node (lf 1384489) (lf 14966989007) (lf 16577650871) (lf 1384489))) (node (node (lf 112710479126669) (lf 1482805) (lf 136903762026697) (lf 3326251)) (node (lf 47832446984199) (lf 69823216705591) (lf 1153045214564909216) (lf 123155772080156)) (node (lf 1297089471455658000) (lf 44535120453701) (lf 17114718383) (lf 1297089471455658000)) (node (lf 1417261) (lf 12396576851988690042896) (lf 572024230268092478) (lf 1417261))))) (node (node (node (node (lf 141838207991812) (lf 4094009381) (lf 123709085573265) (lf 9445881521099733975230)) (node (lf 918828891648401540) (lf 32988905898004) (lf 16711950553) (lf 3277117)) (node (lf 12282159251) (lf 17114341567) (lf 23757357155) (lf 109962437656616)) (node (lf 12953329821) (lf 468418346611163204) (lf 17248886961) (lf 12953329821))) (node (node (lf 13221666949) (lf 4228259887) (lf 5839151123) (lf 3227907)) (node (lf 79724190736521) (lf 1581239) (lf 53332555767837) (lf 3244363)) (node (lf 1777813) (lf 35738154827808) (lf 15637995687) (lf 123158187999296)) (node (lf 55528894308389) (lf 1794253) (lf 2007251) (lf 55528894308389))) (node (node (lf 11208417415) (lf 35737416622121) (lf 972894631594852500) (lf 3277079)) (node (lf 29139004465171) (lf 4501284810151336230938) (lf 140202833862875) (lf 3228003)) (node (lf 51129505521685) (lf 125908377215173) (lf 15638241449) (lf 1835104)) (node (lf 1368103) (lf 1695823) (lf 16443547861) (lf 1368103))) (node (node (lf 110510650499205) (lf 12953460881) (lf 9076798001593970114710) (lf 3326245)) (node (lf 12147990677) (lf 106115557187741) (lf 1843297) (lf 3309947)) (node (lf 855771900466610318) (lf 1468216364308684806) (lf 1957999) (lf 855771900466610318)) (node (lf 468396903785332744) (lf 16040845519) (lf 8523833403) (lf 468396903785332744)))) (node (node (node (lf 1089541) (lf 7315365933) (lf 114912724066449) (lf 17249067257)) (node (lf 9731956871) (lf 9002857884217955877012) (lf 6376104027) (lf 3178821)) (node (lf 1761431) (lf 17114325175) (lf 57731139018789) (lf 105565196386356)) (node (lf 1843361) (lf 119311039013061) (lf 1153052362061512880) (lf 1843361))) (node (node (lf 1543577607) (lf 7449468967) (lf 14698602707) (lf 3318163)) (node (lf 7674638256168252850316) (lf 1482921) (lf 12839352759550854397980) (lf 3211601)) (node (lf 1270064574820999186) (lf 55530505183301) (lf 1071984269831225510) (lf 125357748158536)) (node (lf 10773348923201055662084) (lf 6241787981) (lf 2023635) (lf 10773348923201055662084))) (node (node (lf 1122313) (lf 35737416572945) (lf 1098997070629994644) (lf 3244315)) (node (lf 46731190509573) (lf 9224227824150620029082) (lf 15101321431) (lf 3244397)) (node (lf 51131384569869) (lf 117111747289221) (lf 16712016073) (lf 2031736)) (node (lf 1324083581899038726) (lf 6375989319) (lf 2040055) (lf 1324083581899038726))) (node (node (lf 13490069641) (lf 3557187603) (lf 123709622509769) (lf 3309863)) (node (lf 14295670933) (lf 864795044787683500) (lf 53332555735073) (lf 1179664)) (node (lf 999903581216882830) (lf 14430052551) (lf 201218077605934) (lf 999903581216882830)) (node (lf 8560081976655523119240) (lf 1712209) (lf 17114816699) (lf 8560081976655523119240)))) (node (node (node (lf 2483200005) (lf 12684992677) (lf 15101206729) (lf 17249018081)) (node (lf 13892706439) (lf 34638307581975) (lf 8255135771) (lf 3342661)) (node (lf 12282159251) (lf 35738356260913) (lf 486445941139210276) (lf 1474612)) (node (lf 15100813469) (lf 8560262138234951729288) (lf 1007667) (lf 15100813469))) (node (node (lf 4764917767) (lf 11879702695) (lf 51132995625029) (lf 3326217)) (node (lf 3422724115) (lf 2039977) (lf 53332690001999) (lf 3277149)) (node (lf 12550643867) (lf 55531042086981) (lf 1908841) (lf 125358553464916)) (node (lf 125906229469349) (lf 7315628109) (lf 2056371) (lf 125906229469349))) (node (node (lf 9740061023700435124228) (lf 12953460911) (lf 51682885648406) (lf 3178785)) (node (lf 10182981046450943836164) (lf 33539064504349) (lf 140202699612375) (lf 3244399)) (node (lf 6936696433977169445004) (lf 954875284611965060) (lf 128108474212521) (lf 6936696433977169445004)) (node (lf 11342766215) (lf 7449731087) (lf 17114783927) (lf 11342766215))) (node (node (lf 86321394720901) (lf 12148170899) (lf 16711885015) (lf 3244331)) (node (lf 7822230220957683957892) (lf 35738356211759) (lf 53332622835744) (lf 100066027552796)) (node (lf 53330676293661) (lf 14430036103) (lf 17114718415) (lf 53330676293661)) (node (lf 163831125229612) (lf 53331750395921) (lf 69827176546398) (lf 163831125229612)))) (node (node (node (lf 13221568645) (lf 15906349229) (lf 5839167571) (lf 3162371)) (node (lf 2951695233922430500872) (lf 34088551759894) (lf 53332555817045) (lf 3293511)) (node (lf 14429905047) (lf 292768064666468384) (lf 8707908163813707907236) (lf 117659958689846)) (node (lf 1351717) (lf 745549) (lf 67076786634802) (lf 1351717))) (node (node (lf 11208302727) (lf 16040452263) (lf 50583239802900) (lf 3244303)) (node (lf 10134659219) (lf 8254890043) (lf 69825364418639) (lf 3277151)) (node (lf 1286173) (lf 11953940565911115702276) (lf 66527500509225) (lf 136353804124246)) (node (lf 125905692565637) (lf 14027432077) (lf 9224480056518695862450) (lf 125905692565637))) (node (node (lf 110510650499207) (lf 12953460909) (lf 8191327264458147414166) (lf 3178789)) (node (lf 99516339626131) (lf 33538661785629) (lf 14967038159) (lf 3252619)) (node (lf 846764701413179532) (lf 1630279) (lf 15906676909) (lf 846764701413179532)) (node (lf 26940786663461) (lf 14027448463) (lf 2039929) (lf 26940786663461))) (node (node (lf 95118293049477) (lf 33538661720085) (lf 14564368585) (lf 3178801)) (node (lf 1252030384766599174) (lf 69823216672815) (lf 1153045214564843680) (lf 1277980)) (node (lf 1297089473536073756) (lf 57729259987013) (lf 17248936173) (lf 1297089473536073756)) (node (lf 3288703013) (lf 12396644407632502292496) (lf 69826371108926) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ea3a9c41f08ad 0x17ea181c303060a 0x15441ca43058b2a 0x1d5e1e180868eab) (w 0x147e28f85a50a49 0x7dc17f81c90531 0x18a432f8677035e 0x1c30f86270c42)) (q (w 0x16c42dd852c8a4b 0x1d6e2cb829a8eb3 0x134c3aec4c90751 0x113c2d384468ebf) (w 0x113e2da8448888f 0x10fa3b0c26b0535 0x17542304763883e 0x55a3b3c10f0ecb))) (q (q (w 0x11923b4c13501be 0x112a22fc45f0b5e 0x1122232c0f50692 0x107c22a476b81de) (w 0x1dbe37186a48edb 0x146a3b8c31103f5 0xaa438d47738aae 0xacc38147758e0a)) (q (w 0x4ca381c775054e 0x118a162c497058a 0x133c230449786de 0x11542ca85f68eeb) (w 0x1c8c24287268eef 0x1ccc24287488ef3 0x1dae2e5876a8ef7 0x17ea3bec37108bd)))) (q (q (q (w 0x13343be477f85f2 0x1e0632280fe8efb 0xa623c1c18302cd 0x111a116c231045a) (w 0x60c0b447858682 0x1e2620b85028f0f 0x1c5a3c5c26b0509 0x18bc32445c58b8a)) (q (w 0x19ec36086aa8c5f 0x1dda324c1f70746 0x321ebc3d307ae 0x18cc33e477786e2) (w 0x10a4224467d83ee 0x1e3e2cd85148f1b 0x4b23b3c4e10ecd 0xeec1cc47918306))) (q (q (w 0x18cc3254793872e 0x1e5620f84408c97 0x117a3cbc1970259 0x17942fd4799899e) (w 0x19ee33d81f68f37 0x1e760c784d50a01 0xa0a3cfc30508ad 0x9ac14147a185b6)) (q (w 0x1e96037812c8f47 0x13923d3c2f90531 0x59c1f087a98936 0xd1c29047ab82da) (w 0x17c62f885be8f5b 0xd061a0840d0735 0x11523d7c59d0505 0x1dbc36a47b18972))))) (q (q (q (q (w 0x183c2f047b38746 0x1ede16d83268f6b 0x189a3dcc17909ed 0x1c33b87bb8dbe) (w 0x1c3dd86a68f7b 0x18943c047bb8746 0xa02312c0070c46 0x1b7c353478184d6)) (q (w 0x1f06198843c8f7f 0x12723e1c41f0f61 0x9ac14c449d8272 0x5a416683128f8b) (w 0x18cc318431382da 0x18ce13b80c28c63 0x1f1e21e85990a21 0x1f123e4c1a703c9))) (q (q (w 0x34421f47cb85f2 0x165c14c47cd894e 0x69c29e85148f9f 0xf6c2b083a88fa3) (w 0x16223e9c58f0b16 0x76a10ac58f042a 0x7ea0f6c23703da 0x136423047d58bde)) (q (w 0x18a431380068faf 0x18a62e0851a8c4f 0x162c2c783bd0ac9 0x1f6e09b816a8fb3) (w 0x1c523eec3310711 0x1b7238ac7110662 0x74c0fd47df8cfa 0x1ef63de81f68fc3)))) (q (q (q (w 0xa0a3f1c3f909f1 0x19dc0fb47e58b2e 0x1a9e35383a28cef 0xba617682e903f5) (w 0x1272176c60f0ea1 0x17ea3f3c5ed09b6 0x129421e47e98b2e 0x188430f80068fd7)) (q (w 0x17140d3874a8c3f 0x129c21f45c58b82 0x13d23f6c6ff0c43 0x3e422d47ef894e) (w 0x1fce187860c8fe3 0x1fd62f684db0c19 0x11623fbc1390751 0x129c37b47f9883e))) (q (q (w 0x15bc17a87de8def 0x1fee2fb85fb0466 0x14823fec26b0539 0x4d40ad47ff86a6) (w 0x1936370864c9003 0x2ba401c4b10ec9 0xfe43dc40af84c2 0x20161a984468f73)) (q (w 0x30a403c0f902d9 0x202e0708809826a 0x1c5a406c30b0c19 0x194055480f8562) (w 0x204e09c815a9023 0x71c30c87cb0e55 0xaac40782ed0e42 0x8ec1f0816c85db)))))) (q (q (q (q (q (w 0x4940ed8379047a 0xadc23b84890252 0x12c2e782ed0bc2 0x1f6230cc2ab0a4e) (w 0xadc0f681db03f2 0xaac29485270096 0xbb617686190b82 0xc9a30cc42908c1)) (q (w 0x1dbc35e47d9849e 0xbba261c4c30746 0x17bc40642cb8596 0x1dbe11e809a85df) (w 0x5b40b583e50fed 0xcac223475f8ebe 0x20561ed84fa901b 0x205e142859b0a25))) (q (q (w 0x20662c783bd0b15 0x2c240dc1710165 0x1424298481d8122 0x57a40fc5cf0a86) (w 0xbac0fd482180f6 0x8640af42e785ce 0x209620b839a9047 0x56a167c137059d)) (q (w 0x1042984827826e 0x20ae2d986049053 0x14d2416c5d30a61 0x15c4301482f8ae2) (w 0x18c631880069063 0x14c2419c4cd08bd 0x20d628485410bb2 0x5b241bc0550719)))) (q (q (q (w 0x23c05848398122 0x1d9626687649077 0xe6241ec7d50c09 0x14aa41fc4170a96) (w 0x159c29a48418a12 0x20fe1b9883e9087 0x182c30385790fa9 0xe8c3df86908af3)) (q (w 0x1dc42bc47bf867a 0x174c422c57105de 0x21262d98522908f 0x1f540fd830b0c0d) (w 0x18242d5860a9097 0x1cc4198874a8c13 0x8410c81c48c17 0x1d5e0118756909b))) (q (q (w 0x1df23b7c0430edd 0x171c3d6477d88de 0x1ffe2e387fe8f5b 0xf5a3afc1890ebd) (w 0x18b400343d7897e 0x188e31180068c5b 0x7da003c62b000d 0x19d40fb462b8ce6)) (q (w 0x7de33c81f68ce7 0xe8a33ac6a30745 0x1aa41d146798d4a 0x1a9635583a28d47) (w 0x141a1d1c6ad0745 0x1b2c28346a98d8e 0x1ab636485068d57 0x17aa283c6c50a0d))))) (q (q (q (q (w 0x1ba42f546c58dca 0x17ae37385ea8d8f 0x1a62334c6e10cd1 0x1b8431546998dc2) (w 0x19d637086748c57 0x1982283c6e10a0d 0x1b8c31146618dc6 0x19ce37186728c47)) (q (w 0x198a33cc6e30cf1 0x1b7c33646638dbe 0x1a4636f86908cdb 0x1aa234ec6df0d39) (w 0x1b6434946a98dbe 0x1e36c80068d27 0x1a8a0fbc6d903ed 0x1b0432946a38db2))) (q (q (w 0x1a5636086948ca7 0x1ae234fc6c10d3d 0x1b0431646b98d82 0x1a9636086a48c5b) (w 0x1952333c68d0ccd 0x1a3433846558d1a 0x18de34686368ce3 0x1a22321c68d0c85)) (q (w 0x69c40b46898d1a 0x1b060d385168d1b 0x1b260d3878f0501 0x1bfa365c063107d) (w 0x14ec39746d985b6 0x9b43de46df8a7e 0xa1c14181a504de 0x154c1a3839a8dc3)))) (q (q (q (w 0x105c1a5839a8dc7 0x41c00646e58aa6 0x176c29846e78222 0x10442c446e983aa) (w 0x15641cc45898aba 0xecc324472f882e 0xece2898515040a 0x116c21383650c4d)) (q (w 0x14e439847bd88ae 0xcac22648178e96 0x8e412080a8907f 0x108c21087ba909f) (w 0x1e6e25a879a90a3 0xb3a05cc0b9025d 0x464061427584ea 0x4d413b81198862))) (q (q (w 0x127c1d140df81be 0xb3e139829a84ef 0x13d2429c49f0879 0x1a1a42ac49f096a) (w 0x2166171885783ee 0x2ca42dc1cd0539 0xca242ec07700ce 0x23c006485f860e)) (q (w 0xf0c011835890c3 0x3cc0af844d10c7 0x137c22f48658b96 0x11962e5846489bf) (w 0x17e2433c41910b9 0x17fa434c2270452 0x156a435c2270452 0x814436c6750d9a))))))) (q (q (q (q (q (q (w 0x8943e7886890df 0x184c42f47cf844e 0x944315867e90bf 0x21ce00c851690e3) (w 0x1a5a43ac2050ab5 0xcee00c833b0c62 0x182243bc2270531 0x13843a848798ae2)) (q (w 0x163e2b8858e90f7 0x145a439c1a910e5 0x1b4a43ec3b1076e 0x17ea43fc8750cfa) (w 0x220e17a88818bce 0x221639586130ea1 0x14aa443c3b70a21 0x22262b8854b06de))) (q (q (w 0x12ec27b83cd0bed 0x2236014800c9117 0x1832447c01703cd 0x11a424b48918ae2) (w 0x179c2fc44698852 0x15e412f83289127 0x22563098307030e 0x14b244bc6dd0add)) (q (w 0x19ea44cc54b0ae2 0xc9244dc2470496 0xfd427c489d85f6 0x228617b8324913f) (w 0x118a451c5b30c19 0x22962ee83710242 0x1922453c2d50645 0x108421e48a99106)))) (q (q (q (w 0x17f62f385fc9157 0x97c12b83031079 0x1b6c2b743038c26 0x22b61028512907b) (w 0xea2457c36f0731 0x1122458c403081a 0x16cc29640e381c6 0x152430785710c06)) (q (w 0x180c2d9852a9167 0x22cc2b882ed116b 0x1a92459c60f0a92 0x228245bc4bb096a) (w 0xfc427b48a1848e 0x22ee2b385fe9173 0x227a429c42110a5 0x11ac224489f894a))) (q (q (w 0xf8c30648bd8852 0x97c12b81fa917f 0x119c2dc85309183 0x23161b7845e9187) (w 0x14c4295823f03b5 0xe6400f8390847f 0xd142078392918f 0x48422f406780ce)) (q (w 0x10c4006434586e2 0x232e03e815e9193 0x213642685bd051d 0x13da3dac5cd0f69) (w 0x23361f88387079e 0x233e12e825503f5 0x15342b8858d05de 0x15342b8858c91a3))))) (q (q (q (q (w 0x235626b845c91a7 0x14b2444c5d51111 0x1734176c52b05da 0x23660bb87ee91af) (w 0xc0e2e985710605 0x1dd6238810f0ee9 0x17fa414c03f1051 0x42400648439086)) (q (w 0x2376031800c91b7 0x71601485190389 0x146630f868f0679 0x147246fc3d106cd) (w 0x142431448e18a12 0x8dc05446298a86 0x118a471c1db0122 0x142417648e58852))) (q (q (w 0x1452473c5cf0a86 0x48447248e98662 0x140620b85008243 0x124c21f48eb88de) (w 0x63c27e4493891e 0x1824121816c91db 0x3c41a4844691df 0x23ce20d84fe91e3)) (q (w 0x13ea372c06b0dc9 0x174c44848f5882e 0x23de1b6852a9123 0x20c247cc5d30af6) (w 0x11b43b348318ba6 0x9ac2cf47678852 0x132e265881491f7 0x1e7240ac5d311a1)))) (q (q (q (w 0x3443d0479d8c22 0x118a47ec26b11a3 0x86c0e148ff8bb2 0x24062bd85348437) (w 0x112a24bc5d9092d 0x138c3044903868e 0xbe419045778aee 0x11841f08462920b)) (q (w 0x1e960c587a4920f 0xc8a484c5cf0bc1 0x93c192490b85f2 0x173c2a485e0921b) (w 0x24262a18908921f 0x117c1ee842f0751 0x11cc1cc879308c6 0x244601f80470ba2))) (q (q (w 0x140a489c04708c5 0x158c0e149158822 0x22ce2e788b2922f 0x239a46bc57111ad) (w 0x171c48149198ae2 0xdc61b887929207 0x13ea48dc19d09f9 0x126c27e491d8822)) (q (w 0x248626a84fe923f 0x248e0778347088d 0x240a492c42d0891 0x14242904927885a) (w 0x24ae26984fa9253 0x14ca496c04f0259 0x13ea497c5d906de 0xbe414d49318312)))))) (q (q (q (q (q (w 0x24d621884969267 0x174411f89110a61 0x14242e8c54f06de 0x105403e80b29223) (w 0x24e60bb8322926f 0x1e32491c47f1245 0x1f5a49dc0ef08da 0x10bc23047d7885e)) (q (w 0x148410d851a927b 0x249a10dc5a70b72 0x157c28f492781ba 0x1fce2eb87f2927f) (w 0x70a30cc5dd0c31 0x157c28e49418432 0x175c18782a29287 0x9d61858274928b))) (q (q (w 0x251e0fd87d505d2 0x117c23083771191 0x39400648c98bb2 0x174c295494981b2) (w 0xedc24783a29297 0x11a62ec8468876f 0x25362b885d30a65 0x253e17e82ff0c91)) (q (w 0x254606580d30c61 0x102e200840b0751 0x23524a9c2c903f5 0x1e4246ac5d5085e) (w 0x6c31247918216 0xa0c143826b04de 0x158c29149558876 0x3f442d81ae92af)))) (q (q (q (w 0x19ec33b862d0cc6 0xa7401c845892b3 0xf241b3495b81fa 0xbe425c879e92bb) (w 0x119623f84648f3f 0x2c24afc36f1069 0x22224b0c41b0336 0x18dc02c49638a12)) (q (w 0x259e1e0835692cb 0x25a630685b508cd 0xde24b5c37d09e1 0x1ba4296896d87c6) (w 0x1e2624287888dd3 0x1a1a4b7c2db0501 0x1a1e170833d0d26 0x13f2406c0c51019))) (q (q (w 0x1c4096497189aa 0x25d62f2859e92e7 0x222c1e485950f61 0x25e61f784f692ef) (w 0xe5a46bc54911ad 0x42449a497b86be 0x25f623a8496926b 0x57c22385c710c5)) (q (w 0x170c45e48638892 0x249e23f8926917b 0x24d249dc5cb1275 0x1214365493588ea) (w 0xbb62e782ec8d97 0x1b92090c5dd0241 0x172c07146e5890a 0x14bc2d6853281c7))))) (q (q (q (q (w 0x38e21680e28a5f 0x10f2299c1a70f15 0x14c428895104ee 0xe1c1c483f507e2) (w 0x12941d1427781a6 0x1aac2cf497f893e 0x260e0d682849303 0x57a479c61111e5)) (q (w 0x25444bf49858312 0xa624c3c7c10882 0x20fa15ec2bb057a 0x20fe22a8387083a) (w 0x1c5c4c4c2a50e41 0x19e435e84c09317 0x17542178466931b 0x5bc0c1813c931f))) (q (q (w 0x9cc14e413d82da 0x190406a416f81f6 0x7fc0d849918c3e 0x26560ba84f89327) (w 0x156a4cbc57d0c19 0x166428a85110416 0x3ec07e89908417 0x90410e89529333)) (q (w 0x5ac3c3815902b6 0xa6401a8100843b 0x10422f41018536 0x12f42fb403d807a) (w 0x1d6c2fc42418bca 0x1e1e35083668eb7 0x254e25e84bf0c91 0x104e20984070751)))) (q (q (q (w 0x266e2d285b90899 0x267627b83af09e9 0x1cfe240846d0e7d 0x267e316866f039d) (w 0x1ada4d0c2a90e41 0xfe437749a38d46 0x187c31a49a58e62 0x6bc3168664934f)) (q (w 0x26ae25f85fe9353 0x1b144d6c4b90bfd 0xbcc44d49af8b3e 0x11824d8c323064e) (w 0x26ce21885dd0236 0x57a4dac1a70509 0x4b210fc221043e 0x186201ec113007a))) (q (q (w 0x5c4d44221822a 0x145a30cc2810506 0xcc429c844104fe 0x12fc1b08454936f) (w 0xd944a886aa9373 0x26f60d582809377 0x1a9a4dfc0b51321 0x15ba4e0c4b70966)) (q (w 0xef427d42298452 0x271619687ba9387 0xd24076847f088d 0xa142cd87d0938f) (w 0x272e02083789393 0xd9a4e6c5410a59 0x1eea4e7c6a70d3a 0x174c30249d181fa)))))))) (q (q (q (q (q (q (q (w 0x1e1e31887868c0b 0x1fc6151835f0fe1 0x4f24e9c0fb08ad 0x1160058049008a) (w 0x19f2024c7e90531 0x7aa09ec2d305b2 0x269c02c49d5834a 0x275e1688904934f)) (q (w 0x244a4ecc0cb0c49 0x69c14049138096 0x277625c84f093b7 0x7aa4efc3310881) (w 0x202a4f0c1a30496 0x202e2168279022e 0x14560d483390a29 0xfd41c683b109f1))) (q (q (w 0xcbc44384f893c7 0x73431349e587ea 0xcac3ca49e78cee 0xb06160813093d3) (w 0x27ae0e786730cd5 0x27b617d82f50cf5 0x8a23b7c76f02d9 0x6844f647b38f66)) (q (w 0x93c02a832103d6 0x27c61e883a293df 0x180a402c0f11009 0x1c439749f38c22) (w 0x25c60cb89708e5f 0x1b224fac1ff0501 0x93c3db49f78662 0x27ee02a838a93f3)))) (q (q (q (w 0xae24fec0fd0c4d 0x77c3e249ff84fa 0x1f140ef82809403 0x281613583211407) (w 0x191e08080070c8d 0x27260d383311391 0x2432503c2791011 0x16743e64a0982f2)) (q (w 0x71c3e24a0b91a2 0x283e0698626941b 0x7a2508c19f0f15 0x284e1b380330072) (w 0x285619382dd13d9 0x1d4c22a8037137d 0x6a40f54a17883e 0x6c0f54a198022))) (q (q (w 0xc940a283209437 0x287628c843c828b 0xe8c19e848f1155 0x27b44d548ab8d2e) (w 0x287e19e87bf0d2a 0x221e19b88870879 0x12b2510c4910b3d 0x12b2511c6a30d6e)) (q (w 0x13544794a258742 0x28a63088608944f 0x1d442b884d5061e 0x8a44494a2b8e42) (w 0x28b64f684bf1127 0x224c33b4a2f8cee 0x164c2fc48938dae 0xf2424f86a68bf3))))) (q (q (q (q (w 0x13dc22a899d09ea 0xcdc21e499d883e 0x13fc09c840a9463 0x64c26a861502d6) (w 0x7ac11281d09467 0xe40f34a3583ce 0x28e635984ac946f 0x6c40f481f103a1)) (q (w 0x13e251dca351326 0x17ac2cf4a3d875a 0x19ac3328a3a947f 0x1e1a520c6230c5a) (w 0xa7c0e683a3065a 0x11641e784bd05f2 0x264c0f44a43883e 0xe0428c499383ce))) (q (q (w 0x28541924a458026 0xa1a50ac8831136 0xb82523c1a705b6 0x2926100885790ae) (w 0xa1c525c20f0ab5 0x22541758578949b 0xb640d582868af3 0x17fc24889f0912b)) (q (w 0x27c631689ed0bf6 0xbec1b3869f1079 0x115401b85fb0482 0x107c248872b0742) (w 0x27b241ec3310ea6 0x52402c832113c2 0x18dc44d8a1502e6 0x52644183a30d4a)))) (q (q (q (w 0x3ec527c2a50e35 0x68c45681e494a3 0x179c14b82ff0cf6 0x293c2fb89ab0b26) (w 0x18b431883a307a2 0x107c22a803714a2 0x52451c48ad8672 0x68c0f241498cea)) (q (w 0x26ac17c89889473 0xec4456814907a2 0x1d4c20f8455006e 0x20f438b83310672) (w 0x52620f8441087e 0x20f62a584170721 0x135447a48ad890a 0x1d44529c485031e))) (q (q (w 0x524220850b0c16 0x1c5a0a4c747083e 0xc1c5194a55855a 0x52652a81489467) (w 0x16252bc3a106cd 0x12b450a8a3b02e6 0x199c31b86b514ae 0x1a5434886690d32)) (q (w 0xec419e868f0d2e 0x28ea02cc455006e 0x19d4353865f0cda 0x18c407d8a3a8c6f) (w 0x28561d186670ce2 0x146252bc3610702 0xa544c94a5194a2 0x1aac3328a598b3e)))))) (q (q (q (q (q (w 0x1c6c07d86310c5a 0x1c3c20f8491054a 0x29441b08381142a 0x285601b83b10e1e) (w 0x1aac32f86711475 0xe042cf8a518a0e 0x1dfc31280590176 0x1623bfc455006e)) (q (w 0xdc1d8851901f6 0x1dfc2488a5708aa 0x285422a80370762 0x16620f84550ea6) (w 0x15143bfc8bb0a5d 0x1c8c152871b052e 0x11541af870f0e52 0x74238dc1c7083e))) (q (q (w 0x17fa394c6730cd6 0x1a7c39482f911be 0x1c6c441824b1136 0x6c0f581e7044a) (w 0xdc02c83330026 0x1663a9841f08aa 0xdc28c80fb1315 0x124431b471b8762)) (q (w 0x290405d8a510b3e 0x19942488a588177 0x18b41d186378d56 0xe0405d80fb0c62) (w 0xec420f871b06c2 0x18bc07f471b806e 0x237e51a866f1177 0x1dee399877b1079)))) (q (q (q (w 0x1dee3bd8a530e61 0x1d2450ac5451299 0x71c3bd87450e5a 0xccc009801b03ce) (w 0xd7c19587530e36 0x16602c841f08aa 0x1eea387ca4f0e1d 0x1e9238dc33306c2)) (q (w 0x164220472d890a 0x1660a4841f087e 0x1a5c33486671475 0x18da0a4c33d0d1e) (w 0xccc38d86310c5a 0xdc07d8a45083e 0x142441646378762 0x1bd451987108e93))) (q (q (w 0x1bd615687130e32 0x27c202cca5500b1 0xc6c4d547118c62 0x19241e483d109ee) (w 0x1dee1258883048e 0x144a416ca390ced 0xb1c14c859303be 0x226c18d831d04e2)) (q (w 0x27c615f859e8a27 0xa54286867b0642 0x7a40f581c9052e 0x144e4f0855b0a26) (w 0x1cac4ce8179134e 0x18b4369864f0172 0x262c07d86310c4e 0x107c22a80370762))))) (q (q (q (q (w 0xce4253849f0ea6 0xc07f49e18662 0x3fe4bf87bf0c96 0xd841c086370175) (w 0xdc1d8841f0666 0x79c14b89aa8177 0x14644e7801b07a2 0x18de01b80fb148a)) (q (w 0x3fe24f83b101fd 0xcf40a489650d2d 0x5240098a1a8293 0x3fc1e484f702f2) (w 0x2ec31b80370ef6 0x107c22a83b1093e 0xec431b870f0ea6 0x107c22a80bb093e))) (q (q (w 0x15141ca41498ea6 0x1ccc378806f0832 0x285439846378e9a 0x71c31b86f18e96) (w 0x6c0f581e7049e 0x262c07d8a450a32 0xdc1af83b10656 0x278405d81490e56)) (q (w 0x29543a9841f08aa 0x107c21f844100b2 0x128c25587ba80b3 0x4444740bb819e) (w 0x18de06786248293 0x1c3e008801703d5 0x1c3c12587df0451 0xf4411780bb142e)))) (q (q (q (w 0x2d417c85ff0092 0x1d4c20f8455006e 0x16439589891106 0x1dee45d889a8e67) (w 0x1d1c377818f144d 0x22ee2a5894c911f 0x2596127888f0ea1 0x1aaa4d5ca170e1e)) (q (w 0x7942cf86770346 0xbdc14982970bd6 0x51c20f831f05e6 0x189c31884a3029a) (w 0xdc05a80cf0c5a 0x1cac4c489ab12ca 0x11543a980590e66 0x19ac51a4293883e))) (q (q (w 0x9f41568292863f 0x259601b86248e67 0x15bc30049e188aa 0xe861d08a158bca) (w 0x220c17c889b0289 0x1d4c20f89e09437 0x278450d872a93c3 0x10f400c862d137e)) (q (w 0x9f402c80b50e66 0x1d4c20f8455006e 0x92612486768e67 0xe82399c2ad0e65) (w 0x264c38d81c9052e 0x18c436e8331065a 0x115401b862d0cca 0xa1a50dc753083e))))))) (q (q (q (q (q (q (w 0x1fa2513c1a105b2 0xa1414381eb062e 0x27623f4c0130036 0x1fa438849d981a6) (w 0x1c462208a270762 0xa1a3f4c2910571 0xe8a519c1a10402 0x17ec1e88a398bca)) (q (w 0xc5c33e8a3b8bfe 0xf445114a41848e 0x293e2fd85ff0bca 0xcf41c081d103d1) (w 0x27b433b86950cda 0x23445208a4f05f6 0xbf41d04a419106 0x1464292871b03ea))) (q (q (w 0x18c40d381a10dba 0xdc13580fb0f16 0x11041d8875308aa 0x25d21d0c41f087e) (w 0xcc4196871b1376 0x1fa2527c0cb083e 0x15ba3f4c7330bbe 0x179c3008a5187a2)) (q (w 0xe42300c1f505fa 0x294e24284170aa6 0x107c22a83811435 0x295e1ce87869437) (w 0x29360d38a4d0d19 0xe863c581a50741 0x29660f580a1134d 0x17f252dc201041a)))) (q (q (q (w 0xf4c52d82e105fa 0x1a144ae878707a2 0x68429245fd8c4e 0x9bc4f04a5d84d6) (w 0x11040d38339050a 0x69c52e4a5f883e 0x1cce399871694bb 0x115401b8a410e55)) (q (w 0x10fc22083b10ea6 0x27841378283083e 0x29060d281a70342 0xa1413787110e55) (w 0x1d4c22a80371482 0x1c82388c41f087e 0x28d2388c711054e 0x28cc51ac6770cda))) (q (q (w 0x79c0f5826d044a 0xdc0d28013050a 0x107c220875308aa 0xdc4ec87109483) (w 0x1c463a9841f08aa 0x1323f4c7330fd2 0x1dc006804d811e 0x1bbc0ad815f026a)) (q (w 0x13c0e385fd00aa 0xb8410081eb03ca 0x1fa40ce831502fe 0xa0416887470dfe) (w 0x196c342860114ba 0x254431386a10dba 0xe8406280d101a6 0x1ccc388826b01f6))))) (q (q (q (q (w 0x3e422a835f006e 0x18da2fec41f0ea6 0x5c46f4637816a 0xdc31b8a170022) (w 0x1d4c05a841f08aa 0xf241d683fc8c6f 0x10f427881751436 0x18c425387ef0d62)) (q (w 0x107c22a8037137e 0x5d631b8753016a 0x12942ff83d10f65 0x79c21e8853052e) (w 0x4400c80170e1e 0x1d4c02c863702ea 0x5d62fe841f08aa 0x18de2f382bb0bf5))) (q (q (w 0x7a44f6822f0bfd 0x1a241c0886b05c2 0x25fc4e786a50c92 0x1c4631b84a5093e) (w 0xf441b08a1f0d0d 0x9bc14186370e22 0xdc0d281a113c2 0x11043e6875308aa)) (q (w 0x10fc52f84a5093e 0x29044f04687883e 0x2764343828504de 0x1d4c20f8455006e) (w 0xb8410081e48d0f 0x2942388c2f9052e 0x1c443e285ff0392 0x1a143008a5d0502)))) (q (q (q (w 0x34c4a886270dba 0x1a1c13580fb0742 0x115401b81750f9a 0x5d62fe8753083e) (w 0x15c41d0c5091295 0x69431245fd8a82 0x1dec0f54601806e 0xa1413689650026)) (q (w 0x1caa300c0370c02 0x1c463908687854e 0xcf2399ca2b0e8d 0x1adc33a869306c2) (w 0x1dee1d884ad0d66 0xd843d9c6a50d59 0x1fa43528a3e8fd3 0x5d439948df86c2))) (q (q (w 0x26fe52586c88e67 0x79a124c24d0491 0x19dc1248225134e 0xa4c38b49e18c4e) (w 0x1c8c3bc883c8527 0x22b438a47798e4e 0x289238ac32b0e26 0x274128483d873a)) (q (w 0x1e1a128c3fb013b 0x1aec06980d1107a 0x2d431248ad92a2 0x1c6c3568a209437) (w 0x10fc22081a70762 0x287e20f826b0f16 0x28863e281e10719 0x1b1c25682f3075e)))))) (q (q (q (q (q (w 0x69c4dd859f0922 0x10ec35d826b083e 0x7940e48676944b 0x72411682349457) (w 0x17a44ac889b05ee 0x10f42cf832d0e36 0x15ac50f8a251376 0x1b74316841f06c2)) (q (w 0x69c13588d10c62 0xec428c42358342 0x28722b5c43f0882 0x1b1a50ec39d107a) (w 0x28fe2488a25857e 0x290606981a50f15 0x107c2998a1f0ad5 0x8d250fca410c5a))) (q (q (w 0x8d607d80fd1482 0xb64169889b1455 0x8d4515c26b0502 0x3f4520862d0c4e) (w 0x7843e2423581f6 0xebc1618a2094a3 0x10ec24884ad0d8e 0x7a2248c0d10d76)) (q (w 0x25640e487c5044e 0xe0419683a30bd2 0x107c0d08491087a 0x7aa248c36104d6) (w 0xb8421e82010702 0x124414082bf147e 0x167c068826b083e 0x1a1420f826b1376)))) (q (q (q (w 0x1b0443e8a4a8923 0x69c19887c113ee 0x1b4c20f82350922 0x287c52086270c62) (w 0x287211ac0fb01fa 0x942248c6310d76 0x8c4046425180ea 0x80415e89e09377)) (q (w 0x107c248878693c3 0x78c04e49f781a2 0x7d415e809d94b2 0xf4c52d807505c2) (w 0x1e1c4ae817f066e 0x22b41408a2b087a 0x107c13589f7034e 0x18ec31886a10c5a))) (q (q (w 0x189c34286810cb6 0x290450f823501a2 0x10f20fac0fd01f6 0x8d60f583810176) (w 0x1462340c0bb0f81 0x22b621e868594ae 0x1bba4fbc3150525 0x1cb607c87310e5a)) (q (w 0x287606287530e8e 0x52e0a581470141 0x1c4e39382ad0e25 0x1c563bc82ad0e29) (w 0x167c0c082c502a5 0x27c14b82950642 0x10f41c0837d1326 0x8240f8808d0176))))) (q (q (q (q (w 0x18fc11a81b1040e 0x1994313865b0c9e 0x17a438d42358c5a 0x264c14a859f1136) (w 0xa4c21e8381065a 0x1ab411a8665062a 0x16450b83610c5a 0x3f422a817503ea)) (q (w 0x107c399875301f6 0x80c0c081528ef3 0x17a433b82490402 0x72414a859f058a) (w 0xe04196871b1326 0x8d43bc80bb087a 0x16450b83610d5a 0x5d420f845503ea))) (q (q (w 0x1994313865b0c9e 0x1d4c07e80fb0c5a 0xa4c45641538e66 0x54c07e80fb062a) (w 0x1d4c20f845503ea 0x1caa0a9c1750e66 0x7d40a9820394aa 0x5d43a9841f08aa)) (q (w 0xd8434041538e66 0xbcc4164235883e 0xa4e0a2829705ee 0x189c1af832b0e2a) (w 0x285c0a982350a16 0x11540ba81f500b2 0x1d4c07d80fd083e 0x52c50e45e98e66)))) (q (q (q (w 0x10f405d83c907a6 0x285c0a982350bd2 0x11540ba81f500b2 0x1d4c07d80fd083e) (w 0x504289414b8e66 0x269c17982d50646 0x1b4c316824f1136 0xcac19b87150c62)) (q (w 0x54c11a850b06be 0x5d40fa8059142e 0x3ec07e841f08aa 0x5060a587330ea6) (w 0x5340a389b10405 0x285c3168141087a 0x11540ba81f500b2 0x1d4c07d80fd083e))) (q (q (w 0x27dc21e41418e66 0x7d402c81410032 0x1ccc0ba875308aa 0x1854490414b883e) (w 0x1c4c0c682ad0e32 0x11540fa814b0e56 0x107c39981750ea6 0x4400c838d07de)) (q (w 0x11540fa80590282 0x107c399875302ea 0x26ac37a872a8297 0x50406780f90296) (w 0x1d4c22a81f500b2 0x50620f873302ea 0xa0a0a5c96b0879 0x1c6c13788df13e2))))))))) (q (q (q (q (q (q (q (q (w 0x11040a9c41f0fd2 0x127c252897f12a2 0x52c0fac361083e 0x107c3a98455006e) (w 0xc6428389ae8297 0x13dc347869305a6 0xf241e8833d0506 0x180407f800304de)) (q (w 0x1d4c20f8455006e 0x8d621d84a5093e 0x8d401b80fb143d 0x52c20f84550ea6) (w 0x29144ea42358876 0x1ab42cf45078a32 0x1a2417082bf0a27 0xa1434b86950342))) (q (q (w 0xc137833d0506 0x9b41128a348bd3 0x2904519828503ce 0x14645228507034a) (w 0x1f3421d82350bd2 0x1d4c20f8455006e 0xc8211ac4a50296 0x28ac0f4827f052e)) (q (w 0x26740bc8625134e 0x2d4069862d0c4e 0x1d4c20f8455006e 0xa0450086248bd3) (w 0x267413682d30636 0x34c31686271136 0x107c22a8037016a 0x11040a587530bd2)))) (q (q (q (w 0x13da2f4c41f046a 0x1d40f0809f02f6 0xb0c0f982810f8a 0x9ac2cf86c7147e) (w 0xf241e986ad1436 0x189c32d863b0c5a 0x7ce22a8037016a 0x1b1c51f82c31405)) (q (w 0x1ab450d826b0b3e 0x18b42f4897f03e6 0x110405a80d312a2 0x1f3424f84a5046a) (w 0x1d4c20f8455006e 0x14641d684f083e7 0x10fc21e80b501a6 0x107c22a803703e6))) (q (q (w 0x5d40a0814b0ea6 0x167c15f89b08297 0x237c3f486a509de 0x1d420f9c361071a) (w 0x262414a81f30de2 0x11540e3835f0e2e 0x285c008801703ce 0x127c0ba841f0ea6)) (q (w 0x10ec0a084a7094a 0x1caa0f9c14b00b2 0x52c1014235855a 0x5dc50b41f383e6) (w 0x107c21e84f50032 0xdc4b5868487a7 0x2d421e84550032 0x1640a0841f0ea6))))) (q (q (q (q (w 0x29320a5c1f30296 0xce413786310da6 0x10fc2208285094a 0x28ac31241f3834e) (w 0x115401b862d0c4e 0x1b022f4c753083e 0x1b4c252843b137e 0x1d4c01b81f312a2)) (q (w 0x922300c41f08aa 0x182a124c1e5057a 0x9240e387511176 0xa044ae84f302f6) (w 0x142c0ba896504d6 0x2544350835f0f9a 0x32c2f486270cb6 0x1d4c01b81f301a6))) (q (q (w 0x10f43e081a708aa 0x52c20f81410c02 0xb9418e84f682eb 0x74414b80b9058e) (w 0x1b4c32686690d12 0x21d443f83c90d9a 0x814112803710de 0x21cc0f3859b0b26)) (q (w 0x4400b8a190a2a 0x127c25284a7142e 0x5d402c814b0282 0x2e620f84550ea6) (w 0x1a840e8c95d09e1 0x10f419c80370c62 0x2d422a80b90f82 0x5040a5817500b2)))) (q (q (q (w 0x27ea02cc753083e 0x13fc377873107de 0x2e630888f30f12 0x12c42298747031e) (w 0x52e136889a8283 0x1cc40a9c36502a5 0xd7c3a3874b14a6 0xec4249814108b2)) (q (w 0x107c220832b087e 0x3fc4fd86ee8283 0x24b207fc02d011e 0xcf41bd838b0916) (w 0x3fc006800f01ca 0x1a440b5816d026a 0x1bfc353830f0306 0x10d407c84530e42))) (q (q (w 0x139c1d884b108a2 0xa12007c4e9096e 0x40d285070296 0x1a940a987bf0006) (w 0x12dc3e6800f08b2 0xec424985df0282 0x1d4420f8441087e 0xcb41b2871a8007)) (q (w 0x3fe1878878801f 0x26920a0c4b10c22 0xec1c5800d00ca 0x3c245812d009e) (w 0x1d1c228843506f6 0x5d604983a88077 0xeb427c81790dde 0x10ec01d87bf0756)))))) (q (q (q (q (q (w 0x9da01dc747018a 0x16041d041f386ca 0x9262a9835f072a 0x91412788670ddd) (w 0x116401a802f03d2 0x1cc41a5806b0492 0x2544016800d03e6 0x4d401d843d12fe)) (q (w 0x5ac0b680ff0272 0x12cc086830f0306 0x1bfc0a08747096e 0x107c2ef874b0e42) (w 0x32c06980d10962 0xe3a880590006 0x1b4425b86b91079 0x21f42ad886d05b6))) (q (q (w 0x1a342498a27050e 0xee0d3841f087e 0x79a07fc033146d 0x71c22c81f3805e) (w 0x16cc4a5852d06be 0x189c2b888910a96 0x107c19b860b1382 0x9263a3850b0962)) (q (w 0x1b2443e82d910d9 0xc3c124843d0d82 0x5043a384b70966 0x69c20f87210bae) (w 0x16401d80cb01a6 0x116401a81f28283 0x5043a840ff81fe 0x52c19040038006)))) (q (q (q (w 0x1adc25682db11a2 0xec435286a313da 0x50621f8441144e 0xe2c13f89ef07fd) (w 0x1abc007805301fe 0x1a9433c87bf12a2 0x32c069841f0746 0xc8c127817c8297)) (q (w 0x68413f89ed0642 0xa84404800c83e7 0x4b43af821b00c6 0x154c2428a530dca) (w 0x52c1d5832d0e62 0x1d2c062827d0656 0x1d1c0c780d10dfe 0x91c1258a2e8297))) (q (q (w 0x7cc0e381e50493 0x14242ed85410a62 0x189c31686570dba 0x14c1af861f0c62) (w 0x9de25c838d070e 0x9dc398848511e9 0x52c21e8a23075e 0x1c843a3810d031e)) (q (w 0x34406980cb0e96 0x12e4258841f0282 0xc02c84bf097a 0xe8c43e8a308283) (w 0x3fc06980cb0c62 0x12fc0a081a70076 0x16420f8003097a 0x844a040038e22))))) (q (q (q (q (w 0x68416f82868077 0x116407d861e8283 0xec4256877b0d66 0x9de07d80bc8297) (w 0x18b452e86c50a25 0xb5c0a18277000e 0xa0c249895b1482 0x1e2c20f843f04d6)) (q (w 0x54c07d84588543 0x12e44e087bf0c4e 0xec4150814b096e 0x290421f84410926) (w 0x52e20f826b12b6 0x12441798a510715 0x130436383cf0796 0x167c0f984950d86))) (q (q (w 0x25440688a2b0d56 0x187c32b86270c5a 0x9ac4ad814b0196 0x144a0a9ca41083e) (w 0x7ce20f826b092a 0x1aac2cf82c30d8d 0x167a150c26b0f8a 0x7843558281144a)) (q (w 0xf2c248838b0542 0x1b0c13584c1079e 0x254406881f30587 0x7ce20f80cb0c5a) (w 0x149417e85e7058d 0xb1e13581a104fe 0xb840f8808d14b5 0x7c6355859f057e)))) (q (q (q (w 0xcb41d682c70502 0x12f425f812f0746 0x107c135817f03e6 0x1a0c32b895101a2) (w 0x18f400386510c3e 0xb0a0f9c0cb0c46 0x32c4a880d1083e 0xa6c2fa8980857f)) (q (w 0x114c1c381f08587 0x4bc16382810586 0x20f41d782bf02fe 0x7cc21e848f095a) (w 0x254435d80d102a6 0x194430f86830cae 0x32c311863d000e 0x256c52080590296))) (q (q (w 0x1e001841f04d6 0xa8414b81df0641 0x28ac13f836708b2 0x12cc25c86a10c5a) (w 0x12dc4bf843d065a 0x32c31389c112a2 0x9ac4ad8a410296 0x15c4302412f883e)) (q (w 0x22143a8872b060e 0x9ac355859f0bc6 0x254400384b9025e 0x9ac4ad80590296) (w 0x942003c003083e 0x296c03a8a5903c6 0x187c33f863907f6 0x18f40d381c9011a))))))) (q (q (q (q (q (q (w 0x5fc19883370c46 0x1f22046c61f0cae 0x232097c1a713c2 0x236198812f0d62) (w 0xf5452d80750139 0x4bc0e4808d0796 0x69c198833702fe 0x195c31c895101a2)) (q (w 0x1d6065861f0cfe 0x23643e848f0959 0x107c04680750879 0x254435d80d1034e) (w 0x27044bf8a3080eb 0x189c5158075096e 0xa0406589510c5a 0x256c00381a70f16))) (q (q (w 0x107c001826b1482 0x15c44e6400380b2 0xe22003c5d30a12 0x3203ac36500a6) (w 0xc4c5408d8222 0xcf434a8664813b 0xbc01a838b1326 0x41e783cb08b2)) (q (w 0x264c01a84588223 0x1efc332836500a6 0x600081110d4a 0x167a05dc0c90175) (w 0x150428d412f8bea 0x54e07d82ce8297 0x7ac1258a2d1135 0x1b6c318801b0026)))) (q (q (q (w 0x12fc00086a50746 0x9cc097815283bf 0xd9c14a8458825f 0x6c199801303ce) (w 0x1ab4097859f0c62 0x79a0f1c4bf083e 0x5bc318801b0026 0x26341e780b883e3)) (q (w 0x1d1c0c784b10ea2 0x9340c081508173 0x4c00a81eb0402 0x77c31889530036) (w 0x78c09785e7058a 0x19440f881c90d5a 0x1a8c1d186590d36 0x12fc51186a50cf2))) (q (q (w 0x124c1d880010172 0x4e20f843f0882 0x264a00ac1c7000d 0x6060e6812f8066) (w 0x3f40e6812f08b1 0xd9a097c6610c46 0x199c34781810d32 0x6061cf88ab067a)) (q (w 0x290c14f81cd0c61 0x5120efc2f902a6 0x2664313862d0492 0x4bc36a81df01fa) (w 0xbe40a9841f0032 0x1c3c1258672828b 0x2ec2b789910daa 0x1d6c13881cd0392))))) (q (q (q (q (w 0x78e17c829b053e 0x51e0a681470645 0x216432e817d0645 0x1aa42cf85e703ee) (w 0x92c12782951126 0x5c38781e7048e 0x78c0a389990022 0xbe40a98145087a)) (q (w 0x516009841f097e 0x187c32f80151325 0x13040c083650702 0x1d4420f812f0d7a) (w 0x540b7414d8e96 0x5363a8874b029a 0x7940cf85410a41 0x167c13882951136))) (q (q (w 0x1d2c2e486ab0a12 0x130424a81818e2e 0x4bc318862d0d7a 0x53422c80b501fa) (w 0x641958145083e 0x164001809d0026 0x6042f18602825f 0x18b42e986110ae2)) (q (w 0x44422c80b50c62 0x64097839d079e 0x4c258841f0656 0x2740a287510e8e) (w 0x1cc2009c0590006 0x223c3088789106e 0x10f424780b9075e 0x1d1c3a8818f0026)))) (q (q (q (w 0xc04e841f028a 0x14240a5401380b2 0x5bc0a480d48223 0x5dc51e83a2825f) (w 0x51600c89910c62 0x320a4c36708b1 0xc101414b820a 0x3c4e7414d83ba)) (q (w 0xc02c841f0002 0x7340a2418183ba 0x19ea0f9c153053e 0x40a2420385ee) (w 0x10fc21e83ad0192 0x107c0bb84a709f2 0x16425984b70006 0x5160a681dd0026))) (q (q (w 0x1efc0c080b711bd 0x7cc17984590972 0x10f40a280191332 0x12cc25b841f087e) (w 0x274001801300b2 0x252a05bc14d03ba 0xcb439885450ae2 0x11641af8509016e)) (q (w 0x10fc21e80191332 0x1d2c04e8003083e 0x53400984b90ea2 0x2de0a281dd00b2) (w 0x1d440c0c0150e95 0x110400081f083e7 0x25fc32181f3025e 0x12cc0a280b7094a)))))) (q (q (q (q (q (w 0x27400984b70972 0xc02c841f029a 0x3ec0a4400183ba 0x89c33d4013800a) (w 0x9c414f81a31426 0x256c0e680ff08b2 0x1a74009862701fa 0x12dc25989c10d4a)) (q (w 0x2de05d84408027 0x4a04ec1dd0139 0x1f0421e8339066e 0x7740008059083e) (w 0xcc400940bb813a 0x77402c841f0672 0x2ec252809d0002 0x286443a8872828b))) (q (q (w 0x145c10782e28293 0xe340a981e105e6 0x4bc0a4801301aa 0x1b444d881450882) (w 0x25fc35286430d12 0x129c27484eb094a 0x12dc259809d0176 0x40018059083e)) (q (w 0x2634009c1dd029a 0x420f843d066e 0x2ee0ee8059079e 0x2ec246840b0f39) (w 0x1f0439884850ea2 0x4c3a38001083e 0x189c12782928177 0x3ec07e89990e5a)))) (q (q (q (w 0x31419c80bb08b2 0x107c21f87c1087a 0x2740a680010006 0x2ee009874703ba) (w 0xbdc17981f70d7d 0x166c4cc829b0982 0x221c0d481a30882 0x107c511887d066e)) (q (w 0x4c0a680010006 0x77402c848f013a 0x4be1ce80b881ab 0x4bc06a84ab0171) (w 0x77402c80bb091e 0x27440ef40b98026 0x12f40008339066e 0xbe40a98059097e))) (q (q (w 0x2740ee814d0172 0x266400b887c8177 0x11040f181471446 0xbe40a980bb087a) (w 0x27405c84bd097e 0x16420f814d0026 0x600081dd0006 0x1c32001c26b12b5)) (q (w 0x16600080138566 0x2761e783cb070d 0x254202cc0590e55 0x156441240b98006) (w 0x6d44a140bb80e2 0x6d449f40d58aaa 0xe7c260412f8aaa 0x107c05c4145873a))))) (q (q (q (q (w 0x51e03b802a8173 0x1d8c39080b90e2d 0x536157870c8293 0x12cc25b81490745) (w 0x40a6870d0552 0x1c17787e08293 0x1d2c09785d30ae2 0x43868149066e)) (q (w 0x107c21e832b0962 0x536000814c8293 0x1c320a4c1490ea1 0x151c49441a38552) (w 0x786242897283bf 0xa0430c81ff0641 0xb4c2f5851283c7 0x142c150829703c6))) (q (q (w 0x116407c81e10c16 0x1c3420f898d079e 0x51431687470002 0x73a0a2c6c304d6) (w 0x114c14d829d05ee 0xb4c16c867a83e3 0x182c28586ac83e7 0x7c422c80f903c2)) (q (w 0x19bc0a284950b3e 0x9ac37f862d032e 0x34406580b90006 0x1c3439087170e8e) (w 0x6406281490002 0x1640a6843f087a 0x12143974145883e 0x7c64d0870c8293)))) (q (q (q (w 0x51600081a30289 0x2ea0fbc36508b1 0xc4447740bb890a 0x4944bd84588493) (w 0xc444cb424d81f2 0x3f40fb42518ba6 0x60c0c786fc83ef 0x17240db81de84e3)) (q (w 0x5360a6871683bf 0x189c0a982c104ed 0x2e414284410036 0x195420f800304d6) (w 0x129435381f104e7 0x53425384b712fe 0x1d1c0008145091e 0x1b0c4a884408527))) (q (q (w 0x123c4c684c10762 0x1aec13986b4852b 0xc2478295107a 0xacc3934295883e) (w 0x6740cb86f8853f 0xafe00087028543 0x1c32160c00103e1 0xacc39142c58002)) (q (w 0x8240ff809e858f 0x139c14a8144859f 0xa4e0a682c10526 0x197c2cf850d035d) (w 0x9dc318861f0d8e 0x6c16b814305be 0x3443c582830882 0xb04001826b0526)))))))) (q (q (q (q (q (q (q (w 0x123c000841f029a 0xc240fd4143828a 0xcc40fa4145861a 0x107c1e9843e84ef) (w 0x143451f859e8527 0x6c2b582958c62 0xb863c587a30882 0x7d41b08277130d)) (q (w 0x9ac17041f5883e 0xa0c4c1829484ef 0xff214ac441050a 0xeb41e4837d0d62) (w 0x10f4149817912a2 0xdc27a876309e2 0xa4e3a9841f08aa 0xb8638682af0e2d))) (q (q (w 0x1d54284807d06b9 0x1064295885d0166 0x15442e9857104ca 0x189c4ce81790dde) (w 0x3ec13b80d30306 0x1bfc39880711342 0xd7c00084350e1a 0x1d4c01b81f5094e)) (q (w 0xa4c0a6841f08aa 0x1c8202cc14300b2 0x3c05b408d811a 0x2de251841f06c2) (w 0x19ea0fac2d91379 0x1d1a13bc61905a6 0x84c0af429380b2 0xb9c09b832903f6)))) (q (q (q (w 0x1354183824902d6 0x84e38286f30c2a 0x3e410982b30e55 0x31406882a10ea6) (w 0xa4c0a681430002 0x81c14a89a88427 0xa0c21f84410036 0xc3a980fb0f16)) (q (w 0x107c10982bf04d6 0x84e0a681430002 0x162a0bec09f02f9 0x87c2a6857104ba) (w 0x13542e982491096 0x438680f90c22 0x1d4c1498271018a 0x1640a680d10286))) (q (q (w 0x1660a680d10dfe 0xa5400d82d91351 0x9ac07d878b0506 0x16421f84410582) (w 0x84c3a98455006e 0x50c000841f029a 0x50e253870080b3 0x73a02cc0590ea1)) (q (w 0x5bc0a982138456 0xa7417f81ce8493 0x8bc0e742938536 0x73c3388896852b) (w 0x110400883888543 0xccc4e242bf8666 0xf4411782a085c7 0x417c85ff0092))))) (q (q (q (q (w 0x1d4c20f8455006e 0x7fc19342a180b2 0xc26119856e85cb 0x7ea18ec6ab12e9) (w 0xe2a19cc1450fb6 0x544017817307fe 0x3c099820908b2 0x9bc13681af05c6)) (q (w 0x107c16d88d1050e 0x10ec25c814d0002 0x1a8c32886790d5e 0x12f41d883a30cce) (w 0xcc41998059097e 0xbe09781fa801f 0x27b44a988690641 0x9b400d833d112a))) (q (q (w 0xb6c46882870b2e 0x1a9421d814d001e 0x12fc1d886750d1e 0xec45118059097a) (w 0x16425f84bd0972 0x4ce05d8722801f 0x167c35589b71379 0x17d417e8673076e)) (q (w 0xa6c33586710456 0x107c2298293053a 0xe1a0a8c4bf04d6 0xb8c1d18209875e) (w 0x116415f80fb0c62 0x107c001800102a2 0x12fc25e814d0582 0x1a7c1b3415180b2)))) (q (q (q (w 0x12fc22982930cde 0x8b40be83248527 0x9da0bec2f90f9e 0x73a116c1e305b2) (w 0x18d4335805b02fa 0x188c1d783b90cb6 0x34c51186270c3e 0x9ac46887cb0882)) (q (w 0x3ec25f84bd001e 0xc0a8829308b2 0x534000805904d6 0xb1a007c2c1083e) (w 0x344138827783c2 0xb1e27382bf818a 0xa141d8801b0f75 0x3ec00782c70882))) (q (q (w 0x544149845901f2 0x9ac00084bd097e 0x53402c841f0006 0x15ba0a8c4e70582) (w 0x288c51d824105fe 0xa542ff42418dba 0x8044fa42938f8a 0xbf44dd86770142)) (q (w 0xe3402b829305fe 0x5fc12083af0772 0x18fc32d86350cd6 0x2e4313861f0c46) (w 0x9ac000844101a6 0x2dc02c89b90542 0x3ec20f80030eda 0x15e160814d0ea6)))))) (q (q (q (q (q (w 0xcc417186310639 0x26e402b80a18666 0x107c001826b00b2 0xb040a6875301f6) (w 0x139c15f844080af 0x19dc17f8a3a82ff 0x6c10386310c4e 0x255414282418c6e)) (q (w 0x15c0bf843b0762 0xa843a980f901f6 0xc13581510eda 0xb040a68059083e) (w 0x3c14f415189ce 0x3e0a880590972 0x129424f82730d4d 0x26e405b805712fe))) (q (q (w 0x1db402c841f0006 0xb040a6875301f6 0xa0c1d8824080af 0x2de1358441050a) (w 0x27e1068201013d 0x5ec04f82cf0501 0xbfc17e84f70cee 0x25fc51d83c907ae)) (q (w 0x196c3b6826b094a 0x187c31a805b053e 0x34406980b90c4e 0x1d4c07d8057016e) (w 0x544007876d0542 0x16420f80030002 0x8b2007c2c1029a 0x15e13582f902fa)))) (q (q (q (w 0x15c14f82b30265 0x16c19b83b5075a 0x12f425f82e30746 0xcac02c80010972) (w 0x18b405c80d1087a 0x187c31a86270cb6 0x10fc065800301a6 0x534160841f001e)) (q (w 0x9c413b829e8003 0x293c07c81d1018a 0x43b682a10ea6 0x10fc06880b90d42) (w 0xc135800f087a 0xb040a68059083e 0x15d42964001858a 0x7ec3ea8274801f))) (q (q (w 0x1660bc87e280af 0x28a202dc41b0a05 0x8e40b6409f89aa 0x1a4030800c816f) (w 0x5364b3851c8267 0x15e174882100ad 0x5462ae83430a3d 0x52a0bec26b1265)) (q (w 0x159c297414b8216 0x7460e3829c82ff 0x1d3a100c97f0879 0xc34151420d8002) (w 0x83615b820c845b 0x562120c4830a01 0x19b44e042738272 0x9de2d288d684eb))))) (q (q (q (q (w 0x11020bfc35f02fd 0xa4e142856b0036 0xa0c14282d9035d 0x96c12981fa852b) (w 0x96e1bc853484a7 0x57a101c2f30405 0x81c42b429f85a2 0x297215dc2bb0543)) (q (w 0x12242f042bf834a 0x20da160c5cf0a9e 0x25b411f42c587f2 0xb3e2b9852e858f) (w 0x148218ec0fd08ad 0x14c219ec34b0382 0x15f42964047808e 0xd7606887a28697))) (q (q (w 0xd2a167c36d059d 0xd2e2e981fb0fc2 0x23721b2c2591039 0x15cc47b437d80d6) (w 0xe7e11b858c8713 0x1dc20bfc1c702fd 0x434096430b8616 0xebe2a088e08743)) (q (w 0x19221dac2bf0501 0x76411643b784da 0xee603e83c4845b 0x7a2116c5db0459) (w 0x90c12d43c980a6 0x263a1e9c099012a 0x11b411043d589ae 0x5462a981508443)))) (q (q (q (w 0x2422167c54b059d 0x185c12043d78b82 0xcf62e4833c8483 0x21fa1c4c54b0711) (w 0x17644614205840a 0xff629d81e487f7 0x8721e9c23d07a5 0xc1c2bc421d8306)) (q (w 0x926002824887ff 0xffa126c1230499 0x16dc15143ff8c26 0x18c1cc44838b56) (w 0x51441c83388923 0x125609c816a8673 0x4b2251c23b000d 0x2dc18944ab80ca))) (q (q (w 0x12b636f8706816f 0x1b7c25685390e15 0x12fe18c87e4895b 0x1ec4024817f0bfd) (w 0x1004495417f8972 0x13061d685188803 0xd2e46787d30695 0x159c15182f10bfd)) (q (w 0x3e4298852f0b76 0x176c3d8845706be 0xc0f144f38972 0x13ea27fc2f904d6) (w 0x942234407880e 0x22721a9c3530ffe 0x24c0b64501848e 0x14242a287ac8a0f))))))) (q (q (q (q (q (q (w 0x5b41ee80b08a1b 0x8e40fd45138126 0x7542ed86e88473 0x14bc3ac87f08a2b) (w 0xc142fb82f10ace 0x176c25c84f30b2a 0xb5416e867a89e7 0xb5c16f867a8a33)) (q (w 0x260c19a878e8a3f 0x9bc05e4525835a 0xb6417282868aa3 0x12e4182817e85cb) (w 0xa7401c845a82ff 0x93c0f5445b81fa 0x15ae1a683a88aab 0xc7a279c1d509e5))) (q (q (w 0x6844ac431f8c46 0xbd444d456f834e 0x15ba2bac3270646 0x7c055456f84d6) (w 0x19da1acc3590046 0x115a2bcc2810342 0x190406b457d884a 0x109c4e9458b8c3e)) (q (w 0x286c21384568b57 0x14c0f345d78b16 0xbfc0e487c48bc3 0x20441f484fa8bc7) (w 0xd3c01184130752 0x11ec224842b088e 0x17a600f83a08827 0x19f22f5c08f0155)))) (q (q (q (w 0x54c2d582c30456 0xafc21380fb02de 0x1e8c103826b0a66 0x3f442d42c38f16) (w 0xb0e13582c3084f 0x69c364880d050d 0x31c066862c8c03 0x9ac4ed451f8a3e)) (q (w 0x186606689828c2b 0xcee143826f0675 0x144c0b387a902d9 0x14f40f545138122) (w 0x7442984625834e 0x131e263883083a3 0x1c3a298c3070aed 0x1fea31ac58b1492))) (q (q (w 0x14644d846379372 0xfd425484f88a33 0x146645085188c73 0x229a2aac0550aa9) (w 0x10b446e463b85ea 0x11fc4e38449025a 0x1242216c9c70296 0xbf41da449188fe)) (q (w 0xed613584270b56 0xa042138881057d 0xafe13585ab076a 0xed6183818d0651) (w 0x111231ec5ab0b15 0x57a31fc34708fe 0x12ba321c865109a 0xcec36444af9346))))) (q (q (q (q (w 0x13da19dc1a713b6 0xc9a326c4b912ee 0x17da327c2dd0496 0x165418283098612) (w 0x115c01b89ce8ca3 0x128427a465788aa 0x96428946598966 0x1496066852484b3)) (q (w 0x19ca32ec0fb13f9 0x114c0e8466185e6 0x1a7c33741d186be 0xef41dd851a88a7) (w 0x199e17c817e8ccb 0x1f9a10dc0ed0435 0x2d42c546698856 0x26d428f89da8cdb))) (q (q (w 0x5dc0bc86ea8cdf 0x179c17e85fa8ceb 0x19cc16982808cff 0x73c4cf866b035a) (w 0x54c14d80fd03ea 0x25f2340c26b0f8a 0x15243da4683822a 0x2354458427784ee)) (q (w 0x1a260bc87d88d0b 0x2102346c4b10bfd 0x231c006468f8ae6 0x1a563d7843e8d27) (w 0x1d1a34bc1c913cd 0x132427d46998c2e 0x111c10d84448d3b 0x101e26984068437)))) (q (q (q (w 0x14b4295804b03b5 0x1a8619984408d3f 0x7a2351c17313f1 0x14d2354c1cb10d2) (w 0x64c47546af8b72 0xdd44a546b1899e 0x12c00346b38af6 0x16f4224404b8bfa)) (q (w 0x18f42eb45a98b52 0x9e408d80c28baf 0x18742c840c38862 0x148213cc54d11a6) (w 0x22cc3a845218a86 0x11d448986928b23 0x18f61b785d9126a 0x82230bc617121d))) (q (q (w 0x34c32342098762 0x25a21d8c26b0196 0x5b42ea83e507d6 0x1ad60658a0e8d27) (w 0x1ade0658423087d 0x1ae6238810f0f31 0x8fa35dc4e108cd 0x208a35ec5cf0a9e)) (q (w 0x1afe10f8523042e 0x252a360c47b088d 0x16cc2f685ef0696 0x184441885710a9a) (w 0x184423d89708697 0x17e02f85ea8bdf 0x9d612482750b55 0x1a3a2f5c4b70d49)))))) (q (q (q (w 0xf9c22e468f86ea 0x117a22ec5d90a56 0x8fa1f3c3e307ce 0xb2c0af4047808e) (w 0x131449e42cb82b2 0x17042848520898b 0x1b0607486c08a43 0x1eac28982370099)) (q (w 0x3145234513811e 0x24c43a5812d0dfe 0x26cc00686e500d6 0x12140008741068a) (w 0xd16086818f082e 0x1214258818f09f5 0x27644f446c3882e 0x1d4c1af803714a6))) (q (w 0x24d43a0841f08aa 0x1b1636586e5001a 0x41a284cf0e81 0x14ec362874a868b) (w 0x1c343618291068a 0x163e308858e868b 0x4b2361c34d088d 0x6c581ca)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,391858251249393671),(3,17114636454),(7,1108013066850001062),(9,1581096),(10,17114636327),(23,1031432079291039913),(29,98967322140813),(30,8191327264454791561351),(34,8191336262859966857351),(35,74357498213472275128451223),(36,572008833883758630),(37,17114636423),(38,7305658333200229924999),(43,77075699505501599375196305),(44,436899746289295377),(45,1153045214161797265),(47,7674750846158937096327),(51,7969916788280344584325),(58,3837314620635906121735),(70,83022926872630),(78,468426593351049284),(79,140203706294462),(80,2576076494256297981464139840765958),(87,7674624745369370738828),(91,628940642424331268322118254734),(92,15089828512194930057237),(93,123708548612265),(97,968374535534575763),(106,1099004218327802025),(111,118209647976595),(113,118761551470739),(127,3837314625581896466439),(128,10256777048639016419346),(136,134156258156740),(140,968371786755506323),(144,7969961830873688367239),(151,125907236135081),(153,11342594185),(158,1842007985816510510),(160,238715522013962260),(161,9371648620262064889941),(162,12819292332),(163,59243416400319521383055493),(164,123708548628649),(165,1237124),(166,4949482416688578056022604863799428),(168,125907840344228),(169,47832917008403),(183,47832447107091),(186,119860458823823),(190,571992890495377430),(191,8559861260686060929079),(192,17113579559),(209,1499176),(226,1049447026616762533),(232,609136625364300954857340592178),(239,125907236200617),(240,8301940149613870891156),(241,2028401911310838193864330094723078),(246,100067437764742),(248,442408),(249,1819489987679658030),(250,454899300049502253),(251,391858252457369607),(256,15052980060045596803140),(257,1819489987813892140),(258,490934144717955118),(260,468425493705203782),(261,13429698115552707969092),(262,92915712581717),(265,1324092927747874822),(266,1153052362061512877),(269,604184865318384903032535417000),(270,999885439275024532),(271,1067448230181314708),(272,122060220833975),(276,201218077605937),(278,100617260753046),(282,1482816),(284,105015844151468),(287,74357498213472275128451206),(288,1121520017173192864),(292,1324106122894049299),(294,8560194581488607092818),(296,140204511576239),(297,102266461036689),(300,5152286701149666038394332898271368),(301,609138438753566370586359545990),(312,10805313564),(313,986376289861664908),(314,3579060205252367417363),(315,17114800344),(316,74962108688230478366769321),(329,2028451434957481429006239620284422),(330,722987208486467894123423760388),(335,720662261975318589),(336,2361457992901016723484),(349,2361467001749538906140),(350,33539064520742),(351,38386863152496490314113065),(352,140754200461513),(353,38386604767472320273260564),(354,3837359656632179826705),(355,4990064567963125765912518083281030),(357,58035080944075843199729804),(359,13893181606),(368,426024),(369,27203967239142594794635270),(370,292763115857379348),(371,106115557081245),(372,103915996954781),(374,136905171468514),(375,1148553160883421371),(385,17114341553),(386,69825297276990),(388,13503588686184586002495),(389,17114325164),(393,628940642424331266672850813070),(398,423386199232012295),(399,257507850182719048199786512388),(412,67102135271650004267352209),(413,2109620688057955812204622354128902),(414,8560320698774204096645),(416,8560262144832491298952),(418,557133772953121761061887287349),(421,140202833854633),(425,8560320698775210991749),(428,564563529583925776382690467982),(430,382838957366747165),(434,936844940499099784),(440,70125667499474967975755911),(446,13490077833),(452,135255098515657),(463,8781713156155114905767),(464,972878135564599432),(465,224306412503116),(471,134156258156708),(472,25995041347460474903633926),(473,2109620692289712716710386317246500),(474,1153061705292939440),(475,27203708975707367282163756),(476,8707800064226497896593),(484,3837251556495415623687),(489,9076816015442052505743),(490,1148538315932745878),(491,140754200338648),(499,1076479072627450006),(509,8560289167529297100950),(510,4464566955791106752548),(511,1148553159809441949),(512,1013428677307343008),(515,1013428677307007121),(517,123709689569481),(521,73752776990680240448741509),(531,391843407506776071),(534,1098995420556951700),(547,118761551593620),(551,1130537661385842836),(553,2679079),(557,423386197420032007),(558,70126036438865539956859078),(559,999917878962077846),(562,959382182841196677),(564,118211795820694),(577,1130507972356915350),(584,8560248631284561657991),(585,52232909922324),(586,8191340761509778399382),(587,972895731106521238),(590,1126021967331868829),(593,140203102036143),(597,7969714098256210960517),(598,1026930677478531177),(599,3431499767861163425820),(607,4538191810746502094868),(608,30226134187202777844858884),(609,4649007398023202455628),(610,9076811514592278274198),(611,1153061709118447835),(613,8302007728900203405472),(623,972895730905170070),(633,8560113501850296918103),(639,21103522889472256862695575337618964498),(640,571992889958408224),(643,8191286718314249896081),(646,125908377215140),(649,42207532655818064186526375102639046791),(650,70126036429850092552659078),(652,14905261975772418277405),(655,2250741493063529701382),(656,136904567193764),(658,3837377671029682577413),(663,130857454583974),(664,140754602811585),(665,454893802491289620),(680,3025504733163744821267),(682,3837251565841264443409),(693,1031444175731146949),(695,1764713253186938012756388855562244),(698,14905541204448148529184),(699,140754602811582),(700,119685870012375052243550249),(702,51683154124822),(708,9445804950009323200717),(709,3099179116718851145732),(711,1148545463429497008),(712,16711925886),(724,118761551454356),(725,51682885427219),(738,136905639665701),(744,9187496480434132795560),(747,28412966872730374338822148),(752,3837251552646923583495),(753,571987392802971689),(756,7969880749585170858117),(757,14942299601101434576972),(759,140202833780893),(760,74357940935341590908985522),(764,69826371149886),(766,17114636486),(768,65289853040595266313822249),(770,1153061709118554302),(772,1153061708313116862),(773,125357748035653),(778,454896551404675113),(779,136905574064344),(780,454892702778236933),(783,213856219611140),(784,436895898602283028),(785,216055242866692),(786,3726571094802407170056),(787,218254266122244),(788,136905037226180),(789,213858904293420),(790,222652312633348),(791,3318039),(792,224851335888900),(793,7748447747163028619411),(794,141571422831291403267050719721793901445126),(795,314473645684364580124059246636),(796,436891499951816733),(797,571992890763640861),(798,8560257639583797813415),(799,1099004217455689929),(801,40546078788252476667766519494666854548),(803,25994192765705135744663556),(804,3320765255823988736044),(805,3350807),(806,572010484829118496),(807,292758717542432797),(808,1648387288914878542),(809,3318043),(810,3350811),(811,28413077566735306117972040),(812,436899197472735261),(814,1787976884513071108),(816,14499433610549794291756),(817,3252517),(818,9003056068993060839629),(819,8559861260686060953655),(820,140202431127709),(822,3099179117818564100100),(823,30527332525346472761466886),(824,3350823),(825,216057927548972),(826,702640713217089569),(827,217707194990636),(828,216060075294796),(829,222105241501740),(830,224854020571180),(831,69825297080375),(832,250090184470579416713438543912),(833,118211594494135),(834,9408812373322910736582),(835,1499200),(836,436884902009708561),(838,122604070223934),(839,1108013067051655375),(840,3252549),(841,77077212323189069018562710),(842,414377898989232148),(843,17531453724441157293981700),(844,17249017952),(846,1013430327178821792),(847,74357719601438150570131624),(848,382851053202341893),(849,292763115588919313),(850,222657145061452),(851,217709342736460),(852,38387896246718663948828679),(853,27381235811),(854,27112800355),(855,1108016364378439846),(856,1153045214095024321),(857,1148545463496663247),(858,1787975784867209222),(859,50583239565331),(860,15101255878),(861,9408947481311798935702),(862,75263971104664371810599046),(863,604183958513249633633201004692),(864,123709353918621),(865,1031443076219510932),(866,7969714102104635801733),(867,1837537925454839866),(868,3837377668281373466665),(869,15101141127),(876,85766269542453),(879,1026930674324283433),(880,18135842856281025699545094),(881,8449581680390435315848),(883,12282159236),(891,6715317457704702353462),(904,524342),(916,2140065532221906542598),(927,119311306784854),(932,1148545463697850534),(937,51682885672982),(939,108313439240333),(942,123710025089228),(944,34088551882774),(946,9408852906269715611798),(947,17114521813),(948,6936791011218812985484),(949,118761551708341),(950,51682885673030),(951,67102983902946036691419280),(953,73753182891143743537709225),(954,135255031472338),(955,968384434159108228),(958,9408852905719019782279),(959,8560181054195440009278),(960,32989040255012),(961,855770251199168654),(962,972894631259349140),(963,2878016373705731522564),(965,30240126828564),(966,1098997070764351636),(968,972863841108033671),(969,8560262140434176327816),(970,47834460618772),(971,8302007697010540576904),(973,69825498669118),(975,4685909891719199383574),(976,292763116192899092),(977,32989040254996),(978,972888030498160785),(979,571992890495352870),(985,450414394603061324),(987,292763116058705949),(988,436900845800923153),(990,14647138180724011745284),(992,454914145604223049),(993,572010484829167686),(994,34088551882790),(995,3984965149814021595204),(996,3837377660034230853670),(997,571992890495377446),(998,436895898602479645),(999,69822679752751),(1000,3726683695789549985833),(1001,77380034150470326601253037),(1002,140204578291884),(1003,1108005919353659542),(1006,3837377677628094857224),(1007,201764276387884),(1011,140202431103133),(1013,436895898602676292),(1014,702614873888669716),(1015,436900846605959197),(1017,1148555359906676919),(1018,1148553160883396798),(1019,113263389155483),(1020,47834460635158),(1021,4686022485559046840364),(1022,30240126844950),(1023,8560320698775009263749),(1024,846764701413179539),(1025,9408812373322977427551),(1026,1031443076219117701),(1027,999903581619470359),(1029,117110270566547),(1031,2039860),(1033,986391683225854100),(1034,1148547662251425961),(1035,125357748330601),(1036,1153052362061488304),(1037,7674638247921580048417),(1039,136904567210150),(1043,846779545021554836),(1044,1108013066849689735),(1045,9445881518900173889726),(1047,1148553160077918374),(1048,140754603163870),(1049,9408852906269715513494),(1050,125908511408294),(1053,7674638256168252801159),(1055,4949435350481835827335046489514054),(1057,74357276726425005169819710),(1058,1153061708849987756),(1059,140754602934444),(1060,9261364533069014925476),(1063,7047444454062500708488),(1064,3136320334185749331972),(1065,53332421550148),(1066,572010485097603104),(1071,1148524020469465248),(1072,80274080784516),(1073,534854480019712092008292262036),(1077,69825296998447),(1078,490941842641748012),(1080,2361444477154332344336),(1083,247725470584791078),(1084,140754602934462),(1085,14967038078),(1089,69825297129531),(1090,17248010304),(1092,140202900906185),(1093,572024229395554336),(1094,108312969494662),(1096,140204511576254),(1100,1148553160077942950),(1101,1819489987478298665),(1103,436895898267099168),(1105,9408947493957323702462),(1106,7969961829224622252167),(1108,314465183056012789434441646124),(1111,8560262145932204253320),(1112,14631444681),(1114,77380661402830224840442054),(1115,1824027674583752780),(1116,436900846203641888),(1118,136903627808916),(1119,77078245480477032680317118),(1120,12953534641),(1122,999917878962102422),(1124,999917878961684612),(1125,7564011834922329342097),(1126,3837359659931050475552),(1127,12483698857),(1128,382841706011574301),(1132,436900846606229533),(1133,118207634522244),(1137,450660955346235410771977764998),(1138,9076770979996407218326),(1139,16712057061),(1140,3837377684775725768740),(1142,140752589668568),(1144,972894630990553221),(1148,1148545463496597705),(1149,549493036112338997),(1150,382841706145816605),(1151,972895731106496662),(1152,9408947487358911561894),(1153,8449581680390569533588),(1154,571992890830938160),(1155,9076770979996205965462),(1157,571992890830938144),(1158,292768063391268881),(1160,9187509991233014907048),(1162,1153045214162165920),(1163,71637304344289428509073540),(1164,17114800357),(1165,1153045214564909249),(1166,1013431976446238880),(1167,9445746396066468855963),(1169,125908377215157),(1170,1098997070629601427),(1171,125908377215123),(1174,972865490509791241),(1175,1071984269093052582),(1178,14430052499),(1179,7563957791726800871560),(1180,436884902144081949),(1181,14430150837),(1182,9076798003793396162710),(1186,1148518522240155798),(1187,1148517422460141725),(1188,10537312390),(1190,140203303420070),(1191,38386715538020300621275180),(1192,1842018980395655174),(1195,73752924623204367514050724),(1199,125908511432870),(1200,1013406682913554568),(1201,140203102232777),(1207,292763116192956445),(1212,114905475432480),(1214,118211594494102),(1215,1837521980522930254),(1218,1013413280788676748),(1220,1482806),(1226,436899746758762513),(1229,124808865546388),(1232,1384502),(1234,109960827248721),(1238,572017632325853246),(1242,454892702778335252),(1244,572004986935435337),(1248,1783478785128718412),(1249,8744770122914773704864),(1252,3726625148993387438100),(1253,963883583378350217),(1259,851250152923914288),(1260,3136189716049103593478),(1261,454896551270432809),(1262,572010485164728400),(1263,454910297112125460),(1265,3837359658831538552840),(1266,31435797993689342836023328),(1269,2140029502325107515398),(1270,1819524072808636460),(1273,9408965512754617917662),(1276,2398315442904628437009),(1279,1116998272919339061),(1282,2398355985748178935849),(1283,7748456756011550802067),(1284,436884902143926289),(1285,436895897461628957),(1286,91813382119477),(1288,90713400713236),(1290,110621398391121689698615342),(1299,292763115857453076),(1308,1837538475210555468),(1309,15053115172981817532478),(1312,382836208453361669),(1315,3726535066004918345748),(1316,2361457992901218123804),(1322,1581108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236a02dc19b00b5 0x1b4e46486cd823a 0xbb2090c3770241 0xffa2e6c5cd1056) (w 0x7c05943ff89c2 0xd561aa835b0786 0x16fa1eac35f07a9 0x2fc06084610932)) (q (w 0x171c2148449017f 0x1a3a060c5090bb2 0x157408844998bb2 0x47c2ee84668223) (w 0x17f402583788d1f 0x1b9630988308dab 0x110203cc0790789 0x6c60d88333002e))) (q (q (w 0x1262374c32d0fd5 0xc242fd44998a82 0x17dc1e883868613 0xda22fdc4bb07e2) (w 0xda61c3838d0066 0x1bc625d83f109e1 0x1e5a379c37711fd 0x176423046f581d2)) (q (w 0x47608e86f28dfb 0x145a08cc13b0231 0x12c448e413b840e 0x27b443583248e03) (w 0xffe2ea83fe8e07 0x13ea382c61310f1 0x1b0404241998332 0xbe450440858eae)))) (q (q (q (w 0x1c2e16682388e0f 0x2b405881950111 0x8c1e18356815b 0x1c3e15b870c8787) (w 0x84616482110471 0x8e62d285a11131 0x1d7202fc40f00bd 0xf8445f42c98802)) (q (w 0x206c27b440f86f2 0x79c3dc83830dde 0x760cf8021003a 0xea203cc34f00f1) (w 0x1a24377807909c6 0x115400e828f05a2 0x160c44284b10e8e 0x71c30885850b0e))) (q (q (w 0x15c429a86050c1a 0x14dc2f9870d01ea 0x172c2df842b083a 0x43a0401d8e62) (w 0x10cc2f840798e72 0x7041a8852281eb 0x6f44ab41c18b92 0x15ac28d43838b92)) (q (w 0xec1e2451b8b8e 0x146c48b85208b07 0x16162a185090ad6 0x1a722c3c3310f8d) (w 0x114c10945bf831e 0x18e4324436786ce 0x84c14e44538c76 0x1f3c3ef42138536))))) (q (q (q (q (w 0x8f40ed42298452 0x14bc1f685db0086 0x184c298423d8a56 0x46613d811887db) (w 0x1bd2298c5c70c7d 0x14e43ee45f188f6 0x181627186928a73 0xd9a22ec37508b9)) (q (w 0x61419c43678072 0x86e2e3821a8673 0x190a2f4c0270bd1 0x34c35040f381e6) (w 0x18fe3ab82ca8c77 0x31407c818f03c1 0xd7c19587950ff2 0x1caa05dc1490176))) (q (q (w 0x160c0a84149868a 0xa9c0a443458aba 0x52615287170176 0x9c4164c2c909f5) (w 0x139c3ca80d1090a 0xcac1a18717082e 0x12140c782c884e3 0x2ec20b8271068a)) (q (w 0x1bfc168880084e3 0x93c19281730642 0xab4377872b05f2 0x12140c781050f4a) (w 0xb26365800d01b6 0x15cc269836d0479 0xd0c088423d882e 0x1c341648720890b)))) (q (q (q (w 0x142419e81490176 0x52613880010a6e 0x429b823d0751 0x1a7a11ec0bb0a12) (w 0x9c62c6852d046e 0x168413885710ea1 0x14dc11e855d090a 0x2ec28484170002)) (q (w 0xd0c1a2423d8292 0xa942ed83890752 0x2ec2848417047a 0x18442f684c6847b) (w 0x52411e875104e3 0x1d2c29d870c8293 0x52400080bb047b 0x1f5411b852c8177))) (q (q (w 0xea20a4c5d30b66 0x85420282c98822 0x184429b857104e2 0x12b425187d4867b) (w 0x15c41a588310c12 0x3144c243458c22 0x135419e83448697 0x167a19ec0010176)) (q (w 0x6dc0a643458f66 0x53628485c903be 0x2e412480a10f29 0x107c4dc826b0ce2) (w 0x99420d883a8143 0x18437f82cb010e 0x314068818f0566 0xcb41ab8795025e)))))) (q (q (q (q (q (w 0x23ec2f283a30756 0x10d44dc80a10d56 0x142c0168009083e 0x53405d873103ba) (w 0x10d400085370012 0xcf43a880bb1342 0x14dc21a814d0e2e 0x21e00480bb0002)) (q (w 0x2e6398853f0e19 0x205c00080bb010e 0x2043c0bb0002 0xc22097c0bb102e) (w 0x28e436e83a3097a 0xf0c09b802e829b 0xb44111834b02b6 0x1cac3e584ff039e))) (q (q (w 0x1bfc062818f0a16 0x34c311866b01a2 0x53419687950196 0x1c840fb853f0142) (w 0x21c28484510a2a 0x1cc43a8841f1372 0x4bc05c82af0e2e 0x429b80bb067a)) (q (w 0x405c82b3086a 0x85c015402f8176 0x21e1dd82cb02be 0x17a050c87703c9) (w 0x384492405f80fa 0x3860b9890c8177 0xea2097c4cf09f9 0x5ac2bb8915123e)))) (q (q (q (w 0x13540c7847b0c22 0x5ce24283a8829b 0x12520dbc5a30bda 0x77e26d81cf8306) (w 0x114000845f0e81 0x394074800d0e72 0x7960b58135025a 0x15842c0835b0789)) (q (w 0x16e4303860d01aa 0x119c23a85b50b4e 0x12ba06ac7670baa 0x13e410bc4b3096e) (w 0x1d1c4d2817909ee 0x83439c85f108fe 0xeac04180d50e82 0x2541d486ef03f6))) (q (q (w 0x240478045012e 0x4dc0f2813f02da 0x5ac159872b039e 0xea41ef881481ab) (w 0x6cc015834f043e 0x836106873900fe 0x2641d480810595 0x5b410681fb0133)) (q (w 0xabc15981cf026e 0x5ac09a80d5001a 0x9260fc82ca841b 0x92404d82530165) (w 0x18141d48081010e 0x354006820d0e82 0x5ac09b813502da 0x20615782b3039e))))) (q (q (q (q (w 0xd4404d825306a9 0x241d2834f010e 0x7ec03f81b30056 0x26e14f8322810f) (w 0xea404986ef02f2 0x7ec03f872b010e 0x11ec23880788167 0x1d4417c80b30e8e)) (q (w 0x4dc0e7816d0102 0xadc3a7812d1342 0x4cc15782b30e56 0x163203cc16b026a) (w 0x14dc40b88cf0abe 0xea41f583df00f2 0xacc0e7816d010e 0x4cc15b874f055e))) (q (q (w 0x5ac09b81fb026a 0x87c467827880f3 0xac03c81e1071e 0x4dc0fd807f0366) (w 0x4cc15b82b3025a 0x26203cc16b026a 0x73c0b6807903f2 0x1d0203cc2af0566)) (q (w 0x11c439c807f805e 0xbe404d408788f6 0x20c4d080810ea2 0x7ec0e780970752) (w 0x1d1c0bc8137012a 0x4b415b874f010e 0x1bbc09982b30e56 0x4d403c800d011e)))) (q (q (q (w 0x122a040c16d02d6 0x142441a85610a36 0x20e29b874f102e 0x233c2b0840d04f1) (w 0x7ec04380810106 0x25c04a80430752 0x1d3c03c800d008a 0x5b409682b70566)) (q (w 0x4d40998137039e 0x28440f7404582d6 0x79203cc537119e 0x3140998079024e) (w 0x4dc0b681cf0086 0x39400682a90e42 0x39c38b816b026a 0x1c3c3a74043808a))) (q (q (w 0x13f2021c1dd0086 0x285435340458992 0xbe42f1845506c2 0xea41d584d50ea2) (w 0x1b5c25884c909a6 0x107c407863b0cba 0x1e625887530e1e 0x1e439c85c30c2d)) (q (w 0x1a644764079890e 0x1e6243807909ce 0x206243840b0a05 0x63c04084c90481) (w 0x63c243812e8103 0x1c8403c872a8107 0x20439882ab056a 0x1b1203cc0830e82))))))) (q (q (q (q (q (q (w 0x1a6403c408180d6 0x11d4462407989ce 0x2a43b488608107 0x10cc0828632812b) (w 0x7ec1d4800d026e 0x39c0488093011e 0xea204bc07d00f6 0x25c05884091026)) (q (w 0x256073809500fa 0x13643a089b90451 0x106420487310752 0xd94258867f0496) (w 0xc843a883050bfe 0x87417883110962 0x62c0aa807d0f06 0x122a04cc09105a2))) (q (q (w 0x17c1af8731107e 0x341d48741009a 0x4d409c84b110f6 0x5b41f783dd120a) (w 0x2ac122823702ce 0xa2c04c80a9109e 0x177c16882e90122 0x39c0a5812d09ce)) (q (w 0xa24015405f8316 0x62c1dd815f00be 0x26620483a88057 0x4e40ab82110f05) (w 0x177c15c802b0132 0x2a414883150e1a 0x572015c18b0156 0xb4420484150fee)))) (q (q (q (w 0x31407387170f46 0xae015818b0156 0x10a04dc2e902bd 0xae40ac816102c6) (w 0x177c048818b0136 0x1d3a04dc291062a 0x13ca017c079005e 0x1d1c3a780010a6e)) (q (w 0xc6437040ab805e 0x26b432b82fb0c9a 0x289c2b3849f094a 0xdc4ec852b087e) (w 0x1c5c3e1875306be 0x8f429f8509054a 0x107c2ed80ab0e1a 0x1d4425c80010a6e))) (q (q (w 0xa4401787470e9e 0x2ac33387208157 0x1d3c3a880010a6e 0x2302055c02f0e8e) (w 0xb440628329104e 0x1f3415f82c30dfe 0xacc38682ad0e2e 0x5fc17882fd031a)) (q (w 0x12e40008537083e 0x1c8401787470e9e 0x1d44055872b054e 0x2ac153861c8157) (w 0x5441d440b3805e 0x57c0ad803b0272 0x34c1688787078e 0x1c5c16182bf018a))))) (q (q (q (q (w 0xbf429f80b9047a 0x634000853702fe 0xdc2d580ab0c3a 0x2cc39087530f86) (w 0x1d1c3a884b90e1a 0x1874156874f005e 0x130201dc02f0156 0x188421e89dd019e)) (q (w 0xdc01d86ff094e 0x1c843e187530b56 0x1c3429f853b0166 0x1d4425c8001083e) (w 0xacc01787470e9e 0xde01780ab0c3a 0x3201dc0e70fd9 0x16aa055c0eb01b6))) (q (q (w 0x198c252861f1382 0x6c14a843f0cbe 0x1e5413580030a1e 0xabc39587170f16) (w 0x107c06282b31342 0x1d3c000802f0e8e 0xdfc14940b383ba 0x107c3c587950a1e)) (q (w 0xb2a06ac26b0002 0x5e41d486ef00fa 0x77c021832709c6 0x6bc17881fd03fe) (w 0x9ac39581dd03c6 0x187c32f81830e2e 0x80c506894c8087 0x36e135853703ea)))) (q (q (q (w 0x10e38b827f0085 0x80c3e281c70e91 0x1d2c021878105b2 0x354069862d01b6) (w 0x1d4c2d5835f01f2 0xdc000853708aa 0x1bfc20f80030166 0xbc3a3874f11a2)) (q (w 0x1c5c13582b30e56 0x23ea06ac9a1055e 0x1b1c21e83370d5a 0xb4c316897f0746) (w 0x1e0406580d312a2 0x93439840db8f16 0x10f437480430656 0x18c44bf83a3087e))) (q (q (w 0x1bfc05980010a6e 0x12cc06d826b11a2 0x1c5c00180d5096e 0x2684159872b055e) (w 0x1d1c3a780370be6 0x1e52021c41f005e 0x9d2059c0d30036 0x54c3fc83670dd2)) (q (w 0x3ee20f80fb02de 0x10c318850f0401 0x12cc06d80b301f6 0x1c5c00180d5096e) (w 0xacc4d082af0e56 0x40178747083e 0x77401b85f30e9e 0x9443f9869e8007)))))) (q (q (q (q (q (w 0xd7c22a84b1036e 0x15c428485fd11f2 0xc11e80b90ba6 0x1d3c0008537006e) (w 0xde411f4003883e 0x10e1ab8009006f 0xad439582d90405 0x2ce069862d0f02)) (q (w 0x34e13580cb0509 0x1d1c25884b90b21 0x26b206ac003005e 0x253429787510ace) (w 0xbc3a3876d06be 0xa5c06a80030a92 0xbe06a8753038e 0xa1413580b30531))) (q (q (w 0xc7400180d3005e 0x1c5c06a826b083e 0x15fc1608042805f 0xebc29085730782) (w 0x69c3a588e70a12 0x1524017819f0b8a 0x10d422887170b9e 0xbe148870d0006)) (q (w 0xa01dc0c50075 0x1732017c02f0562 0x1c82021c60f0ae2 0xc01780b38556) (w 0xbc0ee870e805f 0x26944ca40038006 0x278c10b402f8dde 0x5e4069c4f709f2)))) (q (q (q (w 0x2e439886ef134a 0x1e0428f878a81ab 0x17602e800c81b7 0x1a3c02340fb80ca) (w 0x10bc2ec84d908ce 0x10ac0128902820b 0x100c1b983a9001a 0x249c1be839b072e)) (q (w 0x12141a3850d08fe 0x2e400187390b8e 0xe52012c537047a 0x4141d48343081a) (w 0x257c1b7823f007e 0x14dc28485d90932 0x2e411e80250e82 0x103423a8390820b))) (q (q (w 0x10bc34141338686 0x126408281330752 0x2e4012874106de 0x3ea012c537047a) (w 0x2e60c7812d01c6 0xbc417c814d0ea1 0x4160de828e81c7 0xac43a780870171)) (q (w 0x41404240b981de 0x7c0af80f30b7a 0xb4437f86c110c6 0x1bbc127832101c2) (w 0x262409680e30172 0xabc38682ad0e56 0x1d3c04385cb01de 0x3ca00fc18f0562))))) (q (q (q (q (w 0x17bc402875113ae 0xab439582af1312 0xac43a780870b96 0x15c404f4085831e) (w 0x38417882f90ea2 0x262412780850dfe 0x52c38682ad0e56 0x1bba042c2af003e)) (q (w 0x7c0a580850826 0x7e0c785cb01de 0x3bc00f818f0859 0x20ba00fc7470b96) (w 0x238c14d82f1081e 0x16c413485b70b76 0x8c162828f0dde 0x172c077832b0052))) (q (q (w 0x48c0858025054a 0x1d043cf87510296 0x1cc407c8989021e 0x7c156872b0e1a) (w 0x11a042c2b10e9e 0x6ec1af830b003a 0x10742dc828f08b2 0x112c2d785b50b7a)) (q (w 0xa942e580ef010a 0x1d043cf87510296 0xabc07c8989021e 0x7600f82ad0e56) (w 0x11641d4835f1201 0x174c20e85b90856 0xd3c01188e30ed6 0xb4434486ef088e)))) (q (q (q (w 0x1d043cf8751003a 0x42c091814b021e 0x262415280ef01f2 0xab439582af0e1a) (w 0x172c492401d803e 0x123c0a784ae8047 0x13e405289e3079e 0x93c34484f70716)) (q (w 0x3ec37789a502f2 0x74096804f0046 0x1c3407784350e62 0x9400f82ad0e56) (w 0x7615782b10e9e 0x3bc096802306f9 0x22c41c94023803a 0x1074215845906be))) (q (q (w 0x43c1a484650e82 0x8c07c81230296 0x12a42f5401d803a 0x8e27c84f7091e) (w 0xfcc042c6590c91 0x146417b802307ee 0xc9c16e82d51412 0x93c37f8171003e)) (q (w 0x1cac0c182af0e1a 0x740c586ef031a 0x24ec3a0401d9312 0xfc4042401d803a) (w 0xc9416a8023048e 0x24e432785190c72 0x26c015408582ee 0x7140bf402b804a)))))))) (q (q (q (q (q (q (q (w 0xa3c185844d0ea2 0x1ec04b805f02da 0x21437f802b00ee 0x172c0778a090dde) (w 0x94094812b024a 0x11b43a089890e56 0x11fc398801f055a 0x12043a782af0e1a)) (q (w 0x21e2d885af003a 0x21c17c85d30ea1 0x21e156872b1312 0xea416280930ddd) (w 0xff204dc3ab065e 0x16ac31682970352 0x109425981f708ae 0xfc41b083d8813f))) (q (q (w 0x26c04f8649096e 0x15c434f85410e96 0x1d44012870d0ada 0x1d3c33e86dd0116) (w 0x17b42d982f305ee 0x22443ea81fd0406 0x1cac17c875105e2 0x15c40ed825a8117)) (q (w 0x93c377808f0126 0x22442d983d30116 0xbc417c816d0ea2 0x1c3439887410e56) (w 0x8ec1ed804c8117 0x7ec1d4800d015a 0xb3409c81350e16 0x1ec04b816902da)))) (q (q (q (w 0x1bfc015807d00ee 0x22c50480850dde 0x49415280ef010e 0x262439581290256) (w 0x7c156846d0e82 0xabc386847f0e62 0x21e00e84810e9e 0x144a045c16502b5)) (q (w 0xea400681fb09c6 0x1e0c24d8135026e 0x1ec04b805f0116 0x1bfc015807d00ee) (w 0x3bc50480850dde 0x4a4095812509ce 0x1d044c4872b004a 0x1cc400f82ad08da))) (q (q (w 0x1d3c157870d08fe 0x216043801d0902 0x192203ec07d0055 0x193c27a83f10942) (w 0x8e0bb85190046 0x1f4377805501a9 0xea41d580230dfe 0xbcc3a884e309b6)) (q (w 0x12c404282f905ee 0x4ac395870d010e 0x262415682af024a 0x1d3c00f80ef086a) (w 0x1d0423f87310902 0x19da00ec01d08da 0x37c07d401f8f7a 0xc08787408047))))) (q (q (q (q (w 0xb8a03ec01d0e72 0x110c21f84210846 0x11c426786d2810b 0x22e5048747010f) (w 0x1240e383770099 0x13617c80030e82 0xefc044805f0129 0xc4c05880a903f2)) (q (w 0x134258808f016e 0x3ec15281130e8e 0x2417c808b0dde 0x1d04157870d004a) (w 0x2c00e87390006 0x1d444c482ad0e56 0xc3a08009010e 0x1aba005c01d0e72))) (q (q (w 0x159c24b85d906de 0x13602485ff038e 0x1f402684b11189 0x1ce4001874108ea) (w 0x702026c2f9003a 0x13c29c874b0aba 0x3ac2dc83a9025a 0x23241ba8461127a)) (q (w 0x1d0422f835f0bb2 0x17e00e87390006 0x13c29c85410e95 0x14b4284874a810f) (w 0x17642b380870a72 0x21e02780030e82 0xd7c29a85b908c5 0x159c2ec812d010e)))) (q (q (q (w 0x12c402485ff038e 0x2ac001874100be 0xbe400e87390016 0x1263a8804d0e62) (w 0x12ec280864f08a5 0xaa02fc8d902ee 0x37c00680fb00ee 0x1e6c377805f0dfe)) (q (w 0x12423887470e0e 0x2c05580030e82 0x7439c82af0e1a 0x1d44026873105f2) (w 0x1ce40018741021e 0x2e4c48235003a 0x1bfc20e880311b1 0x1d0407381270076))) (q (q (w 0x1cac00e87390006 0x1a5c0f34049855a 0x6c406480cf070a 0x198c210849310a6) (w 0x81433b86a50b0e 0x146416a83f1048e 0x13e444f83250c9e 0x236425381771272)) (q (w 0x25c185816c809b 0xabc015807700f6 0xc3a0887b0016 0x2c2f9801d0e72) (w 0x12450486ef0057 0xab4395804d0dfe 0x1c34012800b1312 0x9f400e8739055e)))))) (q (q (q (q (q (w 0x1bbc02686ff0046 0x9f4156872b1412 0x262438680030e82 0x7439c82af004a) (w 0x1ce40018741021e 0xf541c34023803a 0xeac1fa832d0752 0x1a026c0030e82)) (q (w 0x17e047809103b6 0x182c1c580550dde 0x1c3404e83cf0796 0x2c4c4829106f6) (w 0x43c0b682af004a 0x7439c80030e82 0x12c43a3802305e2 0x5dc01586fe810f))) (q (q (w 0x15437782ad0e56 0x43c157870d009e 0x7439c80030e82 0x1bfc0bb82348057) (w 0x18341c18243128e 0xd7c23385b50b72 0x175427c802b0716 0xabc012800b1312)) (q (w 0xc3a0810f02da 0x8c178801d0e72 0x22402f89a48113 0xea401d832b0c16) (w 0x1234210849f10a6 0x5b402680870986 0x17cc258810f0c0a 0xa441bd80030e82)))) (q (q (q (w 0xabc012800b1312 0x8c178801d0e72 0x1c3a5403b8e8e 0x23c0ed87c1009b) (w 0x5b41bd89a50122 0x21ec01182f1021e 0x1ce400187410be6 0x262414882af003a)) (q (w 0x15c37f405f8016 0x14e40264057894e 0xac20e846706be 0x76c02b84f500be) (w 0x269404780910156 0x2624148837b0baa 0xbc4087816d055e 0x2c2f9887b0046))) (q (q (w 0x7439c80030e82 0xe0c1218946809b 0x119c2da85b90c1a 0xe2c195860b06be) (w 0x73c01583a9071a 0x13c425386ff01ce 0x18140b6804d09ee 0x17542f9887b021e)) (q (w 0x26241bd80030e82 0x1ce415780250016 0xec01182f1003a 0x24d41be40238e8e) (w 0x11d403e8049025a 0x1d043a380230e62 0x2c00e87390006 0x42421887648047))))) (q (q (q (q (w 0x2ac096402588e2 0x941be84710efa 0xc3a0800b0046 0xae03e801d0e72) (w 0x16d426683e713e5 0x1754238807d0eca 0xc3a0800b0046 0x1d2a01dc01d0e72)) (q (w 0x3ec03985390382 0xabc096803d009e 0x16e40158731004a 0x270c419835f0eca) (w 0x1f4262803b0752 0x11c400584cd0baa 0x7439c80030e82 0xa3429140258046))) (q (q (w 0x277c220874b0656 0xac3988025018a 0x1d942dc841d0b4e 0x131401d83a91386) (w 0x2c26685d500fa 0x1ce4001874108e2 0x1d3a005c023003a 0x2e00580238562)) (q (w 0x1fbc01784b10105 0x60c0c586ff094e 0x5c40018741021e 0x7600e87390016) (w 0x2c00e818f0e8d 0x253c32581008017 0x167421084230746 0x9630d86b0803b)))) (q (q (q (w 0x111a015c3070e09 0x20a411f402f869e 0x12dc45c403b9396 0x1a9436d8308807b) (w 0x1362e383ae8093 0x12aa02bc07b015d 0xbdc315405f81ca 0x1f62ae858c80e7)) (q (w 0x253a043c42f0fcd 0xc142fb82df079a 0x165421083ad0f46 0x13c406887cd0886) (w 0x7240504089894e 0x25625387388117 0x25e096806d0571 0xea204dc45b0bad))) (q (q (w 0x3e43b0409d89a6 0x2860018738813f 0x132424e40a58e82 0x5ac1f481668153) (w 0x2b60fc85648157 0xc02057c4790f09 0xb9c41340b78d16 0x2e60c382571182)) (q (w 0x1bca05bc673016d 0x15d2023c377008e 0xea2064c50103e6 0x1e43a340cf81ea) (w 0x3562dc849680f3 0x7b40ed80ad0b19 0x37e35280c8815b 0x1af401f85810731))))))) (q (q (q (q (q (q (w 0x14240598291103e 0x4b402f805c81c3 0x17e259857c80bb 0x170c214846b0889) (w 0xbe01783a881c7 0x18b2073c2250d01 0x7d410180fd002e 0xa740b782810506)) (q (w 0xec2075c26b0f8a 0x1f2c14280ef806a 0x3ce13582f902fa 0x9ac14d80ef0531) (w 0x3e40e383fa81df 0x232207ac17d0f96 0x109c33740fd8d1a 0x4160d3826b0116))) (q (q (w 0x15cc163803b0f21 0x2cc14885cf05da 0x2b201dc549056e 0x100c1b682cf0922) (w 0x43c26f40ad8ae6 0x42e15a872a8213 0x11742b580bf0019 0x38c45e8353008e)) (q (w 0x173c2ef873f0852 0x170415b80b30522 0x112205fc5430a12 0x10c3a840e38856) (w 0x42c05982f105f2 0x3542e840438a92 0x356059829108e6 0x1d2a091c9190e95)))) (q (q (q (w 0x2fa092c57311ce 0x2fe3a5873908a2 0x1d4417c89ad0e69 0x239c2b3810b0246) (w 0x1612093c0b300f2 0x241d481270562 0xa442e780bf006e 0x142409282b70166)) (q (w 0x292004c74b0a86 0x3f2004c009086a 0xbe408883510d9a 0x42c09187510166) (w 0x11dc47385670b82 0x4943a580090752 0x3841f181728013 0xadc2e088e707ae))) (q (q (w 0x24244874b0a9e 0xbe44d687408013 0x159c08581230ea2 0x2cc3a5807911ce) (w 0x1e624080a4806f 0xa444680c106ad 0x11c2bf851d0c52 0x11dc488842f07ae)) (q (w 0x14242a188e7006e 0x241d3874b0b82 0xadc05982910b9e 0x14f447487388013) (w 0x1124014c1a70e62 0xde2d285b90a0a 0x1e32014c5f90051 0xbb42b380290b86))))) (q (q (q (q (w 0x9dc3a88549006e 0xadc38680090086 0x3a44e487388053 0xa401bc731018a) (w 0x69c135896f0dfe 0x1c342ef80230e2e 0x2cc15b810b0012 0x10e2dc84488053)) (q (w 0xa405285c30076 0x42c4b786ff006e 0x1c5c0d380b304d6 0x1c3400485df0046) (w 0x123c2574029856e 0x11dc03c403789ee 0x2b41d440298052 0x1bfc07480e30f0a))) (q (q (w 0x142c085829112de 0xa42a7847d0b86 0x1c5c0d380b304d6 0x1c3400485df0046) (w 0x43c06a4009856e 0x2401482b7014a 0x8e0c9812e8013 0x1ca014c27b019d)) (q (w 0x3a43c2403b85e6 0x1ce2718506808f 0x1e61b584750211 0x122056c54b125d) (w 0x86a024c3f109d2 0x2112059c47f068e 0x62c25540bf89c2 0xb941db82828183)))) (q (q (q (w 0x33e1918327044e 0x11a206ac5a31091 0x9f407b40e18226 0x3f613e81c281ef) (w 0x18fa084c9230e2d 0x2c38b410b84fa 0x25e13e80968017 0x51a059c27d0165)) (q (w 0x11bc457411181ca 0x49609a800c8247 0x17542f684d70c05 0x11d4089812c824f) (w 0x8cc3e2411380c6 0x185439e412b845e 0xea416888190a82 0xc0c2b884db10be))) (q (q (w 0xfb418386130e0a 0x63452a82b30e12 0x4bc153871e825f 0x11fc371412f8e4a) (w 0x2ca099c92706fa 0xf6c1d440b38aa6 0x155c3b98397077a 0x16e423f83470b8e)) (q (w 0x4cc493837d0856 0x2ce29881090166 0x228a084c42b0751 0x51e27181338b5a) (w 0x1e02019c0330c61 0x34434a414d83fe 0x10c408d8466829f 0xd43b0411b8bba)))))) (q (q (q (q (q (w 0x1ad404240358f8a 0x4ee107813a82a3 0x1a6c2c9804906d1 0x129443686790a22) (w 0x156c35a86ce8093 0x164c1c3851106c6 0x129402485fb07e2 0x55629f83c88093)) (q (w 0x1d8433582f70cc1 0x9ac00280b50426 0x2d62ea80be800b 0xe341c380110065) (w 0xce04a86fe8023 0xe4a04ac6f70e39 0x98c38640bf881a 0x57641a86de82b3))) (q (q (w 0x32030c0610e19 0x16cc372415f926a 0x1f120b1c4dd0d66 0x92c33e40e781ce) (w 0x4f4191832705ea 0x5c336413d8a02 0x5b63b0803502d3 0x8a0b3c08f02cd)) (q (w 0x156438640238c36 0xc8c13f844082df 0x1b4410185170416 0x227c46686a510da) (w 0x9ac0fa833110a6 0x175408786ba82e7 0x45e08b8a068327 0x101a017c0f1005d)))) (q (q (q (w 0x19408840f18322 0x1760ca805c80cb 0x1c32088c1a50add 0x151c386419184ba) (w 0x6a62a6870c834b 0x1c320d7c2650e19 0x1b438641b184aa 0x1c6038870c80db)) (q (w 0x1c32034c0690e19 0x75c38641b383a6 0x6ee0ea870c836f 0x1c320dac1b50e19) (w 0x7740ed41b98372 0x3f60ee80fc837b 0xe5a0e0c1dd13fd 0x6f20e1c47500e2))) (q (q (w 0x167407f41bd8476 0x48a0e2c2810676 0x18143b74123882e 0x47e08f8945061e) (w 0x72618784831121 0x9842b084150b19 0xdd409483a9023e 0x118434785290a4e)) (q (w 0x16d42db85ed0faa 0xc3c0e481d91122 0x6c40fd411f8bb6 0x70403841298322) (w 0x8407e4191825a 0x8629183c50432 0x14ba07ec431022d 0x14b208bc373036e))))) (q (q (q (q (w 0x15c42e982390086 0x14240dc87fe8087 0x39c0f141b1834a 0x281401a832102a6) (w 0x1e2a073c2f704d6 0x21c200cc01b0032 0x1a5c3e481e700a2 0xb7c16b80db018e)) (q (w 0x18540d389b50116 0x45a00dc26b0c32 0xaa028c16f0ae2 0x6cc007402b90f6) (w 0x1b640a7400f8352 0x11ec02d408b8dfe 0x36e2a0858880b7 0x15c42c782150291))) (q (q (w 0x6fc1a880d4822f 0x11ec48d40d58ac6 0x2454022809c8293 0x1160ce847b0292) (w 0x2760da855f0099 0x18603080690019 0x1a6065843b0021 0x62c0ef80730751)) (q (w 0x5260bb865880e7 0x1acc1ba85b90325 0x5ac06a8124829f 0x77c0c187d50752) (w 0xbc443d86ff1122 0x1ff43e288fd01f2 0x12c06ac5f30e42 0x174c284800f0932)))) (q (q (q (w 0x49600381bb038e 0x6bc49b80870751 0x5e4377814f00da 0x205c37f817302e2) (w 0x23f43a587310e8e 0x4940d481a30e42 0x1a1431e40878e56 0x15c405681a908ea)) (q (w 0x21c44485b906de 0x1acc1644087814a 0x133441885b3022e 0x21c03f82710c22) (w 0x58c1d4407f8352 0x2942b88613024e 0x184c2b881a91032 0x1fe170807f02b2))) (q (q (w 0x1902043c5d31169 0x5c06b816d0076 0x1fe03f87388077 0x211c04381290fa5) (w 0x15c42e984d505de 0x21e30882710352 0x1cc2056c10f0181 0x35e03f80c18a7e)) (q (w 0x49603f853b0e95 0x21ec3908115023d 0x49208fc0a50be6 0x1f206bc0d712c6) (w 0x15741cf407d8cca 0xea42d1866501aa 0x126402580070a82 0x1fd44488133002a))))))))) (q (q (q (q (q (q (q (w 0x17cc2b8887b0e96 0x175408f829105e2 0x7d4065869681ab 0x9ac52085330f92) (w 0x47c179807f01aa 0x35605280d70016 0xd7437f83ff0e55 0xed2092c003025e)) (q (w 0xb4405a872b04be 0x4bc2f98885024a 0x2c08f80d50006 0x3bc4da81808007) (w 0x4005826b0f8a 0xe08f800300fe 0xb8a05ac30f0e41 0x12c0de40d580a6))) (q (q (w 0xac3954007800e 0xae000812f0be6 0xe05280d70005 0xa44025c5df0381) (w 0x168c03e4125862a 0x21ec3fa88910752 0x150428480070932 0xc122807f0be6)) (q (w 0x47c14885710ba6 0x14cc18b80ee80fb 0x1f43a5800b0c2a 0x1fc08f80010006) (w 0x292001c02b014a 0x1ca001c00301ae 0xc39c402b821a 0x1ce0d381c48007)))) (q (q (q (w 0x184413880db0751 0x1d9c001407d8ae2 0xde01b84f88007 0x2244099800f0fa9) (w 0x3b4006407f8ae2 0x36e0ca893681af 0x3b60b780710681 0x1d4208fc1430e75)) (q (w 0x1c0c45441278006 0x165c18441298d4a 0xb6419381ff0502 0xfc435286db0252) (w 0x4a644f885509ee 0x4be3c582a10f45 0x61406d81750161 0x6bc49b80990163))) (q (q (w 0x18609a80608133 0x36e17f812b0bfd 0xd12030c06102d5 0x4419683310872) (w 0x4c395401184d6 0x110c00c86228257 0xd408080ef0c8a 0x4ba00cc6b704d6)) (q (w 0x406275867f01b6 0x4ce2fb84bf0bfd 0x4ca00ec32d0039 0x1f3c117832509d6) (w 0x1e8c10382d313d6 0xd400c80ef01e6 0x114409382f90f96 0x1ce4009872b03e2))))) (q (q (q (q (w 0xf3c11886488033 0xb4c16c838b0926 0x1ee444f80a304fe 0x28242aa805507f2) (w 0x28e0bc824f0d12 0x12ec275813d12fd 0xfd427680de81e7 0x3541c540df896a)) (q (w 0x28c37740d5870e 0x40c05e40a38032 0x8bc2cb815505c6 0xc2432883690c92) (w 0x1a6c0988a270266 0x192c03486db1136 0x25fc35286790caa 0x13bc44184a5093e))) (q (q (w 0x154205ec0f30252 0x194c31381030262 0xccc21b80530c5e 0xe1c1c5867b0cee) (w 0x289c09983d10ad2 0xc6435a85788207 0x28ec1b1859705f6 0x10ec03483870bf6)) (q (w 0x220c27780bd0206 0x127c25280f30252 0x79c0cf806480d3 0xe040168039001a) (w 0x107421e832b05c6 0x3541af84670236 0x177425884b501be 0x684454402d822a)))) (q (q (q (w 0x55402981cb03d6 0x1a94353889b02a2 0x6840f540399106 0x214c3fd831b070a) (w 0xfd401c85e50f36 0x1bc4016812909e2 0x6405180690d6e 0x1c84093813f08a2)) (q (w 0x12409d86c8805b 0xe624f83311392 0xb6398802d0e21 0x1be2024c4a700d1) (w 0x2540248065854e 0x64001811f094e 0x22a024c02d08a2 0x1922034c049005a))) (q (q (w 0xcb416b80530d52 0x110c34a80850b2a 0x19406881410f9a 0x8cc05b4065896a) (w 0x165418282d70bee 0x3440a087cd0d2a 0x1bc403282a70df2 0x1d4402480690e42)) (q (w 0x1cc40018019005a 0x12600c8125005b 0x222c01a88510689 0x4bc08085e705fa) (w 0x129424f8a4104d6 0x7342f040658bc6 0x253c4bf81a10c62 0x196a034c4a5093e)))))) (q (q (q (q (q (w 0xe340bd80530d6a 0xb1403483f1119a 0x19406580ef0876 0x1243a88a410072) (w 0xb400c800308a2 0x73415e4039827e 0x1263d1812f010a 0x12d42fa80110745)) (q (w 0xfe419686f109e2 0x3ec0584011858a 0x2c2029c139026a 0x13641738157014e) (w 0x14c3c1816b0122 0x73a029c267021e 0x105427883a90962 0x43c02983ef0812))) (q (q (w 0x4439586ef030e 0x12406280ef05e2 0x178c37886b708a2 0xe4092813f024e) (w 0x2aa008c02d0032 0x443984039826e 0x110a019c0330023 0x3440a087cd003a)) (q (w 0xcc3a886ff0de2 0x64016800308a2 0x4639c87310022 0xa1200ec8cb0751) (w 0x262016c2830576 0x243a74033830a 0x8e23880228013 0x191a024c7d70751)))) (q (q (q (w 0x14e13580c7019a 0x1962ec84290ee9 0x1a60bb82db1215 0x7a042c5a3089d) (w 0x217a00fc1ab035a 0x37406b408b8172 0x962047c08f0123 0x1b40194095861a)) (q (w 0x186030812c8067 0x1b44b0808f012d 0x1b60c7847b035e 0x171c37380bb00b9) (w 0xe941f483590bd2 0x1b0423d8199032e 0x147c142405d81d2 0x2cc3a5408f8502))) (q (q (w 0x27aa04cc731012f 0xc3a040a3806a 0x53448240a78ea2 0x28c3e540ab85b2) (w 0xc39e40a385f2 0x12c43bf40b18e9a 0xbe43e580f5038e 0x23e42bd8146816f)) (q (w 0x2e433483a88173 0x42405483a88177 0x11e40578401010a 0x45c41840858312) (w 0x3436180288153 0x10a40fd811d0122 0x11c42e381b1013a 0x1764284800f0932))))) (q (q (q (q (w 0xea438085fe801f 0x14b426281970ace 0x23440e380f90dfe 0xbe413587cb02fa) (w 0x1cac05387210e72 0x142424c800f0026 0x3e23885d90012 0x48a009c61b0089)) (q (w 0x1e82014c1a900e2 0xbe401a826b00a6 0x65c4a4892c808b 0x1d2c39c86ff0a72) (w 0xd7c1bb80450e62 0x7c40be80b701f2 0xa40d4847100ca 0x4ac00480a70012))) (q (q (w 0x2a2014c7470e82 0x3a022c40509a2 0xa43a081a50346 0x11ec2df400f8e8e) (w 0x56c0b080608053 0x1b64258831301d2 0x39c06d80f905a2 0x1a040c7817d0446)) (q (w 0x17cc18a82f90e96 0x3c3a3847b0522 0x14c009872a80a7 0x3a029c1f10e8e) (w 0x1d42029c0530142 0x14e3a38053010e 0x1b6436080e90215 0x1b401a815303c6)))) (q (q (q (w 0x9ac17c818f0296 0x177c04e81a30e42 0x6c4007850b0e8e 0x4ac004831500a6) (w 0x1844022807c80c3 0x1d1c02981a50ea2 0x3e00780a100c2 0x3840e1834902bd)) (q (w 0x1fa022c16f06de 0x1b5404e83e10616 0x11443a885d30bfa 0x5dc31c85ea80a7) (w 0xbcc01d805f003e 0x1a0400282970406 0x39c140828301d6 0x16007826b03ea))) (q (q (w 0x2794104850503a1 0x1643dc803d006e 0xcc37789a502f2 0xb6c36c86690352) (w 0x205c3a585d3000a 0x3c02987510e62 0x7c41358009086a 0xa0a002c009014e)) (q (w 0x1bf200fc28102d2 0x1d04019c46d0852 0x28c11785ff0962 0x1e9c01a801f05a6) (w 0x1d8407c80690156 0xbe41358435001e 0xd6002801f83e2 0xbe401a81a902fd))))))) (q (q (q (q (q (q (w 0x160f8800f000a 0xbc405c87f50751 0x7c402181c70f8a 0x11fc07685d302de) (w 0x1402880910ae2 0xd600280450e86 0x3ac06281c70085 0x11fc13582db0f42)) (q (w 0x1d44002809702de 0x64201ac03503e2 0x2ec0c182f1013e 0xd437f804701d2) (w 0x2418a85df0ea2 0x5bc23f81f10522 0x5fc00f8035800a 0x140b7803505f2))) (q (q (w 0x26a002c00f03e2 0x9ac1418281002e 0x16002812a802f 0x3c0028019014a) (w 0x1e402440058012 0x12007c475021e 0x3200cc0090096 0x1bba00fc80b005e)) (q (w 0x9143e9402f8316 0x71c293852903d2 0x30c0fd81650546 0x8b42ee80050232) (w 0x2b43774035822a 0x4b40278035001a 0x7c36c8689005e 0x2443eb85a90c3a)))) (q (q (q (w 0x1400185df0242 0x241c47282210012 0x642ee81150852 0x3f400640038e56) (w 0x4540c180810226 0x1bb44fc86fa803f 0xfcc375402f800a 0x282c42a84f70d4a)) (q (w 0x19d406488b7005e 0x1408a87a5003e 0x7e2ee800f0756 0x1ce4220832b017d) (w 0x1ddc03188a5083a 0x3c06c80e51292 0x25e2017c0c50bba 0x9c03383930cea))) (q (q (w 0x3c00f802f01ee 0xdbc041837d0962 0x6408a85dd126a 0xc008872b0006) (w 0x22001c7470012 0x42001c003024e 0x24001846d08ea 0xb2427d40038e8e)) (q (w 0x133c35c84710996 0x9e3518004803f 0x642ee84c5003d 0xc0c7810f08e2) (w 0x18c01f815c8007 0x7e00280090082 0xdc2017c06b02bd 0x1e4a00fc537003e))))) (q (q (q (q (w 0x3c00f802f06de 0x1200fc5dd0a6e 0xc00f80090182 0x11d4398401f8032) (w 0x14001853f003e 0x16e442140038012 0x3e4041897d0962 0x17643e28761038e)) (q (w 0x2242f1802d06de 0x14cc3a280b10e6e 0xc54228800504d6 0x2404184b108d2) (w 0xc0c6812d018a 0x43c1be87930a8a 0x3c1b78475126a 0xc01287210bb2))) (q (q (w 0x1892007c003054e 0x1d2c30a801b1492 0x112433f85c70e62 0xcc09684b1009e) (w 0xc542f1810f031a 0x244002800f0006 0x29c2368429023a 0x3c008800908a2)) (q (w 0x8c3a340118012 0xa9c39080030022 0x3c39840038006 0x2400280030a7e) (w 0xf9440387fc8007 0x17f400a800709c6 0xc39080050daa 0x1e2c0478634800f)))) (q (q (q (w 0x19fc2d581110f02 0x178c13584270972 0x10d418a8741000a 0x12c4423400f8006) (w 0x22c16882eb002e 0x63418a8435110a 0x3a43a0800f0ea2 0x1d42008c0030dfe)) (q (w 0x41404b874b000e 0x63400287410022 0xc3908019001e 0x1c0098746800f) (w 0x3fc2c540078032 0xa1c2ce826f066a 0x140d389db0d92 0xc00380a4801f))) (q (q (w 0x460018740800f 0x15c0a2803903f5 0x72009c0930812 0x59c00640159026) (w 0x9cc03d8077028a 0x1afa006c80b0272 0x13942b583391336 0x3ec04a8013001a)) (q (w 0x43440581830dde 0x1c3a884b90f72 0x171c001874701d2 0x36008850b0132) (w 0x26940bc805501a5 0x4400280010dde 0xd341dc40178012 0x2d401584150aba)))))) (q (q (q (q (q (w 0x2cc04c800d002e 0x1bfc00382910a16 0xc4394400d8e8e 0x7ac16c82d30456) (w 0x93c3448a090f92 0x140d380070522 0x41c478808c802f 0xa4423f806f025a)) (q (w 0x4a00cc19501d2 0x202c00a80fb012a 0x65400180e9021a 0x4c05a802a8027) (w 0x1cc400782d11196 0x5c37781950032 0xa443a3800d0e96 0x3a40088001000e))) (q (q (w 0x212006c0090dfe 0x1343a5400f81d2 0x1cc42aa819f034e 0x1bbc085821f001e) (w 0x65c0748315000a 0x38c2b5400f8d82 0x166431b40138b8e 0x18043e882d90b26)) (q (w 0x12c43a880130e96 0x1740cc87310c22 0x3c20d801900b6 0x34360847b0656) (w 0x3a40088005000e 0x1a1c003400d8dfe 0xeca006c00d001f 0x276c1ce859b04da)))) (q (q (q (w 0x26412381a700e6 0x52416d81770f6e 0x4400680050002 0x3e3a3800f0012) (w 0x18c44ed833f00e9 0x1a4406680c704da 0xe8c35380cf0c92 0x18e4327803d048e)) (q (w 0x52416d81770f6e 0x1d1c00680050002 0x1cac00780090022 0xe82007c007054e) (w 0x1bbc062819b00de 0x2643988027148e 0x11ec00680050e56 0x4e0078007054e))) (q (q (w 0x157422285b90041 0x11ec00283a90ad6 0x11ec01480f10b8e 0x3401386ef0836) (w 0x13c18f4015801e 0x31c2ce812d01fe 0x149452389db018a 0x43400a874b034e)) (q (w 0x9c16d86ef0336 0x3400280070522 0x44009800f08f6 0x439c80070d0e) (w 0x262000c0090022 0x24000853b0a7e 0xc0524001800a 0xb0002))))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h126 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u115 := (R (R (R Z4152 u51 51) u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1078 21),Z2042,(R (R Z3237 u59 59) u191 191)⟩,⟨Z291,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u76 Z2265 76),Z3547⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1574 u15 15),Z2486,Z3960⟩,⟨(R (R Z802 u12 12) u15 15),Z1822,(R u120 Z2893 120),(R (R Z802 u12 12) u15 15)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R u57 Z2070 57),Z3318⟩,⟨(R Z377 u136 136),(R u92 Z1368 92),Z2333,Z3651⟩,⟨Z558,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2591,(R (R Z4063 u62 62) u126 126)⟩,⟨Z894,(R u37 Z1879 37),(R u121 Z2930 121),Z894⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),(R Z2406 u15 15),Z3756⟩,⟨Z672,Z1749,(R u120 (R u115 Z2674 115) 120),(R (R Z4131 u62 62) u126 126)⟩,⟨Z929,(R u101 Z1937 101),(R u121 Z2974 121),Z929⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1224 120),Z2219,Z3489⟩,⟨Z492,(R Z1524 u62 62),(R u79 Z2427 79),Z3866⟩,⟨(R u79 Z764 79),Z1770,(R u120 Z2795 120),(R u79 Z764 79)⟩,⟨Z992,(R u101 Z1995 101),Z3099,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1082 21),(R u120 Z2047 120),Z3261⟩,⟨(R Z298 u69 69),(R u92 Z1325 92),(R u76 Z2269 76),Z3604⟩,⟨(R u76 Z542 76),(R u79 Z1591 79),(R u121 (R u115 Z2516 115) 121),Z4024⟩,⟨(R u79 Z807 79),(R (R Z1842 u44 44) u164 164),(R u120 Z2906 120),(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u121 Z2093 121),Z3322⟩,⟨Z400,(R u92 (R u76 Z1428 76) 92),Z2344,Z3666⟩,⟨(R u92 (R u76 Z610 76) 92),Z1656,(R u115 Z2639 115),Z4071⟩,⟨Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2934 121),Z899⟩⟩,⟨⟨(R u65 Z129 65),Z1188,(R Z2166 u110 110),Z3428⟩,⟨Z466,(R u85 Z1475 85),(R u79 Z2412 79),Z3773⟩,⟨Z687,Z1753,(R u120 (R u115 Z2678 115) 120),Z4140⟩,⟨Z941,(R u37 Z1959 37),(R u121 Z2981 121),Z941⟩⟩,⟨⟨(R u76 Z181 76),Z1235,Z2251,Z3498⟩,⟨(R u76 Z498 76),Z1532,Z2437,Z3872⟩,⟨(R u79 Z772 79),(R (R Z1791 u33 33) u51 51),Z2826,(R u79 Z772 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1999 101),(R u57 Z3124 57),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R u120 Z2051 120),(R u120 Z3298 120)⟩,⟨(R u79 Z334 79),Z1341,(R u37 Z2284 37),Z3635⟩,⟨(R u76 Z546 76),(R u79 Z1599 79),(R (R Z2562 u58 58) u178 178),Z4038⟩,⟨(R u79 Z812 79),Z1865,(R u120 Z2911 120),(R u79 Z812 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1143 21),(R u121 Z2106 121),Z3327⟩,⟨Z404,(R u92 (R u76 Z1436 76) 92),Z2382,Z3696⟩,⟨(R (R Z642 u5 5) u15 15),Z1726,(R u115 Z2644 115),(R (R Z4112 u62 62) u126 126)⟩,⟨(R Z908 u17 17),(R u37 Z1910 37),(R u121 Z2938 121),(R Z908 u17 17)⟩⟩,⟨⟨Z147,(R Z1206 u56 56),Z2170,Z3446⟩,⟨Z478,Z1500,Z2416,Z3816⟩,⟨(R Z692 u142 142),Z1757,(R u115 Z2683 115),(R (R Z4167 u62 62) u126 126)⟩,⟨(R (R Z962 u17 17) u51 51),(R u37 Z1970 37),(R u121 Z3028 121),(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨(R u76 Z187 76),(R u57 Z1248 57),(R u76 Z2256 76),Z3506⟩,⟨Z503,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3917⟩,⟨Z777,Z1800,(R u120 (R u115 Z2837 115) 120),Z777⟩,⟨(R u21 Z1044 21),Z2016,(R u121 Z3150 121),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R u120 Z2056 120),(R u120 Z3308 120)⟩,⟨(R u79 Z346 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3642⟩,⟨(R u79 Z551 79),Z1609,Z2583,Z4049⟩,⟨Z818,Z1869,(R u57 Z2926 57),Z818⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),Z2126,Z3372⟩,⟨(R u1 Z417 1),(R u92 Z1442 92),Z2388,Z3747⟩,⟨(R u79 Z648 79),Z1732,Z2661,(R (R Z4122 u62 62) u126 126)⟩,⟨Z925,(R u37 Z1914 37),(R u121 Z2942 121),Z925⟩⟩,⟨⟨(R Z163 u12 12),(R u120 Z1218 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u76 Z486 76),Z1511,(R u79 Z2421 79),Z3823⟩,⟨(R Z719 u110 110),(R Z1761 u97 97),(R u120 Z2692 120),(R Z719 u110 110)⟩,⟨(R u115 Z980 115),(R Z1983 u167 167),(R u121 (R u115 Z3039 115) 121),(R u115 Z980 115)⟩⟩,⟨⟨Z286,(R u121 Z1277 121),Z2260,Z3522⟩,⟨Z512,Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3946⟩,⟨Z797,(R Z1813 u97 97),(R u120 Z2841 120),Z797⟩,⟨(R u85 Z1060 85),Z2029,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1079 21),(R u120 Z2043 120),Z3258⟩,⟨Z293,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2266,Z3598⟩,⟨(R (R Z537 u12 12) u15 15),Z1583,(R Z2487 u110 110),Z4018⟩,⟨(R u79 (R u76 Z804 76) 79),Z1825,(R u120 Z2896 120),(R u79 (R u76 Z804 76) 79)⟩⟩,⟨⟨(R u65 Z68 65),Z1129,(R u57 Z2074 57),Z3319⟩,⟨(R Z378 u136 136),Z1393,Z2336,Z3661⟩,⟨(R u92 (R u76 Z599 76) 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2592,Z4067⟩,⟨Z896,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2931 121),Z896⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3420⟩,⟨Z455,(R u21 Z1462 21),(R Z2408 u15 15),Z3757⟩,⟨Z681,Z1750,(R u115 Z2675 115),Z4132⟩,⟨(R Z930 u81 81),(R u101 Z1938 101),(R u121 Z2975 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u76 Z176 76),(R u120 Z1226 120),Z2220,Z3491⟩,⟨Z495,(R Z1525 u62 62),(R u79 Z2428 79),Z3868⟩,⟨(R u79 Z765 79),Z1772,Z2798,(R u79 Z765 79)⟩,⟨Z995,(R u101 Z1996 101),Z3105,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),Z2048,Z3262⟩,⟨Z300,(R u92 Z1327 92),Z2270,Z3608⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1595 79),Z2541,Z4026⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R Z1843 u44 44) u164 164),(R u120 Z2907 120),(R u79 (R u76 Z808 76) 79)⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R u121 Z2096 121),Z3323⟩,⟨Z401,(R u92 (R u76 Z1430 76) 92),Z2347,Z3668⟩,⟨(R u92 (R u76 Z611 76) 92),Z1712,(R u115 Z2641 115),(R (R Z4077 u62 62) u126 126)⟩,⟨Z901,Z1905,(R u121 Z2935 121),Z901⟩⟩,⟨⟨(R u65 Z130 65),Z1193,Z2167,Z3430⟩,⟨Z469,(R u85 Z1481 85),Z2413,Z3774⟩,⟨Z689,Z1754,(R u120 (R u115 Z2679 115) 120),(R (R Z4146 u62 62) u126 126)⟩,⟨Z942,(R u37 Z1960 37),(R u121 Z2982 121),Z942⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1239 57),Z2252,Z3500⟩,⟨(R u76 Z499 76),Z1540,Z2439,Z3896⟩,⟨(R u79 Z773 79),Z1796,(R (R (R Z2827 u51 51) u53 53) u56 56),(R u79 Z773 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),(R (R Z3129 u53 53) u62 62),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1105 85),Z2052,(R u120 Z3299 120)⟩,⟨(R u79 Z335 79),Z1353,(R u37 Z2287 37),Z3637⟩,⟨(R u76 Z547 76),Z1601,(R (R Z2563 u58 58) u178 178),Z4041⟩,⟨(R u79 Z813 79),Z1866,(R u57 Z2923 57),(R u79 Z813 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),(R u121 Z2109 121),Z3328⟩,⟨Z405,(R u92 (R u76 Z1437 76) 92),Z2383,Z3742⟩,⟨(R (R Z644 u5 5) u15 15),Z1727,(R u115 Z2645 115),Z4113⟩,⟨Z921,(R u37 Z1911 37),(R u121 Z2939 121),Z921⟩⟩,⟨⟨Z151,Z1214,Z2188,Z3447⟩,⟨Z479,Z1501,(R u79 Z2417 79),Z3817⟩,⟨(R Z695 u142 142),Z1758,(R u120 Z2685 120),(R Z695 u142 142)⟩,⟨(R u115 Z969 115),(R u37 Z1971 37),(R u121 (R u115 Z3036 115) 121),(R u115 Z969 115)⟩⟩,⟨⟨Z190,(R u57 Z1251 57),Z2257,Z3517⟩,⟨Z504,Z1554,(R (R Z2457 u44 44) u176 176),Z3943⟩,⟨Z791,(R u115 Z1801 115),(R u120 (R u115 Z2838 115) 120),Z791⟩,⟨(R u21 Z1046 21),Z2020,Z3211,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R u120 Z2057 120),(R u120 Z3310 120)⟩,⟨(R Z349 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3644⟩,⟨Z554,Z1614,Z2588,Z4050⟩,⟨(R u76 Z821 76),Z1870,(R u57 Z2927 57),(R u76 Z821 76)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1166 85),Z2135,Z3375⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),Z2390,Z3749⟩,⟨(R u79 Z656 79),(R Z1734 u33 33),Z2662,Z4123⟩,⟨Z926,(R u101 Z1932 101),(R u121 Z2943 121),Z926⟩⟩,⟨⟨(R Z165 u12 12),Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3471⟩,⟨(R u76 Z488 76),Z1512,(R u79 Z2424 79),Z3824⟩,⟨(R Z720 u110 110),(R Z1762 u97 97),(R (R (R Z2777 u53 53) u56 56) u62 62),(R Z720 u110 110)⟩,⟨(R Z983 u81 81),(R u101 Z1985 101),(R u121 (R u115 Z3040 115) 121),(R Z983 u81 81)⟩⟩,⟨⟨Z287,(R u121 Z1280 121),(R u76 Z2262 76),Z3524⟩,⟨Z528,Z1562,(R Z2483 u110 110),Z3950⟩,⟨(R (R Z798 u12 12) u15 15),Z1818,(R u115 Z2849 115),(R (R Z798 u12 12) u15 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2032 u56 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1080 21),(R u120 Z2045 120),Z3259⟩,⟨(R Z294 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2267 76),Z3601⟩,⟨(R u79 (R u76 Z539 76) 79),Z1588,Z2488,Z4019⟩,⟨(R u79 Z805 79),Z1831,(R u120 Z2902 120),(R u79 Z805 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),(R u57 Z2076 57),Z3320⟩,⟨(R Z379 u136 136),(R u92 (R u76 Z1423 76) 92),Z2340,Z3663⟩,⟨(R u92 (R u76 Z601 76) 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2593,Z4069⟩,⟨Z897,(R u101 Z1889 101),(R u121 Z2932 121),Z897⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R Z2164 u110 110),Z3424⟩,⟨Z459,(R u21 Z1467 21),Z2409,Z3765⟩,⟨Z683,Z1751,(R u115 Z2676 115),Z4133⟩,⟨(R Z932 u81 81),(R Z1957 u110 110),(R u121 Z2976 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1227 120),Z2221,Z3495⟩,⟨(R u76 Z496 76),(R Z1526 u62 62),Z2429,Z3870⟩,⟨(R u79 Z766 79),Z1774,(R (R Z2804 u117 117) u126 126),(R u79 Z766 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1997 101),(R u57 Z3117 57),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1084 21),(R u120 Z2049 120),Z3263⟩,⟨(R (R Z326 u5 5) u15 15),(R u92 Z1328 92),Z2276,Z3613⟩,⟨(R u79 (R u76 Z544 76) 79),(R u79 Z1596 79),Z2551,(R (R Z4032 u62 62) u126 126)⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R Z1844 u44 44) u164 164),(R u120 Z2908 120),(R u79 (R u76 Z809 76) 79)⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u121 Z2100 121),Z3325⟩,⟨Z402,(R u92 (R u76 Z1432 76) 92),(R Z2353 u62 62),Z3670⟩,⟨(R u76 Z613 76),Z1723,(R u115 Z2642 115),Z4105⟩,⟨Z903,(R u37 Z1906 37),(R u121 Z2936 121),Z903⟩⟩,⟨⟨Z139,Z1194,(R Z2168 u110 110),Z3441⟩,⟨Z476,(R u85 Z1487 85),Z2414,Z3810⟩,⟨Z690,Z1755,(R u120 (R u115 Z2680 115) 120),Z4147⟩,⟨Z944,(R u37 Z1961 37),(R u121 Z3026 121),Z944⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1242 57),(R u76 Z2253 76),Z3501⟩,⟨(R u76 Z500 76),Z1543,Z2444,Z3907⟩,⟨(R u79 Z775 79),(R u115 Z1797 115),(R (R (R Z2828 u51 51) u53 53) u56 56),(R u79 Z775 79)⟩,⟨(R u92 Z1020 92),Z2009,(R u121 Z3143 121),(R u92 Z1020 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1106 85),(R u120 Z2053 120),Z3300⟩,⟨(R u79 Z343 79),Z1355,(R u37 Z2290 37),Z3639⟩,⟨(R u76 Z548 76),Z1606,(R (R Z2565 u58 58) u178 178),Z4042⟩,⟨(R u76 Z814 76),Z1867,(R u57 Z2924 57),(R u76 Z814 76)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1154 u151 151),Z2117,Z3351⟩,⟨(R u1 Z408 1),(R u92 (R u76 Z1439 76) 92),Z2385,Z3745⟩,⟨(R u79 Z645 79),Z1728,(R u115 Z2646 115),Z4114⟩,⟨Z922,(R u37 Z1912 37),(R u121 Z2940 121),Z922⟩⟩,⟨⟨Z160,(R u120 Z1215 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3449⟩,⟨(R Z480 u12 12),Z1503,(R u79 Z2418 79),Z3820⟩,⟨Z705,(R Z1759 u97 97),(R u120 Z2686 120),Z705⟩,⟨(R u115 Z971 115),(R u37 Z1973 37),(R u121 Z3037 121),(R u115 Z971 115)⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1268 121),(R u76 Z2258 76),Z3519⟩,⟨Z505,Z1557,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3944⟩,⟨Z792,(R u115 Z1808 115),(R u120 (R u115 Z2839 115) 120),Z792⟩,⟨(R u21 Z1050 21),Z2022,Z3227,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1110 85),Z2064,(R Z3313 u126 126)⟩,⟨(R Z375 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2325 u110 110),Z3645⟩,⟨(R u79 Z556 79),Z1620,Z2589,Z4054⟩,⟨(R u76 Z822 76),(R u37 Z1873 37),(R u57 Z2928 57),(R u76 Z822 76)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3384⟩,⟨(R Z429 u137 137),(R u21 Z1452 21),Z2394,Z3752⟩,⟨(R Z669 u69 69),(R Z1735 u33 33),Z2663,Z4125⟩,⟨Z927,(R u101 Z1934 101),(R u121 Z2944 121),Z927⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1221 120),Z2217,Z3472⟩,⟨(R u76 Z489 76),Z1514,Z2425,Z3825⟩,⟨(R Z721 u110 110),(R Z1763 u97 97),(R u120 Z2791 120),(R Z721 u110 110)⟩,⟨Z989,(R u101 Z1986 101),(R u121 Z3041 121),Z989⟩⟩,⟨⟨Z288,Z1288,Z2263,Z3525⟩,⟨Z532,Z1566,(R Z2484 u110 110),Z3952⟩,⟨(R (R Z799 u12 12) u15 15),Z1819,(R u115 Z2850 115),(R (R Z799 u12 12) u15 15)⟩,⟨Z1076,(R Z2034 u56 56),(R (R Z3235 u64 64) u191 191),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1081 21),Z2046,Z3260⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u76 Z2268 76),Z3602⟩,⟨(R u76 Z541 76),(R u79 Z1589 79),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z4022⟩,⟨(R u79 Z806 79),(R (R Z1839 u44 44) u164 164),(R u120 Z2903 120),(R u79 Z806 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R u57 Z2080 57),Z3321⟩,⟨Z380,(R u92 (R u76 Z1426 76) 92),Z2342,Z3665⟩,⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u115 Z2630 115),Z4070⟩,⟨Z898,(R u101 Z1891 101),(R u121 Z2933 121),Z898⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R Z2165 u110 110),Z3427⟩,⟨Z465,(R Z1470 u157 157),Z2411,Z3769⟩,⟨Z684,Z1752,(R u115 Z2677 115),(R (R Z4139 u62 62) u126 126)⟩,⟨Z936,Z1958,(R u121 Z2980 121),Z936⟩⟩,⟨⟨Z180,(R u120 Z1228 120),Z2222,Z3496⟩,⟨(R u76 Z497 76),Z1529,Z2435,Z3871⟩,⟨(R u79 Z771 79),(R (R Z1788 u33 33) u51 51),Z2806,(R u79 Z771 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1998 101),(R u57 Z3118 57),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1085 21),Z2050,(R u120 Z3295 120)⟩,⟨(R u79 Z331 79),Z1339,(R u37 Z2278 37),Z3632⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1598 79),Z2557,Z4035⟩,⟨(R u79 (R u76 Z810 76) 79),Z1855,(R u120 Z2910 120),(R u79 (R u76 Z810 76) 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R u121 Z2102 121),Z3326⟩,⟨Z403,(R u92 (R u76 Z1434 76) 92),(R Z2354 u62 62),Z3690⟩,⟨(R (R Z640 u5 5) u15 15),Z1724,(R u115 Z2643 115),Z4106⟩,⟨(R Z906 u17 17),(R u37 Z1907 37),(R u121 Z2937 121),(R Z906 u17 17)⟩⟩,⟨⟨Z141,Z1199,(R Z2169 u110 110),Z3445⟩,⟨Z477,Z1496,(R u79 Z2415 79),Z3813⟩,⟨Z691,Z1756,(R u115 Z2681 115),(R (R Z4165 u62 62) u126 126)⟩,⟨(R (R Z959 u17 17) u51 51),(R u37 Z1969 37),(R u121 (R u115 Z3027 115) 121),(R (R Z959 u17 17) u51 51)⟩⟩,⟨⟨(R u76 Z185 76),(R u57 Z1245 57),Z2254,Z3505⟩,⟨(R u76 Z501 76),(R Z1548 u126 126),Z2450,(R (R Z3916 u62 62) u126 126)⟩,⟨(R u79 Z776 79),(R u115 Z1799 115),(R (R (R Z2829 u51 51) u53 53) u56 56),(R u79 Z776 79)⟩,⟨Z1038,Z2011,(R u121 Z3144 121),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1107 85),(R u120 Z2054 120),(R u120 Z3307 120)⟩,⟨(R u79 Z344 79),Z1358,(R u37 Z2296 37),Z3641⟩,⟨(R u79 Z550 79),Z1608,(R (R Z2567 u58 58) u178 178),(R (R Z4048 u62 62) u126 126)⟩,⟨(R u76 Z816 76),Z1868,(R u57 Z2925 57),(R u76 Z816 76)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2122,Z3359⟩,⟨(R u1 Z414 1),(R u92 (R u76 Z1440 76) 92),Z2387,Z3746⟩,⟨(R u79 Z647 79),Z1729,Z2647,Z4116⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z2941 121),Z924⟩⟩,⟨⟨(R Z162 u12 12),(R u120 Z1217 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3469⟩,⟨(R Z481 u12 12),Z1506,Z2420,Z3821⟩,⟨Z718,(R Z1760 u97 97),Z2689,Z718⟩,⟨(R u115 Z972 115),(R u37 Z1974 37),(R u121 Z3038 121),(R u115 Z972 115)⟩⟩,⟨⟨Z284,(R u121 Z1271 121),(R u76 Z2259 76),Z3521⟩,⟨Z510,Z1558,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3945⟩,⟨Z793,(R u115 Z1811 115),(R u120 Z2840 120),Z793⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2026,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1111 85),(R u57 Z2067 57),Z3317⟩,⟨(R Z376 u136 136),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2330,Z3649⟩,⟨(R u79 Z557 79),(R (R Z1627 u28 28) u160 160),Z2590,Z4055⟩,⟨Z883,(R u37 Z1875 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z883⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3385⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),Z2399,Z3754⟩,⟨Z671,(R Z1737 u33 33),Z2667,Z4130⟩,⟨Z928,(R u101 Z1935 101),(R u121 Z2945 121),Z928⟩⟩,⟨⟨Z174,(R u120 Z1223 120),Z2218,Z3488⟩,⟨Z491,Z1517,(R u79 Z2426 79),Z3854⟩,⟨(R Z723 u110 110),Z1765,(R u120 Z2792 120),(R Z723 u110 110)⟩,⟨Z990,(R u101 Z1988 101),Z3052,Z990⟩⟩,⟨⟨Z290,Z1305,(R u76 Z2264 76),Z3545⟩,⟨(R (R Z533 u12 12) u15 15),Z1571,(R Z2485 u110 110),(R (R Z3959 u62 62) u126 126)⟩,⟨(R (R Z800 u12 12) u15 15),Z1821,(R u120 Z2887 120),(R (R Z800 u12 12) u15 15)⟩,⟨(R u21 Z1077 21),(R Z2035 u56 56),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
