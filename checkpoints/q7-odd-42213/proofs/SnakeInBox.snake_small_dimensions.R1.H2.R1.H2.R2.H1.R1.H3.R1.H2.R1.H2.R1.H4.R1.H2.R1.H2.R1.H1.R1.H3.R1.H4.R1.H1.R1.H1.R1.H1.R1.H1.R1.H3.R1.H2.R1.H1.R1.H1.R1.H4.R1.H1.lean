import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2755958 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243471) (lf 977398781112287384) (lf 3408201)) (node (lf 82209907429028706310520840) (lf 1564859) (lf 56631493189671) (lf 3342715)) (node (lf 32437673631771) (lf 117111478853765) (lf 16040960209) (lf 116561655005256)) (node (lf 1026915284316102788) (lf 6375989319) (lf 3178761) (lf 1026915284316102788))) (node (node (lf 13221568645) (lf 26941055115281) (lf 1810525) (lf 3490133)) (node (lf 46732801122323) (lf 16980025517) (lf 66527500754985) (lf 125354526933016)) (node (lf 6375612447) (lf 118210990497927) (lf 1859763) (lf 136354877866086)) (node (lf 127004935774343) (lf 114912724066449) (lf 3522845) (lf 127004935774343))) (node (node (lf 1122313) (lf 3557187603) (lf 1135028616763703452) (lf 3162467)) (node (lf 117110136283283) (lf 106115691372719) (lf 136904835899561) (lf 1294366)) (node (lf 35736342732817) (lf 119311039013061) (lf 16980599003) (lf 35736342732817)) (node (lf 128104447385737) (lf 1531274456545771588) (lf 3408169) (lf 128104447385737))) (node (node (lf 110510650499205) (lf 12148056213) (lf 15504023779) (lf 3285391)) (node (lf 5838921747) (lf 12953575585) (lf 15906480301) (lf 125356405981236)) (node (lf 55528357437477) (lf 1679437) (lf 137454927200446) (lf 55528357437477)) (node (lf 7315267629) (lf 999917878962176198) (lf 3506485) (lf 7315267629)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 8255152219) (lf 3162443)) (node (lf 7674638256168252850316) (lf 12953542813) (lf 13208337187768711561254) (lf 3211649)) (node (lf 120407194837147) (lf 1026932878649892996) (lf 130857454665904) (lf 126457259802696)) (node (lf 56628003282983) (lf 6375989263) (lf 3244303) (lf 56628003282983))) (node (node (lf 13221798021) (lf 11879702697) (lf 68725718556749) (lf 3359067)) (node (lf 46730922074117) (lf 1135012671697354924) (lf 57731139051561) (lf 98966515908636)) (node (lf 6375858207) (lf 963883583378350214) (lf 25233924200) (lf 6375858207)) (node (lf 1035927981531652230) (lf 5839167571) (lf 3244321) (lf 1035927981531652230))) (node (node (lf 40133852209157) (lf 12550840499) (lf 52232909938719) (lf 3391845)) (node (lf 117108257235077) (lf 12953575599) (lf 15638012073) (lf 138549069316126)) (node (lf 10625612834976808763408) (lf 8560226109437932765320) (lf 8389615709) (lf 10625612834976808763408)) (node (lf 1044928033423917192) (lf 121510599237843) (lf 3195179) (lf 1044928033423917192))) (node (node (lf 110512261177481) (lf 3691405351) (lf 55531981545509) (lf 3391859)) (node (lf 10256632915856673882118) (lf 46734412161093) (lf 1957999) (lf 105565330604086)) (node (lf 55528894341157) (lf 7315497029) (lf 3162371) (lf 55528894341157)) (node (lf 1450157) (lf 122060220809414) (lf 3211583) (lf 1450157)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 104576584825608357357961242) (lf 3293515)) (node (lf 417811) (lf 16980074653) (lf 1044962122311188646) (lf 1179664)) (node (lf 51129505521685) (lf 56630687899719) (lf 811091) (lf 136353804124246)) (node (lf 56628540203047) (lf 14966972615) (lf 3277077) (lf 56628540203047))) (node (node (lf 4764803079) (lf 11879686313) (lf 139103053766869) (lf 3244381)) (node (lf 46732801187861) (lf 35738356244511) (lf 128108608659625) (lf 1277980)) (node (lf 1318945) (lf 44535120453701) (lf 16712007896) (lf 1318945)) (node (lf 26940786647049) (lf 6107586579) (lf 3309861) (lf 26940786647049))) (node (node (lf 40134926082057) (lf 1482805) (lf 14967070879) (lf 3359079)) (node (lf 6641530511650192507012) (lf 12819292335) (lf 68726792429613) (lf 109962437656616)) (node (lf 106113677910173) (lf 647245) (lf 16980484317) (lf 106113677910173)) (node (lf 483373) (lf 972894631594852500) (lf 3522861) (lf 483373))) (node (node (lf 42333143965709) (lf 12752183474) (lf 13134550210374361710628) (lf 3408249)) (node (lf 1261025489527668744) (lf 55531042086981) (lf 16040911055) (lf 126456051843126)) (node (lf 95119098552453) (lf 15906513101) (lf 3252619) (lf 95119098552453)) (node (lf 1941677) (lf 136903762043081) (lf 3547567) (lf 1941677)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 14967070931) (lf 3342673)) (node (lf 1220629) (lf 12953428125) (lf 66527500755045) (lf 105563317338136)) (node (lf 10478164982626875817996) (lf 12027736546106405347334) (lf 2056419) (lf 2064508)) (node (lf 100617059377319) (lf 1712209) (lf 3408153) (lf 100617059377319))) (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 121510330736797) (lf 3277151)) (node (lf 86321931657363) (lf 11732412989545260630046) (lf 16712016101) (lf 92369580261406)) (node (lf 35736342749209) (lf 12101532530700077023240) (lf 8389615675) (lf 35736342749209)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 3260711) (lf 10920940892388331913224))) (node (node (lf 92919001325703) (lf 1387137825643986964) (lf 1004422578034032798) (lf 3178861)) (node (lf 5838725145) (lf 1581121) (lf 15906676941) (lf 100067638165556)) (node (lf 106113677893777) (lf 1695949) (lf 16779165918) (lf 106113677893777)) (node (lf 1532079) (lf 6376054855) (lf 3309875) (lf 1532079))) (node (node (lf 112710479126669) (lf 4228341811) (lf 1044961022799544484) (lf 3187075)) (node (lf 972865490711117960) (lf 11953940565911115702276) (lf 16040714415) (lf 1572928)) (node (lf 125906229502117) (lf 1695823) (lf 3350935) (lf 125906229502117)) (node (lf 4228259887) (lf 119311307448473) (lf 3342661) (lf 4228259887))))) (node (node (node (node (lf 155653) (lf 7449600047) (lf 1117012018962530456) (lf 3457353)) (node (lf 82209907429036952849072140) (lf 1532083) (lf 13208364209916567371846) (lf 3391869)) (node (lf 50029859676187) (lf 125907571875973) (lf 130857723298000) (lf 117661166649416)) (node (lf 1026919682631049348) (lf 7449731143) (lf 3211529) (lf 1026919682631049348))) (node (node (lf 11074117765) (lf 35737416572945) (lf 68725718605909) (lf 3539285)) (node (lf 29139004497941) (lf 16980025501) (lf 57731273269289) (lf 126454038577176)) (node (lf 4228112411) (lf 127007083520135) (lf 1728691) (lf 138553901154406)) (node (lf 127005875364007) (lf 14027432081) (lf 3522847) (lf 127005875364007))) (node (node (lf 40133852209159) (lf 3959873587) (lf 1135028616763637916) (lf 3309923)) (node (lf 86321931657349) (lf 106115691372703) (lf 128108474212521) (lf 125354929586206)) (node (lf 35736342700049) (lf 114912455598217) (lf 2056411) (lf 35736342700049)) (node (lf 792726454291169416) (lf 1531274456545771540) (lf 3457321) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 99517749035156) (lf 15436906723) (lf 3342703)) (node (lf 5838725127) (lf 12953460897) (lf 139104127590605) (lf 126455917625396)) (node (lf 29139809902597) (lf 5436448837) (lf 8389599297) (lf 29139809902597)) (node (lf 3020201997) (lf 122060287959250) (lf 3522869) (lf 3020201997)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 6376087635) (lf 3195211)) (node (lf 7674638256168252833928) (lf 16980123835) (lf 13208364209916567142438) (lf 3342721)) (node (lf 981886983952629915) (lf 1630279) (lf 129757943038128) (lf 136352864600136)) (node (lf 30239321546759) (lf 14027448519) (lf 3326223) (lf 30239321546759))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 51132995575837) (lf 3391835)) (node (lf 46732801155093) (lf 1135012671697289372) (lf 66527500509225) (lf 100066027552796)) (node (lf 86441664369572614550798350) (lf 1035941177416278150) (lf 16712007896) (lf 86441664369572614550798350)) (node (lf 1384489) (lf 6107603027) (lf 3178789) (lf 1384489))) (node (node (lf 22541666230281) (lf 12148170899) (lf 52232641437727) (lf 3457381)) (node (lf 117110136316053) (lf 12953575583) (lf 9150634525732254580904) (lf 98967321215016)) (node (lf 10625612834976674545680) (lf 8560262138234951729288) (lf 68727732019293) (lf 10625612834976674545680)) (node (lf 1044931881915957384) (lf 119311307530389) (lf 3244331) (lf 1044931881915957384))) (node (node (lf 110512261243017) (lf 4228309031) (lf 59930162274341) (lf 3539315)) (node (lf 1253401) (lf 55531042054213) (lf 201218077802574) (lf 109963377180726)) (node (lf 55528894275589) (lf 5167947789) (lf 3187075) (lf 55528894275589)) (node (lf 1417381) (lf 119311441764553) (lf 3244351) (lf 1417381)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 14967087323) (lf 3342667)) (node (lf 12013707411) (lf 12953493677) (lf 1071984270166769830) (lf 86871619387416)) (node (lf 51129237020685) (lf 47833655336967) (lf 811059) (lf 1867876)) (node (lf 56628540137479) (lf 16040714439) (lf 3211543) (lf 56628540137479))) (node (node (lf 319495) (lf 12953460909) (lf 121510733455517) (lf 3277149)) (node (lf 46732801122309) (lf 35738356211759) (lf 16712016103) (lf 125354795368476)) (node (lf 18144022470673) (lf 40136939708425) (lf 16712007896) (lf 18144022470673)) (node (lf 10920940892388331929636) (lf 14430150867) (lf 3326245) (lf 10920940892388331929636))) (node (node (lf 79791760533807327459983364) (lf 29140480991253) (lf 14967038159) (lf 3408231)) (node (lf 2080579603) (lf 12819292319) (lf 1639370194458083372) (lf 1376296)) (node (lf 88521357598865) (lf 745549) (lf 139105000063196) (lf 88521357598865)) (node (lf 483375) (lf 990909030104334484) (lf 3522863) (lf 483375))) (node (node (lf 9887797121270329483268) (lf 12282380454) (lf 130307766132901) (lf 3473785)) (node (lf 119307817394325) (lf 55531042021381) (lf 16040911023) (lf 136351656640566)) (node (lf 125905692598437) (lf 14832738501) (lf 3293443) (lf 125905692598437)) (node (lf 15906218125) (lf 119311441666201) (lf 3178821) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 35737416622121) (lf 16846151899) (lf 3375445)) (node (lf 46730922074131) (lf 16980123821) (lf 57731273498697) (lf 109961363914776)) (node (lf 10478164982626875768844) (lf 118211393167559) (lf 2056403) (lf 126459138850916)) (node (lf 96218610196615) (lf 1513254010252525584) (lf 3490073) (lf 96218610196615))) (node (node (lf 13355835527) (lf 1466419) (lf 139103053717661) (lf 3318163)) (node (lf 99516071190675) (lf 106115691405495) (lf 15638241481) (lf 100066161770526)) (node (lf 35736342749201) (lf 12101532530700077006856) (lf 8255135803) (lf 35736342749201)) (node (lf 97318121824421) (lf 14430134419) (lf 3309863) (lf 97318121824421))) (node (node (lf 110511187370119) (lf 1387137825643986964) (lf 1859683) (lf 3244397)) (node (lf 5838675975) (lf 4362592305) (lf 15906676909) (lf 105565196386356)) (node (lf 106113677861009) (lf 1794253) (lf 16779165886) (lf 106113677861009)) (node (lf 12483674284) (lf 1540282755446358086) (lf 3375413) (lf 12483674284))) (node (node (lf 112711552966797) (lf 8254906427) (lf 1062975421309026468) (lf 3219847)) (node (lf 118757994471572) (lf 117111747322053) (lf 16040911055) (lf 125357211287616)) (node (lf 125905692565637) (lf 5436465223) (lf 3416479) (lf 125905692565637)) (node (lf 7449485359) (lf 136903762026649) (lf 3162439) (lf 7449485359))))) (node (node (node (node (lf 155655) (lf 7449468943) (lf 1117012018962432152) (lf 3490121)) (node (lf 6493974569610265067656) (lf 1532059) (lf 13208364209916567371814) (lf 3416479)) (node (lf 10404369013426366930962) (lf 125908377247941) (lf 130857723297968) (lf 1638472)) (node (lf 1368103) (lf 5302181903) (lf 3178765) (lf 1368103))) (node (node (lf 11074183301) (lf 11215908654132681342992) (lf 51133398294557) (lf 3359063)) (node (lf 46731190542357) (lf 16979959965) (lf 66527500738633) (lf 136349643374616)) (node (lf 4228112399) (lf 127008023109831) (lf 137454121795762) (lf 4228112399)) (node (lf 127005338427527) (lf 14027399313) (lf 3178785) (lf 127005338427527))) (node (node (lf 40134925950983) (lf 11289668611578937106450) (lf 1135028616360984732) (lf 3342691)) (node (lf 99516339658901) (lf 12953575607) (lf 16712016073) (lf 126454441230366)) (node (lf 10625612834976808796184) (lf 128107668971721) (lf 2056379) (lf 10625612834976808796184)) (node (lf 1044931881915957412) (lf 1531270608053633044) (lf 3522857) (lf 1044931881915957412))) (node (node (lf 110511187370117) (lf 1499191) (lf 1876069) (lf 3482023)) (node (lf 5838921759) (lf 106115624206496) (lf 139104127590573) (lf 136351522422836)) (node (lf 55528894308389) (lf 6241787981) (lf 25770819648) (lf 55528894308389)) (node (lf 11068532859376786243596) (lf 118761685926086) (lf 3359031) (lf 11068532859376786243596)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 8255168603) (lf 3244363)) (node (lf 172051) (lf 12550840477) (lf 1071984270166999238) (lf 83572547584016)) (node (lf 1286173) (lf 47834058006599) (lf 1007715) (lf 1736788)) (node (lf 56628540153895) (lf 14966989007) (lf 3522833) (lf 56628540153895))) (node (node (lf 1105927) (lf 12953460911) (lf 68725718556701) (lf 3178845)) (node (lf 29139004465157) (lf 1564735) (lf 15638257893) (lf 105563585773596)) (node (lf 855771900802187406) (lf 1035945575865442438) (lf 2040040) (lf 855771900802187406)) (node (lf 26940786663461) (lf 5704933395) (lf 3195173) (lf 26940786663461))) (node (node (lf 40133852274697) (lf 12550856883) (lf 1576312102422429726) (lf 3506533)) (node (lf 117108525670533) (lf 12819325111) (lf 1941613) (lf 100066832859176)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 1711436586065690716) (lf 88521357631641)) (node (lf 1044931881915941000) (lf 990910679573217476) (lf 3309867) (lf 1044931881915941000))) (node (node (lf 6198790635083801870468) (lf 1396149973036711974) (lf 13134568226422340206660) (lf 3252619)) (node (lf 2214797333) (lf 46734143692805) (lf 201218077605934) (lf 1490998)) (node (lf 10773348927599370608644) (lf 7315628109) (lf 3195139) (lf 10773348927599370608644)) (node (lf 11611185293) (lf 136903762043093) (lf 3350935) (lf 11611185293)))) (node (node (node (lf 4630618117) (lf 16040452239) (lf 16846135515) (lf 3178833)) (node (lf 14161191059) (lf 12953493661) (lf 1071983720075411622) (lf 92369177608216)) (node (lf 10477894764999764770828) (lf 56630687948871) (lf 679987) (lf 1884262)) (node (lf 10846928735012546469894) (lf 13893165199) (lf 3227927) (lf 10846928735012546469894))) (node (node (lf 581639) (lf 11879686289) (lf 139103053766813) (lf 3342685)) (node (lf 83417800140907063963435012) (lf 35738356146207) (lf 15638257865) (lf 126454307012636)) (node (lf 35736342749213) (lf 12101532530700077023300) (lf 2056315) (lf 35736342749213)) (node (lf 10920940888539839889416) (lf 14698586323) (lf 3211559) (lf 10920940888539839889416))) (node (node (lf 92918464454791) (lf 169328347856932) (lf 14967038111) (lf 3457383)) (node (lf 5838675987) (lf 12819226783) (lf 1639378441399271468) (lf 126455112319016)) (node (lf 106113677910169) (lf 745551) (lf 16846151871) (lf 106113677910169)) (node (lf 163831125229612) (lf 990910679573102740) (lf 3244337) (lf 163831125229612))) (node (node (lf 9887797121271134789636) (lf 12752183462) (lf 1062977070778040516) (lf 3506553)) (node (lf 119307817394313) (lf 11953868503918762827780) (lf 1958095) (lf 138550679928886)) (node (lf 99517145063557) (lf 15906480325) (lf 3318163) (lf 99517145063557)) (node (lf 1433647) (lf 136903762043033) (lf 3227973) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 26941189333009) (lf 14967070875) (lf 3391829)) (node (lf 29139004465171) (lf 16980123805) (lf 57731273498665) (lf 116558433779736)) (node (lf 14832345237) (lf 127007486189767) (lf 2056371) (lf 136354743648356)) (node (lf 100616656707719) (lf 14027448521) (lf 3522841) (lf 100616656707719))) (node (node (lf 13356032135) (lf 3691421747) (lf 139103053652125) (lf 3342687)) (node (lf 117108257235091) (lf 106115691405471) (lf 15638241449) (lf 105563719991326)) (node (lf 18143888220177) (lf 114912455614661) (lf 1702428837122097210) (lf 18143888220177)) (node (lf 92919941079177) (lf 1744981) (lf 3326247) (lf 92919941079177))) (node (node (lf 110512261111943) (lf 169328347742228) (lf 6913040483) (lf 3342701)) (node (lf 5838921753) (lf 4362477601) (lf 16980484301) (lf 109963242962996)) (node (lf 1351717) (lf 1794255) (lf 16779034814) (lf 1351717)) (node (lf 1417261) (lf 122610110882003) (lf 3391797) (lf 1417261))) (node (node (lf 9961593105863934074886) (lf 3959840795) (lf 1062977070777794724) (lf 3244411)) (node (lf 118757524668552) (lf 125907840344261) (lf 16040911023) (lf 126456722931776)) (node (lf 125906229436549) (lf 6376005711) (lf 3547567) (lf 125906229436549)) (node (lf 3154436111) (lf 136903761928345) (lf 3227975) (lf 3154436111))))) (node (node (node (node (lf 141838207991812) (lf 91277957943850287122137102) (lf 6376104027) (lf 3539273)) (node (lf 7674566190327676371080) (lf 12953542837) (lf 108202919607636519910162470) (lf 3383707)) (node (lf 10404369013426501148690) (lf 125908377182341) (lf 130857723101360) (lf 125357748158536)) (node (lf 30239724216359) (lf 7449862223) (lf 3244301) (lf 30239724216359))) (node (node (lf 13221666949) (lf 106114751783081) (lf 68725718605853) (lf 3473751)) (node (lf 29138736029701) (lf 864793395117523100) (lf 66527500738601) (lf 92369446043676)) (node (lf 6375596047) (lf 127008023044231) (lf 2039929) (lf 6375596047)) (node (lf 127005875298439) (lf 941365585509941392) (lf 3211553) (lf 127005875298439))) (node (node (lf 22541666164741) (lf 12282405043) (lf 1826911) (lf 3375461)) (node (lf 99516071190661) (lf 106115691307167) (lf 16712016041) (lf 136350046027806)) (node (lf 10625612834976808796176) (lf 8560262142083443769540) (lf 2072701) (lf 10625612834976808796176)) (node (lf 8560081976655523119240) (lf 1531274456545656852) (lf 3162411) (lf 8560081976655523119240))) (node (node (lf 110512261111941) (lf 4228309043) (lf 59930162520133) (lf 3359091)) (node (lf 5838921735) (lf 1613893) (lf 1135037413527748780) (lf 138550545711156)) (node (lf 55528088969221) (lf 6241755205) (lf 211114555015232) (lf 55528088969221)) (node (lf 11879686309) (lf 122060287959238) (lf 3522871) (lf 11879686309)))) (node (node (node (lf 9798992004) (lf 12819226791) (lf 8255135771) (lf 3260747)) (node (lf 3422724115) (lf 16980074677) (lf 1071984270166999206) (lf 109960827043856)) (node (lf 51129237069845) (lf 56630151028807) (lf 1007667) (lf 1753174)) (node (lf 56627600613383) (lf 16040730831) (lf 3178773) (lf 56627600613383))) (node (node (lf 73735) (lf 106114751766697) (lf 12839492372788972978204) (lf 3195229)) (node (lf 46731190509573) (lf 35738356244535) (lf 128108608659657) (lf 109961632350236)) (node (lf 999903581619609742) (lf 1646665) (lf 2040024) (lf 999903581619609742)) (node (lf 22542605918217) (lf 5839151123) (lf 3260709) (lf 22542605918217))) (node (node (lf 40134926016521) (lf 12282388627) (lf 14967070935) (lf 3539301)) (node (lf 117110136283269) (lf 12819325087) (lf 68726792429645) (lf 105564391079976)) (node (lf 88521357631633) (lf 8560262142083443753096) (lf 16980599005) (lf 88521357631633)) (node (lf 385069) (lf 990910679573217428) (lf 3391789) (lf 385069))) (node (node (lf 24740957921293) (lf 104465887019174) (lf 13134568226422340206628) (lf 3375481)) (node (lf 1677893641) (lf 55530236715013) (lf 1958119) (lf 125356540198966)) (node (lf 99517413531813) (lf 14832771277) (lf 3227907) (lf 99517413531813)) (node (lf 15906218149) (lf 119311441764505) (lf 3522881) (lf 15906218149)))) (node (node (node (lf 2483200005) (lf 8781505959783715618958) (lf 14832853147) (lf 3211601)) (node (lf 945853788618653843) (lf 16980123829) (lf 1908841) (lf 100065759117336)) (node (lf 10478164982626875818004) (lf 56630687883271) (lf 1666398938913718322) (lf 2031736)) (node (lf 10847144912193109417990) (lf 16040845519) (lf 3293463) (lf 10847144912193109417990))) (node (node (lf 4765048839) (lf 12953460905) (lf 139103053717709) (lf 3211615)) (node (lf 83418980732527781374738436) (lf 11732417495893935570990) (lf 15638257833) (lf 136349911810076)) (node (lf 18144022437905) (lf 12101532526851584983048) (lf 8389615707) (lf 18144022437905)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 3227943) (lf 10920940892388331929608))) (node (node (lf 110510650499207) (lf 169328347856916) (lf 14966972575) (lf 3539303)) (node (lf 3691241497) (lf 7084410014100092207262) (lf 16980484325) (lf 138549740404776)) (node (lf 106113677893785) (lf 181425459019852) (lf 16040845503) (lf 106113677893785)) (node (lf 1433773) (lf 1761367) (lf 3277107) (lf 1433773))) (node (node (lf 95118293082253) (lf 104465887019174) (lf 1062977070778040484) (lf 3539321)) (node (lf 87971199090824) (lf 11953940561512800755716) (lf 1958063) (lf 109964048269376)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 3326211) (lf 125906229469349)) (node (lf 3288719399) (lf 136903762026697) (lf 3293509) (lf 3288719399)))) (node (node (node (lf 11074084997) (lf 35737416605737) (lf 9224371956933029675162) (lf 3473749)) (node (lf 46731190509587) (lf 12148121757) (lf 66527500755017) (lf 1245208)) (node (lf 8117288054694580748428) (lf 113812943986823) (lf 1859795) (lf 138553766936676)) (node (lf 127005875314855) (lf 14027432137) (lf 3244315) (lf 127005875314855))) (node (node (lf 891803995215036551) (lf 3959857203) (lf 995415378645057692) (lf 3514795)) (node (lf 117108525670547) (lf 12953575611) (lf 136904835899593) (lf 109961766567966)) (node (lf 35736342732825) (lf 119311039013063) (lf 2072827) (lf 35736342732825)) (node (lf 97318121808009) (lf 51132995510293) (lf 3375401) (lf 97318121808009))) (node (node (lf 92918464454789) (lf 12148170917) (lf 194620404039779) (lf 3211631)) (node (lf 5838725139) (lf 1441187619047604256) (lf 16980484269) (lf 1474612)) (node (lf 29140078370853) (lf 14631420108) (lf 15973728446) (lf 29140078370853)) (node (lf 3288703013) (lf 122610110881991) (lf 3473717) (lf 3288703013))) (node (node (lf 87420906365063) (lf 8254873627) (lf 1892455) (lf 3309947)) (node (lf 972865490711117960) (lf 125908377215173) (lf 16040714415) (lf 138551351017536)) (node (lf 810742502202318980) (lf 7449747535) (lf 3383707) (lf 810742502202318980)) (node (lf 7449468967) (lf 1117012018962530504) (lf 3342663) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2392c31107b5 0xb240ed4727848e 0x1a1432442bf857e 0x189634386248e53) (w 0x1a0a395c6870bc9 0x148424746838d0a 0x1cbe28d85588e5b 0xf0a398c53f0aa5)) (q (w 0xc041e847338752 0x28c12b4735819e 0x16e633085b88e6f 0xaf615e82c703b5) (w 0x1c02163c45d0905 0x1c12380c3fb07fa 0x1ce634f871707fa 0x1cc239dc0cb079d))) (q (q (w 0x554360473d89ae 0x4b6165812c8e7f 0x199e2bf86670a2d 0x1c323a0c2d503b5) (w 0x1c3a3a1c70507f2 0x15723a2c70507e6 0x189a3a3c4550596 0x11c2313c6550cca)) (q (w 0xb4c13847498a22 0x1d36342861c8e97 0x41a3a7c4c308e9 0x41a13fc40f04fe) (w 0x1d2c374440f83a6 0x4b60aa812c8ea3 0x1c4a3a9c2fb0799 0x164c07447558932)))) (q (q (q (w 0x1d5e26285328b27 0x9b23acc22f03b5 0x9b2100c20103fa 0x8f412c45e58bca) (w 0x15d62ba85968eb7 0xd5c2e6863b0c21 0x13dc0ed459783aa 0x1d7e27b85048ebb)) (q (w 0x1d860aa82cb05c9 0x1d8e2ee86850ce1 0x9d23b2c3b3079d 0x144c2384767833a) (w 0x1dae07286b88ed3 0x17722cac66d0b29 0x18fc2f0476d8d0a 0xf1412c876f8c42))) (q (q (w 0xfcc1fe87108ee3 0x1c2c1fa870287e7 0x199430f43f387e6 0x1c0e23883c50c96) (w 0x1882166c2cd03b5 0x8dc0e646218c7e 0x1dd60ab86f88ee7 0x19c20a6c14d0d81)) (q (w 0x1a1c32847778e9a 0x1dee28a83c48ef3 0x7322e6c5cd03a9 0x31407f477d8462) (w 0x8dc0e5477f82ae 0x1a142e047818992 0xbfc23c47838bba 0x1e1e1fb85308f0b))))) (q (q (q (q (w 0x15623c4c51504ad 0x13c346478b8a7e 0x1e36336856e8d1b 0x76a3c7c0070b96) (w 0x18323c8c28f0542 0x1e361ab80070f1a 0x9523c9c01b0369 0x19b43064795847a)) (q (w 0x1e6611e826c8f2f 0x1e6e14882a503b5 0x15da3cec16508e1 0x144423645778af2) (w 0x15ec30e86490782 0x15ee0b281b28af3 0x1492324c24d03b5 0x136423a479f8a82))) (q (q (w 0x1e8e1d483da8f43 0x14141c584e106bd 0x15140ed47a58a12 0x1ea61c585088f4f) (w 0x1672302c63f0c09 0xa6415e459d8afa 0xf023d5c15105ca 0x15bc00347ad85d6)) (q (w 0x15fc2f2456f8ae2 0x14241b884e68ae3 0xbac375457f8a0a 0x15f42e245e58dde) (w 0x179e2be85e68b8b 0x7522bec57d0bc5 0x172c0ea45e38f1e 0x1e3e02883368b97)))) (q (q (q (w 0x76a306c60d06ad 0xa340ed47af850e 0x42420f428d853e 0x11da084c54308a2) (w 0x1a142cc441f89ae 0x2ac12c45dd8bba 0x180e33286028f63 0x1662272c4e508ed)) (q (w 0x15a400347b38e9a 0x19942e145698ad6 0x170e2be87b08ad7 0x11e23d8c53f0ab5) (w 0x12a40da47b5860e 0x1dc04447b782ca 0x1ee611d82708113 0x1eda3ddc30707a9))) (q (q (w 0xb3c2b047bd80a2 0x1ba40cf86ce8f7f 0x1f0634385be8d9f 0xaa23e1c3b307c5) (w 0x15143df4285850a 0x1ebe14987ae8553 0x6ca3dfc1eb0555 0x144c23747c58b8a)) (q (w 0xdc428247c784b2 0x1440db47c98a12 0x1cce21687328f97 0xb923e6c4b90a59) (w 0x10b41e147cf845a 0x40408185968fa3 0x1f4e259852c8207 0x1a3e028804b0d1d)))))) (q (q (q (q (q (w 0xa26144829903b5 0x14c23a8c7510d79 0x3643a847d5897e 0x1f5e34286528ea3) (w 0x1f6617282c10511 0x1f6e3ec822d0511 0x19523eec22d0f5d 0x1f5c30e46558cca)) (q (w 0x19463e086508c3b 0x1efa325c6650c95 0x9ba332c2630502 0xb1413747bf8346) (w 0x12ac25087088f83 0x1f7e06583d08faf 0x1f8624a85190ab5 0x12523e7c2bf0f9d))) (q (q (w 0x156224ac46109de 0xecc3ef47e389de 0x15de2bb80068fbf 0x45c08d806f0205) (w 0x84c28341178266 0x1eba3f2c22d05ca 0x122a3f3c2e50582 0xb4416647e98622)) (q (w 0x1fae0be8262859b 0x9ba3f6c4e90ab5 0xb442ad87ef8422 0x117424247f18a7e) (w 0x1fd60f582628fe7 0x1c9a2f7c5f10bdd 0x117424447f7859a 0x1c9a3fdc3110ff3)))) (q (q (q (w 0x1fc43c847fd858a 0x1e9c2ad47f1848e 0xf4417f81808fff 0xaf4172480184c6) (w 0xa6c14581da857b 0x201605887d09007 0x200a403c4610919 0x841e84809845a)) (q (w 0xb0e16182748043 0x1e9a2d1c5f10b45 0x202e2af855d09ee 0x17d2406c2ad0ab9) (w 0x1e5e17b83570f2e 0x202a407c2470e95 0xaa627782a90e82 0x11ea3a0c7dd0fcd))) (q (q (w 0x15723eec5530a32 0x1f9e3d381db059e 0x1fea3efc3ef0fbd 0x3743a847fb8936) (w 0x15ce2b980068ea3 0x752003c56d000d 0x17240ea456d8b8e 0x171e2e781e483ab)) (q (w 0x81a0f2c5d103c9 0x175c12242078ba6 0x9162ec82448b93 0xd5a2e7c60906ad) (w 0x183c1ab45d18c16 0x175e30883568ba7 0x10421abc61306ad 0x18ac20845d98c52))))) (q (q (q (q (w 0x1826322845e8823 0x117a305c64308bd 0x19a428b445f8c82 0x145e33585168c1f) (w 0x14f2308c6810a79 0x19f429e46138cfe 0x176634385d88a7b 0x10422e3c6850b8d)) (q (w 0x1a1430744118d0a 0x166e31f859a8c1f 0x16322d0c5f10b41 0x17c40f2458d8be2) (w 0x81e2f8820683cb 0x15b22f8c6790bf5 0x19e42e7456d8cf2 0x117e33c845e8b9f))) (q (q (w 0x18ba2d6c67b0b59 0x19ec00345fb8cf6 0x75633d81d4800f 0x16da2e8c67b0ba1) (w 0x19b42fa45b78cda 0x17f633685fc8beb 0x174a2d7c6610b5d 0x18ec2fb45d38cc2)) (q (w 0x15ce31d85728bef 0x162a2ebc63b0bad 0x17b42d9458b8bda 0x16f62f685bc8b67) (w 0x9522f6c1650f8d 0xd3a314c1650ed2 0x602315c4bb05fe 0x60613187f5003e)))) (q (q (q (w 0x18a63b687290c51 0x95a317c19f0921 0xb34138463b8ec6 0x7841b485968c7f) (w 0x1b8a320c46f08e2 0x1412321c6dd0622 0x198625b864589de 0x1e2c2ae821305ad)) (q (w 0x5d413142d78a7e 0x19ae173846c8cd3 0x2024336c2c905c9 0x17cc17a46799006) (w 0xeb41d5878c8cf7 0x3c43d983c68cfb 0x1d343bd82568cff 0xfb429746818eda))) (q (q (w 0x6240c785e28d0b 0x1b7629f855c8d0f 0x1fca3bdc51b07c9 0xeec04b47b3831a) (w 0xb2c35d40978496 0x113c1af47c7858a 0x204623386669013 0x1d4a409c18d0911)) (q (w 0xb4c36e4753886e 0x173c32c84d4902b 0x18562e78614902f 0x17e240cc1e109a9) (w 0x206e00c82f50aee 0x202a40ec4ef0f15 0x2086162881f8526 0x15e2411c5130911))))))) (q (q (q (q (q (q (w 0x1222267c4cf05e2 0x7dc3f94579806a 0x2a4078482583f6 0x192c3394827808e) (w 0x20a622e852908de 0x15e2415c3870905 0x19d429445798066 0x13bc3d8482d8b36)) (q (w 0x20c6156826c905f 0x11b2419c4ef0a11 0x414095483588ba 0x20e614b86e8906f) (w 0x206a41dc24704e5 0xdb4236481b877e 0x20fe277855e907b 0x15e2420c7c704e1))) (q (q (w 0xecc1e9484388ba 0x211e0288338908b 0x1bd2424c0170369 0x13bc249484b852e) (w 0x213611681da8927 0x3c2427c0730231 0x12d4249482d905a 0x114c27a878a90a3)) (q (w 0x14a432a867290a7 0x19ce0c282768cab 0x1732335c66b07a5 0x123a42ac21b043e) (w 0x202a0d1c4f30346 0x1fd440044f3857e 0x200639a824b0182 0xc8442bc3b307c9)))) (q (q (q (w 0xa84166855c90b3 0x6140da485b8a7e 0x217e2e2827710bb 0x1532430c3ab0781) (w 0x77c431c46f0a1a 0x2196341872903c2 0x1ffa433c29309e5 0x1ffe119822d057e)) (q (w 0x12743d983830911 0x1f22434c18d08ba 0x13bc3ff84b509de 0xe741cf835e90d7) (w 0xf441b9830890db 0x2c060886f879e 0x1e2c10987e68017 0x1492438c2a10dba))) (q (q (w 0xeec1f448738a7e 0xecc1f683e28777 0x1c9c2aa852490eb 0x14bc25983dd08c6) (w 0x202a1eec2470a5a 0xa7c146855585aa 0x15c62b885be851b 0x16fe1d983ed079d)) (q (w 0x21de39382950d55 0x21de43b82c90f5d 0xafa426c2331099 0x147413148798542) (w 0x21f618d835e90f7 0x1aaa060c0c107a1 0xfc43ab487f8546 0x220e27b855a9103))))) (q (q (q (q (w 0x221626e84370e61 0x221e27b82d50ab5 0x13143c348898f22 0x223603f80849117) (w 0x223e159819104d9 0x22461bf837b0905 0xf1e17980a9078d 0x1102449c3f50a5d)) (q (w 0x154a220c44506b6 0x13bc3ff444589ae 0xc441758336912b 0x226626c850a912f) (w 0x226e3d884f71005 0xcaa44ec05b001d 0x1b5244fc3e30722 0x123236ac6d1093e))) (q (q (w 0x17cc17b48a189de 0x118423b48a38ad2 0x1fbe10987ee914b 0x15da43cc8791135) (w 0xd5c453c0d501b6 0x22ae262852c9153 0x14c2456c3b30799 0x12fe25f853187e2)) (q (w 0xb2c2af820d0511 0x1fbc3d347ab8f56 0x1e9e166855f0aba 0x102e203840b0785) (w 0x95a457c4610a49 0x9c1e748b1847a 0x10042974027879a 0x1d5e1fe87568803)))) (q (q (q (w 0x157a459c76f04ad 0x22de16488b589ee 0x123245cc66f0a51 0x95a45dc4fb063a) (w 0x22dc40148bd8162 0x22fe04c8256916f 0x3ea460c1ef02fd 0xfbc3b248c382aa)) (q (w 0x231617f83d08ecb 0x231e27a84570abd 0x221a31dc63b0a51 0x15f432748c98a7e) (w 0xf8c1c883e49197 0x199c2ed8256919b 0xf3c1b983d0919f 0xfee1fd852e91a3))) (q (q (w 0x2282469c4e90905 0x131c29648a188c2 0x235e02c81ca91ab 0x1d4e1d983eb0ea5) (w 0x14a246cc39d069d 0xbfc1ea48db8956 0x2ec04b48dd8196 0x237e2538528812f)) (q (w 0xb921e7c3b7079d 0x82c28348e1857e 0x23961db88c491c7 0x157a3bbc7770a51) (w 0xf8a1c7c38d071e 0xe7428448e78772 0x23ae11e873691d3 0xe7425d82ff068d)))))) (q (q (q (q (q (w 0x57423e431b8636 0x23be27c850491db 0x141a265c1ab0995 0xfe446e48f1871e) (w 0x23ce164888291bb 0x22b23b2c0cb0ec9 0x147c23a48ad85fe 0x11e4460847491eb)) (q (w 0x2f447248c18a3e 0x23de26d847c91cb 0x9ca47cc2c504e9 0x2ec13148fb833e) (w 0x7b40bf48fd82ee 0x23fe26d847683db 0x178a480c2d304ed 0x9b444782af011a))) (q (q (w 0x1d6611387588bc7 0xd3c1c980390659 0x6bc19b488f868e 0xd5a481c7fb0622) (w 0x5fa1b6c36d080e 0x7fc0ca49058052 0x18ba483c4830912 0x2cc2bb490988c2)) (q (w 0xb343d8490b8142 0x7c414081da921b 0x31c3fa490f8aa6 0x12c625889089223) (w 0x24262e680e70ae5 0x1fda067c0cf0cd1 0xbac23846698fea 0x24561d2834e9227)))) (q (q (q (w 0x22e248bc7770785 0x148c131472b8e56 0x20061db88008a47 0x1eba45cc13d01e1) (w 0xf4a3e7c2930f9e 0x13d4474491985fe 0x246e2be825491d3 0x247e294891d8cee)) (q (w 0x3ec07b806b07fd 0x24863b783c281f7 0x2432491c2ad105d 0x22b2492c4df09de) (w 0xfe447248ad87d6 0x1fe624c87f891cb 0x210a493c4990fe5 0xfac18d48438932))) (q (q (w 0x20a624c88288637 0x23f2494c1570fb5 0x12743d948fd8496 0x2e1db800a8f67) (w 0x1e72267c429099d 0x1f5c36a479d88ba 0x1a3c346869a8dab 0x1a3e11e891a8d1b)) (q (w 0x209410185710365 0x15c63d9818d093a 0x642bc808d0ae5 0x1db4394825908e2) (w 0x59422e823d0b82 0xeb428b47d7893a 0x20642b982f50a6e 0x1904009833306d2))))) (q (q (q (q (w 0x1a3c327847108de 0x1f5c0da81b30062 0x17342b685f70cb2 0x63424e848910d2) (w 0x59411e857108ba 0x14ec1d88516875b 0xbd433e85168763 0x183440b85f50a72)) (q (w 0xeac33d42f586d2 0x14ec1d885170ad2 0xda40f083ad05ea 0x193c238846f0666) (w 0xc40d988690d1e 0x63424e8489036a 0x5ac12c41e188ba 0xeae3b7825c85eb))) (q (q (w 0xeb62a984210786 0x11c21d8c61d0ff5 0x1de4301864b1206 0xea43d6861b0c3e) (w 0x232c238451788ba 0x164007456d84b2 0x17d618884828ae3 0x1bb438a87b30da5)) (q (w 0x17d622e85f48c07 0x1b9c37a880f0d91 0x187e18a878c8c3b 0x1132320c3db01aa) (w 0x19ee2e886598c6e 0x19f61ab84230781 0x1f5e2b4858f0169 0xc343d1837d0671)))) (q (q (q (w 0x205e0ef816c8f47 0x1ebc108c2110ab5 0x18c17082e30386 0x3dc06781750a3a) (w 0xf4a067c0cb00c6 0xc241e949038886 0x70c0cd87ae9237 0x3c02c80f705c6)) (q (w 0x33c06582630496 0xd6c209891a8497 0xc24481491b88b2 0x1c52184c35906ba) (w 0x13fc22c490388ba 0x14942ad855d076a 0xc26184891a9257 0xc2428d851f1255))) (q (q (w 0x1ebc14a8297103e 0x33c065824b04be 0x97e17083ef07f2 0x5dc007819b0385) (w 0x33c07a825f11fa 0x238414387590f5e 0x97e14387590526 0xa1c3ac82930579)) (q (w 0x97e12f8155057b 0x33e06788d7001d 0xc2617181bf01fd 0x72c067806b0015) (w 0x32c12f830902ee 0x32c0de80fc8017 0x3f2067c24b04be 0x92c067800b0382)))))))) (q (q (q (q (q (q (q (w 0x1f5a005c25f0196 0x33e06e80e101ce 0x11620e0c5ff0631 0x30c007424b8826) (w 0x1f409540b98172 0x167c10288368187 0x8162b9856f0b9a 0x140a12fc5690b01)) (q (w 0x962184c4dd073e 0x7c0e2458182ca 0x242c304481f8396 0x164a41bc3110626) (w 0x2343eb4593800e 0x9c40cc864891af 0xb342b0464984ea 0x27c174878c8ac3))) (q (q (w 0xea439983c1015e 0xf52470c313061a 0x246e18080c907f2 0x123a495c0390651) (w 0x5940dc448f895a 0x18342fe8318925b 0x237c3e286768bfb 0x24be0c687988f8b)) (q (w 0x1c92498c18d036d 0x15dc0e046278c4e 0x11dc48284748383 0x8fc12086868e4b) (w 0x24ce175879c920b 0xcaa12fc25f00a5 0x57412a4935807a 0x24e62518516926f)))) (q (q (q (w 0x15ee2bd86510fe5 0x95249dc15d04b9 0xec195493d82ca 0x25061628270927f) (w 0x9524a1c2eb0789 0xbac3404945847e 0x108c43046818156 0x87c0dc494785d6)) (q (w 0x18541cd494982c2 0xf6406e89068c2b 0x11c2421c45d1086 0x1fe20b3c16705e6) (w 0x252e0c78907862e 0x25362e5818b0add 0x12123ddc0cd0f75 0x8ec339494f8a1a))) (q (q (w 0x15f42e282550366 0x1d2617587488ce7 0x6da4a8c0b30add 0x254e18c8031006e) (w 0xea41ed803511ad 0x2556294866f0c4a 0x21824abc8a30781 0x17e41ab82f7080e)) (q (w 0x206c13e85d890c3 0x135429d846d0cce 0x229c32e845d0c82 0xea4312809b0152) (w 0xbc441e83c084fb 0x6dc13e868688db 0x26c05480ef1292 0x176607682de84fb))))) (q (q (q (q (w 0x14f6206853d04f6 0x176240dc85b0e31 0x14f4333824504f2 0x17142f7832f04fa) (w 0x117423682510cee 0xea4338874d0e52 0x252c054856f0ae6 0x1c54294866f0ef2)) (q (w 0x13b213cc09b0ac6 0x6b43f987f90706 0x197433188191052 0x1de445381ad904a) (w 0x117423680a90cde 0x14a4338874d0e52 0xbdc33e427d8752 0x2404360453d8bf2))) (q (q (w 0x1fcc0c286030bb3 0x8ec12281d309da 0x10bc1aa84090cce 0x229c2b986350cc6) (w 0x35422e82510ef2 0xf0c1b380d90cde 0x1d341d483c505e6 0x199a33ec5290ce2)) (q (w 0x252c33e47f38812 0x19f6294866f0ef2 0xd5c32083151055 0x158c33e8425114e) (w 0x1de4312845d1296 0xbcc1e183670cde 0x19c43a683a9078a 0x190636987150a52)))) (q (q (q (w 0x174e2e98633085d 0x229c2058635085d 0xd9c337862507b6 0x1d341d483c3078a) (w 0x100c1a546338ce2 0x100c48a86908cfb 0x18cc09f80f10096 0xef4293867d0616)) (q (w 0x19dc2ce80eb07ae 0x1d341d483c505ce 0x1fe625a85290ce2 0x254c40cc355085d) (w 0x4fc2ff86350c66 0x1fe402080f1114e 0xd9c33b85c50b3a 0x1d341d483c3078a))) (q (q (w 0x158c23f85290ce2 0xea41e282f305d6 0x17fe29486710e9a 0xf6c223881b0dd9) (w 0x3c4020867d0616 0x3ac1eb852705ba 0x19dc2ce83bd096a 0xf14173866f0c4a)) (q (w 0x14a4338874d0752 0x17fe32085ff0ac6 0xea41e282eb0e09 0x17fc29486710e9a) (w 0x9e438245ff8da6 0x225a13cc47f0bfe 0x158c13e463380a2 0x181431985ff04f2)))))) (q (q (q (q (q (w 0x20ba13cc5290cea 0x1b0438c871505a6 0x9e42b180d90dda 0x3843c642798da6) (w 0x9e606e827884fb 0x17fe35587fd0d59 0x1be2319c85d1201 0x1ff43764641852e)) (q (w 0x9e613c86f90d57 0x6d40dc81f7032d 0x1fe641086ec8d5b 0x91213cc0dd04f1) (w 0x199c40dc16d03a2 0x16d42d884090d5a 0x1824028830d1152 0x229c45180070ae6))) (q (q (w 0xf6c06d80d501ba 0x1242414c3670c4a 0x1bdc0da84af030a 0x20a417680130036) (w 0xf6c18586fd08c2 0x124637d86250752 0x228c009801b0c65 0x1af412384910622)) (q (w 0x19dc2e282510dd2 0x36406d80d501ba 0xd9c337862507b6 0x1d341d483c3078a) (w 0x6e2248c5290ce2 0x4c00d882705ba 0x1bde18888a30c67 0x1b24415c2471201)))) (q (q (q (w 0xd9c37b483d8dea 0x1bdc31988288def 0x9441e183c50922 0x1d3433b85c50b3a) (w 0x18941d483db0ce2 0x36c06a85290cde 0x6dc0e781968923 0x18ce356881702da)) (q (w 0x7440e782b905bd 0x176215cc81702da 0x20f22ecc87f048e 0x6d40c285d90ac6) (w 0x17a42d886f90572 0x3b407780070ae6 0x94424880a50152 0x19dc2e285ef04f2))) (q (q (w 0x36406d80d501ba 0xc4445144918a52 0xf6c06d80d51052 0x17fa2ecc3670c4a) (w 0xb0c36446f7852a 0x16f435642c38dea 0xb0c39988768d93 0x4c00d81b5030a)) (q (w 0xf0c1e282970bb2 0x1d3433b85c504a2 0xea406c80dd0ce2 0x1bda414c5290cde) (w 0x124416c8829014a 0xd5a248c27901ba 0x229c451884706fa 0x1af237bc3d901aa))))) (q (q (q (q (w 0xb7435ec6e91056 0x61441380d901ba 0x171400d81b9036a 0xf0c1b386f70026) (w 0x102c33b859d01b6 0x9e433a86050922 0x19c43a683a9078a 0xa5c16148298a52)) (q (w 0x61441488770fa2 0x1bdc009801b036a 0x171413c80dd01b2 0x124420586750c0a) (w 0xf141b3867701b6 0x19c43a683a90786 0x158c35e42c38a52 0x10bc1c3848b030a))) (q (q (w 0x1de4338874d10c2 0x18b42bb80d9014a 0x16c4319866f0ad2 0x26c00385b50ae6) (w 0x171406e80db0152 0xcdc20382510cee 0x14a433a8605077e 0x1132414c3d901de)) (q (w 0x101c414882b86a2 0x1c31b80d90922 0x36c16180a90136 0x88c1cd482984f2) (w 0x211c37c82b90372 0x36437b88a306aa 0x16c430b85e907b2 0x37406d80070ae6)))) (q (q (q (w 0x36422642b984a2 0xd4c06d80070c6e 0x20a41e082b906a2 0x17142f782790752) (w 0x1814338874d0cee 0x2a424885290cea 0xb0c07780ed0136 0x3b60a886c08137)) (q (w 0x20aa077c0dd10ed 0x3bc04d415186a6 0x1c6204dc2c3014a 0x18ca077c7130e7a) (w 0x1c2b985b50b62 0x24c440b81b484f3 0x15cc0e085b1031a 0xb0e25d867c8573))) (q (q (w 0x12460da8817036d 0x1b4a2f4c87f0de9 0xccc451409b8136 0x59412e46178026) (w 0x15f4415c6df1053 0x211e2948677107b 0x1bfe0fa879b0dfd 0x1bd442ec4d70fb9)) (q (w 0x1f2c0c282730dde 0x8fc2e686ff10aa 0x10bc20486670476 0x229c31a82e70842) (w 0x5742b9860b021a 0x228c18886ad02be 0x35430b80070b6a 0xd9c31283db01b6))))))) (q (q (q (q (q (q (w 0xf141e185d901ba 0x19dc2e286710e9a 0x1bfe1d485290cde 0xc3437f84231151) (w 0x36c06a88471146 0xd9c337862507b6 0x1d341d483c3078a 0x22a237fc5290ce2)) (q (w 0xf6c18687cb884a 0x211c45186b10752 0x189406d80d50dfe 0xf0c1e283670cde) (w 0x14a4338874d0752 0xb7412e86da8dff 0x21de29486770afa 0x6e243fc25d0dbd))) (q (q (w 0x4c00d882710ee 0x16741d483c50dfe 0x19c43a686770b8a 0x2ac36f46ff8a52) (w 0x1bfe04d86ff104f 0x8740db81fd0101 0x1024333823f0b9a 0x1f2c2178075028e)) (q (w 0xc3430586ad02be 0x228c07883110662 0x167442385d90c2e 0x37433b858d0b8a) (w 0x18d42b982d901b2 0x1c2da85a7114e 0xf6c06a85690b0a 0xd9c06d866f0c4a)))) (q (q (q (w 0x1d341d483c3078a 0x22a2040c5290ce2 0x108c41588a3061a 0xf0c1e283670102) (w 0x19c43a686770afa 0xea41ed80db01aa 0x209c294866f0c4a 0xf1400d887e8103)) (q (w 0xea437f80810152 0x19c43a686770afa 0x1bda040c09b0a52 0xf141b3840b01b6) (w 0x181441e83a90786 0x19dc338874d0cea 0x206040809b0a52 0x20206dc5730489))) (q (q (w 0x1b7a040c09b104e 0xf1400d825d0136 0x15f41d480810152 0x14a4338874d0cee) (w 0x26e0b4825c8103 0x1b4a054c4b50cf9 0xa8c38c41478102 0x109421186df0d62)) (q (w 0x9160a3869e83fb 0xcc6376880f0d81 0xd5c2bb80e101be 0xbcc01a83c306ce) (w 0x14a4338874d078a 0x2ec007459d8752 0x9cc48887f5034e 0x169e38a82470fee))))) (q (q (q (q (w 0x1b022ecc53f1111 0x169c37680e51112 0x167418a87190a7e 0x7f4337862507b6) (w 0x14a4338874d0786 0x167636f82450752 0x15dc04885490ccd 0xd422e831506ae)) (q (w 0xe7c0c083488cfb 0x394360810906be 0x148428f85a70dda 0xde425a84ef091a) (w 0x31433e85fd0e2a 0x1ccc36f87050d62 0x10840fe82450b3a 0xc2c1e1836705ce))) (q (q (w 0x19bc31283db006a 0xf1417582f308ca 0xea429486710e9a 0x7f614a86b08303) (w 0x18342d585b70c65 0x9a424844658b9e 0x16f4319459d8cce 0x169e22f86090b56)) (q (w 0x38406f83310dbd 0xcc601a83671146 0x169c333840908c9 0x1672048c2790122) (w 0xd5c30485b10812 0x24407085770ae6 0xcc418683330622 0x24601a83670752)))) (q (q (q (w 0x1b82198c2730bd1 0xcc2232c6e70e7a 0x102421286670476 0x40c158812a8663) (w 0x10bc074807d026a 0x165c31685950b16 0x1f62e7860d06ae 0x6d424086c90c11)) (q (w 0xac4080812a8903 0x15d421780e9026a 0x16d42dd85fb03aa 0x1f41c283150d5a) (w 0xd41d484810662 0x88c0da818503ee 0x124a03ec1b9043e 0x1c4c3828715095e))) (q (q (w 0x119403e818d03ab 0x6c0da81850df2 0x24400182ed0026 0x108433b85a30b8a) (w 0x18941ed830b06ce 0x1f61d485290cde 0x314048c2470cd1 0xcc636d85ff0dd2)) (q (w 0x1e4c45144818ac6 0x124e30b8311031a 0xbb6176830d0f19 0x6d40eac18503a9) (w 0x124c17688a30036 0x108c24080e10c2e 0x19dc2e2807d0e66 0x1d341e183c506ce)))))) (q (q (q (q (q (w 0xf6c01a830b0ce2 0xea4294866f0c4a 0x1f60a381810d3e 0x60630e86410dbd) (w 0x120636f82970e31 0x1ccc249c1fd0dbd 0x19c43a6807d0902 0xb040ed407d8a52)) (q (w 0x10ac3c642bb8576 0x21222c5c0af084a 0x5c0dc45958022 0x20ec376459d8022) (w 0xc3430a833a8b4f 0x6d40c285a68b7b 0x17144aa8011002e 0x14a2d3c5290cee))) (q (q (w 0x65c42a81b70106 0xc5409582b50562 0x162c1bd8385061a 0x1c2b985830b6a) (w 0x444089810f0b26 0x171404685a7015e 0xd433b858d0b46 0x14a4337862507b6)) (q (w 0xa8c35840538752 0x160e42887048227 0x10a421185bd0e2a 0x6140c681130e32) (w 0x5c2ce81b50446 0x17141df89550022 0xc2c33a86050cee 0x189402983a907b6)))) (q (q (q (w 0x18222cec5290cde 0x162c2e58161062a 0x9ac30981b30cce 0xb7c15782b304ce) (w 0x10b421281110752 0x2bc2b9856f0aee 0x1b02088c035011a 0x1c64212c0e50bb2)) (q (w 0x1be4029859d085a 0x172a029c07d028e 0x12ec321421d843a 0x169e23d847d08c2) (w 0x16f619983110d59 0x17922e7c08304bd 0x249439845d98e7a 0x176442e85e58e36))) (q (q (w 0x12b445045d985ce 0x176438f87230bd3 0xcbc18882ed0846 0x10840ae81651146) (w 0x15f412e830b06ce 0x1d341e183c50cee 0x18941ed80350ce2 0x17661d485290cde)) (q (w 0x9722fdc24104ad 0x15f42fd85d902c6 0x176603e85290cee 0xad412f813b05bd) (w 0x15bc42a85cb036e 0x179437745fb8ae6 0x17ee34385fa8bcb 0x3ba2fec73d0e25))))) (q (q (q (q (w 0x184e2b1842102ca 0x1c8a2f2c73d0bc9 0x185e38f8495892a 0x21540d981850bca) (w 0xc4412a8563047e 0x14a433b857d0b8a 0x28405985730616 0x19cc37a45e58842)) (q (w 0x4ec16f82ad0bfa 0x8fc42a81b904be 0x158c2b985c50bde 0x28405985e504aa) (w 0x108429486770afa 0x14a433886130c52 0xd405080b30b26 0x15242b245e5877e))) (q (q (w 0x1a2c1d488370cce 0xc54305461384a6 0x10a42a4853d0cce 0x184c2a4c5650752) (w 0x19c43a6866f04a6 0x2cc05085730a52 0x1832309c90b0d16 0x1594316c4290846)) (q (w 0x1a2c2b7830d0c67 0x190e05080b31216 0x7562e281d50365 0x75410ec2210439) (w 0x14f418a86ad04be 0xea411f85650852 0x15bc18586710e9a 0x1c2da890b0d16)))) (q (q (q (w 0x184c32180a10166 0x152429486770b8a 0x19c43a6866f0c86 0x2cc05085730a52) (w 0x1794314890b0d16 0xd42948671077e 0x14f62b1861683ab 0x11ec230879b0d69)) (q (w 0xb9c38985e589ae 0x6dc0fa81850a7a 0x199c29d88550b96 0xccc41b82e90c1a) (w 0x2c41d4830d0622 0x14a433b85c50cde 0x94c0af815d0616 0x135c25d847c8a7b))) (q (q (w 0x57438987050c27 0x15cc2b7853d0e32 0xb9c01a80b30142 0x19c43a681d50782) (w 0x14f62b183a90a52 0x8fc42a85c70bf5 0xdac0e082550ae6 0x16f4451835106d2)) (q (w 0x15f42e285ef0a7a 0x1c2da85930cee 0xf0405080b3006a 0x14a4338874d03aa) (w 0x48c208453d8752 0x4ec18a82df06ae 0x6cc0e7825f032e 0x11bc42a84d50372))))))))) (q (q (q (q (q (q (q (q (w 0x17bc2878513047e 0x15cc2c986770b8a 0xd400385b50cba 0x954338872902ca) (w 0x14f40b282eb05e2 0x242c33b857d0ac6 0xf0405980a1006a 0x19bc31283db03aa)) (q (w 0xea429486710e9a 0x199c29b85648277 0xc3441b82e90c1a 0x1a6a0cbc2530752) (w 0x3dc161441181ee 0xc2c1eb83bd0a4e 0xb9c337862507b6 0xea4338874d0782))) (q (q (w 0x10438984110082 0x7ec10281b70262 0x172c34384850406 0x15942a685390a1a) (w 0x1a0c33b85a30b8a 0xd4c2b785930ef2 0x228c1a881c106d2 0xd4338874d0782)) (q (w 0x14a4337862507b6 0x57c0cb81fb8752 0x2cc050856f0132 0xf0401a890b0d16) (w 0x19bc31283db03aa 0xea429486710e9a 0x1bea102c0b10276 0x1bbc35086b31252)))) (q (q (q (w 0xda40f281fa8587 0x16d42de88a306d6 0xd433b85c5000e 0xf04337862507b6) (w 0xea429486710e9a 0x16d42de81fa83cb 0x19c43a683c1000e 0x19bc31283db006a)) (q (w 0x14a433b85c50752 0xadc0a580c283f7 0x7440e78221020a 0x164c2d181e503f6) (w 0x16a42cf85890bd6 0x228c1a983510ade 0x171400385b50b7a 0x18941ed80350cee))) (q (q (w 0x19c43a683c10cde 0x26410283a90a52 0x2cc01a890b0d16 0x18941ed81d50142) (w 0x4ec1d485290cde 0x8ec13940c38162 0x6cc0c2857d04aa 0x1bb429486770b8a)) (q (w 0x17640a380c302ca 0x7dc12f81b4820b 0x52e2b785cb043a 0x15940828865128a) (w 0x15f42e280a10166 0xd4485868b0cee 0x30c17581650276 0x18941ed81d50782))))) (q (q (q (q (w 0x1d340a385d90cde 0x30e1d485290ce2 0x1192082c25f0d59 0x46209dc42100a6) (w 0x78c091c2df0246 0x75609a816d102e 0x97c041812505bd 0x462092c1350372)) (q (w 0xdac09288550202 0x7542de88a306c6 0x15cc09a85b50b62 0x6446b8593000e) (w 0x30c0a3813b0782 0x1764046856305b2 0x16342d085c50bde 0xd4338874d0cee))) (q (q (w 0x14a4337862507b6 0x248c37141258752 0x1b9c1c283150256 0x234029810f0b16) (w 0xf6c01a86770b46 0xea4294866f0c4a 0xac415a85ca821f 0x4ac09a82de8257)) (q (w 0x404427412b8ade 0xbc409588550446 0x4d42c3810f0782 0x235c2c9856f0ae6) (w 0x30c0a3801702c2 0x1764046856305b2 0x1d3433b85a10bde 0x18941ed80350ce2)))) (q (q (q (w 0x4941d485290cde 0x30c02986de8203 0x1bc091405385b2 0x2340dc812b04be) (w 0x6b4082406f826a 0x1c2da806f0446 0xbc446b85930aee 0x14c1e087ad0032)) (q (w 0xf6c01a81250202 0x16843a686250ef2 0x19bc04685ef0b8a 0x158c29486770ce2) (w 0x30c2ec81470752 0x15dc3458564806b 0x1be29c854c80a7 0x40637c86ab0dbd))) (q (q (w 0x206201ac0350186 0x173c0db40c386a2 0xbb430587f2820b 0xf0c1e2816506ce) (w 0xc441d4823d0eb6 0x1e640d7833a821f 0x184421782af06ca 0x59441b86670812)) (q (w 0xefc31a823d0752 0x61c10082068247 0x14ec48488550566 0xf0433382e905da) (w 0x13ac0878123106e 0x1d342f3830d0622 0x19bc33a86050ce2 0x15dc33185730752)))))) (q (q (q (q (q (w 0x14a433b857d117a 0x48e0af8165047a 0xf0c1e283671145 0x4ae0c685e2824b) (w 0x6b61a880c312ad 0x48c092812b0382 0x22f43ca816502be 0x19dc2be85e70ac6)) (q (w 0x14a411e86710e9a 0x48e2bb86350752 0x496186868b0c65 0xf043d6819704a9) (w 0x19dc2be810f024a 0x19bc11e86710e9a 0x15cc2b783a90a52 0x43e09185770d16))) (q (q (w 0x15cc337823d0a91 0x43c09185770d16 0x59429486710e9a 0x65e2a8847a824b) (w 0x14e424282031211 0x24bc029854d0a1a 0xd441b481c1031a 0x57c09283c11146)) (q (w 0x1de434185e702ca 0x1d3408781230cde 0x39c29486770ce2 0x15f412a83a901c2) (w 0x14e294823d0cee 0x43e05981630eb5 0x48e2bb86350359 0x19dc2be810f00a5)))) (q (q (q (w 0x232436240538a52 0x169c0cb84610f22 0x1c4c185849509ae 0xccc0db818501de) (w 0x205c2c583c105ce 0x171407283a902ba 0x14a4338874d0cee 0x3842b9830d0b62)) (q (w 0xf02077c31101ce 0x4960dc83330b16 0x9a408c827f0ccd 0xccc17481b500e6) (w 0x88c16e813b0782 0x161c2d080e505b2 0x15cc305856f0b3e 0xc3407781250622))) (q (q (w 0xf6c029807d12aa 0x1714338874d0c4a 0x19bc07080e70cee 0xea40a380350a52) (w 0x39c2bb868b0aca 0x15920cbc03501c2 0x3bc0928197043e 0x19c43a686770b8a)) (q (w 0x1a2c029807d12aa 0x3840a380e70aee 0x19bc31283db061a 0x3be1d480350a52) (w 0x9a4333853711c1 0x10b41e083330922 0x19dc2e2860b01de 0x1f44aa86710e9a))))) (q (q (q (q (w 0x3842b985b100a6 0xf6c18880e7028e 0xd4294866f0c4a 0x162c3d640ef8752) (w 0x39c070830d01de 0x51c4aa86710e9a 0x18941ed805300fa 0xd41d485290cde)) (q (w 0xf04088856481df 0x6340e083511146 0x1a2c1d4816d0366 0x3842b985b10aee) (w 0x50408c412581ce 0xd4c15c810704be 0x4441e088a306a2 0x17bc072866f0752))) (q (q (w 0x1d3433b85a10b8a 0x15bc2cf85290ce2 0x78c2b280e701c2 0x38407385770d16) (w 0xf6c4aa812503a2 0x19c43a683a90c4a 0x19bc33b85ef0b8a 0x184433341078a52)) (q (w 0x9a40e0860b06aa 0x74408381b3031a 0x19dc2e285ef024a 0x18941ed86710e9a) (w 0x25541d485290cde 0x39c07085730aee 0x4961118564820f 0xf6c02982d90275)))) (q (q (q (w 0xea4294866f0c4a 0x120437c413b806a 0xd4445183c10276 0x41c092825f0572) (w 0x19c43a686770b8a 0x18941ed805300fa 0x1a2c1d485290cde 0x39c0a380e10aee)) (q (w 0x253a083c0ef006a 0x5b40e7854d09da 0x63412f821d0366 0xda40e082b900de) (w 0x10b41e088a306a2 0x1d3433b85c5020e 0x25543bc86710d06 0x18941ed805300fa))) (q (q (w 0x15bc1d485290cde 0x15cc2d885770cc6 0xd4073814701c2 0x99c16f410781de) (w 0x5842b2812b0282 0x63449887c504be 0x4962bb868b0382 0x99c13482070b95)) (q (w 0x160c301412b8486 0x9ec09dc26d030a 0x15dc18582650c22 0xe0c1aa80e101ce) (w 0xb7a0cbc3a907b6 0x6cc12f826b0282 0x199c23481b90283 0x15bc3bc812b032e))))))) (q (q (q (q (q (q (w 0x41c09283850706 0x38407385e701de 0x17bc2e281110782 0x14c03e89550cee) (w 0x51c337862507b6 0xd429486710e9a 0x5044a441118752 0x39c070811102c2)) (q (w 0x255433b85c50bde 0xf6c029807d028e 0xea4294866f0c4a 0x159408380ef006a) (w 0x38407385770d16 0x13b43d94111806a 0x4962bb86630382 0xe0c42a82430275))) (q (q (w 0x99416d821b024a 0xc2c3bc86770bce 0x14a4337862507b6 0x41c07785730752) (w 0xd407080e70222 0x39c2bb868b0aca 0x1532088c03501c2 0x9f43e2853708d6)) (q (w 0x18941ed81c1031a 0x61c03785ca8257 0x6e40db816108d6 0x3de39f80f68277) (w 0x3dc34d80a90d45 0xc5437c813b0082 0xf5c1de85270256 0x1a0c33b85c501ca)))) (q (q (q (w 0x19bc31283db0616 0x39c070856f0132 0x10b41e082e7099e 0x14a4338874d12aa) (w 0x209409240a98752 0x103c08c412b8382 0x1ce0a48073044a 0x90c03785391021)) (q (w 0x4ac1aa8073043a 0x133c1e080a910ca 0x41c0888563085a 0x19dc2d080e501de) (w 0x1de433886830e9a 0xf6c029807d12aa 0xea4294866f0c4a 0x17542d4859f0b0e))) (q (q (w 0xd407380e10ade 0x124c37c4073828e 0x2a42ce86de8153 0x1cc00c80af0782) (w 0x18941ed805300fa 0x14a4338866f0e9a 0xd60a383a9006a 0x17f2029c5ff0d51)) (q (w 0x1f638c80738842 0x19c43a683a90786 0x24ec3ee40ef8a52 0x574309410789ae) (w 0x8fc17482550e0a 0x15dc2b9885506ae 0x48409480e305be 0x112c17380a10166))))) (q (q (q (q (w 0xa043ae41118892 0x184c0f5880b0f16 0x13dc24185e48233 0x11ec283845b09d2) (w 0xce410c815d0732 0xcc01781b7036a 0x44426b83d90b26 0x1de422381190e0a)) (q (w 0x2c417380a10166 0xea403983c10e26 0xd5c071890a8223 0x112c22482e90253) (w 0x17bc08887188257 0x1d3433b857d0b8a 0x19d4302866f0ce2 0x51c01a80ef0a52))) (q (q (w 0x1bb440a86c08223 0x112c22481288283 0x111c17881410253 0x52629486710c52) (w 0x1c620cbc02f0369 0x15f40a4c8290292 0x6b601a85290cee 0x4420cbc033032d)) (q (w 0x41c3894111835a 0xf1421082e70e32 0x1b720d6c3a90786 0x1c120e0c6f90f8e) (w 0x70409587130232 0x70638c82e7088e 0xea40e0807d0781 0xd40888149035a)))) (q (q (q (w 0x19dc2be86710e9a 0x8c0f6407d8a52 0x52616286dc8223 0xbcc1b682410aed) (w 0xf0c1e285ed04b2 0x112c2c941ad82ca 0x6b417982410383 0x5941d483c504b2)) (q (w 0x19dc2be88b0835b 0x3842b741cf8a52 0x122c10184ec83a3 0x20dc305818d125e) (w 0xd4c20688610cce 0xea411e877906aa 0x9ec30841d58cc6 0x1e6424586090cce))) (q (q (w 0x9520f1c23d0ef2 0x48c19c81e3035e 0x11341c0837d070e 0x2c40ea863d047a) (w 0x39405085731216 0x19c43a685e70752 0x73c33786750c0a 0x19dc2be810f006a)) (q (w 0x24f403e852901ce 0x19dc2be807d047a 0x7041ab407d8a52 0x1bb44a086f88247) (w 0x15f42b182570476 0x164a0e0c5290cee 0x15341b481298252 0x94c0cb850f077e)))))) (q (q (q (q (q (w 0x4a20f1c0a10166 0x10a405080b3032e 0x171412981e30782 0x19c43a686830cee) (w 0x78e0e083a90a52 0x284059812b0b25 0x1184277848e83cb 0x7de162855c83db)) (q (w 0x14d40fdc6f90dda 0xda422382018a9a 0x17e42b181e505ee 0x2cc33886831216) (w 0x7960e083bf0a52 0x8162ae87c70df1 0x153422d84cd08f5 0x86e1d4840d0cce))) (q (q (w 0x1e5c2e8812b0cb1 0x14d4102412b8166 0xbdc2f9845f0cce 0xbc01983390916) (w 0xe041be83870896 0x2cc3bc84470256 0xda4100412b8752 0x111c161821b0256)) (q (w 0x201433a86050d06 0x57417386710e9a 0x19dc2e281970ac6 0x19bc0f183bf03ca) (w 0x1f40e083a90a52 0x48a095c147006a 0x48e05080b31216 0x78e1898045066d)))) (q (q (q (w 0x174431b80e30899 0x1c520f2c429080e 0x1be43e3855f09de 0xe1c22580330916) (w 0x48c2b181e50702 0x4ac1e084070852 0xd422381470382 0x1d3403e866f0ef2)) (q (w 0x48e1d485290ce2 0x6b405980a10251 0x48c0b284cf032e 0x15f42e28035028e) (w 0x19c4394874d0cee 0x122a091c07d0a52 0x7e40824129831a 0x1d448481870f32))) (q (q (w 0x9542b4858502be 0x4a430486670a72 0x112c19a8563028a 0xe041be8389070e) (w 0x179c1df84290c5a 0x18143bc858d0b8a 0x19c43a688050cea 0x16942b7890b0cde)) (q (w 0x39c0e780a10ad2 0x15f408783a9047a 0x75203ac5290cee 0x2842b9874d0bce) (w 0x242c33b857d021e 0x19c433780e7039e 0x18f422641058a52 0x242440682068257))))) (q (q (q (q (w 0x9540af81b1035e 0xe2411e857d088e 0x199c29a8539070e 0xbdc19c81290c12) (w 0xd441c0837d070e 0xf0407281050256 0x28448585f900ea 0x1de401a8147039e)) (q (w 0x1d3403e86750c0a 0x19dc2be810f0ce2 0x14a411e80e70cde 0x8f449e81230752) (w 0x14a433b857d0246 0x1f613986e880eb 0x1f43e0884b0db1 0x4162d8881a80fb))) (q (q (w 0x62410f81030229 0x5435681b50372 0x37c2bb801b0026 0x16ec31b844d026a) (w 0x175c2e883570ba6 0x17f430e401586ce 0x1d421080150896 0x102c33b85a10b8a)) (q (w 0x1d341e183c5006a 0x561d485290ce2 0x124417b85f70b61 0xdf401780330672) (w 0x1242081c0010702 0x1e5c2d880450066 0x43e00081030bae 0x45636c81490db5)))) (q (q (q (w 0x45608a82471071 0x45437382470de9 0x4c0da818500fa 0x113406f85770036) (w 0x17441ab8637088e 0xf0c1b3810f002a 0x19c43a683c50816 0x19dc2e286750c0a)) (q (w 0xea401a80750a52 0x1f4225818080fb 0x102c1b3810f002a 0x1d3430283c3078a) (w 0x19dc33886750b8a 0x1d401a83a90a52 0x1b9c04886f4802b 0x112c087878c80fb))) (q (q (w 0x37e00c808d0892 0x216c37781190dd5 0x48e1c98502822b 0x111c06f82e90229) (w 0x1b7c173809900fa 0x19d430286770b8a 0x26403e80730782 0xea429486710e9a)) (q (w 0x4ae00c8592822b 0x1b7c42d88710d75 0x111c08a809900fa 0x456046812a80fb) (w 0x643cb82e9021e 0x4ae28c8474821f 0x5403a807d0069 0x1f62568474802b)))))))) (q (q (q (q (q (q (q (w 0x15dc00d80130369 0x22dc37c401381c2 0x62c0188490828b 0x60607380068063) (w 0xc620c4c0750dbd 0xc400985f1031a 0x218417b85b30be6 0x20c42af403186a6)) (q (w 0x4a424484e90a26 0x221c3f3418b831a 0x77414782d7035b 0x9a442a81b302da) (w 0x62c30486670486 0x15dc16c877904ca 0x2342b485ab0ae6 0xd4223853f0032))) (q (q (w 0x1d433b85c50bce 0xea4294866f01ce 0x5b601a840d07b2 0x113431b80e10301) (w 0x5b600c803502da 0xffc348815301f1 0x13c07cc69f0d82 0x228c19787a30082)) (q (w 0xd44081808d02a7 0xef4293801902da 0x189433b85c507ae 0x14a433a86050cde) (w 0x5407280ef0132 0x6240a3803500ea 0x1d3403983c0828f 0x51c1d485290ce2)))) (q (q (q (w 0x111c0a240738e32 0x1f6230807c828b 0xd42a380730289 0x90c33341458356) (w 0x144c101826c828f 0x634094848909da 0x64070857682db 0x134c03785c88313)) (q (w 0x77c22f865d0cce 0x6dc2d585b30b5e 0x1402280330922 0x41433341b3832e) (w 0xbdc2f985f708be 0x65c00280190366 0x414206810e820b 0xd404083a90206))) (q (q (w 0x17140d5801500ea 0x19bc33886830cee 0xefc29486750c0a 0x6ac0408114820b) (w 0x2342c94105820a 0xcc0178490821f 0x18dc2d6810f005f 0x4141a88353089a)) (q (w 0x6ac03a80350102 0x6429486770b8a 0x97c10e80828067 0x49c13c856f00de) (w 0xdac071808d0242 0x37c1b182e906d2 0xd41df80190066 0x19dc2c685c5002a))))) (q (q (q (q (w 0x19d430286710d06 0x6ac04080750a52 0x16442d7802e8067 0x60028001016a) (w 0x1ab42dd857501d1 0x43c0018011002e 0xcc434c40038002 0x4400b86ac800b)) (q (w 0x112c31685b711ae 0xf0421680010006 0x19c42e2874d0066 0xea400a85290cee) (w 0x6ac01a808100ea 0xef41eb80f88003 0x1244020804f0a4e 0x171403a808104d2))) (q (q (w 0x6ac19785290cee 0xd5c2d5840d0cce 0x15dc2b488a30c12 0x14a4337803501ce) (w 0x54a001c3a90356 0xef404f80030206 0x20403a852707ae 0x171404c81ab006a)) (q (w 0x181433786250cee 0x6400085290cea 0x40d58075019e 0xbc0c440038032) (w 0x113431b863d0b5a 0xc1a883530032 0x17140d58075006a 0xe00085290cee)))) (q (q (q (w 0x4638981ed0e29 0xe00080e50005 0x33c2ca81850021 0x19dc2e28075085a) (w 0xc338874d0782 0xea400085290356 0x51a000c1450e32 0x1cfc34f40038a72)) (q (w 0x91c33282708023 0x1d436f87f90dd2 0x5140d58035088e 0x1ac200ac10d0132) (w 0x7f4002401782ae 0x1d404080150dbe 0xe1c0b640058356 0xc422640158252))) (q (q (w 0x18dc00a83810622 0xf0401a81810cbe 0x17142ca87d7085a 0x39c0d580750102) (w 0x634070866f0ef2 0x1433b85e70002 0xea429486710e9a 0x51438c800501ca)) (q (w 0x1be400b87ce8003 0x14a4338874d0e66 0x6ac040869f0002 0x3bc0d580750dbe) (w 0x1cc2b180018002 0x1be2000c0010356 0x1d4002c6df0ff2 0x560d58035088e)))))) (q (q (q (q (q (w 0x98a017c7ef0ac1 0x1bb43588247018a 0x52018c69f0dbe 0xaa435140158ac6) (w 0x1d405440338d26 0x61c3e2406f8356 0x1344001814b0b96 0x19dc2e2866f08ce)) (q (w 0x65c431856f11be 0x1a0c39486770b8a 0x1be2039c8df0ce2 0x1532041c69f01ee) (w 0x1a0c235860d081a 0x1cc2b78035099e 0xf043e8809f015e 0x237c338874d0f5a))) (q (q (w 0x6ac040806f085a 0x23600a80010752 0x7e409d80410105 0x10b42a6850f04da) (w 0x172c046844b030e 0x17142f380350ade 0xc0b080990cee 0x1cc235866f08d2)) (q (w 0x1eb43e8809f015e 0x1d341e081ab0102 0x1a0c037842d0752 0x400a88df0ce2) (w 0xe2b1801501ce 0x252c236816704f9 0x1d341d4845d10d2 0x19bc3bc86710e52)))) (q (q (q (w 0x1c6200ac00111be 0x1fbc3c840038006 0x91c29f87f50ac2 0x1fd43d3406f8dda) (w 0xc42d86ec80e7 0x1b7c0d58035088e 0x19ea040c1ab00ea 0xa84154408381ca)) (q (w 0x1c54072808d8d82 0x20401a8447002a 0x6ac03a86df0006 0x2d608986de8153) (w 0x7d44a581250315 0xa8415487910e2a 0x112436080b5013e 0x1d436f80a906aa))) (q (q (w 0x19dc2f38035088e 0xc040866f0ef2 0xf0417987ad0786 0x6ac29486710e9a) (w 0x232000c0010752 0x394040408d888e 0x1b7c04687148153 0x420380150152)) (q (w 0x1d401a80810006 0x208437e40018356 0x443a040038de2 0xb1a00ac6990d2e) (w 0x19ec1c083870caa 0xd61d483c105e2 0x113431c85b91085 0xe1c16340758002))))) (q (q (q (q (w 0x186c3bc80750702 0x1b3c35e4035806a 0x14c001829500eb 0x14e05282510002) (w 0xf0a040c7c7107d 0x14a4338874d00a6 0xd622383a9006a 0x36c2dd81d30329)) (q (w 0xb1c24283170ae6 0x241c06d405388ba 0x14c27681d303fe 0xf0c04788a70cc6) (w 0x1d343078779078e 0x41d486710cde 0x14e128852908ba 0x14c001808100e9))) (q (q (w 0x401a8355081a 0xaf2001c015088e 0x37434c86930022 0x1a7a001c2450006) (w 0xe001801581b2 0x245a01ac0dd0d3d 0xea4001869f104e 0x3ac00887ce8007)) (q (w 0x1a9a029c0030023 0x1ae436580b10f56 0x8dc3b086c080eb 0x14c223800100ea) (w 0x1be41d489170006 0x1d6073890a80a7 0x12040c0010da5 0x1b32002c25101ca)))) (q (q (q (w 0x1a9c485892901ce 0x133c1e1880506ae 0x1b2c29486710e9a 0x23600083a90dae) (w 0x1b7c00b87771009 0xa6415f408f8752 0x2d611b80a985ca 0x1b7c48b80b10d62)) (q (w 0x23438c808f0752 0x112c2248447000a 0xe37c800300a6 0x245c34f80a503f9) (w 0x209c34f40058752 0x23fa002c00500a7 0x245a046c4bd02e6 0x219a002c3a9000a))) (q (q (w 0x2c400b408f888e 0x6a206fc6df01b7 0x7340e2866100b2 0xafc0b984db01c7) (w 0xb1411b86e1097a 0x12f407140e98592 0xafc359817309b6 0xb2416282370512)) (q (w 0x37c17280e90162 0x14040808f046e 0x5cc47b40038006 0xc48b4005897a) (w 0xb4c32440038752 0xe00186f8811f 0x1a7a071c2cd1015 0xa5c41340e98156))))))) (q (w 0xc1d489170d3e 0xafc3ac82e481df 0x37c07bc29b0516 0xea40408917052e) (w 0x22d2001c0ef0006 0x117423740df85aa 0x3e612482d681df 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,477881429007550788523157790784),(2,125907236135081),(3,216055242866692),(5,959372835650085017),(8,106115020038174),(9,8296238419832071502744963671965702),(10,10201260063),(11,106113677860892),(16,7969952822021810364549),(19,990910679573217413),(23,9224371936589312811180),(24,738620029192601624),(25,8191129071432677703704),(26,10201260087),(41,98966247743509),(55,1139532763663335478),(57,999899734738354324),(58,15089828512194930057237),(62,129757876101316),(64,756671264831758421),(65,3505286745805269073975),(68,62870636653085369849487502),(70,125909249401001),(71,100616858050719),(72,12282405012),(75,968373436022988947),(77,1387164214124453908),(84,106114684551325),(90,106114214789277),(92,86321931657350),(96,7969952822025031950483),(97,1567320846287626268),(103,3209981195394148900868),(109,7121168376110237786133),(111,14899601567),(113,14899667116),(116,83568588398613),(118,106113677893662),(119,13134568226422474448932),(123,139101174309024),(124,76472749309785218502516894),(125,74961296977426596993638548),(128,4295409716),(131,93096623194273017586163732),(132,990912328638914717),(136,98967322140813),(139,5760432131981160505138700798296081),(140,1139536614705930436),(145,1062977069368598727),(148,108202919607636518030991401),(149,1130533264413204676),(150,869282149592932494),(160,139103119523870),(164,139103120662711),(166,88521223381022),(168,192420910833694),(179,107598235323386772274356229),(209,1044962122311065775),(214,137453853048991),(232,1787976884512931844),(240,59488956659663841706005026728650768388),(241,99135754523020228232028167),(246,15504023718),(251,137453853221047),(253,137453852164150),(264,137451705589927),(290,6198790622437203173461),(293,1004424227301474462),(322,1135012671294636187),(324,12953436317),(326,122057938690205),(349,106115691372716),(351,12953575596),(355,13208364209916567396422),(358,12819292332),(363,9335052405979909374110),(378,11363649242107861958661),(388,1139541563179376841),(397,1031442526463713481),(455,14027448510),(469,187470289600532),(470,626473226449374387265144651796),(472,12581143384562709635110),(477,122060220711059),(487,990910679572709523),(494,9187505492032373579957),(505,977365239832690760),(509,16711852185),(512,1121513969188143256),(527,1139538264443338916),(530,139100368330807),(544,138553297895580),(546,139105000005852),(566,881516070503235683983752314957),(600,1040457421293019305),(607,136904567349449),(613,9150634525732254580777),(626,9335097462319832473764),(633,14899749036),(651,2109625644956638050465994297081897),(657,116010624778388),(664,136904768676041),(682,122057536143519),(688,1126030763625996460),(692,213856219611140),(693,3481897),(694,257522057164172478927826354196),(695,218254266122244),(696,761192459464155268),(697,222652312633348),(700,1612345848116297735),(701,272378244514577812723161440294),(702,3547445),(703,9298230997419579277484),(704,11363649242107862130708),(714,10920940888539839766533),(715,3320765255823988736044),(717,3514649),(720,3547421),(735,1121517267924459668),(737,15975263202941212065817),(738,3547433),(742,222105241501740),(745,4575211414528572620828),(750,2531609),(755,3547447),(756,15504023750),(759,3547457),(762,108202919607636520111628361),(766,16980344932),(770,3514697),(774,217709342736460),(775,1878068121400131634),(778,405368501919383568),(783,255042852133805447216663412740),(784,3514709),(786,3383639),(787,13245226167367962869833),(788,15385052987364913618985),(789,8449581680390435315848),(790,1783494178157273166),(791,8560329705973257527465),(797,544992733073653780),(799,12282380460),(800,16980025408),(802,129757943226544),(804,104465886970025),(805,3481957),(808,2941225),(810,24093073512),(816,129757875667113),(821,7221082576900328431828264096145506),(822,106114684674208),(828,16980123808),(829,427891447858561054),(831,27808430103891370167140360),(832,15385039467770274029593),(834,16711868629),(838,900803498021822473),(839,238047958835236),(874,1035937876733272169),(878,16980361406),(896,1121515614495211592),(897,257522057164249056065618214932),(914,71335183677961894102401192),(915,12752183477),(916,3416421),(917,20871848040),(918,1071984270166614182),(919,15973728467),(920,16980476124),(922,7969952822025367494789),(923,1387137825643929625),(924,119305065267224),(925,8117540287063797440665),(926,16980418780),(927,106113677860894),(929,119307279958088),(930,119307279974472),(931,137453383458975),(932,107598235323379625314820132),(933,12282380447),(934,3416405),(935,8707894651363880632489),(936,864788990829002777),(937,1139528917520589001),(938,125352446599271),(939,16711753881),(943,129757942775983),(944,106114684543129),(945,3088693),(946,990910129817165977),(947,104465886945415),(948,13134550210372348305444),(949,756691604655759400),(950,3416373),(951,2793781),(952,25692699239112873404039188),(953,1044941227764777096),(954,88521223381056),(955,22885113960),(956,3383655),(957,138003206561990),(958,1044930232648499336),(959,7969862734086948462728),(960,905329639316308104),(961,2531625),(962,8560320698775009566884),(963,136904768659657),(964,169330361147412),(965,16980492510),(967,99135754459968184181399577),(968,16980025518),(972,1396149973036736550),(973,16979968157),(974,107598235332395619655786537),(975,1139534965237235890),(976,1044961022799618244),(978,8781695134059420057773),(980,1071984268556165296),(982,12544240884268099321929),(983,12953493678),(984,16980492478),(986,8560320698775009263749),(987,89464237222577360865640456),(988,12752183347),(989,8449599696438547423365),(990,89464237222577360865640473),(991,1040435979809603759),(993,122060287959253),(995,106115690315806),(996,130857454641328),(998,2040037),(999,12953493664),(1001,2040039),(1002,136904567357641),(1004,869295345208918173),(1005,106115154313373),(1007,968391031027835033),(1008,1071983718196297894),(1009,16779108574),(1010,1062963874222170272),(1011,122057469034655),(1012,108202919607636519171989542),(1013,1031423832416747653),(1014,16778772591),(1016,16980041909),(1019,12282405036),(1021,13208332683068834390054),(1022,12953510069),(1023,15973490865),(1024,7969952817076222886035),(1025,16980123822),(1026,12544348966810663952413),(1027,1071984270167023814),(1028,122609976590540),(1033,108202698242201285109932073),(1034,139103120580767),(1038,16980435166),(1039,1044931881915957381),(1041,13208337187766832357414),(1042,13208337187768912715823),(1044,1387164214124421140),(1046,4464580457792821952520),(1047,16980435134),(1049,127558852673712),(1050,13134568226422474448964),(1055,15503966398),(1056,869295345342267422),(1058,990910129817288852),(1062,12953534641),(1065,16980304079),(1067,118761685950662),(1068,972895731307847815),(1069,139103120580789),(1071,1072113504749881041837164363784),(1077,127007351972033),(1078,14631444681),(1079,68916741670855888258367620),(1080,139103120564383),(1081,139103389237426),(1082,136904097587413),(1084,16980123829),(1085,138000857333908),(1086,981902929958609095),(1088,16711868617),(1089,16778772655),(1090,16980287693),(1092,139104999612575),(1093,16711852233),(1094,53198639737299335484866695),(1095,591805464962424588981524570308),(1096,13208337187768711651407),(1097,16711868569),(1098,15503728817),(1100,1044961021591658672),(1101,16980123838),(1102,905307647540011140),(1103,69521204589670402100879494),(1106,1062977070912282788),(1109,2040009),(1110,1031445275377049801),(1111,1126026915805282482),(1112,169328482099220),(1113,187470289715220),(1114,14899724463),(1116,10330307299411780313096),(1117,1044962122311262409),(1118,1387155418031472669),(1119,169334790332466),(1120,70126147096801536703266948),(1121,972883633055670420),(1122,8449581680390569533588),(1123,13893091487),(1124,16979976351),(1125,2924853),(1126,118761685926095),(1127,4501446951832146821140),(1128,972894631594926228),(1129,13208945174268498165830),(1130,2039977),(1132,8560262141533687939208),(1133,206716306792489),(1134,8449599694788474871961),(1137,1071986467646464175),(1138,1031441426146336915),(1139,122060489294039),(1140,127557242003632),(1141,1387138925356883993),(1142,1062977070777794597),(1143,1062977069301235887),(1144,1071986467579347120),(1145,16778797231),(1146,1062977070777917636),(1147,1044961020786090148),(1148,12953510054),(1149,127005875388585),(1150,1031423831812808851),(1152,100617260679327),(1153,15435866211),(1154,31131795439656287464644612),(1157,1842018980395655174),(1158,139104194322604),(1159,1139548159443722414),(1161,107598235323386772274618404),(1163,4464580490782197825556),(1164,8449599694789079015572),(1165,990909029500002437),(1166,207261499015204),(1167,544992733073653796),(1168,1391662868097286164),(1171,13208413752811003355174),(1172,106115154288793),(1173,963883583378350217),(1174,89464348029142593159110664),(1175,11437445230550093045801),(1177,881444743842984925567394422825),(1178,1035941177416278183),(1179,169335864074290),(1180,255046176864326375480163336233),(1182,1387164214124494889),(1183,1035941177416278159),(1184,12953510066),(1185,12544240880419607224340),(1187,12544348975607361216585),(1188,89464348029149190027550728),(1190,143617668984422448746939432964),(1192,14647097629632178044934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755958,get4 s2755958 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755958 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be2081c2d50db9 0x158c38c40038006 0xb1c01941058006 0x111c1c083870896) (w 0x112443886928067 0xbc415080330106 0x19bc3a687790782 0xea434b85290ce2)) (q (w 0x1b02019c105088e 0x436150853f035a 0xcc087c0dd0dd9 0x12f426b847c8067) (w 0x1d341e082e70227 0x1a840bb85290ce2 0xcc12281050752 0x2640394033821e))) (q (q (w 0x14a4338874d0786 0x111c42d803280e7 0x111c0864033820a 0x112408641158896) (w 0x26403781150106 0x245c1788105088e 0x1174238406f8752 0x1bc3bb83c08107)) (q (w 0x40c07c406f8752 0x40e0bb82630f22 0x12f43c8819b0391 0x40c063800f00b2) (w 0x1b34377817711fa 0x1daa08ac2d90002 0x1e4427b855f05aa 0x48408187128243)))) (q (q (q (w 0x19c43a683c30132 0xea403781150a52 0xc16c84470002 0xba001c033020a) (w 0xea4039402f8a7e 0xe2238003048e 0xb1c019c81d0e29 0x1be2238381070e)) (q (w 0x1034307845d0065 0x394223806f0cf6 0x5443378779020a 0x1d341e180750c7a) (w 0x8f407283a90ce2 0x1b7c38985290dda 0x13a42af40338006 0x1ce00186de80df))) (q (q (w 0x44a081c14d0d61 0x1cc11e8081126e 0x15f408286ed0066 0x1d341e082e70cee) (w 0xce1d485290ce2 0x1ce168879b0d61 0x19c43a683c30162 0xea436e86df0a52)) (q (w 0x111c08280030066 0xbe01787908007 0x1bb2019c0350dd9 0x3ec369408181ca) (w 0x149c1eb83bd018a 0xcc08186b10002 0x111c08687188067 0xce0018033085a))))) (q (q (q (q (w 0xca082c5630df1 0x1d2c36040338102 0x1a7c019824701b2 0x4560b787f68227) (w 0x10b438c82a1005d 0x44c07581150062 0xc22380010da6 0x1b7c019824704ca)) (q (w 0x101c06c867a805f 0x67c38a40318852 0x8ec28989010906 0xe1c22586c104ae) (w 0x15f43bc80310702 0x37433b866f0dda 0x94434f80530a52 0xc00086d3005e))) (q (q (w 0xce2b187748063 0xcc00080b50da5 0xc21686b10062 0x8c40ed4031820a) (w 0x13240e380338452 0xf1400d81d0816b 0x39c11e807504b2 0x1d3433b857d0752)) (q (w 0x1f8c481401b8ce2 0x1d3429f85fd08da 0x174c29486710e52 0xc20384210752) (w 0xc438c81410896 0x20942cb4075888e 0x26c38a82df047e 0x1c4c27782ad117a)))) (q (q (q (w 0x1b742f7857d0ef2 0x19dc337873d0f16 0x52437c81350a52 0x112c03a80b10856) (w 0x108422386ed0282 0x1c640178003080e 0x242c1e240758062 0x19ec22683670c7a)) (q (w 0x6c318409b880e 0x39c04d80c30c6a 0x394338874d0752 0x8f433b857d117a) (w 0xc01880750a52 0xb1444d4003805e 0xbe3fe87508037 0x1b743d8839708b1))) (q (q (w 0x1d616686488063 0x1e4204dc4df0e61 0xe7c184850b041a 0x115c1af411389ba) (w 0x13dc283411588a2 0xdbc14787910066 0x48629f84dd0aa6 0x132411881eb0399)) (q (w 0x1a64123802e824b 0xd437686df0ffa 0x39400886f8805f 0x4636f802f0202) (w 0x1b0408681210229 0xbe3f886ed01ca 0x158c00086d30e32 0x492008c6df0022)))))) (q (q (q (q (q (w 0x8ec31d410180d6 0x1c4a086c6c10e96 0xc4417587150962 0x36408641258e0a) (w 0x1a7c02980dd0dda 0x3ea029c01104a2 0x2e600b86b10172 0x13241ed83110e09)) (q (w 0xea4402861b0c4a 0x1c62086c0010da6 0x73405c810d0536 0x3c38a806302e2) (w 0x9d4117824f033e 0xb1403a87671282 0x1be429383d7077a 0x22fa05cc0010da6))) (q (q (w 0x1cfc33b80fb0afa 0x1bb411e80e50a52 0xf5c1de86f90172 0x2e600086d30a4e) (w 0x1d405882a50d61 0x43600086d30dda 0x1b4c376810100e9 0xf1409280530002)) (q (w 0x436986ed021a 0x1c6418586710e9a 0x19bc31283db0ac6 0xc05c83a90a52) (w 0x3ea001c01100a6 0x149c1eb83bd117e 0x2e60b4825480eb 0x39445e810300e9)))) (q (q (q (w 0x19dc2be8003047a 0x436980530a52 0x21043a840018022 0xd941cd400381b2) (w 0x13bc11885048023 0x12dc3174053896e 0x70a03ac8fb0a42 0x4aa07dc19b00b2)) (q (w 0x40622284bd09ae 0x40e35880a50d3d 0x141a086c92b0395 0x11441af412589f2) (w 0x135c25e8476824f 0x7341048790826b 0x18c2b8413b8392 0x4ee0bb813a8283))) (q (q (w 0x1b743c58213121d 0x51e2aa87e6828b 0x1c5a0a4c8c90f35 0x4ea0a5c8d50002) (w 0x4ee47e84bd0282 0x50626c82fd08f9 0x21c20a6c0e50d8d 0x54607286c7022a)) (q (w 0x15fa0a9c413087d 0x586144829909ee 0x1cb41c980330219 0x67c47d8075049a) (w 0x4361cf850a80eb 0x1c520b4c4db0a15 0x1f34389416d8fa6 0x60618b861e82e3))))) (q (q (q (q (w 0x96a03ac4b700e9 0xf143b787030a26 0x62e18481148313 0x65627e82d50f61) (w 0x65e05889211179 0x1d2c0b985210269 0xcc477408f811e 0x12f426b82910f36)) (q (w 0x4d621e843506be 0x138c17e812b0aa5 0x66e06e86f28257 0x782083c421020d) (w 0x193c32385c50ef2 0x8f422e816508de 0x6ce14d82be833f 0x226a0dcc32f0801))) (q (q (w 0x6220e0c29b057e 0x4a20e4c2eb02ca 0x1b7427484470c4e 0x73e188853f0ab6) (w 0x24320e8c2330a15 0x74e3cd82a509ee 0x1b420eac57d04b9 0x200a0efc69507fa)) (q (w 0xa6c15f87b109fa 0xc0c0be847883cb 0x1b4c253871282fb 0x46c038811683f3) (w 0x45e24f800080e3 0x97208dc1d50ced 0x7ac39241d58bba 0x14a0fec46108ee)))) (q (q (q (w 0x1274077405389be 0x14b4262870481df 0x80608a881483ff 0x11da101c1ff0e2d) (w 0x42102c72503ce 0xcdc19a80c3009e 0x12cc38a83110a2e 0x242c30c86350a5a)) (q (w 0x18a4058860103c6 0xea425481c905d6 0x1b7c10187130a8e 0x1b1a008c6d30f9a) (w 0x12b40fe40c3832a 0x4438b41c989ae 0x78e25688a48023 0x138c1b988ed0759))) (q (q (w 0x10f42a9412b8256 0x7ac27241fd89c6 0x57e0af82548407 0x30a0dbc045036d) (w 0x502061c79b01ca 0x12743ce41418976 0x82622a8870840f 0x3e2106c4a91265)) (q (w 0x12742bd40f9848e 0xe13280028437 0x7820cfc49d033d 0x126c2fa41e182ca) (w 0x87e1758938843b 0x420b0c29d02c1 0x4540d642218fe2 0x14fc26282a10226))))))) (q (q (q (q (q (q (w 0x1e420d6c0d90d76 0x6b434b422385aa 0x37439c41ad8dd6 0x44110852f035a) (w 0x39444486be835b 0x14bc1fe86eb0a7e 0x6b60088221035a 0x14fc07288890d89)) (q (w 0x88e11186c2844b 0x8be1d483b11285 0x73c07287cd0445 0x63411784a30752) (w 0x6b436986ed044a 0x235400887d30442 0x50c02680f0835b 0x1de42b581e0809b))) (q (q (w 0x6060c08488839f 0x1c5a110c51d04ed 0x4d439e41ad835a 0x6560ca8790826b) (w 0x4843f881510de5 0x1c8424d871c8243 0x1b1c35281950276 0x1fc437980e501ba)) (q (w 0x5461eb84008277 0x10fc10584130abd 0x135c25d81130a0a 0x1e4427b82a3088a) (w 0x39436041138a7e 0x1fc421286ec832b 0x2354008c0110447 0xb540c5855e844b)))) (q (q (q (w 0x394363879b09ee 0x52c24b81d30de6 0x6b405886b70022 0x894372870b044a) (w 0x62c11281208317 0xf5c03a41218022 0x1c7424d8721065e 0x6b405886b7026a)) (q (w 0x89409080110296 0x1d406186f280eb 0x4d438e849b0e42 0x52c0d680b10d6e) (w 0x1d609082250022 0x52c03a813b0dc9 0x4609082250022 0x1d636984a10e29))) (q (q (w 0x30e00881f90001 0x424b82050c89 0x30c23084d70022 0x44c25587048243) (w 0x41de81210da6 0x403a80c30022 0x148413840c38022 0x20bc02982cc8227)) (q (w 0x39408a86c080a7 0x14c38286ed0612 0x129429f84ef0fc6 0x30c00084970e26) (w 0x1d5438a40538022 0x14c00880010243 0x7b40dd866080a7 0x30c02984d703c6))))) (q (q (q (q (w 0x30c0478052826b 0x5240cb86b0811f 0x1bb439e823d0842 0x23e02983a9011e) (w 0x1a7c166806b0ef9 0x10fc20980d90dba 0x2c41d6812b02ba 0x1cf40e987050d62)) (q (w 0x1c54360849f0a7e 0x424b83a9077a 0x4d4061805309ae 0x1bb2095c08f0022) (w 0x23c0958135832a 0x125c3af408f8dbe 0xcc3c884d70002 0x14c0478011051e))) (q (q (w 0x126438440118186 0x127c38d4053894a 0xf52029c0530e0e 0x23e18387b5004a) (w 0x30e23084af0f09 0x71440f81ef0305 0x10c421b835e8257 0x52610581da8277)) (q (w 0x5ac17a82ef0ed1 0x5ae182835e8297 0x11620c5c2fb07a5 0x2da0cbc35906b6) (w 0x3a05bc5690b1e 0x21a05ec0bd0192 0x264458407f80fe 0x6b63c1825c810f)))) (q (q (q (w 0x4920ddc23d1279 0x496401855105c6 0xbfc25d88f51189 0xed41e641c589ae) (w 0x15ac00941e38862 0x2b417a856d0bbe 0x117407380e1000e 0x63411e8165093a)) (q (w 0x3dc170889a8027 0x7be478845881ef 0x21ca102c06b0f01 0x26c23182a70506) (w 0xc421883b50e7a 0x7a42834031905e 0x1e6c018422589be 0x892018c7b109ee))) (q (q (w 0x49a112c78b071a 0x14fc48786dd118e 0x243a093c8c9110a 0x1602117c53f05aa) (w 0x193c2e2857d0b2a 0x12740b2819f01de 0x1eda0cfc18d047a 0x52a11fc7fb0ca2)) (q (w 0x3c20a5c76d0e52 0x90e05181d583aa 0x1114080854102d5 0x4c00d86ec8203) (w 0x1b4c38987150d62 0xa7434586890dbe 0x4943f2401383ca 0xd7c0ed81b3071e)))))) (q (q (q (q (q (w 0xa6c39e84310516 0x159400984d7110a 0xc2009c2d90a8e 0x6e4428201059a) (w 0x1c54417822f0329 0x133400d86ed033e 0x1b7c1eb809b0e62 0x13d4112890c8063)) (q (w 0x1bb411e891e824b 0xc4218835f024a 0x7e436f8165110a 0x652018c6d30e26) (w 0x1cac3cc419f918e 0x6340cf82ad0367 0x1c5403a81250dda 0x1cf421881c906be))) (q (q (w 0x1c5c36988850062 0x1fea009c0130dbe 0x88c0094031831a 0x67e22b80de8027) (w 0x19aa07bc0f70025 0x1c541af845d076a 0x1b04117882f118e 0x15f439480e5010e)) (q (w 0x221429486770ce2 0x2d2043c731099a 0x243c1408183041e 0x1c14417806b1236) (w 0x26c38984a50242 0x6c37680870a7e 0x26c38983d70dbe 0x8743824087805e)))) (q (q (q (w 0x141432f84c909da 0x64c0c884df000e 0x1e6401981db0e2a 0x115c15682cf0fc6) (w 0x274360819f118e 0x14fc45880e5015a 0x15f42f384f506f2 0x27633787790cee)) (q (w 0xc74035839d0699 0x129409087050e86 0x14a2056c713092e 0x1b7c09286ed013a) (w 0x1ac41af80ad005e 0x44043843b0862 0x1b02017c8850e26 0x1ac406b879b1192))) (q (q (w 0x1c5c34f863b0146 0x4aa043c6df047a 0x20bc487820b041e 0x1bb404384970242) (w 0x26c29f87170036 0x2434087401b8e62 0x26c00d879109ee 0x43a00dc69f07ae)) (q (w 0x6c218835f024a 0x3dc442802f0d3e 0x40200dc7170026 0xa04019402f8276) (w 0x13d42818505071e 0x6c26b84bd005e 0xfec00a40138026 0x4a00ac1270d82))))) (q (q (q (q (w 0x54009401b87f6 0x16640a58006802b 0x35411f80f1031e 0x14436f87150146) (w 0x19043e981310d3e 0x235433c83fb0da6 0x151c37c85670d12 0x1e38980130a4e)) (q (w 0x90a00dc01b0069 0x1492017c13f02ca 0x12cc1e484630a9e 0x1b7c296852f048e) (w 0x1b4c34f8051005e 0x6c37688d507f6 0x1ac43898013000e 0x1f3438280150876))) (q (q (w 0x1e009888b0026 0x1c009849b02d9 0x1e1a00ac01302e2 0x1c00a8705092e) (w 0x4438640078026 0xfe41e64007800e 0x145449e401385fe 0x130c17f8348802b)) (q (w 0xce188878e8037 0x422043c0c91181 0xe41a3409b876a 0x69c13b409d869e) (w 0x15bc1b0860c815b 0x12343d281da816b 0x14642a185450346 0xb1427788950ab6)))) (q (q (q (w 0x15b428a870281ab 0x3de0b284a905d6 0xf0a080c4f1100d 0x61c4a641098f12) (w 0x18b421380b6824b 0xf3205bc56f0c1a 0x14a2043c3d5010e 0x22cc402411b8236)) (q (w 0x4f441641278162 0xbac41a412b8096 0x26e219809a827b 0x52e17f84c308f9) (w 0x60e27d83250919 0x22e1d282350115 0x61e2f4803d03d9 0x250a0c7c51d04e1))) (q (q (w 0x244a0c8c0f70a22 0xc3c19a41939196 0x64482419f9122 0x69e05089508347) (w 0xcaa0e4c4a10a51 0x2ac0c841e58716 0x176c0e785de8323 0x63c0fb41cf847a)) (q (w 0xb2415541ed858a 0xf420ebc28103ae 0x15c03f42018192 0x1ca43a483c080af) (w 0xc94080407f8e9a 0x82e25c87a08203 0xd3a107c22b0511 0x11742b6421d90da)))))))) (q (q (q (q (q (q (q (w 0x896051825c8447 0x47a060c3b70181 0xd8c17c411f850a 0x88e0b282228457) (w 0xf141e182e7020d 0x8061808200820f 0x8be0128093001d 0x110a086c4e10219)) (q (w 0x76a121c35906ba 0x2406842138426 0x14240f882128013 0x2a2109c2810a16) (w 0x83c3ec40a982ae 0x83e2a1855a82af 0x1492122c39f1131 0x92604983e30836))) (q (q (w 0x15ba129c4d900f9 0xca2021c0490086 0x1f8a024c5e9030e 0x136c03e4187882a) (w 0x966032889c80fb 0x40212dc4530f15 0x14fc0a24101895a 0x17418f801a828b)) (q (w 0x8606480208037 0x522004c00d0011 0x15a006c28103d2 0xee43cf40578742) (w 0x44608883768193 0xf441e684330011 0xbfc03e4149876a 0x7a605188b880fb)))) (q (q (q (w 0x91212fc32b07c9 0x128c01942458976 0x84e00682128067 0x1fa0f0c23d03c1) (w 0x1274111407f85d6 0x1c609980708447 0x44626c81110281 0x94a099c23302d1)) (q (w 0x81c38a416985fa 0x13841bb42338e26 0xaec137407b80f6 0x15e03c805684a7) (w 0x76a05fc0bf079d 0x236290824d011a 0x8ae19c822b066d 0x24b2131c3a91285))) (q (q (w 0x144c2e142678952 0x5940c880f70c46 0x63410d41918156 0x73e17981ce8437) (w 0x9a62a184510ab9 0x1852135c2e11105 0xca137c4230852 0x7c3c2403385ce)) (q (w 0x20ca138c51f1182 0x24fa13bc237096e 0x1f3c36f4279872a 0x9f63d786de84f7) (w 0x110a13fc8790dbd 0x1d5c35f428386de 0x250411d8126850b 0x24a435787fd0dbe))))) (q (q (q (q (w 0x4438c83fd0752 0xa2e380852707e6 0x8643ff84e90435 0x1c1c3e980a90e12) (w 0x77c09386af0f9a 0xea4008871901d6 0xff4380852707e6 0x3941424127847a)) (q (w 0x49c11b876103bf 0x49e29383f30dbe 0x149c1f9815503bd 0x1baa093c1270f9e) (w 0x14bc1fe81270516 0x16040e78222824f 0x17740f441cf847a 0x37438741df8e6e))) (q (q (w 0x866445870483d3 0xd1a10dc44f11cd 0x1e4436f4223863e 0xa2e3fe86de850b) (w 0x892147c0070e1d 0x4fc33f42918afa 0x1efa052c42d014a 0x14440c4413f8582)) (q (w 0xbac254816501ee 0x6260f884e681ef 0xa5e1d983ed0799 0x1b7a12dc4fb04b5) (w 0x62c2024295852a 0xe40f2418b91a2 0x9e403b8089010a 0xfe417f8086810b)))) (q (q (q (w 0x13dc471855a810f 0x51e22a81468113 0x1b7a062c0c50dbd 0xb4c13441e58e4e) (w 0xa7614f86de8537 0x1b7a0b7c16f0dbd 0xa4c36f4287850e 0x32e06586de8527)) (q (w 0x1b7a068c25101a1 0x31c36f40bb8176 0x5d60ba86de818f 0x1b7a123c2470dbd) (w 0x5e436f417782ee 0x5fe128817e82f3 0x1b7a130c2610dbd 0x1dfc36f429f8e76))) (q (q (w 0xa963ef86de8547 0x1b7a153c7f10dbd 0x1fac36f42a98fee 0xa8615086de8563) (w 0x1b7a104c2090dbd 0xf7436f42b59002 0xae639a86de856f 0x1b7a146c28d0dbd)) (q (w 0x25c36f42bb91ba 0xaf612888c0812f 0x1b7a160c7650dbd 0x3e436f400b8016) (w 0x24604886de81f3 0x47a0bec17d0dbd 0x30436f411f84a2 0x44612881108183)))))) (q (q (q (q (q (w 0x220a4c2510291 0x21ec36f400984a2 0x9c612882708587 0x21a163c5230dbd) (w 0x105c085408784a2 0x75c171821684a3 0x15ca0ebc1d90556 0x204a092c125036e)) (q (w 0x179c3bc826d0a26 0x9ea0dbc6770cde 0x1d8c0dd41d982b6 0x150c22785588377) (w 0x9b60088718842f 0x4a20dbc18d036d 0x6dc3bc82ad00de 0x10b433f406f8cde))) (q (q (w 0x6de12789408253 0x4263b6874d0211 0xbf426c84bb08e9 0x87625d821c849f) (w 0x363d8800d0a09 0x1604103801903c1 0x7cc0154019847a 0x18aa015c17b08f6)) (q (w 0x5ee472825907f2 0xd7a043c4bb010d 0x5ec0f0c36f073a 0xd7a043c087076a) (w 0x1d3c1a583710716 0x147c1fc82ff0986 0x5ec4728259076a 0x78415d4087810e)))) (q (q (q (w 0x21e1da817b010e 0x14aa0bdc89d069d 0x78638b84bb07f2 0x4d20f9c1050e31) (w 0x158c37c88f9025a 0xf401d870f0e32 0xd2c20b84310642 0x4c1b7805b06be)) (q (w 0x80425d817b073a 0xfe404381e111ca 0x21c100800f05fe 0x1562009c8e507f2) (w 0x66c352405b8a02 0x52c0de87d504e6 0x1c4202dc01300b6 0x16e25d805b0a56))) (q (q (w 0x77c2b1823d03f5 0x1c6435886910d3e 0x1b404983e700b6 0x1054462801d01a2) (w 0xd7c1da84130862 0x1041b783a5073a 0x4c17f834b068e 0x8bc457405b8976)) (q (w 0x110c1da8415118a 0x90c19680c302d2 0x1d4c0f1835e80db 0x16a043c31b05fe) (w 0x231202dc28f00da 0xbfc033801d04e2 0x79c0df817e803b 0x104c2218141048a))))) (q (q (q (q (w 0x21c25d801d0f86 0x104c3e1406780b6 0x21c033834f0506 0x16e25d82ff00b6) (w 0x71428f824f0885 0x16c0048149118a 0x34202dc01305fe 0xf5428f83b7011e)) (q (w 0x4c17f805b079a 0x23641af405b8976 0xaf4007824f00ba 0x1eec05f851f076a) (w 0x16c25d82ff079a 0x3c1ce801a80bb 0xbfc1db835f057a 0xe74111401b8976))) (q (q (w 0x474462406786be 0x17421c84330036 0x7410e401b80b6 0x16c02e84330036) (w 0x3a00dc4bb05fe 0x7617f801b0182 0x16e033839f0139 0x1760be851f0571)) (q (w 0x17417f805b0039 0x7ca00ec4bb0036 0x140423e817909e6 0x78c29587170ab2) (w 0xed41e684150826 0x17400e800f013a 0xbfc25d801b0182 0x1b4c03a812a8037)))) (q (q (q (w 0xd7a00ec6b10d22 0x10cc358405b876a 0x1a7c04c80a31232 0x364360405d8026) (w 0x13cc036c11500cf 0xbfc00285630df2 0x1c6438780130d3e 0x6c1cf83eb051e)) (q (w 0x26c09b86c0800b 0x1b4c025801d105a 0x43a00ec0750d22 0x1be400e805d0516) (w 0xd7c19f85630bd2 0xfac14787190e1e 0xe7402d869f074a 0x14009801b073e))) (q (q (w 0x1bb40468002800b 0x1c3c009869f01ba 0x8dc28484f707d6 0x158c00d86f90976) (w 0xfac1478719000a 0x1ffc37c40038036 0x7627a856311d2 0xe4c06e85610dd9)) (q (w 0xd7c01583490722 0xf2c15e8271049e 0xbfc28d851f076a 0xfac38780050976) (w 0x4c00d869f0006 0x37407186ec8057 0x5fc00f83490722 0x1425d82ff09b6))))))) (q (q (q (q (q (q (w 0x1c3c009869f0006 0xd22025c01b07d6 0x12ec17f801f0246 0x16c0e8817e80b7) (w 0x1be400284bb0096 0xa3c38c80030ac6 0x19da025c01b07d6 0x10e40e486b10522)) (q (w 0xbfc0b481110e2a 0x1a7c00186d3000a 0x4cc0bf405b8026 0x1ac42198919019a) (w 0x72433b857d044a 0x1b4c00284bb0e2a 0x1a7c00185630df2 0xa3c38c802b0026))) (q (q (w 0x57402d835f07d6 0x61a002c04b0036 0x5fc01289190826 0x16c1af800500fa) (w 0xac001815d0096 0x1606c870e8007 0xb3400282690d81 0x12ec17f847d09b6)) (q (w 0xc38780dd0dda 0x6c1f580130d3e 0x13d4166855a804b 0x374376802506be) (w 0x1e1423e851909b6 0x12ec17f80030282 0x6c34f83eb0e1e 0x93c1af40038026)))) (q (q (q (w 0x412012c5190a86 0xfac14787190516 0x1a7c08780030036 0x6c1f5870f0026) (w 0xe00d83f70e2e 0x41a00dc0ab0099 0xae05888bd0a2a 0xacc15781250b99)) (q (w 0x16e24d813c8097 0x11e053804703a9 0xcda02ec8d50da5 0x21640074037806e) (w 0xfbc00582b50572 0x104c2ae400b8766 0xb0c13f82e10886 0x8401480ff0546))) (q (q (w 0xecc1f780cb10de 0x2c16082a506e6 0x94404b400b8e1e 0xb040078295050e) (w 0x8606583ef1186 0x32c07e803910ad 0xc1c005403987de 0x1c3c15280390042)) (q (w 0x86135827c8017 0x1b4a01cc0c701f9 0x13f412f4075839a 0x9f415f855b09fe) (w 0x19416382c30526 0x7e0638039003e 0xac40ae807f0e25 0x13dc2ad851d0586))))) (q (q (q (q (w 0x1b4c25585290ce2 0x9f41fa8717018e 0x1ac42168293057e 0x84201cc719052a) (w 0x18c11381c30586 0x9f415f803902ea 0x1d1413f80c70526 0x2c387870d003e)) (q (w 0x42c20e84f2803f 0x1dd40aa8293050e 0x3c04b82d904f6 0x8200fc01f0e1e) (w 0x13dc0eb40218ef6 0x1dd413f829304fa 0x8401e803b05b2 0x156a010c70f003e))) (q (q (w 0x13dc0ae80398586 0x14a433b85c5036a 0xee24f804f031a 0x251c057809f0169) (w 0x1684310807106be 0x19340cf844f08a6 0x180432988b50c9e 0xbac22e807f0106)) (q (w 0x3ec0bb815d0e26 0x7d4216803b0da6 0x9fc13e82e30e32 0x1cfc0168715093e) (w 0x1bb40ad8691002e 0x5e449871703ca 0x69401f82150fc1 0xb8400b832704fa)))) (q (q (q (w 0x843a280f301ea 0x1c3c00f800b0e1a 0x5e11b86d28017 0x9ea00fc1770da5) (w 0x3cc13d400b8016 0x14241c783a68043 0x76442684f70f92 0x1d840a6402d892e)) (q (w 0x9f4116800b0077 0xb413e403d8de6 0x2c01e8001057e 0x9f2016c2870526) (w 0x139c0f7403f845a 0x13dc44181970a86 0xfc3b087cd116a 0x9f413f800b07ae))) (q (q (w 0xb6149802d057e 0x116201ec7570079 0x9f427b88b5041e 0x23a43b0800b07ae) (w 0x213414982bf092e 0x2c016803d0002 0xc386402d850e 0x1f24284838f074e)) (q (w 0xafc0ec84f70afe 0xb413f829304fa 0x1c3201ec287109a 0xe9c20c8345053e) (w 0x65c1c7824b08b2 0x139c2398038807f 0x22d40cb803f0a0e 0x9f415f81d909ee)))))) (q (q (q (q (q (w 0x9fc149800b07ae 0x21343b0803d005a 0x9ea016c28b050e 0x1bcc07286c702aa) (w 0xcbc14581270073 0x1284000403d8016 0x1c34369800b007a 0x1dca01ec02d0196)) (q (w 0x1ac01684c904c2 0x32c386403d807a 0x84297403f805a 0x1dca027c02d0043) (w 0x14c36a805902ee 0x1c2c0078001092e 0xb405d80c70016 0x13c01f803d08fe))) (q (q (w 0xf408b8716807b 0xf6005803f009e 0x72c0bb81a10e35 0x16401e82370ee6) (w 0x1294255800f0da6 0x125c01680bb018e 0x14e01e8714809f 0x7e2032c1a10409)) (q (w 0x14c19180650bd2 0x16602c86d280a7 0x3c02780530e09 0x13e01680bb018e) (w 0x35444a803b0de5 0xf424b804f0e42 0xa2c01c403b8016 0xfc005803b0002)))) (q (q (q (w 0x1b4a010c02d0042 0x6b4133402d898e 0x17a438a403982ca 0x594389830b0622) (w 0x20fc03787148077 0x8ac0d781b3055a 0x111c07085690be6 0x58c0b2803b07b6)) (q (w 0x181433786250956 0xf646d80e70cea 0x13bc02488950f51 0x19da01fc4ad0bd2) (w 0x1be2024c8db0d1e 0x6c40d9804b007e 0x204c1158715035e 0xebc2b4803b0be6))) (q (q (w 0x59401e87130a22 0x39c0af804902c6 0x17142be87790c0a 0x236c33b866f0cea) (w 0xcbc11e83d70002 0x1f241af403b8956 0x236a01ec101095a 0x1263e987170376)) (q (w 0x114c0c185190fc5 0x9dc25b837106be 0x13bc10b88950cc2 0xc9439783e88097) (w 0x1a7a027c4ef08a6 0x2e024800b01ae 0xb1416586ed0d82 0x1c4c36983d7107e))))) (q (q (q (q (w 0x21ac3828895007a 0x85c025804f06be 0x2c376404989de 0x9f2029c6d30017) (w 0x63c0294065827e 0xf438983d70ab6 0xd7c4358705112a 0x13bc10b804b009e)) (q (w 0x14e02484550d82 0x1b0402982c50015 0x21ac382804908aa 0xf4389804f06be) (w 0xf5c02582170da6 0x652005c89509de 0x1bb4005870f0596 0x22ec012403d858a))) (q (q (w 0x146400584ad007e 0x96277803d0ab6 0x1f24419838f06bd 0xf42ad8543112a) (w 0x624283403f89de 0xa3c44a8359071a 0x2c277803d107e 0x1d8434f4049804a)) (q (w 0x19dc0c285c50f7a 0x19419488db0fc2 0x1c142ad851d015a 0x12e36987d30e2e) (w 0x1bb401d80210069 0x1b4c02484590096 0x156c2a1883f112a 0x9438984ef007a)))) (q (q (q (w 0x1c3c01f84b50e0a 0x12dc3e987170016 0x13741af400b807e 0xf60628090804b) (w 0xfe36081390d3d 0x82024c4c90da5 0x53c02b404b81b6 0x14e0ac8156809f)) (q (w 0x92202bc24704a5 0x8c43694065812a 0x1c60b786d280df 0x1b4a03ec4c10da5) (w 0x12dc369407f897a 0x21e11486d28107 0x1b4a046c1bf0da5 0x1ac369406980d2))) (q (q (w 0x18e03186d280d7 0x1b4a02fc05f0da5 0x664369405580aa 0x2460b986d2811f) (w 0x1b4a049c19d0da5 0x71c36940958396 0x26e0d5817e812f 0x23da04ec1ab0471)) (q (w 0xb4299409f8122 0x1bc04381da815b 0x11401b81b4810f 0x11f201bc6010b82) (w 0x1be2022c4d9060a 0x1c5a057c5630016 0x114c1f340b58a5e 0x2ee10d887d06be))))))))) (q (q (q (q (q (q (q (w 0x249a05fc88506bd 0x25040c2851d0fda 0x23e2060c2c511f2 0x227c42b40938126) (w 0x25412680868187 0xecc061408784e6 0x30e0018704812b 0x76a03ec07d0a59)) (q (w 0xb341268275011e 0x126c0c940c58c7e 0x8f4389825508ba 0x1c60ae80710122) (w 0x1de4302819f016d 0x191c3268729006e 0xbac05980a10852 0x3dc136821f041a))) (q (q (w 0x3ac0b283fb0e1a 0x1743ab87050946 0xde3e9871508ba 0x87c216803d0d61) (w 0xa9c1fd87190e1a 0x1c1402e87d30e2a 0x33a01ec0370eae 0x87c1318167085a)) (q (w 0x1d3422e84a304da 0xc601886530e52 0x1bb401883fb0e19 0x1f4c38a8037007a) (w 0x5c43ab870500ba 0x1c4c00987048063 0x438689270fd2 0x3f201bc0310e2e)))) (q (q (q (w 0x24c05e806b07f2 0x6143f68036807b 0xb144a088f90a3a 0x72433787790942) (w 0xc438b800b0e2a 0x4c01d8704806f 0xdc37680190e26 0x171425080010e1a)) (q (w 0x19c439486770afa 0x840e4866f0ef2 0xc438b800b0e2a 0xde00b87608033) (w 0x23e437680e50d82 0xeaa01dc1850032 0x1ac40ae88050162 0x1c3405480750752))) (q (q (w 0x125c0908013002e 0xc438b828f0e32 0x1ac005802107ae 0x57448e40138032) (w 0x1bb403a823d0a52 0x1c3401e80170092 0x1c1403580130002 0x6401080310e2e)) (q (w 0x1de441182548027 0x14a433b866f0afa 0xc4401d807502ba 0x2c38a8013093e) (w 0xc438b80210032 0x1c4c32a87fa807b 0x4c24f803b00fe 0x1c5c00c800b0e2a))))) (q (q (q (q (w 0x6dc04040138062 0xf402c8063001e 0x6401b86c10026 0x1c640828019002e) (w 0xf5c0188717051e 0x6602a888c8027 0x233c12089050301 0xf0c26884230a96)) (q (w 0x1de4325862101de 0xbcc2ed85df0bc2 0x594381825d05e2 0x9b41d4845d093a) (w 0x48424f80c28063 0x113c05f40378e2a 0x96c01dc13b028a 0xf601b80af0e32))) (q (q (w 0x113c1af84dd0019 0x96c29f87e309de 0x2bc38c828f0093 0xd041f04055892e) (w 0x4641098059867a 0xd7c0a983b90dba 0x3427b879b10a6 0xf7c1a4406389ae)) (q (w 0x50408c808d069e 0x18c1cf82fd048a 0x16428540638e7a 0x13cc04884db08fa) (w 0x9141af83b9089e 0x158c00e86f9002e 0x48424b80630e32 0x1c5424f87050942)))) (q (q (q (w 0x3a43b8401d80aa 0x1d40ae801f047a 0x4c1d482e70686 0x7c04f84f2803f) (w 0xd7c2a181f70dda 0x7e00b88e9048a 0x7c28584db09e5 0x7e00b870f0e1a)) (q (w 0x2bc090803700da 0x1c00987190d3e 0x1e1ba849707ae 0x482001c0030039) (w 0x1c387800300aa 0xe24b850b0df2 0xa3c003c03d0039 0xc00ec5630e32))) (q (q (w 0xe00e86f9002e 0x128401ec0550e29 0x223c009840280b3 0x15400380370e1e) (w 0x16400b80030a12 0x7437c84970a4e 0x454033869e8007 0xdc387801f0026)) (q (w 0x125c02a80070242 0xc1cf801d0df2 0x127c01e400380b2 0x1b02001c0030e0a) (w 0x23441af400781ae 0xecc1f7821b119a 0xa24116866c803b 0x1c34058804b0d62)))))) (q (q (q (q (q (w 0x15f44588099003a 0x7601085290cee 0x1c4c386816b08f5 0x1de412b80c10096) (w 0x14a433b866f0afa 0x8ec16281130042 0xb940f581f11282 0x21340ed844f08a6)) (q (w 0x147412688f303ee 0x7437682c51282 0x95a00ec00b0e2a 0xb14055801f8f72) (w 0x7e162801e806f 0x21141f583050995 0xd7c3e4843911a2 0x150c1108453011e))) (q (q (w 0x8b447984f7116a 0x26405186b10512 0xdc38683b3003e 0x19dc2be82c50016) (w 0x7434f85270a52 0x51c00340378516 0xdc3768293007b 0xf2025c01d0d3e)) (q (w 0x12c47586b10532 0x1bb429486770afa 0x7600e869f006e 0x15a01ac0130069) (w 0xde149827d011e 0xa6435880a3003d 0x19dc2be80c5007b 0x4c34f80370a52)))) (q (q (q (w 0x7438780350dda 0x15f401e40378006 0x2c38a81c90cee 0x62a01ec0130d3e) (w 0x10e414488f30a36 0x26405181150d62 0x13cc06c801f0d82 0x43868527007a)) (q (w 0x1c540e486770afa 0x1c3c009869f0016 0xd437680370516 0x6001801d0e1e) (w 0x154c142836f0111 0x1b72005c53f09ba 0xd7c22782d70502 0x82415082a90016))) (q (q (w 0x1c641478853003b 0x249c0d18828803f 0x15f43898233127a 0x1de433887290cee) (w 0xd638a81c90cde 0x1cf401584310e19 0x38c03981dd006a 0x15f43a6892f0dda)) (q (w 0x72433b86710bce 0x1f8c27482ad0e2a 0xa3c22782170dba 0xac38940358a7e) (w 0x19c40b2857d0e9a 0x2c40e4811b0cee 0x1c4c07b8704806f 0x1c5402484ad096a))))) (q (q (q (q (w 0x221438680b1006e 0xa3c429803506be 0x1c4c0dd8528806f 0x1ac40e981fd0dda) (w 0x7c01a835f006e 0x1c6414788530a7e 0xd60418048803f 0x51201bc1d30d61)) (q (w 0x1c1201ec44f086a 0x196c1cf84d500b6 0x1e6c4588089034e 0xd8444284dd0e1a) (w 0x15e405c803d06be 0x1ac401b86ed047a 0x19dc2be88530a7e 0x19bc3bc86710e52))) (q (q (w 0xd438a845d0a52 0xde38c828f003e 0x154a01dc8530075 0x42421080c9004a) (w 0xdc45e80b10476 0x214c29f871308c6 0x19dc2be803b0e1a 0x7c01a85290ce2)) (q (w 0x1e6a01ac719051e 0x1fc00686b109ee 0x1d3401a84d70056 0x14a433b86710afa) (w 0xa3c01d870d003e 0xa3c429801d0e32 0x437c85630e32 0xa404d40018006)))) (q (q (q (w 0x1a7c009870e8007 0x2c10b835e801b 0x2c404401390a6 0xfa200ec6dd10a6) (w 0x9e4097401f926a 0x51422780248053 0x192012c8530e62 0x1832015c35f08c6)) (q (w 0x3c419a8043061e 0xd62cc860101a6 0x157428d801f0441 0x7e3e982d3118e) (w 0x146420f800308e9 0xe25c84d7088a 0x7a01bc4210049 0x1a14386401f88aa))) (q (q (w 0xc0c887128077 0x1c140c881708007 0xf634f852f07e2 0x7e0168531003d) (w 0x25c02f83bb001d 0x1c54382808500e2 0x1a4045400f8fa6 0x1dc00c81a9001e)) (q (w 0x1bc01687d3029e 0x43405d400f8dda 0x1a4400d870507e2 0x22c42f0859b001e) (w 0x37c037801f0dda 0x1a7c0748455028e 0x614243400f805a 0xdec020837f010e))))))) (q (q (q (q (q (q (w 0xd4078804d04de 0x126c17585990ca6 0xfc422e87050d02 0x1bb43e685330e26) (w 0x3c360803f01ae 0x10a4211803d005a 0x3a43e987150e32 0x224c01d80370d3e)) (q (w 0x22b417d802a801f 0x240688095119a 0xa5c1f685bf004e 0x2638687d30766) (w 0x154c25c85190405 0xc0c884df0e26 0x1c6402e88810e0a 0x1084358869f085a))) (q (q (w 0xe00784210012 0x1c1425c80f70e25 0x2c41fa88810a56 0xec1fa86b1015a) (w 0xe38b800f0006 0x2607886810b31 0x1c4a007c3ed0169 0x1f3409887050012)) (q (w 0x14c3ed88ab0d1a 0xfa2004c69f0156 0x1154165851b0052 0x35c36080ed0e8e) (w 0x1bb40e78713097e 0x2ac3e987150012 0x5c0b040098d3e 0x1ac4004807d005a)))) (q (q (q (w 0x1c64007870d085a 0xc21086f9004a 0x224c38b40038e2e 0x10cc1af40038006) (w 0x64438640098872 0x1f3402e87050e26 0x1eb2007c7170d0a 0x19342be8621002a)) (q (w 0x1f34350820d0c9e 0x1a6c3e986a300ba 0xc00786850d3a 0x224c38b88810e2e) (w 0x58c02340038e2e 0x56001870e801f 0x1c5a00bc05d0e2d 0x5ac105401982da))) (q (q (w 0x43c00a401b86be 0x9943e38274803f 0x8fc0c2801f01b2 0x1be400a801700a2) (w 0x7fc38b816d02e2 0xc0dc40258e2e 0x9e1de80eb0e2e 0xcb404d80610691)) (q (w 0x13c0a082fd046a 0x231c14d835f048a 0x5c3e9800305a6 0xe9438b84c5003e) (w 0x2524482893c8053 0x195a015c5c50afa 0x574274848310be 0x148422d80450ab6))))) (q (q (q (q (w 0x231c00d835f0a32 0x12e436082d30536 0x6418884a30e26 0x5400b801f00a2) (w 0x1c3400a80d90e2e 0x195c469855a8037 0x128c007802b0442 0x8fc0c2831108ba)) (q (w 0x181c019400f80a2 0x29c08f802b00f6 0x8fc25182d90132 0xb7401c402b80a2) (w 0xe8c03c80090056 0x4c40a186910d62 0x231c1af8885001e 0x7c38682d30536))) (q (q (w 0x14400c801b005e 0x19c00a8017004a 0x272004c027002a 0x13640f385190112) (w 0xa41228141049e 0xe7c01282d9002e 0xa6c16988c706be 0x2410c400f803e)) (q (w 0x1c1200cc70d0e2e 0x8c1bb40098012 0xbf422081e70136 0x136400782450282) (w 0xe7c38a80310e26 0xa6c463835f0012 0x7c00b87d305a6 0x540558011077a)))) (q (q (q (w 0x5403387170032 0xe0008003001a 0x1f34004c0010e2d 0x46001829c801f) (w 0xada00ac0030411 0xc14640178006 0x6e00181e48033 0x3e200fc00304f5)) (q (w 0xc01040238006 0x2e001800a8043 0x4a00ec0030039 0x8c06440038006) (w 0x214c005855706be 0xe00a8003003a 0x22005c05d0011 0x21d2009c69f07f6))) (q (q (w 0x1c376401588aa 0x7a2011c013003b 0x8c3768717002a 0x1200ac0130002) (w 0x1638b86c10d0a 0x400282d30035 0x1c34000c013002a 0x1c00c86b0800b)) (q (w 0x1bb438c82eb014a 0x1c1434f80510e26 0x2c00288811126 0x7434f4007801e) (w 0x1e449800708aa 0x14405280110d61 0x1c4c382871905d6 0x3c00580050d3e)))))) (q (q (q (w 0x224c003801701c6 0x1f4c23188810006 0xe37c800f0012 0x32003c8ab0011) (w 0x3ac200400d8006 0x1c0048003001a 0x1e01080038002 0x35c076400d8d3e)) (q (w 0x46001800d003e 0x4435881030251 0x144389871905d6 0x7c0e081ff0262) (w 0x1c002800d0012 0x16001800b001e 0x24007801703d9 0x1438786ed0006))) (q (w 0x4004800702a2 0x91156 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h120 h122 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2755958 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1143 21),(R Z2271 u112 112),Z3653⟩,⟨Z376,(R u94 (R u85 Z1475 85) 94),Z2610,Z3872⟩,⟨Z621,Z1753,(R u120 Z2888 120),Z4103⟩,⟨(R Z932 u81 81),(R u37 Z1969 37),Z3351,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z65 65),Z1194,Z2329,Z3713⟩,⟨Z469,(R u94 Z1544 94),Z2656,Z3932⟩,⟨(R u11 Z731 11),Z1800,(R u121 Z2943 121),Z4151⟩,⟨Z972,Z2050,Z3458,Z972⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R Z2378 u112 112),Z3765⟩,⟨Z495,Z1584,Z2688,(R (R Z3972 u48 48) u112 112)⟩,⟨Z791,Z1855,(R u121 Z3137 121),Z791⟩,⟨Z1031,(R (R Z2138 u44 44) u58 58),Z3509,Z1031⟩⟩,⟨⟨Z180,(R u94 Z1331 94),(R u121 Z2516 121),Z3823⟩,⟨(R u11 Z528 11),(R u94 Z1635 94),(R u120 Z2795 120),Z4042⟩,⟨Z896,Z1905,(R u127 (R Z3263 u123 123) 127),Z896⟩,⟨(R u21 Z1080 21),(R Z2217 u123 123),Z3569,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u37 Z2284 37),Z3661⟩,⟨Z403,(R u94 Z1529 94),(R Z2618 u59 59),Z3888⟩,⟨Z648,(R Z1761 u97 97),(R (R u120 Z2910 120) u128 128),Z4107⟩,⟨Z943,(R u37 Z1973 37),Z3385,Z943⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1215 120),Z2346,Z3733⟩,⟨Z474,(R u94 Z1548 94),Z2663,Z3944⟩,⟨(R u11 Z743 11),(R Z1813 u97 97),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u11 Z743 11)⟩,⟨(R Z988 u81 81),(R u57 Z2067 57),Z3471,(R Z988 u81 81)⟩⟩,⟨⟨Z156,(R u121 Z1268 121),Z2395,Z3776⟩,⟨Z500,(R u127 Z1588 127),(R u120 Z2692 120),Z3979⟩,⟨(R Z802 u48 48),Z1867,(R u64 Z3161 64),(R Z802 u48 48)⟩,⟨(R Z1039 u92 92),Z2144,Z3519,(R Z1039 u92 92)⟩⟩,⟨⟨Z186,(R u11 Z1355 11),Z2551,Z3835⟩,⟨(R u11 Z533 11),Z1723,Z2806,Z4050⟩,⟨Z901,(R u37 Z1911 37),Z3317,Z901⟩,⟨(R u94 (R u85 Z1104 85) 94),(R (R Z2222 u75 75) u123 123),Z3608,(R u94 (R u85 Z1104 85) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1168 85),Z2299,Z3668⟩,⟨(R u11 (R u1 Z420 1) 11),(R u94 Z1536 94),(R Z2644 u123 123),(R (R Z3909 u48 48) u112 112)⟩,⟨Z684,Z1773,(R u57 Z2926 57),Z4130⟩,⟨Z954,(R u101 Z1995 101),Z3417,Z954⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1221 120),Z2361,Z3745⟩,⟨Z478,Z1556,Z2677,(R (R Z3952 u48 48) u112 112)⟩,⟨Z777,Z1819,(R (R (R Z3102 u92 92) u122 122) u123 123),Z777⟩,⟨Z1001,(R u57 Z2083 57),Z3495,Z1001⟩⟩,⟨⟨Z161,Z1288,(R u127 Z2424 127),Z3784⟩,⟨Z506,(R u127 Z1597 127),Z2771,Z4022⟩,⟨Z806,(R u37 Z1873 37),(R u94 Z3204 94),Z806⟩,⟨(R u21 Z1046 21),(R Z2167 u122 122),Z3534,(R u21 Z1046 21)⟩⟩,⟨⟨Z262,(R (R (R Z1390 u75 75) u92 92) u123 123),(R Z2565 u58 58),Z3859⟩,⟨(R (R Z591 u28 28) u44 44),Z1729,(R u120 Z2838 120),Z4058⟩,⟨Z921,(R u101 Z1934 101),Z3322,Z921⟩,⟨(R u94 (R u85 Z1111 85) 94),Z2257,Z3620,(R u94 (R u85 Z1111 85) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,(R u101 Z2313 101),Z3696⟩,⟨Z459,(R u94 Z1540 94),Z2649,Z3925⟩,⟨(R Z695 u30 30),(R Z1788 u33 33),(R u121 Z2939 121),(R (R Z4139 u48 48) u112 112)⟩,⟨Z967,Z2011,Z3433,Z967⟩⟩,⟨⟨(R u65 Z118 65),Z1229,Z2373,Z3754⟩,⟨Z486,(R Z1579 u63 63),(R u120 Z2684 120),Z3963⟩,⟨Z783,(R Z1843 u44 44),(R u57 Z3112 57),Z783⟩,⟨(R Z1015 u28 28),(R u121 Z2102 121),Z3503,(R Z1015 u28 28)⟩⟩,⟨⟨Z175,(R (R Z1312 u28 28) u58 58),(R Z2430 u112 112),Z3810⟩,⟨(R u11 Z519 11),Z1606,(R u120 Z2791 120),Z4034⟩,⟨Z817,(R u101 Z1889 101),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z817⟩,⟨(R u85 Z1066 85),(R u11 Z2188 11),Z3560,(R u85 Z1066 85)⟩⟩,⟨⟨Z288,(R u21 Z1458 21),(R Z2591 u122 122),Z3866⟩,⟨(R Z613 u75 75),(R Z1737 u33 33),(R u120 Z2842 120),(R (R Z4070 u48 48) u112 112)⟩,⟨Z927,Z1958,Z3328,Z927⟩,⟨(R u21 Z1131 21),Z2264,Z3641,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1144 21),(R Z2272 u112 112),Z3656⟩,⟨Z377,(R u94 (R u85 Z1478 85) 94),(R Z2615 u59 59),Z3874⟩,⟨Z622,Z1754,(R (R u120 Z2906 120) u128 128),Z4104⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),Z3352,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z67 65),Z1199,Z2335,Z3715⟩,⟨Z471,(R u94 Z1545 94),Z2657,Z3933⟩,⟨(R u11 Z736 11),Z1801,(R u121 Z2944 121),Z4152⟩,⟨Z980,(R u120 Z2053 120),Z3467,Z980⟩⟩,⟨⟨Z150,(R u57 Z1248 57),(R Z2379 u112 112),Z3773⟩,⟨Z496,Z1585,Z2689,Z3973⟩,⟨Z794,Z1857,(R u127 (R u121 Z3143 121) 127),Z794⟩,⟨(R Z1036 u92 92),(R (R Z2140 u44 44) u58 58),Z3512,(R Z1036 u92 92)⟩⟩,⟨⟨Z181,(R (R Z1338 u92 92) u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3825⟩,⟨(R u11 Z530 11),(R u94 Z1646 94),Z2796,Z4043⟩,⟨Z897,(R u37 Z1906 37),(R u64 Z3277 64),Z897⟩,⟨(R u21 Z1082 21),(R (R Z2219 u75 75) u123 123),Z3570,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),(R u37 Z2287 37),Z3663⟩,⟨Z405,(R u94 Z1530 94),(R Z2619 u59 59),Z3892⟩,⟨(R Z668 u69 69),Z1765,(R (R u120 Z2911 120) u128 128),Z4111⟩,⟨Z944,(R u101 Z1985 101),Z3390,Z944⟩⟩,⟨⟨Z87,Z1216,Z2347,Z3735⟩,⟨Z475,(R u94 Z1550 94),Z2667,Z3945⟩,⟨Z748,(R Z1814 u97 97),(R (R (R Z3099 u122 122) u123 123) u128 128),Z748⟩,⟨Z989,(R u57 Z2070 57),Z3488,Z989⟩⟩,⟨⟨Z158,(R u121 Z1271 121),Z2400,Z3780⟩,⟨Z501,(R u127 Z1589 127),Z2697,Z4017⟩,⟨(R Z803 u48 48),Z1868,Z3166,(R Z803 u48 48)⟩,⟨(R Z1040 u92 92),Z2147,Z3521,(R Z1040 u92 92)⟩⟩,⟨⟨Z187,(R u11 Z1358 11),Z2560,Z3841⟩,⟨Z565,Z1726,(R (R (R Z2827 u53 53) u56 56) u63 63),Z4053⟩,⟨Z903,(R u37 Z1912 37),Z3318,Z903⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2251,Z3609,(R u94 (R u85 Z1107 85) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1170 85),(R u101 Z2304 101),Z3670⟩,⟨(R u65 Z440 65),(R u94 Z1537 94),(R Z2645 u123 123),Z3919⟩,⟨Z689,Z1774,(R u57 Z2927 57),(R (R Z4133 u48 48) u112 112)⟩,⟨Z956,(R u101 Z1996 101),Z3424,Z956⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u120 Z1223 120),Z2362,Z3746⟩,⟨Z479,Z1558,(R u120 Z2678 120),Z3953⟩,⟨Z779,Z1822,(R (R (R Z3103 u92 92) u123 123) u128 128),Z779⟩,⟨(R Z1011 u28 28),(R u121 Z2093 121),Z3496,(R Z1011 u28 28)⟩⟩,⟨⟨Z163,Z1296,(R u127 Z2425 127),Z3786⟩,⟨(R u11 Z513 11),(R u127 Z1598 127),(R (R Z2776 u53 53) u56 56),(R (R Z4025 u48 48) u112 112)⟩,⟨Z808,(R u37 Z1875 37),(R (R Z3205 u122 122) u128 128),Z808⟩,⟨(R u21 Z1050 21),(R Z2168 u122 122),Z3543,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1391 u75 75) u92 92) u123 123),Z2580,Z3862⟩,⟨Z604,Z1732,(R u120 Z2839 120),Z4062⟩,⟨Z922,(R u101 Z1936 101),Z3325,Z922⟩,⟨(R u85 Z1112 85),Z2258,Z3632,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1187,(R u101 Z2316 101),Z3707⟩,⟨Z463,(R u94 Z1541 94),Z2650,Z3928⟩,⟨(R Z697 u30 30),Z1796,(R u121 Z2940 121),Z4141⟩,⟨Z968,(R (R Z2035 u48 48) u56 56),Z3437,Z968⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2374,Z3756⟩,⟨Z488,Z1580,(R u120 Z2685 120),Z3965⟩,⟨Z785,(R Z1844 u44 44),(R u57 Z3124 57),Z785⟩,⟨Z1016,(R u121 Z2106 121),Z3505,Z1016⟩⟩,⟨⟨Z176,(R (R Z1313 u30 30) u58 58),Z2488,Z3813⟩,⟨(R u11 Z521 11),(R u64 Z1615 64),(R u120 Z2792 120),Z4035⟩,⟨Z820,(R u101 Z1891 101),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z820⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2191 u44 44) u59 59),Z3563,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z293,(R u21 Z1462 21),(R Z2592 u122 122),Z3868⟩,⟨(R (R Z614 u75 75) u92 92),Z1749,(R u127 Z2849 127),Z4071⟩,⟨Z928,(R u37 Z1959 37),Z3331,Z928⟩,⟨(R u21 Z1133 21),Z2265,Z3642,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1145 21),(R Z2274 u112 112),Z3658⟩,⟨Z400,(R u94 (R u85 Z1481 85) 94),(R Z2616 u59 59),Z3875⟩,⟨(R Z643 u5 5),Z1755,(R (R u120 Z2907 120) u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨Z936,(R u37 Z1971 37),Z3372,Z936⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u56 56),Z2336,Z3716⟩,⟨Z472,(R u94 Z1546 94),Z2661,Z3937⟩,⟨(R u11 Z741 11),Z1808,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u11 Z741 11)⟩,⟨Z981,(R u120 Z2056 120),Z3469,Z981⟩⟩,⟨⟨Z151,(R Z1256 u17 17),(R Z2381 u112 112),Z3774⟩,⟨Z497,(R u127 Z1586 127),(R u120 Z2690 120),Z3974⟩,⟨(R Z800 u48 48),Z1861,(R u127 (R u121 Z3144 121) 127),(R Z800 u48 48)⟩,⟨(R Z1037 u92 92),(R (R Z2141 u44 44) u58 58),Z3515,(R Z1037 u92 92)⟩⟩,⟨⟨Z182,Z1341,Z2541,Z3830⟩,⟨(R u11 Z531 11),(R (R Z1657 u92 92) u128 128),Z2797,Z4047⟩,⟨Z898,(R u37 Z1907 37),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z898⟩,⟨(R Z1102 u30 30),(R (R Z2220 u75 75) u123 123),Z3572,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),(R u37 Z2290 37),Z3665⟩,⟨(R u11 (R u1 Z408 1) 11),(R u94 Z1532 94),(R Z2641 u123 123),Z3895⟩,⟨Z671,Z1770,(R u57 Z2923 57),(R (R Z4115 u48 48) u112 112)⟩,⟨Z945,(R u101 Z1986 101),Z3399,Z945⟩⟩,⟨⟨Z88,(R u120 Z1217 120),Z2348,Z3742⟩,⟨Z476,Z1553,(R u120 Z2674 120),Z3946⟩,⟨(R Z771 u75 75),(R Z1817 u97 97),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z771 u75 75)⟩,⟨Z990,(R u57 Z2074 57),Z3489,Z990⟩⟩,⟨⟨Z159,(R u121 Z1274 121),(R (R Z2406 u48 48) u63 63),Z3782⟩,⟨Z503,(R u127 Z1592 127),Z2753,Z4018⟩,⟨Z804,Z1869,(R (R Z3183 u30 30) u58 58),Z804⟩,⟨(R Z1041 u92 92),(R Z2164 u122 122),Z3524,(R Z1041 u92 92)⟩⟩,⟨⟨Z188,(R (R Z1363 u28 28) u59 59),(R Z2562 u58 58),Z3854⟩,⟨(R u11 Z566 11),Z1727,(R (R (R Z2830 u53 53) u56 56) u63 63),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z908 u17 17),(R u37 Z1913 37),Z3319,(R Z908 u17 17)⟩,⟨(R u85 Z1108 85),Z2252,Z3613,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1171 85),(R u101 Z2310 101),Z3689⟩,⟨(R u65 Z441 65),(R u94 Z1538 94),(R Z2646 u123 123),Z3922⟩,⟨(R Z692 u30 30),Z1782,(R u57 Z2928 57),(R (R Z4134 u48 48) u112 112)⟩,⟨(R Z957 u17 17),(R u101 Z1997 101),Z3425,(R Z957 u17 17)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u120 Z1224 120),Z2365,Z3749⟩,⟨Z480,Z1561,(R u120 Z2679 120),Z3954⟩,⟨Z780,(R Z1839 u44 44),Z3105,Z780⟩,⟨(R Z1013 u28 28),(R u121 Z2096 121),Z3500,(R Z1013 u28 28)⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u127 Z2427 127),Z3789⟩,⟨(R u11 Z516 11),(R u127 Z1599 127),(R (R Z2777 u53 53) u56 56),Z4027⟩,⟨Z809,(R u37 Z1879 37),(R u127 Z3253 127),Z809⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2169 u122 122),Z3547,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1392 u75 75) u92 92) u123 123),(R Z2588 u122 122),Z3863⟩,⟨Z609,(R Z1734 u33 33),(R u127 (R u120 Z2840 120) 127),Z4063⟩,⟨Z923,(R u101 Z1937 101),Z3326,Z923⟩,⟨Z1129,Z2259,Z3635,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1188,(R u101 Z2317 101),Z3708⟩,⟨Z465,(R u94 Z1542 94),Z2651,Z3929⟩,⟨(R u94 Z716 94),Z1797,(R u121 Z2941 121),Z4145⟩,⟨Z970,(R u120 Z2043 120),Z3439,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),Z2375,Z3757⟩,⟨Z489,Z1582,(R u120 Z2686 120),Z3966⟩,⟨Z788,Z1845,(R (R Z3129 u53 53) u63 63),Z788⟩,⟨Z1018,Z2117,Z3506,Z1018⟩⟩,⟨⟨Z177,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3817⟩,⟨(R u11 Z522 11),(R u64 Z1626 64),(R u120 Z2793 120),Z4038⟩,⟨Z883,(R u101 Z1895 101),(R (R u127 (R Z3260 u123 123) 127) u128 128),Z883⟩,⟨Z1076,Z2197,Z3564,Z1076⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1464 21),(R Z2593 u122 122),Z3869⟩,⟨(R (R Z615 u75 75) u92 92),Z1750,(R u127 Z2850 127),Z4072⟩,⟨Z929,(R u37 Z1960 37),Z3339,Z929⟩,⟨(R u21 Z1141 21),Z2269,Z3645,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1154,(R u37 Z2278 37),Z3660⟩,⟨Z401,(R u94 Z1527 94),Z2617,Z3881⟩,⟨(R Z644 u5 5),Z1758,(R (R u120 Z2909 120) u128 128),Z4106⟩,⟨Z941,(R u37 Z1972 37),Z3375,Z941⟩⟩,⟨⟨(R u65 Z70 65),Z1213,Z2339,Z3721⟩,⟨Z473,(R u94 Z1547 94),Z2662,Z3943⟩,⟨(R u11 Z742 11),Z1811,Z3052,(R u11 Z742 11)⟩,⟨Z982,(R Z2059 u112 112),Z3470,Z982⟩⟩,⟨⟨Z155,(R u121 Z1265 121),Z2382,Z3775⟩,⟨Z499,Z1587,(R u120 Z2691 120),Z3978⟩,⟨(R Z801 u48 48),Z1865,Z3158,(R Z801 u48 48)⟩,⟨Z1038,(R (R Z2143 u44 44) u58 58),Z3517,Z1038⟩⟩,⟨⟨Z183,(R u11 Z1353 11),Z2547,Z3833⟩,⟨(R u11 Z532 11),Z1712,(R Z2804 u117 117),Z4048⟩,⟨Z899,(R u37 Z1910 37),(R u64 (R (R Z3290 u48 48) u56 56) 64),Z899⟩,⟨(R u85 Z1103 85),(R (R Z2221 u75 75) u123 123),Z3579,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1166 85),(R u37 Z2296 37),Z3666⟩,⟨(R u1 Z414 1),(R u94 Z1533 94),(R Z2642 u123 123),Z3906⟩,⟨Z678,Z1771,(R u57 Z2925 57),(R (R Z4124 u48 48) u112 112)⟩,⟨Z946,(R u101 Z1987 101),Z3412,Z946⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1219,(R Z2353 u48 48),Z3743⟩,⟨Z477,Z1554,Z2676,Z3949⟩,⟨(R Z775 u75 75),Z1818,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z775 u75 75)⟩,⟨Z992,(R u57 Z2080 57),Z3493,Z992⟩⟩,⟨⟨Z160,(R u121 Z1277 121),(R u127 Z2420 127),Z3783⟩,⟨Z505,(R u127 Z1595 127),Z2770,Z4019⟩,⟨Z805,Z1870,(R u94 Z3194 94),Z805⟩,⟨(R u21 Z1044 21),(R Z2166 u122 122),Z3528,(R u21 Z1044 21)⟩⟩,⟨⟨Z261,(R (R Z1389 u92 92) u123 123),(R Z2563 u58 58),Z3858⟩,⟨(R u11 Z567 11),Z1728,(R u127 (R u120 Z2837 120) 127),Z4057⟩,⟨Z920,(R u101 Z1933 101),Z3321,Z920⟩,⟨(R u85 Z1109 85),Z2253,Z3619,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1180,(R u101 Z2311 101),Z3690⟩,⟨(R Z455 u75 75),(R u94 Z1539 94),Z2647,Z3924⟩,⟨(R Z694 u30 30),Z1785,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z962 u17 17),(R u101 Z1998 101),Z3428,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1226 120),Z2372,Z3752⟩,⟨Z481,(R Z1575 u63 63),(R u120 Z2680 120),Z3958⟩,⟨Z782,(R Z1842 u44 44),(R u57 Z3111 57),Z782⟩,⟨(R Z1014 u28 28),(R u121 Z2100 121),Z3501,(R Z1014 u28 28)⟩⟩,⟨⟨Z174,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u127 Z2428 127),Z3792⟩,⟨(R u11 Z518 11),Z1600,(R u120 Z2790 120),Z4032⟩,⟨Z815,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u127 Z3257 127),Z815⟩,⟨(R u85 Z1060 85),Z2170,Z3559,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,(R (R Z1393 u75 75) u123 123),(R Z2589 u122 122),Z3864⟩,⟨(R (R Z612 u75 75) u92 92),(R Z1735 u33 33),(R u127 (R u120 Z2841 120) 127),Z4067⟩,⟨Z924,Z1957,Z3327,Z924⟩,⟨(R u21 Z1130 21),Z2263,Z3639,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1193,Z2325,Z3712⟩,⟨Z466,(R u94 Z1543 94),Z2655,(R (R Z3931 u48 48) u112 112)⟩,⟨Z719,Z1798,(R u121 Z2942 121),Z4146⟩,⟨Z971,(R u120 Z2049 120),Z3445,Z971⟩⟩,⟨⟨(R Z139 u75 75),(R u57 Z1242 57),(R Z2377 u112 112),Z3763⟩,⟨Z492,(R u127 Z1583 127),Z2687,Z3969⟩,⟨Z789,Z1849,(R u127 (R u121 Z3132 121) 127),Z789⟩,⟨Z1027,Z2135,Z3508,Z1027⟩⟩,⟨⟨Z179,(R u94 Z1319 94),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3820⟩,⟨(R u11 Z525 11),(R (R Z1627 u28 28) u30 30),(R u120 Z2794 120),(R (R Z4041 u48 48) u112 112)⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z894⟩,⟨(R u21 Z1077 21),Z2201,Z3568,(R u21 Z1077 21)⟩⟩,⟨⟨Z331,(R u21 Z1467 21),Z2594,Z3871⟩,⟨(R Z617 u92 92),Z1752,(R u127 Z2852 127),Z4077⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),Z3341,(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R Z2270 u112 112),Z3651,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
