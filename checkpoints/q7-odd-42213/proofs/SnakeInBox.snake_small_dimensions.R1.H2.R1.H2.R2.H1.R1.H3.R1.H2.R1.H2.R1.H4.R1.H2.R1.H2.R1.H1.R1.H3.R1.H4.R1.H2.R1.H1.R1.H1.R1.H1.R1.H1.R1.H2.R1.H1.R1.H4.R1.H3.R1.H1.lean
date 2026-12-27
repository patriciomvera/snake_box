import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2695335 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 8855446076609906966672) (lf 1859763)) (node (lf 87420906365063) (lf 9076653868811560468630) (lf 8389369947) (lf 3195139)) (node (lf 118209782210711) (lf 117111747289221) (lf 194620404039779) (lf 3244399)) (node (lf 125906229502117) (lf 14027432133) (lf 139104396091621) (lf 138553901154406))) (node (node (lf 9463472261) (lf 1450033) (lf 50583239802900) (lf 16577650871)) (node (lf 1204243) (lf 9224227824150620029082) (lf 139103322218701) (lf 3195173)) (node (lf 102265185853586) (lf 12027736550504854511622) (lf 9003074083391570215076) (lf 117658348077086)) (node (lf 10847144907794660253702) (lf 5302181903) (lf 7584211023) (lf 10847144907794660253702))) (node (node (lf 4764917767) (lf 1080961229026328744) (lf 47834259308566) (lf 68727664902204)) (node (lf 3556941829) (lf 34638576148511) (lf 6375989279) (lf 3178813)) (node (lf 34636831121431) (lf 40136939708425) (lf 9076843046387410583718) (lf 131953610063926)) (node (lf 26391030841352) (lf 53331750412361) (lf 62129789829168) (lf 26391030841352))) (node (node (lf 9740205138888510980100) (lf 32988906012708) (lf 4501428942933745877018) (lf 8255299647)) (node (lf 47830836371463) (lf 42336097181701) (lf 436900847076114464) (lf 3260747)) (node (lf 123705863954577) (lf 1044949476249731208) (lf 128108474212521) (lf 126458065109076)) (node (lf 3288703013) (lf 132505178595529) (lf 811059) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 5704933395) (lf 16712114405)) (node (lf 113811198713999) (lf 1482921) (lf 68725987057741) (lf 3293443)) (node (lf 1319063) (lf 1026932878649892996) (lf 59930162520101) (lf 3252619)) (node (lf 1026915284316102788) (lf 15906480325) (lf 139104396091565) (lf 1026915284316102788))) (node (node (lf 10000375941) (lf 62125695672361) (lf 1098999269653364932) (lf 2056315)) (node (lf 10134659219) (lf 8389107771) (lf 1826911) (lf 3211559)) (node (lf 4093911067) (lf 127008023060679) (lf 56631493189671) (lf 138549069316126)) (node (lf 127005875364007) (lf 14027448519) (lf 13503521126143398363182) (lf 127005875364007))) (node (node (lf 13355786375) (lf 3557187603) (lf 122609976533143) (lf 68726725247036)) (node (lf 12147925139) (lf 4228309039) (lf 123710025162911) (lf 3350935)) (node (lf 7010483411371519295630) (lf 360328107062231048) (lf 136904835916005) (lf 1736788)) (node (lf 15637815465) (lf 53331750395977) (lf 141303419347177) (lf 15637815465))) (node (node (lf 13490004103) (lf 12685058213) (lf 14967070931) (lf 8188182590)) (node (lf 10256777031044682629126) (lf 55531042086981) (lf 53332488618016) (lf 3342673)) (node (lf 55528357437477) (lf 1695949) (lf 1941613) (lf 131955757547606)) (node (lf 7315234853) (lf 132505178595473) (lf 2056437) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 16040468655) (lf 14698586323) (lf 16980549813)) (node (lf 783713206245908614) (lf 4228358203) (lf 6241820749) (lf 3211535)) (node (lf 1220745) (lf 56630151028807) (lf 55531914428452) (lf 1179664)) (node (lf 25841275035655) (lf 15906480269) (lf 130307497500845) (lf 25841275035655))) (node (node (lf 13221666949) (lf 97318524493969) (lf 9003002017000365523092) (lf 1007707)) (node (lf 12013723795) (lf 8389107757) (lf 53332690001951) (lf 3162411)) (node (lf 6241394709) (lf 118211393151111) (lf 56631426072614) (lf 136350717116456)) (node (lf 1035923583082487942) (lf 14966972615) (lf 131407143362735) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 12550840499) (lf 1108003719927611542) (lf 139104127525053)) (node (lf 14295670933) (lf 105015911309471) (lf 1008928926708973774) (lf 3342661)) (node (lf 8191210140627843072142) (lf 114912455614661) (lf 132506789404873) (lf 1884262)) (node (lf 483373) (lf 62127843418129) (lf 9445818464107210014896) (lf 483373))) (node (node (lf 11342520453) (lf 30239992635415) (lf 16846119067) (lf 141304224751841)) (node (lf 12282224791) (lf 11953940565911115702276) (lf 1153045214564942032) (lf 3228003)) (node (lf 29140078338053) (lf 1679437) (lf 68727060930637) (lf 131956428636256)) (node (lf 12685025453) (lf 123709085556881) (lf 2056439) (lf 12685025453)))) (node (node (node (lf 2483200005) (lf 12819226767) (lf 981902380739747986) (lf 16712130791)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 139103322218715) (lf 3326231)) (node (lf 6107160603) (lf 56630687948871) (lf 9003074085041039229124) (lf 100066161770526)) (node (lf 56627600613383) (lf 6376005711) (lf 1957999) (lf 56627600613383))) (node (node (lf 1543577607) (lf 132503030833321) (lf 47834326425623) (lf 138555311210682)) (node (lf 1220629) (lf 103916332548268) (lf 6376087583) (lf 3309867)) (node (lf 270233571573268492) (lf 1035941177416278150) (lf 131407143297191) (lf 1490998)) (node (lf 22542605918217) (lf 14966972559) (lf 1974385) (lf 22542605918217))) (node (node (lf 22541129293831) (lf 837769598330101906) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 30238650327059) (lf 105015575691422) (lf 1843297) (lf 3342663)) (node (lf 6509830161) (lf 936859236700815496) (lf 136905372803301) (lf 116561655005256)) (node (lf 1532077) (lf 62128917192721) (lf 1007715) (lf 1532077))) (node (node (lf 13490069641) (lf 30239925518358) (lf 68725987057755) (lf 141304157569248)) (node (lf 14429905047) (lf 125908377215173) (lf 1153045214564843680) (lf 3244397)) (node (lf 10773348927599370608644) (lf 6241755205) (lf 68726792429613) (lf 136354743648356)) (node (lf 15906218149) (lf 132505178546321) (lf 2056419) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 1728595) (lf 1728691)) (node (lf 96216999387271) (lf 1499317) (lf 53332555767885) (lf 3227907)) (node (lf 118209782145159) (lf 125907840311429) (lf 15504023779) (lf 3285391)) (node (lf 125905692565637) (lf 14832771277) (lf 132507057823949) (lf 136355548954736))) (node (node (lf 10000343173) (lf 26941189333009) (lf 46734747664404) (lf 2039929)) (node (lf 1543675923) (lf 1548349) (lf 139103053717709) (lf 3227941)) (node (lf 119859250970779) (lf 118211393167559) (lf 9003074085041038983332) (lf 125354929586206)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 7584210991) (lf 10847144912193109417990))) (node (node (lf 4765048839) (lf 1466419) (lf 51682885550102) (lf 68727664771132)) (node (lf 5704425477) (lf 4228341815) (lf 123710025195735) (lf 3309885)) (node (lf 34636696870935) (lf 44535120453641) (lf 9076870068535266164902) (lf 136351656640566)) (node (lf 26391030824968) (lf 62127843434569) (lf 62129789599792) (lf 26391030824968))) (node (node (lf 9731907719) (lf 32988906012692) (lf 14967087323) (lf 8255168575)) (node (lf 47832447049751) (lf 55531042054213) (lf 53332622934048) (lf 3293515)) (node (lf 15100813457) (lf 647245) (lf 132506789159081) (lf 138552693194836)) (node (lf 4094042157) (lf 114912858284177) (lf 679987) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 6107619411) (lf 16712114389)) (node (lf 96217938911367) (lf 2039989) (lf 6510321741) (lf 3326211)) (node (lf 1237129) (lf 1026937276964839556) (lf 59930162274341) (lf 3187075)) (node (lf 1026919682362613892) (lf 13758931085) (lf 132507057627309) (lf 1026919682362613892))) (node (node (lf 11074117765) (lf 62125695639569) (lf 990909030104334484) (lf 1024123)) (node (lf 10403094675) (lf 4094074925) (lf 6510338139) (lf 3227943)) (node (lf 6241345557) (lf 118210990497927) (lf 61029808136231) (lf 1376296)) (node (lf 127005338427527) (lf 14966989007) (lf 132507192058063) (lf 127005338427527))) (node (node (lf 10134610055) (lf 3959873587) (lf 1108007568553951430) (lf 141304224768221)) (node (lf 14295408787) (lf 4228309023) (lf 123710025097375) (lf 3178821)) (node (lf 8191075032088930599054) (lf 40136872591368) (lf 128108608659657) (lf 1753174)) (node (lf 15637749897) (lf 62127843418185) (lf 141303419347121) (lf 15637749897))) (node (node (lf 110512261111943) (lf 9002857884217955877012) (lf 16846151899) (lf 8188051518)) (node (lf 10671546515) (lf 55531042021381) (lf 141302345490653) (lf 3318163)) (node (lf 29139809902597) (lf 1794253) (lf 68727060930661) (lf 138552827412566)) (node (lf 7315365933) (lf 123709085556937) (lf 2007267) (lf 7315365933)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 14295916691) (lf 16443547861)) (node (lf 927837190414786694) (lf 4094124083) (lf 8389369941) (lf 3211543)) (node (lf 1319049) (lf 56630687899719) (lf 59380406452260) (lf 117657408552976)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 1080994217999302828) (lf 56628003282983))) (node (node (lf 13221798021) (lf 132503030849705) (lf 1098999269653250196) (lf 1007675)) (node (lf 12013756563) (lf 11658900734477227950124) (lf 6510338127) (lf 3195179)) (node (lf 6241394701) (lf 127007486173319) (lf 60480052314150) (lf 138549740404776)) (node (lf 1035927981128999046) (lf 16040714439) (lf 131957436235982) (lf 1035927981128999046))) (node (node (lf 13356032135) (lf 12148170899) (lf 1108007568553853078) (lf 9445872513900345131228)) (node (lf 117110136283269) (lf 105015642808479) (lf 1008928926708908190) (lf 3211591)) (node (lf 8191210140077751713934) (lf 128107132035271) (lf 132506789404841) (lf 1966192)) (node (lf 483375) (lf 62128917192777) (lf 8892402629997261095088) (lf 483375))) (node (node (lf 13490004101) (lf 34638307581975) (lf 9224371956933029675162) (lf 141304224686305)) (node (lf 14429708439) (lf 117111747322053) (lf 1013431976714698912) (lf 3309923)) (node (lf 55528894341157) (lf 5436448837) (lf 68727060930605) (lf 136354475212896)) (node (lf 11879686285) (lf 132505178579089) (lf 2023651) (lf 11879686285)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 1744981) (lf 16712130775)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 139103053766869) (lf 3277083)) (node (lf 10404369013426501148690) (lf 56630687883271) (lf 9003074085041039229092) (lf 1294366)) (node (lf 56628540203047) (lf 7449747535) (lf 7584211047) (lf 56628540203047))) (node (node (lf 2617319431) (lf 132503030833297) (lf 52232641372183) (lf 2072701)) (node (lf 3556941843) (lf 138551150198964) (lf 6376054863) (lf 3326251)) (node (lf 414364153214615564) (lf 1035945575865442438) (lf 9076870068535266394310) (lf 116560447045686)) (node (lf 26940786663433) (lf 16040714383) (lf 62129856946257) (lf 26940786663433))) (node (node (lf 40134925950983) (lf 1482805) (lf 6376087635) (lf 9335178535360133824700)) (node (lf 47830836371475) (lf 1613893) (lf 53332690051153) (lf 3162443)) (node (lf 1297089471455674384) (lf 8560226109437932765320) (lf 132506789388489) (lf 123158724870216)) (node (lf 1532079) (lf 101553901283135817486237712) (lf 1007699) (lf 1532079))) (node (node (lf 13490266249) (lf 34088551759894) (lf 6510321755) (lf 141303889133792)) (node (lf 118208171532435) (lf 117111478853765) (lf 1153045214430625952) (lf 3309933)) (node (lf 125905692598437) (lf 7315497029) (lf 13429734148748914294828) (lf 138553766936676)) (node (lf 12684992653) (lf 132506252353681) (lf 2056403) (lf 12684992653))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 5839167571) (lf 9224480056518695862450)) (node (lf 96217938927759) (lf 1499305) (lf 68725987057749) (lf 3252619)) (node (lf 7896026205551422750854) (lf 125908377182341) (lf 1876069) (lf 3309935)) (node (lf 125906229436549) (lf 15906513101) (lf 132507057823917) (lf 138554572243056))) (node (node (lf 11074084997) (lf 62125695688745) (lf 50583239688212) (lf 17249018101)) (node (lf 3422740499) (lf 4094124085) (lf 1008927827197329612) (lf 3309861)) (node (lf 119859250946194) (lf 127007486189767) (lf 1892455) (lf 126454441230366)) (node (lf 96218610196615) (lf 7449731087) (lf 7449927759) (lf 96218610196615))) (node (node (lf 10134560903) (lf 3691421747) (lf 423386199232135190) (lf 563017030879117372)) (node (lf 5704687637) (lf 4228341791) (lf 123710025195679) (lf 3211583)) (node (lf 88521357615255) (lf 44535120437257) (lf 9076870067985174806694) (lf 138550679928886)) (node (lf 11879653543) (lf 62128917192783) (lf 62129655382064) (lf 11879653543))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 16846135515) (lf 7449862207)) (node (lf 47832446984199) (lf 46734143692805) (lf 436900847076114464) (lf 3342667)) (node (lf 1351717) (lf 745551) (lf 9150666052579047833768) (lf 123159664394326)) (node (lf 7315267629) (lf 132506252353743) (lf 67076786634802) (lf 7315267629)))) (node (node (node (lf 9798992004) (lf 7449600047) (lf 5839151123) (lf 16980549861)) (node (lf 113810124955783) (lf 2039977) (lf 8389402717) (lf 3350935)) (node (lf 10805747849) (lf 1630279) (lf 59380406698052) (lf 3219847)) (node (lf 1368103) (lf 15906611405) (lf 139104127590605) (lf 1368103))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 1098999269653364884) (lf 8389615707)) (node (lf 12013707411) (lf 68723570810925) (lf 53332690001999) (lf 3309863)) (node (lf 6241624091) (lf 127007083520135) (lf 60480052543558) (lf 117659019165736)) (node (lf 127005875298439) (lf 16040730831) (lf 132507192058031) (lf 127005875298439))) (node (node (lf 11208351879) (lf 3691405331) (lf 999917328870719638) (lf 141304224653533)) (node (lf 12147925125) (lf 4228243487) (lf 122610245099679) (lf 3227973)) (node (lf 8191210140627843104918) (lf 43985364631560) (lf 128108608659625) (lf 1835104)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 141303419314385) (lf 8560081976655523119240))) (node (node (lf 9731907717) (lf 1499191) (lf 14967070875) (lf 7382745150)) (node (lf 14429642899) (lf 11953868503918762827780) (lf 141302345490593) (lf 3162467)) (node (lf 55528894308389) (lf 1794255) (lf 62129722662989) (lf 125359358771296)) (node (lf 3984766962290204639244) (lf 132505178579145) (lf 2007251) (lf 3984766962290204639244)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 14698602707) (lf 16443547829)) (node (lf 2951695233922430500872) (lf 8254873627) (lf 8389369933) (lf 3227927)) (node (lf 87970997764232) (lf 47833655336967) (lf 130307766132933) (lf 136349106503696)) (node (lf 30239321546759) (lf 1695823) (lf 1135039063399170220) (lf 30239321546759))) (node (node (lf 7231862348606289805445) (lf 132503030849681) (lf 1761367) (lf 16980599003)) (node (lf 14161240211) (lf 139100906021045) (lf 6510338079) (lf 3244331)) (node (lf 6241624097) (lf 127008023044231) (lf 128108608413863) (lf 1474612)) (node (lf 1384489) (lf 13893165199) (lf 131957436039342) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 9076798001593970114710) (lf 9445872513900345131196)) (node (lf 954862087049461892) (lf 105015844192430) (lf 1008928926440472734) (lf 3227975)) (node (lf 1318945) (lf 114912455614601) (lf 136904835915977) (lf 2031736)) (node (lf 163831125229612) (lf 53331750363153) (lf 9445818464107209818288) (lf 163831125229612))) (node (node (lf 110512261111941) (lf 34088551858214) (lf 1810525) (lf 141303956250849)) (node (lf 12282159239) (lf 125907840344261) (lf 1153045214564941984) (lf 3342691)) (node (lf 55528894275589) (lf 6241787981) (lf 62129722466349) (lf 138553498501216)) (node (lf 12684992677) (lf 132506252353737) (lf 2023635) (lf 12684992677)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 51132995510293) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 123709890928845) (lf 3211553)) (node (lf 120407194820755) (lf 12027664488512367419398) (lf 8707908163813707907236) (lf 109961766567966)) (node (lf 56628540137479) (lf 6375989319) (lf 62129856897103) (lf 56628540137479))) (node (node (lf 4764803079) (lf 132503030800529) (lf 51682885648454) (lf 68726792364093)) (node (lf 5704425491) (lf 138551150149804) (lf 52232641437727) (lf 3178801)) (node (lf 1302559) (lf 1646665) (lf 9076870068535266394278) (lf 117659958689846)) (node (lf 26391030841380) (lf 8781650092566125265038) (lf 62129856716849) (lf 26391030841380))) (node (node (lf 40134925950981) (lf 33538661834789) (lf 6376087579) (lf 9445872510601273245884)) (node (lf 47832446984211) (lf 46734412161093) (lf 53332555735073) (lf 3195211)) (node (lf 10805829777) (lf 1044945627757707400) (lf 132506789388457) (lf 131954818023496)) (node (lf 12483674284) (lf 101553901350691461298487312) (lf 1007667) (lf 12483674284))) (node (node (lf 112161729912964) (lf 12282388647) (lf 68725718605909) (lf 3162371)) (node (lf 118209782145171) (lf 125907571875973) (lf 1859683) (lf 3342701)) (node (lf 125906229469349) (lf 5167947789) (lf 13429788193594314162220) (lf 131956831289446)) (node (lf 15906349229) (lf 8855446076609906966728) (lf 2056371) (lf 15906349229))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 6107603027) (lf 16980582645)) (node (lf 113810124972175) (lf 2039991) (lf 6510321749) (lf 3260675)) (node (lf 1237141) (lf 954875284611965060) (lf 59930162520133) (lf 3342703)) (node (lf 810742502202318980) (lf 14832738501) (lf 139104396091597) (lf 138555109113976))) (node (node (lf 13221568645) (lf 26941055115281) (lf 121510330671253) (lf 1153058410315284712)) (node (lf 3025491222364862709779) (lf 68723570860085) (lf 1135030266232520908) (lf 3326245)) (node (lf 2214813717) (lf 113812943986823) (lf 61029808365607) (lf 131951999451166)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 7449927727) (lf 127004935774343))) (node (node (lf 11208302727) (lf 3959857203) (lf 122609976631495) (lf 563017030879117372)) (node (lf 46732801122309) (lf 34638307647519) (lf 123710025162959) (lf 3277119)) (node (lf 122608365609119) (lf 43985364631620) (lf 132506789404901) (lf 1638472)) (node (lf 15637749927) (lf 53331750412305) (lf 141303419363565) (lf 15637749927))) (node (node (lf 11342520455) (lf 32988905898004) (lf 14832853147) (lf 8188182622)) (node (lf 10256632915856606773254) (lf 55530236715013) (lf 53332622835744) (lf 3178833)) (node (lf 29140078370853) (lf 181425459019852) (lf 9150666052578913616040) (lf 126458199326806)) (node (lf 4094009381) (lf 123709085573265) (lf 2023669) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 14430150867) (lf 16980549845)) (node (lf 113811198828687) (lf 136351657132200) (lf 68725718556749) (lf 3178761)) (node (lf 1319061) (lf 47834058006599) (lf 59380406698020) (lf 86871082516496)) (node (lf 30239724216359) (lf 14832738445) (lf 139104127590573) (lf 30239724216359))) (node (node (lf 11074183301) (lf 11216124826914795126800) (lf 1098995421161226388) (lf 8389615675)) (node (lf 10403111059) (lf 8389107765) (lf 6510338135) (lf 3326247)) (node (lf 4093911061) (lf 127008023109831) (lf 60480052543526) (lf 123156577386536)) (node (lf 819750800968704134) (lf 14027448463) (lf 132507191861423) (lf 819750800968704134))) (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 1108007568553951382) (lf 141304224522429)) (node (lf 14295408773) (lf 11732412989545260630046) (lf 122609976598687) (lf 3293509)) (node (lf 8191210140627843104910) (lf 43985364615176) (lf 136905372803303) (lf 1867876)) (node (lf 385069) (lf 53331750395921) (lf 9445818464107210014928) (lf 385069))) (node (node (lf 110510650499205) (lf 34638307680295) (lf 14698569883) (lf 141304224751857)) (node (lf 10671546503) (lf 11953940561512800755716) (lf 141302345474257) (lf 3195235)) (node (lf 55528088969221) (lf 14631420108) (lf 62129722662957) (lf 126458870415456)) (node (lf 11879686309) (lf 132506252353741) (lf 2007219) (lf 11879686309)))) (node (node (node (lf 4630618117) (lf 16040452263) (lf 14430134419) (lf 16443416757)) (node (lf 2951695242168969052172) (lf 4501284810151336230938) (lf 123709890978005) (lf 3277079)) (node (lf 3959676955) (lf 56629748359175) (lf 130307497435301) (lf 138548129792016)) (node (lf 56628540153895) (lf 5436465223) (lf 1135037413527748780) (lf 56628540153895))) (node (node (lf 1105927) (lf 97318390276241) (lf 52232641470487) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 6376087639) (lf 3260715)) (node (lf 6241624085) (lf 963883583378350214) (lf 127008828350631) (lf 123157382692916)) (node (lf 26940786663461) (lf 16040845519) (lf 131407076245678) (lf 26940786663461))) (node (node (lf 1122313) (lf 12282388627) (lf 1794139) (lf 9445872513900345000124)) (node (lf 1237015) (lf 105015844192414) (lf 1004422578034032798) (lf 3293511)) (node (lf 6509830175) (lf 1044949476249747652) (lf 128108608430249) (lf 2064508)) (node (lf 1433773) (lf 62127843385361) (lf 9445818464106941382832) (lf 1433773))) (node (node (lf 11342585993) (lf 34088551858198) (lf 53332555817045) (lf 141304157634800)) (node (lf 14429642887) (lf 112713432342661) (lf 9445746397716005126304) (lf 3178861)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 68726792429645) (lf 126459138850916)) (node (lf 11611185293) (lf 123709085524113) (lf 2023603) (lf 11611185293)))) (node (node (node (lf 2508919334607006007301) (lf 8781505959783715618958) (lf 50583239802948) (lf 16577781943)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 139103322218709) (lf 3178789)) (node (lf 120409073901723) (lf 12027736546106405347334) (lf 9003056068993060733092) (lf 116558836432926)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 62129856897071) (lf 10846928735012546469894))) (node (node (lf 2617434119) (lf 797232803100295312) (lf 51682885648406) (lf 68727664902236)) (node (lf 46732801122323) (lf 1564735) (lf 6376054815) (lf 3326259)) (node (lf 34636831121435) (lf 44535120453701) (lf 8781695141208057757862) (lf 125356540198966)) (node (lf 22542538801160) (lf 1712209) (lf 62129789829200) (lf 22542538801160))) (node (node (lf 40134926016521) (lf 33538661720085) (lf 8255135771) (lf 8255299679)) (node (lf 30238650327047) (lf 55530505183301) (lf 53332622934096) (lf 3244363)) (node (lf 15100813471) (lf 1044949476249747592) (lf 136904835899593) (lf 138551887888456)) (node (lf 1417261) (lf 123709085573321) (lf 811091) (lf 1417261))) (node (node (lf 9961593105864873598982) (lf 12819292327) (lf 6241869909) (lf 3187075)) (node (lf 118208171532423) (lf 125908377247941) (lf 6913040483) (lf 3211631)) (node (lf 125905424130181) (lf 7315628109) (lf 13429788191944442740780) (lf 136354877866086)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 1859795) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f23c4c3130879 0x19aa3c5c319095a 0x1e3e165878d8c56 0x107a3c8c405087d) (w 0x144a3c9c63f0bb6 0x19aa3cac56b05c6 0x1cc00647978bb6 0x17a432c479980d2)) (q (w 0x178413c46598cba 0xc4c221465d8a62 0x1e7625a878e8f37 0x147628e85eb0a45) (w 0x754164818f04e9 0x1a1434f86b502ee 0x1433e86830cfe 0x17dc300853c8a47))) (q (q (w 0x160401883088f3f 0x18d43298429085a 0x4823d0c4110c1e 0x177413b47a38156) (w 0x10fa3d3c66b0f4b 0x17b421547a98bc6 0x17ec216442b8866 0x9da219c60f0ca6)) (q (w 0x1eb607187ab848a 0x190a3d7c4050841 0x3bc00647b18c56 0x17d422947b381d6) (w 0x131c191844d889a 0x1ed617d842e88a7 0xa3439540d381a6 0x1d323dcc7550f6f)))) (q (q (q (w 0x1ef63ab87bb8ce2 0x1caa3dfc5f10ca5 0x13fc29647c18512 0x1f16068842c8f87) (w 0x189a3e3c70d0db9 0x182c31347c98c0e 0x1f362ef85108f97 0x1cac3a385610e9d)) (q (w 0x1f462b085188f9f 0x1cac3e9c2850e71 0x1f5e19485408fab 0x46e22f82950235) (w 0x199a14ac32908a1 0x44132445f8c56 0x1f6e264844e8fb3 0x10f43eec5db0ccd))) (q (q (w 0x1f8617984288fbf 0x1f123f1c62b0cd1 0xcac22647c58c2e 0x1f9e12282648fcb) (w 0x13ea3f4c2f30855 0x160432c47eb87ea 0x1f063e087348fdb 0xd9c35c86eb0dc5)) (q (w 0xe943ef47ef83aa 0xcac00643a18742 0x75434686ba874b 0x1f7e3cb84228d77) (w 0x10b23f8c5ed08a1 0x178428847f3881e 0x1fde186843c8feb 0x19b234ac7090d29))))) (q (q (q (q (w 0xe041af47f98b36 0x1a3434c47fb86ba 0x1ff62c386588d33 0x19623ffc59b0b7d) (w 0x130c3f248018ad2 0x2016264844c9007 0x19aa403c6310cd5 0x18d423948098bba)) (q (w 0x203625084f09017 0x752407c5e30845 0xe1c1b746b98d72 0x194a409c4631023) (w 0x166433648158bde 0x20663cb843e902f 0x206e07b80ed0019 0x10aa40ec24504c5))) (q (q (w 0x1e6417983610706 0x207e208841306de 0x126c2cb85d30cf1 0xbcc17c835106de) (w 0x207e40f842f085a 0x33c410c0cb0019 0x45240fc81f1047 0x18ac320482580f2)) (q (w 0x10bc409842c904f 0x103c22788139046 0x96432586049053 0x20a408380ed085a) (w 0x5b4130464b881e 0xec423684d09057 0x207a236c1510292 0x14e429a8053064a)))) (q (q (q (w 0x20b617c851e903f 0x98a417c4af0879 0x1f1c37f48318bc6 0xd1a3e3c5a906ce) (w 0x1c24341483385b6 0x20de00286b5106b 0x146428f81f90b29 0xad415b81dc9073)) (q (w 0x1441a86de9077 0xc1441c483586ce 0x20fe1228260907b 0x1f2420c7090dbd) (w 0x121c274484382f6 0x211e2c68518908b 0x9d2424c58d0a35 0x91413a484b8bc2))) (q (q (w 0x213e0b68510909b 0x5440a5829d05a9 0x1a2e346868a85ab 0x1a3620f85df0a19) (w 0xd82428c2550c09 0x18a4335485380de 0x11be237860490ab 0x1e5242bc4050879)) (q (w 0x18ac31f479582da 0x216e31a860490b3 0x121c42ec0c50841 0x218630c862690bf) (w 0x1d1a431c16d0a25 0x6ba432c74f05c6 0x139a0e2c20f038a 0xb8c20f486787b2)))))) (q (q (q (q (q (w 0x1a14341800490d3 0x1a1615786428d07 0x1082435c6090a31 0x165a436c2650bc6) (w 0x165e2e885d7070a 0x1c82437c2e30695 0x9ea390c4af096a 0xcc0c3487181ae)) (q (w 0x21d61bd863e90e7 0xd3243bc0b90849 0x20dc0ea487987a6 0x1ad635a81d4906f) (w 0xd9a43dc5d90a19 0xb8c1a346df8dbe 0x1f7e25487de90fb 0x21f2059c0b304b1))) (q (q (w 0x163c28d487d87a6 0x220624384e290ff 0x19f633f867d0009 0x108233fc4870f5d) (w 0x10144174883890e 0x221e06b8442910b 0x222605c84750859 0x222e22085e304f1)) (q (w 0x113a446c3050a3d 0x224606b888f8952 0x98c449c5dd0c85 0x225e2578442912b) (w 0x134244cc3050855 0x191244dc3b108d6 0xa2c39a46458c56 0x19fe062867e913b)))) (q (q (q (w 0x1d4a44fc06d0135 0x146243ec74710fa 0x1634424887390e6 0x61c183851e9143) (w 0x18d430282590012 0xdba451c8a106de 0x228e45088a3082a 0x192c451887d0e9d)) (q (w 0x6bc12d81d703b6 0x189c337830d00a6 0x189c3258749051a 0xa3402981af03b6) (w 0x14d430c832f04b6 0x192e143889d0a6e 0x175a43ec077013d 0x38c38d48a38cde))) (q (q (w 0x1f244bc15d112e 0x229604f809d00da 0xea41b4830d112e 0x8ac0e04897876a) (w 0x1d4c44b871100be 0x6343a587470e72 0x6bc10781d7066e 0x83c4518053036a)) (q (w 0xcdc1d481b5035e 0x19fc3a4489780a6 0x225c3dc467f8e96 0xa1c29c85350c46) (w 0x207c33f464b8c96 0xa340e281af03ae 0x186432583290c4e 0x227426c853500a6))))) (q (q (q (q (w 0x2d4302464b850e 0x192c3ab40b5824a 0x192c30387568c97 0x19fe06282628c97) (w 0x55c271481f855e 0x192c2428684912f 0x2d2342c64b0c56 0x11c423740b58c72)) (q (w 0x54c05980b5816a 0x1c6c0ed82150426 0x96c029828d035e 0x11be414874882a7) (w 0x134423488130e91 0xec426c805308de 0x18e614681ae88df 0x1864143846f02a5))) (q (q (w 0x192c312863b0a6e 0x103c22741538d0a 0x53c12c80b488df 0x854109871b01d6) (w 0xa3408481af03b6 0x186412d863b050e 0x1894325853700a6 0x76c0d740b582a6)) (q (w 0x3ac3028259051a 0x134426a846901e2 0x14c22483b11136 0x14dc30c8153016a) (w 0x2d6312825b09b2 0x2d4325879d0e71 0x15cc1568640816b 0x2d614380b4829f)))) (q (q (q (w 0x10f20a9c2150125 0x2d444e42138bb6 0x96611e887c816b 0xaee15d81d90579) (w 0x20ba15ec0530c71 0x1f2c3a444498bbe 0x1d1c3ca875289ab 0xca43dc87350e9e)) (q (w 0x18242cb88850e96 0xc3431186270516 0x75c10784d50c76 0x14e405a8287057a) (w 0x2d632586190a6a 0x10aa15ec4c909e5 0xea427944d585b6 0x14de207842e8a6b))) (q (q (w 0x14e615784930c85 0x9942cbc5e10a1d 0x31424987ae8c4b 0x11042ef852c8c73) (w 0x1a1624984208c97 0x199a409c085013d 0x4643f748298b36 0x140c2a0487d822e)) (q (w 0x112a442c6190a92 0x130c225489b898e 0x105c22848a3882a 0x18fa453c62101fa) (w 0x108a454c50d0bb2 0xecc2da48ab90ca 0x16942d387ee915b 0x22c624987b0915f))))))) (q (q (q (q (q (q (w 0x14f2459c5df0a61 0x65c29948b58a06 0x1e3a45cc59b116f 0x166c29648bb897e) (w 0x22fe2cd85c0917b 0x13ea460c5d90a59 0x231625088c387d6 0x13e2463c3e509f1)) (q (w 0x131c27c48c98992 0x15ac32048cb87ca 0x233e067842c919b 0x17c468c3d7069d) (w 0x2356459844091a7 0x144246bc2db06b1 0x160432a48d985b6 0x2376189844091b7))) (q (q (w 0x10ba46fc0490a81 0x15142b248e181a2 0x239616d834e91c7 0x239e30b840f11c1) (w 0xd3a345c68b0009 0x13fc29748e980be 0x23b6196835e91d7 0x1712477c1630e21)) (q (w 0x13fc29848f187ae 0x196a47ac31311e7 0xd7a47bc5690c52 0x10b247cc3f50aa2) (w 0x140c29d48fb893e 0x1c44115875291fb 0x23e619688f891ff 0xbbc1b388410d99)))) (q (q (q (w 0x24062fc85209083 0x12fc3c649038ca6 0xac0fb8188920b 0x54e0268152920f) (w 0x2122059c29f0165 0x184c416429f8c1a 0x2126306887e905b 0x238243fc6131119)) (q (w 0x1834481488d8c2e 0xe8625d83a091c3 0x1241ec6131079 0x1a0400246898d12) (w 0x1634380048d03 0x752343c6b103a9 0x1adc0ea46b18d66 0x93e35f824e83ab))) (q (q (w 0xd9a359c6db06cd 0x1b841b346b78dba 0x1b6e37183668d7f 0x14021b3c6e506cd) (w 0x1bd428046dd8de2 0x1b8e37785008dc3 0x1402372c6f30a01 0x1c2c34345018dda)) (q (w 0x1ace38586b28d0f 0x1a82280c70b0a01 0x1c3434046a18e1a 0x1ac638686b08d03) (w 0x1b8a35bc70d0d6d 0x1c2435146e38e1a 0x1aae38486aa8d47 0x1b52366c7090d99))))) (q (q (q (q (w 0x1c2436e46d58e12 0x1638180048dbb 0x1afa0eac70303a9 0x1bac36746bf8e06) (w 0x1b5e37586d68d9f 0x1b6a344c6eb0d11 0x1b2435346db8dd6 0x1abe36486ae8d4f)) (q (w 0x1e82127c6c9049d 0x5b431246c986d6 0x5b43fa82608c4b 0x1bb603488f88dd7) (w 0x104c377c2fb0019 0x183c24f842d0856 0x92412388368de3 0x1bce133826302d6))) (q (q (w 0xfd42ad82f906c1 0xfd417e83608deb 0x165c13047038ab6 0x164c0fe86568b2f) (w 0x10ac1c485fb03fb 0x127c219860f085a 0x1c2e16587ac8e13 0x1a0a386c0c50845)) (q (w 0x10fc221840d062a 0x7f60fe86528f43 0x323d6c3e509e1 0x10c2481c7c50826) (w 0x1774415490985b6 0x1664334490b919a 0x17e43148545121b 0x10242038834921f)))) (q (q (q (w 0x166c0cb852e9223 0x16d42a2491389fe 0x245e2558806922b 0x24661e283cd06cd) (w 0x19b248dc5fb08a1 0x65c475491d8b7a 0x1b6c37d857e923f 0x248e12682769243)) (q (w 0x138a23bc477083d 0x178c13b49258956 0x24a628385e4924f 0x272495c6370cad) (w 0x11ec492492d810e 0x1f248cc919124b 0x12a4335492f8716 0x24ce0cb85309263))) (q (q (w 0x12d4336493589fe 0xc9c1ac49378596 0x24ee25187e09273 0x199a45ec4ff1179) (w 0x9d247bc5bf11ee 0x65413c493d8bba 0xb16162866a927f 0x14323f2c0ff0fc9)) (q (w 0x92c2f249418ad6 0x2516267844c9287 0xaa44a3c62f0c85 0x34e30b80d29293) (w 0x19a24a5c56b10b1 0x19b24a6c205040e 0x15f24a7c205040e 0x1bea4a8c6b30dee)))))) (q (q (q (q (q (w 0x16a433349538db6 0x1af634386bc92ab 0x1acc373422f845e 0x1b9e16182748d67) (w 0x255e30e83290895 0x1b42373c24b0dcd 0x256600d82ed0d16 0x9ea4adc3d50e8d)) (q (w 0x22a24aec2050406 0x14c2454c57706e6 0x13fc287495f8082 0xe741d1852c92c3) (w 0x257e01f895e92c7 0x14324b2c37305d9 0x20ec135496789fe 0xf0436f49698c22))) (q (q (w 0xde41bf851292d7 0x9ac2fe865692db 0x25c6319866a92df 0x25ba4b9c37f0a19) (w 0xca429d496f8c22 0x25de1cd866692eb 0x17924bcc4b309ce 0x21ec320497b8a12)) (q (w 0x25f600c81be90f7 0xa524bfc4b509c5 0xafc3354981881e 0x261608082809307) (w 0x144a4c3c4a90899 0xddc346498982ca 0xc344c3498b86e6 0x1c042d4498d81ae)))) (q (q (q (w 0x263e11d85d48e03 0x263a4c8c6330cd1 0x63414049938b32 0xddc3c9499581ae) (w 0x1bec2bd499786e6 0x1c1c2d449998db6 0xcac08184509337 0x18dc32d499d8c42)) (q (w 0x268627f8510933f 0x107a4d1c1e50a1d 0x166433349a58806 0x26a6194835e934f) (w 0x26ae1f083ed06dd 0x19524d6c36d094d 0x204421749af8c6e 0x12ac36d4811885a))) (q (q (w 0x12ac36f49b18966 0x101c23b49b38966 0x26d60b4851088ef 0x26de26684cf06dd) (w 0x13a21fec3a907f9 0xc3422a43cf879e 0xc8c1b749b981ae 0x26f617b83609377)) (q (w 0x6ba4dfc3290899 0x27062a0853b042e 0x270e1af802706ad 0x6f21abc30b06ad) (w 0x1141ac49c5832e 0x21c6438844c938f 0x143c47581b70b81 0xcac081844c836f))))) (q (q (q (q (w 0x272e20b800c9393 0x273611a80850139 0x9aa4e7c0810131 0x109c13549d184a6) (w 0x13fc2cd81b693a7 0x27561d685b4836f 0x275e16f85770a19 0x139a4ecc3890611)) (q (w 0x10c18e496392c6 0x276e0cd8274863b 0x14b24eec19d04f1 0x258c4efc39b072e) (w 0x2786186834692c7 0x8604f80210139 0x39a4f1c2f90311 0x24a073c0050d2e))) (q (q (w 0x5360a6814b0432 0x86616b81db05b1 0x7cc014838f00f9 0x170203ec09b013e) (w 0x19cc32942d78ad6 0xe3e24f842a85b3 0xce24f2c5810ca5 0x3cc3ed49e78092)) (q (w 0x237e02388de8fb7 0x113a4f4c5830a39 0xabc3d849eb81f2 0xf4c27349ed891a) (w 0x27c6034800c93df 0x27ce22783b10671 0x278a4fac0e30f21 0x1b2c17749e385f6)))) (q (q (q (w 0x24c0a846cb8cfa 0x22ce45987888127 0x16162c281810a35 0x2d629d80b50a79) (w 0x21aa4fbc5030a35 0x11424fcc5490a06 0x278c21549fb881e 0x152428180b493c7)) (q (w 0x168433349fd8c32 0xe861d083a693ff 0x25021d3c5a1061e 0x103c214494189fe) (w 0x280e17185109403 0x1962502c2f90851 0x40c4fd4a07893e 0x282617184248207))) (q (q (w 0x116e22c845b0841 0xce2505c60b119d 0x9142f24a0d8a06 0x28460af84f4941f) (w 0x14d2509c3250a75 0x15c1a54535898e 0x285e1d78150942b 0x18742284a1989f2)) (q (w 0x28760fc81869437 0x10ba14ac61d0529 0x270c1ab4a1f85f2 0x2886157826286af) (w 0x1142511c60f11f5 0x113a512c44f0762 0x5744124a278c36 0x28a62aa8860904b)))))))) (q (q (q (q (q (q (q (w 0x10ba515c60711f5 0x20a2516c42d070e 0x153c3134a2f8c56 0x15244304a318c32) (w 0x28ce24e842a90c3 0x28d62258051089d 0x28d2198c3310899 0x189a51bc61b081e)) (q (w 0x146a51cc61b0cea 0x14543134a3b8b02 0x28f6219838f0bea 0x28fe2c085870611) (w 0x24ea50fc613143d 0x2906207893b8c1e 0x2792521c32d06b9 0x17ec32b49e58c1a))) (q (q (w 0x17c42fd8a34948b 0x292626487e4948f 0x1e3a525c2451441 0xbd41ac4a4d8952) (w 0x166c3f14a4f87d6 0x294e17c842a94a3 0x105c05b4a5581a2 0x295e07680c904a6)) (q (w 0x200e229880306dd 0xcc24d7c581135d 0x2966263833181ee 0x200a381c0730e05) (w 0x1a407b832b149e 0x296e05c8114949f 0x147a52ec413143d 0x130c4054a5f8a06)))) (q (q (q (w 0x236e30688da9017 0xe1421485fb0ca5 0xd62530c60f0702 0x91440f4a6380e6) (w 0x135e0af84d6903f 0xa5229cc62b0a71 0x16bc2e84a65882e 0x21c03e88248b5f)) (q (w 0x1a41d583588ba3 0x452533c0f7089a 0xce42254a6980d2 0x29b606887f294d7) (w 0x113a537c2bf0501 0x17fc28c4a71882a 0x147c50e851894e7 0xd8250ec5ed0bfe))) (q (q (w 0x32c52e4a7587ea 0x29de33987ec94bb 0x134a53cc6210501 0x1ec1b04a7b88c6) (w 0x127c307842894fb 0x2a061b584d294ff 0x61a541c62108dd 0x1bc1ac4a8583ee)) (q (w 0x2a1e3d4827880df 0x113422783351395 0x11641b349cb8c3a 0x18744c04a8986fe) (w 0x214630f88509303 0x2a2e16182c90fdd 0x2a3605f80c70d15 0x202e24c84151015))))) (q (q (q (q (w 0xdba092c29d0249 0x9da14ec3df07d6 0x4940a543df8f52 0x92400e80e6951f) (w 0x10741318267048a 0x2a4e07c844c9523 0x5da3f0c49d0fc1 0x1a2435180e5127e)) (q (w 0x192254ac6b90d6a 0x1926156826103d2 0x39413c80430881 0x2a661cb831e952f) (w 0x22d246cc8d90861 0x15a428748b58352 0x2a760b1809e9537 0x29b23eec7dd087d))) (q (q (w 0x196a54fc611093e 0x140c4ba4aa18546 0x2a8e1bd834692eb 0x19ea552c47509bd) (w 0xecc19b4aa78c46 0x200615188009553 0x137a555c0c504c9 0x2e426a4aad895e)) (q (w 0x2abe03d811489ab 0x183c24f8a4511f5 0xeae1d584fa91f7 0x25e41cb85db105d) (w 0x22d630f88b492f3 0x2992522c4850c85 0xcc1834a6581da 0x58c1fd84f89563)))) (q (q (q (w 0x2ace2078a2287f7 0x289a3f9c60b0fe5 0x185c5364a27881e 0x2d630c80b494db) (w 0x2982502c6131409 0x18344d74a618706 0x40e3108102935f 0x243a364c49b0d91)) (q (w 0xda44d6490f8be2 0xe9e25d83a6935b 0x14fe29f85f30a85 0x22a22a1c3751315) (w 0x123c4cb48a986ea 0xe9e1e183a69317 0x213a4cbc16d0fcd 0x257c41b484f89fe))) (q (q (w 0x98410282910146 0x213413c81bd04ca 0x98255ac197048a 0x91455a81bd03c6) (w 0x6fc12287d9032e 0x1f660b684ff032e 0x99255ac6e10bc9 0x11d42104ab782ea)) (q (w 0x2aee0cb82789573 0x9d2558c3871561 0x14ba55ec2910526 0x81c102884b9096) (w 0x2b06189852c957f 0x100c4844ac389fe 0x1962562c43d068e 0x352563c589056e)))))) (q (q (q (q (q (w 0x1432564c00b000e 0x2b2e2ef82df0ada 0x2b3606e824d04f1 0x2b3e2478875083d) (w 0x2062568c1e102f1 0x2b4e07184bf0596 0x2b560ab81590e1d 0x144428681e90af9)) (q (w 0xeac27a4ad78bbe 0x2b662ed89fe8757 0x16fc2e181e51241 0x9d401f80e895b7) (w 0x1242264add84ee 0x3ec4e54adf808a 0x1fba570c0090992 0x1444287837b0ade))) (q (q (w 0x187419488a295c7 0x1be17d806e9147 0x2b9631884b70ccd 0xc7a573c7a50cd1) (w 0x2ae42794ae98db2 0x12dc25d87ee9573 0xfc41f3836e95d7 0x7f42c7865287e3)) (q (w 0x139c1ba84e295db 0x186c33787c895df 0x2bc606b843e8f93 0x2bce34486ad0341) (w 0x10fa4bac54b12e9 0x16041844af581c2 0x7e40f785d295ef 0x1a3e33e868e95f3)))) (q (q (q (w 0x2bee0bb86890d49 0x67e35a86ab033d 0x170a57ec4bb0cd9 0x17842974aff87a6) (w 0x3f42274b0184f2 0x992581c4170c42 0x17f440a4b0582da 0x3dc56f8114902b)) (q (w 0x2a0e07c8a82960f 0x2c264e583390899 0x984131801915f5 0x199c1cc85be95f7) (w 0x97c2894b0b8b42 0x10f2586c2e30846 0xae2587c4bb061e 0x9820edc1d703b6))) (q (q (w 0x81c2d44b1182e6 0xe341c284f29627 0x2c5e16e8834962b 0x2c6617d80cf0855) (w 0xc7a525c0b91495 0x9d258dc6df0daa 0x65c13a45278a4e 0x166c57f4b1d848a)) (q (w 0x3740728834963f 0x2c8e0ac84e89643 0x702592c5730fdd 0xc3429f4b27832e) (w 0x2ba63458ae89653 0x221e140830d110d 0x146a595c61f0a8a 0x10342f2487390e6))))) (q (q (q (q (w 0x2cbe06e843e965b 0x2cc6028804f05a9 0x2cce01880ab0019 0x1a0c23f84910dbd) (w 0x2cde4048274966b 0x233a59cc40f14fd 0x2cee24f860f081e 0x2cf60f381eb0a1d)) (q (w 0x213a535ca3514d5 0xc4c4594b3f85c6 0x18634780609167 0x1a3e18d80e511a9) (w 0x296a46ac6a30d69 0x10143c8842101ae 0x2d062548b3694b7 0x279e22889e70229))) (q (q (w 0x2582383c6bb0e0d 0x5941334b4382da 0x2d1e157890a968b 0x2ab25a4c3131179) (w 0x15b43f74b4b87a6 0x13c19c4b4d8ade 0x2d461718422969f 0x199a5a9c24704c1)) (q (w 0x10f25aac4b30b4a 0x2d5e189840b096e 0xf725acc6870ded 0xbac28843dd8d66) (w 0xc6c47946b382de 0x16842e14b5b8332 0x2d7e1fb84f296bb 0x1a0a5b0c2090381)))) (q (q (q (w 0x2d9635a8b63832a 0x2d9e31684590c7d 0x2da631782a70c81 0x1fba5b5c5a30d69) (w 0x7942df4b6d83c6 0x120c2744b6f8b86 0x2dce33d865496e3 0x15c431f83750b7d)) (q (w 0xe641ce834696eb 0x2de62028ace96ef 0x2dee13381670de5 0x20a45bec5d90a5d) (w 0x24642734b7f8b36 0x2e060cb88b29233 0xf3a5c1c1311039 0x39434143cf8912))) (q (q (w 0x6760ce868e970b 0x2e1e104820d0a5d 0x2e2656e80050d2d 0x1f325c5c3d309bd) (w 0x13c0a547cd85c6 0x2e3e306851a971b 0x7025c8c0c70d05 0x2e4e18f803d0086)) (q (w 0x107a5cac0e50d15 0x117a4b9c2e912e6 0x12ec21e8b97873e 0x2e5e1ce8b969733) (w 0x20d25cdc2e9083d 0x68a5cec197159a 0x2e7e0df81c30406 0x21625d0c043037d))))))) (q (q (q (q (q (q (w 0x18a43334ba38a16 0x73c0d14ba58cb6 0x2e7c56881790382 0x1a2435486a502f3) (w 0xb7457441a38d02 0x7025d4c367174f 0x1b2a5d5c1bf15a2 0x1fba5d6c0150682)) (q (w 0xd9a5d7c45f073e 0x12dc25d862b16f2 0x23de1cf88f69763 0x117c3c6820d175d) (w 0x2ece23e82ad175f 0x274648389d10019 0x3745dac2830e71 0x5a44d181bc976f))) (q (q (w 0x18cc13982c90d72 0x2ed43338afd0bb2 0x1a243458367073e 0x101421e8041176e) (w 0x19cc3f549a385d6 0x1e441bc89a29773 0x108c210847f0e6a 0x92c35c4bbb880a)) (q (w 0x17940b485a7177b 0x247e27f8961123e 0x1abc34580dd02f1 0x1b2a5dfc3670d4e) (w 0x11fc5df4bb7976e 0x2edc18783410626 0x1e4402083790e6a 0x14fa5dbc405087a)))) (q (q (q (w 0x65c3a8854b102e 0x1d1c141873904e6 0x10f418687350e9e 0x6fc40bc18d080a) (w 0x2edc1728015003a 0xc3c41a4bb78f22 0x2edc2114bbf85ca 0x2ede5dd84050842)) (q (w 0x15fe114857f0b7d 0x2eee18c81930fdd 0x19644b785691311 0x2cd60618b3492df) (w 0x1d4c59a839711ed 0x11d405c896f0ce6 0x1045db80a3083a 0x1d343c88405087a))) (q (q (w 0x26d435a48f78c22 0x2bf433382c30bb2 0x2cd41008683073e 0x107447b883b0186) (w 0x10f40208bb70146 0xd3a47bc791080a 0x70c40b8273123a 0x10740088019037e)) (q (w 0x15fc2e1491d8f22 0x2cd437e8397073e 0x28c48e868b0922 0x1e44202843d0082) (w 0x1d1c1878b348aff 0x23dc2bf87531772 0x2edc05184750c76 0x1e44202843d0082))))) (q (q (q (q (w 0x1d344fa871b02be 0x1bf6008897c8aff 0x1ce42bf84930ead 0x640e1457f8506) (w 0x58c38748f78022 0x96c2bf470f82be 0x2ee441288fe8aff 0x1d340af850510ca)) (q (w 0x25f602b8a5a923b 0xb742f28631177d 0x65c40b82710dc2 0x35c48e8ad1037e) (w 0x1a24352868b083e 0x1e44202843d0082 0x27d438d815f12fa 0x268c17748178e9a))) (q (q (w 0x28c34586d1177e 0x1042bf841f0036 0x2edc3c88405087a 0xd8c5d3491d84b6) (w 0x2c9c1398807123a 0x57c4be88170382 0x2ed44fa874d0e36 0x107c00d843d0082)) (q (w 0x2e43c880a30afe 0xd8e202825b176e 0x2ba41b38631123d 0x6fc43482e90a16) (w 0x1a94345841f1756 0x201c5d4450b8d12 0xe542858273032e 0x128424c897d06de)))) (q (q (q (w 0x1d3438d836302be 0x28c3458bb513ea 0x1042bf841f0036 0x2edc3c88405087a) (w 0x83435a436384b6 0x117c3c689490562 0x1a0c1b187571162 0x28c2bf841f0036)) (q (w 0x10f4020825b176e 0x1ad21b1c791080a 0x9cc40342238446 0xb8c16e8bab177e) (w 0x10f402086890d4a 0x1cd2285c791080a 0x78c133436386c6 0x18cc162457f82ce))) (q (q (w 0x15fc4a786b4858b 0xe7c31883668aff 0x2eb240bc66d0cd6 0x99c0e185e1167a) (w 0xb3435a816704ca 0x15fe162857f102e 0x15fa458c1e50385 0x1a0c210842306f2)) (q (w 0x101421e80410d16 0x10f402080e70f22 0x10622bfc791080a 0x18dc1508851023e) (w 0x9fc13e81a903ba 0xcfc2df85990a8a 0x152c2b4858f0e8e 0x187c281851f0a42)))))) (q (q (q (q (q (w 0x47e30682db061a 0xc642cd8ae51081 0x47c3a8427d8626 0x1d3c53b875304fa) (w 0xa8c21a87390e36 0x994131816502da 0x15fc050824901b6 0x11d43c8843d0836)) (q (w 0x1014210842306f2 0x2efc16188068143 0x5b40b386cb0a46 0x10412280dd0fce) (w 0x108c1bc8791087a 0x1d3208fc4050842 0x2e7a050c11f0142 0x1ad43a986ab1052))) (q (q (w 0xa8c0f1820314ee 0x1d343a785dd048e 0x99413381c3037e 0x5ac17580150fce) (w 0x108421184750142 0x1e44202843d0082 0x68a050c363018a 0x142a0d1c01b05c6)) (q (w 0x9f6202843d0682 0x189413381eb0af9 0x5ac08f427f82da 0x25c030411f8fce) (w 0xb0c4b840978386 0x9140b38522867f 0xa9c5d7441982da 0x924131875708fa)))) (q (q (q (w 0x10f40b581670afe 0x1014210842306f2 0x91c5d987568a17 0x10f4285826504ce) (w 0x1014210842306f2 0x1b7c23e84608a17 0x117c5678143073e 0x1a0c3ab862b0f1a)) (q (w 0x10406380bf01ce 0x1e44202843d0a16 0x15fe04080548a17 0xd8c28580c5023d) (w 0x55c07340a18142 0x10405188810186 0x47e3c88405087a 0x1b2c54c891307b5))) (q (q (w 0x56413e839706e6 0x1b64374841f09be 0x10434584871102 0x1e440518405087a) (w 0x1c14589427d823e 0x18cc35d86db0452 0x19b43358817073e 0x253c13981970906)) (q (w 0x23dc0df841f08ee 0x9f4008801b0032 0x10f43c88bb7023e 0x19aa08fc0a1080a) (w 0x47a13ec6330522 0x286050840510be 0x179208fc6db0dc9 0x89435a43638dca))))) (q (q (q (q (w 0x89c11143db8452 0x16042ad851c8447 0x80c03081be8907 0x142e34186b50446) (w 0x68a365c2a716a5 0x191a0d1c3130682 0x1f9a374c62f0552 0x4ea428c0c702d6)) (q (w 0x120c3a9491d82b6 0x25a43ab491f8e8e 0x2d14470494f8e6a 0x29dc33988e18546) (w 0x23843f649698b02 0xc545df48e18b02 0xf45d0497d85ba 0xfc01c81be9347))) (q (q (w 0x2e6a4d1c9a30882 0x1d3a4dac36712da 0x19cc3a649f591c2 0x1d5c3a989f514b7) (w 0x1084211847505b6 0x27d620284af018a 0x92413f86830df1 0x108c132896d05d6)) (q (w 0x26d237cc16d0842 0x1be454684b70976 0x10144fa816d1346 0xac54246f98142) (w 0x2a84131402b8a42 0x2b6c1df8ab892db 0xde425d84b70952 0x57c20284210846)))) (q (q (q (w 0x12fc38d84af0e9a 0x59c1558266936b 0x1b7412385e493eb 0x168c32f859b15d6) (w 0xde44fa86df136a 0x12ec20284210846 0x31437c80a1096e 0x26d6124868a8df3)) (q (w 0x189413282eb1512 0x2a160b684210846 0xe7425e80e70881 0x99454282eb0492) (w 0x3140b684050846 0x101437c816d1346 0x37405344bd8142 0x2144152812d0832))) (q (q (w 0x10841228263152e 0x2ad2053c7e7080a 0x9e413b81970cc6 0x12f406280a6825b) (w 0x12f648f874e814f 0xd2a053c639014d 0x5e231cc31500b6 0x5e622088dd0682)) (q (w 0xd8a1a0c4af0141 0x1a921b1c65f0b36 0xd345d582ef0d9e 0xe642208039007e) (w 0x1102177c001073a 0xc5402d8bab007e 0xbbc36d88410d4a 0x1ab40bc42ef8002))))))))) (q (q (q (q (q (q (q (q (w 0x11020bcc0a30d4a 0x6c20280e70346 0xb7417786db02f2 0x6c42084050036) (w 0x68e2fc851882f3 0x18e437cc0bd1669 0x21465da87349083 0x198c2f2491f814e)) (q (w 0x2a362a38518950b 0x2a14491c0dd1245 0x16043a94a85849a 0x2a8630886530e9e) (w 0x6fc18f82710881 0x1a2c00e82e5002a 0x10143728a850bca 0x540df4ab58976))) (q (q (w 0x2b3e566868b003a 0x2a865508a5b0ea5 0x78c113815b0271 0x7400a80170386) (w 0x18cc08d868b15d6 0x65c3728ab5150a 0x1b4c34d8acf031e 0x1adc35f83670d3a)) (q (w 0x12fc17784bb0db6 0x1084211845b06f2 0x25f45744017880a 0xf45d541398036) (w 0x110222dc195044f 0x1a040728195044e 0x163c0c342278d42 0x2ad616e831e8d7f)))) (q (q (q (w 0x8ba546c5031519 0x1a8c4ae822303c2 0x268c22d8b930496 0x1b4c09c897d152e) (w 0x2bf600d8405044e 0x1b9436b8ab50db5 0x101457e8003150a 0x2ad621d84bb096e)) (q (w 0x2e4c12586a307b5 0x2bf63698a9708b6 0x1014113813912fa 0x12ec25b80bd0036) (w 0x2cd209cc017156a 0x5c22080e50146 0x107c05084bb014e 0x250a4bec405123e))) (q (q (w 0x1b5c35c86e30c66 0xc7c4ae82290da6 0x2ba255ac00111ee 0x2ad655a822715fa) (w 0x16a42f2826f15cd 0x2a8437187050c52 0x6fc4ae86d30dae 0x4400c88f7063e)) (q (w 0x78435a426f8002 0x2e4c12586a312ba 0x1b4c54b89a308b6 0x2ad4137822715d2) (w 0x107c23a84bb1082 0x5c4be843b080a 0x2f405080a7123e 0x28448f80a7002e))))) (q (q (q (q (w 0xf6a0f0c0a70e6a 0x16fc2e283630496 0x6ec373822284df 0x2472030c68300c2) (w 0x46c285822303c6 0x2eac13885e50c66 0x1a6c3418ad100c2 0x78e33e869f000a)) (q (w 0x1ae404b812f03d9 0x9d40c781b900fe 0x1a242f286330cc6 0x6f40b284bc812f) (w 0x56a111c27103db 0x79c03f813b012a 0x70c0e08523031e 0x179404b86330236))) (q (q (w 0xdf413781e30446 0xd9c1b982dd06f6 0x1a0c345841d05b6 0x28c002869b0d12) (w 0x1a4434e86e10036 0x28c07282270d16 0x78400d81390882 0x247c25f8017080a)) (q (w 0x28425d84b7014e 0x18413781ec80ff 0xd9c1b982dd06f6 0xb6c25d84b7080a) (w 0x2eac3448683159e 0x2b34347867d0d3e 0x5c00d807f032e 0x18648f80a1014e)))) (q (q (q (w 0x1a3c03086f9083d 0x5c25d807f032e 0x247c05380a1080a 0x39a030c0a1095e) (w 0xe45d5407f8146 0x2b445c98441007e 0xc7c22040959346 0x46e3458bb0812f)) (q (w 0x1b7c34586dd1509 0x12dc25d82ef06ce 0x247c05080a7080a 0x21643ab41398036) (w 0x1074030813906f6 0x1be442080948273 0x1b7c35386d50186 0x107c22c80a706ce))) (q (q (w 0x107c24880a1080a 0x28425d84050272 0x4e63178942812b 0x12ec3158b7902f1) (w 0x124c20f84bf096e 0x4ee05380a1080a 0x2b3434786fd0235 0x254050813b032e)) (q (w 0x247a030c0610eae 0x28403084af002e 0x93c4944017814e 0x25243158bb110b2) (w 0x29c0508405083e 0x1863d780bd002e 0x18204ac5bd069d 0x12dc58d40618926)))))) (q (q (q (q (q (w 0x1ad40c781bc814f 0x15e409c811b8a16 0x46a09dc6830a0e 0xac4323411b8d06) (w 0x1ba4287811b0bb2 0x30c5d189a30276 0x1a14434841f017a 0x5c03084050926)) (q (w 0x3745ce809680c3 0xe7405340978006 0x3745668441032e 0x2baa053c4050006) (w 0x92c13d81690592 0x39454b81951346 0x12ec36f86830237 0xbac17480a7096e))) (q (q (w 0x101448f8869083e 0x1be2053c0170142 0x6540e0411b8236 0x1c44345822b00b2) (w 0x1b543a983f7012e 0x1b7c1b38bb91572 0xb8c174841d10ca 0x1414254840505d6)) (q (w 0x247c053845908ea 0x1843ab84bb002e 0x28425f871b02be 0x29a02cc3410e9a) (w 0x108c05084bb0236 0x5c48f840500b2 0x2a5a00bc0a70922 0x2a3c0a84059848a)))) (q (q (q (w 0x982030c0ef011a 0x153452f408d8bba 0x28629481a0812f 0x1102046c08d0c85) (w 0x772053c0e5062a 0x179208dc2330472 0xb440ee40a18142 0x22c02a413b85a6)) (q (w 0x7d432c415b834a 0x696316846082f3 0x6820f0c59f0b85 0x2b3449181a18412) (w 0x198c16480a083c7 0x1f02050c27704f2 0x441a541ed802e 0x2c5a111c2e50846))) (q (q (w 0x168c334422785ca 0x8e60f482608467 0x1702127c6730ead 0x31c41b426f8b46) (w 0x18340d14271817e 0x68e4f2855d0b02 0x2c42168c0170fa9 0x2a242f286e1161a)) (q (w 0x82433182c30d62 0x9e413b86a90d5e 0x101421d83130142 0xd1a177c4bb048a) (w 0x89c1b3834186ea 0x110411180dd0d16 0x101402c801705de 0x12ec25b81ed05a2))))) (q (q (q (q (w 0x1794294831e8447 0x9dc35686630dae 0x12ec21d80a104f2 0xde400e88348143) (w 0x374062842304ca 0x12ec11180a10882 0x1641228017096e 0x5e16881ed080a)) (q (w 0x1a0c35a82c9102d 0x9f400e81e70d16 0x10741bc8a9104ca 0x215c3c880dd0e1a) (w 0x101402c8245002e 0x217416881ed0e16 0x14f200bc1ed080a 0xbdc1ac4059915a))) (q (q (w 0x5ec42440a187d6 0x7b6249886882f7 0x2792111c377068d 0x166c46042d18ce6) (w 0xdd6186844485df 0xe1427d84d709e1 0x7f4329836906d6 0x10762b7851286fb)) (q (w 0x111633485990a79 0x14ba22cc94d04dd 0x2c9222dc59f0336 0x176457144bd8ae2) (w 0x141e0288b8c89af 0x27a105c20b0cd1 0x20e20e4c1cb0392 0xefc4f041cb860e)))) (q (q (q (w 0x160c17a851c8a17 0x14a623184a48a47 0x18be24c84a106dd 0xd741b083a90675) (w 0x198e2cc853e8c8f 0x1ee233ec3151069 0x2d642bd4685836a 0xb4e16982808d1f)) (q (w 0x1fba348c3ef09f5 0xc6441a469b82e6 0xc34331469d8636 0x8dc11881dc8cc7) (w 0x19ee2dc867a8463 0x1512351c8d502ed 0x54c14046a7866e 0x10660b584188d5b))) (q (q (w 0x1abe32c856910c5 0x16c41db83bb05a9 0x1b861ea88e88daf 0x2702371c2870e71) (w 0x200431246e99552 0x157c31346f984ce 0x1e462d5853e8e1b 0x2aaa3d7c1f5030d)) (q (w 0x135a41bc16d048a 0x19b433585a30b42 0x1afc28f44d7858a 0x147a35fc60d0a32) (w 0x28ea420c2fd030a 0x84445a48578c1a 0x21762658a188423 0x211a3c8c3250f21))))))) (q (q (q (q (q (q (w 0x8d4409484785ea 0x21cc0f7851a9027 0x198e0c68662916b 0x27da46ac19711e9) (w 0x106413048f58a8e 0x1fe020807e91ef 0xae248ec38503f9 0x247432942998532)) (q (w 0xb4e0d482d2923b 0x5e62c781791091 0x1702424c05b10f1 0x59c13048798ad2) (w 0x454017851e923f 0xb4a494c07305fa 0x87435342d38c3e 0x24ba045c08f0116))) (q (q (w 0x18744ba408f805a 0x148e2ad8522843b 0x2182353c5510f21 0x58c5af47918c12) (w 0x1c36304870c90c3 0x182420c6151081 0x85404540618016 0x24be0cd8abe8117)) (q (w 0x182001c00303c5 0x19c4514406186da 0xea429d41e38c0e 0xf2c02e88349287) (w 0x25761c386529293 0xd7c29f83af0b69 0xcb40d3805502b6 0xebe034835e82b7)))) (q (q (q (w 0x25261a389490695 0x25d619681ab1109 0x2c7245cc3131171 0x19bc518497d8596) (w 0x2cdc331866c93c3 0xc1a4fbc4af105e 0x21ca183c3510702 0x7d628188f503ea)) (q (w 0x166414082bf0cd9 0x35c2a0853f0c02 0x187c417843f061a 0x24ac0ee4a19895e) (w 0x195a495c6111076 0x1d72514c5f90bd6 0x5b437c4a3b80f6 0x297e2ee82328df3))) (q (q (w 0x7f2542c6710f95 0xbc4f14a898c6a 0x21ac35f81f90c9a 0x189e17c882d0c4e) (w 0x20b435f802f071d 0x1936281854b05f2 0x151c2c081f514ed 0x21fc017842a93c7)) (q (w 0x25e42734a91860a 0x2aa64d180e69543 0x2e7a555c2bf0465 0x21c0a84ab582d6) (w 0x152c4164ab98996 0x1e7c443482d8a06 0x199c15f85990a7e 0x12bc50c85db0f2e))))) (q (q (q (q (w 0xdec575479f8c3e 0x202411985110a1e 0x91c2ee85e104ba 0x118212ec26704ca) (w 0x144625b840b0c62 0x221e15282ab0d71 0x5d455b82e70fe9 0x102c56586de8feb)) (q (w 0x15fa50cc43f0f42 0x91c131457f80ca 0x198e33187dc957f 0x27da02cc0591109) (w 0x110a442c4af0f2e 0x27de07282790086 0x17c42fc86290889 0x2b2e1d68544888b))) (q (q (w 0x17f431489a71655 0x260e31489830bf2 0xdba2cbc16d0b2d 0xb7c33e49a785fe) (w 0x1c0233ec34f069a 0x110c3ee87a1073e 0x6a60d489828e03 0x1f7421f820d0f2d)) (q (w 0x1e4438447018e02 0x260e30389e10ce2 0x2b4624d84a306dd 0xc2401680270135) (w 0x12dc205843e95cf 0x1c0403f843c95fb 0x2daa03fc4b70816 0xf2c2e285c30aea)))) (q (q (q (w 0x1e822bac6df07b6 0x982070c68301c2 0x103459747018032 0x139c492896a961b) (w 0x63c426496b95de 0x122c3f74b118592 0x90c537825c9627 0x227c1dc84f284bb)) (q (w 0xc0401683f106de 0xb621684110856 0xefc4d383b709e5 0x1241a785670a8a) (w 0x6b408a805711be 0xb6c19e861f01ea 0xeec02a40f58856 0x159c19989a680ab))) (q (q (w 0xee631a8445121e 0x181432d850313b1 0x183c14082bf0772 0x2621dcc1ad0c3e) (w 0x237c38880830422 0x1cac469808f03ba 0x196c4ec858f0a2a 0xee42fe860104aa)) (q (w 0xcf424f861f0c1e 0x2aac140408385b6 0x1cac12185dd16f6 0x187c04182a304c6) (w 0x20e53f81ad006e 0x15619980550a89 0x1634108c6250e9d 0x297c5bd42558ad2)))))) (q (q (q (q (q (w 0x95432d82a304c6 0x1f5415f805506de 0x17fc20882810222 0x9b404185fb0c06) (w 0x6b401b82850172 0x127c06580cf001a 0x1d4c087860f0c3e 0x2c1412e87528107)) (q (w 0x19344fa874f02da 0xa1430f87470e56 0x33c05c800d035a 0x20e08380830196) (w 0x1d4c46988ef01e9 0x3d613682850faa 0x58c3a988d30e21 0x3401381150faa))) (q (q (w 0x17fc24f826d01ea 0xb6c51184110826 0x1541b740f5871e 0x6b43a3806905e6) (w 0x2c643a341ad8c3e 0x127c07a81ad001a 0x104420985ff071e 0x12fc38d40f59446)) (q (w 0x3c412ac43f035b 0x288c20180f501ae 0x20e39a874d0106 0xd1c1ff830d0afd) (w 0x18427983bf0702 0x26a07ac2db067a 0x18a44b6425d8102 0x24521dcc66b1012)))) (q (q (q (w 0x2c5432d81db1662 0x56e2ab815a8777 0xb24222c689110d 0xe243a783b9156e) (w 0x1314586836f134e 0x183c07a84a90996 0x20741228037093e 0x3d6385871b0172)) (q (w 0x23c44438205102d 0x10f438886890d16 0xe14254825d161a 0x15a41c883710776) (w 0x15432d8ab706de 0x100c2ff84110e9e 0x10a404b85f50bf6 0x1c6c0ad874701ea))) (q (q (w 0x207438581650546 0x1f543a982450fce 0x43c08881b5034e 0x32c067800d006e) (w 0xa3c307849f0172 0x9c00640558106 0x288c209838f022a 0x1ce4569871a812f)) (q (w 0x19c14740f582be 0x15407a8115012e 0x2b2a02ac7350106 0x91413c836f031a) (w 0xc3427987390702 0x35c21f84410952 0x127c21a810502be 0x17fc20185f5071e))))) (q (q (q (q (w 0x25e51184110826 0x100c04b80ef04a9 0x35c04181071446 0x1aea02ac73500aa) (w 0x248c586812d0412 0x106420680dd159a 0x20740f38245132e 0x39449f40838fce)) (q (w 0x20e1228083012f 0x65421b868906c5 0x264413e82771246 0x5ac04182c3157a) (w 0x20e12287e7132e 0x1baa02ac0550e99 0x23ec16d81058546 0x1d3c37c80b9071e))) (q (q (w 0x183c14289e30e56 0x41e02a8673093e 0xeac36483ef06dd 0x19cc24f87eb09f6) (w 0x44408380f48223 0xb4c0ee405580aa 0x19642fe86370b12 0x15a42cb41078cae)) (q (w 0x4b64f286530eda 0x1bac0adc0b91211 0x20d212ac60f0df2 0xb7c03f8b0f1346) (w 0x99c2f182490036 0x1fe0b6882b0dd6 0x5b437584d504cd 0xe0635d899a86c7)))) (q (q (q (w 0xeee05d80c10d11 0x15639a80550e99 0x17ec26ac30914fd 0x152427d837d14c2) (w 0x19c40f180cf021e 0x18644c18a85093e 0x1d341bec60f13c2 0x221a02ac43500aa)) (q (w 0x145604b83bb8776 0x1d2230fc60d11e9 0x20aa02ac01700aa 0x29cc50f464d848a) (w 0x183c2c082f90ab6 0x205e0608ab68fd7 0x20d6133824912b1 0x183c24d84110851))) (q (q (w 0x16042a381f491df 0xc3c23d867c83eb 0x1b841a684e105ce 0x218a270c05f07aa) (w 0x177c46c415b82b6 0x274c290467d8806 0x7c42ea41818302 0x17e446d48d98b12)) (q (w 0x68c31a89a691f7 0x183c4f041a393ca 0x1db45a1876e921f 0x4b239bc7370e5e) (w 0x4b630782550bf6 0x15a421882db10c5 0x195c32c876d8bf6 0x1be405c812d0546)))))))) (q (q (q (q (q (q (q (w 0x14543f3412d8c1e 0xb6228ac2451622 0x20ac2fd85e11536 0x5b424f860f04aa) (w 0x281c3b68656922b 0x1be405c89150546 0x23823b6c49f0c1e 0x238630784310172)) (q (w 0x772484c90912dd 0x18dc0bd811b0b5e 0x46e2ae85810bf2 0x127c30788cf09a9) (w 0x1c6c56987d482f7 0x13560da811102be 0x151208dc11b0345 0x68e2d881ab0666))) (q (q (w 0x247453085fb02f5 0x28aa0bdc49f0c1e 0x6ae24f860f147a 0x258416f8b3d12a1) (w 0x13fc0b6884f1056 0x16be563892a8667 0x1e6c3c482730f2d 0xf041b345b19166)) (q (w 0x4c428884df0792 0x1a2c341896b024e 0x2c3440e82610032 0x20aa093c24513ee) (w 0x1cac0b688cf8a2a 0x16941994915848a 0x1e2456185e30816 0x18ec2578747127f)))) (q (q (q (w 0x3824b6c72b0b72 0x11d437c80bb0182 0x1c6c0ab84e312d6 0x1cac3a384350e42) (w 0x189428889508e43 0xf0409781290556 0x11d426f84e30792 0x3c403f82a3020e)) (q (w 0x183c31d87510e72 0x12bc395813d0b72 0x41e390896d0e8e 0x12dc1b389b50665) (w 0x2d6c49f837b05ce 0xe543b78737109e 0x1d6c0968ad100aa 0x18ec48a81070e5e))) (q (q (w 0x41e3a7825b0b72 0x2292096c8d50e8d 0xcce4e685d50722 0x1c440ae8235010a) (w 0xe4627384e1077e 0x5bc173805d003d 0xc3c18a86df0d06 0x122c099813108f6)) (q (w 0xcca00fc4df158a 0x8d4042801f077e 0xe440aa81590e22 0x183c563892b0b5a) (w 0x8d4452413381a2 0x227c0c442e783ae 0x774128894f120e 0x6242c4898e8313))))) (q (q (q (q (w 0x16ac388808705ce 0xdbc1df83d502aa 0x126c25184df09c6 0x3443a8813308ea) (w 0x2c3438d87350c76 0x12bc3958ad3025a 0x1c42096c747020e 0x4b4428413387aa)) (q (w 0x13a2083c74d020e 0x1d3a096c3c90916 0x104c4f84107820e 0x1aba128c42d022a) (w 0x2bbc271895908ea 0x25640824333802e 0x10fc4d180a30666 0x11d437c80b90cfa))) (q (q (w 0x183c00b8aef09c6 0x914467410582da 0x2c64128433382da 0xe4604388a484a3) (w 0x19f421f80d704a1 0x5b430786f90172 0x1e42e844e182aa 0xefc0ac871101e2)) (q (w 0x126c25184df06de 0x55c38d84e108ea 0x4140aa83330e72 0x942082c4af067a) (w 0x2ba2270cb190f66 0x14341e3816f09fe 0x15a4388882f0a26 0x209401b840305b6)))) (q (q (q (w 0x240c3e2842b0866 0x11d458c80d10f66 0x2c3419e84e709c6 0xf1e569871b095e) (w 0x1ecc221830d00dd 0x3441fc882501ae 0x1c6c1e381590e22 0x4142578ad30e6a)) (q (w 0x41439a8bb50e56 0x2062037c1070e56 0x1d3a082c2cb01c6 0x1a6a037c74d00de) (w 0x41e27f896112c6 0x25c58682c311ed 0x26543cd43c7848a 0x1ce43a887471166))) (q (q (w 0x23840fa82f9078e 0x160440a860f04b6 0x1fb415185fb0be2 0x2794314866b057e) (w 0xfa44d345d1895e 0x34411a84310baa 0x1c4233ec1590e22 0x173c11a855b12b6)) (q (w 0x19f427383bf0baa 0x16642e887350b5e 0x17ec31486350cce 0x12bc2c0860f13ca) (w 0x25c4b884188b5f 0x91458683c704c2 0x2740fd88a4878f 0xa6414d814883f7)))))) (q (q (q (q (q (w 0x3c40fd823b0572 0x96c15183c70e72 0x7744c9866681e3 0x3c446d89af0c52) (w 0x1c4438d808705ce 0x16041b7815902ae 0x554251849b095e 0x17f40c081dc81e3)) (q (w 0x20ec46d89af0bf2 0x1c4438d808705ce 0x1cd41b7815902ae 0x137c0aa83bf01e2) (w 0x11d424d84a309c6 0x12bc2c0860f0b5e 0x1d1a037c06f0e56 0x8d40ee40f1943e))) (q (q (w 0x1be037874c8293 0x1cd415185970e9d 0x1d3a0c0c5690e56 0x1cac39a82a304aa) (w 0x60432981fb8bf6 0x34421541818c1e 0xadc2c98389046b 0x1d1c179823484ab)) (q (w 0x1eca14cc4af13de 0x21421881510602 0x55c388871b01a2 0xafc14c815502b2) (w 0x18d433584d106de 0x95432985fb0c52 0xadc3a9892b095e 0x1bc30784350302)))) (q (q (q (w 0xda40fd81fc8303 0x112428641fb8c1e 0x8d436a82db1726 0x27bc2dd85bd0dbe) (w 0x12bc57784e7124a 0x2b9c1fe853a84ab 0x22421884e10ace 0x55c388871b01a2)) (q (w 0x1d4412a815502b2 0x12bc33388290b32 0x1d3c39587531256 0x17ec31481fb056e) (w 0xe540fe85f10bf2 0x188c307818106d2 0x304554408980de 0x178c12282490f52))) (q (q (w 0x5b4415815704ce 0x39a0c0c74f0e6a 0x1ea400d89a30282 0x99c2f188090492) (w 0xf1c375816d1056 0x12bc0c084e281cf 0x100c06941418546 0x209406b87b3087e)) (q (w 0x1c6c0fdc0d101a7 0x1d1c0ac81570e22 0x1d4c2578b4b09c6 0x22423a872b0282) (w 0x56c37c408980de 0x24b438d41418c1e 0x5640ab83bf0e22 0x56e27184df02aa))))) (q (q (q (q (w 0x50439a80d11211 0x196432b85690bf6 0x19520a0c74f0c1e 0x23c2c9842f0bf6) (w 0x26c04f807d03e6 0x1c4438d8079010e 0x5640ab83bf0e8e 0x137c5a5836f02aa)) (q (w 0x11d424d84a309c6 0x1cac25787530282 0x226037860f0112 0x1e420187f706b1) (w 0x10421e409b9276 0x81c2f187a90de6 0x16fc2e2826313ea 0x9020a0c4dd0262))) (q (q (w 0x17744ff41f183e2 0x11ec4fa82631242 0x12bc24581310282 0x34193836e8283) (w 0x26c58c88ef06b2 0x1d1c17c807914ba 0x11d41df81f38e22 0x27bc27184e710ce)) (q (w 0xed41b74241895e 0x23bc04d8359013e 0x1d1c1df82f900f2 0x5043888b4b09be) (w 0x96c0ed81f102b2 0xa8c25785050c76 0x1cac3a9824102aa 0x151204dc06f0112)))) (q (q (q (w 0x2b3c218818d0bea 0x140c02e834f05b6 0xc542cc87510d06 0x1b7c1b3830d0626) (w 0x1d1c1d38ac515b6 0x11d4245847b14aa 0x2c34068850509be 0x100c5784141895e)) (q (w 0x1d1c078882503e3 0xf4c0a08bb484ab 0x1c4438d80d104aa 0x26c39a815902ae) (w 0x904257860f0c76 0x224037872b0ea6 0x20a42ed87888137 0x20c12f85148483))) (q (q (w 0x2dfa041c4af078e 0x152c5094299832e 0x199c1b787510b32 0x17c431486351052) (w 0x196432b8a290b1a 0x27bc271874708ea 0x3c41e981408603 0x1ce4041873501a2)) (q (w 0x20a40ee87510352 0x163c2fd86290c6e 0x183c31d86590cae 0x1f412a4083895e) (w 0x1c4438d8079010e 0xefc1ec874702ae 0x128c26f8b4b06de 0x55404184750936))))))) (q (q (q (q (q (q (w 0x1d4c30784af0602 0x224037809b0e56 0x2260cb8b008107 0x2ec06081990d15) (w 0x24840b389f5037a 0x2b942e1837706ce 0x22204dc59b117e 0x20c3a640f18b36)) (q (w 0x304070807e8107 0x9fc093893f0176 0x25e436d86fb0dbe 0x24942578aef09ce) (w 0x1e8406d80e080ff 0x3860828bb481b7 0x20ec4e6808f0855 0x5060ae80d1056e))) (q (q (w 0x20419b81af0a7d 0x16244528087010a 0x171c2e485cb0b0e 0x16a4164866a8353) (w 0x6a432d8ba50c52 0x1ce446a87510282 0x38438d815d0506 0xf54388807f0e6a)) (q (w 0x1cac3078435067a 0x1c141df84e308ea 0x2bbc27389790db6 0x16e43a78925095e) (w 0x1fe26c80830c76 0x9fc37580c112c9 0x2a640b789a081c3 0xdc586882f0d16)))) (q (q (q (w 0x240c39c82db0806 0x1cd414182350f8a 0x1fc3a38b1901c2 0x138c23a872b002e) (w 0x1b3436d86fb06ce 0x139c4bc86df0daa 0x16e42578aef124a 0x255203fc74f0c76)) (q (w 0x7ac59e89610bb2 0x9fc15981cf02d2 0x1c1403f827d026e 0x25e436d86c30df6) (w 0x249457784e309ce 0x1cac31d85b9095e 0x2a9400f407f8e9e 0x196c2fd87c4803f))) (q (q (w 0x2742070c60f0282 0x27c04e802100c6 0x21c17381890476 0x126c251864f06de) (w 0x7c1df81a901c2 0x10d419e88d50ea2 0x2c3406881550e9e 0x56438882830e72)) (q (w 0x12bc30781570e36 0x34c3a3401f8c76 0x60407380d1003e 0x1c443a7872b095e) (w 0x1fc0ab871b02b2 0x1cd204ec4d90106 0x1b6c37d827f003e 0x18ec2dc83c90782))))) (q (q (q (q (w 0x25dc4a8401f8e9e 0x2c1431285dd06ee 0x7ec39a40d38556 0x144400f874701a6) (w 0x4d4097812909be 0x55c388871b013a 0x16e4257807f02b2 0x20c3a7872b0c76)) (q (w 0x7c4128401f89b2 0x2a9c041407f885a 0x7e00f809d89b2 0x34e09a813104cd) (w 0x5b441588350dd5 0x39e5868b9481c3 0x1a2c07387a913ed 0x122c26f40e7961a))) (q (q (w 0xc643e14141879a 0x21417341818b3a 0x1a0c3808b7a8313 0xfc2f1840d110e) (w 0x22cc3c4879b0326 0x2e942cc85d28353 0x151c28181f5116a 0x287421441cf8b02)) (q (w 0x1d1c17c855b1632 0x1cd40e787510352 0x73e257801f0c1e 0x12bc45981971769) (w 0x6fc13987dc83e3 0x39c164805d0b52 0x5945da84af110a 0x7c43a8854711ea)))) (q (q (q (w 0x1bfc0e78a550e8e 0x1adc36f83670db6 0x1604395860f124a 0x138c23a8aa1003e) (w 0x16e425784e7077e 0x199c10685a8839f 0x7ee2ed879703eb 0x1d4c4f783d903e5)) (q (w 0x138c2738475077e 0x9562a58360846b 0x7c0e784af0469 0x73c2578aee839f) (w 0x14742818564839f 0xb6c2b481650a42 0x17c47485c50386 0x7ea11ac33d0456))) (q (q (w 0x2b1418786db0e0a 0x98c39a80d103e2 0x11d409a81310916 0x9fe20585e309be) (w 0x7ec0f881a90e69 0xf0436d86df0e0a 0x6a6205827f0792 0xd9c39a80e71769)) (q (w 0x11ec24580d300ba 0x22120f8c4df069e 0x6343cf873904e6 0xb6c0f88343037e) (w 0x140c47a851902ca 0x1e2421f87510a8e 0x1d4c0d48b0f087a 0x7c30787530b02)))))) (q (q (q (q (q (w 0x188c33d872b039e 0x6a625784d90106 0x7bc0fb815b06dd 0x1cd40c3893b01a6) (w 0x59401780d10bfe 0x1fac2c088ef0a32 0x1d4c17c855b0906 0x7c30784af0e8e)) (q (w 0x27200fc1a9039e 0x2ba200fc01f0b72 0x4d45c1409d8d3a 0xf4c0adc4df026b) (w 0x3043fa41a993de 0x2bbc0738366839f 0x138c23d84e70782 0x7bc0e7874e83df))) (q (q (w 0x7c60da87c083df 0x2b5a0f7c01f03de 0xc3421e840b12a6 0x158c1b0835f05b6) (w 0x7bc3a7874700f6 0x2a842738aef077e 0x7de2dc801f0c76 0x2c340e78445024d)) (q (w 0x2214164824513ee 0x7c3a787510aa6 0x7c400f41cf8b62 0x126c12841cf839e) (w 0x341b787b30196 0x21c04082fb05e6 0x1c441fc825906c2 0x1d1c03d856302b2)))) (q (q (q (w 0x7dc0aa81cf0e36 0x41600f860f020a 0x4140e7c7d3003d 0x1f140838734820b) (w 0x100c2058b1b169a 0x110c02182c70582 0x38c54383df087e 0xf14271847515de)) (q (w 0x39c48c404389ce 0x91427080b9156e 0x10c38d81f102ba 0x1d1c3a983d90e22) (w 0x41400f860f0e9e 0x7bc271847509ce 0x2862021c01f0fa6 0x6a40f84107861e))) (q (q (w 0x1f4c082801f0ea6 0x102c04e41ef803e 0x110c00789f7078a 0x1ecc12284df087e) (w 0x20943e0847501ae 0x1d1c58681b500fe 0x8dc047836080ff 0xefc12e809f0392)) (q (w 0x3409a808109be 0x34406780cb0e6a 0x1c4403d814100fe 0x5643a387530e36) (w 0x183c03fc15502ae 0x7bc0218105003e 0x221a021c01f0fa6 0x49c06083b90592))))) (q (q (w 0x1b6c1b380e70e6a 0xf0457785810512 0x138c23d847509ce 0x7c4f7860f0ea6) (w 0xaac545408f8086 0x1664093866d15ca 0xefc1e483c10ba6 0x1cd411e813509be)) (w 0x15742c082890e22 0x23c0ac8043003e 0x11f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(11,712789),(15,9335011860384760733783),(16,7674638256168252850309),(21,604186074244249544311061151885),(22,604182749366145644165545992325),(33,76472970765256154449428567),(42,1139537711398125655),(44,5050929130352703849243490825650342),(48,999912927468445831),(55,77380587593328234008477783),(62,66800826099900788803485832),(63,40546322177158347955010314366731345953),(65,77380587516760990008942679),(68,495452587550908438),(69,609136323133382041685091147919),(70,563000534983155748),(71,5132046381202572613996843958345783),(73,4503205020737253030085446568378502),(74,4169464100353735008264),(75,391843407506776071),(77,2515298596435215224259081612427305),(80,8301958181607116439685),(83,391858252457369607),(89,100067639189659),(90,9187550532977523703905),(105,51130847756321),(109,14647138180724011819012),(112,250089278182088114108220383238),(120,508963386433019926),(122,123707273257047),(129,968391031162069127),(131,279804977723820950675779665924),(136,1139543211977121952),(141,633901773933556344464890044585),(143,3763586205431351590988),(146,119859586490514),(150,53331481927712),(153,79171347423305),(154,51130982113313),(156,563003834994483255),(157,105015642783903),(164,1085469776657350801),(166,549707643026093256057979797638),(167,563017031214342189),(169,113260906021007),(173,3579091732648782372897),(188,77380587552798587014054061),(189,633901773527669425848631042248),(192,508963389520404559),(196,72845455396146612939251857),(206,56630687752199),(207,17531416839961858464342022),(208,10847144917140509089798),(209,9076838540037728886919),(210,4612109407376003186714),(212,4169401061504159506485),(213,77380587629359780612186260),(214,10603978839),(219,508966138433806377),(226,100067437764742),(229,41875631369449486008200261808541991044),(231,9335011834544626786358),(234,220455974060076),(237,12685050031),(240,508963388110798895),(241,1139547610426384585),(246,563005484463439945),(249,5132016672760644650004968630714384),(250,110621214004751794283593791),(254,633901773896676373164203933900),(261,67074370428967),(264,1026880092225478676),(265,67626274054214),(268,12819284126),(270,1071983720276877513),(273,490934695480574020),(275,27203967239142594794635270),(279,4132331908230449299472),(280,102266461036689),(281,67077793103919),(282,41211017371556119126371890979502628881),(284,490925348289396781),(288,508963389050642505),(295,141303419248764),(298,8523427200731180466312),(311,62129655119919),(312,25691813727839492241530886),(318,6308732987),(330,1040449725517078678),(332,508963389050380329),(334,123709689569481),(335,9335097462319832735908),(349,16912982196),(350,8302025743298779676831),(354,6308716575),(360,9335178533710396661980),(361,8523220018653901873302),(362,67102098387169056237207694),(363,563012083211083824),(364,76473782561672966145056988),(375,67627549253702),(387,954878033323925636),(398,12027664488512367419431),(408,122060220784775),(409,454911394811650089),(415,6308716599),(416,418877101442646084),(427,70126110207823587592184006),(433,8117526714682196795433),(435,224306412503116),(442,896268008732377110),(446,9335174024612942627029),(448,33854018585804027250196524),(455,1139534415078654100),(456,515045625780947561594479698065),(464,4058707082415199346758),(466,968384434159108228),(467,62128246087753),(469,1153045214430617760),(471,1044949476249747591),(477,274748717414916102),(487,563003284902903825),(493,1783487578738401321),(494,33853465129440271045066768),(504,123709689569425),(509,1153054010859307153),(524,17531453764973553806098438),(526,508962287793840164),(533,120960574849172),(537,9445872506202152935572),(550,122060220711062),(553,1013428127551529110),(556,67077793480751),(557,508963389318815791),(559,8389509214),(566,554661822473859659052858130574),(567,1108007568553975958),(571,53332421550148),(606,37783101318059662709833774),(618,9335137992516583104599),(619,34155881069804010671996959),(624,73752592523262044147015828),(640,213861857525859),(643,8191250673024489439367),(645,114912320364612),(648,50583642497050),(654,1062977070777794724),(657,1085493418036633764),(659,4095641109555126394930),(660,1008928926910283980),(666,8302025743298712887456),(667,1098996520874180756),(668,8389304373),(673,55531042119757),(698,119687825511375798970826793),(703,59848063818106017361830023),(706,73753367372096930460377261),(783,9335137998565105508516),(787,344407132535435477895108587945753616744616),(791,139103322218702),(796,391853304319385607),(802,68726725247036),(803,70126184003803232857030790),(804,563000534513369133),(805,495452589698629654),(806,454896551404675113),(812,1153060608667254972),(814,463909248217432086),(817,70126220356796744439488534),(831,46733271146546),(832,216055242866692),(833,218254266122244),(834,1384568),(835,213858904293420),(836,222652312633348),(837,224851335888900),(838,486444291267928132),(839,33853944789819433645621292),(840,9445818456959310471328),(842,3252503),(844,3350807),(845,250091091644622525645818544165),(848,3219749),(849,30225285519868054475153412),(851,1085494517682479270),(853,3252519),(854,609128766018704253260907282575),(856,216057927548972),(857,454917444138770437),(858,217707194990636),(859,216060075294796),(860,222105241501740),(861,224854020571180),(862,167679415926828),(863,626467786025566774630070681732),(868,9445872508950864896200),(869,68723436593188),(870,3252549),(871,3318085),(874,3252551),(875,72241841050081336164081814),(877,222657145061452),(878,218259904036963),(879,217709342736460),(880,436889300593090577),(881,2039862),(882,222108194734179),(883,3959873574),(884,40878608940755437874414784485063458950),(886,1085494518890438791),(887,959377234770149510),(888,9335065928324669931654),(889,18135842856281025699545094),(890,8892362091552025682056),(892,77380587498685011130130452),(894,22542538678277),(897,1085493419378811013),(899,201764276387884),(900,77380587588826834210037908),(901,47832447229983),(902,1153058410315161801),(903,123705862897680),(950,633901773564549396592580796457),(964,463922444504809545),(965,463924093772251215),(966,8389378110),(967,68725785419807),(968,140754200355045),(969,563009333223923780),(970,37783101282028116576215081),(971,6308913214),(972,13490077833),(974,68725986746399),(977,102265185853589),(978,67624126308374),(979,51681207705622),(981,34088551882774),(982,9445818456959444811983),(983,851279296895164548),(984,8389361724),(985,10671546500),(986,9002970490153102114949),(987,2039848),(988,983080),(989,141304224751712),(990,141303955292256),(991,9445872512251077689564),(992,426024),(993,60480052568134),(994,120960574963893),(995,33854018585810625662386222),(996,1139547611097530583),(997,1153058410315186389),(998,454910297179234340),(999,128099816112168),(1000,73753182891143743537709225),(1001,1384502),(1002,442408),(1003,74357498236005668642955430),(1004,463926290647785513),(1005,1108009217821393055),(1007,1004349450711711764),(1008,9003024534998502449353),(1009,8389509182),(1010,999917328266420359),(1011,30240126828564),(1012,990909029768831124),(1015,3320765255823988736044),(1016,1108020212937572502),(1017,1121517267924459668),(1018,454903698095767557),(1020,62129319952446),(1021,1044947826982305928),(1022,9445872508950931939516),(1023,62129655570512),(1024,1153060607592603709),(1025,8302003219252859027591),(1026,1013428126947205270),(1027,6308978750),(1028,6308741171),(1029,1139534415481462938),(1030,9445872500154973159629),(1031,46733808001044),(1032,9002993009801110864020),(1033,72845455265533977341075592),(1035,55528894382085),(1037,14429642884),(1038,32989040254996),(1039,68725181440053),(1040,117107988676740),(1041,14295408774),(1042,905310946343420049),(1043,8389492796),(1044,67077793439838),(1045,454896551270432809),(1046,1040457422299799716),(1047,53332153090118),(1048,45633759518740),(1049,108307264643142),(1051,454910295300022313),(1052,623995533130310267332200071364),(1053,139100905971886),(1054,623994323909329235074650570885),(1055,32989040255012),(1056,8560320698774204096645),(1057,8449527613002764886148),(1058,53332018855968),(1059,76473561146694288360972489),(1060,4169401049959085973511),(1061,495452588020785190),(1062,34088551882790),(1063,463926291520200745),(1064,442420),(1065,8560226109437798129797),(1066,16845094974),(1067,9335137996365948010660),(1068,8389492828),(1069,76473634987712128990462130),(1070,77379554422519023688474774),(1071,53332018872373),(1072,1013431976714641553),(1073,486444289657053225),(1074,125357748035653),(1076,454914145604223049),(1077,9187541525778134745284),(1078,414377898519330836),(1079,454910296508121096),(1080,8191322751502737924134),(1081,604186074354943536044875022504),(1082,563017029805252677),(1083,81919790981188),(1084,130299712094256),(1085,563009333827764284),(1086,2878034374362090692635),(1087,8560320698775009263749),(1088,53332622876704),(1089,53332018872340),(1091,222105442885678),(1092,1098995421160382485),(1093,391851654179504150),(1094,117112082825397),(1095,1108003719927218271),(1096,1108003719926767639),(1097,68725651243059),(1098,563000534983155732),(1099,53332622934047),(1100,1031445275242299525),(1101,9076811512392852299974),(1102,2039860),(1103,7674566190327676371077),(1104,5132053814589191047193284264165544),(1105,1040455223679312073),(1107,118210789040275),(1108,68726255394893),(1109,1026930671908175892),(1110,131957435981998),(1111,4095641104608263618604),(1112,490917101146767368),(1115,495452588557656105),(1116,4169428079253633032233),(1117,68725315657759),(1118,62129320009798),(1120,67627347927110),(1121,9445746396615486808224),(1122,9445872500153832251552),(1123,9445818456959444705440),(1124,9445746393866908729503),(1125,9445818456958974943392),(1126,563017031214735420),(1128,508946894630821896),(1129,508946894631018513),(1130,3800484190580187258921),(1131,936859236700323909),(1132,77380587593335930254500013),(1134,463918595878494230),(1135,9076843046387410083975),(1137,41211057936378048911392574108870181030),(1138,108307264643080),(1139,118211795779765),(1141,60480052568102),(1142,8560329696077853819015),(1143,139102919499972),(1144,508966136420106257),(1145,56631627399206),(1146,9003096605238333579428),(1148,8892371098750474584199),(1149,9445872508951536099516),(1150,9076870068535266418886),(1151,131951059410985),(1152,9261364533069014925476),(1153,990909028157669508),(1154,68725315715103),(1157,4612194980714644938793),(1158,16040017982),(1159,1139547611097522389),(1160,3136320334185749331972),(1161,508963389520142377),(1163,6510305342),(1165,1130538760830238870),(1166,633901773896676373164203933905),(1167,270245118056177705),(1168,37480722248671019093557292),(1169,47832917008403),(1170,6510305312),(1171,45633893752854),(1172,604184865318429932429323190405),(1175,56628540219439),(1176,14966276158),(1177,463924642386993193),(1178,463926291654434857),(1179,60479649538079),(1180,7674777890300112208007),(1181,1139527817807634633),(1182,67624126308390),(1184,563012082741321796),(1185,74357719601440902302277839),(1186,968387732626989206),(1187,68725651243067),(1188,2292135137996457148764911801876486),(1189,68727060865116),(1190,8187682863),(1191,6567824606745649446964),(1195,1040453574143393993),(1198,77380587633871627314897093),(1199,56631425687559),(1203,59380540940356),(1204,626470506108656417141298733076),(1209,454917444139106381),(1210,9187519006128850985095),(1213,4501496501875354517541),(1214,463901001746030623),(1215,53332488224799),(1216,1040449725718405270),(1218,74356870862035935812698271),(1219,118210788769887),(1220,90716957876292),(1221,68725181653069),(1222,118203875909655),(1224,7382483003),(1228,33853944789827131569438764),(1230,968389382095954055),(1231,9335151509363249086651),(1232,56631627382820),(1234,116004651442244),(1235,1031444175731146949),(1236,8560329699926614810760),(1237,132505782591689),(1238,138553499295951),(1239,9445872508951535780027),(1240,222657614962764),(1241,217709812637772),(1243,122609976574111),(1244,9076798001593969074199),(1245,981902929958609095),(1246,8560226111637156855941),(1247,1040453574143320214),(1248,609136625549358428175966994566),(1249,1044949476249747589),(1250,463901001410486308),(1251,7674750867053080666247),(1252,999917328266616967),(1253,1040453574142902404),(1255,53198639737299335484866695),(1258,131957436063918),(1259,563005485335814217),(1261,463904850171019311),(1262,463901001544548359),(1263,56631426162767),(1264,1139547611298930919),(1267,4990042279903893563866238705385620),(1268,8892375604549394137252),(1269,1108007568553951415),(1270,8389402677),(1272,110510717608068),(1273,609136020496080754009288392838),(1274,29140078370836),(1276,1121526065091354820),(1277,1108003720128938134),(1278,1121527164602982497),(1280,1098999269787607236),(1281,454917444139032612),(1282,1031445275242807497),(1283,9445872506202488479932),(1284,454914145604149268),(1285,1121517267790217349),(1286,8449631216137508806790),(1287,549493036112338997),(1288,1153045214564941983),(1290,75321446023236),(1291,67103094659984316997820566),(1293,1040449725517054102),(1294,70126147096801536703266948),(1295,1031441426750709908),(1296,68723033915412),(1297,1139534415078768788),(1298,1108003719927685270),(1299,1121518367436087446),(1302,1098995421161300116),(1303,68727060881502),(1304,1153058410181042407),(1305,1013427027905642644),(1306,1108007568553951367),(1307,1121518367436087431),(1308,9187577559523157352663),(1309,1080956828496298056),(1311,9335137999112780685444),(1312,1139528917520589001),(1313,8560329692229227577479),(1314,563017030140862524),(1315,138003609215111),(1316,1013428127148531847),(1317,81922005327925),(1318,122603935555615),(1319,1031448024156020871),(1320,68727060881470),(1321,1031445275242733716),(1322,1031445275242733749),(1323,118209647952019),(1324,123709488226439),(1325,141304224686176),(1326,125908377215123),(1329,936859236700815493),(1330,127008023060627),(1331,7933032307332180639879),(1332,905311496099233927),(1333,74357424408490929508958408),(1334,120960709206197),(1335,9076622340864584368191),(1336,1108007568822427798),(1338,8892375602350102446216),(1339,9335137994716412084412),(1340,7932955736241568268438),(1341,1008928926910234782),(1342,1044949476249731241),(1344,1008928925903593630),(1345,122060220833975),(1347,423386197419933718),(1348,633901773675297423283573186764),(1349,3320765255824324354092),(1350,9003096605238333579460),(1351,549711270947254738863902572686),(1352,8560320698775479427205),(1353,122060220711095),(1354,16617114660564635238629881849370001412),(1355,391858251249369095),(1358,8301971678658546483336),(1359,1139534415213011125),(1361,490936345016475718),(1366,53332488675408),(1367,905316444572663956),(1368,995412079304810661),(1369,1139534415213011092),(1370,727939572700690847966047551493),(1371,454892702778163205),(1372,68009715161141307633746065),(1373,463901001544704022),(1374,33539064520742),(1375,32989308690452),(1376,495452590436966473),(1380,116560313360519),(1382,47832447107091),(1384,139103053717710),(1385,5838921759),(1386,86871083065377),(1388,62128715882575),(1389,307043285955912527111399260236),(1390,84023517582450822507380754),(1391,122060220211335),(1392,1040455223410417811),(1393,279804977871408416812245041188),(1394,7382720599),(1397,3505273228957730586668),(1398,633901773896676373163666931885),(1399,53332622811168),(1401,30829305680793252013326340),(1402,423386199231815687),(1403,76473450488734098600272004),(1404,8892402627796626940069),(1405,247606143699950350403966746630),(1406,6107619350),(1407,508967237542551600),(1409,122060220588179),(1410,454892702778335252),(1411,999917325514866823),(1412,67103316016415098771914884),(1413,67077793480783),(1414,51682885427219),(1416,30240126918697),(1417,29319882625419318772744236),(1418,1067476821644779680),(1420,120960574890117),(1422,463904850171043881),(1423,508963389251854384),(1424,27204041026120537960800260),(1425,53332488618001),(1428,1071984270166507591),(1430,549493036447842323),(1433,108312298430598),(1435,51681207705638),(1436,1139534415213011140),(1437,1139534415213011077),(1438,55531914371117),(1439,3800484189480675614761),(1440,122599707697190),(1441,486445391383273513),(1443,563012082606710825),(1444,508963389520404553),(1445,508960090381541449),(1446,34156176249234388490338350),(1447,1035941177416278159),(1448,454910297112125460),(1450,67077122302031),(1451,56630956449865),(1453,463926292795170823),(1454,62127776325680),(1456,283753167957860360),(1457,14646962515047495122948),(1458,143617668984422448746939432964),(1459,68726725271643),(1460,68726724976693),(1462,27203708975711765798461486),(1463,62129789599789),(1464,436895898468458528),(1465,626473226892812404248626856124),(1466,563017031214809165),(1467,52232104517700),(1470,67627347927078),(1472,3800452665382795665449),(1474,14647106637931078631428),(1475,56631426015279),(1476,212944427136656478618158940164),(1477,508960090515800137),(1479,9335115478367811158180),(1480,14647097629632178044934),(1483,8389255239),(1484,68725315878991),(1498,1482806),(1500,9335137992517053128864),(1501,2089311044680134223620899460161575),(1502,1819484489450373164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695335,get4 s2695335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c3a981a90f81 0x23e0e7801f036a 0x15743a382f914f9 0x27e2b08360813b) (w 0x39e51d875d05f2 0xefc271847503e5 0x416047804309ce 0x27e17c807b013d)) (q (w 0x27407383d90209 0x10c27383bf011e 0x56c39a40e7803e 0x7c144809d077e) (w 0x1fc073808f0086 0x23c00f860f01ce 0x2e1200fc01f0fa6 0x54178404381ba))) (q (q (w 0x211a03fc34d068e 0x12bc00f408f8bfe 0x2761868532803f 0xea41b7808f1275) (w 0x1ec04f88ef06ba 0x1d3a047c2f90c1e 0x296c39a872b0eda 0x1bc07a811081cf)) (q (w 0x20a037c01f14b6 0x10ca041c01f14b6 0x4440738581021e 0x20c00f8673093e) (w 0x1d32041c06f0506 0x20cc35f40e7803e 0x57c2798a91077e 0x2d24560874f09fa)))) (q (q (q (w 0x90425484bf0e36 0x1d4c3a3859b0626 0x188c04185650ea2 0x2ed2082c0e7093e) (w 0x1d1c2cd8313116e 0x41439587510ea6 0x33c50e41058106 0x277c2ec88288223)) (q (w 0x166c04d85c30976 0xa4407087348137 0x1ce45dd82831322 0x22f448988eb15ca) (w 0x6dc2b7856d16b6 0x5c3a9874f0b36 0x20c082872b067a 0x13c54e871081c3))) (q (q (w 0x26c1ac82210456 0x3439a8069053a 0x18ec3a98b1914aa 0x104c17c88ef0a0a) (w 0x39c070849f140a 0x1d4408280830e56 0x67c0b98ae28107 0x1fe4162831b0412)) (q (w 0x1c2c45e88eb15ca 0x26e27f859b097e 0x38607384d50105 0x1d4c3a78b490e8d) (w 0xf442df410581c2 0x15fc3f78b4d0e22 0x98c0068173054a 0x116c05c80cb04ca))))) (q (q (q (q (w 0x1ecc39c8aaf048a 0x63438d828502be 0x23ac572809b061a 0x2c640da8181117a) (w 0x1d4c2cd84ff093e 0x6d408287c10e9e 0x26e07080e70106 0xb42070c92711b9)) (q (w 0x23a082c49f0236 0x9cc299411b8ac2 0x296c08241278c96 0x1d4c2cd8126820b) (w 0x41408d87470626 0x39c00f80830136 0x49e04181b50faa 0x19a42ec8ac10e8d))) (q (q (w 0x41408d87530b36 0x49c00f80830136 0x9aa041c75101ce 0x15a430182db1312) (w 0x183c32d87c50856 0x154041409b81a2 0x41c221401f803e 0x1ecc46f811480ab)) (q (w 0x2b4c016871b1206 0x159c469871101ea 0x183c3a3806f0ea6 0x17fc2fa80830c46) (w 0x1cac068838f05b6 0x127c3e282830e72 0xdba016c0e7003e 0xb417986f10346)))) (q (q (q (w 0x20c3a7809b1076 0x17fc2fa80d1071e 0x127c3e285fb0822 0x7a016c0e7003e) (w 0x196a016c02d0512 0x68c41d894f0a2e 0xbfc182800d06de 0x17ec30184130822)) (q (w 0x3443e2838f0bea 0x127c281860f0c76 0xb4073801f04b6 0xc14290401f8106) (w 0x23543bf402d830a 0x1be00f87790e62 0x1edc3a888d50e9d 0x1d52037c74700de))) (q (q (w 0x7c03780838dc6 0xf540ac84e680df 0x39e00f87548137 0xf4c5a580d309cd) (w 0x135a069c16d095e 0x34c3a740f5900e 0x1cd439587470ea6 0x243c3a680e70516)) (q (w 0xdf2069c06f01ce 0x1d54069806f086a 0x5b4501406f803e 0x416207844a81a7) (w 0x180c42e86ad02a1 0x1f6c33983fb02be 0x23f2083c0f90c42 0x17b4225411b8b56)))))) (q (q (q (q (q (w 0x5064e1800c824f 0x14ea0adc8310841 0x16dc57c41818aaa 0x67e0eb836907da) (w 0x1b7a0d1c18f16c9 0xa5a0d4c6830902 0x44421441b7822e 0x285c27941118856)) (q (w 0x1bd43af41c98996 0x73e3ba87630ef6 0x6ba0cdc19b11d5 0x7be29e853b00a6) (w 0x514057829b0241 0x7e43d1803483e3 0xd5400681d903fe 0x112c51a859306a2))) (q (q (w 0x195c32c85e70c1a 0x516057814503e2 0xdac1b686c907fd 0xfd4502891c83b3) (w 0x104424c863503b2 0x126450841d98c1e 0x147c13482b883e7 0x195c48e8aed0536)) (q (w 0x179c2f9835106a6 0x202c0a2844f089a 0xfd431a836b082a 0x1d2c24c84f509e2) (w 0x2c19c4145802e 0xa6c0f88121089a 0x48651a83388017 0x2c32b85e714d5)))) (q (q (q (w 0x1d1c43283468017 0x2c30e844b061a 0x7cc1df84151016 0x13d40b183ff05a2) (w 0x126431a836d09e2 0x5c3a5814506d6 0x58c0ec87488017 0x2c24c84f109ea)) (q (w 0x51600f874a8017 0x14c14041d98e92 0x2e261800a83e3 0x19a20f9c3230895) (w 0x131c0f941f796fa 0xc342cc88e283e7 0x6444a681c083f7 0x8de15581768323))) (q (q (w 0x187422585ff0a89 0x9661d4836e84a3 0x9762cd822b0b85 0xa8c139c2450cfd) (w 0xa262f387be84ff 0x246a093c5e7024d 0x1fc4329429b8be2 0x134a144c29b0512)) (q (w 0xae6226845108d2 0x28b2173c2ad123d 0x2da180c5ef0c06 0x2de20b825701fa) (w 0x3f639e80170e75 0x764187c0170e95 0x8d61eb82348637 0x2d421a8c5490a3d))))) (q (q (q (q (w 0x28c2069c0d30bbe 0x152402c43558cea 0xdf62c0861e80b3 0x14821a0c3790681) (w 0x31c5c4438f8b1a 0x1fba1dcc245017e 0x2abc147439d873a 0xf1e05f8b90878b)) (q (w 0x2fe05f84090841 0x11340a683b50295 0xf361da8150829b 0x8b21e8c49d1185) (w 0xb0c4c8422d8d7a 0xb742b8879287bf 0x14bc18e852c87fb 0x5b4157883e863b))) (q (q (w 0x16630c805887ff 0x13d2218c38309e9 0x3cc4024433892e 0xff624783fc888b) (w 0x150429d82170b69 0x116e24284de8893 0x11a630c85551381 0x2d44289825f10f5)) (q (w 0x11643f7425f85c6 0x125424082a90562 0x57c0304459919a 0x131c51a40618996) (w 0x122e2618a348907 0xd6a268c5db0881 0x7e41c28187004a 0x19021adc8390a32)))) (q (q (q (w 0x135635d84bd0562 0x116226bc0cf085d 0x15ac31588591616 0x1554192835688b3) (w 0x1436449882a89bb 0x107a0d5c1ab0e11 0xcbc08d45138f9a 0x294c019818a8237)) (q (w 0x287450245158856 0xbc0c5855f05f2 0xbe450e418b8a2a 0x13345384515943e) (w 0x118c1d889a68a2f 0x187420789cb08a2 0xecc1db844c8763 0x1874197889a8a33))) (q (q (w 0x151624e86908a7f 0x13c22b3c4c314e1 0xd422b7c3e50cea 0x269a1a8c6090a06) (w 0xbec26b457f899a 0x1cc12a833a89af 0x262c2744255800e 0x3b42284589890a)) (q (w 0xda41d684dc8b1f 0x28ca0c0c1810892 0xea422644dd85fe 0x131c1d584f10212) (w 0xeae0eb81ee8213 0x32278c05f0381 0x3ee4e580ff01f6 0x3fe310810108dd))))))) (q (q (q (q (q (q (w 0x11be45b830d0889 0x40a2c9c3170695 0x92c0d14103866a 0x167611485c48b2f) (w 0x2b4227846b0c09 0x2c430240ad8152 0x10b421784650762 0x1874309840f015a)) (q (w 0x187408d40ad8a06 0x46e2c18a8c8163 0x1142004c0090159 0x187400683351036) (w 0x188422a40ad8196 0x184c18443b18202 0x11ae31089ea8613 0x52a2d4c2cb0fc5))) (q (q (w 0x3cc53840818102 0x1b3403f45af8c36 0x10ac184842c80ff 0x16c64af89dc8613) (w 0x225a2e2c4b51101 0x55c2e245c7896a 0x172607988248b8b 0x1502296c30d0a59)) (q (w 0xca4281854b042e 0x85e2d985b50c3a 0x25722a0c06906b1 0x17b422383590712) (w 0x16ce1b48a80888f 0x19aa058c5470161 0xe7c1a341f583ea 0xe7e25983c10cce)))) (q (q (q (w 0xc822e5c3210695 0xc861a3834f007a 0x173e25983c109bd 0x113a2e8c3351435) (w 0x2a400645f98c3a 0xdba054ca37144e 0x2ccc239461f893a 0x2a43f946258852)) (q (w 0x2522054c40f1416 0xe4a206c40b081a 0x834383402b8056 0x2b943c681f504fa) (w 0xbb21c9c62b096e 0x18542c24015802a 0x161620a885a85db 0x6141b78303071d))) (q (q (w 0x128c32d438f8c2a 0x195e171868c8cab 0x696203847d0349 0x222a1f6c3ed06c1) (w 0xdf201dc03d0076 0x11f62c08a8d1562 0x29a33dc6750f21 0x156c5c740a78bc6)) (q (w 0x68413c467d8b02 0x159c1f841a184ee 0x216417082228cff 0x22bc35c83410d12) (w 0x149c09c42238b4e 0x12dc11184370496 0xc4c3c6892301c2 0x102c11140e1833a))))) (q (q (q (q (w 0xb0c3328b0d0f12 0x386189819d01c2 0xd0442c83771545 0x88e106845e8273) (w 0x181c4f042e18f1a 0x3fe26480fe8a4f 0x211a266c4cd0b5d 0x58455c45af8c1a)) (q (w 0xb630a802c82c3 0x6aa245c4150915 0x105c2c741ab8ce2 0x1a3631089848b1f) (w 0x16232ac60f0ca9 0x132408340598a06 0xb8e1718512820f 0x279a088c6130221))) (q (q (w 0x18243134513944a 0x111e2fd84468c4f 0x8d20c0c6190301 0xbd408d4235836a) (w 0x14f410781ee8237 0xf941de46918ba6 0x47e08f85e48d3b 0xab441381e9107d)) (q (w 0xd9c31584d48d5b 0x1abe158882689ab 0x1d221e4c3c916e1 0xe6c1c0430f861e) (w 0x137c457820d0b76 0x9da2ddc78d08be 0x1f5a149c2930522 0x1af630e85030a96)))) (q (q (q (w 0x1a4235fc673140d 0x14ec0c2817d060e 0x2a3447a85030c3a 0x28e20bec6150a8e) (w 0x10c446443078ab2 0x7c3b044318992 0x4c43d8453b802e 0xe6422f412f825e)) (q (w 0x83429941318736 0x131421942098412 0x48609081268733 0x1122219c10f09f5) (w 0x65c32e44c5866e 0x104424b8a048a67 0xcdc028846c8cbb 0x22b41d9808b0436))) (q (q (w 0xda400381ca8117 0x72e28184491382 0xea10dc16b0d15 0xeec3f340398072) (w 0xbe41ad403b907e 0xcde3098503105a 0xd6e20884970f89 0x10842038409044d)) (q (w 0xb2c3d343b3884a 0x123c2ef886888db 0x1a6456e448f93ae 0x101c20483671516) (w 0x2cf441346918bc6 0x4a43d846998af2 0x12bc23c851109c6 0x1b0e25782e08253)))))) (q (q (q (q (q (w 0x167e2cf81930a5d 0xb7e16f88a9069d 0xc1a0a4c23b0291 0x17b4090423b8c12) (w 0xc1e03a89bc8243 0x23d2364c5e11265 0x131c54946eb8c26 0xf0427346f1865e)) (q (w 0x1bd6254846a8783 0x18fa2f7c5ef0cb5 0xdde24484df06ee 0x177c13c89b90a61) (w 0xa5a2efc5e30806 0x1c0631982c30496 0xcda2b9c5730b39 0x79411643378a96))) (q (q (w 0x18ba0f2c5bf0b86 0x2d3a116c0f3079a 0xe6c54543cd876a 0x20743cb86670556) (w 0x10942ed840706e6 0x121c26f80c510be 0xde61bc887486e7 0xe6e245848306dd)) (q (w 0xbb6281854705d9 0x203204bc0a7012d 0x1dc14740a78ce6 0x2b645454483822a) (w 0xbbc414448b8f2e 0x288c59d882085df 0x15ac431459d881e 0x174607b85d08b7f)))) (q (q (q (w 0x213a2cbc24d0b2d 0xb244ed470585b6 0x1c2615389468e0f 0x32286c4750a19) (w 0x150653283290a82 0x344390c49d0fd1 0x9261248b2c8e6f 0x11e029804706b1)) (q (w 0xef619184c70779 0x69239dc2af104d 0x138c1bb85bb027e 0x18ac25a878d04fa) (w 0x4fe242885903d6 0xab441381e904cd 0x21641bb85ba834b 0x1ec415882a90252))) (q (q (w 0x1752094c48d0c56 0x8c0064267921a 0xac629d876684fb 0x14ee35886c5059d) (w 0xbfc2ca45bb8f1a 0x140c30483510a36 0x72a17fc1870a92 0x22b44ea81af075e)) (q (w 0x182430c81ef00b2 0x1e4433a85490a06 0x75c2da81ee8397 0xc141c689f883df) (w 0x15242818a91107a 0x1d6e2ca88728d8b 0x61c1b480070989 0x27e41a8883903f2))))) (q (q (q (q (w 0x152428186090c32 0x1d7629c8748898b 0xdba3b0c6710015 0xe243ad43038606) (w 0x1bbc1ae476790e6 0xca453280f70216 0x1caa085c5551302 0x19fc279476d968e)) (q (w 0x1d3a33fc4c90202 0x14341b147799216 0x22e045844886c7 0x19ec0eb87670989) (w 0x1824371826d0396 0x2042262c5490a06 0x182c500450d8a7e 0x39418a84428ecf))) (q (q (w 0x9d401f83b881cb 0x3218ac24504ee 0x165c13d43b981ee 0x8b427a459784ee) (w 0x8b60af84450992 0x1d2c00b806f0e91 0x1eec0f18791045a 0x207c44e422d8e9a)) (q (w 0x2d1c3a947938dc6 0x182c14583550e6a 0x1e443a787930e92 0x7240f747938e56) (w 0x152436287b305fe 0x18645a3874f0a06 0x96c0af86e304da 0x72633a87530e56)))) (q (q (q (w 0x15243ad86e90755 0xabc485874f0a06 0x125c24e836f00c2 0x1b8c13686190392) (w 0x182c33a87530e56 0xcdc3bc41c984b6 0x12741b78325055e 0x96c3a9872b092e)) (q (w 0x20b45a3874e83df 0x96c0e481ef0316 0x19d43a9872b113a 0x2bac1ba81808317) (w 0xba435a84fd0086 0x16fc15685e505d6 0x101431585051216 0x60637182450aaa))) (q (q (w 0x61c234836904a9 0x1d6c1f582f506a2 0x140c0e581d712ea 0x1cd40c0874f0c12) (w 0x1b8c13685550516 0x1d243a9874b0e56 0x72614584c48303 0x1d1c0e481ed0e9d)) (q (w 0x62c3a484050302 0x6063a587930cea 0x2c543a7830313f1 0x1d1c1b787530f2a) (w 0xcbc00683550e92 0x17b42078329066a 0x111457084c9113a 0x1d5c0c087db099a)))))))) (q (q (q (q (q (q (q (w 0x1d3438d815f045a 0xb0c16482cb0e56 0xa3415f86e30c32 0x15542a4806e8303) (w 0x7260ca82708317 0x5ee24f817b09f5 0xe043e3845d052d 0xee44e541cb8746)) (q (w 0x7be146876c83db 0x2c1417386cb0391 0x5b41228b11109a 0x153c33a87cb0e92) (w 0x60430c81ef0ea6 0x1d34146872b0dc6 0x7be40f86e28393 0x75c02c818d1099))) (q (q (w 0x7bc3a486c505fe 0x1b8c0e4874f0cf6 0xa3412d863b0302 0x1d3a02cc89d0e9a) (w 0x6063718791106e 0x5ee0d5810f02f5 0x22740bd81810e91 0x1ef40f185270f22)) (q (w 0x1d3439580590eae 0x55c2724059851a 0x2b20c0c4a90e36 0x2b620787f31416) (w 0x91421680b91609 0xeb41d741c98dc6 0x2d4006832d0892 0x2d630c85ff0826)))) (q (q (q (w 0x2c6405a81c91139 0x2b43a5806f0316 0x1cac3a7860700b2 0x20dc37140ad851a) (w 0x2d63a7828d0e56 0x60622580f30301 0x1d2405ac0b51139 0x1d2a056c757015a)) (q (w 0x2d43a4810b0666 0x1cac3a7828b0e6a 0x2892085c6e3051a 0x1d2c207832f0302) (w 0x126c251806f06de 0xa3430c80b50e92 0x42c3a383d308ea 0x1d5c056875300b2))) (q (q (w 0x2b60aa84e680df 0x1ecc05686d70115 0xf4c0038ad30e36 0x1d2431387470dd2) (w 0x18643a58017095e 0xa3426c86e304da 0x27f42a485030ea6 0x75c450408b80b2)) (q (w 0x3cc28c85b506de 0x1c6a056c607099a 0x166404580ad126e 0x140c2a489fd0516) (w 0xa34371875700de 0xffc3a7406f80b2 0x19e414587350f22 0xa3439584d90c76))))) (q (q (q (q (w 0x1be371805900de 0x22e0f680ed1395 0x149c3ab89ed00b1 0x166037828b0e6a) (w 0x2512037c79d0e35 0x237c47640ad81e6 0x42e48b87ee816b 0x2a2a0c0c29d1385)) (q (w 0x8e4320418b85ba 0x24ec0fe41c9855a 0x1c28a41d7940a 0x1643cc828b0c8e) (w 0x78e52e82f90abe 0x126c30786250859 0x52401041ed8c6a 0x7be4d384288043))) (q (q (w 0x2a220fec5070675 0x1b7a116c49b06d6 0x2a5c3418afb0aee 0x176c31680bb0182) (w 0x1924321881d0c8a 0x84a11cc245055e 0xabc11c8643072e 0x121409f87b08427)) (q (w 0x95619180ac827f 0x1352138c56b0e75 0xf7c5ba84bb0592 0x18ac572845f0fc6) (w 0xa361918a668517 0x4420c0c8a30301 0x131c2b7411185f2 0x29e1f780a6852f)))) (q (q (q (w 0x722129c2530e69 0x17a448042e78bc6 0x168c4a685c285ff 0xcce588803a865b) (w 0xd3a071c0e31575 0x110219ac3790796 0x824206811f014a 0xb5c1a183450d06)) (q (w 0x8cc196857516ea 0xe9c31585a3129a 0x1352052c05d00b6 0x29425e8859092a) (w 0x1b1c16740a5874e 0x1ad40ea80db0086 0xb8421f83430ae6 0x102c25b843d0f1a))) (q (q (w 0x2602052c05d014a 0x34439a411f81ee 0x756135873481a3 0x1cd206ac25b01a9) (w 0x33439a40c98192 0x9ae3088734819b 0x1cd2167c6170e69 0xa0c39a42d78c2a)) (q (w 0xad615a87348507 0xa3a0c2c1850e69 0x96c0c3428f84b6 0xaee12d82ba830f) (w 0x1cd2134c2690e69 0x96c05942b7856e 0xcb644687348167 0x1cd219bc8e70e69)))))) (q (q (q (q (q (w 0x295439a43459076 0xd5652b873486a3 0x1cd21b5ca9f0e69 0x96c564437594da) (w 0x76e12d81da872f 0x1cd21d5c8410e69 0x96c1e2402d805a 0xee612d87ae875f)) (q (w 0xaa1c7c38f0e69 0xd6c39a402b84b6 0x5f60be873486b7 0x1cd21e2c25b0905) (w 0xbb439a43ff8e6e 0x44612d811085db 0x96e175880f156d 0x70a04ac2270129))) (q (q (w 0x25cc34d41c38456 0x19ac2ec879701ea 0x3d633685a30b42 0xbae27f859b0639) (w 0xc760988b970699 0x3a416082c70d71 0x1600286890d2e 0x17ac0c681fb0a39)) (q (w 0x5942b485c3069a 0xf5c11a81c105b6 0x17c46881c311e2 0xcf42dc86230456) (w 0x12f439d41c3836a 0xa444a68b6c83f7 0x209c58585c116ce 0x18ac5ba845f0fc6)))) (q (q (q (w 0x7c00b871e8583 0x8e62468238858f 0x8e4256821309bd 0x184c0f74213891a) (w 0x298c2a041ef881e 0xee429042398652 0x10a421585ff019e 0x101606788988773)) (q (w 0x103619589c713f5 0x179c2068b191041 0xfac179840f0fc2 0x1b4c17542f38e42) (w 0x12e44b3856d0d6e 0x3dc40142eb8982 0xbcc58c80cb001a 0xe6c377842a87d7))) (q (q (w 0x103c1f5842d0bce 0x2bc239439b85e6 0xe6c1b784c314e2 0x10b42f385e903e6) (w 0x2be20782f307d6 0x1df2179c2af1129 0xe6e3c087771296 0x1cfc3a089410e89)) (q (w 0xdbc076845287d7 0x3b6057849d092e 0x9f61ac8adf04f9 0x103620782f9143e) (w 0x1c8a13ec42704f9 0x1d4a213c77b0b52 0x1fe2215c9670ad6 0x1ca43c282cb05d6))))) (q (q (q (q (w 0x10d41f584270856 0x10bc16d840d067a 0x16641cd840f024e 0x34524804b077a) (w 0x103413e842f05f6 0x14fc0f981270c42 0xa744dd8453098e 0x127c23a840f06de)) (q (w 0x3b4057849d092e 0x9f43da800c8097 0xcc41918127081e 0xfd407680af098e) (w 0x125c24e836f0096 0x12844dd404b815e 0x198c22140af8932 0x1b2413a40ed950e))) (q (q (w 0x236157808c824f 0x2ce213eca8b0fc5 0x12c35f8b3b147e 0x1d5c21a81d885d7) (w 0x1dac07f87448647 0xe6e3b187750e52 0x1d2438d80ff03b1 0xc8c1cd874d0e72)) (q (w 0x1c440b0862e8647 0x170c1df83d709ee 0x41c187439b8ea6 0x40426487470736) (w 0x13ca083c739061e 0xf5c38881610c5e 0x93c3a985c3077e 0x1d1c3a684c9020e)))) (q (q (q (w 0x106c3ab830f0202 0x1d340af871b0e72 0x71c18341078e36 0xca43018a790362) (w 0x113c006829d06de 0x114c5818a71089a 0x188408081071492 0x1ce4187874d0992)) (q (w 0x834191841b0e36 0x80416682c9040a 0x85c10e4101857e 0xc342958870820f) (w 0x71e0ac83ce82c3 0x9e413a85b10009 0x49a100c5e30812 0x37c13c4127832e))) (q (q (w 0x59c4584205832a 0x10941bd869082cf 0xdfc2bd43078842 0xdee32885948647) (w 0x1b2c5b4816d0645 0x7fc01a432383a2 0x1d5a01ac1830a42 0x14840b2808d811a)) (q (w 0x184c3a5801f0b2a 0xda42ad875508ea 0x184c2ff803514a6 0x157c1938823001a) (w 0x1e6417c835906c2 0x7520c1c40f14ba 0x60c0c2802d06f6 0x208c0068a53006a))))))) (q (q (q (q (q (q (w 0x180c3098369064e 0xd842ad83590bfe 0xb617c8a5d0f32 0x22dc27485bd0379) (w 0x1d343a98739032e 0x5540b287cf0ea2 0x11d41c681150a42 0xa0c1a880d107fe)) (q (w 0x17fc309833d0a0a 0x10441b7830d0ab6 0x103c016833b00a2 0xbe41ac83610a96) (w 0x23201aca5d0f32 0xe34290816508ea 0x184c01a82f90946 0x17fc208802d06de))) (q (q (w 0x1d5c482871a811b 0xa0415f813b0e96 0x103c30185f5051e 0x23401585910b1a) (w 0xcec0238051006a 0x157c2a5802d06de 0x184c04f836106b2 0x103c20885ff05f2)) (q (w 0xbca015ca5d0f32 0x1e1c3b9802d891a 0x11e1c184a6806b 0x236208802b053a) (w 0x98c37985e10b3d 0x1dc4157813b93ea 0x7820c1c72f0ede 0xb40c141e1844a)))) (q (q (q (w 0x2ab423d8b1283ff 0x1e2c09d81e1054a 0x1ccc3c0877513ea 0xdc0ff876b0f0a) (w 0x3405c855b0a96 0x23458c8a530222 0xa741df840f0806 0x23652e84110056)) (q (w 0x1f441ae838504b1 0x17fc17c86130ac2 0xac52e87990822 0xd742d782588223) (w 0xee432a413b8bfe 0x184c1b78ad1070a 0x1c4a0f0c4110bf6 0x1c520ffc76904ba))) (q (q (w 0x1cc43c1877f04ba 0xac40ff872c84bb 0x103c12e81ff803e 0x156c2a581e107c6) (w 0xbe4046813b0abe 0x104401583bf0f32 0x972046c11114ba 0x7c023413b877e)) (q (w 0xd742a5813b0e96 0xdbc1f083e30752 0xd44068838303c6 0xac14e8111011a) (w 0xbe4208840f0f32 0x7fc4d6402b94ba 0x2361df83830802 0x4463b2802d0ed5))))) (q (q (q (q (w 0x1e1438b83d91645 0x60c3ba413b805a 0xc9c568813b0307 0xdc23a808d06b2) (w 0xa7449c836e811b 0x281417c865d093a 0x135c52e800d00d2 0x24e209dc6130056)) (q (w 0xb439441e187c6 0x5540ae84e30962 0xd64027807c83c7 0x1ca4077808080fb) (w 0x118c23384b1005a 0x1f41df804709be 0x2b44088818303c6 0x11d405c808d03c2))) (q (q (w 0x290a03ec069006e 0x118c02340818a96 0xa34226835915a2 0x1f403480f70656) (w 0x734421809880fb 0x52c10c82a10462 0x119430082bb021e 0x100441c846308ce)) (q (w 0x11c0288053009e 0x27c1ae89ad0706 0x1f42b08285011e 0x1a40408a1f065a) (w 0x135c52e800d0276 0xbe40158a050c26 0x1e1a027c685008f 0x1d32029c77313da)))) (q (q (q (w 0x2b4405c8757005a 0x4ec50f832d0752 0xb60158a0505f2 0x97201acad10069) (w 0xd742af803507c6 0x2e419683bf005a 0x11c0348081143e 0x135c52e800d0276)) (q (w 0xbe40158a050c26 0x2b44029402d809e 0xd841ac855f064e 0x1a409d8047005a) (w 0xbe41968a5d001a 0xac502861309ae 0xd64f88360805b 0x13a40aa81fd15a9))) (q (q (w 0x11c17981ce808f 0x118c233849b0656 0x1a41b7808106ba 0x2e420d833d0a0a) (w 0xe0c1df8475143e 0xd41f083f9140a 0x297430984d70ab6 0xbe4015832d005a)) (q (w 0x297401584d7001a 0x1440f8402b8c26 0xd62578128805b 0x1f52023c5e70241) (w 0xf4345404f84da 0x26c41118916807b 0x1bdc37d89990d0e 0x14631e857b0b9e)))))) (q (q (q (q (q (w 0x1ffa029c4b50589 0x7ac028407d8ad2 0x121442c83770522 0x146315878d148a) (w 0x116a040c4030845 0x1b4c190408d87a6 0x266062815a811f 0x27e25c84c106cd)) (q (w 0x3be4a6820316f9 0xfe426803f0f55 0x752088c3c70765 0x1adc047412190ee) (w 0x31e063825a811f 0x4a65cb8131068d 0x161209dc4a10ff9 0xa22059c80b0166))) (q (q (w 0xeb44a141838672 0x73e01f8af2839b 0x786164820b1099 0x1fe36f83dd00fd) (w 0x4c42d284bb0741 0x7c6444864283c7 0xd3c1a380110079 0x4ac3808a94807b)) (q (w 0x78440e883f0182 0x91431587b10d5a 0xc0c4f440c1855e 0xdb425241fd86de) (w 0x19c39541ff86d2 0x80e25d8a8a80cf 0x320f8c1f11039 0xa444c8420b94ca)))) (q (q (q (w 0x29040f689ba8433 0x8ca0f6c32b081e 0x19cc09d42238202 0x1cf400f80fc8277) (w 0xc5401f83b281fb 0x96e18681268463 0x1caa12ec62114dd 0x183c11642818ac6)) (q (w 0xa16306847c845b 0x3ba0cdc5a70335 0x188433f40ef840e 0x78e18c81e2840f) (w 0x1caa144c3650725 0x153439542918aba 0xac62a9872a8543 0x1caa15dc5570e55))) (q (q (w 0x1dc395423d847a 0x1ee03d872a80ef 0x1caa038c0710e55 0x1ac395406580ca) (w 0x69e0d3872a80d7 0x1caa0bfc17f0e55 0x6d40d9407580ea 0x6be0da81ae8367)) (q (w 0x61a0d8c1b50361 0x6d411f4187836a 0xbce0da8564847f 0x8d20dac1b5051d) (w 0x59c41342358b72 0x7e40c34167855a 0x1edc304886b0a3e 0x1ec1ae41f9913a))))) (q (q (q (q (w 0x1d1c0158748851f 0xfd44d442f98e9e 0x9be112826e8633 0x2162193c0590ea1) (w 0x2ec060432b892a 0x1c9c1578459103a 0x2ad205dcad30e52 0x1aac06d8001014a)) (q (w 0x18ac170814f0d6a 0x12fc162831b0eae 0x9b402784350e36 0xb1c05d87188183) (w 0x120428840bb8b72 0x3f43a28afd0286 0x241417081fb086a 0x1c2c16280fd0e8a))) (q (q (w 0xe9c06080bb097e 0x16840fd40bb886a 0x12fc16282e108be 0x5c3ac801f0ebe) (w 0x2bd418f843c8183 0x168436a80c10816 0xb1422f82e10d6a 0x1d7c31584bf029e)) (q (w 0x1c7400b8759003e 0x7c3ac40bb8176 0x166c22f82410ebe 0x2ee05d81ad002e) (w 0x98c00cc01902ed 0x1ac415382470d96 0x14b422640c18d42 0x19a406b84a90bb2)))) (q (q (q (w 0x166c16587ab0ff2 0xeb405a814081b7 0x8742a58503042e 0x27ea05ac3290c3a) (w 0x5fc43f40fd93e6 0x5420a0c2a10a06 0x61a0a1c44d079a 0x156c1f64177833e)) (q (w 0x299405a417f85ea 0x6b61828336833f 0x7ee08a81b50199 0x27ea07ec40f01f9) (w 0x1f9a022c0450092 0x2afa00dc01d0036 0x86c1b3401d854e 0x85e25e85710d96))) (q (q (w 0x431c86cd05e1 0x15ac2b882170dbe 0x19603289ce842f 0x1f0c22f8b870739) (w 0x18ac27f88af0cd2 0x15e40b9850e8437 0x314243886c82e7 0x239429b424182da)) (q (w 0x65c42542c787aa 0xc7e26387ac860b 0x111412882150121 0xcbc34e83fb0662) (w 0x8fc2ea4091898e 0xc1211fc5b711b2 0x586165812702c2 0x61a128c8fb10ad))))))))) (q (q (q (q (q (q (q (q (w 0x5f2019c1790066 0x8fa0bcc5810506 0x293c006432d83b6 0x162c2ea433b8e06) (w 0x232c1b7435187de 0xe64265836e86b3 0x13d424b829c86bb 0x1c4006436589f2)) (q (w 0xa7415e406780ce 0xb6c300812080e3 0x15a416b851d0a36 0xab435141218546) (w 0xd9e40e87e7003a 0xaec14782fd0415 0x69e35e81a70652 0xdb635580030d05))) (q (q (w 0x6c21bbc3171091 0x10242f241b1842a 0x1340d8437b849a 0x9340518278809b) (w 0x93602d82268363 0x9e632181eb0c7d 0xe2440e82a30ca9 0x128c51684290172)) (q (w 0x26645b443838c1e 0x344516438583a2 0x1d3a1c4c2cf081e 0x55c38d438d86c6) (w 0x21b411b815a82af 0x44400080c51412 0x26cc352884509b6 0x12ac25983c90db6)))) (q (q (q (w 0x4463a387491102 0x1a4c212801b0d01 0x91401f8add062a 0x4d43ea40bf817e) (w 0xaac0c541358222 0x9cc1188425080e 0x4f42e780c510be 0x1a420c5c1570e8e)) (q (w 0x4d40c5423185ba 0x1d2421a81110faa 0x90c12e88088223 0x10842018a24826b) (w 0xd1c126834c8317 0x89e11389a4846f 0x23020c3c1df030d 0x77e5aa85a50622))) (q (q (w 0x90e02d8199037d 0xc3418b822708a9 0x16c0c887ee844f 0xecc2ed82dd054a) (w 0x27d442f842502b6 0x14ea0c8c4ab018a 0x1e5c1528667041a 0x217c2e3815b0bb6)) (q (w 0x173c0c880c513ea 0x6463a38111090e 0x27d442f82310849 0x121c2e385cf018a) (w 0x1d1c0888191086a 0x168c1128afe8323 0x1b3c178839e841b 0x20ac37d816b1332))))) (q (q (q (q (w 0x2da415383230d96 0x122431581d1048e 0x17f42f7416b88f2 0x8c6267857e83a3) (w 0x1d9a126c9f50fdd 0x5241a8425d8e0a 0x8fc31b81dd0b6e 0xfbc09d82d903b6)) (q (w 0x16414b836f0b0e 0x76e3b086710c0e 0x1d9c02589a702f5 0x5ee33881090ec2) (w 0x29c005831f06dd 0x12143ab423f8ce6 0x121c3a442978e9a 0xa5e14b874885e3))) (q (q (w 0xc465a188010c99 0x7be26184c703dd 0x1d4405484a9145d 0x21e428e431780b2) (w 0x9617e8361004a 0x157c01283bf0b85 0x8c44be871a804b 0xa1c39c825d0e9e)) (q (w 0x121c3a480a90ece 0x1d543a6832708ea 0xc443a740a98f72 0x124c18b874884bb) (w 0x9fc32c431788ea 0xdbc188874f0b1a 0x5ec08487390e92 0x1d5c3de8761050e)))) (q (q (q (w 0x13641938753062e 0x1b8a0bdc7b708ea 0x1d3c3ab82af0c9a 0x11d40bd823b03b6) (w 0x2a63aa80a90f6e 0x5ee15382ad0d69 0x18fc20382dd1331 0xdba0edc421084a)) (q (w 0x13453c423b8a2e 0x1361e683b10c06 0xdba188c4ef06c1 0x60218bc4530ace) (w 0xa9435141818652 0x9cc13281e10556 0x542155c245018a 0x159c0af8a8f009a))) (q (q (w 0xf34581862101f2 0x16ac048404d9526 0x148c03981768123 0x2c7a0bbc55b02fe) (w 0x364341422b8456 0x3bc0e040df81be 0x187c0f740ef8326 0xafc0a141c1898e)) (q (w 0x50c25484de83df 0xafc38880f302ba 0x25f458e822b0e36 0x1d441e982870e72) (w 0x50a115c74d00b2 0x1c6c07984c902be 0x1d4458e82bf0596 0x96218fc0590dc6)))))) (q (q (q (q (q (w 0x57c22288c90862 0xc8e0e08a8284b3 0x1d543dc831f0455 0x8ae3a387530152) (w 0x9447f83f710a5 0x14ba012c55f05fa 0xbf62cd85af09fa 0x943ed85ff03f1)) (q (w 0xdbc17a82fd0cf2 0xb2c38d8255099a 0x157c39c8197163a 0x166c30d82870e1a) (w 0x1d4a012c3270ea6 0x943a786e31226 0x1d5411587b7064e 0x2661578098804b))) (q (q (w 0x1f24568855904b9 0x7e602c87510cde 0x9140fc8a210ead 0x26dc51680b90dc6) (w 0x103c3058a27144a 0x7e607987b70c36 0x15643e480990ead 0x1d443db8b3f0e9e)) (q (w 0x1d1c0fc874900b2 0x1644be87508133 0x26438d86e303f3 0x1f643a740998f6e) (w 0x954266836f02ee 0x1d443db81f90e36 0xa1c39c809900b2 0x960548755004a)))) (q (q (q (w 0x166031806d0019 0x99204cc3e90721 0x1d2a054c2610776 0x17d40eb41f9804a) (w 0x75e30387cb0be2 0x1ee2115c3270ea9 0x1ce4257822b0532 0x9ba0fcc75303f2)) (q (w 0xa1c3aa422b9242 0x7e63a681f904bb 0x1d2c3a388b90f71 0x1ce43aa8327004a) (w 0x10ca12ec75304ba 0x75c2af822d053a 0x5c3a4849f0356 0x1d5c33880250e96))) (q (q (w 0x6ae12e81f90eaa 0xcf420d8b4705f1 0x1d2440f873883af 0xa1c3a987b903ae) (w 0x6ae0d5875504ba 0x1ae03a806b0019 0x1d638d824501c5 0xe641ae88c706dd)) (q (w 0xdc00640e38a8a 0x1d545c08326806f 0x1b8c012874b095e 0xbe20ebc7b90eaa) (w 0x20c3aa83270fb2 0x38a041c7b903ae 0x1d2c193807502be 0x6ac3aa8675004a))))) (q (q (q (q (w 0x1d343dc87550dc6 0x1d2c00b87490106 0x2d841194025804a 0xf436c4075844a) (w 0x8ac3f7403d8642 0x1d2c55987488107 0x1fbc10487e281c7 0x2d5c09c81a5115e)) (q (w 0x69600e831303c6 0x17940d084390695 0x1b74000801b0026 0x1aac3f3824506ce) (w 0x9da0d5c81d02f6 0x1fd402180550cca 0x20740f0817b0356 0x15631582450516))) (q (q (w 0x16ea0ebc2af03e1 0x29419a807515d6 0x85a03ac62b029e 0xb0432582090146) (w 0x2d5c0d2859b14a2 0x2961898017074e 0x9420a7c13103e9 0x7643ab41a58522)) (q (w 0x26c41e086da83b3 0x1f9a096c12d124a 0x80a0f3c81d03ce 0xe4072803f05be) (w 0x5d435a828906da 0x1f9c00e881d0356 0xd22072c62b03c2 0x68421c8437029e)))) (q (q (q (w 0x400d80130bca 0x7435a8a950dba 0xc37f82450fce 0x18ac0f080c10d52) (w 0x6c00883488007 0x1ad40218b970262 0x78419f80ed03ea 0x4ac38040118c56)) (q (w 0x5ca009c709054e 0x38413e401d89fe 0x2d5c189813903c6 0x2b041d187888087) (w 0xd042ec85db0352 0x37432481c902e2 0xc4c122819d107e 0xb9c41740c1855a))) (q (q (w 0x13440e440dd8c56 0x30618982450182 0x1834546862f0065 0x140c2a3837d0b02) (w 0x1c22019c6730162 0xb6c09440ed82d6 0xdfc2408a8d1332 0xabc39d87b10ad2)) (q (w 0x3b435c41298b72 0x1fba076c0170d86 0x1fc1c2805f01de 0x1b2c10d40ef8272) (w 0x1b6c07680ef02da 0x5c5ab81e30272 0x17c03f40ed8626 0x3b400e816701ba))))))) (q (q (q (q (q (q (w 0x5c5ab81e30272 0x6440e401d8626 0x73c4264019907e 0x91c152826280bf) (w 0x3764bd826080ff 0x7da076c29d1351 0x3be2d381930202 0x169c0c98b7d0ccd)) (q (w 0xd941e8835c8203 0xde42bb89668257 0x12ec56c8b988263 0x270c0e68448829f) (w 0x18744ab80fb0bfe 0x23e437741678652 0x1ae140806b14ea 0x41c05a841703e5))) (q (q (w 0x263445b40b58c3a 0x22c26181c0820f 0x1ec18c416b8282 0x2acc3ab41738562) (w 0x22443d541759046 0x1f6c38d82cb0f1e 0x97c31e80dc8327 0x100c207874910d2)) (q (w 0x1ce43a382450326 0x13c30e862b0e9e 0x17440ba40dd82e6 0x9fc09d4173881e) (w 0x1d243ab800b06de 0x93c048873902e6 0x3b206ec0dd009e 0x1d4a076c07b0576)))) (q (q (q (w 0x1d343a8874b01ba 0x3b645180ec81bb 0x167209dc2710e9d 0x2a2a0b9c40f0ba2) (w 0x122c111805f16ee 0x124423f85db0812 0x31421281e71156 0x1d1c3a78245102e)) (q (w 0x5cc3a48865004a 0x13c39c80ed0eae 0x1d4406e874b0276 0x5ec00c405f8e9a) (w 0x283c28086dd0d3e 0x78435681930806 0x13c39c861d0c56 0xb6c040853e8033))) (q (q (w 0x59414f851f06de 0x31430685030fce 0xa843ab860d0166 0x13c39c85030c3a) (w 0x5ac28280190e92 0x1d343a8805f0e96 0x1ac07583ae8033 0x1c6c0af80250c46)) (q (w 0x68202fc6ed1046 0xb7c09c80390876 0x1aa437f801115d6 0x18ac0f082450d62) (w 0x39400986ad01ca 0x64356874f0e8e 0x1d5c45d805f0faa 0x1f54136874d0562))))) (q (q (q (q (w 0x1d4c0128019003e 0x4600c8435061e 0x9400f813b0ead 0x5c3a480110032) (w 0xbec18840118032 0xb6c46840139632 0x19c20981d68073 0x1ecc00180b9022a)) (q (w 0x22ec38d86ad02be 0x1ce43ab87470c56 0x7c28285b9009e 0x504309802b004a) (w 0xe00c874d0022 0x20e402b80390e21 0x2e426e8115078a 0xa84311874700aa))) (q (q (w 0x1ecc0af86130a06 0x13c3ea87530176 0x6400f874d0006 0x440a080250056) (w 0x64012801f0eae 0x1d4400c8435061e 0x4620785f88007 0xc00f82130ead)) (q (w 0xa01cc525004a 0x1f5202ac52513da 0x171c38d40398072 0x11d45688a2501e6) (w 0x18742e88823085a 0x1d5c3a5860f081e 0x15401c85250006 0x1c6a02ac30f0073)))) (q (q (q (w 0x35c07984a908da 0x26ac20a829512ae 0x69c03d87fb06ae 0x15408882bb0652) (w 0x17e29280030072 0x3d2035c9b702cd 0x1c6c16584b500a6 0x1d4c3a7847700d6)) (q (w 0xa3c16d805f0e92 0x1ec15d83290ff6 0xc02a8111034e 0xe63ea80390a4a) (w 0x15607982550475 0x1ce43a380c10085 0x7c3ab89ed0006 0xa040094003804a))) (q (q (w 0xebc09587b30cee 0x188c38d815f1496 0x9445d807b003e 0x1ce400189ed0e9a) (w 0x9400f87568007 0xe3a5804f0006 0x1ae40f281590259 0x166c1e983df16de)) (q (w 0xc3a009c2450e0e 0x12d41b940038006 0x32c1638710803f 0xc02b806700ee) (w 0x57409983468087 0x3cc29b811505b6 0x23bc57b865a80bf 0xcc41b782a315a2)))))) (q (q (q (q (q (w 0x2e40678823103a 0x17c4186838300be 0x183c207844f089a 0x19202fc33d01e6) (w 0x208c11e815d0716 0x2b4451687110852 0x12a426789b70136 0x4c3a9804300be)) (q (w 0x183c01c8751081e 0x1132009c0030eae 0x1d1c49d89b703da 0xc20780f30026) (w 0x5c434140138eae 0x22bc06c803b0dbe 0x2494577803f0b4a 0x12d449b805308da))) (q (q (w 0x4c38d81570596 0x1ce4122870713da 0x75a009c0390ea2 0x103c0c9862b0bce) (w 0x57c28582bc8087 0x1d4c06d871b088a 0xb6c40e82a305d6 0x2acc24f8b390172)) (q (w 0x12c3a380430eae 0x4c00c87390e9a 0x1d22009c003086a 0x7e39c8013003e) (w 0x1a4400d82e90555 0x79c25984250bb6 0x3141b9848710be 0x1ce40018435003e)))) (q (q (q (w 0x1d3a00dc0130e92 0x5940d28689018e 0x9cc01d82a3110e 0xfc3a980d9049e) (w 0x1d5c16580db04ee 0x6412287070e9a 0x1d3a00fc003086a 0x179c2f98929117a)) (q (w 0x159c00683530ea6 0x1c415e8bb90156 0x2bc1d78861029a 0x3cc01286231492) (w 0x111418684c902be 0x291c03e865a8077 0xce402383bf0ea6 0xa8c29a84f3047e))) (q (q (w 0xc5405f881d08ea 0x132401d8143057e 0x1c6c22280f302be 0x1ce43a68757003e) (w 0x6400980390e92 0xe00184350036 0x13c00180130eb9 0x9431181b48007)) (q (w 0x51c01640138006 0x27ec54185130602 0x289428b836f01fa 0x6631080f9081e) (w 0x6340cc81350151 0x1d440b688f30202 0xc19e898105f2 0xc3454184a90836))))) (q (q (q (q (w 0x4c07c862113f6 0x2e4577824c8037 0x14c22b830902ae 0x1c6c2d984d314f6) (w 0x42a00fc4a90006 0x2e44fa807f0a76 0x4f44db801906e2 0x1c08081df003e)) (q (w 0xc13680fd0ea2 0x188407c840f144a 0x1d1c0098a830952 0x27b43ab40198036) (w 0x29ec216801b8c1e 0x26dc00d8a2c803f 0x640818823003e 0x18842078a83144a))) (q (q (w 0x1c6a00cc01301f2 0x6e00c87490b8a 0x220c44084030de9 0x20943888159018a) (w 0xbfc5b9401f81f2 0xa8c30681770b1a 0x1d3c14a816505b6 0x100c436842502b6)) (q (w 0x220c24382410eae 0x15400f80b913da 0x188431187490036 0x94001801301f2) (w 0x6443a4401b8032 0x663a680190036 0x181200dc05b0b25 0x95c20b84c7141a)))) (q (q (q (w 0x7e31088a71606 0x2dc00f86370245 0xb4c049402d801a 0x53402681250de2) (w 0x45458380590f32 0x159c581815f0006 0x11ac30180f30c42 0xed40a940398992)) (q (w 0x53409281510d1a 0x11d40c5403b9606 0x10e1778750807f 0x299418684a90ea6) (w 0x18cc15281b6808f 0x9dc19980d90832 0xc12282cb040a 0x11d416887528097))) (q (q (w 0x22ac21087570386 0x1c4406285390806 0x1d243a3829b08a2 0x114534804900c6) (w 0x45431080250006 0xe32022c0f90032 0xabc29c87490646 0x3e431085670006)) (q (w 0xc3402140498032 0x13cc02388a68087 0x2314317800d14b6 0x114c0398317053a) (w 0x3e4310856709b2 0x11e02487570032 0x25a412788cb0c5d 0x9c38881c30ea6)))))))) (q (q (q (q (q (q (w 0x94001801900da 0xb402487570c42 0x1d1c069874f0c1a 0xc08a8045008e) (w 0x31407c86210ace 0x1ce4024875701c6 0x10d400c871b0096 0x26742768446804f)) (q (w 0xcb2016c29d1392 0x93c0198a7707de 0x1d3c0e1858d0ea6 0x314012800301a6) (w 0x18842b3836f0e22 0x6452c862f01f2 0xb2022c0490eae 0xdbc022874700d2))) (q (q (w 0x3e4310856714b2 0x640b180490eae 0x15f44b48210805b 0x1bdc04f82ef0ea6) (w 0x1d4407786870d76 0xbdc050830d0652 0xc4fa807f09b2 0x1243ab84530c5e)) (q (w 0x3e4310831706e2 0x64012804b0e72 0x1d4c168874e808b 0x48c17786f90c6e) (w 0x1d4418684a909da 0x82c4538b03016e 0x114c3178045001a 0x3e431085670006)))) (q (q (q (w 0x38c013802d018a 0x10d400c80490eae 0x13638d804b0e72 0x13e317830312d1) (w 0x3e4310803f0211 0xfc3178182807f 0x1d4c12780330b02 0x1d1c069874f0386)) (q (w 0x3e43108003009a 0xb40b18711018a 0x1243ab80e3004e 0x12c39c84350032) (w 0x9c08980250e36 0x1d3c4278750804f 0x2ce4191810305b6 0x18842b38003072e))) (q (q (w 0x1243ab801901f2 0x9c38d804b0e72 0x1d4c02188a6805b 0x296c06a820b0952) (w 0x2314022862f09e6 0x13642298317053a 0x6407c86210ace 0x12c39c80490eae)) (q (w 0xb441180b90e36 0x101c2304043804e 0x1684041887d08fe 0xdc401982cd0ea6) (w 0xdbc19c866b0cce 0x7c25484c70c52 0x18842b388a71606 0x27d403f801901f2))))) (q (q (q (q (w 0xc069874f0c1a 0xb441187490e8e 0x1243ab80270172 0x7e38d804b0e72) (w 0x148428e850305e5 0x188c1b7804f0b1a 0xce3068003004a 0x17fc52d82f30a3d)) (q (w 0xcc3788a25007e 0x7c0068031005e 0x1d1c069874f0c1a 0xc26c86230086) (w 0x6407c86210ace 0x12c39c80490eae 0x1d2405c80250e36 0x43c013802d1046))) (q (q (w 0x7c06a402f804e 0xbc011810d008e 0x1ce4013802d1046 0x18ba00fc71b0096) (w 0x81c1f8889f010e 0x34301803b0052 0x11ac2b383970eae 0x3fc01c80491606)) (q (w 0x57c26480130c42 0x6400f844501e6 0x7e0c0820a8033 0xedc146821d0615) (w 0x47c4e582b90b66 0xca430e800701ee 0x7e376801e800f 0x92011c32f0159)))) (q (q (q (w 0x9e20d801903b2 0x1d22014c05d0639 0x643a5402d802e 0xabc1b182f8805f) (w 0xc0178017004e 0x4a40c386ea8063 0x15a423a84050ea2 0xc439d801d0f62)) (q (w 0xc01382af06c6 0xd8c3a78613005e 0x1d4c0018027055e 0x74c1248216803b) (w 0x120436f80750dba 0x53c0528571027a 0x18ac39d80bb0f62 0xcf400b801304da))) (q (q (w 0xabc1b1801d0062 0x940178003004e 0x1f04001c019061e 0x21c0c482d48027) (w 0x1c6c1f4823102ba 0x1b842e387111036 0xe2401580130e8e 0xdd45688475035a)) (q (w 0xc19b82db0eae 0xc3ab836b0e9a 0xcbc2c7800c8033 0x55a00ec61d0ba2) (w 0xc14254815503de 0x166c26f84e901ae 0x1d4c3a883d301e2 0xdd423a87390e8e)))))) (q (q (q (q (q (w 0xac00c874d0006 0x2b4400e801306d6 0x103c0d6875706ea 0x6600182830006) (w 0x1d54012c0031139 0x640a28756804f 0xbe00182828033 0xc00c889d0ea9)) (q (w 0xc15a89ae8033 0xce15f825a8063 0x3ec0a1844d0ea2 0x1c6c38889b702ba) (w 0xb6c3ce86e11036 0x1d2c19b8389035a 0x6420d850505f2 0xe6001802b0026))) (q (q (w 0x34004801d134d 0x6b419b840f0ba2 0xcc0a140098006 0x1c6c226801d82be) (w 0x7043a881611036 0x1d340d6800906b6 0xac00980390e96 0xd400c40098006)) (q (w 0xc4c07088b68057 0x4e40e28b288067 0x16ac2a389990ba6 0x15a401987510512) (w 0x21643d8827900c2 0x16e41f284f308ea 0x641ca862b04da 0x2b4c38d84cb02be)))) (q (q (q (w 0xdbc20d850505f2 0xc06884dd06b6 0x8d41f387108067 0xcc33b875309f2) (w 0x2b4c38d815f0996 0xd6c26e836f05f2 0x344004802b0e9a 0x18ec20d82d70a0a)) (q (w 0x2600180130032 0x9ec13b818f1779 0xae00188508033 0x26001889d0012) (w 0xeac02a80070019 0x140c30e811b14ca 0x1e001855b05ae 0x19f429185f300a9))) (q (q (w 0x9a44cf81dc8067 0x5e41be82ed0b5a 0x160400482d7050a 0x48442c40398006) (w 0x243a48297148a 0xee001862b09b2 0x24bc11781c70d1d 0x7ac0b281bd157a)) (q (w 0x29140cb88590076 0x1c3a48751052e 0x156c2dc84d90a0a 0xee3ab862b0012) (w 0xd5201fc00905e1 0x26dc3f2800d023a 0x6fc02b817f06de 0x9540198165030a))))) (q (q (q (q (w 0x65c01f85c70e36 0xc26c80070ea2 0x4bc2c440078076 0x9e425581db1332) (w 0xa5c02885cf10b2 0x136428287490e8e 0x3600487570c56 0x17745be866104e9)) (q (w 0x32401b83b28067 0xde00180b9019a 0x14a416d85df083d 0x18040e88521070e) (w 0x2416b81d50bee 0xdc4488403b8006 0x6c11386fd136e 0x14c4212841f08ee))) (q (q (w 0x17cc27e82db06f6 0x1d2416b851b0a3a 0x6e00181970012 0xf54388815d0311) (w 0x11c43294043877e 0x2640a585cd06de 0x1c440a480850312 0x10c274815502b2)) (q (w 0x840318b088087 0x57404280219026 0x1d1c1df83d50e22 0xfcc010404581e6) (w 0x5540ac8711010a 0x10c1b4804509d2 0x6ca010c0f30e8e 0x214409821f00c6)))) (q (q (q (w 0x16641df87110292 0x137c04d82bf02aa 0x1c6c59b88810cce 0x1d440cb80330b8e) (w 0x99c1f984a48087 0x5440a582bf08ce 0x5643888149010a 0x193c02284e902aa)) (q (w 0x10c254802103fe 0xadc1a282b50036 0x1d440cb80330076 0x160426c82d711ea) (w 0xdc2e3871b01e6 0x1d243a3803f0b9e 0x137a00dc0030012 0x9ec29986650686))) (q (w 0x1a0434980e90112 0x6fc1d9805d0362 0x862e781970486 0x59401080390ea1) (w 0x1d1c01f85c70036 0x1ce4003800d0e92 0x1e00485b90026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,53),(2,212944729368084356829397696516),(3,8892362086052386316374),(4,1876181),(5,1153060607929049303),(8,1040453574143418518),(9,40),(10,11953868503918762827785),(11,712789),(12,14905248464973737566230),(14,313097166607872143826427107072899721650217),(15,8892375605650248097993),(17,127008023109791),(18,249),(19,120),(20,562993389029892101),(21,54),(22,1736791),(23,183),(24,1153060609002873019),(25,67626877771814),(26,8389402711),(30,252565762871169663307878670354),(31,15368724573),(55,86869807996983),(69,127008492937348),(70,4612194978517903646793),(71,252566972018359216770139103300),(72,9445818460258180980943),(74,18777597010782841663239458433888485382),(75,391853303446970375),(78,109408789782566),(83,1139543211977195725),(88,1085494519158989007),(90,8855477612803689996489),(100,10000425012),(102,10000310324),(104,14295408692),(111,1787959290716413956),(115,139104865656919),(120,508963386433019926),(125,1040453574142976132),(130,1108007568553976006),(131,64983821551905526354616343),(147,463909248687333417),(152,563017030543646797),(159,68725986992159),(171,10603995169),(176,8191322699275465728031),(190,4888650045273899197649841059971124),(194,125905155432500),(205,56631627276335),(207,1080990919531618505),(209,17531453724441157293981700),(215,819750800901324841),(216,30239120072723),(229,166076406500958993480489496562583478845484),(234,9002857882567748780084),(253,74960116151608251987828777),(254,72846340952475784269037701),(256,2089330851418863430236513585381380),(258,247725470047789063),(262,508960089106145321),(268,7382474811),(273,4575342035962545569839),(282,74962403858601421067067409),(283,222854899696865633053140394002),(284,1040449725382860996),(287,9335137992517187502295),(295,141303419248764),(297,12013690932),(300,1153045214296465567),(309,16980549684),(329,33539064520726),(331,138553499222109),(332,508963389050380329),(334,123709689569481),(354,6308716575),(359,16443416628),(363,16443547700),(364,76473782561672966145056988),(368,8389378095),(369,454914145604149284),(374,1085494519158644788),(386,495452588020785193),(387,2211010453760302005698900166688788),(391,1753300),(397,16980295801),(403,2039910),(405,8389492813),(413,8892362091552159899794),(415,6308716599),(428,77380144799409572540940448),(429,123709756710964),(437,1139534415213010996),(442,120960709206068),(443,4169428084751191056391),(445,549493036313665555),(448,33854018585804027250196524),(452,118211795853364),(455,76473007717344430653481012),(466,968384434159108228),(473,3394583758416736583686),(493,1783487578738401321),(494,33853465129440271045066768),(495,7382458423),(504,123709689569425),(510,563012081533165641),(526,508962287793840164),(546,123709488152735),(550,122060220711062),(556,8389533797),(559,8389509214),(567,68010010169407406988517417),(583,563005484463398985),(624,73752592523262044147015828),(632,328789163828887569),(646,604184562939365055085472792724),(651,1108005919286091926),(673,55531042119757),(691,1108009218089869462),(697,563012081197359145),(715,2287643987311497232388),(739,6510313503),(740,968384431474770065),(741,807167736395659413863899660294),(743,53332488609865),(791,139103322218702),(811,486444291267928137),(833,218254266122244),(835,213858904293420),(836,222652312633348),(840,212951379493263056944465543198),(842,3252503),(844,68726255534125),(846,72846562295392469364818062),(851,1085494517682479270),(855,8389492781),(857,454917444138770437),(858,217707194990636),(860,222105241501740),(861,224854020571180),(874,3252551),(877,222657145061452),(878,218259904036963),(879,217709342736460),(882,222108194734179),(883,3959873574),(886,1085494518890438791),(894,22542538678277),(896,32989308706842),(903,123705862897680),(912,1013427027905683604),(966,8389378110),(967,68725785419807),(971,6308913214),(978,67624126308374),(995,33854018585810625662386222),(1007,1004349450711711764),(1009,8389509182),(1015,3320765255823988736044),(1066,16845094974),(1068,8389492828),(1074,125357748035653),(1076,454914145604223049),(1079,454910296508121096),(1095,1108003719927218271),(1105,1040455223679312073),(1117,68725315657759),(1124,9445746393866908729503),(1130,3800484190580187258921),(1131,936859236700323909),(1161,508963389520142377),(1176,14966276158),(1178,463926291654434857),(1182,67624126308390),(1190,8187682863),(1215,53332488224799),(1219,118210788769887),(1222,118203875909655),(1232,56631627382820),(1240,222657614962764),(1241,217709812637772),(1243,122609976574111),(1247,1040453574143320214),(1250,463901001410486308),(1290,75321446023236),(1318,122603935555615),(1349,3320765255824324354092),(1374,33539064520742),(1382,47832447107091),(1384,139103053717710),(1389,307043285955912527111399260236),(1390,84023517582450822507380754),(1397,3505273228957730586668),(1414,51682885427219),(1424,27204041026120537960800260),(1440,122599707697190),(1453,463926292795170823),(1454,62127776325680),(1457,14646962515047495122948),(1463,62129789599789),(1477,508960090515800137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x166c14c810701e1 0x363a9819f0ea2 0x1a54051824b15b9 0xc1c3f78a8b0032) (w 0x173c4d889b30956 0x4fc04688590ae6 0x13643ab829707fa 0x663a4820d07a6)) (q (w 0xecc37e81b10009 0x65c078830516de 0x173c1e9859b06ee 0x109405e803c800b) (w 0x654020827a8037 0x19941bd8683046e 0x2b6c4d986e50cbe 0x6c17282dd0db6))) (q (q (w 0x173c5c584ab000a 0xf4c00c863b007e 0x1d4c009800d0e8e 0x2439c85050e92) (w 0xb2002c74b000e 0x175a002c0050012 0x854107869d09d6 0x1bb419286a7035e)) (q (w 0x1d22003c5ab07ca 0xc0ea400d8012 0x8600180c88033 0x94a016c0030199) (w 0xc15940378006 0xee001826a8073 0xb5a01ec003059d 0xc0c2403f8006)))) (q (q (q (w 0x10e00183748083 0x5f2022c003071d 0xc17640478006 0x12e001836a8093) (w 0x342026c00306b5 0xc1c4404f8006 0xb2c5a081608007 0x93c00582590e36)) (q (w 0x1d5c002874b0e9a 0x4c0cb800d002e 0x143a640518ea6 0xd7c2cc809c800b) (w 0x6fc11080570ba6 0xa8c00c8165138a 0x124c42c86430ad2 0xdc1fa81970c56))) (q (q (w 0xfc2ad833b0042 0xde52681608033 0x111407984c90039 0x6429280370e36) (w 0x340048005061e 0x663a9801300a2 0x12402385ad03b9 0x1d2c01887510012)) (q (w 0x1d5c00b85810ce6 0x3ec02081fc803b 0x151c07984c90a2e 0x159a018c61d0162) (w 0x6341b7827b01ae 0x1664023853d0b06 0xc438d82cb0fc6 0x140c2a380b10c3a))))) (q (q (q (q (w 0x6400e80090ea2 0x241878005001a 0x7606f85968033 0x49a00cc0190ea5) (w 0xcc335827b131a 0x6439c4031832e 0xce01287428033 0x106201888f0f2d)) (q (w 0x4c16580310ea1 0x1c6c2cd846e808f 0x4c00c80470ea2 0x145c0224047800a) (w 0x3cc264802301f6 0x1c02011c61d0a06 0x1b0401c4045822e 0x6ec04a40398d0e))) (q (q (w 0x81406c84b90982 0xa4c1628abd0432 0x89411480390496 0xb943ef808a8073) (w 0xf6a024c00f0186 0x8a401c801d008a 0x24f411140398596 0x7406c86b50346)) (q (w 0x2d8a00ec2cb0b2e 0x37c3d2827b06f6 0x46423040518dba 0x18c425c847f080e) (w 0x1561e18b5c80a7 0xf2c16e84910035 0x14402980550dbe 0x1c6c16580490072)))) (q (q (q (w 0x149428287570046 0x2d43a38013086a 0x642dc8005008e 0x1d1a011c0090e92) (w 0x16e40028047016a 0xb942e540398032 0x1b54028800100ba 0x1e3c26084b90dbe)) (q (w 0x145c1f840018596 0x1c6c38888c901e6 0xff4000870f0cee 0x188c30e84350a4a) (w 0x3411a85b90c76 0x141431180470072 0x8c0028013007e 0xc3a000c0270032))) (q (q (w 0xbc39c80010012 0x1c6c16580308003 0x1c92002c0130e72 0x55c021847512fe) (w 0x41425484e28013 0x11d4004861d065e 0x140218ad102ae 0x1d5c0378738800b)) (q (w 0x1d243a6874b000a 0xc3449a8750800b 0x113400980110013 0x1d2c00180f3136e) (w 0x43a787390e92 0x235a001c02f000a 0x840168425074a 0x1c442e480790172)))))) (q (q (q (q (q (w 0x138c26f8159077e 0x26fc0044005890e 0x1d3c00284a9089a 0x802002c00101e6) (w 0x150c1a7801b0372 0x7a40b785090d22 0x195c17188690b9e 0x1c6c002874710ca)) (q (w 0x1d3c24380130b8e 0x4001874d0e72 0xe02001c74b005e 0x163c6845f0592) (w 0x1d2400180e70ead 0xa004c003002e 0x1d340128009006a 0x13c026850c8007))) (q (q (w 0x7a004c03d081e 0x43a7400d8aa2 0x19cc00583588023 0x22c2ec89308033) (w 0x62007c00f0d66 0x66264815f014e 0x161c254885505b1 0x244317836f047e)) (q (w 0xb2c00980310ea2 0x6400587390e36 0x1d5c127803b005e 0x2534278400b8006) (w 0x23c3e383dd031e 0x1d243a38865091e 0x12e43a88009001a 0x1e3c01b87e30982)))) (q (q (q (w 0x18ac00184d90596 0x1d2c3a980130016 0x21ba005c0010022 0x1d243a381fb00ae) (w 0x1d44004800d01f6 0x3cc222830d126a 0x2c38d84c902be 0x44311826d0026)) (q (w 0xac3a980030e96 0xc6c3ab4009804e 0x36004800b886a 0x5bc0df80151341) (w 0x1aec35c86d10d12 0x65c34c8acd0dce 0x23545ad819b0262 0x24008801709fe))) (q (q (w 0x1c1b740158c56 0x1d44390855109c2 0x13c026815f0e8e 0x15dc1954007807a) (w 0x140148688802f 0x2435c8aeb161a 0xf7c15481ca800b 0x14161824b067e)) (q (w 0x1600880170c56 0x12ec25b816f1641 0x2534170827b037a 0x25c00282c9031e) (w 0x2400b80150c56 0x15e435740058022 0x1c6c00a8007000a 0x4c00187391176))))) (q (q (q (w 0xbc00680090022 0x1d540048435061e 0x1072002c753004a 0x4dc211400782d2) (w 0xca42224009883e 0x4c4898738801b 0xcfa00ac011000a 0x165c00e80d7130e)) (q (w 0xa7411c82db000e 0x1426c88a30652 0x2200bc2cb0006 0x7406b80450082) (w 0x5c43280070b2e 0x1426c82cb001e 0x12c3a4861d0022 0x7ea003c0010006))) (q (q (w 0x1d1c432830d142a 0x1324079844501f6 0x1c38d815f001a 0x1d5c3a8804b0e92) (w 0x1d2c00080030c46 0x9c39c80150026 0x11643a74003805e 0x2c0008003000a)) (q (w 0xe008800508b2 0x244c19340078eaa 0x1c00280130e9e 0xbc00180330002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h96 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695335 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,Z2061,(R u121 Z2943 121)⟩,⟨Z331,Z1393,(R u14 Z2339 14),Z3319⟩,⟨Z557,Z1756,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3821⟩,⟨Z927,(R u101 Z1932 101),Z2790,Z4152⟩⟩,⟨⟨(R u65 Z62 65),Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z406,Z1496,Z2369,Z3489⟩,⟨(R (R Z665 u69 69) u78 78),(R Z1791 u33 33),Z2592,Z3971⟩,⟨(R Z959 u17 17),(R u37 Z1971 37),(R u63 Z2814 63),(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1230 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z476 14),Z1565,(R u63 Z2402 63),Z3598⟩,⟨Z730,Z1822,Z2644,Z4061⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2016,(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R u63 Z3226 63)⟩,⟨Z530,Z1725,(R (R Z2457 u44 44) u176 176),Z3666⟩,⟨Z812,(R Z1870 u108 108),Z2689,Z4117⟩,⟨(R u21 Z1077 21),Z2043,(R u57 Z2927 57),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),(R u57 Z2074 57),(R u121 Z2974 121)⟩,⟨Z336,(R u92 (R u76 Z1434 76) 92),Z2343,Z3325⟩,⟨(R u92 (R u76 Z597 76) 92),(R Z1761 u97 97),Z2548,Z3854⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),Z2794,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z66 65),Z1195,(R Z2164 u108 108),Z3105⟩,⟨(R u65 Z434 65),(R u14 Z1510 14),Z2382,Z3500⟩,⟨(R u14 Z674 14),Z1799,Z2610,Z3979⟩,⟨Z980,(R u101 Z1985 101),(R Z2829 u53 53),Z980⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z488 76),(R u63 Z1571 63),Z2415,Z3613⟩,⟨Z771,(R (R Z1840 u44 44) u164 164),Z2675,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u92 Z1033 92),Z2022,Z2896,(R u92 Z1033 92)⟩⟩,⟨⟨(R u76 Z176 76),(R u92 Z1325 92),(R u101 Z2313 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z534 u12 12),Z1729,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z896,(R u101 Z1889 101),Z2753,Z4129⟩,⟨(R u21 Z1083 21),Z2047,(R u121 Z2931 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1159 85),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R Z347 u69 69),(R u21 Z1449 21),(R u14 Z2347 14),Z3384⟩,⟨(R u92 (R u76 Z605 76) 92),Z1771,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3903 u32 32) u96 96)⟩,⟨Z942,(R u101 Z1941 101),Z2798,Z942⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2168,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z446 65),(R u14 Z1520 14),Z2389,Z3517⟩,⟨(R u14 Z684 14),Z1809,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4031⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z2851,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),(R Z2220 u108 108),Z3204⟩,⟨(R u76 Z501 76),Z1591,(R Z2429 u127 127),Z3641⟩,⟨Z775,Z1845,Z2679,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u21 Z1046 21),Z2027,Z2907,(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1355,(R u101 Z2322 101),Z3302⟩,⟨(R u76 Z544 76),(R Z1737 u33 33),(R Z2482 u108 108),Z3769⟩,⟨Z900,Z1905,Z2767,Z4137⟩,⟨(R u85 Z1104 85),Z2052,(R u121 Z2935 121),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R Z2112 u97 97),(R u121 Z3027 121)⟩,⟨Z400,(R u85 Z1475 85),Z2358,Z3430⟩,⟨(R u14 Z622 14),Z1782,Z2588,Z3965⟩,⟨Z946,(R u37 Z1960 37),Z2806,Z946⟩⟩,⟨⟨(R u1 Z90 1),Z1221,Z2185,(R (R Z3155 u117 117) u127 127)⟩,⟨Z459,(R (R Z1547 u78 78) u96 96),(R u63 Z2398 63),Z3524⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1814 u97 97),Z2639,(R (R Z4050 u32 32) u96 96)⟩,⟨Z992,(R u101 Z1999 101),Z2859,Z992⟩⟩,⟨⟨Z147,(R Z1282 u81 81),(R u37 Z2278 37),Z3208⟩,⟨Z524,(R (R Z1604 u96 96) u127 127),Z2435,Z3651⟩,⟨(R u14 Z792 14),(R Z1866 u108 108),Z2684,Z4103⟩,⟨(R u85 Z1062 85),Z2031,(R u57 Z2923 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2332,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u76 Z548 76),Z1752,(R Z2486 u108 108),Z3813⟩,⟨(R Z908 u17 17),(R u37 Z1910 37),Z2771,Z4145⟩,⟨(R u85 Z1109 85),Z2056,(R u121 Z2939 121),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),Z2064,(R u121 Z2944 121)⟩,⟨Z332,(R u92 (R u76 Z1423 76) 92),Z2340,Z3321⟩,⟨Z558,Z1757,(R u121 Z2516 121),Z3823⟩,⟨Z928,(R u101 Z1933 101),Z2791,Z4162⟩⟩,⟨⟨(R u65 Z63 65),Z1188,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u1 Z408 1),Z1500,Z2372,Z3491⟩,⟨(R (R Z668 u69 69) u78 78),Z1796,Z2593,Z3973⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),(R u63 Z2815 63),(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z477 14),(R u63 Z1566 63),Z2409,Z3603⟩,⟨Z736,Z1825,Z2645,Z4062⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2017,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R u63 Z3227 63)⟩,⟨Z531,Z1726,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u76 Z821 76),(R u37 Z1873 37),Z2692,Z4122⟩,⟨(R u21 Z1078 21),Z2044,(R u57 Z2928 57),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R u57 Z2076 57),(R u121 Z2975 121)⟩,⟨Z343,(R u92 (R u76 Z1436 76) 92),(R u14 Z2344 14),Z3327⟩,⟨(R u92 (R u76 Z599 76) 92),(R Z1763 u97 97),Z2560,Z3866⟩,⟨(R Z933 u81 81),(R u101 Z1938 101),Z2795,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z67 65),Z1201,(R Z2165 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z437 65),(R u14 Z1517 14),(R u63 Z2385 63),Z3501⟩,⟨(R u14 Z678 14),Z1800,Z2613,(R (R Z4019 u32 32) u96 96)⟩,⟨Z981,(R u101 Z1986 101),Z2838,Z981⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),(R Z2217 u108 108),Z3187⟩,⟨(R u76 Z489 76),(R u63 Z1572 63),Z2417,Z3632⟩,⟨Z772,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2676,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u92 Z1035 92),Z2023,Z2900,(R u92 Z1035 92)⟩⟩,⟨⟨Z177,Z1339,(R u101 Z2316 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u76 Z539 76),Z1732,Z2464,Z3756⟩,⟨Z897,(R u101 Z1891 101),Z2764,Z4131⟩,⟨(R u21 Z1085 21),Z2048,(R u121 Z2932 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R Z349 u69 69),(R u21 Z1452 21),(R u14 Z2348 14),Z3424⟩,⟨(R u92 (R u76 Z608 76) 92),Z1773,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨Z943,Z1957,(R Z2802 u117 117),Z943⟩⟩,⟨⟨(R u65 Z71 65),Z1215,(R Z2169 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u65 Z449 65),(R Z1522 u32 32),(R u63 Z2390 63),Z3519⟩,⟨(R u14 Z686 14),Z1810,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4032⟩,⟨(R Z986 u81 81),(R u101 Z1996 101),(R (R Z2853 u117 117) u127 127),(R Z986 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R Z2221 u108 108),Z3205⟩,⟨Z505,Z1596,(R Z2432 u127 127),Z3644⟩,⟨Z776,Z1850,Z2680,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u21 Z1050 21),Z2028,Z2908,(R u21 Z1050 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1358,Z2325,Z3304⟩,⟨(R u76 Z545 76),Z1749,(R Z2483 u108 108),Z3773⟩,⟨Z901,(R u37 Z1906 37),Z2768,Z4138⟩,⟨(R u85 Z1105 85),Z2053,(R u121 Z2936 121),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2117,(R u121 Z3028 121)⟩,⟨Z401,(R u85 Z1481 85),Z2361,Z3446⟩,⟨(R Z644 u5 5),Z1785,Z2589,(R (R Z3966 u32 32) u96 96)⟩,⟨Z954,(R u37 Z1961 37),(R u63 Z2811 63),Z954⟩⟩,⟨⟨(R u1 Z91 1),Z1224,Z2188,Z3158⟩,⟨(R u14 Z465 14),(R (R Z1549 u78 78) u96 96),(R u63 Z2399 63),Z3525⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1817 u97 97),Z2641,Z4054⟩,⟨Z995,(R u101 Z2000 101),Z2862,Z995⟩⟩,⟨⟨Z151,Z1288,(R u37 Z2287 37),Z3209⟩,⟨Z525,Z1712,Z2437,Z3661⟩,⟨(R (R Z802 u12 12) u32 32),Z1867,Z2685,Z4105⟩,⟨(R u85 Z1066 85),Z2034,(R u57 Z2924 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u14 Z2333 14),(R (R Z3315 u96 96) u127 127)⟩,⟨Z551,Z1753,(R Z2487 u108 108),Z3816⟩,⟨Z922,(R u37 Z1911 37),(R Z2776 u53 53),Z4146⟩,⟨(R u85 Z1110 85),Z2057,(R u121 Z2940 121),(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨Z334,(R u92 (R u76 Z1428 76) 92),Z2341,Z3322⟩,⟨Z564,Z1758,Z2541,Z3824⟩,⟨Z929,(R u101 Z1934 101),Z2792,Z4163⟩⟩,⟨⟨(R u65 Z64 65),Z1189,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u92 Z3091 92)⟩,⟨(R u1 Z420 1),(R u14 Z1506 14),(R Z2377 u78 78),Z3495⟩,⟨(R (R Z669 u69 69) u78 78),Z1797,Z2594,Z3974⟩,⟨Z968,(R u37 Z1974 37),(R u63 Z2823 63),Z968⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R (R Z2196 u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u14 Z478 14),(R u63 Z1569 63),Z2412,Z3608⟩,⟨Z751,Z1831,Z2646,Z4063⟩,⟨(R u92 Z1020 92),Z2019,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u92 Z1020 92)⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R u63 Z3231 63)⟩,⟨Z532,Z1727,(R (R Z2459 u64 64) u176 176),Z3670⟩,⟨Z883,(R u37 Z1879 37),Z2698,Z4124⟩,⟨(R u21 Z1080 21),Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1144 21),(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨Z344,(R u92 (R u76 Z1440 76) 92),(R u14 Z2345 14),Z3328⟩,⟨(R u76 Z602 76),Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨Z936,(R u101 Z1939 101),Z2796,Z936⟩⟩,⟨⟨(R u65 Z68 65),(R Z1203 u32 32),(R Z2166 u108 108),(R u57 Z3111 57)⟩,⟨(R u65 Z440 65),Z1518,Z2387,Z3505⟩,⟨(R u14 Z681 14),Z1801,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4024⟩,⟨Z982,(R u101 Z1987 101),Z2839,Z982⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),(R Z2218 u108 108),Z3198⟩,⟨(R u76 Z499 76),(R u63 Z1573 63),Z2421,Z3635⟩,⟨Z773,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2677,(R (R Z4070 u32 32) u96 96)⟩,⟨Z1038,Z2025,Z2902,Z1038⟩⟩,⟨⟨(R u76 Z178 76),Z1341,(R u101 Z2317 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u76 Z542 76),(R Z1734 u33 33),Z2471,Z3765⟩,⟨Z898,(R u101 Z1895 101),Z2765,Z4133⟩,⟨(R Z1102 u150 150),Z2049,(R u121 Z2933 121),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R Z376 u136 136),(R u21 Z1467 21),(R u14 Z2349 14),Z3425⟩,⟨(R (R u76 Z613 76) u108 108),Z1774,Z2579,Z3915⟩,⟨Z944,Z1958,(R Z2803 u117 117),Z944⟩⟩,⟨⟨Z87,Z1218,Z2170,(R u121 Z3137 121)⟩,⟨(R u65 Z450 65),Z1533,(R u63 Z2392 63),Z3521⟩,⟨(R u14 Z687 14),Z1811,Z2630,(R (R Z4035 u32 32) u96 96)⟩,⟨Z989,(R u101 Z1997 101),(R (R Z2856 u117 117) u127 127),Z989⟩⟩,⟨⟨Z139,(R u121 Z1274 121),Z2222,Z3206⟩,⟨(R Z510 u78 78),(R (R Z1601 u96 96) u127 127),(R Z2433 u127 127),Z3645⟩,⟨Z777,Z1851,Z2681,(R (R Z4076 u32 32) u96 96)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2029,Z2909,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z183,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3307⟩,⟨(R u76 Z546 76),Z1750,(R Z2484 u108 108),Z3774⟩,⟨Z903,(R u37 Z1907 37),Z2769,Z4139⟩,⟨(R u85 Z1107 85),Z2054,(R u121 Z2937 121),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),Z2135,(R u121 Z3039 121)⟩,⟨Z403,(R u85 Z1487 85),Z2366,Z3470⟩,⟨Z657,(R Z1787 u33 33),Z2590,Z3969⟩,⟨Z956,(R u37 Z1969 37),Z2812,Z956⟩⟩,⟨⟨(R u1 Z92 1),Z1227,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u14 Z466 14),(R (R Z1552 u78 78) u96 96),Z2400,Z3545⟩,⟨Z724,Z1818,Z2642,Z4055⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2009,Z2869,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,Z1293,(R u37 Z2291 37),Z3210⟩,⟨Z528,Z1723,Z2450,Z3663⟩,⟨(R u76 Z808 76),(R Z1868 u108 108),Z2686,Z4110⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2035,(R u57 Z2925 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u92 Z1369 92),Z2335,Z3317⟩,⟨Z554,Z1754,Z2488,Z3817⟩,⟨Z924,(R u37 Z1912 37),(R Z2777 u53 53),Z4150⟩,⟨(R u85 Z1111 85),Z2058,(R u121 Z2941 121),(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R u57 Z2070 57),(R u121 Z2973 121)⟩,⟨Z335,(R u92 (R u76 Z1430 76) 92),(R u14 Z2342 14),Z3323⟩,⟨(R u92 (R u76 Z594 76) 92),(R Z1760 u97 97),Z2547,Z3825⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),Z2793,Z4165⟩⟩,⟨⟨(R u65 Z65 65),Z1194,Z2161,(R Z3099 u108 108)⟩,⟨(R Z429 u137 137),Z1507,(R Z2379 u78 78),Z3496⟩,⟨(R u14 Z672 14),Z1798,Z2607,Z3977⟩,⟨Z972,(R Z1983 u167 167),(R u63 Z2824 63),Z972⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),Z2207,(R (R Z3183 u58 58) u190 190)⟩,⟨Z479,Z1570,Z2413,Z3610⟩,⟨Z760,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2674,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u92 Z1024 92),Z2020,Z2887,(R u92 Z1024 92)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z533 u12 12),Z1728,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2699,Z4126⟩,⟨(R u21 Z1081 21),Z2046,(R u121 Z2930 121),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨Z346,(R (R u92 Z1442 92) u96 96),Z2346,Z3351⟩,⟨(R u92 (R u76 Z603 76) 92),Z1770,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3897⟩,⟨Z941,(R u101 Z1940 101),Z2797,Z941⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u32 32),(R Z2167 u108 108),(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R u14 Z1519 14),(R u63 Z2388 63),Z3506⟩,⟨(R u14 Z683 14),Z1808,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4025⟩,⟨(R Z983 u81 81),(R u101 Z1988 101),Z2842,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1256 u17 17),(R Z2219 u108 108),Z3200⟩,⟨(R u76 Z500 76),(R Z1574 u32 32),Z2426,Z3639⟩,⟨Z774,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2678,(R (R Z4071 u32 32) u96 96)⟩,⟨(R u21 Z1044 21),Z2026,Z2906,(R u21 Z1044 21)⟩⟩,⟨⟨Z180,Z1352,(R u101 Z2320 101),Z3301⟩,⟨(R u76 Z543 76),(R Z1735 u33 33),Z2475,Z3767⟩,⟨Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2766,Z4134⟩,⟨(R u85 Z1103 85),Z2051,(R u121 Z2934 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1168 85),(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨(R Z377 u136 136),(R Z1470 u157 157),Z2356,Z3427⟩,⟨(R u14 Z621 14),Z1775,Z2586,Z3916⟩,⟨Z945,(R u37 Z1959 37),(R Z2804 u117 117),Z945⟩⟩,⟨⟨Z88,Z1220,Z2183,(R u121 Z3138 121)⟩,⟨Z455,Z1544,(R u63 Z2394 63),Z3522⟩,⟨(R u14 Z690 14),(R Z1813 u97 97),Z2636,Z4041⟩,⟨Z990,(R u101 Z1998 101),(R (R Z2858 u117 117) u127 127),Z990⟩⟩,⟨⟨Z141,(R u121 Z1277 121),Z2276,Z3207⟩,⟨Z512,(R (R Z1602 u96 96) u127 127),(R Z2434 u127 127),Z3649⟩,⟨(R u14 Z781 14),(R Z1865 u108 108),Z2683,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u85 Z1060 85),Z2030,Z2910,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u76 Z547 76),Z1751,Z2485,Z3810⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),Z2770,Z4141⟩,⟨(R u85 Z1108 85),Z2055,(R u121 Z2938 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1180,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨Z404,(R u85 Z1490 85),Z2367,Z3488⟩,⟨Z660,(R Z1788 u33 33),Z2591,Z3970⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),Z2813,(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1553,(R u63 Z2401 63),Z3561⟩,⟨Z727,Z1819,Z2643,Z4057⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z160,Z1305,(R u37 Z2296 37),(R u63 Z3225 63)⟩,⟨Z529,Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u76 Z810 76),(R Z1869 u108 108),Z2687,Z4112⟩,⟨Z1076,Z2042,(R u57 Z2926 57),Z1076⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1372 92),(R u14 Z2336 14),Z3318⟩,⟨Z556,Z1755,(R u57 Z2490 57),Z3820⟩,⟨Z925,(R u37 Z1913 37),(R Z2778 u53 53),Z4151⟩,⟨(R u85 Z1112 85),Z2060,(R u121 Z2942 121),(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
